import WUP.GeneralTomography.StructuralPrepDP
import WUP.PauliTomography.UniformNatExpr

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
set_option maxHeartbeats 1800000

/-- Each sweep writes consecutive cells in increasing order. The expressions may load
previously written cells. Bound the syntax and live arithmetic before lowering to SRAM. -/
inductive PrepTable
  | sweep (base len : ℕ) (expr : ℕ → NatExpr)
  | seq (x y : PrepTable)

def PrepTable.cells : PrepTable → ℕ
  | .sweep _ n _ => n
  | .seq x y => x.cells + y.cells

inductive PrepTable.Runs (R M W : ℕ) : PrepTable → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | sweep (base len : ℕ) (expr : ℕ → NatExpr) (mem row : ℕ → ℕ)
      (hfit : base + len ≤ M)
      (he : ∀ j, j < len →
        let v := prepPatch base j mem row
        (expr j).size ≤ R ∧ (expr j).span ≤ M ∧ (expr j).peak v < 2^W ∧
        (expr j).eval v = row j) :
      Runs R M W (.sweep base len expr) mem (prepPatch base len mem row)
  | seq {x y : PrepTable} {mem mid out : ℕ → ℕ} (hx : Runs R M W x mem mid)
      (hy : Runs R M W y mid out) : Runs R M W (.seq x y) mem out

def fejerInitTable (D : ℕ) : PrepTable :=
  .sweep 0 D fun j => .const (if j = 0 then 1 else 0)

def fejerPrefixTable (D : ℕ) : PrepTable :=
  .sweep D (D+1) fun j =>
    if j = 0 then .const 0 else .add (.load (D+(j-1))) (.load (j-1))

def fejerDiffTable (m D : ℕ) : PrepTable :=
  .sweep 0 D fun j => .sub (.load (D+(j+1))) (.load (D+(j+1-m)))

def fejerRowsTable (m D : ℕ) : ℕ → PrepTable
  | 0 => fejerInitTable D
  | c+1 => .seq (fejerRowsTable m D c) (.seq (fejerPrefixTable D) (fejerDiffTable m D))

def fejerWeightTable (m c D : ℕ) : PrepTable :=
  .seq (fejerRowsTable m D c) (.sweep 0 D fun j => .mul (.load j) (.load j))

lemma fejerWeightTable_cells (m c D : ℕ) :
    (fejerWeightTable m c D).cells = D + c*(2*D+1) + D := by
  have h : (fejerRowsTable m D c).cells = D + c*(2*D+1) := by
    induction c with
    | zero => simp [fejerRowsTable, fejerInitTable, PrepTable.cells]
    | succ c ih =>
      simp only [fejerRowsTable, PrepTable.cells, ih, fejerPrefixTable, fejerDiffTable]
      ring
  exact congrArg (· + D) h

lemma fejerRowsTable_runs {R M W D : ℕ} (m c : ℕ) (mem : ℕ → ℕ)
    (hr : 3 ≤ R) (hfit : 2*D+1 ≤ M) (hD : 1 ≤ D) (hw : D^c < 2^W) :
    ∃ out, PrepTable.Runs R M W (fejerRowsTable m D c) mem out ∧
      ∀ j, j < D → out j = fejerCount m c j := by
  induction c with
  | zero =>
    rw [pow_zero] at hw
    refine ⟨_, .sweep 0 D (fun j => .const (if j = 0 then 1 else 0)) mem (fejerCount m 0) (by omega) ?_, ?_⟩
    · intro j hj
      simp only [NatExpr.size, NatExpr.span, NatExpr.peak, NatExpr.eval, fejerCount]
      exact ⟨by omega, Nat.zero_le _, by split <;> omega, trivial⟩
    · intro j hj
      simp [prepPatch, hj]
  | succ c ih =>
    have hw' : D^c < 2^W := lt_of_le_of_lt (Nat.pow_le_pow_right hD (by omega)) hw
    obtain ⟨mid, hmid, hlast⟩ := ih hw'
    let pfx := prepPatch D (D+1) mid (fejerPrefix m c)
    have hpfx : PrepTable.Runs R M W (fejerPrefixTable D) mid pfx := by
      apply PrepTable.Runs.sweep
      · omega
      intro j hj
      cases j with
      | zero =>
        simp [NatExpr.size, NatExpr.span, NatExpr.peak, NatExpr.eval, fejerPrefix]
        omega
      | succ j =>
        have ha : j < D := by omega
        have hl := prepPatch_get (base:=D) mid (fejerPrefix m c) (by omega : j < j+1)
        have hr' := prepPatch_before (n:=j+1) mid (fejerPrefix m c) ha
        have hsum : fejerPrefix m c j + fejerCount m c j = fejerPrefix m c (j+1) := by
          rw [fejerPrefix, fejerPrefix, Finset.sum_range_succ]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, NatExpr.size,
          NatExpr.span, NatExpr.peak, NatExpr.eval, hl, hr', hlast j ha, hsum]
        have h1 := fejerPrefix_le m c (by omega : j+1 ≤ D)
        simp only [and_true]
        omega
    have hget (i : ℕ) (hi : i ≤ D) : pfx (D+i) = fejerPrefix m c i :=
      prepPatch_get mid _ (by omega)
    refine ⟨_, .seq hmid (.seq hpfx (.sweep 0 D _ pfx (fejerCount m (c+1)) (by omega) ?_)), ?_⟩
    · intro j hj
      have h1 := prepPatch_after (base:=0) (n:=j) pfx (fejerCount m (c+1)) (by omega : 0+j ≤ D+(j+1))
      have h2 := prepPatch_after (base:=0) (n:=j) pfx (fejerCount m (c+1)) (by omega : 0+j ≤ D+(j+1-m))
      have he : fejerPrefix m c (j+1) - fejerPrefix m c (j+1-m) = fejerCount m (c+1) j :=
        (fejerCount_window m c j).symm
      simp only [NatExpr.size, NatExpr.span, NatExpr.peak, NatExpr.eval, h1, h2,
        hget (j+1) hj, hget (j+1-m) (by omega), he]
      have h3 := fejerPrefix_le m c (by omega : j+1 ≤ D)
      have h4 := fejerPrefix_le m c (by omega : j+1-m ≤ D)
      simp only [and_true]
      omega
    · intro j hj
      simp [prepPatch, hj]

theorem fejerWeightTable_runs (m c q : ℕ) {R M W : ℕ} (mem : ℕ → ℕ)
    (hr : 3 ≤ R) (hfit : 2*2^q+1 ≤ M) (hw : 2*c*q < W) :
    ∃ out, PrepTable.Runs R M W (fejerWeightTable m c (2^q)) mem out ∧
      ∀ v : QubitVec q, out (qubitVecToNat v) = fejerPrepWeight m c q v := by
  let D := 2^q
  have hD : 1 ≤ D := Nat.two_pow_pos _
  have hw' : (D^c)^2 < 2^W := by
    unfold D
    rw [← pow_mul, ← pow_mul, show q*(c*2) = 2*c*q by ring]
    exact Nat.pow_lt_pow_right one_lt_two hw
  have hsmall := lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.one_le_pow c D hD) (by decide : 1 ≤ 2)) hw'
  rw [pow_one] at hsmall
  obtain ⟨mid,hmid,hget⟩ := fejerRowsTable_runs m c mem hr hfit hD hsmall
  let f := fun i => fejerCount m c i ^ 2
  refine ⟨_, .seq hmid (.sweep 0 D (fun i => .mul (.load i) (.load i)) mid f (by omega) ?_), ?_⟩
  · intro j hj
    have ha := prepPatch_after (base:=0) (n:=j) mid f (by omega : 0+j ≤ j)
    simp only [NatExpr.size, NatExpr.span, NatExpr.peak, NatExpr.eval, ha, hget j hj, ← sq]
    have h1 := fejerCount_le m c hj
    have h2 := Nat.pow_le_pow_left h1 2
    unfold f
    omega
  · intro v
    have hlt : qubitVecToNat v < D := qubitVecToNat_lt v
    simp [prepPatch, hlt, f, fejerPrepWeight]

end WUP.GeneralTomography
