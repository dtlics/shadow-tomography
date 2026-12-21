import WUP.GeneralTomography.StructuralPrepTables
import WUP.PauliTomography.UniformNatBound

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
set_option maxHeartbeats 1800000

def prepFactorial : ℕ → NatExpr
  | 0 => .const 1
  | n+1 => .mul (.const (n+1)) (prepFactorial n)

def prepPower (i : ℕ) : ℕ → NatExpr
  | 0 => .const 1
  | n+1 => .mul (prepPower i n) (.load i)

def prepTaylorTerm (m k : ℕ) : NatExpr :=
  .mul (.mul (prepPower 0 k) (prepPower 1 (m-k))) (.div (prepFactorial m) (prepFactorial k))

def prepTaylorSum (m : ℕ) : ℕ → NatExpr
  | 0 => .const 0
  | n+1 => .add (prepTaylorSum m n) (prepTaylorTerm m n)

def prepTaylorEntry (m k : ℕ) : NatExpr :=
  if k ≤ m then prepTaylorTerm m k else
  if k = m+1 then
    .sub (.mul (.mul (.const 2) (prepPower 1 m)) (prepFactorial m)) (prepTaylorSum m (m+1))
  else .const 0

def taylorWeightTable (m : ℕ) := PrepTable.sweep 2 (2^h7QLen m) (prepTaylorEntry m)

def taylorPrepValue (m num den k : ℕ) : ℕ :=
  if k ≤ m then taylorPrepTerm m num den k
  else if k = m+1 then taylorPrepDen m den -
    ∑ i ∈ Finset.range (m+1), taylorPrepTerm m num den i
  else 0

lemma prepTaylorEntry_eval (m k : ℕ) (mem : ℕ → ℕ) :
    (prepTaylorEntry m k).eval mem = taylorPrepValue m (mem 0) (mem 1) k := by
  have hf (n : ℕ) : (prepFactorial n).eval mem = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih => simp [prepFactorial, NatExpr.eval, ih, Nat.factorial_succ]
  have hp (i n : ℕ) : (prepPower i n).eval mem = mem i ^ n := by
    induction n with
    | zero => simp [prepPower, NatExpr.eval]
    | succ n ih => simp [prepPower, NatExpr.eval, ih, pow_succ]
  have ht (j : ℕ) : (prepTaylorTerm m j).eval mem = taylorPrepTerm m (mem 0) (mem 1) j := by
    simp [prepTaylorTerm, NatExpr.eval, hp, hf, taylorPrepTerm]
  have hs (j : ℕ) : (prepTaylorSum m j).eval mem =
      ∑ i ∈ Finset.range j, taylorPrepTerm m (mem 0) (mem 1) i := by
    induction j with
    | zero => simp [prepTaylorSum, NatExpr.eval]
    | succ j ih => rw [prepTaylorSum, NatExpr.eval, ih, ht, Finset.sum_range_succ]
  unfold prepTaylorEntry taylorPrepValue
  split_ifs <;> simp only [ht, NatExpr.eval, hp, hf, hs, taylorPrepDen]


def taylorPrepRegs (m : ℕ) := 32 * (m+1)^2

lemma prepTaylorEntry_bounds (m k : ℕ) :
    let e := prepTaylorEntry m k
    e.size ≤ taylorPrepRegs m ∧ e.span ≤ 2 ∧ e.literal ≤ m+2 := by
  have hf (n : ℕ) : (prepFactorial n).size = 2*n+1 ∧
      (prepFactorial n).span = 0 ∧ (prepFactorial n).literal ≤ n+1 := by
    induction n with
    | zero => exact ⟨rfl,rfl,le_rfl⟩
    | succ n ih =>
      simp only [prepFactorial, NatExpr.size, NatExpr.span, NatExpr.literal]
      omega
  have hp (i n : ℕ) : (prepPower i n).size = 2*n+1 ∧
      (prepPower i n).span ≤ i+1 ∧ (prepPower i n).literal ≤ 1 := by
    induction n with
    | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    | succ n ih =>
      simp only [prepPower, NatExpr.size, NatExpr.span, NatExpr.literal]
      omega
  have ht (j : ℕ) (hj : j ≤ m) : (prepTaylorTerm m j).size ≤ 8*m + 7 ∧
      (prepTaylorTerm m j).span ≤ 2 ∧ (prepTaylorTerm m j).literal ≤ m+1 := by
    simp only [prepTaylorTerm, NatExpr.size, NatExpr.span, NatExpr.literal]
    have := hf m
    have := hf j
    have := hp 0 j
    have := hp 1 (m-j)
    omega
  have hs (n : ℕ) (hn : n ≤ m+1) : (prepTaylorSum m n).size ≤ n * (8*m+8) + 1 ∧
      (prepTaylorSum m n).span ≤ 2 ∧ (prepTaylorSum m n).literal ≤ m+1 := by
    induction n with
    | zero => simp [prepTaylorSum, NatExpr.size, NatExpr.span, NatExpr.literal]
    | succ n ih =>
      have := ih (by omega)
      have := ht n (by omega)
      simp only [prepTaylorSum, NatExpr.size, NatExpr.span, NatExpr.literal, Nat.succ_mul n]
      omega
  have hu : (m+1)*(8*m+8)+4*m+10 ≤ taylorPrepRegs m := by
    unfold taylorPrepRegs
    nlinarith
  have hu' : 8*m+7 ≤ taylorPrepRegs m := by
    unfold taylorPrepRegs
    nlinarith
  dsimp only [prepTaylorEntry]
  split_ifs with hk hk'
  · have := ht k hk
    omega
  · have := hf m
    have := hp 1 m
    have := hs (m+1) le_rfl
    simp only [NatExpr.size, NatExpr.span, NatExpr.literal]
    omega
  · exact ⟨by change 1 ≤ _; omega, Nat.zero_le _, Nat.zero_le _⟩

theorem taylorWeightTable_runs (m : ℕ) {R M W b : ℕ} (mem : ℕ → ℕ)
    (hr : taylorPrepRegs m ≤ R) (hfit : 2 + 2^h7QLen m ≤ M)
    (hb : 0 < b) (hm : m+2 < 2^b) (hu : mem 0 < 2^b) (hv : mem 1 < 2^b)
    (hw : b*taylorPrepRegs m ≤ W) :
    ∃ out, PrepTable.Runs R M W (taylorWeightTable m) mem out ∧
      ∀ v : QubitVec (h7QLen m), out (2+qubitVecToNat v) = taylorPrepWeight m (mem 0) (mem 1) v := by
  let row := taylorPrepValue m (mem 0) (mem 1)
  refine ⟨_, .sweep 2 _ (prepTaylorEntry m) mem row hfit ?_, ?_⟩
  · intro j _
    obtain ⟨hsize,hspan,hlit⟩ := prepTaylorEntry_bounds m j
    refine ⟨hsize.trans hr, hspan.trans (by omega), ?_, ?_⟩
    · have hp := (prepTaylorEntry m j).peak_lt (mem:=prepPatch 2 j mem row) hb (hlit.trans_lt hm)
        (fun i hi => by
          rw [prepPatch_before mem row (hi.trans_le hspan)]
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> assumption)
      exact hp.trans_le (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left b hsize).trans hw))
    · rw [prepTaylorEntry_eval, prepPatch_before mem row (by decide : 0 < 2),
        prepPatch_before mem row (by decide : 1 < 2)]
  · intro v
    exact prepPatch_get mem row (qubitVecToNat_lt v)

end WUP.GeneralTomography
