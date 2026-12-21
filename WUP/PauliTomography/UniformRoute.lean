import WUP.PauliTomography.UniformRetryBranch

/-! # Canonical routing between positions, compact rows and padded input labels -/
namespace WUP.PauliTomography.UniformRetry

variable {M : ℕ}

def rowBase (r : Fin M → ℕ) (i : Fin M) : ℕ :=
  ∑ j, if j.val < i.val then r j else 0

lemma rowBase_zero {m : ℕ} (r : Fin (m+1) → ℕ) : rowBase r 0 = 0 := by
  simp [rowBase]

lemma rowBase_succ {m : ℕ} (r : Fin (m+1) → ℕ) (i : Fin m) :
    rowBase r i.succ = r 0 + rowBase (fun j => r j.succ) i := by
  simp [rowBase,Fin.sum_univ_succ]

theorem rowRank (r : Fin M → ℕ) (i : Fin M) (k : Fin (r i)) :
    (Fintype.pauliRowOrder r ⟨i,k⟩).val = rowBase r i + k.val := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      rw [rowBase_zero,zero_add]
      rfl
    | succ i =>
      rw [rowBase_succ, Nat.add_assoc, ← ih (fun j => r j.succ) i k]
      rfl

theorem rowRank_cast {t : ℕ} {r : Fin M → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) (i : Fin M) (k : Fin (r i)) :
    (Fintype.pauliRowsOfCardEq h ⟨i,k⟩).val = rowBase r i + k.val :=
  rowRank r i k

theorem rowLookup {t : ℕ} {r : Fin M → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) (q : Fin t) (i : Fin M) :
    ((Fintype.pauliRowsOfCardEq h).symm q).1 = i ↔
      rowBase r i ≤ q.val ∧ q.val < rowBase r i + r i := by
  let e := Fintype.pauliRowsOfCardEq h
  constructor
  · intro he
    subst i
    have hx := rowRank_cast h (e.symm q).1 (e.symm q).2
    change (e (e.symm q)).val = _ at hx
    rw [e.apply_symm_apply] at hx
    change rowBase r (e.symm q).1 ≤ q.val ∧ q.val < rowBase r (e.symm q).1 + r (e.symm q).1
    have := (e.symm q).2.isLt
    omega
  · rintro ⟨hl,hu⟩
    let k : Fin (r i) := ⟨q.val-rowBase r i,by omega⟩
    have he : e ⟨i,k⟩ = q := by
      apply Fin.ext
      exact (rowRank_cast h i k).trans (Nat.add_sub_of_le hl)
    exact congrArg Sigma.fst (e.symm_apply_eq.mpr he.symm)

def baseExpr (a : Fin M → ℕ) (i : Fin M) : NatExpr :=
  scan fun j => if j.val < i.val then .load (a j) else .const 0

theorem baseExpr_spec (a r : Fin M → ℕ) (mem : ℕ → ℕ) {N H : ℕ}
    (ha : ∀ j, a j < N) (hr : ∀ j, mem (a j) = r j) (hb : ∀ j, r j ≤ H)
    (i : Fin M) :
    let e := baseExpr a i
    e.eval mem = rowBase r i ∧ e.span ≤ N ∧ e.size ≤ 1 + M*2 ∧ e.peak mem ≤ M*H := by
  refine ⟨?_,?_⟩
  · rw [baseExpr, scan_eval,rowBase]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [NatExpr.eval,hr]
  · exact scan_bounds _ _ (K:=1) (by
      intro j; have := ha j; have := hb j
      split <;> simp [NatExpr.span,NatExpr.size,NatExpr.peak,hr]; omega)

lemma scan_peak {f : Fin M → NatExpr} (mem : ℕ → ℕ)
    (h : ∀ i, (f i).peak mem = (f i).eval mem) :
    (scan f).peak mem = (scan f).eval mem := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [scan,NatExpr.peak, h, ih (fun j => h j.succ), NatExpr.eval]
    omega

/-- A bit of the first position of row i. Use two calls for the presence
and positive-sign bits. The result is zero for a row with no positions. -/
def firstBit (a : Fin M → ℕ) (b : Fin (2*M) → ℕ) (i : Fin M) : NatExpr :=
  .mux (.load (a i)) (selectBit b (baseExpr a i)) (.const 0)

theorem firstBit_spec {t : ℕ} {r : Fin M → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) (ht : t ≤ 2*M)
    (a : Fin M → ℕ) (b : Fin (2*M) → ℕ) {mem : ℕ → ℕ}
    (hr : ∀ j, mem (a j) = r j)
    (out : Fin t → Bool) (hb : Compact mem b out) (i : Fin M) :
    (firstBit a b i).eval mem =
      if hi : 0 < r i then (out (Fintype.pauliRowsOfCardEq h ⟨i,⟨0,hi⟩⟩)).toNat else 0 := by
  simp only [firstBit,NatExpr.eval,hr]
  by_cases hi : 0 < r i
  · rw [ite_eq_left hi.ne',dite_eq_left hi]
    apply selectBit_spec hb ht
    rw [rowRank_cast, Nat.add_zero,baseExpr,scan_eval,rowBase]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [NatExpr.eval,hr]
  · simp [Nat.eq_zero_of_not_pos hi]

lemma firstBit_bounds {N : ℕ} {r : Fin M → ℕ}
    (hsum : ∑ i, r i ≤ 2*M)
    (a : Fin M → ℕ) (b : Fin (2*M) → ℕ) {mem : ℕ → ℕ}
    (hr : ∀ j, mem (a j) = r j)
    (ha : ∀ i, a i < N) (hb : ∀ j, b j < N) (hm : ∀ j, mem (b j) ≤ 1)
    (i : Fin M) :
    (firstBit a b i).span ≤ N ∧ (firstBit a b i).size ≤ gateBudget (2*M) ∧
    (firstBit a b i).peak mem ≤ 2*M*(2*M+1)+1 := by
  have hx : ∀ j, r j ≤ 2*M := fun j =>
    (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  obtain ⟨h1,h2,h3,_⟩ := baseExpr_spec a r mem ha hr hx i
  have h4 : (baseExpr a i).peak mem ≤ 2*M := by
    rw [baseExpr,scan_peak mem (by intro j; split <;> rfl)]
    refine h1.le.trans (le_trans ?_ hsum)
    exact Finset.sum_le_sum fun j _ => by split <;> omega
  obtain ⟨hs,hz,hp⟩ := selectBit_bound (baseExpr a i) hb hm h2 h4
  have hmul := Nat.mul_le_mul_left (2*M)
    (show (baseExpr a i).size + 6 ≤ 1+2*M*2+6 by omega)
  have haddr := ha i
  have hi := hx i
  have hsel := NatExpr.eval_le_peak (selectBit b (baseExpr a i)) mem
  simp only [firstBit,gateBudget,NatExpr.span,NatExpr.size,NatExpr.peak,NatExpr.eval,hr]
  have hq : 2*M ≤ 2*M*(2*M+1) := by nlinarith
  split <;> omega

end WUP.PauliTomography.UniformRetry
