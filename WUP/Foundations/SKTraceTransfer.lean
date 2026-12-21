import WUP.Foundations.SKTraceBase
import WUP.Foundations.StructuralSK

/-!
# Substituting traced synthesis costs into existing budgets

The rescaling pass already pays for precision at every positive arity. The structural
cap includes this term even at zero arity, where the actual compiler returns immediately.
All bounds below allow heterogeneous precision, arity and input data across calls.
-/

namespace WUP.Foundations.SKTrace

private lemma rescale_ge_p (q p : ℕ) :
    p ≤ 32 * (2 ^ q) ^ 2 * (finiteWorkBits q p + 16) := by
  refine le_trans (b := finiteWorkBits q p + 16) ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  unfold finiteWorkBits finiteGatePrecBits
  omega

lemma steps_ge_p {q p : ℕ} (hq : 1 ≤ q)
    (U : FiniteEntryMat q (finiteEntryBits q p)) : p ≤ finiteSynthSteps q p U := by
  unfold finiteSynthSteps finiteSynthComp
  rw [dif_pos hq]
  simp only [SynthComp.bind_steps, fpRescaleMatC_steps]
  exact (rescale_ge_p q p).trans (Nat.le_add_right _ _)

lemma structural_ge_p (q p : ℕ) : p ≤ structuralSKBitOps q p := by
  refine le_trans (b := finiteBitOps q p) ?_ (Nat.le_mul_of_pos_left _ (by decide))
  unfold finiteBitOps
  exact (rescale_ge_p q p).trans
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

abbrev SynthCost := (q p : ℕ) → FiniteEntryMat q (finiteEntryBits q p) → ℕ

def FixedArityPoly (F : SynthCost) : Prop :=
  ∀ q, ∃ A d : ℕ, ∀ {p} {U : FiniteEntryMat q (finiteEntryBits q p)},
    1 ≤ p → MFit (finiteEntryBits q p + 2) U → F q p U ≤ A * (p + 1)^d

variable {F : SynthCost}

lemma FixedArityPoly.uniform (h : FixedArityPoly F) (Q : ℕ) :
    ∃ A d : ℕ, ∀ {q p} {U : FiniteEntryMat q (finiteEntryBits q p)},
      q ≤ Q → 1 ≤ p → MFit (finiteEntryBits q p + 2) U → F q p U ≤ A * (p + 1)^d := by
  induction Q with
  | zero =>
    obtain ⟨A, d, H⟩ := h 0
    refine ⟨A, d, ?_⟩
    intro q p U hq hp hU
    obtain rfl := Nat.eq_zero_of_le_zero hq
    exact H hp hU
  | succ Q ih =>
    obtain ⟨A, d, H⟩ := ih
    obtain ⟨B, e, K⟩ := h (Q + 1)
    refine ⟨max A B, max d e, ?_⟩
    intro q p U hq hp hU
    rcases Nat.lt_or_eq_of_le hq with hlt | rfl
    · exact (H (Nat.le_of_lt_succ hlt) hp hU).trans
        (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    · exact (K hp hU).trans
        (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- Polynomial overhead per call can be absorbed in a polynomial of the total.
The per-call charge must cover at least one unit, so the sum controls multiplicity. -/
lemma sum_poly_transfer {ι : Type*} (s : Finset ι) (old new : ι → ℕ) (n A d : ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ old i)
    (hcost : ∀ i ∈ s, new i ≤ A * (old i + 1)^d) :
    n + (∑ i ∈ s, new i) ≤ (A + 1) * (n + (∑ i ∈ s, old i) + 1)^(d + 1) := by
  let N := n + (∑ i ∈ s, old i) + 1
  let K := (A + 1) * N^d
  have hK : 0 < K := by unfold K N; positivity
  calc
    _ ≤ n * K + ∑ i ∈ s, old i * K := by
      refine Nat.add_le_add (Nat.le_mul_of_pos_right _ hK) (Finset.sum_le_sum ?_)
      intro i hi
      have hle : old i ≤ ∑ j ∈ s, old j :=
        Finset.single_le_sum (f := old) (fun _ _ => Nat.zero_le _) hi
      have hN : old i + 1 ≤ N := by unfold N; omega
      exact (hcost i hi).trans ((Nat.mul_le_mul (Nat.le_succ A)
        (Nat.pow_le_pow_left hN d)).trans (Nat.le_mul_of_pos_left K (hpos i hi)))
    _ ≤ N * K := by
      rw [← Finset.sum_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right K (Nat.le_succ _)
    _ = _ := by change N * ((A + 1) * N^d) = (A + 1) * N^(d + 1); ring

lemma FixedArityPoly.transfer (h : FixedArityPoly F) (Q : ℕ) :
    ∃ A d : ℕ, ∀ {ι : Type*} (s : Finset ι) (q p : ι → ℕ)
      (U : ∀ i, FiniteEntryMat (q i) (finiteEntryBits (q i) (p i))) (n : ℕ) (old : ι → ℕ),
      (∀ i ∈ s, p i ≤ old i) → (∀ i ∈ s, q i ≤ Q) → (∀ i ∈ s, 1 ≤ p i) →
      (∀ i ∈ s, MFit (finiteEntryBits (q i) (p i) + 2) (U i)) →
      n + (∑ i ∈ s, F (q i) (p i) (U i)) ≤ A * (n + (∑ i ∈ s, old i) + 1)^d := by
  obtain ⟨A, d, H⟩ := h.uniform Q
  refine ⟨A + 1, d + 1, ?_⟩
  intro ι s q p U n old ho hq hp hU
  apply sum_poly_transfer s old _ n A d (fun i hi => (hp i hi).trans (ho i hi))
  intro i hi
  exact (H (hq i hi) (hp i hi) (hU i hi)).trans
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (ho i hi) 1) d))

lemma FixedArityPoly.steps (h : FixedArityPoly F) (Q : ℕ) :
    ∃ A d : ℕ, ∀ {ι : Type*} (s : Finset ι) (q p : ι → ℕ)
      (U : ∀ i, FiniteEntryMat (q i) (finiteEntryBits (q i) (p i))) (n : ℕ),
      (∀ i ∈ s, 1 ≤ q i) → (∀ i ∈ s, q i ≤ Q) → (∀ i ∈ s, 1 ≤ p i) →
      (∀ i ∈ s, MFit (finiteEntryBits (q i) (p i) + 2) (U i)) →
      n + (∑ i ∈ s, F (q i) (p i) (U i)) ≤
        A * (n + (∑ i ∈ s, finiteSynthSteps (q i) (p i) (U i)) + 1)^d := by
  obtain ⟨A, d, H⟩ := h.transfer Q
  refine ⟨A, d, ?_⟩
  intro ι s q p U n hpos
  exact H s q p U n _ (fun i hi => steps_ge_p (hpos i hi) (U i))

lemma FixedArityPoly.structural (h : FixedArityPoly F) (Q : ℕ) :
    ∃ A d : ℕ, ∀ {ι : Type*} (s : Finset ι) (q p : ι → ℕ)
      (U : ∀ i, FiniteEntryMat (q i) (finiteEntryBits (q i) (p i))) (n : ℕ),
      (∀ i ∈ s, q i ≤ Q) → (∀ i ∈ s, 1 ≤ p i) →
      (∀ i ∈ s, MFit (finiteEntryBits (q i) (p i) + 2) (U i)) →
      n + (∑ i ∈ s, F (q i) (p i) (U i)) ≤
        A * (n + (∑ i ∈ s, structuralSKBitOps (q i) (p i)) + 1)^d := by
  obtain ⟨A, d, H⟩ := h.transfer Q
  refine ⟨A, d, ?_⟩
  intro ι s q p U n
  exact H s q p U n _ (fun i _ => structural_ge_p (q i) (p i))

end WUP.Foundations.SKTrace
