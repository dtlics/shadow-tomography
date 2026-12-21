import WUP.PauliTomography.StructuralMain1OutputCore

namespace WUP.PauliTomography.Schedule
open WUP.Foundations

theorem output_poly : ∃ A d : ℕ, ∀ {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (E F : ℕ), 1 ≤ E → ∀ i : Fin 24,
      output (UniformPublic.params P E F (Nat.ceil pauliLambda)) i ≤ A*(n+M+2^E+F+1)^d := by
  have h := OutputPoly.each
  unfold FitsPoly at h
  choose A d hd using h
  let D := Finset.univ.sup d
  let K := 2 + Nat.ceil pauliLambda
  refine ⟨Finset.univ.sup A * K^D, D, ?_⟩
  intro n M hM P E F _ i
  have hcard : ((Finset.univ.image P).erase (pauliId n)).card ≤ M :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hr := pauliCommMatrix_rank_le P
  have hw : OutputPoly.weight (UniformPublic.params P E F (Nat.ceil pauliLambda)) + 1 ≤ K*(n+M+2^E+F+1) := by
    simp only [OutputPoly.weight, UniformPublic.params, UniformPublic.labelSet, K]
    generalize (2:ℕ)^E = X
    have hMM := max_le hM hcard
    have hrr := hr.trans (min_le_right _ _)
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left (Nat.ceil pauliLambda)
      (show 1 ≤ n+M+X+F+1 by omega)
    omega
  rw [mul_assoc, ← mul_pow]
  exact (hd i (UniformPublic.params P E F (Nat.ceil pauliLambda))).trans
    (Nat.mul_le_mul (Finset.le_sup (f := A) (Finset.mem_univ i))
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.le_sup (f := d) (Finset.mem_univ i))).trans
        (Nat.pow_le_pow_left hw _)))

end WUP.PauliTomography.Schedule
