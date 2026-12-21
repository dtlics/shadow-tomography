import WUP.GeneralTomography.StructuralFiniteRetainedMean
import WUP.GeneralTomography.StructuralRetainedHalf

/-! Exact binary averaging and zero padding. With exact inputs the shared
workspace construction uses only exact controlled words. -/

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix

variable {p bw a d G : ℕ} {A B : Matrix (QubitVec d) (QubitVec d) ℂ}

private lemma finite_flip_cons (b : Qubit) (x : QubitVec d) :
    flipBitEquiv (retainedHead d) (retainedCons d (b,x)) =
      retainedCons d (1-b,x) := by
  funext i
  rcases retainedHead_or_tail i with rfl | ⟨k,rfl⟩
  · simp [flipBitEquiv]
  · simp [flipBitEquiv, (retainedHead_ne_tail k).symm]

private lemma finite_half_entry (U V : Matrix (QubitVec d) (QubitVec d) ℂ) (x y : QubitVec d) :
    let X := evalCliffordTWord (pauliXWord (retainedHead d))
    (∑ i : QubitVec 1, ∑ j : QubitVec 1,
      (retainedSelect U * (Xᴴ * retainedSelect V * X))
      (splitAddEquiv 1 d (i,x)) (splitAddEquiv 1 d (j,y))) = U x y + V x y := by
  intro X
  rw [← Equiv.sum_comp retainedOne]
  simp_rw [← Equiv.sum_comp retainedOne]
  change (∑ i : Qubit, ∑ j : Qubit,
      (retainedSelect U * (Xᴴ * retainedSelect V * X))
      (retainedCons d (i,x)) (retainedCons d (j,y))) = _
  simp only [X, evalCliffordTWord_pauliX, Fin.sum_univ_two, retainedCons_mul
    (retainedSelect U), permMat_conj_apply, finite_flip_cons]
  simp only [retainedSelect, retainedCons_ctrl]
  simp [Matrix.one_apply, mul_ite, ite_mul, add_comm]

lemma FiniteRetainedBE.half (hA : FiniteRetainedBE p bw a G 0 A) (hB : FiniteRetainedBE p bw a G 0 B) :
    FiniteRetainedBE p bw (a+3) (4*G+1000) 0 ((2:ℝ)⁻¹ • (A+B)) := by
  obtain ⟨U,hU,hu⟩ := hA
  obtain ⟨V,hV,hv⟩ := hB
  have h := ((FiniteRetainedBE.of_ctrl hU).control.mul
    ((FiniteRetainedBE.of_ctrl hV).control.conjWord (pauliXWord (retainedHead (a+d))))).mean.drop
  rw [pauliXWord_length, mul_zero, add_zero (0:ℝ), show 1+0+(1+0)+1+a = a+3 by omega] at h
  have ht := h.mono (H := 4*G+1000) (by omega) le_rfl
  obtain ⟨W,hW,hw⟩ := ht
  refine ⟨W,hW,?_⟩
  · intro x y
    refine (hw x y).trans ?_
    refine (congrArg (fun z : ℂ => (2 ^ 1 : ℂ)⁻¹ * z)
      (finite_half_entry U V (splitAddEquiv a d (0,x)) (splitAddEquiv a d (0,y)))).trans ?_
    rw [hu, hv]
    simp [Matrix.smul_apply, Complex.real_smul, mul_add]

lemma FiniteRetainedBE.zero :
    FiniteRetainedBE p bw (a+1) 100 0 (0 : Matrix (QubitVec d) (QubitVec d) ℂ) :=
  FiniteRetainedBE.of_exact RetainedBE.zero

end WUP.GeneralTomography
