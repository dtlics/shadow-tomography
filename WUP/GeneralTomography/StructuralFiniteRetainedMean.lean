import WUP.GeneralTomography.StructuralFiniteRetainedControl
import WUP.GeneralTomography.StructuralRetainedMean

/-! Uniform means over an index register and tensor lifts of generated encodings.
The controlled word keeps its precision and bit budget. Only the two Hadamard
layers add gates, and the discarded index register becomes workspace. -/

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

variable {p B a b d q G : ℕ} {δ : ℝ}

lemma FiniteRetainedBE.mean {A : Matrix (QubitVec (q+d)) (QubitVec (q+d)) ℂ}
    (h : FiniteRetainedBE p B a G δ A) :
    FiniteRetainedBE p B (a+q) (G+q+q) δ
      (fun x y : QubitVec d => (2 ^ q : ℂ)⁻¹ *
        ∑ i : QubitVec q, ∑ j : QubitVec q,
          A (splitAddEquiv q d (i,x)) (splitAddEquiv q d (j,y))) := by
  have hc := (h.conjWord (hadamardLayerWord (retainedLeft q d))).drop
  rw [hadamardLayerWord_length] at hc
  convert hc using 1
  apply Iff.of_eq
  congr 1
  ext x y
  have he (f : QubitVec (q+d) → ℂ) :
      ∑ i, f i = ∑ u, ∑ v, f (splitAddEquiv q d (u,v)) := by
    rw [← Equiv.sum_comp (splitAddEquiv q d), Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, he, Matrix.conjTranspose_apply, retained_had_apply]
  simp [ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (Real.sqrt (2 ^ q) : ℂ) ^ 2 = 2 ^ q := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ q)
  rw [← hs, ← inv_pow]
  ring

variable {M : ℕ} {X : Type} (e : X ≃ QubitVec d) (hq : M ≤ 2 ^ q)
    (A : Fin M → Matrix X X ℂ)

lemma FiniteRetainedBE.meanIndexed [Fintype X] (h : FiniteRetainedBE p B a G δ (retainedIndexed q e hq A)) :
    FiniteRetainedBE p B (a+q) (G+q+q) δ
      ((2 ^ q : ℂ)⁻¹ • reindexMat e.symm (∑ i, A i)) := by
  convert h.mean using 1
  apply Iff.of_eq
  congr 1
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, reindexMat, Matrix.sum_apply, retainedIndexed_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [← Equiv.sum_comp (qubitVecEquivFin q).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => if hk : k < M then A ⟨k,hk⟩ (e.symm x) (e.symm y) else 0)]
  rw [← Finset.sum_subset (Finset.range_mono hq) (fun k _ hk => by
    simp [show ¬ k < M from fun h => hk (Finset.mem_range.mpr h)]), ← Fin.sum_univ_eq_sum_range]
  simp


open scoped Kronecker
variable {Y : Type} (f : Y ≃ QubitVec b)

lemma FiniteRetainedBE.tensorLeft [DecidableEq Y] (h : FiniteRetainedBE p B a G δ (retainedIndexed q e hq A)) :
    FiniteRetainedBE p B a G δ (retainedIndexed q (retainedPair e f) hq
      (fun i => A i ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [← retainedIndexed_lift e hq A _ (retainedLeft d b)]
  · exact h.lift _
  intro i
  ext x y
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitAddEquiv d b).surjective x
  obtain ⟨⟨s,t⟩,rfl⟩ := (splitAddEquiv d b).surjective y
  rw [retained_lift_left_apply]
  simp [reindexMat, retainedPair, Matrix.one_apply]

lemma FiniteRetainedBE.tensorRight [DecidableEq Y] (h : FiniteRetainedBE p B a G δ (retainedIndexed q e hq A)) :
    FiniteRetainedBE p B a G δ (retainedIndexed q (retainedPair f e) hq
      (fun i => (1 : Matrix Y Y ℂ) ⊗ₖ A i)) := by
  rw [← retainedIndexed_lift e hq A _ (retainedRight b d)]
  · exact h.lift _
  intro i
  ext x y
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitAddEquiv b d).surjective x
  obtain ⟨⟨s,t⟩,rfl⟩ := (splitAddEquiv b d).surjective y
  rw [retained_lift_right_apply]
  simp [reindexMat, retainedPair, Matrix.one_apply]

end WUP.GeneralTomography
