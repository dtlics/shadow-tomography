import WUP.PauliTomography.ExactRealizationCore
import WUP.Foundations.StructuralResetModel

/-! # Readout identities for the single-copy direct and two-copy pilot circuits -/

noncomputable section
namespace WUP.PauliTomography
open BigOperators Matrix WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

private lemma det_stdBasis_entry {n : ℕ} (w : List (CliffordTGate n)) (z x y : QubitVec n) :
    let U := evalCliffordTWord w
    ((directUnitaryPOVM U (evalCliffordTWord_mem_unitary w)
      (stdBasisPOVM (QubitVec n))).mats z).mat x y = star (U z x) * U z y := by
  intro U
  change (Uᴴ * (MState.pure (stdBasisKet (QubitVec n) z)).m * U) x y = _
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [Matrix.conjTranspose_apply, MState.pure_apply, stdBasisKet_apply]
    · intro a _ haz; simp [MState.pure_apply, stdBasisKet_apply, haz]
    · simp
  · intro a _ haz
    rw [Matrix.mul_apply]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ => ?_) _
    simp [MState.pure_apply, stdBasisKet_apply, haz]
  · simp

lemma det_direct_entry {n : ℕ} (P : PauliString n) (b : Qubit) (x y : QubitVec n) :
    let U := evalCliffordTWord (pauliBasisChangeWord P)
    ((pauliPOVM P).mats b).mat x y =
      ∑ z, star (U z x) * (if pauliSupportParityBit P z = b then U z y else 0) := by
  intro U
  rw [← directPauliCliffordTPOVM_eq_pauliPOVM]
  change (∑ z ∈ Finset.univ.filter (fun z => pauliSupportParityBit P z = b),
      (directUnitaryPOVM U (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).mats z).mat x y = _
  rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · exact det_stdBasis_entry _ _ _ _
  · simp

lemma det_bell_entry (n : ℕ) (b : Fin n → Qubit × Qubit)
    (x y : QubitVec n × QubitVec n) :
    let U := evalCliffordTWord (bellMeasWord n)
    let e := bellRegEquiv n
    ((bellPOVM n).mats b).mat x y =
      ∑ z, star (U (e z) (e x)) * (if bellOutEquiv n (e z) = b then U (e z) (e y) else 0) := by
  intro U e
  rw [← bellMeasCliffordTPOVM_eq_bellPOVM]
  change ((directUnitaryPOVM U (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (n+n)))).mats
    ((bellOutEquiv n).symm b)).mat (e x) (e y) = _
  rw [Finset.sum_eq_single (e.symm ((bellOutEquiv n).symm b))]
  · rw [e.apply_symm_apply, Equiv.apply_symm_apply, if_pos rfl]
    exact det_stdBasis_entry _ _ _ _
  · intro z _ hz
    rw [if_neg (fun h => hz (by rw [← h, Equiv.symm_apply_apply, Equiv.symm_apply_apply])), mul_zero]
  · simp

end WUP.PauliTomography
