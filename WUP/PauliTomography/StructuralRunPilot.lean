import WUP.PauliTomography.StructuralRunShots
import WUP.PauliTomography.StructuralResetLift
import WUP.PauliTomography.StructuralResetSteps
import WUP.PauliTomography.StructuralResetBind

/-! # Realized fresh-tree certificates for the direct and pilot measurements -/
noncomputable section
namespace WUP.PauliTomography
open BigOperators Matrix WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

lemma det_pauliDirectStep_cert {n : ℕ} (P : PauliString n) :
    ResetTreeCert (pauliDirectStep P) 1 (3*n) (2*n) (1+n) := by
  have h : ResetCert (Equiv.refl _) (pauliPOVM P) (3*n) (2*n) n :=
    (ResetEffects.word (Equiv.refl _) (pauliBasisChangeWord P) (pauliSupportParityBit P)
      (fun b => ((pauliPOVM P).mats b).mat) (by
        intro b x y
        rw [det_direct_entry]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : pauliSupportParityBit P z = b <;> simp [hz])).mono
      (pauliBasisChangeWord_length_le P) (by omega) le_rfl
  exact singleCopyStep_resetTreeCert (bits := 1) (pauliPOVM P) h (by decide)

lemma det_bellPilotStep_cert (n : ℕ) :
    ResetTreeCert (bellPilotStep n) 2 (2*n) (2*n) (2*n+2*n) := by
  have h : ResetCert (bellRegEquiv n) (bellPOVM n) (2*n) (2*n) (2*n) :=
    (ResetEffects.word (bellRegEquiv n) (bellMeasWord n)
      (fun z => bellOutEquiv n (bellRegEquiv n z))
      (fun b => ((bellPOVM n).mats b).mat) (by
        intro b x y
        rw [det_bell_entry]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : bellOutEquiv n (bellRegEquiv n z) = b <;> simp [hz])).mono
      (bellMeasWord_length n).le (by omega) (by omega)
  exact twoCopyStep_resetTreeCert (bits := 2*n) (bellPOVM n) h (by
    rw [← Fintype.card_congr (bellOutEquiv n)]
    simp [QubitVec, Qubit, two_mul, pow_add])

end WUP.PauliTomography
