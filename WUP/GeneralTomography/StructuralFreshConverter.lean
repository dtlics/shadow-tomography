import WUP.GeneralTomography.StructuralFreshPredictBase
import WUP.GeneralTomography.StructuralFreshH5Field
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

structure FieldConverter {K M n : ℕ} (q X : ℕ)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n)) where
  run : ∀ (_b : ℕ) (i : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1/(64*(q:ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1/(64*(q:ℝ))) 1 true).r 1 + 1)),
      WUP.FeedbackInfo.DepPrefix (freshFeedbackSpec tests (X : ℝ) (1/(64*(q:ℝ))) 1).StepOut i.val →
        (Fin M → Bool) × (Fin M → ℕ)
  spec : ∀ b i h,
    let S := freshFeedbackSpec tests (X : ℝ) (1/(64*(q:ℝ))) 1
    (run b i h).1 = (fun z => decide (FreshPredict.field S i h z < 0)) ∧
    (run b i h).2 = (fun z => ⌊|FreshPredict.field S i h z| * 2 ^ b⌋₊)

end WUP.GeneralTomography

