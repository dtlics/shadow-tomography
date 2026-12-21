import WUP.ADAPTGradients.StructuralSweepCost
import WUP.GeneralTomography.StructuralRetainedH3

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
/-- Simultaneous structural and shared gate bounds on every transcript of the same retained run. -/
theorem sweepProtocol_spec {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (s : (j : Fin (peelingLevels ε)) →
      CoherentRealizedLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (stageProto : H3Stages n M (h3Batch M ε) ε)
    (hs : ∀ j hist k σ, H3StageSpec j (s j) hist k.val σ (stageProto j hist k σ) ∧ H3PhysicalStage σ (stageProto j hist k σ))
    (hsw : ∀ j hist k σ, ∀ τ : (stageProto j hist k σ).Transcript, (transcriptWork τ : ℝ) ≤
      sweepStageWork fsk n M (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) S ε) :
    RetainedOneBounds fsk S O ε (fun _ P => StructuralRetainedRun (ε := ε) P ∧
      ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ sweepRunWork fsk n M S ε ∧
        (transcriptGates τ : ℝ) ≤ sweepRunWork fsk n M S ε) := by
  refine h3Protocol_spec hM hS hε0 hε1 hMeps2 hO s stageProto (fun j hist k σ => (hs j hist k σ).1) _
    ⟨⟨stageProto, rfl, fun j hist k σ => (hs j hist k σ).2⟩, ?_⟩
  let J := peelingLevels ε
  let P := h3Protocol (ε := ε) stageProto
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε) := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  have hw : ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ sweepRunWork fsk n M S ε := by
    intro τ
    refine le_trans ?_ (sweepRunWork_sum_le (n := n) hM hS hε0 hε1 hMeps2 fsk)
    refine costedIterLevels_work_real_le J lvlProto _ (fun j =>
      mul_nonneg (Nat.cast_nonneg _) (sweepStageWork_nonneg _ _ _ _ _ _)) (fun j hist τ_lvl => ?_) τ
    set l := J - 1 - j.val
    have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
      (fun _ => sweepStageWork fsk n M (peelingK M 1 j.val l) S ε)
      (fun k σ => hsw j hist k σ) τ_lvl
    exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  intro τ
  exact ⟨hw τ, (Nat.cast_le.mpr (show transcriptGates τ ≤ transcriptWork τ by unfold transcriptWork; omega)).trans (hw τ)⟩

end
end WUP.GeneralTomography
