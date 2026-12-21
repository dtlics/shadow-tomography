import WUP.LowerBounds.Core

/-! At a fixed pathwise copy cap, all finite-protocol event probabilities
are evaluations of Hermitian effects on the same tensor power. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset
open scoped InnerProductSpace HermitianMat

theorem finite_event_span (d Out : Type) [Fintype d] [DecidableEq d] (B m : ℕ) :
    ∃ V : Submodule ℝ (MState d → ℝ), FiniteDimensional ℝ V ∧
      ∀ (Q : AdaptiveBatchProtocol d Out B),
        (∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q) τ ≤ m) →
        ∀ E : Set Out, (fun σ : MState d =>
          @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)) ∈ V := by
  classical
  let L : HermitianMat (Fin m → d) ℂ →ₗ[ℝ] (MState d → ℝ) :=
    { toFun := fun A σ => ⟪(σ ⊗ᴹ^ m).M, A⟫_ℝ
      map_add' := by
        intro A C
        funext σ
        exact inner_add_right _ _ _
      map_smul' := by
        intro r A
        funext σ
        exact real_inner_smul_right _ _ _ }
  refine ⟨L.range, inferInstance, ?_⟩
  intro Q hcap E
  let s := univ.filter (fun τ : AdaptiveBatchProtocol.Transcript Q =>
    AdaptiveBatchProtocol.transcriptOut τ ∈ E)
  refine ⟨∑ τ ∈ s, transcriptEffect Q m hcap τ, ?_⟩
  funext σ
  change ⟪(σ ⊗ᴹ^ m).M, ∑ τ ∈ s, transcriptEffect Q m hcap τ⟫_ℝ =
    ∑ τ ∈ s, (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ) τ : ℝ)
  rw [inner_sum]
  exact sum_congr rfl fun τ _ => (transcriptEffect_prob_iid Q m hcap σ τ).symm

end WUP.LowerBounds.MeasurableAdaptiveProtocol
