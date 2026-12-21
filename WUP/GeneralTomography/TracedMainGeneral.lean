import WUP.GeneralTomography.StructuralRetainedTracedMain
import WUP.GeneralTomography.StructuralSpaceTracedMain

/-!
# Theorem 2, including construction of the gate sequences

Both accuracy statements use the same supplied descriptions and exact zero blocks.
The two memory regimes may use different protocols. The polynomial coefficients and
degrees are chosen before the inputs. They can depend on the fixed input evaluator.
-/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork RetainedReplay
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Traces of the stages witnessing the amplified retained guarantee. -/
def TracedRetainedResult (D : InputModel) {n M S : ℕ} {a : Fin M → ℕ}
    (c : (i : Fin M) → SourceCircuit (a i) n S)
    (C : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε δ : ℝ) (A d : ℕ) : Prop :=
  let η := min ε (1/2)
  let F := fun i => (C i).padToBudget
  StructuralRetainedResult unconditionalFiniteSynthSpec S O ε δ (fun B P =>
    StructuralRetainedRun (ε:=η) P ∧ UniformRetainedRun F O η P ∧
    ∃ (s : FiniteH3Samplers F O η) (stages : H3Stages n M B η),
      P = h3Protocol (ε:=η) stages ∧
      (∀ j, IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
        IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧ LevelRuns F 1 j ∧ H3AcceptanceReady j (s j) ∧
        ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
          FiniteH3At j (s j) hist k.val σ (stages j hist k σ) ∧
          TracedAt (factor (h3Size M n S η)) j (s j) hist k.val σ (stages j hist k σ)) ∧
      (∀ τ : P.Transcript, transcriptWork τ + h3GenerationWork s + extraWork s + D.work c 1 η ≤
        A * (h3Size M n S η + 1)^d) ∧
      let k := structuralAmpIndex M δ
      let amp := costedMedianAmp k P (structuralMedianCost M (peelingLevels η) k)
      ∀ τ : amp.Transcript, (transcriptWork τ : ℝ) +
        (((2*k+1) * (h3GenerationWork s + extraWork s + D.work c 1 η) : ℕ) : ℝ) ≤
          retainedTracedPoly A d n M S (1/ε) (paperLog (1/δ)))

/-- Joint release theorem for the retained and fresh algorithms. The choice k_q = 1
uses only a two-symbol alphabet in the space-efficient construction. -/
theorem thm_main_general_traced (D : InputModel) :
    ∃ (R r : ℕ) (C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ), 1 ≤ C ∧ 1 ≤ A ∧
    ∀ {n M S : ℕ} {a : Fin M → ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M),
      1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c E (min ε (1/2)) →
      (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
      TracedRetainedResult D c E O ε δ R r ∧
      TracedSpaceResult D c E O hn hM (show 1 ≤ 1 by decide) ε δ C d A b U v V w := by
  obtain ⟨R,r,retained⟩ := thm_traced_source_retained_main D
  obtain ⟨C,d,A,b,U,v,V,w,hC,hA,fresh⟩ := thm_traced_source_space_main D
  refine ⟨R,r,C,d,A,b,U,v,V,w,hC,hA,?_⟩
  intro n M S a ε δ hn hM hS hε0 hε1 hδ0 hδ1 c E O hD hO
  exact ⟨retained hn hM hS hε0 hε1 hδ0 hδ1 c E O hD hO,
         fresh hn hM hS hε0 hε1 hδ0 hδ1 (show 1 ≤ 1 by decide)
           (by simpa using le_max_left 2 M) c E O hD hO⟩

end WUP.GeneralTomography
