import WUP.GeneralTomography.StructuralFiniteRetainedH3
import WUP.PauliTomography.UniformPairPolyBase

namespace WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol WUP.BlockEncoding
open WUP.Foundations WUP.PauliTomography.UniformPair SynthesisWork

macro "keep3_poly" : tactic =>
  `(tactic| with_reducible
    repeat' first | assumption | exact Poly.id | apply Poly.const | apply Poly.add |
      apply Poly.mul | apply Poly.max | apply Poly.pow)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem h3PulseBound_poly : Poly (h3PulseBound unconditionalFiniteSynthSpec) := by
  change Poly (fun u => h3PulseBound unconditionalFiniteSynthSpec u)
  unfold h3PulseBound h3BlockBound h3DataBound h3WordBound
  keep3_poly

private theorem h3OnlineCap_poly : Poly (h3OnlineCap unconditionalFiniteSynthSpec) := by
  change Poly (fun u => h3OnlineCap unconditionalFiniteSynthSpec u)
  unfold h3OnlineCap
  keep3_poly

private theorem h3CacheUnit_poly : Poly unitCap := by
  change Poly (fun u => unitCap u)
  dsimp only [unitCap, cacheWidth, cacheBits, cacheRegs, cacheMem]
  keep3_poly

private theorem h3Prep_poly : Poly prepCap := by
  change Poly (fun u => prepCap u)
  dsimp only [prepCap, skCap]
  keep3_poly

private theorem h3Cache_poly : Poly budget := by
  change Poly (fun u => budget u)
  have hu := h3CacheUnit_poly
  have hp := h3Prep_poly
  dsimp only [budget, cacheRegs, skCap]
  keep3_poly

private theorem h3GateCap_poly : Poly pulseGateCap := by
  change Poly (fun u => pulseGateCap u)
  unfold pulseGateCap
  keep3_poly

private theorem h3StageCap_poly : Poly h3GenerationStageCap := by
  change Poly (fun u => h3GenerationStageCap u)
  have hu := h3CacheUnit_poly
  have hp := h3Prep_poly
  have hg := h3GateCap_poly
  dsimp only [h3GenerationStageCap, KeepDuration.durationCostCap, finitePulseWorkCap,
    pulseEmitWidth, cacheRegs, retainedUnitCap, RetainedSynth.skCap]
  keep3_poly

/-- A common polynomial for execution and generation, with constants
independent of the input description, dimensions, and accuracy. -/
theorem h3TotalCap_poly : ∃ A d : ℕ, ∀ u : ℕ, h3TotalCap u ≤ A*(u+1)^d := by
  change Poly (fun u => h3TotalCap u)
  have hstage := h3StageCap_poly.comp h3PulseBound_poly
  have hcache := h3Cache_poly.comp (show Poly (fun u => 1000*u^45) by keep3_poly)
  have honline := h3OnlineCap_poly
  dsimp only [h3TotalCap, h3GenerationCap]
  keep3_poly

/-- A single pair of constants covers every input and every transcript.
The generation estimate charges the actual sampler and acceptance table
and a worst-case allowance for the selected bank pulses. -/
theorem thm_finite_retained_H3_polynomial :
    ∃ A d : ℕ, ∀ {n M a S : ℕ} {ε : ℝ},
      1 ≤ n → 1 ≤ M → a ≤ S → 1 ≤ S → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ) / ε →
      ∀ (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ),
      (∀ i, ‖(O i).mat‖ ≤ 1) →
      (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      RetainedOneBounds unconditionalFiniteSynthSpec S O ε (fun _ P =>
        StructuralRetainedRun (ε:=ε) P ∧ UniformRetainedRun C O ε P ∧
        ∀ τ : P.Transcript, transcriptWork τ + h3GenerationCap (h3Size M n S ε) ≤
          A * (h3Size M n S ε + 1)^d) := by
  obtain ⟨A,d,hpoly⟩ := h3TotalCap_poly
  refine ⟨A,d,?_⟩
  intro n M a S ε hn hM haS hS hε0 hε1 hMe C O hO hzb
  obtain ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz,hfail,hphys,hgen⟩ :=
    thm_finite_retained_H3_single_run hn hM haS hS hε0 hε1 hMe C O hO hzb
  refine ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz,hfail,hphys,hgen,?_⟩
  intro τ
  have pub := h3PublicBound (n:=n) hM hS hε0 hε1
  exact (Nat.add_le_add_right ((Nat.cast_le (α:=ℝ)).mp
    ((hw τ).trans (pub.online hM hε0 unconditionalFiniteSynthSpec))) _).trans (hpoly _)

end WUP.GeneralTomography

