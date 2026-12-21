import WUP.GeneralTomography.StructuralRetainedTracedStage
import WUP.GeneralTomography.StructuralSynthesisTracedFresh
import WUP.GeneralTomography.StructuralGateRetained

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace RetainedReplay

private theorem h3PulseBound_poly : Poly (h3PulseBound unconditionalFiniteSynthSpec) := by
  change Poly (fun u => h3PulseBound unconditionalFiniteSynthSpec u)
  unfold h3PulseBound h3BlockBound h3DataBound h3WordBound
  keep3_poly

private theorem h3CacheUnit_poly : Poly unitCap := by
  change Poly (fun u => unitCap u)
  dsimp only [unitCap, cacheWidth, cacheBits, cacheRegs, cacheMem]
  keep3_poly

private theorem h3Prep_poly : Poly prepCap := by
  change Poly (fun u => prepCap u)
  dsimp only [prepCap, skCap]
  keep3_poly

private theorem h3GateCap_poly : Poly pulseGateCap := by
  change Poly (fun u => pulseGateCap u)
  unfold pulseGateCap
  keep3_poly

private theorem pulse_poly : Poly finitePulseWorkCap := by
  change Poly (fun u => finitePulseWorkCap u)
  have hu := h3CacheUnit_poly
  have hp := h3Prep_poly
  have hg := h3GateCap_poly
  dsimp only [finitePulseWorkCap,
    pulseEmitWidth, cacheRegs, retainedUnitCap, RetainedSynth.skCap]
  keep3_poly


def pulseBudget (R : ℕ) := finitePulseWorkCap (h3PulseBound unconditionalFiniteSynthSpec R)

def factor (R : ℕ) :=
  tariff.choose * (pulseBudget R + 1)^tariff.choose_spec.choose +
  prepExtra_le.choose * (pulseBudget R + 1)^prepExtra_le.choose_spec.choose

def cacheFactor (R : ℕ) :=
  levelExtra_le.choose * (h3TotalCap R + 1)^levelExtra_le.choose_spec.choose

lemma factor_spec (R : ℕ) :
    Tariff (pulseBudget R) (factor R) ∧ PrepBound (pulseBudget R) (factor R) := by
  constructor
  · intro q p hq hp
    exact (tariff.choose_spec.choose_spec _ q p hq hp).trans (Nat.le_add_right _ _)
  · intro q p w hp hw
    exact (prepExtra_le.choose_spec.choose_spec w hp hw).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

lemma total_poly : Poly (fun R => h3TotalCap R + h3TotalCap R * (cacheFactor R + factor R)) := by
  have ht : Poly h3TotalCap := h3TotalCap_poly
  have hb : Poly pulseBudget := pulse_poly.comp h3PulseBound_poly
  dsimp only [cacheFactor,factor]
  keep3_poly

/-- One actual cache per level. Every adaptive stage reserves enough for its
selected seed and stopping time, even when the full number of pulses is used. -/
def extraWork {n M a S : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (_s : FiniteH3Samplers C O ε) :=
  let R := h3Size M n S ε
  ∑ j : Fin (peelingLevels ε), (levelExtra C 1 j +
    peelingStages M 1 (peelingLevels ε - 1 - j.val) *
      (h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R) * factor R))

lemma extraWork_le {n M a S : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (s : FiniteH3Samplers C O ε)
    (ht : h3GenerationWork s ≤ h3TotalCap (h3Size M n S ε)) :
    let R := h3Size M n S ε
    extraWork s ≤ h3TotalCap R * (cacheFactor R + factor R) := by
  intro R
  refine le_trans ?_ (Nat.mul_le_mul_right _ ht)
  unfold h3GenerationWork at ht ⊢
  unfold extraWork
  apply sum_scale ht
  intro j hj
  have hc : levelCacheCost C 1 j ≤ h3TotalCap R := (Nat.le_add_right _ _).trans hj
  have hx : levelExtra C 1 j ≤ levelCacheCost C 1 j * cacheFactor R :=
    levelExtra_le.choose_spec.choose_spec C 1 j hc
  rw [add_mul]
  refine Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _))

end RetainedReplay
open RetainedReplay
/-- The same H.3 stages, with fixed finite input evaluator and description
polynomial. Work includes all query tapes and their signed responses. -/
theorem thm_traced_source_retained_H3 (D : InputModel) :
    ∃ A d : ℕ, ∀ {n M S : ℕ} {a : Fin M → ℕ} {ε : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ) / ε →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (C : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c C ε → (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      let F := fun i => (C i).padToBudget
      RetainedOneBounds unconditionalFiniteSynthSpec S O ε (fun B P =>
        StructuralRetainedRun (ε:=ε) P ∧ UniformRetainedRun F O ε P ∧
        ∃ (s : FiniteH3Samplers F O ε) (stages : H3Stages n M B ε),
          P = h3Protocol (ε:=ε) stages ∧
          (∀ j, IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
            IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧ LevelRuns F 1 j ∧ H3AcceptanceReady j (s j) ∧
            ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
              FiniteH3At j (s j) hist k.val σ (stages j hist k σ) ∧
              TracedAt (factor (h3Size M n S ε)) j (s j) hist k.val σ (stages j hist k σ)) ∧
          ∀ τ : P.Transcript, transcriptWork τ + h3GenerationWork s + extraWork s + D.work c 1 ε ≤
            A * (h3Size M n S ε + 1)^d) := by
  obtain ⟨A,d,hpoly⟩ := total_poly.add D.cap_poly
  refine ⟨A,d,?_⟩
  intro n M S a ε hn hM hS he he1 hme c C O h hz F
  obtain ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,hphys,hgen⟩ :=
    thm_finite_retained_H3_single_run hn hM le_rfl hS he he1 hme F O
      (InputModel.norm_of_zero hz) (fun i => (zeroBlock_padToBudget _).trans (hz i))
  refine ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,hphys,hgen,?_⟩
  obtain ⟨s,stages,heq,hs,_,ht⟩ := hgen
  let R := h3Size M n S ε
  have hR := (h3PublicBound (n:=n) hM hS he he1).hR
  refine ⟨s,stages,heq, ?_, fun τ => ?_⟩
  · intro j
    obtain ⟨hfin,hcache,hacc,hstage⟩ := hs j
    refine ⟨h.samplers hfin.1,hfin,hcache,levelRuns F 1 j,hacc,?_⟩
    intro hist k σ
    obtain ⟨hphys',hg'⟩ := hstage hist k σ
    exact ⟨hphys',hg',stage hR (factor_spec R).1 (factor_spec R).2 hg'⟩
  · have hx := extraWork_le s ((Nat.le_add_left _ _).trans (ht τ))
    exact (Nat.add_le_add (Nat.add_le_add (ht τ) hx)
      (h.work_le hM hS he he1 hme le_rfl (by omega) hz)).trans (hpoly _)

end WUP.GeneralTomography


