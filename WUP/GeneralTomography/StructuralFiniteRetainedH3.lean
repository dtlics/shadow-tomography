import WUP.GeneralTomography.StructuralFiniteRetainedStage
import WUP.GeneralTomography.StructuralFiniteAccTotal


open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


open WUP.PauliTomography SynthesisWork

abbrev FiniteH3Samplers {n M a S : ℕ}
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε : ℝ) :=
  (j : Fin (peelingLevels ε)) →
    FreshLevelSampler (ε:=ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val)

/-- Work to generate the sampler cache once per level and the acceptance
table and pulse words on the selected branch at each stage. -/
def h3GenerationWork {n M a S : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (s : FiniteH3Samplers C O ε) :=
  ∑ j : Fin (peelingLevels ε),
    let l := peelingLevels ε - 1 - j.val
    levelCacheCost C 1 j + peelingStages M 1 l *
      (finiteAccTotal M (2^(s j).base.q_D) 1 j.val l ((finiteAccR M n S ε)^2) +
        h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec (h3Size M n S ε)))

def h3GenerationCap (R : ℕ) : ℕ :=
  4 * R * (budget (1000 * R^45) + 18 * R *
    ((1000 * R^45)^17 + h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R)))

def h3TotalCap (R : ℕ) : ℕ :=
  h3OnlineCap unconditionalFiniteSynthSpec R + h3GenerationCap R

lemma h3GenerationWork_le {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (s : FiniteH3Samplers C O ε) (hs : ∀ j, IsFiniteSamplerWithZ j (s j)) :
    h3GenerationWork s ≤ h3GenerationCap (h3Size M n S ε) := by
  have hq : 2^1 ≤ max 2 M := by omega
  have pub := h3PublicBound (n:=n) hM hS hε0 hε1
  obtain ⟨hl,ht⟩ := pub.levels hM hε0 hε1 hMeps2
  let R := h3Size M n S ε
  let U := budget (1000 * R^45) + 18 * R *
    ((1000 * R^45)^17 + h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R))
  refine le_trans (b := ∑ _ : Fin (peelingLevels ε), U) (Finset.sum_le_sum ?_) ?_
  · intro j _
    exact Nat.add_le_add
      (levelCache_le hM haS hS hε0 hε1 hMeps2 le_rfl hq C O hO hO_zb j).1
      (Nat.mul_le_mul (ht j)
        (Nat.add_le_add_right ((hs j).total_le hM hS hε0 hε1 hMeps2 le_rfl hq) _))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right U hl

/-- The integer RAM program for the actual binary acceptance table of the
stage uses the sign history as input. -/
def H3AcceptanceReady {n M a S : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε:=ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val)) : Prop :=
  ∀ (hist : Fin j.val → PeelingSigns M)
    (k : Fin (peelingStages M 1 (peelingLevels ε - 1 - j.val)))
    (σ : PeelingSigns M) (i : Fin M) (y : Fin (2^s.base.q_D)),
    let l := peelingLevels ε - 1 - j.val
    let B := (j.val+1)*M+1
    let W := finiteAccWidth M j.val ((finiteAccR M n S ε)^2)
    let R := 64*(j.val+1)
    let prog := (finiteAccExpr M 1 j.val l k.val i y).store R B W ((j.val+1)*M)
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ finiteAccCost j.val B W ∧
    ∀ (st : SRamState (R+1) B W) (cs : ℕ → Bool),
      AccRAM.input hist σ (fun t => (st.readMemNat t).val) →
      ∀ t, t < B → ((sramFinalState prog cs st).readMemNat t).val =
        if t = (j.val+1)*M then
          stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i y
        else (st.readMemNat t).val

/-- Single-run witness, including the cost of producing the adaptive
measurements. The cache, integer arithmetic and generated bank words
use the same level samplers as the physical protocol. -/
def UniformRetainedRun {n M a S B : ℕ}
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε : ℝ)
    (P : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M) B) : Prop :=
  ∃ (s : FiniteH3Samplers C O ε) (stages : H3Stages n M B ε),
    P = h3Protocol (ε:=ε) stages ∧
    (∀ j, IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧
      H3AcceptanceReady j (s j) ∧
      ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
        FiniteH3At j (s j) hist k.val σ (stages j hist k σ)) ∧
    h3GenerationWork s ≤ h3GenerationCap (h3Size M n S ε) ∧
    ∀ τ : P.Transcript, transcriptWork τ + h3GenerationWork s ≤ h3TotalCap (h3Size M n S ε)

/-- Generated H.3, with the original online costs and the additional
work for preparation and synthesis on every transcript. -/
theorem thm_finite_retained_H3_single_run {n M a S : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    RetainedOneBounds unconditionalFiniteSynthSpec S O ε (fun _ P =>
      StructuralRetainedRun (ε:=ε) P ∧ UniformRetainedRun C O ε P) := by
  have hq : 2^1 ≤ max 2 M := by omega
  choose s hs using exists_finite_sampler_with_z hM haS hS hε0 hε1 hMeps2 le_rfl hq C O hO hO_zb
  choose stages hstage hphys hgen using fun (j : Fin (peelingLevels ε)) (hist : Fin j.val → PeelingSigns M)
      (k : Fin (peelingStages M 1 (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M) =>
    finiteH3Stage hn hM hS hε0 hε1 hMeps2 j (s j) (hs j).1 hist k.val σ
  have hg := h3GenerationWork_le hM haS hS hε0 hε1 hMeps2 hO hO_zb s hs
  let R := fun (B : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M) B) =>
    StructuralRetainedRun (ε:=ε) P ∧
    ((∀ τ : P.Transcript, (transcriptWork τ:ℝ) ≤ retainedRunCost unconditionalFiniteSynthSpec n M S ε) →
      UniformRetainedRun C O ε P)
  suffices h : RetainedOneBounds unconditionalFiniteSynthSpec S O ε R by
    obtain ⟨B,d,a',P,hB,hc,hq',hd,ha,hg',hw,hz,hfail,hphys',hf⟩ := h
    exact ⟨B,d,a',P,hB,hc,hq',hd,ha,hg',hw,hz,hfail,hphys',hf hw⟩
  refine h3Protocol_spec hM hS hε0 hε1 hMeps2 hO (fun j => (s j).toCoherentRealizedLevelSampler)
    stages hstage R ⟨⟨stages,rfl,hphys⟩, fun hp => ⟨s,stages,rfl,?_,hg,?_⟩⟩
  · intro j
    exact ⟨hs j, (levelCache_le hM haS hS hε0 hε1 hMeps2 le_rfl hq C O hO hO_zb j).2,
      (hs j).stageAccTable_run hM hS hε0 hε1 hMeps2 le_rfl hq,
      fun hist k σ => ⟨hphys j hist k σ,hgen j hist k σ⟩⟩
  · intro τ
    have pub := h3PublicBound (n:=n) hM hS hε0 hε1
    exact Nat.add_le_add (Nat.cast_le (α:=ℝ) |>.mp
      ((hp τ).trans (pub.online hM hε0 unconditionalFiniteSynthSpec))) hg

end
end WUP.GeneralTomography

