import WUP.GeneralTomography.StructuralRetainedAssembly
import WUP.GeneralTomography.StructuralMain2Core

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000

def h3B (X : ℕ) : ℕ :=
  Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
    Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))

def h3Batch (M : ℕ) (ε : ℝ) :=
  Finset.univ.sup fun j : Fin (peelingLevels ε) =>
    h3B (peelingX M (peelingLevels ε - 1 - j.val)) * peelingK M 1 j.val (peelingLevels ε - 1 - j.val)

lemma h3Batch_ge (M : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) :
    h3B (peelingX M (peelingLevels ε - 1 - j.val)) * peelingK M 1 j.val (peelingLevels ε - 1 - j.val) ≤
      h3Batch M ε :=
  Finset.le_sup (f := fun j : Fin (peelingLevels ε) =>
    h3B (peelingX M (peelingLevels ε - 1 - j.val)) * peelingK M 1 j.val (peelingLevels ε - 1 - j.val))
    (Finset.mem_univ j)

def h3Extra (M S : ℕ) (ε : ℝ) :=
  ⌊(2 : ℝ) ^ 181 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))⌋₊

def h3IdealK {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : CoherentRealizedLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M) :=
  structuralRetainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) s.base.V_real
    s.base.hV_u s.base.z (peelingMidAt j.val hist)
    (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k σ

structure H3StageSpec {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : CoherentRealizedLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M)
    (P : CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε)) : Prop where
  copies : ∀ τ : P.Transcript, transcriptCopies τ ≤
    h3B (peelingX M (peelingLevels ε - 1 - j.val)) * peelingK M 1 j.val (peelingLevels ε - 1 - j.val)
  work : ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤
    h3StageWork fsk n M (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) S ε
  peak : ∀ τ : P.Transcript, transcriptPeakQubits τ ≤ h3Batch M ε * n + h3Extra M S ε
  oracle : ∀ τ : P.Transcript, transcriptOracleCalls τ = 0
  tv : ∀ ρ : MState (QubitVec n),
    tvDist (P.protocolLaw ρ) (h3IdealK j s hist k σ ρ) ≤ stageTVBudget M 1 ε j / 2

abbrev H3Stages (n M B : ℕ) (ε : ℝ) :=
  (j : Fin (peelingLevels ε)) → (Fin j.val → PeelingSigns M) →
    Fin (peelingStages M 1 (peelingLevels ε - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B

def h3Protocol {n M B : ℕ} {ε : ℝ} (stageProto : H3Stages n M B ε) :
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M) B :=
  costedIterLevels (peelingLevels ε) (fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (peelingLevels ε - 1 - j.val)) (stageProto j hist))

theorem h3Protocol_spec {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (s : (j : Fin (peelingLevels ε)) →
      CoherentRealizedLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (stageProto : H3Stages n M (h3Batch M ε) ε)
    (hs : ∀ j hist k σ, H3StageSpec j (s j) hist k.val σ (stageProto j hist k σ))
    (R : ∀ B, CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M) B → Prop)
    (hR : R (h3Batch M ε) (h3Protocol (ε := ε) stageProto)) :
    RetainedOneBounds fsk S O ε R := by
  let J := peelingLevels ε
  let P := h3Protocol (ε := ε) stageProto
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε) := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  have hbatch : ∀ j : Fin J,
    let l := J - 1 - j.val
    ((h3B (peelingX M l) * peelingK M 1 j.val l : ℕ) : ℝ) ≤
      (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
      (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ) := by
    intro j l
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
    have hB' : (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK M 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) *
        (peelingK M 1 j.val l : ℝ) := by push_cast; ring
    unfold h3B
    rw [hrew]
    exact hmul
  have hb : (h3Batch M ε : ℝ) ≤ retainedBatchCoeff * paperLog M ^ 4 / ε ^ 2 := by
    have hnon : 0 ≤ retainedBatchCoeff * paperLog M ^ 4 / ε ^ 2 := by
      unfold retainedBatchCoeff
      positivity
    refine (Nat.cast_le.mpr (show h3Batch M ε ≤ ⌊retainedBatchCoeff * paperLog M ^ 4 / ε ^ 2⌋₊ from
      Finset.sup_le fun j _ => Nat.le_floor ((hbatch j).trans (hr_b j)))).trans (Nat.floor_le hnon)
  have hw : ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ retainedRunCost fsk n M S ε := by
    intro τ
    refine le_trans ?_ (h3RunWork_sum_le (n := n) hM hS hε0 hε1 hMeps2 fsk)
    refine costedIterLevels_work_real_le J lvlProto _ (fun j =>
      mul_nonneg (Nat.cast_nonneg _) (h3StageWork_nonneg _ _ _ _ _ _)) (fun j hist τ_lvl => ?_) τ
    set l := J - 1 - j.val
    have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
      (fun _ => h3StageWork fsk n M (peelingK M 1 j.val l) S ε)
      (fun k σ => (hs j hist k σ).work) τ_lvl
    exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine ⟨_, h3Batch M ε * n, h3Extra M S ε, P, hb, ?_, ?_, ?_, ?_, ?_, hw, ?_, ?_, hR⟩
  · -- (2) Executed `transcriptCopies` bound
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ τ_st => (Nat.cast_le.mpr ((hs j hist k σ).copies τ_st)).trans (hbatch j)) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  · intro τ
    refine costedIterLevels_peakQubits_le J lvlProto _ (fun j hist τ_lvl => ?_) τ
    exact costedIterStage_peakQubits_le (fun _ => true) _ (stageProto j hist) _
      (fun k σ => (hs j hist k σ).peak) τ_lvl
  · rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans ?_
    calc _ = retainedBatchCoeff * ((n : ℝ) * paperLog M ^ 4 / ε ^ 2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold retainedBatchCoeff; norm_num) (by positivity)
  · exact Nat.floor_le (by have := paperLog_ge_one ((M : ℝ) / ε); positivity)
  · intro τ
    exact (Nat.cast_le.mpr (show transcriptGates τ ≤ transcriptWork τ by unfold transcriptWork; omega)).trans (hw τ)
  · intro τ
    refine costedIterLevels_oracles_zero J lvlProto (fun j hist τ_lvl => ?_) τ
    exact costedIterStage_oracles_zero (fun _ => true) _ (stageProto j hist)
      (fun k σ => (hs j hist k σ).oracle) τ_lvl
  · intro ρ
    have htv := costedIterLevels_tvLe J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M 1 (J - 1 - j.val)) (fun k σ => h3IdealK j (s j) hist k.val σ ρ'))
      (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * (stageTVBudget M 1 ε j / 2))
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          (stageProto j hist) (fun k σ => h3IdealK j (s j) hist k.val σ)
          (fun _ => stageTVBudget M 1 ε j / 2)
          (fun k σ => (hs j hist k σ).tv) ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    have hi := structuralRetainedIdealPathLaw_fail_le hM hε0 O hO
      (fun j => QubitVec (s j).base.w_anc) (fun j => 2 ^ (s j).base.q_D)
      (fun j => (s j).base.V_real) (fun j => (s j).base.hV_u) (fun j => (s j).base.z)
      (fun j => (s j).base.hcouple) ρ
    exact (structuralRetained_actual_fail_lt hM _ _ _ (htv.trans (sum_structuralRetainedTVBudget_le hM)) hi).le

end
end WUP.GeneralTomography

