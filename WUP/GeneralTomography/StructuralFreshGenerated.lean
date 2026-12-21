import WUP.GeneralTomography.StructuralFreshPublicCompose
import WUP.GeneralTomography.StructuralFreshScheduleCost
import WUP.GeneralTomography.StructuralFreshBuffer
import WUP.GeneralTomography.StructuralFreshGeneratedStage
import WUP.GeneralTomography.StructuralFreshGeneratedCost
import WUP.GeneralTomography.StructuralFreshArithmeticCost

/-! # H.5 with finite word generation and packed output

The cache, acceptance tables and shared rotations are charged separately
from the execution of the lowered tree. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def generatedDen (M k_q : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) :=
  20 * M^2 * peelingLevels ε * peelingStages M k_q (peelingLevels ε - 1 - j.val)

lemma generatedDen_spec (M k_q : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) :
    1 / stageTVBudget M k_q ε j = generatedDen M k_q ε j := by
  simp [generatedDen,stageTVBudget,one_div]

def generatedPrecision (M k_q : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) :=
  publicPrecision M (2^k_q) (peelingX M (peelingLevels ε - 1 - j.val)) (generatedDen M k_q ε j)

private lemma generatedFreshBudget_lt {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) : stageTVBudget M k_q ε j < 1 := by
  have hJ : 1 ≤ peelingLevels ε := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hL : 1 ≤ peelingStages M k_q (peelingLevels ε - 1 - j.val) :=
    (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le _)).1
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hj : (1 : ℝ) ≤ peelingLevels ε := by exact_mod_cast hJ
  have hl : (1 : ℝ) ≤ peelingStages M k_q (peelingLevels ε - 1 - j.val) := by exact_mod_cast hL
  unfold stageTVBudget
  rw [div_lt_one (by positivity)]
  exact (show (1 : ℝ) < 20 * 1 ^ 2 * 1 * 1 by norm_num).trans_le (by gcongr)

def generatedStages {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M)
    (hkq : 1 ≤ k_q)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (s : (j : Fin (peelingLevels ε)) →
      FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val))
    (j : Fin (peelingLevels ε)) (hist : Fin j.val → PeelingSigns M)
    (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M) :
    FreshTree n (sharpFreshBatchSize M k_q ε) (PeelingSigns M) :=
  let l := peelingLevels ε - 1 - j.val
  have hK : peelingK M k_q j.val l ≤ sharpFreshBatchSize M k_q ε := by
    simpa only [one_mul] using sharpFreshBatchSize_ge M k_q ε j
  have hX : 2 ≤ peelingX M l := by have := (peelingX_ge_bounds M l).2.1; omega
  publicStageTree (s j) hM (2^k_q) (peelingX M l) (Nat.le_self_pow (by omega) 2) hX hK
    (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ
    (acceptanceRun k_q l k.val (finiteAccWidth M j.val ((finiteAccR M n S ε)^2)) hist σ)
    (generatedDen M k_q ε j)

theorem generatedFreshTreeRun {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (s : (j : Fin (peelingLevels ε)) →
      FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val))
    (hs : ∀ j, IsFiniteSamplerWithZ j (s j)) (cap : ℕ) (hcap : ∀ (j : Fin (peelingLevels ε)) (P:ℕ) (L:ℝ),
          let q : ℕ := 2^k_q
          let X := peelingX M (peelingLevels ε - 1 - j.val)
          let L_tot := paperLog (max 2 ((M:ℝ)*X*q/stageTVBudget M k_q ε j))
          1 ≤ P → (P:ℝ) ≤ 2048*L_tot → 1 ≤ L → L ≤ 2^140*L_tot → FreshWorkOK M q X P L cap) :
    let fsk := unconditionalFiniteSynthSpec
    let t := FreshTree.iterLevels (peelingLevels ε) (fun j hist =>
      FreshTree.iterStage (fun _ => true) (peelingStages M k_q (peelingLevels ε - 1 - j.val))
        (generatedStages hM hkq C O s j hist))
    ReportsThrough (ε := ε) t (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) k_q ∧
      t.BoundsR (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) ∧
      ∀ ρ, tvDist (t.law ρ) (freshIdealProcessOfRealized hM hkq O fsk C (fun j => (s j).base) ρ)
        ≤ 1 / (20 * (M : ℝ)^2) := by
  intro fsk t
  let J := peelingLevels ε
  let q : ℕ := 2 ^ k_q
  let Q := structuralFreshWidth n M S k_q ε
  let d := fsk.polyDeg
  let cst := freshStageChargeC fsk (freshShotGateConst fsk)
  let L := paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / ε))
  let copies : Fin J → ℝ := fun j =>
    let l := J - 1 - j.val
    freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ))^2 *
      (paperLog (peelingX M l : ℝ)) ^ 3 * (peelingK M k_q j.val l : ℝ)
  let gates : Fin J → ℝ := fun j =>
    let l := J - 1 - j.val
    let X := peelingX M l
    let K := peelingK M k_q j.val l
    cst * (q : ℝ)^2 * M * (paperLog (X : ℝ))^3 *
      (paperLog (max 2 ((M : ℝ) * X * q / stageTVBudget M k_q ε j))) ^ (d+4) *
      ((K : ℝ) * n + Real.sqrt K * M * S) * L ^ (d+3)
  let depth : Fin J → ℝ := fun j =>
    let l := J - 1 - j.val
    let fp := WUP.FeedbackInfo.freshParams (peelingX M l : ℝ) (1 / (64 * (q : ℝ))) 1 true
    let N := (fp.g + 1) * fp.s * fp.B
    (N : ℝ) * (Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))
  have hQ : 0 ≤ Q := by
    have := paperLog_ge_one ((M : ℝ) / ε)
    dsimp only [Q,structuralFreshWidth]
    positivity
  obtain ⟨he,hb,htv⟩ := publicReportingCompose (B := sharpFreshBatchSize M k_q ε)
    hM hkq hkq_le O fsk C (fun j => (s j).base) copies gates depth Q hQ (generatedStages hM hkq C O s) (by
      intro j hist k σ
      let l := J - 1 - j.val
      let K := peelingK M k_q j.val l
      have hK : 1 ≤ K := Nat.pow_pos (by norm_num : 0 < 2)
      have hKB : K ≤ sharpFreshBatchSize M k_q ε := by
        simpa only [one_mul] using sharpFreshBatchSize_ge M k_q ε j
      have hX := peelingX_ge_bounds M l
      let P := generatedPrecision M k_q ε j
      obtain ⟨hN,ha,U,hP,hU1,hU,_hwork,hb',htv'⟩ :=
        freshGeneratedStage (s j) hM q (peelingX M l) (Nat.le_self_pow (by omega) 2)
          hX.2.2 (by have := hX.2.1; omega) hKB (peelingMidAt j.val hist) (peelingDelta M k_q j.val l)
          k.val σ (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
          (generatedFreshBudget_lt hM hkq hkq_le j)
          _ (acceptanceRun_eq (hs j) hM hS hε0 hε1 hMeps2 hkq hkq_le hist k σ)
          _ (generatedDen_spec M k_q ε j)
          cap (hcap j)
      have hg := structural_fresh_stage_charge fsk _ (freshShotGateConst_pos fsk)
        (stageTVBudget M k_q ε j) hM hS hK hε0 hU1 hP hU (s j).hgate_coh ha hN
      let b := (s j).base
      let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
      have hw : (K : ℝ) * n + M + 2000 * ((A : ℝ) + P) ≤ Q := by
        have hkn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKB) (Nat.cast_nonneg (α := ℝ) n)
        have hp' := hP.trans (mul_le_mul_of_nonneg_left
          (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j) (by norm_num))
        change (P : ℝ) ≤ _ at hp'
        change (A : ℝ) ≤ _ at ha
        dsimp only [Q, structuralFreshWidth]
        linarith only [hkn, hp', ha]
      refine ⟨hb'.mono (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)) hg hw ?_,htv'⟩
      exact mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) (Nat.cast_nonneg _))
  have hc : (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) * copies j) ≤
      structuralFreshCopies M k_q ε := by
    obtain ⟨_,hc,_⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
      freshL2EngineSpec_of_feedbackInfo.hC_fresh
    refine le_trans (le_of_eq ?_) hc
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have hg := structural_fresh_gates_sum_le (n := n) hM hS hε0 hε1 hMeps2 hkq hkq_le d cst
    (freshStageChargeC_ge_one fsk _)
  have hd := structural_fresh_depth_sum_le hM hε0 hε1 hMeps2 hkq hkq_le Q hQ
  exact ⟨he.mono hc hg hd,hb.mono hc hg le_rfl hd,htv⟩

open Classical in
/-- H.5 with fixed packed output. Each coordinate is available via
`signShift_spec`, at four word widths of additional bit cost per query. -/
theorem thm_generatedFresh_H5 :
    ∃ exp expA expS : ℕ, ∀ {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat),
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let B := sharpFreshBatchSize M k_q ε
    let D := ⌊structuralFreshDepth n M S k_q ε⌋₊
    let W := D + M * J + 1
    (B : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 /
      (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    ∃ (cap : ℕ) (s : (j : Fin J) → FreshLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (t : FreshTree n B (Fin J → PeelingSigns M)),
      have h : J * M ≤ W := by rw [Nat.mul_comm]; omega
      let P := t.lower (M := D) (packSigns h)
      let decode := readSigns h
      t = FreshTree.iterLevels J (fun j hist =>
        FreshTree.iterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (generatedStages hM hkq C O s j hist)) ∧
      (cap:ℝ) ≤ ((M:ℝ)/ε)^exp ∧
      (∀ j, IsFiniteSamplerWithZ j (s j)) ∧
      (∀ j : Fin J, LevelCacheReady (ε := ε) M n S k_q j) ∧
      (∀ (j : Fin (peelingLevels ε)) (P:ℕ) (L:ℝ),
          let q : ℕ := 2^k_q
          let X := peelingX M (peelingLevels ε - 1 - j.val)
          let L_tot := paperLog (max 2 ((M:ℝ)*X*q/stageTVBudget M k_q ε j))
          1 ≤ P → (P:ℝ) ≤ 2048*L_tot → 1 ≤ L → L ≤ 2^140*L_tot → FreshWorkOK M q X P L cap) ∧
      freshGenerationCost s cap ≤ (peelingLevels ε : ℝ) * budget (budgetArg M n S ε) +
        freshTotalShots M k_q ε * ((finiteAccR M n S ε : ℝ)^17 + cap) ∧
      (let G := ⌊structuralFreshGates fsk n M S k_q ε⌋₊
       let Q := ⌊structuralFreshWidth n M S k_q ε⌋₊
       t.Buffered G Q (D * GateBuffer.cost G Q 1)) ∧
      (∑ j : Fin J, (PublicSchedule.freshScheduleWork M k_q J j.val : ℝ)) ≤ ((M:ℝ)/ε)^expS ∧
      freshArithmeticCost M k_q ε (generatedPrecision M k_q ε) ≤
        freshTotalShots M k_q ε * ((M:ℝ)/ε)^expA ∧
      ReportsThrough (ε := ε) t (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) k_q ∧
      (P.worstCopies : ℝ) ≤ structuralFreshCopies M k_q ε ∧
      (P.worstGates : ℝ) ≤ structuralFreshGates fsk n M S k_q ε ∧
      (P.worstPeakQubits : ℝ) ≤ structuralFreshWidth n M S k_q ε ∧
      (P.worstBitOps : ℝ) ≤ 16 * ((D : ℝ) + 1) * W ∧
      ∀ st ρ,
        let realLaw := (P.toCostedK st (FreshTree.decodeK decode)).protocolLaw ρ
        let ideal := freshIdealProcessOfRealized hM hkq O fsk C (fun j => (s j).base) ρ
        let fail := fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|
        tvDist realLaw ideal ≤ 1 / (20 * (M : ℝ)^2) ∧
        probEvent ideal fail ≤ 1 / (10 * (M : ℝ)^2) ∧
        probEvent realLaw fail ≤ 3 / (20 * (M : ℝ)^2) := by
  obtain ⟨exp,hExp⟩ := freshWorkOK_levels
  obtain ⟨expA,hA⟩ := freshArithmeticCost_le
  obtain ⟨expS,hS0⟩ := PublicSchedule.freshScheduleWork_le
  refine ⟨exp,expA,expS,?_⟩
  intro n M a S k_q ε hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO hO_zb fsk J q B D W
  obtain ⟨cap,hcap,hwork⟩ := hExp hM hε0 hε1 hMeps2 hkq hkq_le
  constructor
  · have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
    have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q from hq2)
    have hp := Real.logb_pos one_lt_two hq'
    exact nat_sup_cast_le _ (by positivity)
      (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
        freshL2EngineSpec_of_feedbackInfo.hC_fresh).1
  choose s hs using exists_finite_sampler_with_z hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO hO_zb
  let t := FreshTree.iterLevels J (fun j hist =>
    FreshTree.iterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
      (generatedStages hM hkq C O s j hist))
  obtain ⟨he,hb,htv⟩ := generatedFreshTreeRun hM hS hε0 hε1 hMeps2 hkq hkq_le C O s hs cap hwork
  obtain ⟨hc,hg,hq,hbit,hlaw⟩ := t.executePacked hb.bounds
  have har := hA hM hε0 hε1 hMeps2 hkq hkq_le (generatedPrecision M k_q ε) (by
    intro j
    have hX := peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)
    exact (publicPrecision_spec hM (show 2 ≤ 2^k_q from Nat.le_self_pow (by omega) 2)
      (show 2 ≤ peelingX M (peelingLevels ε - 1 - j.val) by have := hX.2.1; omega)
      (stageTVBudget_pos hM hkq hkq_le j) (generatedFreshBudget_lt hM hkq hkq_le j)
      _ (generatedDen_spec M k_q ε j)).2.1)
  refine ⟨cap,s,t,rfl,hcap,hs,
    fun j => (levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO hO_zb j).2,
    hwork, freshGenerationCost_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO hO_zb s hs cap,FreshTree.buffered hb.bounds le_rfl _ le_rfl,
    hS0 hM hε0 hε1 hMeps2 hkq hkq_le,har,he,(Nat.cast_le.mpr hc).trans (Nat.floor_le hb.copies),
    (Nat.cast_le.mpr hg).trans (Nat.floor_le hb.gates),
    (Nat.cast_le.mpr hq).trans (Nat.floor_le hb.width), hbit, ?_⟩
  intro st ρ realLaw ideal fail
  have hr : realLaw = t.law ρ := hlaw st ρ
  have ht : tvDist realLaw ideal ≤ 1 / (20 * (M : ℝ)^2) := by rw [hr]; exact htv ρ
  have hi : probEvent ideal fail ≤ 1 / (10 * (M : ℝ)^2) :=
    thm_freshIdealProcessOfRealized_fail_le hM hε0 hkq hkq_le O hO fsk C (fun j => (s j).base) ρ
  refine ⟨ht,hi,?_⟩
  have hh := (le_abs_self _).trans ((abs_event_diff_le_tvDist realLaw ideal fail).trans ht)
  calc
    _ ≤ 1 / (20 * (M : ℝ)^2) + 1 / (10 * (M : ℝ)^2) := by linarith only [hi,hh]
    _ = _ := by ring




end WUP.GeneralTomography
