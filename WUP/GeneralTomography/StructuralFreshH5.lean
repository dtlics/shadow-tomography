import WUP.GeneralTomography.StructuralFreshStageRun
import WUP.GeneralTomography.StructuralFreshStageCharge
import WUP.GeneralTomography.StructuralFreshDepth
import WUP.GeneralTomography.StructuralFreshSum
import WUP.GeneralTomography.StructuralFreshH5Execution

/-! # H.5. Fresh search with sharp gate count on the executed protocol

The finite program specializes its branches to measurement and coin prefixes.
The bit bound counts execution, including the measured work wires. Program
description size and the time to generate the static branch tree are separate.
-/

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def structuralFreshWidth (n M S k_q : ℕ) (ε : ℝ) : ℝ :=
  (sharpFreshBatchSize M k_q ε : ℝ) * n + M +
    150000 * (S : ℝ) + 272600000 * paperLog ((M : ℝ) / ε)

def structuralFreshDepth (n M S k_q : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ)^144 * ((2^k_q : ℕ) : ℝ)^2 * (paperLog ((M : ℝ) / ε))^6 *
    (structuralFreshWidth n M S k_q ε + (M : ℝ))

def structuralFreshCopies (M k_q : ℕ) (ε : ℝ) : ℝ :=
  let q : ℕ := 2 ^ k_q
  (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
    (q : ℝ)^2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)

def structuralFreshGates (fsk : FiniteSynthSpec) (n M S k_q : ℕ) (ε : ℝ) : ℝ :=
  let d := fsk.polyDeg
  let L := paperLog (max 2 ((M : ℝ) * ((n+1 : ℕ) : ℝ) * S / ε))
  freshStageChargeC fsk (freshShotGateConst fsk) * ((2^k_q : ℕ) : ℝ)^2 *
    8398080000000 * (50 : ℝ)^(d+4) *
    ((M : ℝ)^2 * S / ε + (M : ℝ) * n / ε^2) * L^(2*d+14)

private lemma structuralFreshBudget_lt {M k_q : ℕ} {ε : ℝ}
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

theorem structuralFreshTreeRun {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (s : (j : Fin (peelingLevels ε)) →
      FreshLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) :
    ∃ t : FreshTree n (sharpFreshBatchSize M k_q ε) (Fin (peelingLevels ε) → PeelingSigns M),
      t.BoundsR (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) ∧
      ∀ ρ, tvDist (t.law ρ) (freshIdealProcessOfRealized hM hkq O fsk C (fun j => (s j).base) ρ)
        ≤ 1 / (20 * (M : ℝ)^2) := by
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
  obtain ⟨t,hb,htv⟩ := freshTree_compose (B := sharpFreshBatchSize M k_q ε)
    hM hkq hkq_le O fsk C (fun j => (s j).base) copies gates depth Q hQ (by
      intro j hist k σ
      let l := J - 1 - j.val
      let K := peelingK M k_q j.val l
      have hK : 1 ≤ K := Nat.pow_pos (by norm_num : 0 < 2)
      have hKB : K ≤ sharpFreshBatchSize M k_q ε := by
        simpa only [one_mul] using sharpFreshBatchSize_ge M k_q ε j
      have hX := peelingX_ge_bounds M l
      obtain ⟨hN,ha,P,U,tr,hP,hU1,hU,hb',htv'⟩ :=
        freshTree_stage (s j) hM q (peelingX M l) (Nat.le_self_pow (by omega) 2)
          hX.2.2 (by have := hX.2.1; omega) hKB (peelingMidAt j.val hist) (peelingDelta M k_q j.val l)
          k.val σ (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
          (structuralFreshBudget_lt hM hkq hkq_le j)
      have hg := structural_fresh_stage_charge fsk _ (freshShotGateConst_pos fsk)
        (stageTVBudget M k_q ε j) hM hS hK hε0 hU1 hP hU (s j).hgate_coh ha hN
      let b := (s j).base
      let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
      have hw : (K : ℝ) * n + M + 2000 * ((A : ℝ) + P) ≤ Q := by
        have hkn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKB) (Nat.cast_nonneg (α := ℝ) n)
        have hp' := hP.trans (mul_le_mul_of_nonneg_left
          (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j) (by norm_num))
        change (A : ℝ) ≤ _ at ha
        dsimp only [Q, structuralFreshWidth]
        linarith only [hkn, hp', ha]
      refine ⟨tr,hb'.mono (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)) hg hw ?_,htv'⟩
      exact mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) (Nat.cast_nonneg _))
  refine ⟨t,hb.mono ?_ ?_ le_rfl ?_,htv⟩
  · obtain ⟨_,hc,_⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
      freshL2EngineSpec_of_feedbackInfo.hC_fresh
    refine le_trans (le_of_eq ?_) hc
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · exact structural_fresh_gates_sum_le hM hS hε0 hε1 hMeps2 hkq hkq_le d cst
      (freshStageChargeC_ge_one fsk _)
  · exact structural_fresh_depth_sum_le hM hε0 hε1 hMeps2 hkq hkq_le Q hQ



/-- The terminal branch performs the strict comparison on its exact ideal estimate.
At equality it preserves the old sign. The approximated field only enters shot TV. -/
lemma structuralFresh_tie {M : ℕ} (σ : PeelingSigns M) (v : Fin M → ℝ) (i : Fin M)
    (hi : v i = 1 / 4) : nextPeelingSigns σ v i = σ i := by
  simp [nextPeelingSigns, hi]

open Classical in
/-- Single-run H.5 for the finite circuit input. The law, every worst-case
execution cost and the fixed output alphabet refer to the same program. -/

theorem thm_structuralFresh_H5 {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let B := sharpFreshBatchSize M k_q ε
    let D := ⌊structuralFreshDepth n M S k_q ε⌋₊
    let W := D + M * J + 1
    (B : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 /
      (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    ∃ (s : (j : Fin J) → FreshLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (P : RealizedProtocol n B 2 D W) (decode : Fin (2 ^ W) → Fin J → PeelingSigns M),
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
  intro fsk J q B D W
  constructor
  · have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
    have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q from hq2)
    have hp := Real.logb_pos one_lt_two hq'
    exact nat_sup_cast_le _ (by positivity)
      (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
        freshL2EngineSpec_of_feedbackInfo.hC_fresh).1
  let s := fun j => Classical.choice (compiled_peeling_level_sampler_fresh hM haS hS
    hε0 hε1 hMeps2 hkq hkq_le fsk C O hO hO_zb j)
  obtain ⟨t,hb,htv⟩ := structuralFreshTreeRun hM hS hε0 hε1 hMeps2 hkq hkq_le fsk C O s
  have ho : Fintype.card (Fin J → PeelingSigns M) ≤ 2 ^ (M * J) := by
    simp only [PeelingSigns, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_mul, le_refl]
  obtain ⟨P,decode,hc,hg,hq,hbit,hlaw⟩ := t.execute hb.bounds ho
  refine ⟨s,P,decode,(Nat.cast_le.mpr hc).trans (Nat.floor_le hb.copies),
    (Nat.cast_le.mpr hg).trans (Nat.floor_le hb.gates),
    (Nat.cast_le.mpr hq).trans (Nat.floor_le hb.width), ?_, ?_⟩
  · dsimp only [W]; push_cast at hbit ⊢; exact hbit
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




/-- For fixed circuit size and accuracy the actual H.5 gate envelope is
little-o of the cubic-q envelope along q = M = 2^k. -/
theorem structuralFresh_diagonal {n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let M : ℕ := 2 ^ k
      structuralFreshGates fsk n M S k ε <
        A * (M : ℝ) ^ 3 * ((M : ℝ)^2 * S / ε + (M : ℝ) * n / ε ^ 2) := by
    let d := 2 * fsk.polyDeg + 14
    let H := freshStageChargeC fsk (freshShotGateConst fsk) * 8398080000000 * (50 : ℝ)^(fsk.polyDeg+4)
    have hH : 0 ≤ H := by
      have := freshStageChargeC_ge_one fsk (freshShotGateConst fsk)
      dsimp only [H]; positivity
    let B₀ : ℝ := paperLog (max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    have hB0_ge1 : 1 ≤ B₀ := paperLog_ge_one _
    let C_pre := H * B₀ ^ d / A
    have hC_nn : 0 ≤ C_pre := by dsimp only [C_pre]; positivity
    obtain ⟨k₀, hk₀1, hk₀⟩ := h5_poly_lt_two_pow C_pre hC_nn d
    refine ⟨k₀, hk₀1, fun k hk => ?_⟩
    intro M
    let q := M
    let L_gate := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε))
    have hM_eq : (M : ℝ) = (2 : ℝ) ^ k := by dsimp only [M]; push_cast; rfl
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k := hM_eq
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hB_arg : 1 ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hL_le : L_gate ≤ B₀ * ((k : ℝ) + 1) := by
      have harg_le : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) ≤
          (2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
        rw [hM_eq]
        refine max_le ?_ ?_
        · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ≤ max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_left _ _
          nlinarith
        · have h1 : ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤ max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_right _ _
          calc (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε
              = (2 : ℝ) ^ k * (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by ring
            _ ≤ (2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
      have hlog : L_gate ≤ (k : ℝ) + B₀ := by
        calc L_gate ≤ paperLog ((2 : ℝ) ^ k * max 2 (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) :=
              paperLog_mono (by positivity) harg_le
          _ ≤ paperLog ((2 : ℝ) ^ k) + B₀ :=
              paperLog_mul_le_add (one_le_pow₀ (by norm_num)) (by linarith [le_max_left (2 : ℝ) (((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)])
          _ ≤ (k : ℝ) * paperLog (2 : ℝ) + B₀ := by
              have hk1 : 1 ≤ k := le_trans hk₀1 hk
              linarith [paperLog_pow_le (a := (2 : ℝ)) (by norm_num) hk1]
          _ = (k : ℝ) + B₀ := by rw [paperLog_two_eq_one]; ring
      nlinarith only [hlog, hB0_ge1, Nat.cast_nonneg (α := ℝ) k]
    have hL_pow : L_gate ^ d ≤ B₀ ^ d * ((k : ℝ) + 1) ^ d := by
      calc L_gate ^ d ≤ (B₀ * ((k : ℝ) + 1)) ^ d :=
            pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hL_le _
        _ = B₀ ^ d * ((k : ℝ) + 1) ^ d := mul_pow _ _ _
    have hfac_lt : H * L_gate ^ d < A * (q : ℝ) := by
      calc _ ≤ H * (B₀ ^ d * ((k : ℝ) + 1) ^ d) := mul_le_mul_of_nonneg_left hL_pow hH
           _ = A * (C_pre * ((k : ℝ) + 1) ^ d) := by dsimp only [C_pre]; field_simp [hA.ne']
           _ < A * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left (hk₀ k hk) hA
           _ = A * (q : ℝ) := by rw [hq_eq]
    have hpos_core : 0 < (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by rw [hq_eq]; positivity
      have hM_pos : (0 : ℝ) < (M : ℝ) := by rw [hM_eq]; positivity
      have h1 : 0 < (M : ℝ) ^ 2 * (S : ℝ) / ε := by positivity
      have h2 : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 := by positivity
      have h3 : 0 < (M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 := by linarith
      positivity
    calc structuralFreshGates fsk n M S k ε =
            (H * L_gate ^ d) * ((q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * S / ε + (M : ℝ) * n / ε ^ 2)) := by
              dsimp only [structuralFreshGates,H,L_gate,d,q,M]; ring
      _ < (A * (q : ℝ)) * ((q : ℝ) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) :=
            mul_lt_mul_of_pos_right hfac_lt hpos_core
      _ = A * (q : ℝ) ^ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by ring

end WUP.GeneralTomography
