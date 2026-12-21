import WUP.GeneralTomography.StructuralFreshCompose
import WUP.GeneralTomography.StructuralFreshPhysical
import WUP.GeneralTomography.StructuralFreshStage
import WUP.GeneralTomography.StructuralFreshSampler

/-! # A physical fresh stage, including its feedback tree -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem freshTree_stage {n M a S k_q j l B : ℕ} {ε : ℝ}
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hK : peelingK M k_q j l ≤ B)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let K := peelingK M k_q j l
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let B_tot := (fp.g + 1) * fp.s * fp.B
    let L_tot := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let b := s.base
    let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
    let H := 2 * b.w_idx.length + 2 * b.q_M + 2 ^ b.q_M * 2 ^ b.q_D * (108 * (b.q_M + b.q_D) + 96)
    (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 ∧
    (A : ℝ) ≤ 75 * ((S : ℝ) + 452 * paperLog ((M : ℝ) / ε)) ∧
    ∃ (P : ℕ) (L : ℝ) (t : FreshTree n B (PeelingSigns M)),
      let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
      (P : ℝ) ≤ 2048 * L_tot ∧ 1 ≤ L ∧ L ≤ 2 ^ 140 * L_tot ∧
      t.BoundsR ((B_tot : ℝ)*K)
        (B_tot*(freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A))) Q
        (B_tot*(Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ∧
      ∀ ρ, tvDist (t.law ρ)
        (freshIdealStageLaw hM q X hq2 hXM hX2 b.V_real b.hV_u b.z p_mid Δ k σ ρ) ≤ ξ_stage := by
  intro K η fp B_tot L_tot b A H
  let V := b.V_real
  let hV := b.hV_u
  let z := b.z
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
    mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
  constructor
  · have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
      0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
      (by exact_mod_cast hXM) (by exact_mod_cast hX2)
      (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
      (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
    refine hthm.trans ?_
    have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
      rw [one_mul, one_div, inv_inv]
    rw [hinv]
    have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have := paperLog_ge_one (X : ℝ); positivity
    have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
      le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hC hfac
    simpa [mul_assoc, paperLog] using hmul
  have hc := s.hcoh_effect 0 0 (by omega) (stageAccTable z p_mid Δ k σ)
    (stageAccTable_le_one z p_mid Δ k σ) true
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_zero, mul_zero, add_zero] using hc.2.1
  obtain ⟨P,hP,hP',hfield,hL,hL',hpow⟩ := freshStage_field_budget hM hq2 hX2 hξ hξ1
  let T := fp.g * fp.s
  let N_ab := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
  let c_μ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
  let C_ab := max 256 (4 * c_μ ^ 2)
  let L_ab := paperLog ((M * N_ab : ℕ) : ℝ)
  let L := 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9
  let G := freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A)
  let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
  have hG : 0 ≤ G := by
    have := freshShotGateConst_pos fsk
    have : 1 ≤ L := hL
    dsimp only [G]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨t,hb,htv⟩ := structuralFreshStage hM q X hq2 hXM hX2 V hV z p_mid Δ k σ
    ξ_stage hξ hξ1 G Q Q hG hQ hQ (B := B) (by
      intro i h hab
      let spec := freshFeedbackSpec tests (X : ℝ) η 1
      let past := spec.yPastOfPrefix (Nat.le_of_lt i.isLt) h
      let pred := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
        (fun r a' => if hr : r.val < i.val then past ⟨r.val,hr⟩ a' else 0) i
      have hu := freshStepU_mul_sqrtB_le hq2 hX2 i
      have hf := freshFeedback_preabort_field_le hM hq2 hX2 tests hξ i h hab
      have hen : ∀ a', ‖(E a').mat‖ ≤ 1 := fun a' => by
        have hh : ‖((1 / 2 : ℝ) • E a').mat‖ ≤ 1 / 2 := (hop a').2.2.1
        rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hh
        linarith only [hh]
      obtain ⟨_,_,_,hs,hB,_,_,_,_,_,_⟩ := freshParams_peeling_bounds hq2 hX2
      have ht : 0 < B_tot := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hs) hB
      have hx : ξ_stage / (2 * (B_tot : ℝ)) ≤ 1 := by
        have ht' : (1 : ℝ) ≤ B_tot := by exact_mod_cast ht
        rw [div_le_one (by positivity)]
        linarith only [hξ1, ht']
      obtain ⟨tr,hb',htv'⟩ := freshTree_shot fsk hM s.hqM_le b.hqM_eq hK
        b.e_s s.e_coh_wire s.hAlign s.addrEmb b.yEmb b.w_idx
        (padAccTable M s.hqM_le (stageAccTable z p_mid Δ k σ)) E hen tests
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).1)
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).2)
        hc.2.2 hu.1 (decide (i.val = 0)) pred hP hu.2.1 hfield hL hf.1
        (by positivity) hx hpow (by simp only [decide_eq_true_eq]; exact hf.2)
      refine ⟨tr,hb',?_⟩
      intro ρ
      have ht' := htv' ρ
      simp only [decide_eq_true_eq] at ht'
      exact ht')
  exact ⟨P,L,t,hP',hL,hL',hb,htv⟩

end WUP.GeneralTomography

