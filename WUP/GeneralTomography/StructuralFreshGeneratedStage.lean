import WUP.GeneralTomography.StructuralFreshSchedule
import WUP.GeneralTomography.StructuralFreshPublicShot
import WUP.GeneralTomography.StructuralFreshPublicReport
import WUP.GeneralTomography.StructuralFreshPublicPrecision
import WUP.GeneralTomography.StructuralFreshPublicAbort
import WUP.GeneralTomography.StructuralFreshFieldConverter

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding FreshPredict
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

lemma publicRunAbort {M K n q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n)) (C L b : ℕ) :
    let η := 1/(64*(q:ℝ))
    let fp := WUP.FeedbackInfo.freshParams X η 1 true
    let S := freshFeedbackSpec tests X η 1
    let w := wordBits fp.r fp.g fp.B fp.kX fp.aStar b
    ∀ t (ht : t ≤ fp.g * fp.s + 1) (h : WUP.FeedbackInfo.DepPrefix S.StepOut t),
      runAbort S w C L h = freshAborted S C L t ht h := by
  intro η fp S w t ht h
  obtain ⟨hN,hg,hgr,_,hB,_⟩ := freshParams_peeling_bounds hq hX
  refine runAbort_spec S (hg.trans hgr) hB ?_ ?_ ?_ ?_ ht h _ _ (by positivity)
  · intro j i
    change (if j = 0 then fp.N else fp.N) = 1
    split <;> exact hN
  · intro j i
    change (if j.val = 0 then (1:ℝ) else 1) = 1
    split <;> rfl
  · apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := w))
    change 256+fp.r+fp.g*WUP.InfoGain.rotStep fp.r 1+stride fp.r fp.B ≤ w
    unfold w wordBits
    omega
  · intro j i
    let a := WUP.FeedbackInfo.freshStepExp X η 1 true
    have ha : a j ≤ fp.aStar + fp.g := by
      change (if j = 0 then fp.aStar + fp.g else fp.aStar + (fp.g - 1 - (j-1)/fp.s)) ≤ _
      split
      · exact le_rfl
      · exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _
    change 2 * 2^(fp.kX + 1 + a j) < (2:ℕ)^w
    rw [← pow_succ']
    apply Nat.pow_lt_pow_right (by decide)
    unfold w wordBits
    omega

def publicStageTree {n M a S k_q j l B : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (hK : peelingK M k_q j l ≤ B)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (acc : Fin M → Fin (2^s.base.q_D) → ℕ) (den : ℕ) : FreshTree n B (PeelingSigns M) :=
  let K := peelingK M k_q j l
  let η := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let b := s.base
  let V := b.V_real
  let hV := b.hV_u
  let z := b.z
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
    mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
  let P := publicPrecision M q X den
  let sch := freshSchedule X q
  let N := publicN M (sch.g * sch.s) den
  let C0 := publicC fp.B fp.s
  let L0 := publicL M N
  let U := publicV fp.B C0 L0
  let R := publicBound fp.B fp.s C0 L0
  let spec := freshFeedbackSpec tests X η 1
  let w := wordBits fp.r fp.g fp.B fp.kX fp.aStar (P+1)
  let cv := fieldConverter hq2 hX2 tests
  let T := publicRecordTree spec (fun _ _ h => runAbort spec w C0 L0 h)
    (fun i h => cellTree hM tests X η i (publicShot s hK acc P U R (sch.stepExp i.val)
      (cv.run (P+1) i h).1 (cv.run (P+1) i h).2))
  T.map (FreshExpr.reportOnRecord spec fp.aStar σ)

theorem freshGeneratedStage {n M a S k_q j l B : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hK : peelingK M k_q j l ≤ B)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (acc : Fin M → Fin (2^s.base.q_D) → ℕ)
    (hacc : acc = stageAccTable s.base.z p_mid Δ k σ)
    (den : ℕ) (hden : 1 / ξ_stage = den)
    (W : ℕ) (hw : ∀ (P : ℕ) (L : ℝ),
      let Z := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
      1 ≤ P → (P : ℝ) ≤ 2048 * Z → 1 ≤ L → L ≤ 2 ^ 140 * Z → FreshWorkOK M q X P L W) :
    let fsk := unconditionalFiniteSynthSpec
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
    let P := publicPrecision M q X den
    let t := publicStageTree s hM q X hq2 hX2 hK p_mid Δ k σ acc den
    ∃ L : ℝ,
      let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
      (P : ℝ) ≤ 2048 * L_tot ∧ 1 ≤ L ∧ L ≤ 2 ^ 140 * L_tot ∧
      FreshWorkOK M q X P L W ∧
      ReportsFrom K q X σ t ((B_tot : ℝ)*K)
        (B_tot*(freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A))) Q
        (B_tot*(Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ∧
      ∀ ρ, tvDist (t.law ρ)
        (freshIdealStageLaw hM q X hq2 hXM hX2 b.V_real b.hV_u b.z p_mid Δ k σ ρ) ≤ ξ_stage := by
  intro fsk K η fp B_tot L_tot b A H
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
  intro P t
  obtain ⟨hP,hP',hL4,hpow4⟩ := publicPrecision_spec hM hq2 hX2 hξ hξ1 den hden
  let T := fp.g * fp.s
  let sch := freshSchedule X q
  have hsched := freshSchedule_eq X q (by omega)
  let N_ab := publicN M (sch.g * sch.s) den
  have hn : N_ab = (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊ := by
    have hd : 1 ≤ den := by
      have hd' : 0 < (den:ℝ) := hden ▸ (by positivity : 0 < 1 / ξ_stage)
      exact_mod_cast hd'
    have he : 1 / (den:ℝ) = ξ_stage := by rw [← hden]; simp
    unfold N_ab sch
    rw [publicN_eq hM hd, he, hsched.2.2.1, hsched.2.2.2.2.1]
  let C_ab := publicC fp.B fp.s
  let L_ab := publicL M N_ab
  let U := publicV fp.B C_ab L_ab
  let R := publicBound fp.B fp.s C_ab L_ab
  let L := (R : ℝ)
  obtain ⟨hu1,hr1,hu4,hr4⟩ := public_limits hM hq2 hX2 ξ_stage
  rw [← hn] at hu1 hr1 hu4 hr4 hL4 hpow4
  have hfield : 1 ≤ (U : ℝ) := by exact_mod_cast hu1
  have hL : 1 ≤ L := by unfold L; exact_mod_cast hr1
  have hL' : L ≤ 2 ^ 140 * L_tot := hr4.trans hL4
  have hpow : (M : ℝ) * U * L / (ξ_stage / (2 * (B_tot : ℝ))) ≤ (2:ℝ)^P := by
    refine le_trans ?_ hpow4
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hu4 (Nat.cast_nonneg _)) hr4 (Nat.cast_nonneg _)
        (by positivity)) (by positivity)
  let spec := freshFeedbackSpec tests (X : ℝ) η 1
  let w := wordBits fp.r fp.g fp.B fp.kX fp.aStar (P+1)
  have heq := publicRunAbort hq2 hX2 tests C_ab L_ab (P+1)
  have hwork := hw P L hP hP' hL hL'
  let G := freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A)
  let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
  have hG : 0 ≤ G := by
    have := freshShotGateConst_pos fsk
    have : 1 ≤ L := hL
    dsimp only [G]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨hb,htv⟩ := publicReportingStage hM q X hq2 hXM hX2 V hV z p_mid Δ k σ
    ξ_stage hξ hξ1 C_ab L_ab G Q Q hG hQ hQ (B := B)
    (by
      intro hR ω
      refine (le_of_eq ?_).trans (public_abort_prob_le hM hq2 hX2 tests hR hξ ω)
      rw [probEvent_eq_expect, probEvent_eq_expect]
      unfold probExpect
      refine Finset.sum_congr rfl fun rec _ => ?_
      exact congrArg₂ (· * ·) rfl (by dsimp only [L_ab]; simp only [hn]; congr 1))
    (fun _ h => runAbort spec w C_ab L_ab h) heq
    (fun i h => publicShot s hK acc P U R (sch.stepExp i.val)
      ((fieldConverter hq2 hX2 tests).run (P+1) i h).1
      ((fieldConverter hq2 hX2 tests).run (P+1) i h).2) (by
      intro i h hab
      rw [heq _ (Nat.le_of_lt i.isLt)] at hab
      let past := spec.yPastOfPrefix (Nat.le_of_lt i.isLt) h
      let pred := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
        (fun r a' => if hr : r.val < i.val then past ⟨r.val,hr⟩ a' else 0) i
      have hu := freshStepU_mul_sqrtB_le hq2 hX2 i
      have hf0 := public_preabort_field_le hM hq2 hX2 tests hξ i h
      dsimp only at hf0
      rw [← hn] at hf0
      have hf := hf0 hab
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
      let cv := fieldConverter hq2 hX2 tests
      obtain ⟨_hwit,hb',htv'⟩ := publicShot_spec s hK acc P U R
        (sch.stepExp i.val)
        (cv.run (P+1) i h).1 (cv.run (P+1) i h).2 hM E hen tests
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).1)
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).2)
        (by rw [hacc]; exact hc.2.2)
        (by unfold sch; rw [freshSchedule_stepExp _ _ _ (by omega)]; rfl) hu.1 (decide (i.val = 0)) pred hP hu.2.1 hfield hL hf.1
        (by positivity) hx hpow (by simp only [decide_eq_true_eq]; exact hf.2)
        (by simp only [decide_eq_true_eq]; exact (cv.spec (P+1) i h).1)
        (by simp only [decide_eq_true_eq]; exact (cv.spec (P+1) i h).2)
        hwork i.val (freshSchedule_stepExp _ _ _ (by omega))
      refine ⟨hb',?_⟩
      intro ρ
      have ht' := htv' ρ
      simp only [decide_eq_true_eq] at ht'
      exact ht')
  exact ⟨L,hP',hL,hL',hwork,hb,htv⟩

end WUP.GeneralTomography
