import WUP.GeneralTomography.StructuralFreshRecordTree
import WUP.GeneralTomography.StructuralFreshReport

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding WUP.FeedbackInfo
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
open Classical in
theorem publicReportingStage {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (_hξ1 : ξ_stage < 1) (C_ab L_ab G Q Dbit : ℝ) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hD : 0 ≤ Dbit) {B : ℕ} :
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    (∀ (_hr : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2) (ω : MState (Fin K → QubitVec n)),
      probEvent (S.toFeedbackProtocol ω).stepLaw
        (fun rec => freshAborted S C_ab L_ab (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl rec = true) ≤
        ξ_stage / 2) →
    ∀ (abort : (t : ℕ) → DepPrefix S.StepOut t → Bool),
    (∀ (t : ℕ) (ht : t ≤ T + 1) (h : DepPrefix S.StepOut t),
      abort t h = freshAborted S C_ab L_ab t ht h) →
    ∀ (shot : ∀ (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1)),
      DepPrefix S.StepOut j.val → FreshTree n B (QubitVec (M * 1))),
    (∀ (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut j.val),
      abort j.val h = false →
        (shot j h).BoundsR K G Q Dbit ∧
          ∀ ρ, tvDist ((shot j h).law ρ) ((S.shotPOVM j (S.yPastOfPrefix (Nat.le_of_lt j.isLt) h)).measure
            (ρ ⊗ᴹ^ K)) ≤ ξ_shot) →
      let U := publicRecordTree S (fun t _ => abort t)
        (fun j h => cellTree hM tests X η j (shot j h))
      let t := U.map (FreshExpr.reportOnRecord S fp.aStar σ)
      ReportsFrom K q X σ t ((B_tot : ℝ)*K) (B_tot*G) Q
          (B_tot*(Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ∧
        ∀ ρ, tvDist (t.law ρ) (freshIdealStageLaw hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ρ) ≤ ξ_stage := by
    classical
    intro E hE_bd hop tests η fp T S B_tot ξ_shot hprob abort heq shot hshot t out
    have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    obtain ⟨_, hg1, _, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
    have hB_tot_pos : 0 < B_tot := by positivity
    have hξ_shot_pos : 0 < ξ_shot := by positivity
    have hnat : ∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), S.B_nat j.val = B_tot := by
      rw [Fin.sum_univ_eq_sum_range (fun t => S.B_nat t), Finset.sum_range_succ']
      have h0 : S.B_nat 0 = fp.s * fp.B := by simp [StateIndepFeedbackSpec.B_nat]; rfl
      have hp : ∀ t, S.B_nat (t + 1) = fp.B := fun t => by simp [StateIndepFeedbackSpec.B_nat]; rfl
      simp_rw [h0, hp, Finset.sum_const, Finset.card_range, smul_eq_mul]
      change fp.g * fp.s * fp.B + fp.s * fp.B = (fp.g + 1) * fp.s * fp.B; ring
    have habort : (fun t (_ : t ≤ T + 1) => abort t) = freshAborted S C_ab L_ab :=
      funext fun t => funext fun ht => funext fun h => heq t ht h
    have hmono := freshAborted_mono S C_ab L_ab
    change ∀ t (ht : t + 1 ≤ T + 1) h y,
      freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true →
      freshAborted S C_ab L_ab (t+1) ht (h,y) = true at hmono
    rw [← habort] at hmono
    obtain ⟨ht, hl⟩ := publicTree_feedback_records (R := B) S
      (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true)
      (fun t _ => abort t) hmono (nextPeelingSigns σ)
      (Nat.cast_nonneg K) hG hQ (show 0 ≤ Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g) by positivity)
      (fun _ => ξ_shot) (fun _ => hξ_shot_pos.le)
      (fun j h => cellTree hM tests X η j (shot j h))
      (fun j h hab => cellTree_spec hM tests X η G Q Dbit ξ_shot j _ (shot j h)
        (hshot j h hab).1 (hshot j h hab).2)
    obtain ⟨_, hg, hgr, _, hb, _⟩ := freshParams_peeling_bounds hq2 hX2
    have hN : ∀ j i, S.N_cnt j i = 1 := by

      intro j i
      change (if j = 0 then fp.N else fp.N) = 1
      rw [ite_self]
      exact (freshParams_peeling_bounds hq2 hX2).1
    have hs := FreshExpr.reportMachine_spec hg hgr zero_lt_one le_rfl hb S hN fp.aStar
    rw [hnat] at ht
    refine ⟨
      ⟨tests,t,ht,rfl,hs.1,hs.2.1,fun h => congrFun (hs.2.2 σ) h⟩,?_⟩
    unfold out
    rw [hs.2.2 σ]
    intro ρ
    let ω := ρ ⊗ᴹ^ K
    refine (hl ρ).trans ?_
    have hab_le : probEvent (S.toFeedbackProtocol ω).stepLaw
        (fun rec => freshAborted S C_ab L_ab (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl rec = true) ≤
        ξ_stage / 2 := by
      exact hprob hR_norm ω
    rw [← habort] at hab_le
    have hsum_B : ∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), (S.B_nat j.val : ℝ) * ξ_shot = ξ_stage / 2 := by
      rw [← Finset.sum_mul]
      have hBsum : (∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), (S.B_nat j.val : ℝ)) = (B_tot : ℝ) := by
        exact_mod_cast hnat
      rw [hBsum]
      dsimp only [ξ_shot]
      have hBt_ne : (B_tot : ℝ) ≠ 0 := by positivity
      field_simp [hBt_ne]
    rw [hsum_B]
    linarith [hab_le]
end WUP.GeneralTomography


