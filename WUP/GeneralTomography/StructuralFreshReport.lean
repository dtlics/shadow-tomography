import WUP.GeneralTomography.StructuralFreshH5Terminal
import WUP.GeneralTomography.StructuralFreshStage

/-! # Uniform terminal report on the sampled records -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FreshExpr
open WUP.InfoGain WUP.FeedbackInfo
variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}

def reportMachine (S : StateIndepFeedbackSpec d r g M B γ) (a : ℕ) :=
  let L := reportCost r g (rotStep r γ) B M a
  let m := frame g (rotStep r γ) B M
  batch (M+L) m L (fun i => report S i a) M

def reportOnRecord (S : StateIndepFeedbackSpec d r g M B γ) (a : ℕ)
    (σ : PeelingSigns M) (h : FullHistory S) : PeelingSigns M :=
  let L := reportCost r g (rotStep r γ) B M a
  let m := frame g (rotStep r γ) B M
  let st := sramInitState (M+L+1) m L (inputTape S h σ L)
  extract (M := M) (L := L) (execSRam (reportMachine S a) (fun _ => false) st).1

theorem reportMachine_spec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (a : ℕ) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    sramMaxCoins (reportMachine S a) = 0 ∧
    sramWorstBitOps (reportMachine S a) ≤ M * (L * unitCost m L) ∧
    ∀ σ, reportOnRecord S a σ = nextPeelingSigns σ ∘ S.hHat ((1 / 2 : ℝ)^a) := by
  intro L m
  have hs := execute_signs hg hgr hγ0 hγ1 hb S hN a
  refine ⟨hs.1,hs.2.1,?_⟩
  intro σ
  funext h i
  have hin := reportsInput_init S hN h σ (M+L+1) L (by unfold L reportCost; omega)
  have hi := (hs.2.2 h σ).2 _ hin (fun _ => false) i
  dsimp only [reportOnRecord,extract,Function.comp_apply]
  change decide (((execSRam (reportMachine S a) (fun _ => false)
    (sramInitState (M+L+1) m L (inputTape S h σ L))).1.regs (slot (M+L) i.val)).val = 1) = _
  exact (congrArg (fun z : ℕ => decide (z = 1)) hi).trans (by simp)

end FreshExpr

/-- A stage emits the result of a single record-independent program on its sampled
history. The measured record tree and its path bounds are part of this witness. -/
def ReportsFrom {n R M : ℕ} (K q X : ℕ) (σ : PeelingSigns M)
    (t : FreshTree n R (PeelingSigns M)) (C G Q D : ℝ) : Prop :=
  let η := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  ∃ tests : Fin M → QuantumTest (Fin K → QubitVec n),
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let L := FreshExpr.reportCost fp.r fp.g fp.s fp.B M fp.aStar
    let m := FreshExpr.frame fp.g fp.s fp.B M
    ∃ U : FreshTree n R (FreshExpr.FullHistory S),
      U.BoundsR C G Q D ∧
      t = U.map (FreshExpr.reportOnRecord S fp.aStar σ) ∧
      sramMaxCoins (FreshExpr.reportMachine S fp.aStar) = 0 ∧
      sramWorstBitOps (FreshExpr.reportMachine S fp.aStar) ≤ M * (L * FreshExpr.unitCost m L) ∧
      ∀ h, FreshExpr.reportOnRecord S fp.aStar σ h =
        nextPeelingSigns σ (S.hHat (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true) h)

open Classical in
theorem freshTree_feedback_records {n K R : ℕ} {C G Q D : ℝ} {Out : Type}
    [Fintype Out] [DecidableEq Out] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec (Fin K → QubitVec n) r g M B γ) (u_star : ℝ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (hab_mono : ∀ (t : ℕ) (ht : t + 1 ≤ g * WUP.InfoGain.rotStep r γ + 1) h y,
      aborted t (Nat.le_of_succ_le ht) h = true → aborted (t + 1) ht (h, y) = true)

    (f : (Fin M → ℝ) → Out)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (ξ_shot : Fin (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
    (hξ_nn : ∀ k, 0 ≤ ξ_shot k)
    (hshot : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut k.val),
      aborted k.val (Nat.le_of_lt k.isLt) h = false →
      ∃ t : FreshTree n R (S.ShotVal k.val), t.BoundsR C G Q D ∧ ∀ ρ,
      tvDist (t.law ρ) ((S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw
        (ρ ⊗ᴹ^ K)) ≤ ξ_shot k) :
    let T := g * WUP.InfoGain.rotStep r γ
    let N := ∑ j : Fin (T+1), S.B_nat j
    ∃ U : FreshTree n R (FreshExpr.FullHistory S), U.BoundsR (N*C) (N*G) Q (N*D) ∧ ∀ ρ,
      tvDist ((U.map (f ∘ S.hHat u_star)).law ρ) ((protoMapOut f (S.estProto u_star)).protocolLaw (ρ ⊗ᴹ^ K)) ≤
      probEvent (S.toFeedbackProtocol (ρ ⊗ᴹ^ K)).stepLaw (fun rec => aborted (T + 1) le_rfl rec = true) +
        ∑ k : Fin (T + 1), (S.B_nat k.val : ℝ) * ξ_shot k := by
  classical
  intro T N
  let defaultShot : ∀ j, S.ShotVal j := fun j q => (false, ⟨0, S.hM_shot j q⟩)
  have : ∀ j, Nonempty (S.ShotVal j) := fun j => ⟨defaultShot j⟩
  have : ∀ j, Nonempty (S.StepOut j) := fun j => ⟨fun _ => defaultShot j⟩
  let A : ∀ j, WUP.FeedbackInfo.DepPrefix S.StepOut j → FreshTree n R (S.ShotVal j) :=
    fun j h => if hj : j < T+1 then
      if hab : aborted j (Nat.le_of_lt hj) h = false then (hshot ⟨j,hj⟩ h hab).choose
      else .halt (defaultShot j)
    else .halt (defaultShot j)
  have hA : ∀ j h, (A j h).BoundsR C G Q D := by
    intro j h
    unfold A
    split_ifs with hj hab
    · exact (hshot ⟨j,hj⟩ h hab).choose_spec.1
    all_goals exact ⟨by trivial, hC, hG, hQ, hD⟩
  let kernel : MState (QubitVec n) → ∀ j, WUP.FeedbackInfo.DepPrefix S.StepOut j →
      ProbDistribution (S.StepOut j) :=
    fun ρ j h => probProdPi (fun _ : Fin (S.B_nat j) => (A j h).law ρ)
  obtain ⟨U, hU, hlU⟩ := FreshTree.exists_path (α := S.StepOut) (T+1) S.B_nat hC hG hQ hD kernel
    (fun j _ h => FreshTree.exists_repeat (hA j h) (S.B_nat j))
  refine ⟨U, ?_, ?_⟩
  · unfold N
    rw [Fin.sum_univ_eq_sum_range (fun j => S.B_nat j)]
    exact hU
  intro ρ
  let ω := ρ ⊗ᴹ^ K
  have hid_eq : (protoMapOut f (S.estProto u_star)).protocolLaw ω =
      probMap (f ∘ S.hHat u_star) (S.recordProto.protocolLaw ω) := by
    have hcomp_map : ∀ {α β γ' : Type} (g₁ : α → β) (g₂ : β → γ') (P : AdaptiveBatchProtocol (Fin K → QubitVec n) α 1),
        protoMapOut g₂ (protoMapOut g₁ P) = protoMapOut (g₂ ∘ g₁) P := by
      intro α β γ' g₁ g₂ P; induction P with
      | halt _ => rfl
      | step _ _ _ _ _ _ ih =>
          change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoMapOut g₂ (protoMapOut g₁ _)) = _
          congr 1; funext y; exact ih y
    unfold StateIndepFeedbackSpec.estProto AdaptiveBatchProtocol.protocolLaw
    rw [hcomp_map, outputLaw_protoMapOut]

  rw [FreshTree.law_map, hlU, hid_eq, S.protocolLaw_recordProto ω]
  refine (tvDist_pushforward_le _ _ _).trans ?_
  let Good : (t : ℕ) → WUP.FeedbackInfo.DepPrefix S.StepOut t → Prop := fun t h =>
    if ht : t ≤ T + 1 then aborted t ht h = false else False
  let ε_nat : ℕ → ℝ := fun t => if ht : t < T + 1 then (S.B_nat t : ℝ) * ξ_shot ⟨t, ht⟩ else 0
  have hmain := tvDist_depPathLaw_abort_le
    (K_comp := kernel ρ)
    (K_id := (S.toFeedbackProtocol ω).stepKernel)
    Good
    (fun t h y hG => by
      dsimp only [Good] at hG ⊢
      by_cases ht1 : t + 1 ≤ T + 1
      · simp only [ht1, ↓reduceDIte] at hG
        have ht0 : t ≤ T + 1 := Nat.le_of_succ_le ht1
        simp only [ht0, ↓reduceDIte]
        cases hab : aborted t ht0 h
        · rfl
        · exfalso; have := hab_mono t ht1 h y hab; rw [this] at hG; exact Bool.noConfusion hG
      · simp only [ht1, ↓reduceDIte] at hG)
    ε_nat
    (fun t => by
      dsimp only [ε_nat]
      by_cases ht : t < T + 1
      · simp only [ht, ↓reduceDIte]; exact mul_nonneg (Nat.cast_nonneg _) (hξ_nn ⟨t, ht⟩)
      · simp only [ht, ↓reduceDIte]; exact le_rfl)
    (T + 1)
    (fun t ht h hG => by
      have hle : t ≤ T + 1 := Nat.le_of_lt ht
      dsimp only [Good] at hG
      simp only [hle, ↓reduceDIte] at hG

      have htv : tvDist ((A t h).law ρ)
          ((S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix hle h)).protocolLaw ω) ≤ ξ_shot ⟨t, ht⟩ := by
        unfold A
        rw [dite_eq_left ht, dite_eq_left hG]
        exact (hshot ⟨t,ht⟩ h hG).choose_spec.2 ρ
      dsimp only [kernel, ε_nat]
      rw [dite_eq_left ht]
      have hid_k : (S.toFeedbackProtocol ω).stepKernel t h =
          probProdPi (fun _ : Fin (S.B_nat t) =>
            (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix hle h)).protocolLaw ω) := by
        unfold WUP.FeedbackInfo.FeedbackProtocol.stepKernel
        have ht' : t < g * WUP.InfoGain.rotStep r γ + 1 := ht
        simp only [ht', ↓reduceDIte]
        congr 1; funext _
        exact (S.protocolLaw_oneShotProto ⟨t, ht'⟩ (S.yPastOfPrefix hle h) ω).symm
      rw [hid_k]
      exact (tvDist_probProdPi_fin_le _ _).trans
        ((Finset.sum_le_sum fun _ _ => htv).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])))
  refine hmain.trans_eq ?_
  congr 1
  · rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    refine Finset.sum_congr rfl fun rec _ => ?_
    congr 1
    dsimp only [Good]
    simp only [le_rfl, ↓reduceDIte]
    cases aborted (T + 1) le_rfl rec <;> simp
  · rw [← Fin.sum_univ_eq_sum_range ε_nat]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ε_nat]; rw [dite_eq_left k.isLt]

theorem structuralReportingStage {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (_hξ1 : ξ_stage < 1) (G Q Dbit : ℝ) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hD : 0 ≤ Dbit) {B : ℕ} :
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
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    (∀ (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut j.val),
      freshAborted S C_ab L_ab j.val (Nat.le_of_lt j.isLt) h = false →
        ∃ t : FreshTree n B (QubitVec (M * 1)), t.BoundsR K G Q Dbit ∧
          ∀ ρ, tvDist (t.law ρ) ((S.shotPOVM j (S.yPastOfPrefix (Nat.le_of_lt j.isLt) h)).measure
            (ρ ⊗ᴹ^ K)) ≤ ξ_shot) →
      ∃ t : FreshTree n B (PeelingSigns M),
        ReportsFrom K q X σ t ((B_tot : ℝ)*K) (B_tot*G) Q
          (B_tot*(Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ∧
        ∀ ρ, tvDist (t.law ρ) (freshIdealStageLaw hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ρ) ≤ ξ_stage := by
    classical
    intro E hE_bd hop tests η fp T S B_tot ξ_shot N_ab c_μ C_ab L_ab hshot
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
    obtain ⟨t, ht, hl⟩ := freshTree_feedback_records (R := B) S
      (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true)
      (freshAborted S C_ab L_ab) (freshAborted_mono S C_ab L_ab) (nextPeelingSigns σ)
      (Nat.cast_nonneg K) hG hQ (show 0 ≤ Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g) by positivity)
      (fun _ => ξ_shot) (fun _ => hξ_shot_pos.le)
      (fun j h hab => freshCellShot hM tests X η G Q Dbit ξ_shot j _ (hshot j h hab))
    obtain ⟨_, hg, hgr, _, hb, _⟩ := freshParams_peeling_bounds hq2 hX2
    have hN : ∀ j i, S.N_cnt j i = 1 := by

      intro j i
      change (if j = 0 then fp.N else fp.N) = 1
      rw [ite_self]
      exact (freshParams_peeling_bounds hq2 hX2).1
    have hs := FreshExpr.reportMachine_spec hg hgr zero_lt_one le_rfl hb S hN fp.aStar
    rw [hnat] at ht
    refine ⟨t.map (FreshExpr.reportOnRecord S fp.aStar σ),
      ⟨tests,t,ht,rfl,hs.1,hs.2.1,fun h => congrFun (hs.2.2 σ) h⟩,?_⟩
    rw [hs.2.2 σ]
    intro ρ
    let ω := ρ ⊗ᴹ^ K
    refine (hl ρ).trans ?_
    have hab_le : probEvent (S.toFeedbackProtocol ω).stepLaw
        (fun rec => freshAborted S C_ab L_ab (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl rec = true) ≤
        ξ_stage / 2 := by
      refine (le_of_eq ?_).trans (freshFeedback_hoeffding_abort_prob_le hM hq2 hX2 tests hR_norm hξ ω)
      rw [probEvent_eq_expect, probEvent_eq_expect]
      unfold probExpect
      refine Finset.sum_congr rfl fun rec _ => ?_
      exact congrArg₂ (· * ·) rfl (by dsimp only; congr 1)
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

