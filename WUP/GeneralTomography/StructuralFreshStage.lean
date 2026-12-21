import WUP.GeneralTomography.StructuralFreshCell
import WUP.GeneralTomography.StructuralFreshH5Bind
import WUP.GeneralTomography.SharpFreshH5Core

/-! Fresh-shot repetition and adaptive feedback with pathwise resource bounds. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000
namespace FreshTree
variable {n B : ℕ} {C G Q D : ℝ}

/-- Realize the independent product by repeated calls on disjoint fresh copies. -/
theorem exists_repeat {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T : FreshTree n B α} (h : T.BoundsR C G Q D) (m : ℕ) :
    ∃ U : FreshTree n B (Fin m → α), U.BoundsR (m*C) (m*G) Q (m*D) ∧
      ∀ ρ, U.law ρ = probProdPi (fun _ : Fin m => T.law ρ) := by
  induction m with
  | zero =>
    refine ⟨.halt Fin.elim0, ⟨by trivial, by simp, by simp, h.width, by simp⟩, ?_⟩
    intro ρ
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [law, ProbDistribution.constant, probProdPi_apply]
  | succ m ih =>
    obtain ⟨U, hu, hlub⟩ := ih
    let e : α × (Fin m → α) → Fin (m+1) → α := fun p => Fin.cons p.1 p.2
    refine ⟨(T.bind fun a => U.map (Prod.mk a)).map e, ?_, ?_⟩
    · convert (h.bind (f := fun a => U.map (Prod.mk a)) (fun a => hu.map (Prod.mk a))).map e using 1 <;>
        push_cast <;> ring
    intro ρ
    rw [law_map, law_bind_pair, hlub]
    ext x
    rw [probMap_apply, probProdPi_apply, Fin.prod_univ_succ]
    have hf : Finset.univ.filter (fun p : α × (Fin m → α) => e p = x) =
        {(x 0, fun i : Fin m => x i.succ)} := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hh
        exact ⟨by simpa [e] using congrFun hh 0, funext fun i => by simpa [e] using congrFun hh i.succ⟩
      · rintro ⟨rfl,rfl⟩
        funext i
        cases i using Fin.cases <;> simp [e]
    rw [hf, Finset.sum_singleton, probBind_apply, probProdPi_apply]

open WUP.FeedbackInfo in
theorem exists_path {α : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    [∀ j, Nonempty (α j)] (m : ℕ) (count : ℕ → ℕ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (K : MState (QubitVec n) → ∀ j, DepPrefix α j → ProbDistribution (α j))
    (hK : ∀ j, j < m → ∀ p : DepPrefix α j,
      ∃ T : FreshTree n B (α j), T.BoundsR (count j*C) (count j*G) Q (count j*D) ∧
        ∀ ρ, T.law ρ = K ρ j p) :
    let N := ∑ j ∈ Finset.range m, count j
    ∃ U : FreshTree n B (DepPrefix α m), U.BoundsR (N*C) (N*G) Q (N*D) ∧
      ∀ ρ, U.law ρ = depPathLaw (K ρ) m := by
  induction m with
  | zero =>
    exact ⟨.halt (), ⟨by trivial, by positivity, by positivity, hQ, by positivity⟩, fun _ => rfl⟩
  | succ m ih =>
    have hne : ∀ j, Nonempty (DepPrefix α j) := by
      intro j
      induction j with
      | zero => exact ⟨()⟩
      | succ j hj => exact ⟨(Classical.choice hj, Classical.arbitrary _)⟩
    have := hne m
    obtain ⟨U, hu, hlu⟩ := ih (fun j hj => hK j (Nat.lt_succ_of_lt hj))
    choose F hF hlF using hK m (Nat.lt_succ_self m)
    refine ⟨U.bind (fun a => (F a).map (Prod.mk a)), ?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.cast_add, add_mul, add_mul, add_mul]
      exact hu.bind (fun a => (hF a).map (Prod.mk a))
    intro ρ
    change ((U.bind (fun a => (F a).map (Prod.mk a))).law ρ) = probBind (depPathLaw (K ρ) m) (K ρ m)
    rw [law_bind_pair, hlu]
    exact congrArg (probBind _) (funext fun p => hlF p ρ)

end FreshTree

open Classical in
theorem freshTree_feedback {n K R : ℕ} {C G Q D : ℝ} {Out : Type}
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
    ∃ U : FreshTree n R Out, U.BoundsR (N*C) (N*G) Q (N*D) ∧ ∀ ρ,
      tvDist (U.law ρ) ((protoMapOut f (S.estProto u_star)).protocolLaw (ρ ⊗ᴹ^ K)) ≤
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
  refine ⟨U.map (f ∘ S.hHat u_star), ?_, ?_⟩
  · unfold N
    rw [Fin.sum_univ_eq_sum_range (fun j => S.B_nat j)]
    exact hU.map _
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

theorem structuralFreshStage {n M K D : ℕ} {W_anc : Type}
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
        t.BoundsR ((B_tot : ℝ)*K) (B_tot*G) Q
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
    obtain ⟨t, ht, hl⟩ := freshTree_feedback (R := B) S
      (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true)
      (freshAborted S C_ab L_ab) (freshAborted_mono S C_ab L_ab) (nextPeelingSigns σ)
      (Nat.cast_nonneg K) hG hQ (show 0 ≤ Dbit + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g) by positivity)
      (fun _ => ξ_shot) (fun _ => hξ_shot_pos.le)
      (fun j h hab => freshCellShot hM tests X η G Q Dbit ξ_shot j _ (hshot j h hab))
    refine ⟨t, by rw [hnat] at ht; exact ht, ?_⟩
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
