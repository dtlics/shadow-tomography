import WUP.GeneralTomography.CompiledSpace
import WUP.GeneralTomography.StructuralSpaceH8Bind
import WUP.GeneralTomography.SharpFreshH5Core

/-! Fresh-shot repetition and adaptive feedback with pathwise resource bounds. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

open Classical
set_option maxHeartbeats 2000000
namespace TreeOps
open ResetFreshTree
variable {n B : ℕ} {C G Q D : ℝ}

/-- Realize the independent product by repeated calls on disjoint fresh copies. -/
theorem exists_repeat {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T : ResetFreshTree n B α} (h : T.BoundsR C G Q D) (m : ℕ) :
    ∃ U : ResetFreshTree n B (Fin m → α), U.BoundsR (m*C) (m*G) Q (m*D) ∧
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
      ∃ T : ResetFreshTree n B (α j), T.BoundsR (count j*C) (count j*G) Q (count j*D) ∧
        ∀ ρ, T.law ρ = K ρ j p) :
    let N := ∑ j ∈ Finset.range m, count j
    ∃ U : ResetFreshTree n B (DepPrefix α m), U.BoundsR (N*C) (N*G) Q (N*D) ∧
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

end TreeOps

open Classical in
theorem resetTree_feedback {n K R : ℕ} {C G Q D : ℝ} {Out : Type}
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
      ∃ t : ResetFreshTree n R (S.ShotVal k.val), t.BoundsR C G Q D ∧ ∀ ρ,
      tvDist (t.law ρ) ((S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw
        (ρ ⊗ᴹ^ K)) ≤ ξ_shot k) :
    let T := g * WUP.InfoGain.rotStep r γ
    let N := ∑ j : Fin (T+1), S.B_nat j
    ∃ U : ResetFreshTree n R Out, U.BoundsR (N*C) (N*G) Q (N*D) ∧ ∀ ρ,
      tvDist (U.law ρ) ((protoMapOut f (S.estProto u_star)).protocolLaw (ρ ⊗ᴹ^ K)) ≤
      probEvent (S.toFeedbackProtocol (ρ ⊗ᴹ^ K)).stepLaw (fun rec => aborted (T + 1) le_rfl rec = true) +
        ∑ k : Fin (T + 1), (S.B_nat k.val : ℝ) * ξ_shot k := by
  classical
  intro T N
  let defaultShot : ∀ j, S.ShotVal j := fun j q => (false, ⟨0, S.hM_shot j q⟩)
  have : ∀ j, Nonempty (S.ShotVal j) := fun j => ⟨defaultShot j⟩
  have : ∀ j, Nonempty (S.StepOut j) := fun j => ⟨fun _ => defaultShot j⟩
  let A : ∀ j, WUP.FeedbackInfo.DepPrefix S.StepOut j → ResetFreshTree n R (S.ShotVal j) :=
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
  obtain ⟨U, hU, hlU⟩ := TreeOps.exists_path (α := S.StepOut) (T+1) S.B_nat hC hG hQ hD kernel
    (fun j _ h => TreeOps.exists_repeat (hA j h) (S.B_nat j))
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

  rw [ResetFreshTree.law_map, hlU, hid_eq, S.protocolLaw_recordProto ω]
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


end WUP.GeneralTomography

