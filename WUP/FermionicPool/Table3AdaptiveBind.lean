import WUP.FermionicPool.Table3AdaptivePure

noncomputable section
namespace WUP.FermionicPool.Table3Schedule
open WUP.Foundations CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 1000000

private lemma eventExpect {X Y A : Type} [Fintype X] [Fintype Y]
    (μ : ProbDistribution X) (ν : ProbDistribution Y) (f : X → A) (g : Y → A)
    {ε : ℝ} (he : ∀ E : A → Prop, |probEvent μ (fun x => E (f x)) -
      probEvent ν (fun y => E (g y))| ≤ ε)
    (u : A → ℝ) (h0 : ∀ a, 0 ≤ u a) (h1 : ∀ a, u a ≤ 1) :
    |probExpect μ (fun x => u (f x)) - probExpect ν (fun y => u (g y))| ≤ ε := by
  let S := Set.range (Sum.elim f g)
  let : Fintype S := (Set.finite_range (Sum.elim f g)).fintype
  let F : X → S := fun x => ⟨f x, Sum.inl x, rfl⟩
  let G : Y → S := fun y => ⟨g y, Sum.inr y, rfl⟩
  let p := probMap F μ
  let q := probMap G ν
  let R : S → Prop := fun a => (q a : ℝ) ≤ (p a : ℝ)
  let E : A → Prop := fun a => ∃ h : a ∈ S, R ⟨a,h⟩
  have hR : ∀ a : S, E a.val ↔ R a := fun a => ⟨fun ⟨_,h⟩ => h, fun h => ⟨_,h⟩⟩
  have eq : ∀ {Z : Type} [Fintype Z] (π' : ProbDistribution Z) (w : Z → S),
      probEvent (probMap w π') R = probEvent π' (fun z => E (w z).val) := by
    intro Z inst π' w
    rw [probEvent_eq_expect, probExpect_map, probEvent_eq_expect]
    exact congrArg (probExpect _) (funext fun z => by simp only [hR])
  have hd : tvDist p q = probEvent p R - probEvent q R := by
    rw [tvDist_eq_pos_part, probEvent, probEvent, ← Finset.sum_sub_distrib]
  have ht : tvDist p q ≤ ε := by
    rw [hd, eq μ F, eq ν G]
    convert (abs_le.mp (he E)).2 using 1 <;> congr 2 <;> apply Subsingleton.elim
  have hh := (probExpect_sub_le_tvDist p q (fun a => u a.val)
    (fun a => h0 a.val) (fun a => h1 a.val)).trans ht
  simp only [p, q, probExpect_map] at hh
  exact hh

variable {n B D p N M T N' M' T' : ℕ} {A Out : Type}
    {P : CostedBatchProtocol (QubitVec n) A B} {I : AdaptiveBatchProtocol (QubitVec n) A B}

theorem ShotTreeSound.mono (h : ShotTreeSound D p N M T P I)
    (hn : N ≤ N') (hm : M ≤ M') (ht : T ≤ T') :
    ShotTreeSound D p N' M' T' P I := by
  obtain ⟨hp,hc,hq,ho,hw,he⟩ := h
  refine ⟨hp, fun τ => (hc τ).trans hn, hq, ho, fun τ => (hw τ).trans ?_,
    fun ρ E _ => (he ρ E).trans ?_⟩
  · exact Nat.add_le_add (Nat.mul_le_mul hn
      (Nat.add_le_add_left (realizedShotBitOpsCap_mono_obs hm) _)) ht
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) (by positivity)

theorem ShotTreeSound.bind (h : ShotTreeSound D p N M T P I)
    {K : A → CostedBatchProtocol (QubitVec n) Out B}
    {J : A → AdaptiveBatchProtocol (QubitVec n) Out B}
    (hk : ∀ a, ShotTreeSound D p N' M' T' (K a) (J a)) :
    ShotTreeSound D p (N+N') (max M M') (T+T') (costedBind P K) (protocolBind I J) := by
  obtain ⟨hp,hc,hq,ho,hw,he⟩ := h.mono le_rfl (le_max_left M M') le_rfl
  refine ⟨hp.bindCosted _ (fun a => (hk a).1),
    costedBind_transcriptCopies_le _ _ hc (fun a => (hk a).2.1),
    fun τ => (costedBind_transcriptPeakQubits_le _ _ hq (fun a => (hk a).2.2.1) τ).trans
      (max_le le_rfl le_rfl),
    fun τ => Nat.eq_zero_of_le_zero (costedBind_transcriptOracleCalls_le _ _
      (fun t => (ho t).le) (fun a t => ((hk a).2.2.2.1 t).le) τ), ?_, ?_⟩
  · intro τ
    refine (costedBind_transcriptWork_le _ _ hw
      (fun a => ((hk a).mono le_rfl (le_max_right M M') le_rfl).2.2.2.2.1) τ).trans ?_
    rw [add_mul]; omega
  · intro ρ E _
    let s := AdaptiveBatchProtocol.iidSupply (B := B) ρ
    let f : A → ℝ := fun a => probEvent ((K a).transcriptLaw s) (fun t => E (transcriptOut t))
    let g : A → ℝ := fun a => probEvent ((J a).transcriptLaw s)
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
    let μ := I.transcriptLaw s
    have htv := eventExpect (P.transcriptLaw s) μ P.transcriptOut I.transcriptOut
      (fun E => he ρ E) f (fun _ => probEvent_nonneg _ _) (fun _ => probEvent_le_one _ _)
    have hi : |probExpect μ (fun t => f (I.transcriptOut t)) -
        probExpect μ (fun t => g (I.transcriptOut t))| ≤ (N' : ℝ) * shotSlack n D p := by
      rw [← probExpect_sub]
      unfold probExpect
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ t, (μ t : ℝ) * ((N' : ℝ) * shotSlack n D p) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg μ t)]
          apply mul_le_mul_of_nonneg_left _ (prob_nonneg μ t)
          simpa only [shotSlack, mul_assoc] using (hk (I.transcriptOut t)).2.2.2.2.2 ρ E
        _ = _ := by rw [← Finset.sum_mul, μ.normalized, one_mul]
    rw [costedBind_probEvent_out, probEvent_protocolBind]
    refine (abs_sub_le _ _ _).trans ((add_le_add htv hi).trans ?_)
    simp only [Nat.cast_add, add_mul, shotSlack, mul_assoc, le_refl]

end WUP.FermionicPool.Table3Schedule
