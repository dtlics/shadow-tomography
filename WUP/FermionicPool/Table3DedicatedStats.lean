import WUP.FermionicPool.Table3DedicatedBase

/-! Stage-one reliability. The original row-two analysis gives control
    of the optimal candidate and the number of badly estimated candidates.
    We retain that intermediate event to allow finite rounding afterwards. -/
noncomputable section
namespace WUP.FermionicPool.Dedicated
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000

private lemma transcriptOut_protocolBind' {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (Q₁ : AdaptiveBatchProtocol d O₁ B) (Q₂ : O₁ → AdaptiveBatchProtocol d O₂ B)
    (tq : AdaptiveBatchProtocol.Transcript (protocolBind Q₁ Q₂)) :
    ∃ (t1 : AdaptiveBatchProtocol.Transcript Q₁)
      (t2 : AdaptiveBatchProtocol.Transcript (Q₂ (AdaptiveBatchProtocol.transcriptOut t1))),
      AdaptiveBatchProtocol.transcriptOut tq = AdaptiveBatchProtocol.transcriptOut t2 := by
  induction Q₁ with
  | halt o => exact ⟨PUnit.unit, tq, rfl⟩
  | step _ _ _ _ _ next ihQ =>
    rcases tq with ⟨y, tq'⟩
    obtain ⟨t1, t2, heq⟩ := ihQ y tq'
    exact ⟨⟨y, t1⟩, t2, heq⟩

private lemma transcriptOut_protocolMap' {d O₁ O₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : O₁ → O₂) (Q : AdaptiveBatchProtocol d O₁ B)
    (tq : AdaptiveBatchProtocol.Transcript (protocolMap f Q)) :
    ∃ t1 : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptOut tq = f (AdaptiveBatchProtocol.transcriptOut t1) := by
  induction Q with
  | halt o => exact ⟨PUnit.unit, rfl⟩
  | step _ _ _ _ _ next ihQ =>
    rcases tq with ⟨y, tq'⟩
    obtain ⟨t1, heq⟩ := ihQ y tq'
    exact ⟨⟨y, t1⟩, heq⟩

private lemma transcriptOut_protocol_eq' {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : AdaptiveBatchProtocol d Out B} (he : P = Q)
    (tP : AdaptiveBatchProtocol.Transcript P) :
    ∃ tQ : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptOut tP = AdaptiveBatchProtocol.transcriptOut tQ := by
  subst he; exact ⟨tP, rfl⟩

private lemma transcriptOut_protocolSeqFin_coord' {d Out : Type} [Fintype d] [DecidableEq d] {B r : ℕ}
    (P : Fin r → AdaptiveBatchProtocol d Out B)
    (ts : AdaptiveBatchProtocol.Transcript (protocolSeqFin P)) (j : Fin r) :
    ∃ tj : AdaptiveBatchProtocol.Transcript (P j),
      AdaptiveBatchProtocol.transcriptOut tj = (AdaptiveBatchProtocol.transcriptOut ts) j := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    change AdaptiveBatchProtocol.Transcript
      (protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
        (protocolSeqFin fun k => P k.succ)) at ts
    change ∃ tj : AdaptiveBatchProtocol.Transcript (P j),
      AdaptiveBatchProtocol.transcriptOut tj =
        (AdaptiveBatchProtocol.transcriptOut
          (P := protocolBind (P 0) fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀)
            (protocolSeqFin fun k => P k.succ)) ts) j
    obtain ⟨t0, tm, hm_eq⟩ := transcriptOut_protocolBind' (P 0)
      (fun x₀ => protocolMap (Fin.cons (α := fun _ => Out) x₀) (protocolSeqFin (fun k => P k.succ))) ts
    obtain ⟨trest, hr_eq⟩ := transcriptOut_protocolMap'
      (Fin.cons (α := fun _ => Out) (AdaptiveBatchProtocol.transcriptOut t0))
      (protocolSeqFin (fun k => P k.succ)) tm
    refine Fin.cases ?_ ?_ j
    · exact ⟨t0, by rw [hm_eq, hr_eq]; simp⟩
    · intro j'
      obtain ⟨tj', hj'⟩ := ih (fun k => P k.succ) trest j'
      exact ⟨tj', by rw [hm_eq, hr_eq]; simp [hj']⟩

private lemma candidate_component_mem_allSupps' {n : ℕ} {isOcc : Fin n → Bool}
    (c : ExcitationCandidate n isOcc) {p : Fin (2 * n) × Finset (Fin (2 * n))}
    (hp : p ∈ c.components) :
    p.2 ∈ singletonsAt n p.1 ∪ (triplesAt n p.1).image (insert p.1) := by
  rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
  rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
  have hi_eq : p.1 = i' := (Prod.mk.inj hEq).1.symm
  have hT_eq : p.2 = T := (Prod.mk.inj hEq).2.symm
  rcases Finset.mem_image.mp hTw with ⟨j₀, _, rfl⟩
  rw [hi_eq, hT_eq]
  rcases c.wordSupp_card_two_or_four j₀ with h2 | h4
  · apply Finset.mem_union_left
    have hc1 : ((c.wordSupp j₀).erase i').card = 1 := by rw [Finset.card_erase_of_mem hi'T, h2]
    rcases Finset.card_eq_one.mp hc1 with ⟨j, hj⟩
    have hji : j ≠ i' := fun heq => by
      have := Finset.notMem_erase i' (c.wordSupp j₀)
      rw [hj, ← heq] at this; exact this (Finset.mem_singleton_self j)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
    rw [← Finset.insert_erase hi'T, hj]
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨(c.wordSupp j₀).erase i', ?_, Finset.insert_erase hi'T⟩
    rw [triplesAt_mem_iff]
    exact ⟨by rw [Finset.card_erase_of_mem hi'T, h4], Finset.notMem_erase i' _⟩

private lemma pairsSel_stage2_cov_of_B0_le' {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n))
    {ε L : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) (_hLn : L < (n : ℝ))
    (hl_gt : 1 / 32 < H.commonWeight i / ε) (hl_le : H.commonWeight i / ε ≤ L)
    (ρ : MState (QubitVec n)) (bEst : Finset (Fin (2 * n)) → ℝ)
    (r_i Tcap : ℕ)
    (hTcap : (50000 * L ^ 2) * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤ (Tcap : ℝ))
    (hB0_le : ((singletonsAt n i ∪ (triplesAt n i).image (insert i)).filter
      (fun T => (ε / (32 * H.commonWeight i)) ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)).card ≤
      Nat.floor (L ^ 4 / (n : ℝ))) :
    let hn1 : 1 ≤ n := by omega
    let ηi := ε / (32 * H.commonWeight i)
    let h := L ^ 4 / (n : ℝ)
    let Ssing := (singletonsAt n i).filter (fun T => ηi ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
    Ssing.card ≤ Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n) ∧
    ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
      e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card := by
  classical
  intro hn1 ηi h Ssing Strip
  have hui : 0 < H.commonWeight i := by
    have h1 := (lt_div_iff₀ hε).mp hl_gt; linarith
  have hη0 : 0 < ηi := div_pos hε (mul_pos (by norm_num) hui)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_nn : 0 ≤ h := div_nonneg (pow_nonneg (by linarith) 4) hn_pos.le
  have hfl_le : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hh_nn
  have hη_inv : 1 / ηi ^ 2 ≤ 1024 * L ^ 2 := by
    dsimp only [ηi]
    rw [one_div, div_pow, inv_div]
    have h1 : (32 * H.commonWeight i) ^ 2 / ε ^ 2 = 1024 * (H.commonWeight i / ε) ^ 2 := by ring
    rw [h1]
    have hsq : (H.commonWeight i / ε) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hui.le hε.le) hl_le 2
    linarith
  let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let B0 := allSupps.filter (fun T => ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)
  constructor
  · let Sgood := Ssing.filter (fun T => ηi ^ 2 / 4 ≤ (H.componentZ ρ i T) ^ 2)
    let Sbad := Ssing.filter (fun T => (H.componentZ ρ i T) ^ 2 < ηi ^ 2 / 4)
    have hsplit : Ssing.card ≤ Sgood.card + Sbad.card := by
      have hsub : Ssing ⊆ Sgood ∪ Sbad := by
        intro T hT
        by_cases hg : ηi ^ 2 / 4 ≤ (H.componentZ ρ i T) ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hg⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, not_le.mp hg⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hgood_le : Sgood.card ≤ Nat.floor (4 / ηi ^ 2) := by
      have hanti : ∀ T₁ ∈ Sgood, ∀ T₂ ∈ Sgood, T₁ ≠ T₂ →
          majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
        intro T₁ h1 T₂ h2 hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 with ⟨j₂, hj₂, rfl⟩
        have hne1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
        have hne_j : j₁ ≠ j₂ := fun heq => hne (by rw [heq])
        have hinter : ({i, j₁} ∩ {i, j₂} : Finset (Fin (2 * n))) = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2 | h2⟩
            · exact h1
            · exact h1
            · exact h2
            · exact False.elim (hne_j (h1.symm.trans h2))
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        refine majoranaWord_even_anticomm (Or.inl ?_) ?_
        · rw [Finset.card_pair hne1.symm]; exact ⟨1, rfl⟩
        · rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩
      have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i Sgood hanti
      have hlow : (Sgood.card : ℝ) * (ηi ^ 2 / 4) ≤ ∑ T ∈ Sgood, (H.componentZ ρ i T) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun T hT => (Finset.mem_filter.mp hT).2
      have hle : (Sgood.card : ℝ) ≤ 4 / ηi ^ 2 := by
        rw [le_div_iff₀ (pow_pos hη0 2)]; linarith only [hlow, hsum]
      exact Nat.le_floor hle
    have hbad_le : Sbad.card ≤ min (Nat.floor h) (2 * n) := by
      refine le_min ?_ ?_
      · have hsub : Sbad ⊆ B0 := by
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTsing, hz_lt⟩
          rcases Finset.mem_filter.mp hTsing with ⟨hTs, hb_gt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hTs, ?_⟩
          have hdiff : ηi ^ 2 / 4 < bEst T - (H.componentZ ρ i T) ^ 2 := by linarith
          exact hdiff.trans_le (le_abs_self _)
        exact (Finset.card_le_card hsub).trans hB0_le
      · exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
          (card_singletonsAt_le n i)
    omega
  · let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
    refine halving_schedule_coverage Strip pick (α_frac := 1 / (25000 * L ^ 2))
      (by positivity) (fun w => pickHeavyExplicit_subset hn1 (triplesAt n i) Strip w) ?_ Tcap r_i ?_
    · intro w hw
      let Tgood := Strip.filter (fun e => ηi ^ 2 / 4 ≤ (H.componentZ ρ i (insert i e)) ^ 2)
      let Tbad := Strip.filter (fun e => (H.componentZ ρ i (insert i e)) ^ 2 < ηi ^ 2 / 4)
      let F := triplesAt n i
      let mw := fun e => if e ∈ Strip then w e else 0
      have hmw : ∀ e ∈ F, 0 ≤ mw e := by
        intro e _
        unfold mw
        split <;> [exact hw e ‹_›; exact le_rfl]
      have hW_eq : ∑ e ∈ pick w, w e = maxGreedyMatchingWeight hn1 F mw :=
        pickHeavyExplicit_weight_eq hn1 F Strip w
      set W := maxGreedyMatchingWeight hn1 F mw
      have hW_nn : 0 ≤ W := maxGreedyMatchingWeight_nonneg hn1 F mw hmw
      have hsum_split : ∑ e ∈ Strip, w e ≤ ∑ e ∈ Tgood, w e + ∑ e ∈ Tbad, w e := by
        have hdisj : Disjoint Tgood Tbad := by
          rw [Finset.disjoint_left]; intro e h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        have hunion : Tgood ∪ Tbad = Strip := by
          ext e; simp only [Tgood, Tbad, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hg : ηi ^ 2 / 4 ≤ (H.componentZ ρ i (insert i e)) ^ 2
            · exact Or.inl ⟨h, hg⟩
            · exact Or.inr ⟨h, not_le.mp hg⟩
        rw [← hunion, Finset.sum_union hdisj]
      have hgood_w : ∑ e ∈ Tgood, w e ≤ 24576 * L ^ 2 * W := by
        have hlem := explicitTripleBound hn1 i Strip (Finset.filter_subset _ _) w hw H ρ
        rw [show pickHeavyExplicit hn1 (triplesAt n i) Strip = pick from rfl, hW_eq] at hlem
        have hlow : (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e ≤ ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 := by
          calc (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e
              = ∑ e ∈ Tgood, w e * (ηi ^ 2 / 4) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
            _ ≤ ∑ e ∈ Tgood, w e * (H.componentZ ρ i (insert i e)) ^ 2 :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp he).2 (hw e (Finset.mem_filter.mp he).1)
            _ ≤ ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun e he _ => mul_nonneg (hw e he) (sq_nonneg _))
        have hdiv : ∑ e ∈ Tgood, w e ≤ 24 * (1 / ηi ^ 2) * W := by
          have h1 : (ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e ≤ 6 * W := hlow.trans hlem
          have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ηi))
          have hs1 : (4 / ηi ^ 2) * ((ηi ^ 2 / 4) * ∑ e ∈ Tgood, w e) = ∑ e ∈ Tgood, w e := by
            field_simp [hη0.ne']
          have hs2 : (4 / ηi ^ 2) * (6 * W) = 24 * (1 / ηi ^ 2) * W := by ring
          linarith only [hmul, hs1, hs2]
        have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_inv (by norm_num : (0 : ℝ) ≤ 24)) hW_nn
        linarith only [hdiv, hmul2]
      have hbad_card : Tbad.card ≤ Nat.floor h := by
        have hinj : Tbad.card ≤ B0.card := by
          refine Finset.card_le_card_of_injOn (insert i) ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heStrip, hz_lt⟩
            rcases Finset.mem_filter.mp heStrip with ⟨heT, hb_gt⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ heT), ?_⟩
            have hdiff : ηi ^ 2 / 4 < bEst (insert i e) - (H.componentZ ρ i (insert i e)) ^ 2 := by linarith
            exact hdiff.trans_le (le_abs_self _)
          · intro e₁ h1 e₂ h2 heq
            have hni1 : i ∉ e₁ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
            have hni2 : i ∉ e₂ := (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
            have := congrArg (fun s => s.erase i) heq
            simpa [Finset.erase_insert hni1, Finset.erase_insert hni2] using this
        exact hinj.trans hB0_le
      have hbad_w : ∑ e ∈ Tbad, w e ≤ 40 * L ^ 2 * W := by
        obtain ⟨Pbad, hPbad_num⟩ := triples_partition_sqrt_nm hn1 Tbad
          (fun e he => (triplesAt_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1)
        have hpart_sum : ∑ e ∈ Tbad, w e = ∑ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e := by
          have hdisj_g : ∀ g₁ g₂ : Fin Pbad.numGroups, g₁ ≠ g₂ → Disjoint (Pbad.group g₁) (Pbad.group g₂) := by
            intro g₁ g₂ hne
            rw [Finset.disjoint_left]; intro e h1 h2
            obtain ⟨_, _, huniq⟩ := Pbad.covers e (Pbad.group_sub g₁ h1)
            exact hne ((huniq g₁ h1).trans (huniq g₂ h2).symm)
          have hunion_g : (Finset.univ : Finset (Fin Pbad.numGroups)).biUnion Pbad.group = Tbad := by
            ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨g, hg⟩; exact Pbad.group_sub g hg
            · intro he; obtain ⟨g, hg, _⟩ := Pbad.covers e he; exact ⟨g, hg⟩
          conv_lhs => rw [← hunion_g]
          rw [Finset.sum_biUnion (fun g₁ _ g₂ _ hne => hdisj_g g₁ g₂ hne)]
        have hgrp_le : ∀ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e ≤ 2 * W := by
          intro g
          let v := Pbad.vertex g
          have hsub_v : Pbad.group g ⊆ Strip.filter (fun e => v ∈ e) := by
            intro e he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Pbad.group_sub g he)).1,
              (Pbad.group_matching g e he e he).1⟩
          have hdisj_v : ∀ e₁ ∈ Pbad.group g, ∀ e₂ ∈ Pbad.group g, e₁ ≠ e₂ →
              Disjoint (e₁.erase v) (e₂.erase v) := by
            intro e₁ h1 e₂ h2 hne
            have hinter := (Pbad.group_matching g e₁ h1 e₂ h2).2.2 hne
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
            have hmem : x ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
            rw [hinter, Finset.mem_singleton] at hmem
            exact hxv hmem
          have hsub : Pbad.group g ⊆ F.filter (fun e => v ∈ e) := by
            intro e he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hsub_v he)).1).1,
              (Finset.mem_filter.mp (hsub_v he)).2⟩
          have happrox := greedyMatchingAt_half_approx F (fun e he => (triplesAt_mem_iff.mp he).1)
            mw hmw v (Pbad.group g) hsub hdisj_v
          have hle_W := sum_greedyMatchingAt_le_max hn1 F mw v
          have heq : ∑ e ∈ Pbad.group g, w e = ∑ e ∈ Pbad.group g, mw e :=
            Finset.sum_congr rfl (fun e he => by simp only [mw, (Finset.mem_filter.mp (hsub_v he)).1, ite_true])
          rw [heq]
          linarith only [happrox, hle_W]
        have hnum_le : (Pbad.numGroups : ℝ) ≤ 20 * L ^ 2 := by
          have hnh : (n : ℝ) * (Tbad.card : ℝ) ≤ L ^ 4 := by
            have hc : (Tbad.card : ℝ) ≤ h := (by exact_mod_cast hbad_card : (Tbad.card : ℝ) ≤ (Nat.floor h : ℝ)).trans hfl_le
            have hmul := mul_le_mul_of_nonneg_left hc hn_pos.le
            have hsimp : (n : ℝ) * h = L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
            linarith only [hmul, hsimp]
          calc (Pbad.numGroups : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (Tbad.card : ℝ)) := hPbad_num
            _ ≤ 20 * Real.sqrt (L ^ 4) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnh) (by norm_num)
            _ = 20 * L ^ 2 := by
                rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
        rw [hpart_sum]
        calc ∑ g : Fin Pbad.numGroups, ∑ e ∈ Pbad.group g, w e
            ≤ ∑ _g : Fin Pbad.numGroups, (2 * W) := Finset.sum_le_sum fun g _ => hgrp_le g
          _ = (Pbad.numGroups : ℝ) * (2 * W) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (20 * L ^ 2) * (2 * W) := mul_le_mul_of_nonneg_right hnum_le (by linarith)
          _ = 40 * L ^ 2 * W := by ring
      have htot : ∑ e ∈ Strip, w e ≤ 25000 * L ^ 2 * W := by
        have hnn : 0 ≤ L ^ 2 * W := mul_nonneg (sq_nonneg L) hW_nn
        linarith only [hsum_split, hgood_w, hbad_w, hnn]
      rw [hW_eq, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 25000 * L ^ 2)]
      linarith only [htot]
    · have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
        have h1 : Strip.card ≤ (triplesAt n i).card := Finset.card_le_card (Finset.filter_subset _ _)
        exact_mod_cast (h1.trans (card_triplesAt_le n i))
      have h1 : (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
          (Tcap : ℝ) * (1 / (25000 * L ^ 2)) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hTcap (by positivity : (0 : ℝ) ≤ (1 / (25000 * L ^ 2)) / 2)
        have hsimp : (50000 * L ^ 2) * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) *
            ((1 / (25000 * L ^ 2)) / 2) = (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 := by
          have hLne : L ≠ 0 := by linarith
          field_simp [hLne]; ring
        linarith only [hmul, hsimp]
      have hpow_eq : (2 * (n : ℝ)) ^ 3 = Real.exp (3 * Real.log (2 * (n : ℝ))) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          Real.exp_log (pow_pos (mul_pos zero_lt_two hn_pos) 3)]
      have hrhs_eq : (1 / 2 : ℝ) ^ r_i = Real.exp (-((r_i : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos zero_lt_two r_i)]
      have hexp_lt : (2 * (n : ℝ)) ^ 3 * Real.exp (-(Tcap : ℝ) * (1 / (25000 * L ^ 2)) / 2) < (1 / 2 : ℝ) ^ r_i := by
        rw [hpow_eq, hrhs_eq, ← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by linarith only [h1])
      exact (mul_le_mul_of_nonneg_right hStrip_card (Real.exp_pos _).le).trans_lt hexp_lt

private lemma pairsSel_index_copies_arith' {n : ℕ} (hn : 2 ≤ n) {li L δ : ℝ}
    (hL : 1 ≤ L) (hLn : L < (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hli_gt : 1 / 32 < li) (hli_le_L : li ≤ L) :
    let ηi := 1 / (32 * li)
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    2 * (mBell : ℝ) + ((singCap : ℝ) * (r_i : ℝ) + (Tcap : ℝ)) ≤
      5 * 10 ^ 10 * L ^ 2 * li ^ 2 * (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)) := by
  intro ηi pi h mBell r_i singCap Tcap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < L := by linarith
  have hli_pos : 0 < li := by linarith
  have hη2_eq : ηi ^ (-2 : ℤ) = 1024 * li ^ 2 := by
    dsimp only [ηi]; rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hli_pos.ne']; ring
  have hη4_eq : ηi ^ (-4 : ℤ) = 1048576 * li ^ 4 := by
    dsimp only [ηi]; rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hli_pos.ne']; ring
  have hli2_ge : (1 : ℝ) ≤ 1024 * li ^ 2 := by nlinarith only [hli_gt]
  have hpi_pos : 0 < pi := by dsimp [pi]; positivity
  have hpi_lt1 : pi < 1 / 100000 := by
    dsimp only [pi]
    have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hli_le_L.trans hLn.le)
    have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
    nlinarith only [hpow, hδ0, hδ1]
  have hlog_ge1 : 1 ≤ Real.log (2 / pi) := by
    have h2pi : Real.exp 1 ≤ 2 / pi := by
      have h4 : (4 : ℝ) ≤ 2 / pi := by rw [le_div_iff₀ hpi_pos]; linarith
      linarith [real_exp_one_le_four]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 / pi) := Real.log_le_log (Real.exp_pos 1) h2pi
  have hlog_Lli_nn : 0 ≤ Real.log (L / li) := Real.log_nonneg ((one_le_div hli_pos).mpr hli_le_L)
  have hlog_pi_le : Real.log (2 / pi) ≤ 25 * (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)) := by
    have hrew : 2 / pi = (200000 : ℝ) * (1 / δ) * ((n : ℝ) / L) ^ 4 * (L / li) ^ 4 := by
      dsimp only [pi]; field_simp [hδ0.ne', hli_pos.ne', hL_pos.ne', hn_pos.ne']; ring
    have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / (L * δ)) := paperLog_ge_one _
    have hlog_nd : Real.log ((n : ℝ) / (L * δ)) ≤ paperLog ((n : ℝ) / (L * δ)) := by
      have := log_le_paperLog_mul_log_two (x := (n : ℝ) / (L * δ))
      nlinarith only [this, log_two_le_seven_tenths, paperLog_pos ((n : ℝ) / (L * δ))]
    have hlog_200k : Real.log 200000 ≤ 13 := by
      have hlt : (200000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      calc Real.log 200000 ≤ Real.log ((2 : ℝ) ^ 18) := Real.log_le_log (by norm_num) hlt
        _ = 18 * Real.log 2 := Real.log_pow _ 18
        _ ≤ 18 * (7 / 10) := mul_le_mul_of_nonneg_left log_two_le_seven_tenths (by norm_num)
        _ ≤ 13 := by norm_num
    have h1d : Real.log (1 / δ) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos one_pos hδ0)
      rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith only [hLn, hδ0]
    have hnL : Real.log ((n : ℝ) / L) ≤ Real.log ((n : ℝ) / (L * δ)) := by
      apply Real.log_le_log (div_pos hn_pos hL_pos)
      rw [div_le_div_iff₀ hL_pos (mul_pos hL_pos hδ0)]
      have : 0 < (n : ℝ) * L := mul_pos hn_pos hL_pos
      nlinarith only [this, hδ0, hδ1]
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hlog_200k, h1d, hnL, hlog_nd, hpl_ge1, hlog_Lli_nn]
  set LogTerm := paperLog ((n : ℝ) / (L * δ)) + Real.log (L / li)
  have hLogTerm_ge1 : 1 ≤ LogTerm := by linarith [paperLog_ge_one ((n : ℝ) / (L * δ))]
  have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have h1_prod : (1 : ℝ) ≤ (L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi) := by
    have hmul1 : (1 : ℝ) ≤ L ^ 2 * (1024 * li ^ 2) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ L ^ 2 * (1024 * li ^ 2) := mul_le_mul hL2_ge1 hli2_ge zero_le_one (sq_nonneg L)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi) :=
        mul_le_mul hmul1 hlog_ge1 zero_le_one (by linarith only [hmul1])
  have hnn : 0 ≤ L ^ 2 * li ^ 2 * LogTerm := mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg li)) (by linarith)
  have hmBell_le : 2 * (mBell : ℝ) ≤ 2 * 10 ^ 9 * L ^ 2 * li ^ 2 * LogTerm := by
    have hlt : (mBell : ℝ) < 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) + 1 :=
      Nat.ceil_lt_add_one (by rw [hη4_eq]; positivity)
    rw [hη4_eq] at hlt
    have hli4_le : li ^ 4 ≤ L ^ 2 * li ^ 2 := by
      have hsq : li ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hli_pos.le hli_le_L 2
      calc li ^ 4 = li ^ 2 * li ^ 2 := by ring
        _ ≤ L ^ 2 * li ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg li)
    have hmul2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hli4_le (show (0 : ℝ) ≤ 32 * 1048576 by norm_num))
      (by linarith : 0 ≤ Real.log (2 / pi))
    have h2 : 2 * (mBell : ℝ) ≤ 2 * (33 * 1048576 * L ^ 2 * li ^ 2 * Real.log (2 / pi)) := by
      linarith only [hlt, hmul2, h1_prod,
        show 1048576 * L ^ 2 * li ^ 2 * Real.log (2 / pi) =
          1024 * ((L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi)) by ring]
    have h3 := mul_le_mul_of_nonneg_left hlog_pi_le (show (0 : ℝ) ≤ 2 * (33 * 1048576 * L ^ 2 * li ^ 2) by positivity)
    linarith only [h2, h3, hnn,
      show 2 * (33 * 1048576 * L ^ 2 * li ^ 2) * (25 * LogTerm) =
        1730150400 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 2 * (10 : ℝ) ^ 9 * L ^ 2 * li ^ 2 * LogTerm =
        2000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  have hri_le : (r_i : ℝ) ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
    have hlt : (r_i : ℝ) < 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) + 1 :=
      Nat.ceil_lt_add_one (by rw [hη2_eq]; positivity)
    rw [hη2_eq] at hlt
    have h1_le : (1 : ℝ) ≤ 1024 * li ^ 2 * Real.log (2 / pi) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1024 * li ^ 2) * Real.log (2 / pi) := mul_le_mul hli2_ge hlog_ge1 zero_le_one (by positivity)
    linarith only [hlt, h1_le]
  have hsingCap_le : (singCap : ℝ) ≤ 4098 * L ^ 2 := by
    have hcast_sc : (singCap : ℝ) = (Nat.floor (4 / ηi ^ 2) : ℝ) + ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) := by
      dsimp only [singCap]; rw [Nat.cast_add]
    rw [hcast_sc]
    have h1 : (Nat.floor (4 / ηi ^ 2) : ℝ) ≤ 4096 * L ^ 2 := by
      have hη_inv : 1 / ηi ^ 2 ≤ 1024 * L ^ 2 := by
        rw [one_div, show (ηi ^ 2)⁻¹ = ηi ^ (-2 : ℤ) by rw [_root_.zpow_neg, zpow_ofNat], hη2_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hli_pos.le hli_le_L 2) (by norm_num)
      have hfl := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ηi))
      linarith only [hfl, hη_inv, show 4 / ηi ^ 2 = 4 * (1 / ηi ^ 2) by ring]
    have h2 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
      have hle1 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ h :=
        (by exact_mod_cast Nat.min_le_left _ _ : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ (Nat.floor h : ℝ)).trans
          (Nat.floor_le (by dsimp [h]; positivity))
      have hle2 : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      have hsq : ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ^ 2 ≤ (2 * L ^ 2) ^ 2 := by
        have hprod : h * (2 * (n : ℝ)) = 2 * L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
        have hm := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (by dsimp [h]; positivity)
        linarith only [hm, hprod, pow_nonneg hL_pos.le 4,
          show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring,
          show ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) * ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) =
            ((min (Nat.floor h) (2 * n) : ℕ) : ℝ) ^ 2 by ring]
      nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) (min (Nat.floor h) (2 * n)), sq_nonneg L]
    linarith only [h1, h2]
  have hsing_cost : (singCap : ℝ) * (r_i : ℝ) ≤ 5 * 10 ^ 8 * L ^ 2 * li ^ 2 * LogTerm := by
    have h1 := mul_le_mul hsingCap_le hri_le (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog_pi_le (show (0 : ℝ) ≤ 4098 * L ^ 2 * (3072 * li ^ 2) by positivity)
    linarith only [h1, h2, hnn,
      show 4098 * L ^ 2 * (3072 * li ^ 2) * (25 * LogTerm) = 314726400 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 5 * (10 : ℝ) ^ 8 * L ^ 2 * li ^ 2 * LogTerm = 500000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  have hTcap_le : (Tcap : ℝ) ≤ 2 * 10 ^ 10 * L ^ 2 * li ^ 2 * LogTerm := by
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ Real.log (2 / pi) + 64 * li ^ 2 := by
      have hsplit : 2 * (n : ℝ) = ((n : ℝ) / li) * (2 * li) := by field_simp [hli_pos.ne']
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log ((n : ℝ) / li) ≤ Real.log (2 / pi) := by
        apply Real.log_le_log (by positivity)
        dsimp only [pi]
        have hnli_ge1 : (1 : ℝ) ≤ (n : ℝ) / li := (one_le_div hli_pos).mpr (hli_le_L.trans hLn.le)
        have hpow : (n : ℝ) / li ≤ ((n : ℝ) / li) ^ 4 := by
          have h2 : (1 : ℝ) ≤ ((n : ℝ) / li) ^ 3 := one_le_pow₀ hnli_ge1
          have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hn_pos.le hli_pos.le)
          linarith only [hm, show (n : ℝ) / li * ((n : ℝ) / li) ^ 3 = ((n : ℝ) / li) ^ 4 by ring]
        have hrew : 2 / ((1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4) = (200000 / δ) * ((n : ℝ) / li) ^ 4 := by
          field_simp [hδ0.ne', hli_pos.ne', hn_pos.ne']; ring
        rw [hrew]
        have h200k : (1 : ℝ) ≤ 200000 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
        have hm := mul_le_mul_of_nonneg_right h200k (pow_nonneg (div_nonneg hn_pos.le hli_pos.le) 4)
        linarith only [hpow, hm]
      have h2 : Real.log (2 * li) ≤ 64 * li ^ 2 := by
        have hl := Real.log_le_sub_one_of_pos (mul_pos zero_lt_two hli_pos)
        nlinarith only [hl, hli_gt]
      linarith only [h1, h2]
    have hlt : (Tcap : ℝ) < 50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) + 1 :=
      Nat.ceil_lt_add_one (by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith only [hn2])
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
          (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le)
            (mul_nonneg (by norm_num) hlog2n_nn)) zero_le_one))
    have hinner' : (r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤ 7500 * li ^ 2 * Real.log (2 / pi) := by
      have h1 : (r_i : ℝ) * Real.log 2 ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
        have hm := mul_le_mul_of_nonneg_right hri_le (Real.log_pos one_lt_two).le
        have hln2 := log_two_le_seven_tenths
        have hnn_li : 0 ≤ 3072 * li ^ 2 * Real.log (2 / pi) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg li)) (by linarith only [hlog_ge1])
        nlinarith only [hm, hln2, hnn_li]
      have h3 : 3 * Real.log (2 / pi) ≤ 3072 * li ^ 2 * Real.log (2 / pi) := by
        have := mul_le_mul_of_nonneg_right hli2_ge (show 0 ≤ 3 * Real.log (2 / pi) by linarith only [hlog_ge1])
        linarith only [this]
      have h4 : 192 * li ^ 2 ≤ 192 * li ^ 2 * Real.log (2 / pi) := by
        have := mul_le_mul_of_nonneg_left hlog_ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 192) (sq_nonneg li))
        linarith only [this]
      have h5 : (1 : ℝ) ≤ 1024 * li ^ 2 * Real.log (2 / pi) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (1024 * li ^ 2) * Real.log (2 / pi) :=
            mul_le_mul hli2_ge hlog_ge1 zero_le_one (mul_nonneg (by norm_num) (sq_nonneg li))
      linarith only [h1, hlog2n, h3, h4, h5]
    have hm1 := mul_le_mul_of_nonneg_left hinner' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50000) (sq_nonneg L))
    have hm2 := mul_le_mul_of_nonneg_left hlog_pi_le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50000) (sq_nonneg L))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8524) (sq_nonneg li)))
    linarith only [hlt, hm1, h1_prod, hm2, hnn,
      show 50000 * L ^ 2 * (1024 * li ^ 2 * Real.log (2 / pi)) =
        50000 * ((L ^ 2 * (1024 * li ^ 2)) * Real.log (2 / pi)) by ring,
      show 50000 * L ^ 2 * (7500 * li ^ 2 * Real.log (2 / pi)) +
          50000 * L ^ 2 * (1024 * li ^ 2 * Real.log (2 / pi)) =
        50000 * L ^ 2 * (8524 * li ^ 2) * Real.log (2 / pi) by ring,
      show 50000 * L ^ 2 * (8524 * li ^ 2) * (25 * LogTerm) =
        10655000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
      show 2 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm =
        20000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]
  linarith only [hmBell_le, hsing_cost, hTcap_le, hnn,
    show 2 * (10 : ℝ) ^ 9 * L ^ 2 * li ^ 2 * LogTerm +
        (5 * 10 ^ 8 * L ^ 2 * li ^ 2 * LogTerm + 2 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm) =
      22500000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring,
    show 5 * (10 : ℝ) ^ 10 * L ^ 2 * li ^ 2 * LogTerm =
      50000000000 * (L ^ 2 * li ^ 2 * LogTerm) by ring]

lemma pairsSelIndexCopies_real_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) {ε δ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin (2 * n)) :
    let L := H.lambdaH / ε
    (pairsSelIndexCopies H i ε L δ : ℝ) ≤
      if 1 / 32 < H.commonWeight i / ε then
        5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
          (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε)))
      else 0 := by
  intro L
  have hli_le_L : H.commonWeight i / ε ≤ L :=
    div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
  unfold pairsSelIndexCopies
  split_ifs with hact hgt hgt'
  · have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hε).mp hact.1; linarith
    have hη_eq : ε / (32 * H.commonWeight i) = 1 / (32 * (H.commonWeight i / ε)) := by
      field_simp [hε.ne', hui.ne']
    have harith := pairsSel_index_copies_arith' hn hL hLn hδ0 hδ1 hact.1 hli_le_L
    dsimp only at harith
    push_cast at harith ⊢
    rw [hη_eq]
    simpa only [L] using harith
  · exact False.elim (hgt hact.1)
  · exact False.elim (hact ⟨hgt', hε, hL, hLn, hδ0, hδ1, hli_le_L⟩)
  · simp

private lemma pairsSelIndexSched_comp_fail_le {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n))
    {ε L δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ L) (hLn : L < (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hl_gt : 1 / 32 < H.commonWeight i / ε) (hl_le : H.commonWeight i / ε ≤ L)
    (ρ : MState (QubitVec n))
    {T : Finset (Fin (2 * n))} (hT : T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i)) :
    let hn1 : 1 ≤ n := by omega
    let ηi := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let h := L ^ 4 / (n : ℝ)
    let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
    let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let law := (pairsSelIndexSched hn1 H i ε L δ).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)
    probEvent law (fun t => ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t).1 T - (H.componentZ ρ i T) ^ 2|) ≤ pi ∧
    probEvent law (fun t =>
      let bEst := (AdaptiveBatchProtocol.transcriptOut t).1
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      (Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card) ∧
      (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηi < |(AdaptiveBatchProtocol.transcriptOut t).2 T - H.componentZ ρ i T|) ≤ pi := by
  classical
  intro hn1 ηi li pi h r_i singCap Tcap law
  have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hε).mp hl_gt; linarith
  have hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L := ⟨hl_gt, hε, hL, hLn, hδ0, hδ1, hl_le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hli_pos : 0 < li := by linarith
  have hη0 : 0 < ηi := div_pos hε (mul_pos (by norm_num) hui)
  have hpi_pos : 0 < pi := by dsimp [pi]; positivity
  have hpi_lt1 : pi < 1 := by
    dsimp only [pi]
    have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hl_le.trans hLn.le)
    have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
    nlinarith only [hpow, hδ0, hδ1]
  have hlog_pos : 0 < Real.log (2 / pi) := Real.log_pos (by rw [one_lt_div hpi_pos]; linarith)
  set mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
  have hmBell_pos : 0 < mBell := Nat.ceil_pos.mpr (by positivity)
  have hr_pos : 0 < r_i := Nat.ceil_pos.mpr (by positivity)
  have hexp_bell : 2 * Real.exp (-(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2) ≤ pi := by
    have hge : 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) ≤ (mBell : ℝ) := Nat.le_ceil _
    have harg : -(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2 ≤ -Real.log (2 / pi) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg (ηi ^ 2 / 4)) zero_le_two)
      have hsimp : 32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi) * ((ηi ^ 2 / 4) ^ 2 / 2) = Real.log (2 / pi) := by
        rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(mBell : ℝ) * (ηi ^ 2 / 4) ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / pi)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / pi)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hpi_pos)]
      _ = pi := by field_simp [hpi_pos.ne']
  have hexp_r : 2 * Real.exp (-(r_i : ℝ) * ηi ^ 2 / 2) ≤ pi := by
    have hge : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) ≤ (r_i : ℝ) := Nat.le_ceil _
    have harg : -(r_i : ℝ) * ηi ^ 2 / 2 ≤ -Real.log (2 / pi) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg ηi) zero_le_two)
      have hsimp : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi) * (ηi ^ 2 / 2) = Real.log (2 / pi) := by
        rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(r_i : ℝ) * ηi ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / pi)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / pi)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hpi_pos)]
      _ = pi := by field_simp [hpi_pos.ne']
  let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolMap
      (fun outcomes T' =>
        if hT' : T' ∈ allSupps then
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T', hT'⟩) (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
        (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
        (fun _ => card_shiftedBell_pos H i hui)
        (fun _ => shiftedBellPOVM H i hui Lbell))
  let Pstage2 : (Finset (Fin (2 * n)) → ℝ) →
      AdaptiveBatchProtocol (QubitVec n) ((Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) 2 :=
    fun bEst =>
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
      if Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
        protocolMap (fun est => (bEst, est))
          (explicitStage2 hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
      else .halt (bEst, fun _ => 0)
  have hEq : (pairsSelIndexSched hn1 H i ε L δ).toIdeal = protocolBind Pbell Pstage2 := by
    unfold pairsSelIndexSched
    rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, Table3Schedule.schedMap_toIdeal,
      Table3Schedule.schedSeqBellSteps_toIdeal]
    congr 1; funext bEst; dsimp only [Pstage2]
    split_ifs
    · rw [Table3Schedule.schedMap_toIdeal, explicitStage2Sched_toIdeal]
    · rfl
  constructor
  · let E1 : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) → Prop := fun p =>
      ηi ^ 2 / 4 < |p.1 T - (H.componentZ ρ i T) ^ 2|
    rw [probEvent_protocol_eq hEq _ E1, probEvent_protocolBind (E := E1)]
    have hstep_bell : ∀ t₁ : AdaptiveBatchProtocol.Transcript Pbell,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 (AdaptiveBatchProtocol.transcriptOut t₁))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₂ => E1 (AdaptiveBatchProtocol.transcriptOut t₂)) =
        if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0 := by
      intro t₁
      set bEst := AdaptiveBatchProtocol.transcriptOut t₁
      set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      dsimp only [Pstage2]
      by_cases hcov : Ssing.card ≤ singCap ∧
          ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
            e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card
      · rw [probEvent_ite_pos hcov (E := E1), probEvent_protocolMap (E := E1), probEvent_eq_expect]
        unfold probExpect; dsimp only [E1]
        by_cases hlt : ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
        · simp only [hlt, ↓reduceIte, mul_one]; exact (AdaptiveBatchProtocol.transcriptLaw _ _).2
        · simp only [hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · rw [probEvent_ite_neg hcov (E := E1), probEvent_halt (E := E1)]
    have heq_exp : probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t₁ => probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 (AdaptiveBatchProtocol.transcriptOut t₁))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₂ => E1 (AdaptiveBatchProtocol.transcriptOut t₂))) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => if ηi ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t₁) T - (H.componentZ ρ i T) ^ 2| then (1 : ℝ) else 0) := by
      unfold probExpect
      exact Finset.sum_congr rfl fun t₁ _ => congrArg _ (hstep_bell t₁)
    rw [heq_exp, ← probEvent_eq_expect]
    dsimp only [Pbell]
    rw [probEvent_protocolMap (E := fun bEst : Finset (Fin (2 * n)) → ℝ =>
        ηi ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|)]
    have hT_all : T ∈ allSupps := hT
    simp only [hT_all, ↓reduceDIte]
    rw [probEvent_protocolSeqSteps (E := fun outs : Fin mBell → Fin (Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool))) =>
        ηi ^ 2 / 4 < |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT⟩) (outs t) -
          (H.componentZ ρ i T) ^ 2|)]
    set r0 := eAll.symm ⟨T, hT⟩
    have hLr0 : Lbell r0 = T := congrArg Subtype.val (Equiv.apply_symm_apply eAll ⟨T, hT⟩)
    refine (probEvent_mono
        (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hui Lbell).measure (ρ ⊗ᴹ^ 2)))
        (F := fun outs => ηi ^ 2 / 4 ≤ |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r0 (outs t) -
          (H.componentZ ρ i T) ^ 2|)
        (fun _ h => h.le)).trans ?_
    have hh := hoeffding_subset_avg
      (fun _ : Fin mBell => (shiftedBellPOVM H i hui Lbell).measure (ρ ⊗ᴹ^ 2))
      (fun _ y => shiftedBellSample H i Lbell r0 y)
      Finset.univ (by simpa using hmBell_pos)
      (fun _ _ y => shiftedBellSample_bounds H i Lbell r0 y)
      (μ := (H.componentZ ρ i T) ^ 2)
      (fun _ _ => by rw [shiftedBellPOVM_expect, hLr0])
      (τ := ηi ^ 2 / 4) (by positivity)
    rw [Finset.card_univ, Fintype.card_fin] at hh
    exact hh.trans hexp_bell
  · let E2 : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) → Prop := fun p =>
      let bEst := p.1
      let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
      (Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card) ∧
      (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηi < |p.2 T - H.componentZ ρ i T|
    rw [probEvent_protocol_eq hEq _ E2, probEvent_protocolBind (E := E2)]
    refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ pi))
    set bEst := AdaptiveBatchProtocol.transcriptOut t₁
    set Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
    set Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
    dsimp only [Pstage2]
    by_cases hcov : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
          e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card
    · rw [probEvent_ite_pos hcov (E := E2), probEvent_protocolMap (E := E2)]
      by_cases hTs : T ∈ Ssing
      · refine (probEvent_mono _ (F := fun t₂ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₂) T - H.componentZ ρ i T|)
            (fun _ ht => ht.2.2)).trans ?_
        exact (explicitStage2_fail_singleton hn1 H i hui Ssing Strip (Finset.filter_subset _ _)
          hr_pos ρ hTs hη0.le).trans hexp_r
      · by_cases hTt : T.erase i ∈ Strip ∧ T = insert i (T.erase i)
        · refine (probEvent_mono _ (F := fun t₂ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₂) T - H.componentZ ρ i T|)
              (fun _ ht => ht.2.2)).trans ?_
          exact (explicitStage2_fail_triple hn1 H i hui Ssing Strip (Finset.filter_subset _ _)
            hr_pos ρ hTs hTt (hcov.2 (T.erase i) hTt.1) hη0.le).trans hexp_r
        · have hff : ∀ t₂ : AdaptiveBatchProtocol.Transcript
              (explicitStage2 hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap),
              ¬ E2 (bEst, AdaptiveBatchProtocol.transcriptOut t₂) := by
            intro t₂ he2; rcases he2.2.1 with h1 | h2
            · exact hTs h1
            · exact hTt h2
          simp only [probEvent, hff, Finset.filter_false, Finset.sum_empty]
          exact hpi_pos.le
    · rw [probEvent_ite_neg hcov (E := E2), probEvent_halt (E := E2)]
      have hff : ¬ E2 (bEst, fun _ => 0) := fun he2 => hcov he2.1
      rw [ite_eq_right hff]
      exact hpi_pos.le

private lemma pairsSelIndexSched_inactive_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (ε L δ : ℝ)
    (hnotact : ¬ (1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L))
    (tx : (pairsSelIndexSched hn1 H i ε L δ).toIdeal.Transcript) :
    (AdaptiveBatchProtocol.transcriptOut tx).2 = fun _ => 0 := by
  have hdef : (pairsSelIndexSched hn1 H i ε L δ).toIdeal = AdaptiveBatchProtocol.halt (fun _ => 0, fun _ => 0) := by
    unfold pairsSelIndexSched; rw [dite_eq_right hnotact]; rfl
  obtain ⟨ti', hti'⟩ := transcriptOut_protocol_eq' hdef tx
  rw [hti']; rfl

private lemma explicitStage2_omitted_zero' {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ)
    (t : AdaptiveBatchProtocol.Transcript (explicitStage2 hn1 H i hi Ssing Strip hStrip sShots Tcap))
    {T : Finset (Fin (2 * n))} (hns1 : T ∉ Ssing)
    (hns2 : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) :
    (AdaptiveBatchProtocol.transcriptOut t) T = 0 := by
  unfold explicitStage2 at t ⊢
  dsimp only at t ⊢
  obtain ⟨tsing, tm2, htm2⟩ := transcriptOut_protocolBind' _ _ t
  obtain ⟨ttrip, httrip⟩ := transcriptOut_protocolMap' _ _ tm2
  rw [htm2, httrip]
  dsimp only
  rw [dite_eq_right hns1, ite_eq_right hns2]

private lemma pairsSelIndexSched_omitted_zero {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) {ε L δ : ℝ}
    (hact : 1 / 32 < H.commonWeight i / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      H.commonWeight i / ε ≤ L)
    (tx : (pairsSelIndexSched hn1 H i ε L δ).toIdeal.Transcript)
    (T : Finset (Fin (2 * n)))
    (hns : let ηi := ε / (32 * H.commonWeight i)
      let bE := (AdaptiveBatchProtocol.transcriptOut tx).1
      ¬ (T ∈ (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bE T') ∨
         (T.erase i ∈ (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bE (insert i e)) ∧
          T = insert i (T.erase i)))) :
    (AdaptiveBatchProtocol.transcriptOut tx).2 T = 0 := by
  classical
  have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
  let li := H.commonWeight i / ε
  let ηi := ε / (32 * H.commonWeight i)
  let h := L ^ 4 / (n : ℝ)
  let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
  let mBell := Nat.ceil (32 * ηi ^ (-4 : ℤ) * Real.log (2 / pi))
  let r_i := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / pi))
  let singCap := Nat.floor (4 / ηi ^ 2) + min (Nat.floor h) (2 * n)
  let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
  let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  let Pbell : AdaptiveBatchProtocol (QubitVec n) (Finset (Fin (2 * n)) → ℝ) 2 :=
    protocolMap
      (fun outcomes T' =>
        if hT' : T' ∈ allSupps then
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T', hT'⟩) (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
        (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
        (fun _ => card_shiftedBell_pos H i hui)
        (fun _ => shiftedBellPOVM H i hui Lbell))
  have hdef : (pairsSelIndexSched hn1 H i ε L δ).toIdeal =
      protocolBind Pbell (fun bEst =>
        let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
        let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
        let pick := pickHeavyExplicit hn1 (triplesAt n i) Strip
        if Ssing.card ≤ singCap ∧
            ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
          protocolMap (fun est => (bEst, est))
            (explicitStage2 hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap)
        else .halt (bEst, fun _ => 0)) := by
    unfold pairsSelIndexSched
    rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, Table3Schedule.schedMap_toIdeal,
      Table3Schedule.schedSeqBellSteps_toIdeal]
    congr 1; funext bEst; dsimp only
    split_ifs
    · rw [Table3Schedule.schedMap_toIdeal, explicitStage2Sched_toIdeal]
    · rfl
  obtain ⟨tx1, htx1⟩ := transcriptOut_protocol_eq' hdef tx
  obtain ⟨tb, t2, ht2⟩ := transcriptOut_protocolBind' Pbell _ tx1
  let bEst := AdaptiveBatchProtocol.transcriptOut tb
  let Ssing := (singletonsAt n i).filter (fun T' => ηi ^ 2 / 2 < bEst T')
  let Strip := (triplesAt n i).filter (fun e => ηi ^ 2 / 2 < bEst (insert i e))
  by_cases hcv : Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq' (ite_eq_left hcv) t2
    obtain ⟨tp2, htp2⟩ := transcriptOut_protocolMap' _ _ t2'
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, AdaptiveBatchProtocol.transcriptOut tp2) := by
      rw [htx1, ht2, ht2', htp2]
    rw [heq_out] at hns ⊢
    dsimp only at hns ⊢
    exact explicitStage2_omitted_zero' hn1 H i hui Ssing Strip (Finset.filter_subset _ _) r_i Tcap tp2
      (fun h1 => hns (Or.inl h1)) (fun h2 => hns (Or.inr h2))
  · obtain ⟨t2', ht2'⟩ := transcriptOut_protocol_eq' (ite_eq_right hcv) t2
    have heq_out : AdaptiveBatchProtocol.transcriptOut tx = (bEst, fun _ => 0) := by
      rw [htx1, ht2, ht2']; rfl
    rw [heq_out]

lemma reliable_fail_le {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hLn : H.lambdaH / ε < (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ρ : MState (QubitVec n))
    (copt : ExcitationCandidate n isOcc) :
    let hn1 : 1 ≤ n := by omega
    let L := H.lambdaH / ε
    let h := L ^ 4 / (n : ℝ)
    let Pstage1 := protocolSeqFin (fun i => (pairsSelIndexSched hn1 H i ε L δ).toIdeal)
    probEvent (AdaptiveBatchProtocol.transcriptLaw Pstage1 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ reliable H ρ copt ε (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ / 2 := by
  classical
  intro hn1 L h Pstage1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < L := by linarith
  have hh_pos : 0 < h := div_pos (pow_pos hL_pos 4) hn_pos
  let isAct : Fin (2 * n) → Prop := fun i => 1 / 32 < H.commonWeight i / ε
  let ηOf : Fin (2 * n) → ℝ := fun i => ε / (32 * H.commonWeight i)
  let pOf : Fin (2 * n) → ℝ := fun i => (1 / 100000 : ℝ) * δ * ((H.commonWeight i / ε) / (n : ℝ)) ^ 4
  let allSuppsOf : Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun i =>
    singletonsAt n i ∪ (triplesAt n i).image (insert i)
  let covOkOf : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) → Prop := fun i bEst =>
    let r_i := Nat.ceil (2 * (ηOf i) ^ (-2 : ℤ) * Real.log (2 / pOf i))
    let singCap := Nat.floor (4 / (ηOf i) ^ 2) + min (Nat.floor h) (2 * n)
    let Tcap := Nat.ceil (50000 * L ^ 2 * ((r_i : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    let Ssing := (singletonsAt n i).filter (fun T' => (ηOf i) ^ 2 / 2 < bEst T')
    let Strip := (triplesAt n i).filter (fun e => (ηOf i) ^ 2 / 2 < bEst (insert i e))
    Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, r_i ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyExplicit hn1 (triplesAt n i) Strip) s.val)).card
  let badBellOf : Fin (2 * n) → Finset (Fin (2 * n)) → (Finset (Fin (2 * n)) → ℝ) → Prop :=
    fun i T bEst => (ηOf i) ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
  let badSignedOf : Fin (2 * n) → Finset (Fin (2 * n)) →
      (Finset (Fin (2 * n)) → ℝ) → (Finset (Fin (2 * n)) → ℝ) → Prop :=
    fun i T bEst est =>
      let Ssing := (singletonsAt n i).filter (fun T' => (ηOf i) ^ 2 / 2 < bEst T')
      let Strip := (triplesAt n i).filter (fun e => (ηOf i) ^ 2 / 2 < bEst (insert i e))
      covOkOf i bEst ∧ (T ∈ Ssing ∨ (T.erase i ∈ Strip ∧ T = insert i (T.erase i))) ∧
      ηOf i < |est T - H.componentZ ρ i T|
  let allPairs : Finset (Fin (2 * n) × Finset (Fin (2 * n))) :=
    (Finset.univ.filter isAct).biUnion fun i => (allSuppsOf i).image fun T => (i, T)
  let B01 (out : Fin (2 * n) → (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ)) : ℕ :=
    (allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1)).card +
    (allPairs.filter (fun p => badSignedOf p.1 p.2 (out p.1).1 (out p.1).2)).card
  let law1 := AdaptiveBatchProtocol.transcriptLaw Pstage1 (AdaptiveBatchProtocol.iidSupply ρ)
  have hpair_probs : ∀ p ∈ allPairs,
      probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) ≤ pOf p.1 ∧
      probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
          ((AdaptiveBatchProtocol.transcriptOut t) p.1).2) ≤ pOf p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hiAct, hpair⟩
    rcases Finset.mem_image.mp hpair with ⟨T, hT, rfl⟩
    have hli_gt : 1 / 32 < H.commonWeight i / ε := (Finset.mem_filter.mp hiAct).2
    have hli_le : H.commonWeight i / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
    have hboth := pairsSelIndexSched_comp_fail_le hn H i hε hL hLn hδ0 hδ1 hli_gt hli_le ρ hT
    constructor
    · rw [probEvent_seqFin_coord (E := fun x : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
          badBellOf i T x.1)]
      exact hboth.1
    · rw [probEvent_seqFin_coord (E := fun x : (Finset (Fin (2 * n)) → ℝ) × (Finset (Fin (2 * n)) → ℝ) =>
          badSignedOf i T x.1 x.2)]
      exact hboth.2
  have hEB01 : probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) ≤
      128 * (1 / 100000 : ℝ) * δ * h := by
    have hsum_eq : probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) =
        ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
          probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) := by
      unfold probExpect
      have hcard : ∀ t : AdaptiveBatchProtocol.Transcript Pstage1,
          (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ) =
          ∑ p ∈ allPairs, ((if badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 then (1 : ℝ) else 0) +
            (if badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2 then (1 : ℝ) else 0)) := by
        intro t; dsimp only [B01]; rw [Nat.cast_add, Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]
        push_cast; rfl
      simp_rw [hcard, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      simp only [probEvent_eq_expect, probExpect]
    rw [hsum_eq]
    have hsum_le : ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
          probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
        ∑ i : Fin (2 * n), (16 * (n : ℝ) ^ 3) * (2 * pOf i) := by
      have h1 : ∑ p ∈ allPairs, (probEvent law1 (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1) +
            probEvent law1 (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤ ∑ p ∈ allPairs, (2 * pOf p.1) :=
        Finset.sum_le_sum fun p hp => by linarith only [(hpair_probs p hp).1, (hpair_probs p hp).2]
      refine h1.trans ?_
      have hdisj_i : ∀ i₁ ∈ Finset.univ.filter isAct, ∀ i₂ ∈ Finset.univ.filter isAct, i₁ ≠ i₂ →
          Disjoint ((allSuppsOf i₁).image fun T => (i₁, T)) ((allSuppsOf i₂).image fun T => (i₂, T)) := by
        intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      rw [Finset.sum_biUnion hdisj_i]
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
          dsimp [pOf]; positivity)
      rw [Finset.sum_image (fun _ _ _ _ heq => (Prod.mk.inj heq).2)]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_supp : ((allSuppsOf i).card : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by
        have h1 : (allSuppsOf i).card ≤ 2 * n + (2 * n) ^ 3 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (card_singletonsAt_le n i)
            (Finset.card_image_le.trans (card_triplesAt_le n i)))
        have h2 : 2 * n + (2 * n) ^ 3 ≤ 16 * n ^ 3 := by
          have hsq : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
          have hle : 2 * n ≤ (2 * n) ^ 3 := by
            calc 2 * n = 2 * n * 1 := by ring
              _ ≤ 2 * n * (2 * n) ^ 2 := Nat.mul_le_mul_left _ hsq
              _ = (2 * n) ^ 3 := by ring
          have h8 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
          omega
        exact_mod_cast h1.trans h2
      exact mul_le_mul_of_nonneg_right hcard_supp (by dsimp [pOf]; positivity)
    refine hsum_le.trans ?_
    have hsum_l4 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ 4 * L ^ 4 := by
      simp_rw [div_pow, ← Finset.sum_div]
      calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 4) / ε ^ 4 ≤ (4 * H.lambdaH ^ 4) / ε ^ 4 :=
            div_le_div_of_nonneg_right H.sum_commonWeight_pow_four_le (pow_nonneg hε.le 4)
        _ = 4 * L ^ 4 := by dsimp [L]; rw [div_pow]; ring
    have hpull : ∑ i : Fin (2 * n), (16 * (n : ℝ) ^ 3) * (2 * pOf i) =
        (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [pOf]; rw [div_pow]; field_simp [hn_pos.ne']; ring
    rw [hpull]
    calc (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4
        ≤ (32 * (1 / 100000 : ℝ) * δ / (n : ℝ)) * (4 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_l4 (by positivity)
      _ = 128 * (1 / 100000 : ℝ) * δ * h := by dsimp [h]; ring
  have hmarkov_B01 : probEvent law1 (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) ≤
      128 * (1 / 100000 : ℝ) * δ := by
    have hfl_gt : h < (Nat.floor h : ℝ) + 1 := Nat.lt_floor_add_one h
    have hthr_pos : (0 : ℝ) < (Nat.floor h : ℝ) + 1 := by linarith
    have h1 : probEvent law1 (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) *
        ((Nat.floor h : ℝ) + 1) ≤ probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) := by
      rw [probEvent_eq_expect, mul_comm, ← probExpect_smul]
      refine probExpect_mono law1 fun t => ?_
      split_ifs with hge
      · have hcast : (Nat.floor h : ℝ) + 1 ≤ (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ) := by
          exact_mod_cast hge
        simpa using hcast
      · simp [Nat.cast_nonneg]
    rw [← le_div_iff₀ hthr_pos] at h1
    refine h1.trans ?_
    calc probExpect law1 (fun t => (B01 (AdaptiveBatchProtocol.transcriptOut t) : ℝ)) / ((Nat.floor h : ℝ) + 1)
        ≤ (128 * (1 / 100000 : ℝ) * δ * h) / ((Nat.floor h : ℝ) + 1) :=
          div_le_div_of_nonneg_right hEB01 hthr_pos.le
      _ ≤ (128 * (1 / 100000 : ℝ) * δ * h) / h :=
          div_le_div_of_nonneg_left (by positivity) hh_pos hfl_gt.le
      _ = 128 * (1 / 100000 : ℝ) * δ := mul_div_cancel_right₀ _ hh_pos.ne'
  have hcopt_fail : probEvent law1 (fun t => ∃ p ∈ copt.components, isAct p.1 ∧
        (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
         badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
           ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
      64 * (1 / 100000 : ℝ) * δ := by
    refine (probEvent_biUnion_le law1 copt.components _).trans ?_
    have hper : ∀ p ∈ copt.components,
        probEvent law1 (fun t => isAct p.1 ∧
          (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
           badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
             ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)) ≤
          2 * ((1 / 100000 : ℝ) * δ) := by
      intro p hp
      by_cases ha : isAct p.1
      · have hp_mem : p ∈ allPairs :=
          Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps' copt hp, Prod.mk.eta⟩⟩
        have hsub := probEvent_mono law1
          (E := fun t => isAct p.1 ∧ (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
            badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))
          (F := fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
            badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
              ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)
          (fun _ h => h.2)
        have hu := probEvent_union_le law1
          (fun t => badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1)
          (fun t => badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
            ((AdaptiveBatchProtocol.transcriptOut t) p.1).2)
        have hbp := hpair_probs p hp_mem
        have hp_le : pOf p.1 ≤ (1 / 100000 : ℝ) * δ := by
          dsimp only [pOf]
          have hli_le : H.commonWeight p.1 / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH p.1) hε.le
          have hrat : (H.commonWeight p.1 / ε) / (n : ℝ) ≤ 1 :=
            (div_le_one hn_pos).mpr (hli_le.trans hLn.le)
          have hpow : ((H.commonWeight p.1 / ε) / (n : ℝ)) ^ 4 ≤ 1 :=
            pow_le_one₀ (div_nonneg (div_nonneg (H.commonWeight_nonneg p.1) hε.le) hn_pos.le) hrat
          nlinarith only [hpow, hδ0]
        linarith only [hsub, hu, hbp.1, hbp.2, hp_le]
      · simp only [ha, false_and, probEvent, Finset.filter_false, Finset.sum_empty]
        positivity
    calc ∑ p ∈ copt.components, _ ≤ ∑ _p ∈ copt.components, (2 * ((1 / 100000 : ℝ) * δ)) :=
          Finset.sum_le_sum hper
      _ = (copt.components.card : ℝ) * (2 * ((1 / 100000 : ℝ) * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32 * (2 * ((1 / 100000 : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast copt.card_components_le) (by positivity)
      _ = 64 * (1 / 100000 : ℝ) * δ := by ring
  have hu := probEvent_union_le law1
    (fun t => Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t))
    (fun t => ∃ p ∈ copt.components, isAct p.1 ∧
      (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
       badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
         ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))
  refine (?_ : _ ≤ probEvent law1 (fun t => (Nat.floor h + 1 ≤ B01 (AdaptiveBatchProtocol.transcriptOut t)) ∨
        ∃ p ∈ copt.components, isAct p.1 ∧
          (badBellOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1 ∨
           badSignedOf p.1 p.2 ((AdaptiveBatchProtocol.transcriptOut t) p.1).1
             ((AdaptiveBatchProtocol.transcriptOut t) p.1).2))).trans
    (by linarith only [hu, hmarkov_B01, hcopt_fail, hδ0])
  unfold probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => prob_nonneg _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  by_contra hgood; push Not at hgood
  rcases hgood with ⟨hB_lt, hcopt_ok⟩
  set out := AdaptiveBatchProtocol.transcriptOut t
  have hall_cov : ∀ i : Fin (2 * n), isAct i → covOkOf i (out i).1 := by
    intro i hiAct
    have hli_le := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
    have hB0i : ((allSuppsOf i).filter (fun T => badBellOf i T (out i).1)).card ≤ Nat.floor h := by
      have hinj : ((allSuppsOf i).filter (fun T => badBellOf i T (out i).1)).card ≤
          (allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1)).card := by
        refine Finset.card_le_card_of_injOn (fun T => (i, T)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2)
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTs, hbb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiAct⟩, Finset.mem_image_of_mem _ hTs⟩, hbb⟩
      dsimp only [B01] at hB_lt
      omega
    exact pairsSel_stage2_cov_of_B0_le' hn H i hε hL hLn hiAct hli_le ρ (out i).1 _ _ (Nat.le_ceil _) hB0i
  have hcomp_ok : ∀ (c : ExcitationCandidate n isOcc) (p : Fin (2 * n) × Finset (Fin (2 * n))),
      p ∈ c.components →
      (isAct p.1 → ¬ badBellOf p.1 p.2 (out p.1).1 ∧ ¬ badSignedOf p.1 p.2 (out p.1).1 (out p.1).2) →
      H.commonWeight p.1 * |(out p.1).2 p.2 - H.componentZ ρ p.1 p.2| ≤ (ε / 4) / 8 := by
    intro c p hp hnotbad
    by_cases ha : isAct p.1
    · obtain ⟨hnbB, hnbS⟩ := hnotbad ha
      have hui : 0 < H.commonWeight p.1 := by have := (lt_div_iff₀ hε).mp ha; linarith
      have hcov := hall_cov p.1 ha
      have hη0 : 0 < ηOf p.1 := div_pos hε (mul_pos (by norm_num) hui)
      have hTsupp : p.2 ∈ allSuppsOf p.1 := candidate_component_mem_allSupps' c hp
      let Ssing := (singletonsAt n p.1).filter (fun T' => (ηOf p.1) ^ 2 / 2 < (out p.1).1 T')
      let Strip := (triplesAt n p.1).filter (fun e => (ηOf p.1) ^ 2 / 2 < (out p.1).1 (insert p.1 e))
      have herr_η : |(out p.1).2 p.2 - H.componentZ ρ p.1 p.2| ≤ ηOf p.1 := by
        by_cases hsurv : p.2 ∈ Ssing ∨ (p.2.erase p.1 ∈ Strip ∧ p.2 = insert p.1 (p.2.erase p.1))
        · by_contra hgt; push Not at hgt; exact hnbS ⟨hcov, hsurv, hgt⟩
        · have hnot_big : ¬ ((ηOf p.1) ^ 2 / 2 < (out p.1).1 p.2) := by
            intro hbig; apply hsurv
            rcases Finset.mem_union.mp hTsupp with hS | hImg
            · exact Or.inl (Finset.mem_filter.mpr ⟨hS, hbig⟩)
            · rcases Finset.mem_image.mp hImg with ⟨e, he, heq⟩
              have herase : p.2.erase p.1 = e := by rw [← heq]; exact Finset.erase_insert (triplesAt_mem_iff.mp he).2
              exact Or.inr ⟨by rw [herase]; exact Finset.mem_filter.mpr ⟨he, by rwa [heq]⟩, by rw [herase, heq]⟩
          have hbell_ok : |(out p.1).1 p.2 - (H.componentZ ρ p.1 p.2) ^ 2| ≤ (ηOf p.1) ^ 2 / 4 := not_lt.mp hnbB
          have hz_le : |H.componentZ ρ p.1 p.2| ≤ ηOf p.1 := by
            have h1 := abs_sub_le_iff.mp hbell_ok
            have hle := not_lt.mp hnot_big
            have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ (ηOf p.1) ^ 2 := by
              rw [sq_abs]; linarith only [h1.2, hle, sq_nonneg (ηOf p.1)]
            nlinarith only [hsq, abs_nonneg (H.componentZ ρ p.1 p.2), hη0]
          have hout0 : (out p.1).2 p.2 = 0 := by
            obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord'
              (fun k => (pairsSelIndexSched hn1 H k ε L δ).toIdeal) t p.1
            have hact_p : 1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
                H.commonWeight p.1 / ε ≤ L :=
              ⟨ha, hε, hL, hLn, hδ0, hδ1, div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH p.1) hε.le⟩
            have h0 := pairsSelIndexSched_omitted_zero hn1 H p.1 hact_p ti p.2 (by rwa [hti])
            rwa [hti] at h0
          rw [hout0, zero_sub, abs_neg]
          exact hz_le
      have hmul := mul_le_mul_of_nonneg_left herr_η hui.le
      have hsimp : H.commonWeight p.1 * ηOf p.1 = (ε / 4) / 8 := by
        dsimp only [ηOf]; field_simp [hui.ne']; ring
      linarith only [hmul, hsimp]
    · have hle32 : H.commonWeight p.1 / ε ≤ 1 / 32 := not_lt.mp ha
      have hu_le : H.commonWeight p.1 ≤ ε / 32 := by
        have := (div_le_iff₀ hε).mp hle32; linarith
      have hout0 : (out p.1).2 = fun _ => 0 := by
        obtain ⟨ti, hti⟩ := transcriptOut_protocolSeqFin_coord'
          (fun k => (pairsSelIndexSched hn1 H k ε L δ).toIdeal) t p.1
        have hnotact : ¬ (1 / 32 < H.commonWeight p.1 / ε ∧ 0 < ε ∧ 1 ≤ L ∧ L < (n : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
            H.commonWeight p.1 / ε ≤ L) := fun h => ha h.1
        have h0 := pairsSelIndexSched_inactive_zero hn1 H p.1 ε L δ hnotact ti
        rwa [hti] at h0
      rw [hout0, zero_sub, abs_neg]
      have hz1 : |H.componentZ ρ p.1 p.2| ≤ 1 := by
        have h1 := H.componentZ_anticomm_sum_sq_le_one ρ p.1 {p.2}
          (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        simp only [Finset.sum_singleton] at h1
        have hsq : |H.componentZ ρ p.1 p.2| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
        nlinarith only [hsq, abs_nonneg (H.componentZ ρ p.1 p.2)]
      calc H.commonWeight p.1 * |H.componentZ ρ p.1 p.2|
          ≤ H.commonWeight p.1 * 1 := mul_le_mul_of_nonneg_left hz1 (H.commonWeight_nonneg p.1)
        _ ≤ (ε / 4) / 8 := by linarith
  have hcopt_err : |copt.estGrad H (fun i => (out i).2) - copt.grad H ρ| ≤ ε / 4 :=
    copt.estGrad_error_le H ρ (fun i => (out i).2) (div_nonneg hε.le (by norm_num)) fun p hp =>
      hcomp_ok copt p hp fun ha => hcopt_ok p hp ha
  let badCands := (Finset.univ : Finset (ExcitationCandidate n isOcc)).filter
    (fun c => ε / 4 < |c.estGrad H (fun i => (out i).2) - c.grad H ρ|)
  have hbad_card_le : badCands.card ≤ B01 out := by
    let badP := allPairs.filter (fun p => badBellOf p.1 p.2 (out p.1).1) ∪
      allPairs.filter (fun p => badSignedOf p.1 p.2 (out p.1).1 (out p.1).2)
    have hbad_exists : ∀ c ∈ badCands, ∃ p ∈ badP, p ∈ c.components := by
      intro c hc
      have herr := (Finset.mem_filter.mp hc).2
      by_contra hall; push Not at hall
      have hle := c.estGrad_error_le H ρ (fun i => (out i).2) (τ := ε / 4) (div_nonneg hε.le (by norm_num)) fun p hp => by
        refine hcomp_ok c p hp fun ha => ?_
        have hp_mem : p ∈ allPairs :=
          Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
            Finset.mem_image.mpr ⟨p.2, candidate_component_mem_allSupps' c hp, Prod.mk.eta⟩⟩
        constructor
        · intro hbb; exact hall p (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_mem, hbb⟩)) hp
        · intro hbs; exact hall p (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_mem, hbs⟩)) hp
      exact not_le.mpr herr hle
    have hle_P : badCands.card ≤ badP.card := by
      refine Finset.card_le_card_of_injOn
        (fun c => if h : c ∈ badCands then Classical.choose (hbad_exists c h) else (⟨0, by omega⟩, ∅))
        (fun c hc => by
          dsimp only
          rw [dite_eq_left (Finset.mem_coe.mp hc)]
          exact Finset.mem_coe.mpr (Classical.choose_spec (hbad_exists c (Finset.mem_coe.mp hc))).1)
        (fun c₁ h1 c₂ h2 heq => by
          dsimp only at heq
          rw [dite_eq_left (Finset.mem_coe.mp h1), dite_eq_left (Finset.mem_coe.mp h2)] at heq
          have hm1 := (Classical.choose_spec (hbad_exists c₁ (Finset.mem_coe.mp h1))).2
          have hm2 := (Classical.choose_spec (hbad_exists c₂ (Finset.mem_coe.mp h2))).2
          rw [← heq] at hm2
          exact ExcitationCandidate.component_unique_candidate hm1 hm2)
    exact hle_P.trans (Finset.card_union_le _ _)
  exact ht ⟨hcopt_err,hbad_card_le.trans (Nat.le_of_lt_succ hB_lt)⟩

end WUP.FermionicPool.Dedicated
