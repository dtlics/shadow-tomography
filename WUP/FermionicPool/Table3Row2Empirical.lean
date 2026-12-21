import WUP.FermionicPool.Table3ScoreFusion
import WUP.FermionicPool.Table3ScoreSamples

/-! Row 2 with the actual sign observations retained at every leaf. Mapping each
score to its mean recovers the entire original schedule including post costs. -/

noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations Table3Schedule
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000

private lemma scores_sum_hits {α : Type} (s : Finset α) (f : ↥s → ℝ) (g : α → ℝ)
    (h : ∀ x, f x = g x.val) : ∑ x, f x = ∑ x ∈ s, g x := by
  rw [← Finset.sum_attach s g]
  exact Finset.sum_congr rfl fun x _ => h x

private def pairsStage2Scores {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N) :
    Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
  let pick := pickHeavyMatching hn1 Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => shiftScore (α := Fin sShots) H i G1 0 outs (by simpa using hs))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (halvingGroup pick s.val.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)))
  Table3Schedule.schedBind Psing fun singEst =>
    Table3Schedule.schedMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else emptyScore)
      (8 * (2 * n) ^ 3) Ptrip


private lemma schedMap_after_score {n b : ℕ} {H : FermionicObjective n} {A B C : Type}
    (f : B → C) (g : A → B) (p : ℕ) (S : Table3Schedule H A b) :
    schedMap f p (schedMap g 0 S) = schedMap (fun x => f (g x)) p S :=
  scoreBind_map g S (fun x => .halt (f x) p)

private lemma pairsStage2Scores_exact {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap N : ℕ) (hs : sShots ≤ N) (ht : Tcap ≤ N) :
    schedMap (fun est T => (est T).mean) 0 (pairsStage2Scores hn1 H i hi Ssing Strip hStrip sShots Tcap N hs ht) =
      poolPairsStage2PosSched hn1 H i hi Ssing Strip hStrip sShots Tcap := by
  let pick := pickHeavyMatching hn1 Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => shiftScore (α := Fin sShots) H i G1 0 outs (by simpa using hs))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            shiftScoreDep (α := ↥hits) H i
              (fun s => (halvingGroup pick s.val.val).card)
              (fun s => grpFn s.val)
              (fun s => (Fintype.equivFinOfCardEq (Fintype.card_coe
                (halvingGroup pick s.val.val))) ⟨e, (Finset.mem_filter.mp s.property).2⟩)
              (fun s => outcomes s.val)
              (by
                have hc : hits.card ≤ Tcap := by
                  simpa using (Finset.card_le_univ hits)
                simpa using hc.trans ht)
          else emptyScore)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)))
  let Rsing : Table3Schedule H (Fin Ssing.card → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => (sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i G1 0 (outs t))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let Rtrip : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            (hits.card : ℝ)⁻¹ * ∑ s ∈ hits,
              if hm : e ∈ halvingGroup pick s.val then
                let eG := (Fintype.equivFinOfCardEq
                  (Fintype.card_coe (halvingGroup pick s.val))).symm
                shiftedGroupSample H i (grpFn s) (eG.symm ⟨e, hm⟩) (outcomes s)
              else 0
          else 0)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)))

  have hsing : schedMap (fun x j => (x j).mean) 0 Psing = Rsing := by
    dsimp only [Psing, Rsing]
    rw [scoreMap_lift, scoreMap_seqFin EmpiricalScore.mean]
    congr 2
    funext idx
    rw [scoreMap_map]
    simp only [shiftScore_mean, Fintype.card_fin]
  have htrip : schedMap (fun x j => (x j).mean) 0 Ptrip = Rtrip := by
    dsimp only [Ptrip, Rtrip]
    rw [scoreMap_lift, scoreMap_map]
    congr 2
    funext outcomes e
    by_cases he : e ∈ Strip
    · simp only [he, ite_true, shiftScoreDep_mean, Fintype.card_coe]
      congr 1
      refine scores_sum_hits _ _ _ fun s => ?_
      simp only [dite_eq_left (Finset.mem_filter.mp s.property).2, Equiv.symm_symm]
    · simp only [he, ite_false, emptyScore_mean]
  dsimp only [pairsStage2Scores, poolPairsStage2PosSched]
  dsimp only [Rsing, Rtrip, Psing, Ptrip, eSing, grpFn, pick] at hsing htrip
  rw [scoreMap_bind, ← hsing, ← htrip, scoreBind_map]
  congr 1
  funext sing
  rw [scoreMap_map, schedMap_after_score]
  congr 1
  funext trip T
  dsimp only
  split_ifs <;> simp only [emptyScore_mean]

private lemma stage2_fail_allSupps_empirical {n : ℕ} (hn1 : 1 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (bEst : Finset (Fin (2 * n)) → ℝ) {η : ℝ} (hη0 : 0 < η)
    {sShots Tcap : ℕ} (hsShots : 0 < sShots) (ρ : MState (QubitVec n))
    (hbell_ok : ∀ T ∈ singletonsAt n i ∪ (triplesAt n i).image (insert i),
      |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4)
    (htrip_cov : ∀ e ∈ (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)),
      sShots ≤ (Finset.univ.filter (fun s : Fin Tcap =>
        e ∈ halvingGroup (pickHeavyMatching hn1
          ((triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e)))) s.val)).card) :
    let allSupps := singletonsAt n i ∪ (triplesAt n i).image (insert i)
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    probEvent (AdaptiveBatchProtocol.transcriptLaw
        (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allSupps, η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by
  intro allSupps Ssing Strip
  refine (probEvent_biUnion_le _ allSupps _).trans ?_
  have hper : ∀ T ∈ allSupps,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
        2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) := by
    intro T hT
    rcases Finset.mem_union.mp hT with hS | hImg
    · by_cases hsurv : T ∈ Ssing
      · exact poolPairsStage2Pos_fail_singleton hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hsurv hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst T) := fun h => hsurv (Finset.mem_filter.mpr ⟨hS, h⟩)
        have hnot_trip : ¬ (T.erase i ∈ Strip ∧ T = insert i (T.erase i)) := by
          rintro ⟨he, _⟩
          rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
          have h1 : (({i, j} : Finset (Fin (2 * n))).erase i).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self i _),
              Finset.card_pair (Finset.mem_erase.mp hj).1.symm]
          have h2 := (triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1).1
          omega
        have hz_le : |H.componentZ ρ i T| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ hS))
          have hsq : |H.componentZ ρ i T| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i T)]
        rw [poolPairsStage2Pos_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hsurv hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
    · rcases Finset.mem_image.mp hImg with ⟨e, heT, rfl⟩
      have hnotS : insert i e ∉ Ssing := by
        intro hmem
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨j, hj, heq⟩
        have h1 : (insert i e).card = 4 := by
          rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
        have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hj).1.symm
        rw [← heq] at h1; omega
      by_cases hsurv : e ∈ Strip
      · have her : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
        have hTT : (insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i) :=
          ⟨by rw [her]; exact hsurv, by rw [her]⟩
        exact poolPairsStage2Pos_fail_triple hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          hsShots ρ hnotS hTT (by rw [her]; exact htrip_cov e hsurv) hη0.le
      · have hnot_big : ¬ (η ^ 2 / 2 < bEst (insert i e)) := fun h => hsurv (Finset.mem_filter.mpr ⟨heT, h⟩)
        have hnot_trip : ¬ ((insert i e).erase i ∈ Strip ∧ insert i e = insert i ((insert i e).erase i)) := by
          rintro ⟨he, _⟩; rw [Finset.erase_insert (triplesAt_mem_iff.mp heT).2] at he; exact hsurv he
        have hz_le : |H.componentZ ρ i (insert i e)| ≤ η := by
          have h1 := abs_sub_le_iff.mp (hbell_ok (insert i e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heT)))
          have hsq : |H.componentZ ρ i (insert i e)| ^ 2 ≤ η ^ 2 := by rw [sq_abs]; linarith [not_lt.mp hnot_big]
          nlinarith [abs_nonneg (H.componentZ ρ i (insert i e))]
        rw [poolPairsStage2Pos_fail_omitted hn1 H i hi Ssing Strip (Finset.filter_subset _ _)
          sShots Tcap ρ hnotS hnot_trip hz_le]
        exact mul_nonneg zero_le_two (Real.exp_pos _).le
  calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := Finset.sum_le_sum hper
    _ = (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Two-copy fixed-index schedule returning exact signed observations in each branch. -/
theorem row2FixedIndexEmpirical_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2),
      (N : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) ∧
      S.Bounded N (2 * (2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  have hn1 : 1 ≤ n := by omega
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let allSupps : Finset (Finset (Fin (2 * n))) :=
    singletonsAt n i ∪ (triplesAt n i).image (insert i)
  have hallSupps_nat : allSupps.card ≤ 2 * (2 * n) ^ 3 := by
    have h1 : allSupps.card ≤ (singletonsAt n i).card + (triplesAt n i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hs := card_singletonsAt_le n i
    have ht := card_triplesAt_le n i
    have hpow : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    omega
  have hallSupps_card : (allSupps.card : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 3 := by exact_mod_cast hallSupps_nat
  have hlog_all : Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) ≤ 7 * paperLog ((n : ℝ) / ξ) := by
    have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
    have hpow : 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ ≤ ((n : ℝ) / ξ) ^ 10 := by
      have h64 : (64 : ℝ) ≤ ((n : ℝ) / ξ) ^ 6 :=
        (by norm_num : (64 : ℝ) = 2 ^ 6).le.trans (pow_le_pow_left₀ (by norm_num) hnd 6)
      have h3 : (n : ℝ) ^ 3 / ξ ≤ ((n : ℝ) / ξ) ^ 4 := by
        rw [div_pow]
        have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
        have h2 : ξ ^ 4 ≤ ξ := by
          have hξ3 : ξ ^ 3 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le
          nlinarith
        exact (div_le_div_of_nonneg_right h1 hξ0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
      calc 4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ = 64 * ((n : ℝ) ^ 3 / ξ) := by ring
        _ ≤ ((n : ℝ) / ξ) ^ 6 * ((n : ℝ) / ξ) ^ 4 := mul_le_mul h64 h3 (by positivity) (by positivity)
        _ = ((n : ℝ) / ξ) ^ 10 := by ring
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)
        ≤ Real.log (((n : ℝ) / ξ) ^ 10) := Real.log_le_log (by positivity) hpow
      _ = 10 * Real.log ((n : ℝ) / ξ) := Real.log_pow _ 10
      _ ≤ 10 * (paperLog ((n : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((n : ℝ) / ξ) := by nlinarith [paperLog_pos ((n : ℝ) / ξ)]
  let mBell : ℕ := Nat.ceil (32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let sShots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)))
  let singCap : ℕ := Nat.floor (4 / η ^ 2)
  let Tcap : ℕ := Nat.ceil ((48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
  let Ntot : ℕ := 2 * mBell + singCap * sShots + Tcap
  let eAll : Fin allSupps.card ≃ allSupps := (Fintype.equivFinOfCardEq (Fintype.card_coe allSupps)).symm
  let Lbell : Fin allSupps.card → Finset (Fin (2 * n)) := fun r => (eAll r).1
  let Sbell : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedMap
      (fun outcomes T =>
        if hT : T ∈ allSupps then
          let r := eAll.symm ⟨T, hT⟩
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t)
        else 0)
      (8 * (2 * n) ^ 3 * (mBell + 1))
      (Table3Schedule.schedSeqBellSteps H i hi Lbell mBell)
  let Sstage2 (bEst : Finset (Fin (2 * n)) → ℝ) : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    if _hcap : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
      poolPairsStage2PosSched hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap
    else
      .halt (fun _ => 0) 0
  let Sfull : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedBind Sbell Sstage2
  have hη_le1 : η ≤ 1 := hη1.le
  have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / ξ) := paperLog_ge_one _
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη4_eq : η ^ (-4 : ℤ) = 1 / η ^ 4 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη4_ge1 : 1 ≤ η ^ (-4 : ℤ) := by
    rw [hη4_eq, one_le_div (pow_pos hη0 4)]; exact pow_le_one₀ hη0.le hη_le1
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη_le1
  have hmBell_le : (mBell : ℝ) ≤ 225 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by
      have := paperLog_pos ((n : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsShots_le : (sShots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) by
      have := paperLog_pos ((n : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hsing_le : (singCap : ℝ) ≤ 4 * η ^ (-2 : ℤ) := by
    rw [hη2_eq, mul_one_div]; exact Nat.floor_le (by positivity)
  have hlog2n : 3 * Real.log (2 * (n : ℝ)) + 1 ≤ 6 * paperLog ((n : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ ((n : ℝ) / ξ) ^ 2 := by
      have hnd : (2 : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; linarith
      have hn_le : (n : ℝ) ≤ (n : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
      nlinarith
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    calc 3 * Real.log (2 * (n : ℝ)) + 1
        ≤ 3 * Real.log (((n : ℝ) / ξ) ^ 2) + 1 := by linarith [Real.log_le_log (by positivity) h2n_le]
      _ = 6 * Real.log ((n : ℝ) / ξ) + 1 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 6 * (paperLog ((n : ℝ) / ξ) * Real.log 2) + 1 := by
          linarith [log_le_paperLog_mul_log_two (x := (n : ℝ) / ξ)]
      _ ≤ 6 * paperLog ((n : ℝ) / ξ) := by nlinarith
  have hTcap_le : (Tcap : ℝ) ≤ 1000 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 +
        3 * Real.log (2 * (n : ℝ)) + 1) by
      have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      positivity)
    have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
    have hinside : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
        17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have h6 : 6 * paperLog ((n : ℝ) / ξ) ≤ 6 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        nlinarith [paperLog_pos ((n : ℝ) / ξ)]
      have hprod : (sShots : ℝ) * Real.log 2 ≤ 15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ) * (7 / 10) :=
        mul_le_mul hsShots_le hln2 (Real.log_pos one_lt_two).le (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
      linarith
    have hmul : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤
        48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hsq : (48 / η ^ 2) * (17 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          48 * 17 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']
      exact (mul_le_mul_of_nonneg_left hinside (by positivity)).trans (le_of_eq hsq)
    have h1 : 1 ≤ η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by nlinarith
    linarith
  have hNtot_le : (Ntot : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
    dsimp [Ntot]; push_cast
    have hprod_sing : (singCap : ℝ) * (sShots : ℝ) ≤ 60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
      have hmul := mul_le_mul hsing_le hsShots_le (Nat.cast_nonneg _) (by positivity)
      have heq : 4 * η ^ (-2 : ℤ) * (15 * η ^ (-2 : ℤ) * paperLog ((n : ℝ) / ξ)) =
          60 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) := by
        rw [hη2_eq, hη4_eq]; field_simp [hη0.ne']; ring
      linarith
    linarith
  have hsShots_pos : 0 < sShots := Nat.ceil_pos.mpr (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
  have hBfull : Sfull.Bounded Ntot (2 * (2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (Ntot + 1)) := by
    have hBbell : Sbell.Bounded (2 * mBell) (2 * (2 * n) ^ 3 + 1) (8 * (2 * n) ^ 3 * (mBell + 1)) := by
      have hseq := (Table3Schedule.schedSeqBellSteps_bounded H i hi Lbell mBell).mono
        le_rfl (by omega : allSupps.card ≤ 2 * (2 * n) ^ 3 + 1) le_rfl
      simpa using Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3 * (mBell + 1)) hseq
    have hBstage2 : ∀ bEst, (Sstage2 bEst).Bounded (singCap * sShots + Tcap)
        (2 * (2 * n) ^ 3 + 1)
        (singCap * (8 * (sShots + 1)) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)) := by
      intro bEst; dsimp only [Sstage2]
      split_ifs with hcap
      · exact (poolPairsStage2PosSched_bounded hn1 H i hi _ _ _ sShots Tcap).mono
          (Nat.add_le_add_right (Nat.mul_le_mul_right sShots hcap.1) Tcap)
          (by omega)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap.1) _)
      · exact Nat.zero_le _
    refine (Table3Schedule.schedBind_bounded hBbell hBstage2).mono (by dsimp [Ntot]; omega) (by simp) ?_
    have hsing_post : singCap * (8 * (sShots + 1)) ≤ 16 * (2 * n) ^ 3 * (singCap * sShots) := by
      have h1 : sShots + 1 ≤ 2 * sShots := by omega
      have h2 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
      calc singCap * (8 * (sShots + 1)) ≤ singCap * (8 * (2 * sShots)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h1)
        _ = 16 * (singCap * sShots) := by ring
        _ ≤ 16 * (2 * n) ^ 3 * (singCap * sShots) := by
            have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (singCap * sShots) h2)
            simpa [mul_assoc] using this
    have h8m : 8 * (2 * n) ^ 3 * (mBell + 1) ≤ 8 * (2 * n) ^ 3 * (2 * mBell + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hcomb : 8 * (2 * n) ^ 3 * (2 * mBell + 1) +
        (16 * (2 * n) ^ 3 * (singCap * sShots) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)) ≤
        32 * (2 * n) ^ 3 * (2 * mBell + singCap * sShots + Tcap + 1) := by
      set B3 := (2 * n) ^ 3
      calc 8 * B3 * (2 * mBell + 1) + (16 * B3 * (singCap * sShots) + (8 * B3 * (Tcap + 1) + 8 * B3))
          = B3 * (16 * mBell + 16 * (singCap * sShots) + 8 * Tcap + 24) := by ring
        _ ≤ B3 * (32 * (2 * mBell + singCap * sShots + Tcap + 1)) := Nat.mul_le_mul_left B3 (by omega)
        _ = 32 * B3 * (2 * mBell + singCap * sShots + Tcap + 1) := by ring
    dsimp only [Ntot]; omega
  have hsN : sShots ≤ Ntot := by
    have hcap : 1 ≤ singCap := Nat.le_floor (by
      push_cast
      rw [le_div_iff₀ (pow_pos hη0 2)]
      nlinarith)
    have := Nat.mul_le_mul_right sShots hcap
    dsimp only [Ntot]
    omega
  have htN : Tcap ≤ Ntot := by dsimp only [Ntot]; omega
  let Estage2 (bEst : Finset (Fin (2 * n)) → ℝ) : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * Ntot)) 2 :=
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    if _hcap : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card then
      pairsStage2Scores hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap Ntot hsN htN
    else
      .halt (fun _ => emptyScore) 0
  let Efull := Table3Schedule.schedBind Sbell Estage2
  let decode : (Finset (Fin (2 * n)) → EmpiricalScore (2 * Ntot)) → Finset (Fin (2 * n)) → ℝ :=
    fun est T => (est T).mean
  have hE : schedMap decode 0 Efull = Sfull := by
    unfold Efull Sfull
    rw [scoreMap_bind]
    congr 1
    funext bEst
    dsimp only [Estage2, Sstage2]
    split_ifs
    · exact pairsStage2Scores_exact hn1 H i hi _ _ _ _ _ Ntot hsN htN
    · change Table3Schedule.halt (fun _ => (emptyScore (N := 2 * Ntot)).mean) 0 = _
      simp only [emptyScore_mean]
  refine ⟨Ntot, Efull, hNtot_le, (scoreMap_bounded_iff decode Efull).mp (hE.symm ▸ hBfull), ?_⟩
  intro ρ
  rw [← probEvent_protocolMap decode Efull.toIdeal (AdaptiveBatchProtocol.iidSupply ρ)
      (fun est : Finset (Fin (2 * n)) → ℝ => ∀ T : Finset (Fin (2 * n)),
        (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η),
      ← Table3Schedule.schedMap_toIdeal decode 0 Efull, hE]
  rw [ge_iff_le]
  let Pbell := Sbell.toIdeal
  let Pstage2 := fun bEst => (Sstage2 bEst).toIdeal
  have hSfull_eq : Sfull.toIdeal = protocolBind Pbell Pstage2 := Table3Schedule.schedBind_toIdeal Sbell Sstage2
  rw [probEvent_protocol_eq hSfull_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T : Finset (Fin (2 * n)),
        (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T ∈ allSupps, η < |est T - H.componentZ ρ i T|
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)),
        (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badFinal, allSupps, Finset.mem_union, Finset.mem_image, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with hS | ⟨e, he, rfl⟩; exact Or.inl hS; exact Or.inr ⟨e, he, rfl⟩, h2⟩,
      fun ⟨h1, h2⟩ => ⟨by rcases h1 with hS | ⟨e, he, rfl⟩; exact Or.inl hS; exact Or.inr ⟨e, he, rfl⟩, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pbell Pstage2)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith
  let badBell : (Finset (Fin (2 * n)) → ℝ) → Prop := fun bEst =>
    ∃ T ∈ allSupps, η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|
  have hPbell_eq : Pbell = protocolMap
      (fun outcomes T =>
        if hT : T ∈ allSupps then
          let r := eAll.symm ⟨T, hT⟩
          (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t)
        else 0)
      (protocolSeqSteps (B := 2) 2 le_rfl (T := mBell)
        (fun _ => Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool)))
        (fun _ => card_shiftedBell_pos H i hi)
        (fun _ => shiftedBellPOVM H i hi Lbell)) := by
    dsimp only [Pbell, Sbell]
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqBellSteps_toIdeal]
  have hBell_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badBell (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    refine (probEvent_biUnion_le _ allSupps _).trans ?_
    have hper : ∀ T ∈ allSupps,
        probEvent (AdaptiveBatchProtocol.transcriptLaw Pbell (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => η ^ 2 / 4 < |(AdaptiveBatchProtocol.transcriptOut t) T - (H.componentZ ρ i T) ^ 2|) ≤
          ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
      intro T hT
      rw [probEvent_protocol_eq hPbell_eq _ (fun bEst : Finset (Fin (2 * n)) → ℝ =>
          η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|),
        probEvent_protocolMap (E := fun bEst : Finset (Fin (2 * n)) → ℝ =>
          η ^ 2 / 4 < |bEst T - (H.componentZ ρ i T) ^ 2|),
        probEvent_protocolSeqSteps (E := fun outcomes : Fin mBell → Fin (Fintype.card ((H.ι × H.ι) × (Fin allSupps.card → Bool))) =>
          η ^ 2 / 4 < |(if hT' : T ∈ allSupps then
              (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
            else 0) - (H.componentZ ρ i T) ^ 2|)]
      let r := eAll.symm ⟨T, hT⟩
      have hLr : Lbell r = T := by simp [Lbell, r]
      have hmBell_pos : 0 < mBell := Nat.ceil_pos.mpr (by have := paperLog_pos ((n : ℝ) / ξ); positivity)
      have hmono : probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
          (fun outcomes => η ^ 2 / 4 <
            |(if hT' : T ∈ allSupps then
                (mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell (eAll.symm ⟨T, hT'⟩) (outcomes t)
              else 0) - (H.componentZ ρ i T) ^ 2|) ≤
          probEvent (probProdPi (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2)))
            (fun outcomes => η ^ 2 / 4 ≤
              |(mBell : ℝ)⁻¹ * ∑ t : Fin mBell, shiftedBellSample H i Lbell r (outcomes t) -
                (H.componentZ ρ i (Lbell r)) ^ 2|) := by
        apply probEvent_mono; intro outcomes h
        simp only [hT, ↓reduceDIte] at h; rw [hLr]; exact h.le
      refine hmono.trans ?_
      have hh := hoeffding_subset_avg
        (fun _ : Fin mBell => (shiftedBellPOVM H i hi Lbell).measure (ρ ⊗ᴹ^ 2))
        (fun _ y => shiftedBellSample H i Lbell r y)
        Finset.univ (by simpa using hmBell_pos)
        (fun _ _ y => shiftedBellSample_bounds H i Lbell r y)
        (fun _ _ => shiftedBellPOVM_expect H i hi Lbell r ρ)
        (τ := η ^ 2 / 4) (by positivity)
      simp only [Finset.card_univ, Fintype.card_fin] at hh
      refine hh.trans ?_
      have hmBell_ge : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (mBell : ℝ) := Nat.le_ceil _
      have hexp_arg : -((mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2) ≤
          -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
        have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hmBell_ge (show 0 ≤ (η ^ 2 / 4) ^ 2 / 2 by positivity)
          have hsimp : 32 * η ^ (-4 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * ((η ^ 2 / 4) ^ 2 / 2) =
              7 * paperLog ((n : ℝ) / ξ) := by rw [hη4_eq]; field_simp [hη0.ne']; ring
          linarith
        linarith
      calc 2 * Real.exp (-(mBell : ℝ) * (η ^ 2 / 4) ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
    calc ∑ T ∈ allSupps, _ ≤ ∑ _T ∈ allSupps, ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := Finset.sum_le_sum hper
      _ = (allSupps.card : ℝ) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
          mul_le_mul_of_nonneg_right hallSupps_card (by positivity)
      _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hStage2_fail : ∀ bEst, ¬ badBell bEst →
      probEvent (AdaptiveBatchProtocol.transcriptLaw (Pstage2 bEst) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    intro bEst hgood
    have hbell_ok : ∀ T ∈ allSupps, |bEst T - (H.componentZ ρ i T) ^ 2| ≤ η ^ 2 / 4 := by
      intro T hT; by_contra hlt; push Not at hlt; exact hgood ⟨T, hT, hlt⟩
    let Ssing := (singletonsAt n i).filter (fun T => η ^ 2 / 2 < bEst T)
    let Strip := (triplesAt n i).filter (fun e => η ^ 2 / 2 < bEst (insert i e))
    let pick := pickHeavyMatching hn1 Strip
    have hsing_large : ∀ T ∈ Ssing, η ^ 2 / 4 < (H.componentZ ρ i T) ^ 2 := fun T hT => by
      have h1 := Finset.mem_filter.mp hT
      have h2 := abs_sub_le_iff.mp (hbell_ok T (Finset.mem_union_left _ h1.1))
      linarith only [h1.2, h2.1]
    have htrip_large : ∀ e ∈ Strip, η ^ 2 / 4 < (H.componentZ ρ i (insert i e)) ^ 2 := fun e he => by
      have h1 := Finset.mem_filter.mp he
      have h2 := abs_sub_le_iff.mp (hbell_ok (insert i e)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1.1)))
      linarith only [h1.2, h2.1]
    have hsing_cap : Ssing.card ≤ singCap := by
      have hanti : ∀ T₁ ∈ Ssing, ∀ T₂ ∈ Ssing, T₁ ≠ T₂ →
          majoranaWord n T₁ * majoranaWord n T₂ = -(majoranaWord n T₂ * majoranaWord n T₁) := by
        intro T₁ h1 T₂ h2 hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j₂, hj₂, rfl⟩
        have hne_i1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
        have hne_j : j₁ ≠ j₂ := fun h => hne (by rw [h])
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
        · rw [Finset.card_pair hne_i1.symm]; exact ⟨1, rfl⟩
        · rw [hinter, Finset.card_singleton]; exact ⟨0, rfl⟩
      have hsum := H.componentZ_anticomm_sum_sq_le_one ρ i Ssing hanti
      have hlow : (Ssing.card : ℝ) * (η ^ 2 / 4) ≤ ∑ T ∈ Ssing, (H.componentZ ρ i T) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun T hT => (hsing_large T hT).le
      exact Nat.le_floor (by rw [le_div_iff₀ (pow_pos hη0 2)]; linarith only [hlow, hsum])
    have htrip_cov : ∀ e ∈ Strip, sShots ≤
        (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card := by
      refine halving_schedule_coverage Strip pick (α_frac := η ^ 2 / 24)
        (by positivity) (fun w => pickHeavyMatching_subset hn1 Strip w) ?_ Tcap sShots ?_
      · intro w hw
        have hlem := (lem_triple hn1 i Strip
          (fun e he => triplesAt_mem_iff.mp (Finset.mem_filter.mp he).1)
          (fun _ => 1) (fun _ _ => Or.inl rfl) w hw).2 H ρ
        have hlow : (η ^ 2 / 4) * ∑ e ∈ Strip, w e ≤
            ∑ e ∈ Strip, w e * (H.componentZ ρ i (insert i e)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e he => ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (htrip_large e he).le (hw e he)
        have hmax_eq : ∑ e ∈ pick w, w e = maxGreedyMatchingWeight hn1 Strip w :=
          pickHeavyMatching_weight_eq hn1 Strip w
        linarith only [hlem, hlow, hmax_eq]
      · have hStrip_card : (Strip.card : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_triplesAt_le n i)
        have hTge : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) ≤ (Tcap : ℝ) :=
          Nat.le_ceil _
        have h1 : (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 ≤
            (Tcap : ℝ) * (η ^ 2 / 24) / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hTge
            (show (0 : ℝ) ≤ (η ^ 2 / 24) / 2 by positivity)
          have hsimp : (48 / η ^ 2) * ((sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1) *
              ((η ^ 2 / 24) / 2) = (sShots : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1 := by
            field_simp [hη0.ne']; ring
          linarith only [hmul, hsimp]
        have hpow_eq : (2 * (n : ℝ)) ^ 3 = Real.exp (3 * Real.log (2 * (n : ℝ))) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (pow_pos (mul_pos zero_lt_two hn_pos) 3)]
        have hrhs_eq : (1 / 2 : ℝ) ^ sShots = Real.exp (-((sShots : ℝ) * Real.log 2)) := by
          rw [one_div, inv_pow, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos zero_lt_two sShots)]
        have hexp_lt : (2 * (n : ℝ)) ^ 3 * Real.exp (-(Tcap : ℝ) * (η ^ 2 / 24) / 2) < (1 / 2 : ℝ) ^ sShots := by
          rw [hpow_eq, hrhs_eq, ← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith only [h1])
        exact (mul_le_mul_of_nonneg_right hStrip_card (Real.exp_pos _).le).trans_lt hexp_lt
    have hcap_ok : Ssing.card ≤ singCap ∧
        ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)).card :=
      ⟨hsing_cap, htrip_cov⟩
    have hP2_eq : Pstage2 bEst = poolPairsStage2Pos hn1 H i hi Ssing Strip (Finset.filter_subset _ _) sShots Tcap := by
      dsimp only [Pstage2, Sstage2]
      rw [dite_eq_left hcap_ok, poolPairsStage2PosSched_toIdeal]
    rw [probEvent_protocol_eq hP2_eq _ badFinal]
    have hstage2_ub := stage2_fail_allSupps_empirical hn1 H i hi bEst hη0 hsShots_pos ρ hbell_ok htrip_cov
    have hexp_bound : 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2) ≤ ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by
      have hs_ge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) ≤ (sShots : ℝ) := Nat.le_ceil _
      have hexp : -(sShots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ) := by
        have h1 : 7 * paperLog ((n : ℝ) / ξ) ≤ (sShots : ℝ) * η ^ 2 / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hs_ge (div_nonneg (sq_nonneg η) zero_le_two)
          have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((n : ℝ) / ξ)) * (η ^ 2 / 2) =
              7 * paperLog ((n : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
          linarith only [hmul, hsimp]
        linarith only [h1, hlog_all]
      calc 2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
        _ = 2 * (4 * (2 * (2 * (n : ℝ)) ^ 3) / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3)) := by field_simp [hξ0.ne', hn_pos.ne']; ring
    calc _ ≤ (allSupps.card : ℝ) * (2 * Real.exp (-(sShots : ℝ) * η ^ 2 / 2)) := hstage2_ub
      _ ≤ (2 * (2 * (n : ℝ)) ^ 3) * (ξ / (2 * (2 * (2 * (n : ℝ)) ^ 3))) :=
          mul_le_mul hallSupps_card hexp_bound (mul_nonneg zero_le_two (Real.exp_pos _).le)
            (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3))
      _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hcomb := probEvent_protocolBind_le Pbell Pstage2 (AdaptiveBatchProtocol.iidSupply ρ)
    badBell badFinal (by positivity) hBell_fail hStage2_fail
  linarith

end WUP.FermionicPool
end
