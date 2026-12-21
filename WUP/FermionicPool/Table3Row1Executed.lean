import WUP.FermionicPool.Table3Row1Pruning
import WUP.FermionicPool.Table3Row1Budgets

/-! The fixed-index proof retains the actual schedule inside both statistical
arguments. The work bound is obtained by composing bit controllers and RAM
guards and is independent of all terminal annotations in the ideal schedule.
The concentration and copy arithmetic below follow Table3Row1Empirical.
-/
noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations Table3Schedule
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Row1Run
private theorem row1FixedIndexSched_small {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      Lift (means N) S N (row1FixedPost n (Fintype.card H.ι) N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hpair_all := pairCapOk_triplesAt' i
  have hlog_small : Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) ≤ 7 * paperLog ((m : ℝ) / ξ) := by
    have h2n_le : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsmall
    have hpow : 4 * (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 8 := by
      have h4 : (4 : ℝ) ≤ ((m : ℝ) / ξ) ^ 2 := by nlinarith
      have h6 : (2 * (n : ℝ)) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
        rw [div_pow]
        have hnum : (2 * (n : ℝ)) ^ 3 ≤ (m : ℝ) ^ 6 := by
          calc (2 * (n : ℝ)) ^ 3 ≤ ((m : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h2n_le 3
            _ = (m : ℝ) ^ 6 := by ring
        have hden : ξ ^ 6 ≤ ξ := by have : ξ ^ 5 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le; nlinarith
        exact (div_le_div_of_nonneg_right hnum hξ0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      calc 4 * (2 * (n : ℝ)) ^ 3 / ξ = 4 * ((2 * (n : ℝ)) ^ 3 / ξ) := by ring
        _ ≤ ((m : ℝ) / ξ) ^ 2 * ((m : ℝ) / ξ) ^ 6 := mul_le_mul h4 h6 (by positivity) (by positivity)
        _ = ((m : ℝ) / ξ) ^ 8 := by ring
    calc Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)
        ≤ Real.log (((m : ℝ) / ξ) ^ 8) := Real.log_le_log (by positivity) hpow
      _ = 8 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 8
      _ ≤ 8 * (paperLog ((m : ℝ) / ξ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
      _ ≤ 7 * paperLog ((m : ℝ) / ξ) := by nlinarith [paperLog_pos ((m : ℝ) / ξ)]
  let shots : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)))
  have hshots_pos : 0 < shots := Nat.ceil_pos.mpr (by have := paperLog_pos ((m : ℝ) / ξ); positivity)
  have hshots_le : (shots : ℝ) ≤ 15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) by
      have := paperLog_pos ((m : ℝ) / ξ); positivity)
    have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith
    linarith
  have hexp_dir : 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) ≤ ξ / (2 * (2 * (n : ℝ)) ^ 3) := by
    have hge : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) ≤ (shots : ℝ) := Nat.le_ceil _
    have harg : -(shots : ℝ) * η ^ 2 / 2 ≤ -Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ) := by
      have h1 : 7 * paperLog ((m : ℝ) / ξ) ≤ (shots : ℝ) * η ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
        have hsimp : 2 * η ^ (-2 : ℤ) * (7 * paperLog ((m : ℝ) / ξ)) * (η ^ 2 / 2) =
            7 * paperLog ((m : ℝ) / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
        linarith only [hmul, hsimp]
      linarith only [h1, hlog_small]
    calc 2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 3 / ξ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (4 * (2 * (n : ℝ)) ^ 3 / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ξ / (2 * (2 * (n : ℝ)) ^ 3) := by field_simp [hξ0.ne', hn_pos.ne']; ring
  have hcopies_bound : ((2 * n * shots + 4 * n * (2 * n) * shots : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    push_cast
    have h2n_le_n2 : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hrew : 2 * (n : ℝ) * (shots : ℝ) + 4 * (n : ℝ) * (2 * (n : ℝ)) * (shots : ℝ) =
        (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ) := by ring
    rw [hrew]
    calc (2 * (n : ℝ) + 8 * (n : ℝ) ^ 2) * (shots : ℝ)
        ≤ (9 * (n : ℝ) ^ 2) * (15 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) :=
          mul_le_mul (by linarith) hshots_le (Nat.cast_nonneg shots) (by positivity)
      _ = 135 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by ring
      _ ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
          have : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
            have := paperLog_pos ((m : ℝ) / ξ); positivity
          linarith [show 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
            200000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  let Ppart := (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all).1
  have hPpart_num : Ppart.numGroups = 4 * n * (2 * n) :=
    (pairCapPartition (triplesAt n i) (fun e he => (triplesAt_mem_iff.mp he).1) (2 * n) hpair_all).2
  let Sdir : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
    Table3Schedule.schedBind (measureSingletonsSched H i hi shots hshots_pos) fun estSing =>
      Table3Schedule.schedMap
        (fun estTrip T =>
          if T ∈ singletonsAt n i then estSing T
          else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched H i hi Finset.Subset.rfl Ppart shots hshots_pos)
  have hle : shots ≤ 2 * n * shots + 4 * n * (2 * n) * shots :=
    (Nat.le_mul_of_pos_left shots (by omega : 0 < 2 * n)).trans (Nat.le_add_right _ _)
  refine ⟨_, Sdir, hcopies_bound, ?_, ?_⟩
  · refine Lift.mono (c := 2*n*shots + Ppart.numGroups*shots)
      (w := 2*n*shots*row1RouteUnit n (Fintype.card H.ι) +
        (partitionWork n (2*n) + Ppart.numGroups*shots*row1RouteUnit n (Fintype.card H.ι)))
      ?_ (by rw [hPpart_num])
      (by
        let N := 2*n*shots + 4*n*(2*n)*shots
        have hpos : 0 < N := by unfold N; positivity
        have hq : partitionWork n (2*n) ≤ partitionWork n (2*n+N) := by
          unfold partitionWork
          gcongr; omega
        have hh := hq.trans (Nat.le_mul_of_pos_left _ hpos)
        unfold N at hh
        rw [hPpart_num]
        unfold row1FixedPost row1Unit
        simp only [Nat.mul_add, Nat.add_mul] at hh ⊢
        omega)
    refine liftBind (singleLift i hi shots hshots_pos hle) ?_
    intro sing
    refine liftWire (pairLift i hi (S := triplesAt n i) Finset.Subset.rfl (fun e he => (triplesAt_mem_iff.mp he).1) (2*n) hpair_all shots hshots_pos hle)
      (fun trip T => if T ∈ singletonsAt n i then sing T
        else if T.erase i ∈ triplesAt n i ∧ T = insert i (T.erase i) then trip (T.erase i)
        else emptyScore) ?_
    intro trip
    funext T
    simp only [means]
    split_ifs <;> simp
  intro ρ
  rw [ge_iff_le]
  have hSdir_eq : Sdir.toIdeal =
      protocolBind (measureSingletonsProtocol H i hi shots hshots_pos) fun estSing =>
        protocolMap
          (fun estTrip T =>
            if T ∈ singletonsAt n i then estSing T
            else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
            else 0)
          (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos) := by
    dsimp only [Sdir]
    rw [Table3Schedule.schedBind_toIdeal, measureSingletonsSched_toIdeal]
    congr 1; funext estSing
    rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
  rw [probEvent_protocol_eq hSdir_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
  let badAll : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      η < |est T - H.componentZ ρ i T|
  let Psmall := protocolBind (measureSingletonsProtocol H i hi shots hshots_pos) fun estSing =>
      protocolMap (fun estTrip T =>
        if T ∈ singletonsAt n i then estSing T
        else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
        else 0) (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badAll, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hfail : probEvent (AdaptiveBatchProtocol.transcriptLaw Psmall (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by
    linarith only [hcompl, hfail]
  have hSing_le : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (measureSingletonsProtocol H i hi shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
          measureSingletonsProtocol_fail_le H i hi shots hshots_pos ρ hη0.le
      _ ≤ (2 * (n : ℝ)) * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_dir (mul_nonneg zero_le_two hn_pos.le)
      _ ≤ ξ / 2 := by
          have h1 : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ 3 := by nlinarith [h2n_ge4, sq_nonneg (2 * (n : ℝ))]
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos zero_lt_two (pow_pos (mul_pos zero_lt_two hn_pos) 3)) zero_lt_two]
          nlinarith only [h1, hξ0]
  have hTrip_le : ∀ estSing, ¬ badSing estSing →
      probEvent (AdaptiveBatchProtocol.transcriptLaw
        (protocolMap (fun estTrip T =>
            if T ∈ singletonsAt n i then estSing T
            else if (T.erase i) ∈ triplesAt n i ∧ T = insert i (T.erase i) then estTrip (T.erase i)
            else 0)
          (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos))
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badAll (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    intro estSing hgood
    rw [probEvent_protocolMap (E := badAll)]
    refine (probEvent_mono _
        (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) e -
          H.componentZ ρ i (insert i e)|) ?_).trans ((probEvent_biUnion_le _ (triplesAt n i) _).trans ?_)
    · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
      · exfalso; simp only [hT1, ↓reduceIte] at hTbad; exact hgood ⟨T, hT1, hTbad⟩
      · have hnotS : insert i e ∉ singletonsAt n i := by
          intro hS; rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
          have h1 : (insert i e).card = 4 := by
            rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
          have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair (Finset.mem_erase.mp hj).1.symm
          rw [← heq] at h1; omega
        have herase : (insert i e).erase i = e := Finset.erase_insert (triplesAt_mem_iff.mp heT).2
        have hcond : (insert i e).erase i ∈ triplesAt n i ∧ insert i e = insert i ((insert i e).erase i) :=
          ⟨by rw [herase]; exact heT, by rw [herase]⟩
        dsimp only at hTbad; split_ifs at hTbad; rw [herase] at hTbad
        exact ⟨e, heT, hTbad⟩
    · have hper : ∀ e ∈ triplesAt n i,
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|) ≤
            2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2) := by
        intro e heT
        have hm := probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
            (measurePartitionProtocol H i hi Finset.Subset.rfl Ppart shots hshots_pos)
            (AdaptiveBatchProtocol.iidSupply ρ))
          (E := fun t => η < |(AdaptiveBatchProtocol.transcriptOut t) e - H.componentZ ρ i (insert i e)|)
          (F := fun t => ∀ e' ∈ ({e} : Finset _), η ≤ |(AdaptiveBatchProtocol.transcriptOut t) e' - H.componentZ ρ i (insert i e')|)
          (fun t ht e' he' => by rw [Finset.mem_singleton.mp he']; exact ht.le)
        have hj := measurePartitionProtocol_joint_dev_le H i hi Finset.Subset.rfl Ppart shots hshots_pos ρ {e}
          (Finset.singleton_subset_iff.mpr heT)
          (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
          hη0.le
        simpa only [Finset.card_singleton, pow_one] using hm.trans hj
      calc ∑ e ∈ triplesAt n i, _ ≤ ∑ _e ∈ triplesAt n i, (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) :=
            Finset.sum_le_sum hper
        _ = ((triplesAt n i).card : ℝ) * (2 * Real.exp (-(shots : ℝ) * η ^ 2 / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (2 * (2 * (n : ℝ)) ^ 3)) :=
            mul_le_mul (by exact_mod_cast card_triplesAt_le n i) hexp_dir
              (mul_nonneg zero_le_two (Real.exp_pos _).le) (pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 3)
        _ = ξ / 2 := by field_simp [hn_pos.ne']
  have hcomb := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
    badSing badAll (div_nonneg hξ0.le zero_le_two) hSing_le hTrip_le
  linarith only [hcomb]

private theorem row1FixedIndexSched_prune {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      Lift (means N) S N (row1FixedPost n (Fintype.card H.ι) N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith only [hη0, hη1]
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  let d : ℕ := 2 * n
  let J : ℕ := (Nat.clog 2 d + 1) / 2
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
  let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hsm : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_lt1 : ∀ s, p_s s < 1 := fun s => by
    dsimp [p_s]; rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 + s) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hm17_r])
    nlinarith only [h1, h2, hξ1]
  have hshots_pos : ∀ s, 0 < shots s := fun s =>
    Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos (by rw [one_lt_div (hps_pos s)]; linarith [hps_lt1 s])))
  have hsRec_pos : 0 < sRec :=
    Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos (by
      rw [one_lt_div hξ0]
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      linarith only [hd3, hξ1])))
  have hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤ p_s s := by
    intro s
    have hge : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) ≤ (shots s : ℝ) := Nat.le_ceil _
    have harg : -(shots s : ℝ) * (η / 4) ^ 2 / 2 ≤ -Real.log (2 / p_s s) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg (η / 4)) zero_le_two)
      have hsimp : 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) * ((η / 4) ^ 2 / 2) = Real.log (2 / p_s s) := by
        rw [hη2_eq]; field_simp [hη0.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (2 / p_s s)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (2 / p_s s)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two (hps_pos s))]
      _ = p_s s := by field_simp [(hps_pos s).ne']
  have hexp_rec : 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2) ≤ ξ / (4 * (2 * (n : ℝ)) ^ 3) := by
    have hd_eq : (d : ℝ) = 2 * (n : ℝ) := by dsimp [d]; push_cast; ring
    have hge : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ (sRec : ℝ) := Nat.le_ceil _
    have harg : -(sRec : ℝ) * η ^ 2 / 2 ≤ -Real.log (8 * (d : ℝ) ^ 3 / ξ) := by
      have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg η) zero_le_two)
      have hsimp : 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) * (η ^ 2 / 2) =
          Real.log (8 * (d : ℝ) ^ 3 / ξ) := by rw [hη2_eq]; field_simp [hη0.ne']
      linarith only [hmul, hsimp]
    calc 2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)
        ≤ 2 * Real.exp (-Real.log (8 * (d : ℝ) ^ 3 / ξ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (8 * (d : ℝ) ^ 3 / ξ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ξ / (4 * (d : ℝ) ^ 3) := by field_simp [hξ0.ne', hd_pos.ne']; ring
      _ = ξ / (4 * (2 * (n : ℝ)) ^ 3) := by rw [hd_eq]
  let Sprune := pruneRoundsSched H i hi Δ shots hshots_pos η J
  let Srec : Finset (Finset (Fin (2 * n))) × Bool → Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1
    | (_, true) => .halt (fun _ => 0) 0
    | (S, false) =>
        Table3Schedule.schedBind (measureSingletonsSched H i hi sRec hsRec_pos) fun estSing =>
          Table3Schedule.schedMap
            (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (8 * (2 * n) ^ 3)
            (recoveryTriplesSched H i hi S m sRec hsRec_pos)
  let Sfull := Table3Schedule.schedBind Sprune Srec
  let Ntot : ℕ := (∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec)
  have hcopies_bound : (Ntot : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
    row1Prune_copies_le hn hη0 hη1 hξ0 hξ1 hsmall
  have hle : sRec ≤ Ntot := by
    have hle' := Nat.le_mul_of_pos_left sRec (by omega : 0 < 2 * n)
    dsimp only [Ntot]; omega
  refine ⟨Ntot, Sfull, hcopies_bound, ?_, ?_⟩
  · let r := 16*n*m*sRec + 2*n*sRec
    let w := row1Unit n (Fintype.card H.ι) Ntot
    have hl : ∀ st, Lift (means Ntot) (Srec st) r (r*w) := by
      rintro ⟨S, b⟩
      cases b
      · dsimp only [Srec]
        unfold r
        rw [Nat.add_comm (16*n*m*sRec), Nat.add_mul]
        have hb : 2*n*sRec*row1RouteUnit n (Fintype.card H.ι) ≤ 2*n*sRec*w :=
          Nat.mul_le_mul_left _ (by unfold w row1Unit; omega)
        refine liftBind ((singleLift i hi sRec hsRec_pos hle).mono le_rfl hb) ?_
        intro sing
        refine liftWire (recLift i hi S m sRec (by omega) (by unfold Ntot; omega) hsRec_pos hle)
          (fun trip T => if T ∈ singletonsAt n i then sing T else trip T) ?_
        intro trip
        funext T
        simp only [means]
        split_ifs <;> rfl
      · exact ⟨.halt (fun _ => emptyScore) 0, by
          change Table3Schedule.halt (means Ntot (fun _ => emptyScore)) 0 = _
          unfold means; simp [Srec], fun _ _ => .halt _ _⟩
    choose V hv ex using hl
    refine ⟨schedBind Sprune V, ?_, fun p hp => ?_⟩
    · rw [scoreMap_bind]; exact congrArg (schedBind Sprune) (funext hv)
    have hΔ : ∀ s, 0 < Δ s := by intro s; unfold Δ; split <;> omega
    have hP := rounds i hi Δ shots hshots_pos hΔ hη0 hη1 hp J (N := Ntot)
      (by unfold Ntot; omega)
    have hc := hP.bind (K := V) (fun st => ex st p hp)
    rw [max_self, ← Nat.add_mul] at hc
    exact hc
  intro ρ
  rw [ge_iff_le]
  let Pprune := pruneRoundsProtocol H i hi Δ shots hshots_pos η J
  let Prec := fun st => (Srec st).toIdeal
  have hSfull_eq : Sfull.toIdeal = protocolBind Pprune Prec := by
    dsimp only [Sfull, Sprune]
    rw [Table3Schedule.schedBind_toIdeal, pruneRoundsSched_toIdeal]
  rw [probEvent_protocol_eq hSfull_eq _ (fun est : Finset (Fin (2 * n)) → ℝ =>
      ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |est T - H.componentZ ρ i T| ≤ η)]
  obtain ⟨_, hBpair, C, W, hC_card, hW_sub, hW_card, hWitness⟩ := single_witness_structure H i ρ hη0 hη1
  let Bset : Finset (Finset (Fin (2 * n))) :=
    (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
  let badPrune : (Finset (Finset (Fin (2 * n))) × Bool) → Prop := fun st =>
    st.2 = true ∨ ¬ (st.1 ⊆ Bset) ∨ ¬ (W ⊆ st.1)
  let badFinal : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    ∃ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) ∧
      η < |est T - H.componentZ ρ i T|
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
        (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) := by
    rw [← probEvent_compl]; congr 1; funext t; apply propext
    simp only [badFinal, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (protocolBind Pprune Prec)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ by linarith only [hcompl, hbad]
  have hPrune_fail : probEvent (AdaptiveBatchProtocol.transcriptLaw Pprune (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => badPrune (AdaptiveBatchProtocol.transcriptOut t)) ≤ 3 * ξ / 8 :=
    row1Prune_phase_fail_le H i hi hη0 hη1 hξ0 hξ1 hsmall ρ W hBpair hW_sub hW_card
      Δ shots hshots_pos (fun s => by dsimp only [Δ, d, t_s]; split_ifs <;> simp [m]) hexp_s
  have hRec_fail : ∀ st, ¬ badPrune st →
      probEvent (AdaptiveBatchProtocol.transcriptLaw (Prec st) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 2 := by
    rintro ⟨S, b⟩ hgood
    have hb : b = false := Bool.eq_false_iff.mpr fun h => hgood (Or.inl h)
    subst hb
    have hSB : S ⊆ Bset := by by_contra h; exact hgood (Or.inr (Or.inl h))
    have hWS : W ⊆ S := by by_contra h; exact hgood (Or.inr (Or.inr h))
    have hsubT : S ⊆ triplesAt n i := hSB.trans (Finset.filter_subset _ _)
    have hcapS : pairCapOk S m := fun u v huv =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hSB)).trans (hBpair u v huv)
    obtain ⟨hMC, hHcov⟩ := hWitness S hSB hWS
    have hMle : (Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)).card ≤
        3 * m := (Finset.card_le_card hMC).trans hC_card
    have hPrec_eq : Prec (S, false) =
        protocolBind (measureSingletonsProtocol H i hi sRec hsRec_pos) fun estSing =>
          protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (recoveryTriplesProtocol H i hi S m sRec hsRec_pos) := by
      dsimp only [Prec, Srec]
      rw [Table3Schedule.schedBind_toIdeal, measureSingletonsSched_toIdeal]
      congr 1; funext estSing
      rw [Table3Schedule.schedMap_toIdeal, recoveryTriplesSched_toIdeal]
    rw [probEvent_protocol_eq hPrec_eq _ badFinal]
    let badSing : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
      ∃ T ∈ singletonsAt n i, η < |est T - H.componentZ ρ i T|
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos zero_lt_two hn_pos
    have hSing : probEvent (AdaptiveBatchProtocol.transcriptLaw
          (measureSingletonsProtocol H i hi sRec hsRec_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => badSing (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
      calc _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) :=
            measureSingletonsProtocol_fail_le H i hi sRec hsRec_pos ρ hη0.le
        _ ≤ (2 * (n : ℝ)) * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) := mul_le_mul_of_nonneg_left hexp_rec h2n_pos.le
        _ ≤ ξ / 4 := by
            have h2n_ge4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
              have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hd1 : 2 * (n : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by nlinarith only [h2n_ge4, sq_nonneg (2 * (n : ℝ))]
            rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos h2n_pos 3)) (by norm_num)]
            nlinarith only [hd1, hξ0]
    have hTrip : ∀ estSing, ¬ badSing estSing →
        probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protocolMap (fun estTrip T => if T ∈ singletonsAt n i then estSing T else estTrip T)
            (recoveryTriplesProtocol H i hi S m sRec hsRec_pos))
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => badFinal (AdaptiveBatchProtocol.transcriptOut t)) ≤ ξ / 4 := by
      intro estSing hgoodS
      rw [probEvent_protocolMap (E := badFinal)]
      refine (probEvent_mono _
          (F := fun t => ∃ e ∈ triplesAt n i, η < |(AdaptiveBatchProtocol.transcriptOut t) (insert i e) -
            H.componentZ ρ i (insert i e)|) ?_).trans ?_
      · rintro t ⟨T, hT1 | ⟨e, heT, rfl⟩, hTbad⟩
        · exfalso; simp only [hT1, ↓reduceIte] at hTbad; exact hgoodS ⟨T, hT1, hTbad⟩
        · have hnotS : insert i e ∉ singletonsAt n i := by
            intro hS; rcases Finset.mem_image.mp hS with ⟨j, hj, heq⟩
            have h1 : (insert i e).card = 4 := by
              rw [Finset.card_insert_of_notMem (triplesAt_mem_iff.mp heT).2, (triplesAt_mem_iff.mp heT).1]
            have h2 : ({i, j} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair (Finset.mem_erase.mp hj).1.symm
            rw [← heq] at h1; omega
          simp only [hnotS, ↓reduceIte] at hTbad; exact ⟨e, heT, hTbad⟩
      · have hrec := recoveryTriplesProtocol_fail_le H i hi S m sRec hsRec_pos ρ hη0.le
          hsubT hcapS hMle (fun e heT hHz => hHcov e (Finset.mem_filter.mpr ⟨heT, hHz⟩))
        calc _ ≤ (2 * (n : ℝ)) ^ 3 * (2 * Real.exp (-(sRec : ℝ) * η ^ 2 / 2)) := hrec
          _ ≤ (2 * (n : ℝ)) ^ 3 * (ξ / (4 * (2 * (n : ℝ)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hexp_rec (pow_nonneg h2n_pos.le 3)
          _ = ξ / 4 := by field_simp [h2n_pos.ne']
    have hc := probEvent_protocolBind_le _ _ (AdaptiveBatchProtocol.iidSupply ρ)
      badSing badFinal (div_nonneg hξ0.le (by norm_num)) hSing hTrip
    linarith only [hc]
  have hcomb := probEvent_protocolBind_le Pprune Prec (AdaptiveBatchProtocol.iidSupply ρ)
    badPrune badFinal (div_nonneg hξ0.le zero_le_two) hPrune_fail hRec_fail
  linarith only [hcomb, hξ0]

/-- Explicit `Table3Schedule` lift of `pool_single_fixed_index` (`B = 1`). -/
private theorem fixedLift {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      Lift (means N) S N (row1FixedPost n (Fintype.card H.ι) N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  by_cases hsmall : 2 * n ≤ (Nat.ceil (16 / η ^ 2)) ^ 2
  · exact row1FixedIndexSched_small hn H i hi hη0 hη1 hξ0 hξ1 hsmall
  · exact row1FixedIndexSched_prune hn H i hi hη0 hη1 hξ0 hξ1 (not_le.mp hsmall)


end Row1Run

/-- Explicit `Table3Schedule` lift of `pool_single_fixed_index` (`B = 1`). -/
theorem row1FixedIndexExecuted_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N ((2*n)^3+1) (row1FixedPost n (Fintype.card H.ι) N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ := by
  classical
  intro m
  obtain ⟨N, S, hN, ⟨U, hU, ex⟩, hprob⟩ := Row1Run.fixedLift hn H i hi hη0 hη1 hξ0 hξ1
  refine ⟨N, U, hN, ex, ?_⟩
  intro ρ
  have h := hprob ρ
  rw [← hU, schedMap_toIdeal, probEvent_protocolMap (E := fun est : Finset (Fin (2*n)) → ℝ =>
    ∀ T, (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
      |est T - H.componentZ ρ i T| ≤ η)] at h
  exact h

end WUP.FermionicPool
end

