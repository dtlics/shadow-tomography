import WUP.FermionicPool.Table3Row12FullList
import WUP.FermionicPool.Table3FiniteGroups

/-! # Candidate-wise statistical guarantee before the elimination decision

The per-index measurement definitions and their bounds are shared mathematically
with Table3Row12Selection. They are private there, so the local namespace
adapts those lemmas to the finite partition constructor and exposes the pre-decision transcript law. The final
lemma deliberately stops before any classical top-k operation.
-/
noncomputable section
namespace WUP.FermionicPool.DecisionRound
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

private lemma markov_card_filter_le' {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : ProbDistribution Ω) (S : Finset α) (bad : α → Ω → Prop)
    [∀ a, DecidablePred (bad a)] {p thr : ℝ} (hthr : 0 < thr)
    (hper : ∀ a ∈ S, probEvent μ (fun ω => bad a ω) ≤ p) :
    probEvent μ (fun ω => thr ≤ ((S.filter (fun a => bad a ω)).card : ℝ)) ≤
      (S.card : ℝ) * p / thr := by
  have hexp_eq : probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) =
      ∑ a ∈ S, probEvent μ (fun ω => bad a ω) := by
    unfold probExpect
    have hcard : ∀ ω : Ω, ((S.filter (fun a => bad a ω)).card : ℝ) =
        ∑ a ∈ S, (if bad a ω then (1 : ℝ) else 0) := by
      intro ω; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [probEvent_eq_expect]; rfl
  have hexp_le : probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) ≤ (S.card : ℝ) * p := by
    rw [hexp_eq]
    calc ∑ a ∈ S, probEvent μ (fun ω => bad a ω) ≤ ∑ _a ∈ S, p := Finset.sum_le_sum hper
      _ = (S.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmark : thr * probEvent μ (fun ω => thr ≤ ((S.filter (fun a => bad a ω)).card : ℝ)) ≤
      probExpect μ (fun ω => ((S.filter (fun a => bad a ω)).card : ℝ)) := by
    rw [probEvent_eq_expect, ← probExpect_smul]
    refine probExpect_mono μ fun ω => ?_
    split_ifs with hge
    · simpa using hge
    · simp [Nat.cast_nonneg]
  rw [le_div_iff₀ hthr]
  linarith

def tournIndexSched {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (i : Fin (2 * n)) : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  if hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1 then
    let ηi := a * ε / (8 * H.commonWeight i)
    let shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hshots_pos : 0 < shots := by
      dsimp only [shots, ηi]
      have hη0 : 0 < a * ε / (8 * H.commonWeight i) := div_pos (mul_pos hact.2.2.2.1 hact.2.2.2.2.1)
        (mul_pos (by norm_num) hact.2.1)
      have hlog : 0 < Real.log (2 / p_comp) := Real.log_pos (by
        rw [one_lt_div hact.2.2.2.2.2.1]; linarith [hact.2.2.2.2.2.2])
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _)) hlog)
    let Sing : Finset (Finset (Fin (2 * n))) :=
      (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    let Trip : Finset (Finset (Fin (2 * n))) :=
      ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    let Ppart : TriplePartition n Trip :=
      (finiteSqrtPartition hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1)).1
    Table3Schedule.schedBind (measureSubSingletonsSched H i hact.2.1 Sing shots) fun estSing =>
      Table3Schedule.schedMap
        (fun estTrip T =>
          if T ∈ Sing then estSing T
          else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched H i hact.2.1 hTrip_sub Ppart shots hshots_pos)
  else
    .halt (fun _ => 0) 0

def tournIndexCopies {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ)
    (i : Fin (2 * n)) : ℕ :=
  if hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1 then
    let ηi := a * ε / (8 * H.commonWeight i)
    let shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    let Sing : Finset (Finset (Fin (2 * n))) :=
      (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    let Trip : Finset (Finset (Fin (2 * n))) :=
      ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    let Ppart : TriplePartition n Trip :=
      (finiteSqrtPartition hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1)).1
    Sing.card * shots + Ppart.numGroups * shots
  else 0

lemma tournIndexSched_bounded {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p_comp : ℝ) (i : Fin (2 * n)) :
    let Ni := tournIndexCopies hn1 H I C ε a p_comp i
    (tournIndexSched hn1 H I C ε a p_comp i).Bounded Ni ((2 * n) ^ 3 + 1) (32 * (2 * n) ^ 3 * (Ni + 1)) := by
  intro Ni
  unfold tournIndexSched
  dsimp only [Ni, tournIndexCopies]
  split_ifs with hact
  · set ηi := a * ε / (8 * H.commonWeight i)
    set shots : ℕ := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hshots_pos : 0 < shots := by
      dsimp only [shots, ηi]
      have hη0 : 0 < a * ε / (8 * H.commonWeight i) := div_pos (mul_pos hact.2.2.2.1 hact.2.2.2.2.1)
        (mul_pos (by norm_num) hact.2.1)
      have hlog : 0 < Real.log (2 / p_comp) := Real.log_pos (by
        rw [one_lt_div hact.2.2.2.2.2.1]; linarith [hact.2.2.2.2.2.2])
      exact Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _)) hlog)
    set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    set Ppart : TriplePartition n Trip :=
      (finiteSqrtPartition hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1)).1
    have hB1 := measureSubSingletonsSched_bounded H i hact.2.1 Sing shots
    have hB2 := fun (estSing : Finset (Fin (2 * n)) → ℝ) =>
      Table3Schedule.schedMap_bounded
        (fun estTrip T =>
          if T ∈ Sing then estSing T
          else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched_bounded H i hact.2.1 hTrip_sub Ppart shots hshots_pos)
    refine (Table3Schedule.schedBind_bounded hB1 hB2).mono le_rfl (by simp) ?_
    have h2n3_ge1 : 1 ≤ (2 * n) ^ 3 := Nat.one_le_pow 3 (2 * n) (by omega)
    have hsh2 : shots + 1 ≤ 2 * shots := by omega
    have hA : Sing.card * (8 * (shots + 1)) ≤ 16 * (2 * n) ^ 3 * (Sing.card * shots) := by
      calc Sing.card * (8 * (shots + 1))
          ≤ Sing.card * (8 * (2 * shots)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh2)
        _ = 16 * 1 * (Sing.card * shots) := by ring
        _ ≤ 16 * (2 * n) ^ 3 * (Sing.card * shots) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2n3_ge1)
    have hB_sing : 8 * (Sing.card + 1) ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) + 8 * (2 * n) ^ 3 := by
      have hsc : Sing.card ≤ Sing.card * shots := Nat.le_mul_of_pos_right _ hshots_pos
      have hsc2 : 8 * Sing.card ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) := by
        calc 8 * Sing.card ≤ 8 * (Sing.card * shots) := Nat.mul_le_mul_left _ hsc
          _ = 8 * 1 * (Sing.card * shots) := by ring
          _ ≤ 8 * (2 * n) ^ 3 * (Sing.card * shots) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2n3_ge1)
      have h8 : 8 ≤ 8 * (2 * n) ^ 3 := by
        calc 8 = 8 * 1 := by ring
          _ ≤ 8 * (2 * n) ^ 3 := Nat.mul_le_mul_left _ h2n3_ge1
      omega
    have hC_trip : Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) ≤
        16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by
      calc Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1))
          ≤ Ppart.numGroups * (8 * (2 * n) ^ 3 * (2 * shots)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh2)
        _ = 16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by ring
    have hsum_all :
        Sing.card * (8 * (shots + 1)) + 8 * (Sing.card + 1) +
          (Ppart.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) + 8 * (2 * n) ^ 3 + 8 * (2 * n) ^ 3) ≤
        24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) + 24 * (2 * n) ^ 3 := by
      have hr : 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) =
          24 * (2 * n) ^ 3 * (Sing.card * shots) + 24 * (2 * n) ^ 3 * (Ppart.numGroups * shots) := by ring
      have h16_8 : 16 * (2 * n) ^ 3 * (Sing.card * shots) + 8 * (2 * n) ^ 3 * (Sing.card * shots) =
          24 * (2 * n) ^ 3 * (Sing.card * shots) := by ring
      have h16_24 : 16 * (2 * n) ^ 3 * (Ppart.numGroups * shots) ≤
          24 * (2 * n) ^ 3 * (Ppart.numGroups * shots) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
    calc _ ≤ 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots) + 24 * (2 * n) ^ 3 := hsum_all
      _ = 24 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots + 1) := by ring
      _ ≤ 32 * (2 * n) ^ 3 * (Sing.card * shots + Ppart.numGroups * shots + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.zero_le _

lemma tournIndexCopies_real_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1) (i : Fin (2 * n)) :
    (tournIndexCopies hn1 H I C ε a p_comp i : ℝ) ≤
      if i ∈ I then
        13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
          (H.commonWeight i / ε) ^ 2
      else 0 := by
  classical
  unfold tournIndexCopies
  split_ifs with hact hiI
  · set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    set Ppart := (finiteSqrtPartition hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1)).1
    set ηi := a * ε / (8 * H.commonWeight i)
    set shots := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hbi_card : (C.biUnion ExcitationCandidate.wordSet).card ≤ 8 * C.card := by
      calc (C.biUnion ExcitationCandidate.wordSet).card
          ≤ ∑ c ∈ C, c.wordSet.card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, 8 := Finset.sum_le_sum fun c _ => c.card_wordSet_le
        _ = 8 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSing_le1 : Sing.card ≤ 8 * C.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hbi_card
    have hSing_le2 : Sing.card ≤ 2 * n := by
      have hsub : Sing ⊆ singletonsAt n i := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, hT2, hiT⟩
        have hc1 : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiT, hT2]
        rcases Finset.card_eq_one.mp hc1 with ⟨j, hj⟩
        have hji : j ≠ i := fun h => by
          have := Finset.notMem_erase i T; rw [hj, ← h] at this; exact this (Finset.mem_singleton_self j)
        refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
        rw [← Finset.insert_erase hiT, hj]
      exact (Finset.card_le_card hsub).trans (card_singletonsAt_le n i)
    have hSing_sqrt : (Sing.card : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
      have hsq : (Sing.card : ℝ) ^ 2 ≤ 16 * ((n : ℝ) * (C.card : ℝ)) := by
        have h1 : (Sing.card : ℝ) ≤ 8 * (C.card : ℝ) := by exact_mod_cast hSing_le1
        have h2 : (Sing.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hSing_le2
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) Sing.card]
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num)] at hle
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h16] at hle
    have hTrip_le : Trip.card ≤ 8 * C.card :=
      (Finset.card_image_le).trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hbi_card)
    have hPpart_le : (Ppart.numGroups : ℝ) ≤ 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
      have hsp := (finiteSqrtPartition hn1 Trip (fun e he => (triplesAt_mem_iff.mp (hTrip_sub he)).1)).2
      have hsub : (n : ℝ) * (Trip.card : ℝ) ≤ 9 * ((n : ℝ) * (C.card : ℝ)) := by
        have htr : (Trip.card : ℝ) ≤ 8 * (C.card : ℝ) := by exact_mod_cast hTrip_le
        nlinarith only [htr, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) C.card]
      calc (Ppart.numGroups : ℝ)
          ≤ 20 * Real.sqrt ((n : ℝ) * (Trip.card : ℝ)) := hsp
        _ ≤ 20 * Real.sqrt (9 * ((n : ℝ) * (C.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)
        _ = 60 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hη_eq : ηi ^ (-2 : ℤ) = 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 := by
      dsimp only [ηi]
      rw [_root_.zpow_neg, zpow_ofNat, _root_.zpow_neg, zpow_ofNat]
      field_simp [ha.ne', hε.ne', hact.2.1.ne']; ring
    have hη_ge1 : (1 : ℝ) ≤ ηi ^ (-2 : ℤ) := by
      have hη0 : 0 < ηi := div_pos (mul_pos ha hε) (mul_pos (by norm_num) hact.2.1)
      rw [_root_.zpow_neg, zpow_ofNat, ← one_div, one_le_div (pow_pos hη0 2)]
      exact pow_le_one₀ hη0.le hact.2.2.1.le
    have hshots_le : (shots : ℝ) ≤ 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 / p_comp) := Real.log_nonneg (by rw [one_le_div hp0]; linarith)
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) by
        exact mul_nonneg (mul_nonneg zero_le_two (by linarith only [hη_ge1])) hlog_nn)
      have h1 : (shots : ℝ) ≤ ηi ^ (-2 : ℤ) * (2 * Real.log (2 / p_comp) + 1) := by linarith only [hlt, hη_ge1]
      rw [hη_eq] at h1
      have hnn : 0 ≤ a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 :=
        mul_nonneg (zpow_nonneg ha.le _) (sq_nonneg _)
      calc (shots : ℝ)
          ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (2 * Real.log (2 / p_comp) + 1) := h1
        _ ≤ 64 * a ^ (-2 : ℤ) * (H.commonWeight i / ε) ^ 2 * (3 * (Real.log (2 / p_comp) + 1)) := by
            exact mul_le_mul_of_nonneg_left (by linarith only [hlog_nn]) (by linarith only [hnn])
        _ = 192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 := by ring
    push_cast
    calc (Sing.card : ℝ) * (shots : ℝ) + (Ppart.numGroups : ℝ) * (shots : ℝ)
        = ((Sing.card : ℝ) + (Ppart.numGroups : ℝ)) * (shots : ℝ) := by ring
      _ ≤ (64 * Real.sqrt ((n : ℝ) * (C.card : ℝ))) *
            (192 * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) :=
          mul_le_mul (by linarith only [hSing_sqrt, hPpart_le]) hshots_le (Nat.cast_nonneg _)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      _ = 12288 * (Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
            (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) := by ring
      _ ≤ 13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) * (Real.log (2 / p_comp) + 1) *
            (H.commonWeight i / ε) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
            have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
            linarith
          have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
              (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg ha.le _)) hlog_nn) (sq_nonneg _)
          linarith only [hnn,
            show 13000 * Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
                (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2 =
              13000 * (Real.sqrt ((n : ℝ) * (C.card : ℝ)) * a ^ (-2 : ℤ) *
                (Real.log (2 / p_comp) + 1) * (H.commonWeight i / ε) ^ 2) by ring]
  · exact False.elim (hiI hact.1)
  · rw [Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (2 / p_comp) + 1 := by
      have := Real.log_nonneg (show 1 ≤ 2 / p_comp by rw [one_le_div hp0]; linarith)
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (zpow_nonneg ha.le _)) hlog_nn) (sq_nonneg _)
  · simp

private lemma tournIndexSched_comp_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc)) {ε a p_comp : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n))
    {c : ExcitationCandidate n isOcc} (hcC : c ∈ C)
    {i : Fin (2 * n)} {T : Finset (Fin (2 * n))} (hiI : i ∈ I) (hcomp : (i, T) ∈ c.components) :
    probEvent ((tournIndexSched hn1 H I C ε a p_comp i).toIdeal.transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => a * ε / 8 < H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t) T - H.componentZ ρ i T|) ≤
      p_comp := by
  classical
  rcases Finset.mem_biUnion.mp hcomp with ⟨T', hT'w, hpair⟩
  rcases Finset.mem_image.mp hpair with ⟨i', hi'T', hEq⟩
  have hi_eq : i = i' := (Prod.mk.inj hEq).1.symm
  have hT_eq : T = T' := (Prod.mk.inj hEq).2.symm
  subst hi_eq; subst hT_eq
  rcases Finset.mem_image.mp hT'w with ⟨j₀, _, rfl⟩
  have hTw : c.wordSupp j₀ ∈ C.biUnion ExcitationCandidate.wordSet :=
    Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hTcard := c.wordSupp_card_two_or_four j₀
  let Efail : (Finset (Fin (2 * n)) → ℝ) → Prop := fun est =>
    a * ε / 8 < H.commonWeight i * |est (c.wordSupp j₀) - H.componentZ ρ i (c.wordSupp j₀)|
  by_cases hact : i ∈ I ∧ 0 < H.commonWeight i ∧ a * ε / (8 * H.commonWeight i) < 1 ∧
      0 < a ∧ 0 < ε ∧ 0 < p_comp ∧ p_comp < 1
  · set ηi := a * ε / (8 * H.commonWeight i)
    set shots := Nat.ceil (2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp))
    have hη0 : 0 < ηi := div_pos (mul_pos ha hε) (mul_pos (by norm_num) hact.2.1)
    have hη_mul : H.commonWeight i * ηi = a * ε / 8 := by dsimp [ηi]; field_simp [hact.2.1.ne']
    have hshots_pos : 0 < shots := Nat.ceil_pos.mpr (mul_pos (mul_pos zero_lt_two (zpow_pos hη0 _))
      (Real.log_pos (by rw [one_lt_div hp0]; linarith)))
    have hexp_le : 2 * Real.exp (-(shots : ℝ) * ηi ^ 2 / 2) ≤ p_comp := by
      have hge : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) ≤ (shots : ℝ) := Nat.le_ceil _
      have harg : -(shots : ℝ) * ηi ^ 2 / 2 ≤ -Real.log (2 / p_comp) := by
        have hmul := mul_le_mul_of_nonneg_right hge (div_nonneg (sq_nonneg ηi) zero_le_two)
        have hsimp : 2 * ηi ^ (-2 : ℤ) * Real.log (2 / p_comp) * (ηi ^ 2 / 2) = Real.log (2 / p_comp) := by
          rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hη0.ne']
        linarith only [hmul, hsimp]
      calc 2 * Real.exp (-(shots : ℝ) * ηi ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (2 / p_comp)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
        _ = 2 * (2 / p_comp)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hp0)]
        _ = p_comp := by field_simp [hp0.ne']
    set Sing := (C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 2 ∧ i ∈ T)
    set Trip := ((C.biUnion ExcitationCandidate.wordSet).filter (fun T => T.card = 4 ∧ i ∈ T)).image (·.erase i)
    have hTrip_sub : Trip ⊆ triplesAt n i := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨T, hT, rfl⟩
      rcases Finset.mem_filter.mp hT with ⟨_, hT4, hiT⟩
      rw [triplesAt_mem_iff]
      exact ⟨by rw [Finset.card_erase_of_mem hiT, hT4], Finset.notMem_erase i T⟩
    let Ppart : TriplePartition n Trip :=
      (finiteSqrtPartition hn1 Trip (fun e' he' => (triplesAt_mem_iff.mp (hTrip_sub he')).1)).1
    have hEq_prot : (tournIndexSched hn1 H I C ε a p_comp i).toIdeal =
        protocolBind (measureSubSingletonsProtocol H i hact.2.1 Sing shots) fun estSing =>
          protocolMap
            (fun estTrip T =>
              if T ∈ Sing then estSing T
              else if T.erase i ∈ Trip ∧ T = insert i (T.erase i) then estTrip (T.erase i)
              else 0)
            (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos) := by
      unfold tournIndexSched
      rw [dite_eq_left hact, Table3Schedule.schedBind_toIdeal, measureSubSingletonsSched_toIdeal]
      congr 1; funext estSing
      rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
    rw [probEvent_protocol_eq hEq_prot _ Efail]
    have hiff : ∀ x : ℝ, (a * ε / 8 < H.commonWeight i * |x - H.componentZ ρ i (c.wordSupp j₀)|) ↔
        ηi < |x - H.componentZ ρ i (c.wordSupp j₀)| := by
      intro x; rw [← hη_mul, mul_lt_mul_iff_right₀ hact.2.1]
    rcases hTcard with h2 | h4
    · have hmemS : c.wordSupp j₀ ∈ Sing := Finset.mem_filter.mpr ⟨hTw, h2, hi'T'⟩
      rw [probEvent_protocolBind (E := Efail)]
      conv_lhs =>
        arg 2; ext t₁
        rw [probEvent_protocolMap (E := Efail)]
        dsimp only [Efail]
        simp only [hmemS, ↓reduceIte]
        rw [probEvent_eq_expect, probExpect_const]
      rw [← probEvent_eq_expect]
      have hev : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measureSubSingletonsProtocol H i hact.2.1 Sing shots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => a * ε / 8 < H.commonWeight i * |(AdaptiveBatchProtocol.transcriptOut t₁) (c.wordSupp j₀) -
            H.componentZ ρ i (c.wordSupp j₀)|) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (measureSubSingletonsProtocol H i hact.2.1 Sing shots) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t₁ => ηi < |(AdaptiveBatchProtocol.transcriptOut t₁) (c.wordSupp j₀) -
            H.componentZ ρ i (c.wordSupp j₀)|) := by
        congr 1; funext t₁; exact propext (hiff _)
      rw [hev]
      exact (measureSubSingletonsProtocol_fail_one H i hact.2.1 Sing hshots_pos ρ hmemS hη0.le).trans hexp_le
    · have hnotS : c.wordSupp j₀ ∉ Sing := fun h => by
        have := (Finset.mem_filter.mp h).2.1; omega
      have hmemTrip : (c.wordSupp j₀).erase i ∈ Trip :=
        Finset.mem_image.mpr ⟨c.wordSupp j₀, Finset.mem_filter.mpr ⟨hTw, h4, hi'T'⟩, rfl⟩
      have hcond : (c.wordSupp j₀).erase i ∈ Trip ∧ c.wordSupp j₀ = insert i ((c.wordSupp j₀).erase i) :=
        ⟨hmemTrip, (Finset.insert_erase hi'T').symm⟩
      rw [probEvent_protocolBind (E := Efail)]
      refine (probExpect_mono _ fun t₁ => ?_).trans (le_of_eq (probExpect_const _ p_comp))
      rw [probEvent_protocolMap (E := Efail)]
      set e := (c.wordSupp j₀).erase i
      have hins_e : insert i e = c.wordSupp j₀ := Finset.insert_erase hi'T'
      refine (probEvent_mono (AdaptiveBatchProtocol.transcriptLaw
          (measurePartitionProtocol H i hact.2.1 hTrip_sub Ppart shots hshots_pos) (AdaptiveBatchProtocol.iidSupply ρ))
        (F := fun t₂ => ∀ e' ∈ ({e} : Finset _), ηi ≤ |(AdaptiveBatchProtocol.transcriptOut t₂) e' -
          H.componentZ ρ i (insert i e')|)
        (fun t₂ ht₂ e' he' => by
          dsimp only [Efail] at ht₂
          rw [ite_eq_right hnotS, ite_eq_left hcond] at ht₂
          rw [Finset.mem_singleton.mp he', hins_e]
          exact ((hiff _).mp ht₂).le)).trans ?_
      have hj := measurePartitionProtocol_joint_dev_le H i hact.2.1 hTrip_sub Ppart shots hshots_pos ρ {e}
        (Finset.singleton_subset_iff.mpr hmemTrip)
        (fun e₁ h1 e₂ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
        (τ := ηi) hη0.le
      simp only [Finset.card_singleton, pow_one] at hj
      exact hj.trans hexp_le
  · have hEq_halt : (tournIndexSched hn1 H I C ε a p_comp i).toIdeal = AdaptiveBatchProtocol.halt (fun _ => 0) := by
      unfold tournIndexSched; rw [dite_eq_right hact]; rfl
    rw [probEvent_protocol_eq hEq_halt _ Efail, probEvent_halt (E := Efail)]
    have hnot : ¬ Efail (fun _ => 0) := by
      dsimp only [Efail]
      rw [zero_sub, abs_neg]
      by_cases hui : 0 < H.commonWeight i
      · have hge1 : 1 ≤ a * ε / (8 * H.commonWeight i) := by
          by_contra hlt; push Not at hlt
          exact hact ⟨hiI, hui, hlt, ha, hε, hp0, hp1⟩
        have hz1 : |H.componentZ ρ i (c.wordSupp j₀)| ≤ 1 := by
          have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {c.wordSupp j₀}
            (fun _ h1 _ h2 hne => False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
          simp only [Finset.sum_singleton] at h1
          have hsq : |H.componentZ ρ i (c.wordSupp j₀)| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
          nlinarith only [hsq, abs_nonneg (H.componentZ ρ i (c.wordSupp j₀))]
        have hmul := mul_le_mul_of_nonneg_left hz1 hui.le
        have hmul2 : H.commonWeight i ≤ a * ε / 8 := by
          have := mul_le_mul_of_nonneg_left hge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hui.le)
          have hs : 8 * H.commonWeight i * (a * ε / (8 * H.commonWeight i)) = a * ε := by
            field_simp [hui.ne']
          linarith
        linarith
      · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
        rw [hu0, zero_mul]; linarith [mul_pos ha hε]
    rw [ite_eq_right hnot]
    exact hp0.le


def GoodScores {n : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (C : Finset (ExcitationCandidate n isOcc)) (star : ExcitationCandidate n isOcc)
    (τ : ℝ) (est : Fin (2*n) → Finset (Fin (2*n)) → ℝ) : Prop :=
  |star.estGrad H est - star.grad H ρ| ≤ τ ∧
    (C.filter (fun c => τ < |c.estGrad H est - c.grad H ρ|)).card < (C.card+1)/2

open scoped Classical in
lemma scores_fail_le {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (I : Finset (Fin (2 * n)))
    (C : Finset (ExcitationCandidate n isOcc))
    (h1 : ¬ C.card ≤ 1) (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p_comp : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp0 : 0 < p_comp) (hp1 : p_comp < 1)
    (ρ : MState (QubitVec n)) {cstar : ExcitationCandidate n isOcc} (hcstar : cstar ∈ C) :
    probEvent ((protocolSeqFin fun i => (tournIndexSched hn1 H I C ε a p_comp i).toIdeal).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ¬ GoodScores H ρ C cstar (a*ε) (AdaptiveBatchProtocol.transcriptOut t)) ≤ 96 * p_comp := by
  let Pseq := protocolSeqFin fun i => (tournIndexSched hn1 H I C ε a p_comp i).toIdeal
  let law := AdaptiveBatchProtocol.transcriptLaw Pseq (AdaptiveBatchProtocol.iidSupply ρ)
  let badC : ExcitationCandidate n isOcc → AdaptiveBatchProtocol.Transcript Pseq → Prop :=
    fun c t => a * ε < |c.estGrad H (AdaptiveBatchProtocol.transcriptOut t) - c.grad H ρ|
  have hper_cand : ∀ c ∈ C, probEvent law (fun t => badC c t) ≤ 32 * p_comp := by
    intro c hcC
    have hsub : probEvent law (fun t => badC c t) ≤
        probEvent law (fun t => ∃ p ∈ c.components,
          a * ε / 8 < H.commonWeight p.1 * |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) := by
      apply probEvent_mono; intro t ht
      by_contra hall; push Not at hall
      exact not_le.mpr ht (c.estGrad_error_le H ρ (AdaptiveBatchProtocol.transcriptOut t) (mul_pos ha hε).le hall)
    refine hsub.trans ((probEvent_biUnion_le law c.components _).trans ?_)
    have hper_p : ∀ p ∈ c.components,
        probEvent law (fun t => a * ε / 8 < H.commonWeight p.1 *
          |(AdaptiveBatchProtocol.transcriptOut t) p.1 p.2 - H.componentZ ρ p.1 p.2|) ≤ p_comp := by
      intro p hp
      have hiI : p.1 ∈ I := by
        apply hCI c hcC
        rcases Finset.mem_biUnion.mp hp with ⟨T, hTw, hpair⟩
        rcases Finset.mem_image.mp hpair with ⟨i', hi'T, hEq⟩
        rw [(Prod.mk.inj hEq).1.symm]
        exact Finset.mem_biUnion.mpr ⟨T, hTw, hi'T⟩
      rw [probEvent_seqFin_coord (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        a * ε / 8 < H.commonWeight p.1 * |est p.2 - H.componentZ ρ p.1 p.2|)]
      exact tournIndexSched_comp_fail_le hn1 H I C hε ha hp0 hp1 ρ hcC hiI hp
    calc ∑ p ∈ c.components, _ ≤ ∑ _p ∈ c.components, p_comp := Finset.sum_le_sum hper_p
      _ = (c.components.card : ℝ) * p_comp := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32 * p_comp := mul_le_mul_of_nonneg_right (by exact_mod_cast c.card_components_le) hp0.le
  have hC2 : 2 ≤ C.card := by omega
  have hthr_pos : (0 : ℝ) < (C.card : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC2
    linarith
  have hmarkov := markov_card_filter_le' law C badC hthr_pos hper_cand
  have hmarkov_simp : (C.card : ℝ) * (32 * p_comp) / ((C.card : ℝ) / 2) = 64 * p_comp := by
    have hCne : (C.card : ℝ) ≠ 0 := by positivity
    field_simp [hCne]; ring
  rw [hmarkov_simp] at hmarkov
  have hu := probEvent_union_le law (fun t => badC cstar t)
    (fun t => (C.card : ℝ) / 2 ≤ ((C.filter (fun c => badC c t)).card : ℝ))
  refine (?_ : _ ≤ probEvent law (fun t => badC cstar t ∨ (C.card : ℝ) / 2 ≤ ((C.filter (fun c => badC c t)).card : ℝ))).trans
    (by linarith only [hu, hper_cand cstar hcstar, hmarkov])
  unfold probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => prob_nonneg _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  by_contra hgood; push Not at hgood
  rcases hgood with ⟨hstar_ok, hbad_lt_half⟩
  have hbad_lt_k : (C.filter (fun c => badC c t)).card < (C.card + 1) / 2 := by
    have hlt_real : ((C.filter (fun c => badC c t)).card : ℝ) * 2 < (C.card : ℝ) := by linarith
    have hlt_nat : (C.filter (fun c => badC c t)).card * 2 < C.card := by exact_mod_cast hlt_real
    omega
  exact ht ⟨not_lt.mp hstar_ok, hbad_lt_k⟩

end WUP.FermionicPool.DecisionRound


