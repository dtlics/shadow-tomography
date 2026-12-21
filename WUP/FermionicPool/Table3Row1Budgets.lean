import WUP.FermionicPool.Table3Row12FullList

/-! Explicit probability and copy inequalities for the adaptive row-one implementation.
Reuses the arguments of the module-private bounds in Table3Row1Empirical. -/
noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations Table3Schedule
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Row1Run
lemma pairCapOk_triplesAt' {n : ℕ} (i : Fin (2 * n)) :
    pairCapOk (triplesAt n i) (2 * n) := by
  intro u v huv
  unfold pairDegree
  have hcard : ((triplesAt n i).filter (fun e => u ∈ e ∧ v ∈ e)).card ≤
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : ((e.erase u).erase v).Nonempty then ((e.erase u).erase v).min' h else i)
      (fun _ _ => Finset.mem_univ _) ?_
    intro e₁ h1 e₂ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨ht1, hu1, hv1⟩
    rcases Finset.mem_filter.mp h2 with ⟨ht2, hu2, hv2⟩
    have hc1 : ((e₁.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩),
        Finset.card_erase_of_mem hu1, (triplesAt_mem_iff.mp ht1).1]
    have hc2 : ((e₂.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩),
        Finset.card_erase_of_mem hu2, (triplesAt_mem_iff.mp ht2).1]
    rcases Finset.card_eq_one.mp hc1 with ⟨z₁, hz₁⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨z₂, hz₂⟩
    have hne1 : ((e₁.erase u).erase v).Nonempty := by rw [hz₁]; simp
    have hne2 : ((e₂.erase u).erase v).Nonempty := by rw [hz₂]; simp
    simp only [hne1, hne2, ↓reduceDIte] at heq
    have hz1_eq : ((e₁.erase u).erase v).min' hne1 = z₁ :=
      Finset.mem_singleton.mp (hz₁.subset (Finset.min'_mem _ hne1))
    have hz2_eq : ((e₂.erase u).erase v).min' hne2 = z₂ :=
      Finset.mem_singleton.mp (hz₂.subset (Finset.min'_mem _ hne2))
    have hzeq : z₁ = z₂ := hz1_eq.symm.trans (heq.trans hz2_eq)
    have hr1 : e₁ = insert u (insert v {z₁}) := by
      rw [← hz₁, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv1⟩), Finset.insert_erase hu1]
    have hr2 : e₂ = insert u (insert v {z₂}) := by
      rw [← hz₂, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv2⟩), Finset.insert_erase hu2]
    rw [hr1, hr2, hzeq]
  simpa using hcard

private lemma single_pruning_cap_arith {n m J : ℕ} {ξ : ℝ}
    (hm17 : 17 ≤ m) (hmn : m ^ 2 < 2 * n)
    (hJ_eq : J = (Nat.clog 2 (2 * n) + 1) / 2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let d := 2 * n
    let p0 : ℝ := ξ / (1024 * (m : ℝ) ^ 3)
    (∑ s ∈ Finset.Ico 1 J,
      (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
        p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)))) ≤ ξ / 8 ∧
    (d : ℝ) ^ 3 * p0 ^ J ≤ ξ / 8 := by
  intro d p0
  have hd_gt : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by nlinarith
    dsimp only [d]; omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  have hp0_le : p0 ≤ ξ / (2 : ℝ) ^ 22 := by
    dsimp [p0]; apply div_le_div_of_nonneg_left hξ0.le (by positivity)
    have h17 : (17 : ℝ) ≤ m := by exact_mod_cast hm17
    have h17_3 : (4096 : ℝ) ≤ (m : ℝ) ^ 3 :=
      (by norm_num : (4096 : ℝ) ≤ 17 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h17 3)
    nlinarith
  have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
    by_contra h0; push Not at h0
    have hcz : Nat.clog 2 d = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
  have hpow_le_d : 2 ^ (Nat.clog 2 d - 1) < d :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
  have hJ_d : J = (Nat.clog 2 d + 1) / 2 := hJ_eq
  have hd_le_pow2J : d ≤ 2 ^ (2 * J) :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) d).trans (Nat.pow_le_pow_right (by norm_num) (by rw [hJ_d]; omega))
  have hJ_pos : 1 ≤ J := by rw [hJ_d]; omega
  have hJ_le_d : J ≤ d := by
    have hclog_le : Nat.clog 2 d ≤ d :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
    rw [hJ_d]; omega
  constructor
  · have hper_s : ∀ s ∈ Finset.Ico 1 J,
        (d : ℝ) ^ 2 * ((d.choose (Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)) : ℝ) *
          p0 ^ (s * Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s))) ≤ ξ / (8 * (d : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsJ : s < J := (Finset.mem_Ico.mp hs).2
      set t := Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
      have h2s_lt : 2 ^ (2 * s) < d :=
        (Nat.pow_le_pow_right (by norm_num) (by rw [hJ_d] at hsJ; omega : 2 * s ≤ Nat.clog 2 d - 1)).trans_lt hpow_le_d
      have h2s_r : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
        have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
        have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by
          rw [← pow_mul, mul_comm s 2]; push_cast; rfl
        linarith
      have ht_ge_div : (d : ℝ) / (2 : ℝ) ^ s ≤ (t : ℝ) := Nat.le_ceil _
      have hd_le_tsq : (d : ℝ) ≤ (t : ℝ) ^ 2 := by
        have h1 : (d : ℝ) < ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity)]; nlinarith
        have h2 : ((d : ℝ) / (2 : ℝ) ^ s) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_div 2
        linarith
      have ht_ge1 : 1 ≤ t := by
        have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
        exact Nat.cast_pos.mp (by nlinarith : (0 : ℝ) < (t : ℝ))
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_ge1
      have hch := choose_le_exp_pow (N := d) ht_ge1
      have hratio : (d : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ s := by
        rw [div_le_iff₀ ht_pos]
        have hmul := mul_le_mul_of_nonneg_left ht_ge_div (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      have h2p0_le1 : 2 * p0 ≤ 1 := by
        have : ξ / (2 : ℝ) ^ 22 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hp0_s : (2 : ℝ) ^ s * p0 ^ s ≤ 2 * p0 := by
        rw [← mul_pow]; simpa using pow_le_pow_of_le_one (by positivity) h2p0_le1 hs1
      have hbase : Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s ≤ ξ / (2 : ℝ) ^ 19 := by
        calc Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s
            ≤ 4 * ((2 : ℝ) ^ s * p0 ^ s) := by
              rw [mul_assoc]
              exact mul_le_mul real_exp_one_le_four (mul_le_mul_of_nonneg_right hratio (pow_nonneg hp0_pos.le s))
                (by positivity) (by norm_num)
          _ ≤ 4 * (2 * p0) := mul_le_mul_of_nonneg_left hp0_s (by norm_num)
          _ ≤ 4 * (2 * (ξ / (2 : ℝ) ^ 22)) := by linarith
          _ = ξ / (2 : ℝ) ^ 19 := by ring
      have hterm_le : (d.choose t : ℝ) * p0 ^ (s * t) ≤ ξ / (2 : ℝ) ^ (19 * t) := by
        calc (d.choose t : ℝ) * p0 ^ (s * t)
            ≤ (Real.exp 1 * (d : ℝ) / (t : ℝ)) ^ t * (p0 ^ s) ^ t := by
              rw [pow_mul]; exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = (Real.exp 1 * ((d : ℝ) / (t : ℝ)) * p0 ^ s) ^ t := by rw [← mul_pow]; congr 1; ring
          _ ≤ (ξ / (2 : ℝ) ^ 19) ^ t := pow_le_pow_left₀ (by positivity) hbase t
          _ = ξ ^ t / (2 : ℝ) ^ (19 * t) := by rw [div_pow, ← pow_mul]
          _ ≤ ξ / (2 : ℝ) ^ (19 * t) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              simpa using pow_le_pow_of_le_one hξ0.le hξ1.le ht_ge1
      have hdom : 8 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ (19 * t) := by
        have ht_lt2 : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
        have hd3 : (d : ℝ) ^ 3 ≤ (t : ℝ) ^ 6 := by
          calc (d : ℝ) ^ 3 ≤ ((t : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le_tsq 3
            _ = (t : ℝ) ^ 6 := by ring
        have ht6 : (t : ℝ) ^ 6 ≤ ((2 : ℝ) ^ t) ^ 6 := pow_le_pow_left₀ ht_pos.le ht_lt2.le 6
        calc 8 * (d : ℝ) ^ 3 ≤ 8 * ((2 : ℝ) ^ t) ^ 6 := by linarith
          _ = (2 : ℝ) ^ (6 * t + 3) := by rw [← pow_mul, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (19 * t) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (d : ℝ) ^ 2 * ((d.choose t : ℝ) * p0 ^ (s * t))
          ≤ (d : ℝ) ^ 2 * (ξ / (2 : ℝ) ^ (19 * t)) := mul_le_mul_of_nonneg_left hterm_le (by positivity)
        _ ≤ ξ / (8 * (d : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [mul_le_mul_of_nonneg_left hdom hξ0.le]
    calc ∑ s ∈ Finset.Ico 1 J, _
        ≤ ∑ _s ∈ Finset.Ico 1 J, (ξ / (8 * (d : ℝ))) := Finset.sum_le_sum hper_s
      _ = ((Finset.Ico 1 J).card : ℝ) * (ξ / (8 * (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (ξ / (8 * (d : ℝ))) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show (Finset.Ico 1 J).card ≤ d by rw [Nat.card_Ico]; omega)) (by positivity)
      _ = ξ / 8 := by field_simp [hd_pos.ne']
  · have hpow_d : (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ 22) ^ J := by
      have hd2J : (d : ℝ) ≤ (2 : ℝ) ^ (2 * J) := by exact_mod_cast hd_le_pow2J
      calc (d : ℝ) ^ 11 ≤ ((2 : ℝ) ^ (2 * J)) ^ 11 := pow_le_pow_left₀ hd_pos.le hd2J 11
        _ = ((2 : ℝ) ^ 22) ^ J := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hp0J : p0 ^ J ≤ ξ / (d : ℝ) ^ 11 := by
      calc p0 ^ J ≤ (ξ / (2 : ℝ) ^ 22) ^ J := pow_le_pow_left₀ hp0_pos.le hp0_le J
        _ = ξ ^ J / ((2 : ℝ) ^ 22) ^ J := div_pow _ _ _
        _ ≤ ξ / (d : ℝ) ^ 11 :=
            (div_le_div_of_nonneg_right (by simpa using pow_le_pow_of_le_one hξ0.le hξ1.le hJ_pos) (by positivity)).trans
              (div_le_div_of_nonneg_left hξ0.le (by positivity) hpow_d)
    calc (d : ℝ) ^ 3 * p0 ^ J ≤ (d : ℝ) ^ 3 * (ξ / (d : ℝ) ^ 11) := mul_le_mul_of_nonneg_left hp0J (by positivity)
      _ = ξ / (d : ℝ) ^ 8 := by field_simp [hd_pos.ne']
      _ ≤ ξ / 8 := div_le_div_of_nonneg_left hξ0.le (by norm_num)
          ((by norm_num : (8 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd_ge2) 8))

private lemma finset_prod_le_prod_nonneg' {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma row1Prune_phase_fail_le {n : ℕ}
    (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n)
    (ρ : MState (QubitVec n))
    (W : Finset (Finset (Fin (2 * n))))
    (hBpair : pairCapOk ((triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|))
      (Nat.ceil (16 / η ^ 2)))
    (hW_sub : W ⊆ (triplesAt n i).filter (fun e => η < |H.componentZ ρ i (insert i e)|))
    (hW_card : W.card ≤ 10 * (Nat.ceil (16 / η ^ 2)) ^ 3)
    (Δ shots : ℕ → ℕ) (hshots_pos : ∀ s, 0 < shots s)
    (hΔ_def : ∀ s, Δ s = if s = 0 then 2 * n else Nat.ceil (16 / η ^ 2) + Nat.ceil ((2 * n : ℝ) / (2 : ℝ) ^ s))
    (hexp_s : ∀ s, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
      ξ / ((2 : ℝ) ^ (10 + s) * (Nat.ceil (16 / η ^ 2) : ℝ) ^ 3)) :
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let Bset : Finset (Finset (Fin (2 * n))) :=
      (triplesAt n i).filter (fun e => η / 4 ≤ |H.componentZ ρ i (insert i e)|)
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots_pos η J)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
        ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤ 3 * ξ / 8 := by
  intro d J Bset
  set m : ℕ := Nat.ceil (16 / η ^ 2)
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hd_gt289 : 289 < d := by
    have h289 : 289 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm_ge17 2
    have hsm : m ^ 2 < d := hsmall
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
  let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
  have hp0_eq : p_s 0 = ξ / (1024 * (m : ℝ) ^ 3) := by dsimp [p_s]; norm_num
  have hps_pos : ∀ s, 0 < p_s s := fun s => by dsimp [p_s]; positivity
  have hps_le_p0 : ∀ s, p_s s ≤ p_s 0 := fun s => by
    dsimp [p_s]
    exact div_le_div_of_nonneg_left hξ0.le (mul_pos (pow_pos zero_lt_two _) (pow_pos hm_pos 3))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (pow_nonneg hm_pos.le 3))
  have hcap_arith := single_pruning_cap_arith hm_ge17 hsmall rfl hξ0 hξ1
  let lawP := AdaptiveBatchProtocol.transcriptLaw (pruneRoundsProtocol H i hi Δ shots hshots_pos η J)
    (AdaptiveBatchProtocol.iidSupply ρ)
  have habort_le : probEvent lawP (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true) ≤ ξ / 8 := by
    refine (pruneRoundsProtocol_abort_le H i hi Δ shots hshots_pos η ρ J).trans ?_
    have hs0_zero : probEvent (AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η 0) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ 0)) = 0 := by
      rw [probEvent_protocol_eq (show pruneRoundsProtocol H i hi Δ shots hshots_pos η 0 = .halt (triplesAt n i, false) from rfl) _
            (fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0)),
          probEvent_halt (E := fun p : Finset (Finset (Fin (2 * n))) × Bool => p.2 = false ∧ ¬ pairCapOk p.1 (Δ 0))]
      have hok0 : pairCapOk (triplesAt n i) (Δ 0) := by
        rw [hΔ_def 0]; simp only [↓reduceIte]; exact pairCapOk_triplesAt' i
      simp [hok0]
    have hper_s : ∀ s ∈ Finset.Ico 1 J,
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hs0 : s ≠ 0 := by omega
      have hts_pos : 1 ≤ t_s s := Nat.ceil_pos.mpr (div_pos hd_pos (pow_pos zero_lt_two s))
      let lawS := AdaptiveBatchProtocol.transcriptLaw
        (pruneRoundsProtocol H i hi Δ shots hshots_pos η s) (AdaptiveBatchProtocol.iidSupply ρ)
      let falsePool : Fin (2 * n) × Fin (2 * n) → Finset (Finset (Fin (2 * n))) := fun uw =>
        ((triplesAt n i) \ Bset).filter (fun e => uw.1 ∈ e ∧ uw.2 ∈ e)
      have hsub_ev : probEvent lawS (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            ¬ pairCapOk (AdaptiveBatchProtocol.transcriptOut t).1 (Δ s)) ≤
          probEvent lawS (fun t => (∃ uw ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))),
              uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
        apply probEvent_mono; rintro t ⟨_, hnotcap⟩
        by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
        · left; unfold pairCapOk at hnotcap; push Not at hnotcap
          rcases hnotcap with ⟨u, w, huw, hdeg_gt⟩
          unfold pairDegree at hdeg_gt; rw [hΔ_def s, ite_eq_right hs0] at hdeg_gt
          have hcast_d : ((2 * n : ℝ) / (2 : ℝ) ^ s) = ((d : ℝ) / (2 : ℝ) ^ s) := by dsimp [d]; push_cast; rfl
          rw [hcast_d] at hdeg_gt
          let St := (AdaptiveBatchProtocol.transcriptOut t).1
          have hsplit : (St.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤
              (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card + (St ∩ falsePool (u, w)).card := by
            have hsubU : St.filter (fun e => u ∈ e ∧ w ∈ e) ⊆
                Bset.filter (fun e => u ∈ e ∧ w ∈ e) ∪ (St ∩ falsePool (u, w)) := by
              intro e he; rcases Finset.mem_filter.mp he with ⟨heSt, huw_e⟩
              by_cases heB : e ∈ Bset
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heB, huw_e⟩)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heSt,
                  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubT heSt, heB⟩, huw_e⟩⟩)
            exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
          have hBdeg : (Bset.filter (fun e => u ∈ e ∧ w ∈ e)).card ≤ m := hBpair u w huw
          have hdeg_gt' : m + t_s s < (St.filter (fun e => u ∈ e ∧ w ∈ e)).card := hdeg_gt
          obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (show t_s s ≤ (St ∩ falsePool (u, w)).card by omega)
          exact ⟨(u, w), Finset.mem_univ _, huw, F,
            Finset.mem_powersetCard.mpr ⟨hFsub.trans Finset.inter_subset_right, hFcard⟩,
            hFsub.trans Finset.inter_subset_left⟩
        · exact Or.inr hsubT
      refine hsub_ev.trans ((probEvent_union_le lawS _ _).trans ?_)
      rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ s, add_zero]
      refine (probEvent_biUnion_le lawS (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))) _).trans ?_
      have hper_uw : ∀ uw : Fin (2 * n) × Fin (2 * n),
          probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
            (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) := by
        intro uw
        by_cases huw : uw.1 ≠ uw.2
        · have hsimp_ev : probEvent lawS (fun t => uw.1 ≠ uw.2 ∧ ∃ F ∈ (falsePool uw).powersetCard (t_s s),
              F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) =
              probEvent lawS (fun t => ∃ F ∈ (falsePool uw).powersetCard (t_s s),
                F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
            congr 1; funext t; exact propext ⟨fun h => h.2, fun h => ⟨huw, h⟩⟩
          rw [hsimp_ev]
          refine (probEvent_biUnion_le lawS ((falsePool uw).powersetCard (t_s s)) _).trans ?_
          have hperF : ∀ F ∈ (falsePool uw).powersetCard (t_s s),
              probEvent lawS (fun t => F ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) ≤
                (p_s 0) ^ (s * t_s s) := by
            intro F hF
            rcases Finset.mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
            have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
            have hFfalse : ∀ e ∈ F, |H.componentZ ρ i (insert i e)| < η / 4 := fun e heF => by
              have hm := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hFsub heF)).1
              by_contra hge; push Not at hge; exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, hge⟩)
            have hFsep : F.card = 1 ∨ ∃ u w : Fin (2 * n), u ≠ w ∧ ∀ e ∈ F, u ∈ e ∧ w ∈ e :=
              Or.inr ⟨uw.1, uw.2, huw, fun e heF => (Finset.mem_filter.mp (hFsub heF)).2⟩
            refine (pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ F hFne hFfalse hFsep s).trans ?_
            calc ∏ a ∈ Finset.range s, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card
                ≤ ∏ _a ∈ Finset.range s, (p_s 0) ^ (t_s s) :=
                  finset_prod_le_prod_nonneg' (Finset.range s)
                    (fun a => (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ F.card)
                    (fun _ => (p_s 0) ^ (t_s s))
                    (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _)
                    (fun a _ => by rw [hFcard]; exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.exp_pos _).le) ((hexp_s a).trans (hps_le_p0 a)) _)
              _ = ((p_s 0) ^ (t_s s)) ^ s := by rw [Finset.prod_const, Finset.card_range]
              _ = (p_s 0) ^ (s * t_s s) := by rw [← pow_mul, mul_comm]
          have hfp_card : (falsePool uw).card ≤ d :=
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
              (pairCapOk_triplesAt' i uw.1 uw.2 huw)
          calc ∑ F ∈ (falsePool uw).powersetCard (t_s s), _
              ≤ ∑ _F ∈ (falsePool uw).powersetCard (t_s s), (p_s 0) ^ (s * t_s s) := Finset.sum_le_sum hperF
            _ = (((falsePool uw).card.choose (t_s s)) : ℝ) * (p_s 0) ^ (s * t_s s) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
            _ ≤ (d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose (t_s s) hfp_card)
                  (pow_nonneg (hps_pos 0).le _)
        · simp only [huw, false_and, probEvent, Finset.filter_false, Finset.sum_empty]
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hps_pos 0).le _)
      calc ∑ uw : Fin (2 * n) × Fin (2 * n), _
          ≤ ∑ _uw : Fin (2 * n) × Fin (2 * n), ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) :=
            Finset.sum_le_sum fun uw _ => hper_uw uw
        _ = (d : ℝ) ^ 2 * ((d.choose (t_s s) : ℝ) * (p_s 0) ^ (s * t_s s)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            dsimp [d]; push_cast; ring
    have hJ_pos : 1 ≤ J := by
      have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
        by_contra h0; push Not at h0
        have hcz : Nat.clog 2 d = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
      omega
    have hsplit_range : Finset.range J = insert 0 (Finset.Ico 1 J) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_range, Finset.sum_insert (by simp), hs0_zero, zero_add]
    refine (Finset.sum_le_sum hper_s).trans ?_
    simp_rw [hp0_eq]; exact hcap_arith.1
  have hfalse_le : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤ ξ / 8 := by
    have hsub_ev : probEvent lawP (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ≤
        probEvent lawP (fun t => (∃ e ∈ (triplesAt n i) \ Bset, e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ∨
            ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i)) := by
      apply probEvent_mono; intro t ht
      by_cases hsubT : (AdaptiveBatchProtocol.transcriptOut t).1 ⊆ triplesAt n i
      · left; rw [Finset.subset_iff] at ht; push Not at ht
        rcases ht with ⟨e, he1, heB⟩; exact ⟨e, Finset.mem_sdiff.mpr ⟨hsubT he1, heB⟩, he1⟩
      · exact Or.inr hsubT
    refine hsub_ev.trans ((probEvent_union_le lawP _ _).trans ?_)
    rw [pruneRoundsProtocol_sub_triplesAt H i hi Δ shots hshots_pos η ρ J, add_zero]
    refine (probEvent_biUnion_le lawP ((triplesAt n i) \ Bset) _).trans ?_
    have hper_e : ∀ e ∈ (triplesAt n i) \ Bset,
        probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ (p_s 0) ^ J := by
      intro e he
      have heT : e ∈ triplesAt n i := (Finset.mem_sdiff.mp he).1
      have heNotB : e ∉ Bset := (Finset.mem_sdiff.mp he).2
      have hfz : |H.componentZ ρ i (insert i e)| < η / 4 := by
        by_contra hge; push Not at hge; exact heNotB (Finset.mem_filter.mpr ⟨heT, hge⟩)
      have hrew : probEvent lawP (fun t => e ∈ (AdaptiveBatchProtocol.transcriptOut t).1) =
          probEvent lawP (fun t => ({e} : Finset _) ⊆ (AdaptiveBatchProtocol.transcriptOut t).1) := by
        congr 1; funext t; exact propext Finset.singleton_subset_iff.symm
      rw [hrew]
      refine (pruneRoundsProtocol_joint_false_le H i hi Δ shots hshots_pos hη0 ρ {e}
        (Finset.singleton_nonempty e)
        (fun e' he' => by rw [Finset.mem_singleton.mp he']; exact hfz)
        (Or.inl (Finset.card_singleton e)) J).trans ?_
      calc ∏ a ∈ Finset.range J, (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ ({e} : Finset _).card
          ≤ ∏ _a ∈ Finset.range J, p_s 0 :=
            finset_prod_le_prod_nonneg' (Finset.range J)
              (fun a => (2 * Real.exp (-(shots a : ℝ) * (η / 4) ^ 2 / 2)) ^ ({e} : Finset _).card)
              (fun _ => p_s 0)
              (fun _ _ => pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) _)
              (fun a _ => by rw [Finset.card_singleton, pow_one]; exact (hexp_s a).trans (hps_le_p0 a))
        _ = (p_s 0) ^ J := by rw [Finset.prod_const, Finset.card_range]
    calc ∑ e ∈ (triplesAt n i) \ Bset, _
        ≤ ∑ _e ∈ (triplesAt n i) \ Bset, (p_s 0) ^ J := Finset.sum_le_sum hper_e
      _ = (((triplesAt n i) \ Bset).card : ℝ) * (p_s 0) ^ J := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 3 * (p_s 0) ^ J := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (card_triplesAt_le n i))
          (pow_nonneg (hps_pos 0).le J)
      _ ≤ ξ / 8 := by rw [hp0_eq]; exact hcap_arith.2
  have hwit_le : probEvent lawP
      (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      ξ / 8 := by
    have hsub_ev : probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
        probEvent lawP (fun t => ∃ e ∈ W, (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
            e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) := by
      apply probEvent_mono; rintro t ⟨hfalse, hnotW⟩
      rw [Finset.subset_iff] at hnotW; push Not at hnotW
      rcases hnotW with ⟨e, heW, heNot⟩; exact ⟨e, heW, hfalse, heNot⟩
    refine hsub_ev.trans ((probEvent_biUnion_le lawP W _).trans ?_)
    have hper_w : ∀ e ∈ W, probEvent lawP
        (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          e ∉ (AdaptiveBatchProtocol.transcriptOut t).1) ≤ 2 * p_s 0 := by
      intro e heW
      have heH := hW_sub heW
      have heT : e ∈ triplesAt n i := (Finset.mem_filter.mp heH).1
      have hHz : η < |H.componentZ ρ i (insert i e)| := (Finset.mem_filter.mp heH).2
      refine (pruneRoundsProtocol_witness_drop_le H i hi Δ shots hshots_pos hη0 ρ heT hHz J).trans ?_
      have hsum_le : ∑ s ∈ Finset.range J, 2 * Real.exp (-(shots s : ℝ) * (η / 4) ^ 2 / 2) ≤
          p_s 0 * ∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => (hexp_s s).trans (le_of_eq (by
          dsimp [p_s]; rw [pow_add, one_div, inv_pow]; field_simp [hξ0.ne', hm_pos.ne']))
      have hg := mul_le_mul_of_nonneg_left (geom_sum_half_le J) (hps_pos 0).le
      linarith only [hsum_le, hg]
    calc ∑ e ∈ W, _ ≤ ∑ _e ∈ W, (2 * p_s 0) := Finset.sum_le_sum hper_w
      _ = (W.card : ℝ) * (2 * p_s 0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * (m : ℝ) ^ 3) * (2 * (ξ / (1024 * (m : ℝ) ^ 3))) := by
          rw [← hp0_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW_card) (mul_nonneg zero_le_two (hps_pos 0).le)
      _ = 20 * ξ / 1024 := by field_simp [hm_pos.ne']; ring
      _ ≤ ξ / 8 := by linarith only [hξ0]
  have h1 : probEvent lawP (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset) ∨
        ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1)) ≤
      probEvent lawP (fun t => ((AdaptiveBatchProtocol.transcriptOut t).2 = true ∨
        ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset)) ∨
        ((AdaptiveBatchProtocol.transcriptOut t).2 = false ∧
          ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))) := by
    apply probEvent_mono; intro t ht; rcases ht with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · by_cases hab : (AdaptiveBatchProtocol.transcriptOut t).2 = true
      · exact Or.inl (Or.inl hab)
      · exact Or.inr ⟨Bool.eq_false_iff.mpr hab, h3⟩
  have hu1 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true ∨ ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = false ∧ ¬ (W ⊆ (AdaptiveBatchProtocol.transcriptOut t).1))
  have hu2 := probEvent_union_le lawP
    (fun t => (AdaptiveBatchProtocol.transcriptOut t).2 = true)
    (fun t => ¬ ((AdaptiveBatchProtocol.transcriptOut t).1 ⊆ Bset))
  linarith only [h1, hu1, hu2, habort_le, hfalse_le, hwit_le]

lemma row1Prune_copies_le {n : ℕ} (hn : 2 ≤ n)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hsmall : (Nat.ceil (16 / η ^ 2)) ^ 2 < 2 * n) :
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    let d : ℕ := 2 * n
    let J : ℕ := (Nat.clog 2 d + 1) / 2
    let t_s : ℕ → ℕ := fun s => Nat.ceil ((d : ℝ) / (2 : ℝ) ^ s)
    let Δ : ℕ → ℕ := fun s => if s = 0 then d else m + t_s s
    let p_s : ℕ → ℝ := fun s => ξ / ((2 : ℝ) ^ (10 + s) * (m : ℝ) ^ 3)
    let shots : ℕ → ℕ := fun s => Nat.ceil (32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s))
    let sRec : ℕ := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ))
    (((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s) + (16 * n * m * sRec + 2 * n * sRec) : ℕ) : ℝ) ≤
      200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
  intro m d J t_s Δ p_s shots sRec
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη2_eq : η ^ (-2 : ℤ) = 1 / η ^ 2 := by rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hη2_ge1 : 1 ≤ η ^ (-2 : ℤ) := by
    rw [hη2_eq, one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hη1.le
  have hm_ge17 : 17 ≤ m := by
    have hlt : (16 : ℝ) < 16 / η ^ 2 := by rw [lt_div_iff₀ (pow_pos hη0 2)]; nlinarith only [hη0, hη1]
    have : (16 : ℝ) < (m : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
    have : (16 : ℕ) < m := by exact_mod_cast this
    omega
  have hm17_r : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge17
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpl_ge1 : 1 ≤ paperLog ((m : ℝ) / ξ) := paperLog_ge_one _
  have hmξ_ge17 : (17 : ℝ) ≤ (m : ℝ) / ξ := by rw [le_div_iff₀ hξ0]; nlinarith only [hm17_r, hξ0, hξ1]
  have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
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
  have hcopies_part1 : ((∑ s ∈ Finset.range J, 4 * n * Δ s * shots s : ℕ) : ℝ) ≤
      50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hlog_ps : ∀ s, Real.log (2 / p_s s) ≤ 6 * paperLog ((m : ℝ) / ξ) + (s : ℝ) := by
      intro s
      have hrew : 2 / p_s s = (2 : ℝ) ^ s * (2048 * (m : ℝ) ^ 3 / ξ) := by
        dsimp [p_s]; rw [pow_add]; field_simp [hξ0.ne', hm_pos.ne']; ring
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h2048 : 2048 * (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 6 := by
        have h3 : (2048 : ℝ) ≤ ((m : ℝ) / ξ) ^ 3 :=
          (by norm_num : (2048 : ℝ) ≤ 17 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hmξ_ge17 3)
        have hm3 : (m : ℝ) ^ 3 / ξ ≤ ((m : ℝ) / ξ) ^ 3 := by
          rw [div_pow]; apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have hsq : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1.le
          nlinarith only [hsq, hξ0]
        calc 2048 * (m : ℝ) ^ 3 / ξ = 2048 * ((m : ℝ) ^ 3 / ξ) := by ring
          _ ≤ ((m : ℝ) / ξ) ^ 3 * ((m : ℝ) / ξ) ^ 3 := mul_le_mul h3 hm3 (by positivity) (by positivity)
          _ = ((m : ℝ) / ξ) ^ 6 := by ring
      have hlog1 : Real.log (2048 * (m : ℝ) ^ 3 / ξ) ≤ 6 * paperLog ((m : ℝ) / ξ) := by
        calc Real.log (2048 * (m : ℝ) ^ 3 / ξ) ≤ Real.log (((m : ℝ) / ξ) ^ 6) := Real.log_le_log (by positivity) h2048
          _ = 6 * Real.log ((m : ℝ) / ξ) := Real.log_pow _ 6
          _ ≤ 6 * (paperLog ((m : ℝ) / ξ) * Real.log 2) := mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
          _ ≤ 6 * paperLog ((m : ℝ) / ξ) := by nlinarith only [hln2, paperLog_pos ((m : ℝ) / ξ)]
      have hlog2s : (s : ℝ) * Real.log 2 ≤ (s : ℝ) := by nlinarith only [hln2, Nat.cast_nonneg (α := ℝ) s]
      linarith only [hlog1, hlog2s]
    have hshots_le : ∀ s, (shots s : ℝ) ≤ 193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ) := by
      intro s
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 32 * η ^ (-2 : ℤ) * Real.log (2 / p_s s) by
        exact mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div (hps_pos s)]; linarith [hps_lt1 s])))
      have h1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith only [hη2_ge1, hpl_ge1]
      have hmul := mul_le_mul_of_nonneg_left (hlog_ps s) (show 0 ≤ 32 * η ^ (-2 : ℤ) by positivity)
      linarith only [hlt, h1, hmul]
    have hΔ_le : ∀ s ∈ Finset.range J, (Δ s : ℝ) ≤ 3 * (d : ℝ) * (1 / 2 : ℝ) ^ s := by
      intro s hs; have hsJ : s < J := Finset.mem_range.mp hs
      by_cases hs0 : s = 0
      · subst hs0; simp [Δ]; linarith only [hd_pos]
      · simp only [Δ, hs0, ↓reduceIte, Nat.cast_add]
        have hclog_ge1 : 1 ≤ Nat.clog 2 d := by
          by_contra h0; push Not at h0
          have hcz : Nat.clog 2 d = 0 := by omega
          have := Nat.le_pow_clog (by norm_num : 1 < 2) d; rw [hcz] at this; omega
        have h2s_lt : 2 ^ (2 * s) < d :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * s ≤ Nat.clog 2 d - 1)).trans_lt
            ((Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega))
        have hm_lt_div : (m : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (m : ℝ) ^ 2 < (d : ℝ) := by exact_mod_cast hsmall
          have h2 : ((2 : ℝ) ^ s) ^ 2 < (d : ℝ) := by
            have hcast : ((2 ^ (2 * s) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h2s_lt
            have heq : ((2 : ℝ) ^ s) ^ 2 = ((2 ^ (2 * s) : ℕ) : ℝ) := by rw [← pow_mul, mul_comm s 2]; push_cast; rfl
            linarith only [hcast, heq]
          have hsq : ((m : ℝ) * (2 : ℝ) ^ s) ^ 2 ≤ (d : ℝ) ^ 2 := by
            have hprod := mul_le_mul h1.le h2.le (sq_nonneg _) hd_pos.le
            linarith only [hprod, show ((m : ℝ) * (2 : ℝ) ^ s) ^ 2 = (m : ℝ) ^ 2 * ((2 : ℝ) ^ s) ^ 2 by ring,
              show (d : ℝ) ^ 2 = (d : ℝ) * (d : ℝ) by ring]
          nlinarith only [hsq, mul_nonneg hm_pos.le (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity), hd_pos]
        have ht_le : (t_s s : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have h1_le : (1 : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ s := by linarith only [hm17_r, hm_lt_div]
        have hdiv_eq : (d : ℝ) / (2 : ℝ) ^ s = (d : ℝ) * (1 / 2 : ℝ) ^ s := by rw [one_div, inv_pow, div_eq_mul_inv]
        linarith only [hm_lt_div, ht_le, h1_le, hdiv_eq]
    rw [Nat.cast_sum]
    have hterm : ∀ s ∈ Finset.range J,
        ((4 * n * Δ s * shots s : ℕ) : ℝ) ≤
        (24 * (n : ℝ) ^ 2) * (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
          32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
      intro s hs; push_cast
      have h4nd : 4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s) = 24 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s := by
        dsimp [d]; push_cast; ring
      calc 4 * (n : ℝ) * (Δ s : ℝ) * (shots s : ℝ)
          ≤ (4 * (n : ℝ) * (3 * (d : ℝ) * (1 / 2 : ℝ) ^ s)) *
              (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) + 32 * η ^ (-2 : ℤ) * (s : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΔ_le s hs) (by positivity)) (hshots_le s) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [h4nd]; ring
    calc ∑ s ∈ Finset.range J, ((4 * n * Δ s * shots s : ℕ) : ℝ)
        ≤ ∑ s ∈ Finset.range J, (24 * (n : ℝ) ^ 2) *
            (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (1 / 2 : ℝ) ^ s +
              32 * η ^ (-2 : ℤ) * ((s : ℝ) * (1 / 2 : ℝ) ^ s)) := Finset.sum_le_sum hterm
      _ = (24 * (n : ℝ) ^ 2) *
            (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * (∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s) +
              32 * η ^ (-2 : ℤ) * (∑ s ∈ Finset.range J, (s : ℝ) * (1 / 2 : ℝ) ^ s)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (24 * (n : ℝ) ^ 2) * (193 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) * 2 + 32 * η ^ (-2 : ℤ) * 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (geom_sum_half_le J) (by have := paperLog_pos ((m : ℝ) / ξ); positivity))
              (mul_le_mul_of_nonneg_left (weighted_geom_sum_half_le J) (by positivity))) (by positivity)
      _ ≤ (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h64 : 32 * η ^ (-2 : ℤ) * 2 ≤ 64 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
              nlinarith only [hpl_ge1, zpow_nonneg hη0.le (-2 : ℤ)]
            linarith only [h64]
      _ ≤ 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
            have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg hη0.le _)) (paperLog_pos ((m : ℝ) / ξ)).le
            linarith only [hnn,
              show (24 * (n : ℝ) ^ 2) * (450 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) =
                10800 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring,
              show 50000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
                50000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  have hcopies_part2 : ((16 * n * m * sRec + 2 * n * sRec : ℕ) : ℝ) ≤
      150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
    have hmlogd : (m : ℝ) * Real.log (d : ℝ) ≤ 4 * (n : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hm_le_sq : (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
        have := Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le : (m : ℝ) ^ 2 ≤ (d : ℝ))
        rwa [Real.sqrt_sq hm_pos.le] at this
      have hlog_sq : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have heq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hd_pos.le]
        rw [heq]; linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      calc (m : ℝ) * Real.log (d : ℝ)
          ≤ Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) :=
            mul_le_mul hm_le_sq hlog_sq (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) hsqrt_pos.le
        _ = 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
        _ = 2 * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
        _ = 4 * (n : ℝ) := by dsimp [d]; push_cast; ring
    have hmlog_all : (m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) ≤ 20 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
      have hsplit : Real.log (8 * (d : ℝ) ^ 3 / ξ) = 3 * Real.log (d : ℝ) + Real.log (8 / ξ) := by
        rw [show 8 * (d : ℝ) ^ 3 / ξ = (d : ℝ) ^ 3 * (8 / ξ) by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
      have h8ξ : Real.log (8 / ξ) ≤ paperLog ((m : ℝ) / ξ) := by
        have hle : 8 / ξ ≤ (m : ℝ) / ξ := div_le_div_of_nonneg_right (by linarith only [hm17_r]) hξ0.le
        calc Real.log (8 / ξ) ≤ Real.log ((m : ℝ) / ξ) := Real.log_le_log (by positivity) hle
          _ ≤ paperLog ((m : ℝ) / ξ) * Real.log 2 := log_le_paperLog_mul_log_two
          _ ≤ paperLog ((m : ℝ) / ξ) := by nlinarith only [hln2, paperLog_pos ((m : ℝ) / ξ)]
      have hm_le_n : (m : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
        nlinarith only [h1, hm17_r]
      rw [hsplit, mul_add]
      have h1 : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) * paperLog ((m : ℝ) / ξ) := by
        have h3 : (m : ℝ) * (3 * Real.log (d : ℝ)) ≤ 12 * (n : ℝ) := by linarith only [hmlogd]
        have hmul := mul_le_mul_of_nonneg_left hpl_ge1 (show (0 : ℝ) ≤ 12 * (n : ℝ) by positivity)
        linarith only [h3, hmul]
      have h2 : (m : ℝ) * Real.log (8 / ξ) ≤ 2 * (n : ℝ) * paperLog ((m : ℝ) / ξ) :=
        mul_le_mul hm_le_n h8ξ (Real.log_nonneg (by rw [one_le_div hξ0]; linarith only [hξ1])) (by positivity)
      have hnp : 0 ≤ (n : ℝ) * paperLog ((m : ℝ) / ξ) :=
        mul_nonneg (Nat.cast_nonneg n) (paperLog_pos ((m : ℝ) / ξ)).le
      linarith only [h1, h2, hnp]
    have hsRec_le : (sRec : ℝ) ≤ 2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg (by
        rw [one_le_div hξ0]
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        linarith only [hd3, hξ1]))))
    have h18_le : (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) ≤ 18 * (n : ℝ) * (m : ℝ) := by
      have hmn : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * (m : ℝ) := by nlinarith only [hn_pos, hm17_r]
      linarith only [hmn]
    have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (m : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hsmall
      nlinarith only [h1, hm17_r]
    push_cast
    calc 16 * (n : ℝ) * (m : ℝ) * (sRec : ℝ) + 2 * (n : ℝ) * (sRec : ℝ)
        = (16 * (n : ℝ) * (m : ℝ) + 2 * (n : ℝ)) * (sRec : ℝ) := by ring
      _ ≤ (18 * (n : ℝ) * (m : ℝ)) * (2 * η ^ (-2 : ℤ) * Real.log (8 * (d : ℝ) ^ 3 / ξ) + 1) :=
          mul_le_mul h18_le hsRec_le (Nat.cast_nonneg _) (by positivity)
      _ = 36 * (n : ℝ) * η ^ (-2 : ℤ) * ((m : ℝ) * Real.log (8 * (d : ℝ) ^ 3 / ξ)) + 18 * (n : ℝ) * (m : ℝ) := by ring
      _ ≤ 36 * (n : ℝ) * η ^ (-2 : ℤ) * (20 * (n : ℝ) * paperLog ((m : ℝ) / ξ)) + 18 * (n : ℝ) * (2 * (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmlog_all (by positivity)) (mul_le_mul_of_nonneg_left hm_le_2n (by positivity))
      _ = 720 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) + 36 * (n : ℝ) ^ 2 := by ring
      _ ≤ 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by
          have h1 : 36 * (n : ℝ) ^ 2 ≤ 36 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) := by
            have hge1 : 1 ≤ η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) := by nlinarith only [hη2_ge1, hpl_ge1]
            nlinarith only [hge1, sq_nonneg (n : ℝ)]
          have hnn : 0 ≤ (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg hη0.le _)) (paperLog_pos ((m : ℝ) / ξ)).le
          linarith only [h1, hnn,
            show 150000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) =
              150000 * ((n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ)) by ring]
  rw [Nat.cast_add]; linarith only [hcopies_part1, hcopies_part2]

end Row1Run
end WUP.FermionicPool
