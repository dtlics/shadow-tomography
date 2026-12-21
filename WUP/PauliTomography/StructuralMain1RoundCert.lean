import WUP.PauliTomography.StructuralMain1Round
import WUP.PauliTomography.StructuralMain1BridgeCert
import WUP.PauliTomography.StructuralResetBind

/-! # Physical reset trees for cold starts and padded weighted voting

The same per-copy gate and depth allowances cover the cold-start comparisons
and every recursive branch. Each round uses the first position of each
active label, updating later vote counts adaptively.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000 in
lemma detPauliRoundProto_cert (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (hk2n : 4 * k ≤ n) (hkpow : k = 2 ^ Nat.clog 2 k)
    (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    {eMax : ℕ} (htMax : (2 : ℝ) ^ (-(eMax : ℤ)) ≤ t_min) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let prot := detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits
    let cap := 11 * pauliN a * ν ^ 3
    ResetTreeCert prot cap (cap * detGUnit synth n m_max L_max R_trot p_sk)
      (2*n) (cap * detDUnit n m_max L_max p_bits eMax) := by
  intro a ν prot cap
  let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp,rfl⟩
  have hcap := detRoundCap R hR a ha_pos ha_le ha_pow
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  have ht_bds : ∀ idx : ℕ, t_min ≤ pauliScheduleStrength (ν ^ 2) m₀ a idx ∧
      pauliScheduleStrength (ν ^ 2) m₀ a idx ≤ pauliC1 * a := fun idx => by
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    unfold pauliScheduleStrength; split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ idx := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1]
      · have hpow : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ (ν ^ 2) := pow_le_pow_right₀ (by norm_num) hlt.le
        nlinarith [ht0.2.2.2.2.2, ht0.1]
    · exact ⟨ht_min_le.trans (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1, ht0.2.2.2.2.2]), le_rfl⟩
  let C₀ := detColdStartCircuit P_pos (ν ^ 2) aExp k hk
  have hs1 : C₀.nMix ≤ pauliS a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
  have hC0_L : C₀.L ≤ L_max := by
    change 4 ^ (pauliSlotCountExp m₀ k (pauliStartStrengthExp (ν ^ 2) m₀ aExp)) ≤ L_max
    rw [← pauliSlotCount_eq_pow_four_exp hk, ← pauliStartStrength_eq_pow_neg_exp hm₀]
    have h0 := (ht_bds 0).2
    have h0' : pauliStartStrength (ν ^ 2) m₀ a ≤ pauliC1 * a := by
      simpa [pauliScheduleStrength, show 0 < ν ^ 2 by omega] using h0
    exact (pauliSlotCount_mono hk le_rfl (pauliStartStrength_spec hH1 hm₀ ha_pos).1.le h0').trans hL_max
  have hD0 : ∀ j : Fin C₀.nMix, (∑ i : Fin m₀, |(C₀.fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat C₀.uExp C₀.slotExp).toReal| * (m₀ : ℝ) / 2 ≤ D_max := by
    intro j
    have hfield : ∑ i : Fin m₀, |(C₀.fieldCoeffsRat j i).toReal| = 0 := by
      simp [C₀, detColdStartCircuit, RatPair.toReal_ofNat]
    rw [hfield, zero_add, pauliTwoLamRat_toReal, abs_of_nonneg (by positivity)]
    have hL1 : (1 : ℝ) ≤ Real.sqrt (C₀.L : ℝ) := by
      have : (1 : ℝ) ≤ (C₀.L : ℝ) := by exact_mod_cast C₀.hL
      simpa using Real.sqrt_le_sqrt this
    have hexp : (2 : ℝ) ^ (-(C₀.uExp : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h2 : 2 * (2 : ℝ) ^ (-(C₀.uExp : ℤ)) / Real.sqrt (C₀.L : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hm : (m₀ : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm₀_le
    refine le_trans (b := 2 * (m_max : ℝ)) ?_ (le_add_of_nonneg_left (by positivity))
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul h2 hm (by positivity) (by norm_num))
  have hV : 0 < pauliV a ν := le_max_left 1 _
  let z := fun (x : Fin (pauliV a ν) → Fin n → Qubit × Qubit) i => bellTallyRat hV (P_pos i) x
  let passed := fun x => Finset.univ.filter fun i =>
    ((p_pos_rat i).mul ⟨1, 2, by norm_num⟩).leCheck (z x i).abs = true
  let init := fun x =>
    ({ active := passed x
       groups := [⟨m₀,C₀⟩]
       hgrp_pos := fun g => by fin_cases g; exact hm₀
       assign := fun i _ => ⟨⟨0, by simp⟩, i⟩, zPrevRat := z x } : DetRetryTreeState n m₀)
  have hpassed : ∀ x, passed x = Finset.univ.filter fun i => (p_pos_rat i).toReal / 2 ≤ |(z x i).toReal| := by
    intro x
    have hh : (⟨1,2,by norm_num⟩ : RatPair).toReal = 1 / 2 := by norm_num [RatPair.toReal]
    simp only [passed, RatPair.leCheck_eq_decide, decide_eq_true_eq, RatPair.toReal_mul,
      RatPair.toReal_abs, hh, mul_one_div]
  have hratio : ∀ x, ∀ i ∈ (init x).active, |(p_pos_rat i).toReal / ((init x).zPrevRat i).toReal| ≤ 2 := by
    intro x i hi
    change i ∈ passed x at hi
    rw [hpassed] at hi
    have hz := (Finset.mem_filter.mp hi).2
    have hp := hp_pos i
    change |(p_pos_rat i).toReal / (z x i).toReal| ≤ 2
    rw [abs_div, abs_of_pos hp, div_le_iff₀ (by linarith)]
    linarith
  have hExp : pauliStartStrengthExp (ν^2) m₀ aExp ≤ eMax := by
    by_contra! h
    have hlt : (2 : ℝ) ^ (-(pauliStartStrengthExp (ν^2) m₀ aExp : ℤ)) <
        (2 : ℝ) ^ (-(eMax : ℤ)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rw [← pauliStartStrength_eq_pow_neg_exp hm₀] at hlt
    exact (htMax.trans ht_min_le).not_gt hlt
  have hsub := fun x => detRetryTreeSubProto_cert synth P_pos R aExp hR ha_le hm₀ k hk
    p_pos_rat hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
    R 0 true ν 1 (init x) le_rfl (by intro g; fin_cases g; exact hm₀_le)
    (by intro g; fin_cases g; exact hC0_L) (by intro g; fin_cases g; exact hs1)
    (by intro g; fin_cases g; exact hD0) (hratio x) hk2n hkpow hExp
  have hb := detBellCompareProto_cert_mono synth C₀ R_trot p_sk p_bits hR_trot hp_sk
    (eMax := eMax) hm₀_le hC0_L
  let U := detGUnit synth n m_max L_max R_trot p_sk
  let V := detDUnit n m_max L_max p_bits eMax
  let c := detRetrySubCap a ν R 1 true ν
  unfold prot detPauliRoundProto
  refine (ResetTreeCert.bind (C' := c) (G' := c * U) (D' := c * V)
    (hb.repeat (pauliV a ν)) (fun x => ?_)).mono ?_ ?_ le_rfl ?_
  · exact (hsub x).map _
  · rw [Nat.mul_comm (pauliV a ν) 2]
    exact hcap
  · change pauliV a ν * (2 * U) + c * U ≤ cap * U
    rw [← Nat.mul_assoc, Nat.mul_comm (pauliV a ν) 2, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hcap
  · change pauliV a ν * (2 * V) + c * V ≤ cap * V
    rw [← Nat.mul_assoc, Nat.mul_comm (pauliV a ν) 2, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hcap

set_option maxHeartbeats 2000000 in
lemma detPauliVotingLoopProto_cert (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (k : ℕ) (hk : 1 ≤ k)
    (hk2n : 4 * k ≤ n) (hkpow : k = 2 ^ Nat.clog 2 k)
    (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < (p_pilot_rat l).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) (2 * max 2 L) ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount (2 * max 2 L) k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * ((2 * max 2 L : ℕ) : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * ((2 * max 2 L : ℕ) : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * (2 * max 2 L : ℕ) : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    {eMax : ℕ} (htMax : (2 : ℝ) ^ (-(eMax : ℤ)) ≤ t_min) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    ∀ (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ),
      let cLoop := detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft voteCounts
      let cap := tLeft * (11 * pauliN a * ν ^ 3)
      ResetTreeCert cLoop cap (cap * detGUnit synth n (2 * max 2 L) L_max R_trot p_sk)
        (2*n) (cap * detDUnit n (2 * max 2 L) L_max p_bits eMax) := by
  intro a ν tLeft
  have ha_pos : 0 < a := by positivity
  let p_pilot := fun i => (p_pilot_rat i).toReal
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  induction tLeft with
  | zero =>
      intro voteCounts
      rw [detPauliVotingLoopProto]
      exact ResetTreeCert.halt _
  | succ tLeft ih =>
      intro voteCounts
      let M₀ := max 2 L
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0 else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      by_cases hm₀ : 1 ≤ m₀
      · have hm₀_le : m₀ ≤ 2 * M₀ := by
          have hw_nn : ∀ i : Fin M₀, 0 ≤ w i := fun i => by dsimp only [w, Q_inv2]; positivity
          have hW_pos : 0 < ∑ i : Fin M₀, w i := lt_of_lt_of_le (by dsimp only [w, Q_inv2]; positivity)
            (Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ ⟨0, by omega⟩))
          have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by omega) w hw_nn hW_pos).2
          exact (Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega).trans hpc
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        let pr : Fin m₀ → RatPair := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then p_pilot_rat ⟨i.val, hi⟩ else RatPair.ofNat 1
        have hpr : (fun q => (pr q).toReal) = p_pos := by
          funext q
          dsimp only [pr,p_pos]
          split_ifs
          · rfl
          · simp [RatPair.toReal_ofNat]
        have hp_pos : ∀ q : Fin m₀, 0 < p_pos q := fun q => by
          dsimp only [p_pos]; split_ifs with hi
          · have hrc_pos : 0 < r_cnt (ePos.symm q).1 := lt_of_le_of_lt (Nat.zero_le _) (ePos.symm q).2.isLt
            have hact : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true := by
              by_contra hna; simp [r_cnt, hi, hna] at hrc_pos
            exact hact_pos _ hact
          · norm_num
        have ht_min_m₀ : t_min ≤ pauliStartStrength (ν ^ 2) m₀ a := by
          refine ht_min_le.trans ?_
          have h1 := pauliStartStrength_spec hH1 (show 1 ≤ 2 * M₀ by omega) ha_pos
          have h2 := pauliStartStrength_spec hH1 hm₀ ha_pos
          obtain ⟨e₁, he₁⟩ := h1.2.2.2.1
          obtain ⟨e₂, he₂⟩ := h2.2.2.2.1
          by_contra hlt
          push Not at hlt
          have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt ((2 * M₀ : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm₀_le)
          have hm0_pos : (0 : ℝ) < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm₀)
          have hmin : pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt ((2 * M₀ : ℕ) : ℝ)) ≤
              pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (min_le_min_left _ (one_div_le_one_div_of_le hm0_pos hsqrt_le)) pauliC1_pos.le
          have he_lt : e₁ < e₂ := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ^ (-(e₁ : ℤ)) ≤ (2 : ℝ) ^ (-(e₂ : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [← he₁, ← he₂] at this; linarith
          have h2mul : 2 * pauliStartStrength (ν ^ 2) m₀ a ≤ pauliStartStrength (ν ^ 2) (2 * M₀) a := by
            rw [he₁, he₂]
            have : (2 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) = (2 : ℝ) ^ (1 - (e₂ : ℤ)) := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
            rw [this]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith [h1.2.1, h2.2.2.1]
        have hL_m₀ : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max :=
          (pauliSlotCount_mono hk hm₀_le (mul_nonneg pauliC1_pos.le ha_pos.le) le_rfl).trans hL_max
        have hprp : ∀ q, 0 < (pr q).toReal := by
          intro q
          rw [← show p_pos q = (pr q).toReal from congrFun hpr.symm q]
          exact hp_pos q
        have hrnd := detPauliRoundProto_cert synth P_pos R aExp hR ha_le hm₀ k hk hk2n hkpow pr hprp
          R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_m₀ hL_m₀ hD2 hsyn htMax
        have hc_eq := detPauliVotingLoopProto_succ_pos synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft voteCounts hm₀
        rw [hc_eq]
        let c := 11 * pauliN a * ν ^ 3
        let U := detGUnit synth n (2 * max 2 L) L_max R_trot p_sk
        let V := detDUnit n (2 * max 2 L) L_max p_bits eMax
        refine (ResetTreeCert.bind (C' := tLeft * c) (G' := tLeft * c * U) (D' := tLeft * c * V)
          hrnd (fun o => ?_)).mono ?_ ?_ le_rfl ?_
        · exact (ih _).map _
        · change c + tLeft * c ≤ (tLeft + 1) * c
          exact le_of_eq (by ring)
        · change c * U + tLeft * c * U ≤ (tLeft + 1) * c * U
          exact le_of_eq (by ring)
        · change c * V + tLeft * c * V ≤ (tLeft + 1) * c * V
          exact le_of_eq (by ring)
      · have hc_eq : detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits (tLeft + 1) voteCounts =
            .halt (fun _ _ => none) := by
              simp only [detPauliVotingLoopProto, detVotingPositions]
              exact dite_eq_right hm₀
        rw [hc_eq]
        exact ResetTreeCert.halt _

end WUP.PauliTomography
