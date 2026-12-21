import WUP.PauliTomography.StructuralMain1Bridge

/-! # Exact-rational Pauli rounds and weighted voting

The copy bound is obtained directly from the recurrence for the retry tree.
The loop uses integer weights over the padded index set, filtering by the active
mask after computing position counts, as in the ideal voting protocol.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000 in
lemma detRoundCap (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a)
    (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) :
    let ν := 2 ^ R
    2 * pauliV a ν + detRetrySubCap a ν R 1 true ν ≤ 11 * pauliN a * ν ^ 3 := by
  intro ν
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have h2V1 : 2 * pauliV a 1 ≤ pauliN a := hpb.2.2.2.2.1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hV_mul : ∀ E : ℕ, 1 ≤ E → pauliV a E ≤ E * pauliV a 1 := by
    intro E hE
    have hV1_pos : 1 ≤ pauliV a 1 := le_max_left 1 _
    change max 1 (Nat.ceil ((4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2)) ≤ E * pauliV a 1
    refine max_le (Nat.mul_pos hE hV1_pos) (Nat.ceil_le.mpr ?_)
    have h1 : (4096 : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a 1 : ℝ) := by
      have := (hpb.2.2.2.2.2.2 1 le_rfl).1; simpa using this
    have hmul : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (E : ℝ) * (pauliV a 1 : ℝ) := by
      rw [mul_comm (4096 : ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg E)
    push_cast; exact hmul
  let subCap := detRetrySubCap a ν
  have hsubCap_zero : ∀ G_in isFinal E_end,
      subCap 0 G_in isFinal E_end = G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0 :=
    fun _ _ _ => rfl
  have hsubCap_succ : ∀ r G_in isFinal E_end,
      subCap (r + 1) G_in isFinal E_end =
        (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
        2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) :=
    fun _ _ _ _ => rfl
  have hv : ∀ E : ℕ, 1 ≤ E → 2 * pauliV a E ≤ E * pauliN a := by
    intro E hE
    calc
      _ ≤ 2 * (E * pauliV a 1) := Nat.mul_le_mul_left _ (hV_mul E hE)
      _ = E * (2 * pauliV a 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2V1
  -- The quadratic correction pays for the six nonterminal subcalls.
  have bound : ∀ r G f E, subCap r G f E + 6 * (2 ^ r) ^ 2 * pauliN a ≤
      7 * (2 ^ r) ^ 3 * pauliN a +
        2 ^ r * (G * pauliN a + 2 * pauliV a E + if f then pauliV a ν else 0) := by
    intro r
    induction r with
    | zero =>
      intro G f E
      rw [hsubCap_zero, pow_zero]
      exact le_of_eq (by ring)
    | succ r ih =>
      intro G f E
      have h0 := ih G false (2 ^ (r+1))
      have h1 := ih (2 ^ (r+1)) false (2 ^ (r+1))
      have h2 := ih (2 ^ (r+1)) f E
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
      have h3 := Nat.mul_le_mul_left (2 ^ r) (hv (2 ^ (r+1)) (Nat.one_le_pow _ 2 (by norm_num)))
      rw [hsubCap_succ]
      simp only [pow_succ' 2 r] at h0 h1 h2 h3 ⊢
      linarith only [h0,h1,h2,h3]
  have hb := bound R 1 true ν
  simp only [↓reduceIte, one_mul] at hb
  have h1 := hv ν (by omega)
  have h2 := Nat.mul_le_mul_left ν h1
  have h3 := Nat.mul_le_mul_right (pauliN a) (show ν ≤ ν ^ 2 by nlinarith)
  change 2 * pauliV a ν + subCap R 1 true ν ≤ _
  dsimp only [ν] at *
  linarith only [hb,h1,h2,h3, Nat.zero_le (pauliN a * (2 ^ R) ^ 3)]

set_option maxHeartbeats 3000000 in
lemma detPauliRoundProto_copies_and_tv (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let prot := detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 11 * pauliN a * ν ^ 3) ∧
    ∀ (ρ : MState (QubitVec n)),
      ProtoOutTVLe DetRetryTreeOut.toIdeal prot
        (pauliRoundProto P_pos R hR a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk (fun i => (p_pos_rat i).toReal))
        (AdaptiveBatchProtocol.iidSupply ρ)
        (((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) *
          detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a ν D_max prot
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp,rfl⟩
  have hcap := detRoundCap R hR a ha_pos ha_le ha_pow
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  let ε_c := detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits
  have hα_nn : 0 ≤ α_step := by
    have h : 0 ≤ α_step / 2 := le_trans (by positivity) hsyn
    linarith
  have hεc_nn : 0 ≤ ε_c := by dsimp only [ε_c, detCopyTVErr, D_max]; positivity
  -- Schedule strength bounds for every `idx`: `t_min ≤ pauliScheduleStrength ≤ pauliC1 * a ≤ 1`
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
  have hsub := fun x => detRetryTreeSubProto_copies_and_tv synth P_pos R aExp hR ha_le hm₀ k hk
    p_pos_rat hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
    R 0 true ν 1 (init x) le_rfl (by intro g; fin_cases g; exact hm₀_le)
    (by intro g; fin_cases g; exact hC0_L) (by intro g; fin_cases g; exact hs1)
    (by intro g; fin_cases g; exact hD0) (hratio x)
  refine ⟨fun τ => ?_, fun ρ => ?_⟩
  · unfold prot detPauliRoundProto at τ
    refine (protoBind_transcriptCopies_le (C₁ := 2 * pauliV a ν)
      (C₂ := detRetrySubCap a ν R 1 true ν) _ _
      (fun τ₀ => (protoRepeat_copies_le (pauliV a ν) _ (C := 2)
        (fun τb => C₀.detBellCompareProto_copies synth R_trot p_sk p_bits τb) τ₀).trans_eq (by ring))
      (fun τ₀ τ₁ => by
        rw [protoMap_transcriptCopies]
        exact (hsub τ₀).1 _) τ).trans hcap
  · unfold prot detPauliRoundProto pauliRoundProto
    have hsyn0 : (R_trot : ℝ) * (m₀ : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 := by
      refine le_trans ?_ hsyn
      gcongr
      omega
    have hb := C₀.detBellCompareProto_tv synth R_trot p_sk p_bits hR_trot hp_sk hD0 hD2 hsyn0 ρ
    have hble : (((C₀.nMix : ℝ) + D_max) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C₀.L : ℝ) * α_step) ≤ 2 * ε_c := by
      refine le_trans (b := ε_c) ?_ (by linarith)
      rw [add_comm]
      unfold ε_c detCopyTVErr
      refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hC0_L) hα_nn)
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (add_le_add (by exact_mod_cast hs1 : (C₀.nMix : ℝ) ≤ (pauliS a : ℝ)) (le_refl D_max)).trans
        (le_add_of_nonneg_right (by positivity))
    have hrep := ProtoOutTVLe.protoRepeat (hb.mono hble) (pauliV a ν)
    dsimp only [C₀] at hrep
    rw [detColdStartCircuit_toIdeal P_pos _ _ _ hH1 hm₀ hk] at hrep
    refine (ProtoOutTVLe.protoBind (ε₂ := (detRetrySubCap a ν R 1 true ν : ℝ) * ε_c)
      (show ProtoOutTVLe id _ _ _ _ from hrep) (fun τ => ?_)).mono ?_
    · let x := AdaptiveBatchProtocol.transcriptOut τ
      have htv := (hsub x).2 ρ
      have hi : (init x).toIdeal =
          { active := Finset.univ.filter fun i => (p_pos_rat i).toReal / 2 ≤
              |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (x s') / 4|
            groups := [⟨m₀, coldStartCircuit P_pos (ν ^ 2) a hH1 hm₀ ha_pos k hk⟩]
            assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
            zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (x s') / 4 } := by
        refine RetryTreeState.ext_eq ?_ ?_ (fun i h1 _ => DetRetryTreeState.toIdeal_assign_val _ i h1)
          (funext fun i => bellTallyRat_toReal hV (P_pos i) x)
        · have hx := hpassed x
          simp only [z, bellTallyRat_toReal] at hx
          exact hx
        · exact congrArg (fun c => [⟨m₀,c⟩] : PauliSavedCircuit n m₀ → List (Σ m, PauliSavedCircuit n m))
            (detColdStartCircuit_toIdeal P_pos _ aExp k hH1 hm₀ hk)
      rw [hi] at htv
      refine ProtoOutTVLe.protoMap (π' := DetRetryTreeOut.toIdeal) htv (fun o => ?_)
      have he := hpassed x
      simp only [z, bellTallyRat_toReal] at he
      exact congrArg (fun s => RetryTreeOut.mk o.passedState.toIdeal ((Finset.univ \ s) ∪ o.missed) o.voteSign) he
    · have hcap_r : ((2 * pauliV a ν + detRetrySubCap a ν R 1 true ν : ℕ) : ℝ) ≤ ((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hcap
      have hmul := mul_le_mul_of_nonneg_right hcap_r hεc_nn
      push_cast at hmul ⊢; linarith

lemma detVotingPositions {L : ℕ} (voteCounts : Fin (max 2 L) → ℕ) (ν : ℕ)
    (i : Fin (max 2 L)) :
    pauliPosCountInt (max 2 L) ν (Finset.univ.sup voteCounts) voteCounts i =
    pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts j)) i :=
  pauliPosCountInt_eq_pauliPositionCount (by omega) voteCounts
    (fun j => Finset.le_sup (f := voteCounts) (Finset.mem_univ j)) i

lemma detPauliVotingLoopProto_succ_pos (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ)
    (k : ℕ) (hk : 1 ≤ k) (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (R_trot p_sk p_bits : ℕ)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let ν := 2 ^ R
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
      else 0
    let m₀ := ∑ i : Fin M₀, r_cnt i
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin m₀ → PauliString n := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
    let p_pos : Fin m₀ → RatPair := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then p_pilot_rat ⟨i.val, hi⟩ else RatPair.ofNat 1
    detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits (tLeft + 1) voteCounts =
      protoBind (detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos R_trot p_sk p_bits) fun roundOut =>
        let roundVote : Fin L → Option Bool := fun l =>
          if hl : l.val < M₀ then
            let i : Fin M₀ := ⟨l.val, hl⟩
            if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
            else none
          else none
        let nextCounts : Fin M₀ → ℕ := fun i =>
          voteCounts i +
            if (if hi : i.val < L then
                  if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                else true) then 1 else 0
        protoMap (fun rest => Fin.cons roundVote rest)
          (detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft nextCounts) := by
  let M₀ := max 2 L
  let ν : ℕ := 2 ^ R
  let raw : Fin M₀ → ℕ := fun i =>
    if hi : i.val < L then
      if activeMask ⟨i.val, hi⟩ = true then
        pauliPosCountInt M₀ ν (Finset.univ.sup voteCounts) voteCounts i
      else 0
    else 0
  let ideal : Fin M₀ → ℕ := fun i =>
    if hi : i.val < L then
      if activeMask ⟨i.val, hi⟩ = true then
        pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
      else 0
    else 0
  have he : raw = ideal := by
    funext i
    simp only [raw, ideal, M₀, ν, detVotingPositions, Nat.cast_pow, Nat.cast_ofNat]
  let body := fun r_cnt : Fin M₀ → ℕ =>
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos_rat : Fin m₀ → RatPair := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot_rat ⟨i.val, hi⟩ else RatPair.ofNat 1
        protoBind (detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits) fun roundOut =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft nextCounts)
      else
        .halt (fun _ _ => none)
  refine Eq.trans (congrArg body he) ?_
  dsimp only [body, ideal]
  exact dite_eq_left hm₀

set_option maxHeartbeats 2500000 in
lemma detPauliVotingLoopProto_copies_and_tv (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (k : ℕ) (hk : 1 ≤ k) (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < (p_pilot_rat l).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) (2 * max 2 L) ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount (2 * max 2 L) k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * ((2 * max 2 L : ℕ) : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * ((2 * max 2 L : ℕ) : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * (2 * max 2 L : ℕ) : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let D_max : ℝ := 64 * ((2 * max 2 L : ℕ) : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min +
      2 * ((2 * max 2 L : ℕ) : ℝ)
    ∀ (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ),
      let cLoop := detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft voteCounts
      let iLoop := pauliVotingLoopProto labels R hR a (by positivity) ha_le ⟨aExp,rfl⟩ k hk
        (fun i => (p_pilot_rat i).toReal) activeMask tLeft voteCounts
      (∀ τ : AdaptiveBatchProtocol.Transcript cLoop,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ tLeft * (11 * pauliN a * ν ^ 3)) ∧
      ∀ (ρ : MState (QubitVec n)),
        ProtoOutTVLe id cLoop iLoop (AdaptiveBatchProtocol.iidSupply ρ)
          ((tLeft : ℝ) * (((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) *
            detCopyTVErr (pauliS a) (2 * max 2 L) L_max D_max α_step p_bits)) := by
  intro a ν D_max tLeft
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp,rfl⟩
  let p_pilot := fun i => (p_pilot_rat i).toReal
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  induction tLeft with
  | zero =>
      intro voteCounts
      refine ⟨fun _ => by simp [detPauliVotingLoopProto, AdaptiveBatchProtocol.transcriptCopies],
        fun ρ => by simpa [detPauliVotingLoopProto, pauliVotingLoopProto] using ProtoOutTVLe.refl (.halt Fin.elim0) _⟩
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
        have hrnd := detPauliRoundProto_copies_and_tv synth P_pos R aExp hR ha_le hm₀ k hk pr hprp
          R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_m₀ hL_m₀ hD2 hsyn
        have hc_eq := detPauliVotingLoopProto_succ_pos synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft voteCounts hm₀
        have hi_eq := pauliVotingLoopProto_succ_pos labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft voteCounts hm₀
        refine ⟨fun τ => ?_, fun ρ => ?_⟩
        · refine transcriptCopies_le_nat_of_proto_eq hc_eq ((tLeft + 1) * (11 * pauliN a * ν ^ 3)) (fun τ' => ?_) τ
          refine (protoBind_transcriptCopies_le (C₁ := 11 * pauliN a * ν ^ 3) (C₂ := tLeft * (11 * pauliN a * ν ^ 3)) _ _
            hrnd.1 (fun τr τ₂ => by
              rw [protoMap_transcriptCopies]
              let roundVote : Fin L → Option Bool := fun l =>
                if hl : l.val < M₀ then
                  let i : Fin M₀ := ⟨l.val, hl⟩
                  if hr : 0 < r_cnt i then τr.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                  else none
                else none
              let nextCounts : Fin M₀ → ℕ := fun i =>
                voteCounts i +
                  if (if hi : i.val < L then
                        if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                      else true) then 1 else 0
              exact (ih nextCounts).1 _) τ').trans_eq (by ring)
        · refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
          have hr := hrnd.2 ρ
          rw [hpr] at hr
          refine (ProtoOutTVLe.protoBind hr (fun τr => by
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < M₀ then
                let i : Fin M₀ := ⟨l.val, hl⟩
                if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                else none
              else none
            let nextCounts : Fin M₀ → ℕ := fun i =>
              voteCounts i +
                if (if hi : i.val < L then
                      if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                    else true) then 1 else 0
            exact ProtoOutTVLe.protoMap (π' := id) ((ih nextCounts).2 ρ) (fun _ => rfl))).mono ?_
          dsimp only [M₀, ν, a, D_max]; push_cast; apply le_of_eq; ring
      · have hc_eq : detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits (tLeft + 1) voteCounts =
            .halt (fun _ _ => none) := by
              simp only [detPauliVotingLoopProto, detVotingPositions]
              exact dite_eq_right hm₀
        have hi_eq := pauliVotingLoopProto_succ_neg labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft voteCounts hm₀
        refine ⟨fun τ => transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ,
          fun ρ => ProtoOutTVLe.of_proto_eq hc_eq hi_eq ((ProtoOutTVLe.refl (.halt (fun _ _ => none)) _).mono (by
            have hα_nn : 0 ≤ α_step := by
              have h : 0 ≤ α_step / 2 := le_trans (by positivity) hsyn
              linarith
            have : 0 ≤ detCopyTVErr (pauliS a) (2 * max 2 L) L_max D_max α_step p_bits := by
              unfold detCopyTVErr D_max
              positivity
            positivity))⟩

end WUP.PauliTomography
