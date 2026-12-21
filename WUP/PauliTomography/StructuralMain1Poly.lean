import WUP.PauliTomography.StructuralMain1Param
import WUP.PauliTomography.StructuralMain1PolyCore

/-! Uniform polynomial bound for the two branch budgets, including the output
denominator. No dependence on the labels or the observed trajectory enters
the coefficient or degree. -/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

open DetBudget
set_option maxHeartbeats 1200000

theorem detRun_poly : ∃ (A : ℝ) (d : ℕ), 0 < A ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
      ((detRunGates hM P ε hε0 hε1 + detRunDraws hM P ε hε0 hε1 +
        detPauliOutDen hM P ε hε0 hε1 : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹)^d := by
  let s := uniformFiniteSynth1_of_finiteSK
  let d := s.polyDeg + 57
  have hC := runCoeff_pos s
  refine ⟨99 * (runCoeff s)^5 * 2^(d*5), d*5, by positivity, ?_⟩
  intro n M hM P ε hε0 hε1
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d₀ : ℕ := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin_ge : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    linarith only [h1, hmin_ge]
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h := inv_anti₀ (by positivity) ha_ge_eps16
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]

  let X := 2 * ((n:ℝ) + (M:ℝ) + ε⁻¹)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hi : 0 < ε⁻¹ := by positivity
  have hX4 : 4 ≤ X := by unfold X; linarith only [hM_r, hn0, hi]
  have hX_ge1 : 1 ≤ X := by linarith only [hX4]
  have hM_le_X : (M:ℝ) ≤ X := by unfold X; linarith only [hM_r, hn0, hi]
  have hn_le_X : (n:ℝ) ≤ X := by unfold X; linarith only [hM_r, hn0, hi]
  have hε_X : ε⁻¹ ≤ X := by unfold X; linarith only [hM_r, hn0, hi]
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (logb_two_le_self (by linarith only [hX_ge1]))
    linarith only [prm.hJ_lt, h1]
  have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ Real.logb 2 (4 * X) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
      linarith only [prm.hJ_lt, h1]
    calc (2 : ℝ) ^ (8 * prm.J)
        = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
          rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

  let k_cs := if hn4 : 4 ≤ n then (pauli_countsketch_width_le_two_n hn4).choose_spec.choose else 1
  let m_max := 2 * M₀
  let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
  let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
  let T := 16 * prm.J / prm.ν
  let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
  let s_a := pauliS prm.a
  let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
  let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (L_max : ℝ))
  let R_trot := max 1 (Nat.ceil (D_max ^ 2 / α_step))
  let p_sk := max 1 (Nat.ceil (Real.logb 2 (2 * (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) / α_step)))
  let eMax := Nat.ceil (Real.logb 2 (1 / t_min))
  let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
  let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
  let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
  let V_J := pauliV prm.a prm.J
  let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)

  have hk1 : 1 ≤ k_cs := by
    unfold k_cs
    split
    · rename_i hn4
      exact (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec.2.1
    · exact le_rfl
  obtain ⟨hW, hc, hR, hb, hp, he, hK, hV⟩ := rt_branch2_param_bounds prm
    (show 2 ≤ M₀ by omega) hk1 hM₀_le_M hd₀_le_M hX4 hM_le_X hε_X ha_le8 ha_inv_le hJ_le h2J_poly
  let Y := runCoeff s * X ^ d
  have hcap : (cap : ℝ) ≤ rtKC * X ^ 6 :=
    (Nat.cast_le.mpr (show cap ≤ C_loop from le_max_right _ _)).trans hc
  have hden : (detPauliOutDen hM P ε hε0 hε1 : ℝ) ≤ 327680 * X ^ 3 := by
    have ha' : ((2 ^ prm.aExp : ℕ) : ℝ) ≤ 16 * X := by
      have h1 : prm.a⁻¹ = ((2 ^ prm.aExp : ℕ) : ℝ) := by
        rw [prm.ha_eq, _root_.zpow_neg, inv_inv, zpow_natCast]; push_cast; rfl
      linarith only [ha_inv_le, h1, hε_X]
    have hx3 : X ≤ X ^ 3 := by simpa using pow_le_pow_right₀ hX_ge1 (show 1 ≤ 3 by decide)
    unfold detPauliOutDen
    dsimp only
    split
    · exact hK
    · split
      · exact ha'.trans (by linarith only [hx3,hX_ge1])
      · rw [Nat.cast_one]; linarith only [hx3,hX_ge1]
  have hL_X : (L:ℝ) ≤ X := (Nat.cast_le.mpr hL_le_M).trans hM_le_X
  have hm_X : (m_max:ℝ) ≤ 2 * X := by
    have hm : (M₀:ℝ) ≤ X := (Nat.cast_le.mpr hM₀_le_M).trans hM_le_X
    unfold m_max; push_cast; linarith only [hm]
  have hbound := runSizeEstimate s hX_ge1 hn_le_X hL_X hm_X hW hcap hR hb hp
    (show 1 ≤ p_sk from le_max_left _ _) he hK hV hden
  have heq : 99 * Y ^ 5 = 99 * runCoeff s ^ 5 * 2 ^ (d * 5) * ((n:ℝ) + (M:ℝ) + ε⁻¹) ^ (d * 5) := by
    unfold Y X
    rw [mul_pow, ← pow_mul, mul_pow 2]
    ac_rfl
  rw [← heq]
  change (((L * (K_dir * (3*n)) + (V_J*(2*n) + cap * detGUnit s n m_max L_max R_trot p_sk)) +
    (L * (K_dir * (1+n)) + (V_J*(2*n+2*n) + cap * detDUnit n m_max L_max p_bits eMax)) +
      detPauliOutDen hM P ε hε0 hε1 : ℕ) : ℝ) ≤ _
  unfold detGUnit detDUnit detDRead
  push_cast
  exact hbound

end WUP.PauliTomography
