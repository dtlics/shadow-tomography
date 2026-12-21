import WUP.PauliTomography.CompiledMain

/-! Parameter estimates for the deterministic implementation. Adapted from the
analysis in CompiledRuntime for the actual pulse count, coin count and error
split of the structural transition. -/
noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace DetBudget
set_option maxHeartbeats 6000000

noncomputable def rtRMax (D_max α : ℝ) : ℕ :=
  max 1 (Nat.ceil (D_max ^ 2 / α))

noncomputable def rtPsk (m_max : ℕ) (D_max α : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (2 * (rtRMax D_max α : ℝ) * ((2 * m_max : ℕ) : ℝ) / α)))

def rtKN : ℝ := 2 ^ 55 * pauliLambda
def rtKV : ℝ := 8192 / pauliC1 ^ 2
def rtKL : ℝ := 1 + 1 / (4 * pauliZeta)
def rtKtmin : ℝ := (2 : ℝ) ^ 73 / pauliC1
def rtKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
def rtKC : ℝ := max 1 (16 * 16 * 128 * 11 * rtKN * 65536)
def rtKD : ℝ := 128 * rtKS * rtKL * rtKtmin + 4
def rtKB : ℝ := rtKS + rtKD + 4 * rtKL + 1
def rtKα : ℝ := 2 * rtKC * rtKL * (4 : ℝ) ^ 32
def rtKR : ℝ := 1 + rtKD + rtKD ^ 2 * rtKα
def rtKpsk : ℝ := 1 + 8 * rtKR * rtKα + 97
def rtKpb : ℝ := 1 + 2 * rtKC * rtKB * (4 : ℝ) ^ 32 + 47

lemma rtKN_pos : 0 < rtKN := by
  have : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold rtKN; positivity
lemma rtKV_pos : 0 < rtKV := by have := pauliC1_pos; unfold rtKV; positivity
lemma rtKL_pos : 0 < rtKL := by have := pauliZeta_pos; unfold rtKL; positivity
lemma rtKtmin_pos : 0 < rtKtmin := by have := pauliC1_pos; unfold rtKtmin; positivity
lemma rtKS_pos : 0 < rtKS := by unfold rtKS; positivity
lemma rtKC_pos : 0 < rtKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
lemma rtKD_pos : 0 < rtKD := by have := rtKS_pos; have := rtKL_pos; have := rtKtmin_pos; unfold rtKD; positivity
lemma rtKB_pos : 0 < rtKB := by
  have := rtKS_pos; have := rtKL_pos; have := rtKD_pos; unfold rtKB; positivity
lemma rtKα_pos : 0 < rtKα := by have := rtKC_pos; have := rtKL_pos; unfold rtKα; positivity
lemma rtKR_pos : 0 < rtKR := by have := rtKD_pos; have := rtKα_pos; unfold rtKR; positivity
lemma rtKpsk_pos : 0 < rtKpsk := by have := rtKR_pos; have := rtKα_pos; unfold rtKpsk; positivity
lemma rtKpb_pos : 0 < rtKpb := by have := rtKC_pos; have := rtKB_pos; unfold rtKpb; positivity

lemma rt_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]

lemma rt_branch2_param_bounds {M M₀ d₀ k_cs : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hk1 : 1 ≤ k_cs) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hεinv_X : ε⁻¹ ≤ X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (L_max : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let V_J := pauliV prm.a prm.J
    (L_max : ℝ) ≤ rtKL * X ∧
    (C_loop : ℝ) ≤ rtKC * X ^ 6 ∧
    (rtRMax D_max α_step : ℝ) ≤ rtKR * X ^ 57 ∧
    (p_bits : ℝ) ≤ rtKpb * X ∧
    (rtPsk m_max D_max α_step : ℝ) ≤ rtKpsk * X ∧
    ((Nat.ceil (Real.logb 2 (1/t_min)) : ℕ) : ℝ) ≤ rtKtmin * X ^ 5 + 1 ∧
    (K_dir : ℝ) ≤ 327680 * X ^ 3 ∧
    (V_J : ℝ) ≤ rtKV * 16 * 65536 * X ^ 5 := by
  intro m_max t_min L_max T C_loop s_a D_max B_coin α_step p_bits K_dir V_J
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := rtKN_pos; have := rtKL_pos; have := rtKtmin_pos; have := rtKS_pos
  have := rtKC_pos; have := rtKD_pos; have := rtKB_pos
  have := rtKα_pos; have := rtKR_pos; have := rtKpsk_pos; have := rtKpb_pos
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  have hα_pos : 0 < α_step := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    dsimp only [α_step]; positivity
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
  have h2H_X : (2 : ℝ) ^ prm.H ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hlt := prm.hH_min (prm.hExp - 1) (by omega)
    have hH_div : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
      have : prm.H = 4 * 4 ^ (prm.hExp - 1) := by
        calc prm.H = 4 ^ prm.hExp := prm.hH_eq
          _ = 4 ^ ((prm.hExp - 1) + 1) := by congr 1; omega
          _ = 4 * 4 ^ (prm.hExp - 1) := pow_succ' 4 (prm.hExp - 1)
      exact_mod_cast this
    have hH_ub : (prm.H : ℝ) ≤ max 64 (4 * Real.logb 2 (1 + (d₀ : ℝ))) := by
      rcases max_cases (16 : ℝ) (Real.logb 2 (1 + (d₀ : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_left _ _)
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_right _ _)
    have h1d_X : 1 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX1]
    have hpow_max : (2 : ℝ) ^ (prm.H : ℝ) ≤ max ((2 : ℝ) ^ (64 : ℝ)) ((2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ)))) := by
      rcases le_max_iff.mp hH_ub with h1 | h2
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h1) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (le_max_right _ _)
    have hright_le : (2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ))) ≤ (2 * X) ^ 4 := by
      rw [mul_comm 4, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1d_X 4
    have hleft_le : (2 : ℝ) ^ (64 : ℝ) ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [show (2 : ℝ) ^ (64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num]
      have hX4p : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ hX1
      nlinarith only [hX4p, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity, show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]
    exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ rtKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 : (2 * t_min)⁻¹ ≤ (pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ :=
        inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤
        (2 : ℝ) ^ 72 * X ^ 5 := by
      rcases min_cases (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]
        calc prm.a⁻¹ * (2 : ℝ) ^ prm.H
            ≤ (16 * X) * ((2 : ℝ) ^ 68 * X ^ 4) := mul_le_mul ha_inv_X h2H_X (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 72 * X ^ 5 := by ring
      · rw [hm, one_div, inv_inv]
        have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_max_pos
        have hsq : Real.sqrt (m_max : ℝ) ≤ (m_max : ℝ) := by
          nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (m_max : ℝ)), Real.sqrt_nonneg (m_max : ℝ)]
        have hX5 : X ≤ X ^ 5 := by simpa only [pow_one] using hX_mono (show 1 ≤ 5 by omega)
        nlinarith only [hsq, hm_max_X, hX5, hX1]
    calc t_min⁻¹ ≤ (2 / pauliC1) * ((2 : ℝ) ^ 72 * X ^ 5) :=
          hinv_le.trans (mul_le_mul_of_nonneg_left hmax_inv (by have := pauliC1_pos; positivity))
      _ = rtKtmin * X ^ 5 := by unfold rtKtmin; ring
  have hL_max_X : (L_max : ℝ) ≤ rtKL * X := by
    have hLs := (pauliSlotCount_spec (m := m_max) hk1 (pauliC1 * prm.a)).2
    obtain ⟨eL, heL_eq, _, heL_min⟩ := hLs
    by_cases he0 : eL = 0
    · dsimp only [L_max]; rw [heL_eq, he0]; norm_num
      have hKL1 : (1 : ℝ) ≤ rtKL := by unfold rtKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
      nlinarith only [hKL1, hX1]
    · have hprev := heL_min (eL - 1) (by omega)
      have h4eq : ((4 ^ eL : ℕ) : ℝ) = 4 * ((4 ^ (eL - 1) : ℕ) : ℝ) := by
        have : 4 ^ eL = 4 * 4 ^ (eL - 1) := by
          calc 4 ^ eL = 4 ^ ((eL - 1) + 1) := by congr 1; omega
            _ = 4 * 4 ^ (eL - 1) := pow_succ' 4 (eL - 1)
        exact_mod_cast this
      have hca : (pauliC1 * prm.a) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ pauliC1 * prm.a := mul_nonneg pauliC1_pos.le ha_pos.le
        have h2 : pauliC1 * prm.a ≤ 1 := by unfold pauliC1; linarith only [ha_le8]
        nlinarith only [h1, h2]
      have hk1r : (1 : ℝ) ≤ (k_cs : ℝ) := by exact_mod_cast hk1
      have hzpos : 0 < pauliZeta := pauliZeta_pos
      have hdiv_lt : ((4 ^ (eL - 1) : ℕ) : ℝ) < (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((4 ^ (eL - 1) : ℕ) : ℝ))).mp hprev
        linarith only [hlt']
      have hL4 : (L_max : ℝ) ≤ 4 * ((m_max : ℝ) / (32 * pauliZeta)) := by
        dsimp only [L_max]; rw [heL_eq, h4eq]
        have hnum : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 ≤ (m_max : ℝ) := by
          nlinarith only [hca, Nat.cast_nonneg (α := ℝ) m_max]
        have hden : 32 * pauliZeta ≤ 32 * pauliZeta * (k_cs : ℝ) := by nlinarith only [hzpos, hk1r]
        have hstep : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) ≤
            (m_max : ℝ) / (32 * pauliZeta) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
        linarith only [hdiv_lt, hstep]
      calc (L_max : ℝ) ≤ 4 * ((2 * X) / (32 * pauliZeta)) :=
            hL4.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_max_X (by positivity)) (by norm_num))
        _ = (1 / (4 * pauliZeta)) * X := by ring
        _ ≤ rtKL * X := by unfold rtKL; nlinarith only [hX1]
  have hsqrtL_X : Real.sqrt (L_max : ℝ) ≤ rtKL * X := by
    have h1 : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_max_pos
    have hsq : Real.sqrt (L_max : ℝ) ≤ (L_max : ℝ) := by
      nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (L_max : ℝ)), Real.sqrt_nonneg (L_max : ℝ)]
    exact hsq.trans hL_max_X
  have hs_a_X : (s_a : ℝ) ≤ rtKS * X ^ 2 := by
    have hs_eq : (s_a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      dsimp only [s_a, pauliS, rotStep]; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by norm_num)
      _ = rtKS * X ^ 2 := by unfold rtKS; ring
  have hC_loop_X : (C_loop : ℝ) ≤ rtKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hdiv : T * prm.ν ≤ 16 * prm.J := Nat.div_mul_le_self (16 * prm.J) prm.ν
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hdiv
      exact_mod_cast hmul
    have hprod : ((T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ rtKC * X ^ 6 := by
      have hN_X : (pauliN prm.a : ℝ) ≤ rtKN * 65536 * X ^ 4 := by
        have h1 : (pauliN prm.a : ℝ) ≤ rtKN * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left ha4_X rtKN_pos.le)
        linarith only [h2]
      push_cast at hTν ⊢
      calc (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) := by ring
        _ ≤ 11 * (rtKN * 65536 * X ^ 4) * (16 * (16 * X) * (128 * X)) := by
            have hT_X : (T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3 ≤ 16 * (16 * X) * (128 * X) :=
              hTν.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hT_X (by positivity) (by positivity)
        _ = (16 * 16 * 128 * 11 * rtKN * 65536) * X ^ 6 := by ring
        _ ≤ rtKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hD_max_X : D_max ≤ rtKD * X ^ 9 := by
    dsimp only [D_max]; rw [div_eq_mul_inv]
    have h1 : 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤
        64 * (2 * X) * (rtKS * X ^ 2) * (rtKL * X) * (rtKtmin * X ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X (Nat.cast_nonneg _) (by positivity))
        hsqrtL_X (Real.sqrt_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
    have h2 : 2 * (m_max : ℝ) ≤ 4 * X ^ 9 := by
      have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
      linarith only [hm_max_X, hX19]
    have h3 : 64 * (2 * X) * (rtKS * X ^ 2) * (rtKL * X) * (rtKtmin * X ^ 5) + 4 * X ^ 9 = rtKD * X ^ 9 := by
      unfold rtKD; ring
    linarith only [h1, h2, h3]
  have hB_coin_X : B_coin + 1 ≤ rtKB * X ^ 9 := by
    have hX29 : X ^ 2 ≤ X ^ 9 := hX_mono (by omega)
    have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
    have hX09 : (1 : ℝ) ≤ X ^ 9 := one_le_pow₀ hX1
    have h1 : (s_a : ℝ) ≤ rtKS * X ^ 9 := hs_a_X.trans (mul_le_mul_of_nonneg_left hX29 rtKS_pos.le)
    have h4 : 2 * (L_max : ℝ) * (m_max : ℝ) ≤ 4 * rtKL * X ^ 9 := by
      calc 2 * (L_max : ℝ) * (m_max : ℝ)
          ≤ 2 * (rtKL * X) * (2 * X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_max_X (by norm_num)) hm_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 4 * rtKL * X ^ 2 := by ring
        _ ≤ 4 * rtKL * X ^ 9 := mul_le_mul_of_nonneg_left hX29 (by positivity)
    dsimp only [B_coin]; unfold rtKB; linarith only [h1, hD_max_X, h4, hX09]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_eq : α_step⁻¹ = 2 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_step]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_inv_X : α_step⁻¹ ≤ rtKα * X ^ 39 := by
    rw [hα_eq]
    calc 2 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 2 * (rtKC * X ^ 6) * (rtKL * X) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hL_max_X (Nat.cast_nonneg _) (by positivity))
            h2J_poly (by positivity) (by positivity)
      _ = rtKα * X ^ 39 := by unfold rtKα; ring
  have hR_max_X : (rtRMax D_max α_step : ℝ) ≤ rtKR * X ^ 57 := by
    have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity

    have hceil : (rtRMax D_max α_step : ℝ) ≤ D_max ^ 2 * α_step⁻¹ + 1 := by
      unfold rtRMax
      rw [div_eq_mul_inv]
      rcases max_cases 1 (Nat.ceil (D_max ^ 2 * α_step⁻¹)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; exact le_add_of_nonneg_left (by positivity)
      · rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hD2α : D_max ^ 2 * α_step⁻¹ ≤ rtKD ^ 2 * rtKα * X ^ 57 := by
      have hD2 : D_max ^ 2 ≤ (rtKD * X ^ 9) ^ 2 := pow_le_pow_left₀ hD_nn hD_max_X 2
      calc D_max ^ 2 * α_step⁻¹ ≤ (rtKD * X ^ 9) ^ 2 * (rtKα * X ^ 39) :=
            mul_le_mul hD2 hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = rtKD ^ 2 * rtKα * X ^ 57 := by ring
    have hD57 : D_max ≤ rtKD * X ^ 57 :=
      hD_max_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) rtKD_pos.le)
    have h157 : (1 : ℝ) ≤ X ^ 57 := one_le_pow₀ hX1
    unfold rtKR; linarith only [hceil, hD2α, hD57, h157, hD_nn]
  have hp_sk_X : (rtPsk m_max D_max α_step : ℝ) ≤ rtKpsk * X := by
    have harg_eq : 2 * (rtRMax D_max α_step : ℝ) * ((2 * m_max : ℕ) : ℝ) / α_step =
        8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ := by
      dsimp only [m_max]; push_cast; rw [div_eq_mul_inv]; ring
    have harg_ge1 : 1 ≤ 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ := by
      have hR1 : (1 : ℝ) ≤ (rtRMax D_max α_step : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hα1 : 1 ≤ α_step⁻¹ := by
        have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
        have hL1 : (1 : ℝ) ≤ (L_max : ℝ) := Nat.one_le_cast.mpr hL_max_pos
        have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
        rw [hα_eq]; nlinarith only [hC1, hL1, h2J1, mul_le_mul hC1 hL1 (by norm_num) (by linarith only [hC1])]
      nlinarith only [hR1, hM1, hα1, mul_le_mul hR1 hM1 (by norm_num) (by linarith only [hR1])]
    have hceil : (rtPsk m_max D_max α_step : ℝ) ≤ Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹) + 1 := by
      unfold rtPsk; rw [harg_eq]
      have hnn : 0 ≤ Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹) :=
        Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ ≤ (8 * rtKR * rtKα) * X ^ 97 := by
      calc 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹
          ≤ 8 * (rtKR * X ^ 57) * X * (rtKα * X ^ 39) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_max_X (by norm_num)) hM0_X (Nat.cast_nonneg _) (by positivity))
              hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = (8 * rtKR * rtKα) * X ^ 97 := by ring
    have h8_ge1 : (1 : ℝ) ≤ 8 * rtKR * rtKα := by
      have hKR1 : (1 : ℝ) ≤ rtKR := by unfold rtKR; linarith only [show 0 ≤ rtKD + rtKD ^ 2 * rtKα by positivity]
      have hKα1 : (1 : ℝ) ≤ rtKα := by
        have hKL1 : (1 : ℝ) ≤ rtKL := by unfold rtKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
        have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
        unfold rtKα
        nlinarith only [hKL1, hKC1, mul_le_mul hKC1 hKL1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith only [hKR1, hKα1]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (rt_log_poly hX1 (8 * rtKR * rtKα) 97 h8_ge1)
    unfold rtKpsk; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hp_bits_X : (p_bits : ℝ) ≤ rtKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, D_max]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn : 0 ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) :=
        Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * rtKC * rtKB * (4 : ℝ) ^ 32) * X ^ 47 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (rtKC * X ^ 6) * (rtKB * X ^ 9) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * rtKC * rtKB * (4 : ℝ) ^ 32) * X ^ 47 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * rtKC * rtKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ rtKB := by
        unfold rtKB; linarith only [show 0 ≤ rtKS + rtKD + 4 * rtKL by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (rt_log_poly hX1 (2 * rtKC * rtKB * (4 : ℝ) ^ 32) 47 h2C_ge1)
    unfold rtKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]

  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hK_le : (K_dir : ℝ) ≤ 80 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := by
    have hbig : (1 : ℝ) ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 := by
      have hJ1r : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ1
      rw [one_le_div (sq_pos_of_pos ha_pos)]
      nlinarith only [ha_pos, ha_le8, hJ1r]
    have hce : (K_dir : ℝ) ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 + 1 := by
      dsimp only [K_dir]
      have hpos : 1 ≤ Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
      rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
    rw [div_eq_mul_inv, ← inv_pow] at hce hbig
    linarith only [hce, hbig]
  have hK_X : (K_dir : ℝ) ≤ 327680 * X ^ 3 := by
    have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    calc (K_dir : ℝ) ≤ 80 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 := hK_le
      _ ≤ 80 * (16 * X) * (256 * X ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity)
      _ = 327680 * X ^ 3 := by ring

  have := rtKV_pos
  have hV1 : (V_J : ℝ) ≤ rtKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
  have hV2 : (V_J : ℝ) ≤ rtKV * 16 * 65536 * X ^ 5 := by
    calc (V_J : ℝ) ≤ rtKV * (16 * X) * (65536 * X ^ 4) :=
          hV1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le rtKV_pos.le) ha4_X (by positivity) (by positivity))
      _ = rtKV * 16 * 65536 * X ^ 5 := by ring

  refine ⟨hL_max_X, hC_loop_X, hR_max_X, hp_bits_X, hp_sk_X, ?_, hK_X, hV2⟩
  rw [one_div]
  by_cases h : 1 ≤ t_min⁻¹
  · exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h)).le.trans
      (add_le_add ((logb_two_le_self h).trans htmin_inv_X) le_rfl)
  · have hz := Real.logb_le_logb_of_le one_lt_two (by positivity) (not_le.mp h).le
    rw [Real.logb_one] at hz
    rw [Nat.ceil_eq_zero.mpr hz, Nat.cast_zero]
    positivity

end DetBudget
end WUP.PauliTomography
