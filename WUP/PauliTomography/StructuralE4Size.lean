import WUP.PauliTomography.StructuralE4Run

/-! Uniform polynomial envelope for the actual paired-run gate, record and output sizes.
The precision estimates follow the scalar parameter inequalities from PairCompiled. -/
noncomputable section
namespace WUP.PauliTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
set_option maxHeartbeats 3200000

namespace E4Size

private lemma pair_logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  have hsub : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  nlinarith

private lemma pair_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := pair_logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := pair_logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]
private def pairKV : ℝ := 8192 / pauliC1 ^ 2
private def pairKN : ℝ := (2 : ℝ) ^ 55 * pairLambda * 65536
private def pairKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def pairKtmin : ℝ := (2 / pauliC1) * (2 : ℝ) ^ 72
private def pairKC : ℝ := max 1 (18 * pairKN * 32768)
private def pairKvf : ℝ := 128 * pairKS * pairKtmin
private def pairKcMax : ℝ := 4 * pairKS * pairKtmin
private def pairKD : ℝ := max (2 * (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1)) (pairKvf + 1)
private def pairKB : ℝ := pairKS + 2 * (pairKtmin + 1) + pairKvf + 2
private def pairKα : ℝ := 2 * pairKC * (4 : ℝ) ^ 32
private def pairKpb : ℝ := 2 * pairKC * pairKB * (4 : ℝ) ^ 32 + 47
private def pairKR : ℝ := pairKD + pairKD ^ 2 * pairKα + 1
private def pairKpmax : ℝ := 24 * pairKR * pairKα + 108
private lemma pairKV_pos : 0 < pairKV := by have := pauliC1_pos; unfold pairKV; positivity
private lemma pairKN_pos : 0 < pairKN := by have := pairLambda_pos; unfold pairKN; positivity
private lemma pairKS_pos : 0 < pairKS := by unfold pairKS; positivity
private lemma pairKtmin_pos : 0 < pairKtmin := by have := pauliC1_pos; unfold pairKtmin; positivity
private lemma pairKC_pos : 0 < pairKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
private lemma pairKvf_pos : 0 < pairKvf := by have := pairKS_pos; have := pairKtmin_pos; unfold pairKvf; positivity
private lemma pairKcMax_pos : 0 < pairKcMax := by have := pairKS_pos; have := pairKtmin_pos; unfold pairKcMax; positivity
private lemma pairKD_pos : 0 < pairKD := lt_of_lt_of_le (by have := pairKvf_pos; positivity) (le_max_right _ _)
private lemma pairKB_pos : 0 < pairKB := by have := pairKS_pos; have := pairKtmin_pos; have := pairKvf_pos; unfold pairKB; positivity
private lemma pairKα_pos : 0 < pairKα := by have := pairKC_pos; unfold pairKα; positivity
private lemma pairKpb_pos : 0 < pairKpb := by have := pairKC_pos; have := pairKB_pos; unfold pairKpb; positivity
private lemma pairKR_pos : 0 < pairKR := by have := pairKD_pos; have := pairKα_pos; unfold pairKR; positivity
private lemma pairKpmax_pos : 0 < pairKpmax := by have := pairKR_pos; have := pairKα_pos; unfold pairKpmax; positivity

private lemma precision {K : ℕ} {D α X : ℝ}
    (hX1 : 1 ≤ X) (hK1 : 1 ≤ K) (hK : (K : ℝ) ≤ 12 * X)
    (hD0 : 0 ≤ D) (hD : D ≤ pairKD * X ^ 15)
    (hα0 : 0 < α) (hα1 : 1 ≤ α⁻¹) (hα_inv : α⁻¹ ≤ pairKα * X ^ 38) :
    let R := e4Trotter D α
    (R : ℝ) ≤ pairKR * X ^ 68 ∧
    ((max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (K : ℝ) / α))) : ℕ) : ℝ) ≤ pairKpmax * X := by
  intro Rmax
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := pairKD_pos; have := pairKα_pos; have := pairKR_pos; have := pairKpmax_pos
  set pmax : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) / α)))
  have hR_le : (Rmax : ℝ) ≤ pairKR * X ^ 68 := by
    have harg_nn : 0 ≤ D ^ 2 / α := by positivity
    have hceil : (Rmax : ℝ) ≤ D ^ 2 / α + 1 := by
      dsimp only [Rmax, e4Trotter]
      rcases max_cases 1 (Nat.ceil (D ^ 2 / α)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one harg_nn).le
    have hD68 : D ≤ pairKD * X ^ 68 := hD.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKD_pos.le)
    have hD2α : D ^ 2 / α ≤ pairKD ^ 2 * pairKα * X ^ 68 := by
      rw [div_eq_mul_inv]
      calc D ^ 2 * α⁻¹ ≤ (pairKD * X ^ 15) ^ 2 * (pairKα * X ^ 38) :=
            mul_le_mul (pow_le_pow_left₀ hD0 hD 2) hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = pairKD ^ 2 * pairKα * X ^ 68 := by ring
    have h168 : (1 : ℝ) ≤ X ^ 68 := one_le_pow₀ hX1
    unfold pairKR
    linarith only [hceil,hD2α,h168,hD0,hD68]
  have hp_le : (pmax : ℝ) ≤ pairKpmax * X := by
    have hR1 : (1 : ℝ) ≤ (Rmax : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    have harg_ge1 : 1 ≤ 2 * (Rmax : ℝ) * (K : ℝ) / α := by
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul hR1 hK1r (by norm_num) (by linarith)]
    have hceil : (pmax : ℝ) ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) + 1 := by
      dsimp only [pmax]
      rw [div_eq_mul_inv]
      have hnn : 0 ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) :=
        Real.logb_nonneg one_lt_two (by rwa [← div_eq_mul_inv])
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹ ≤ (24 * pairKR * pairKα) * X ^ 107 := by
      calc 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹
          ≤ 2 * (pairKR * X ^ 68) * (12 * X) * (pairKα * X ^ 38) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hK (Nat.cast_nonneg _) (by positivity))
              hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = (24 * pairKR * pairKα) * X ^ 107 := by ring
    have h24_ge1 : (1 : ℝ) ≤ 24 * pairKR * pairKα := by
      have hKR1 : 1 ≤ pairKR := by unfold pairKR; linarith [show 0 ≤ pairKD + pairKD ^ 2 * pairKα by positivity]
      have hKα1 : 1 ≤ pairKα := by
        have hKC1 : 1 ≤ pairKC := le_max_left 1 _
        unfold pairKα; nlinarith [show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (pair_log_poly hX1 (24 * pairKR * pairKα) 107 h24_ge1)
    unfold pairKpmax; push_cast at hlb; linarith
  exact ⟨hR_le,hp_le⟩

def coeff (sk : UniformFiniteSynth1) : ℝ :=
  400000 + pairKV * 16 * 65536 + pairKC + pairKR + pairKpb + pairKtmin +
    sk.constC * pairKpmax ^ sk.polyDeg

lemma coeff_lb (sk : UniformFiniteSynth1) :
    400000 ≤ coeff sk ∧ pairKV * 16 * 65536 ≤ coeff sk ∧ pairKC ≤ coeff sk ∧
    pairKR ≤ coeff sk ∧ pairKpb ≤ coeff sk ∧ pairKtmin ≤ coeff sk ∧
    sk.constC * pairKpmax ^ sk.polyDeg ≤ coeff sk := by
  have h : 0 ≤ sk.constC * pairKpmax ^ sk.polyDeg :=
    mul_nonneg sk.constC_pos.le (pow_nonneg pairKpmax_pos.le _)
  unfold coeff
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith only [h,pairKV_pos,pairKC_pos,pairKR_pos,pairKpb_pos,pairKtmin_pos]


lemma parameters (sk : UniformFiniteSynth1) {M M₀ d₀ : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 3 ≤ X) (hM_X : (M : ℝ) ≤ X) (hεinv_X : ε⁻¹ ≤ X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let V_J := pauliV prm.a prm.J
    let D := pairPulseD prm.a m_max t_min 1
    let r := e4Trotter D α_pulse
    let p := e4SynthBits r m_max α_pulse
    let E := pauliStartStrengthExp ((2 ^ prm.hExp)^2) m_max prm.aExp
    let Y := coeff sk * X^(sk.polyDeg+68)
    (V_J : ℝ) ≤ Y ∧ (C_loop : ℝ) ≤ Y ∧ (T : ℝ) ≤ Y ∧ (r : ℝ) ≤ Y ∧
      (sk.gateCount p : ℝ) ≤ Y ∧ (E : ℝ) ≤ Y ∧ (p_bits : ℝ) ≤ Y ∧
      ((2 ^ prm.aExp : ℕ) : ℝ) ≤ Y ∧ (m_max : ℝ) ≤ Y := by
  intro m_max t_min T C_loop B_coin α_pulse p_bits V_J D r p E Y
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := pairKV_pos; have := pairKN_pos; have := pairKS_pos; have := pairKtmin_pos
  have := pairKC_pos; have := pairKvf_pos; have := pairKcMax_pos; have := pairKD_pos
  have := pairKB_pos; have := pairKα_pos; have := pairKpb_pos; have := pairKR_pos
  have := pairKpmax_pos
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha2_X : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
    rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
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
      nlinarith only [one_le_pow₀ (n := 4) hX1, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity,
        show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]; exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ pairKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 := inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤ (2 : ℝ) ^ 72 * X ^ 5 := by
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
      _ = pairKtmin * X ^ 5 := by unfold pairKtmin; ring
  have hs_a_X : (pauliS prm.a : ℝ) ≤ pairKS * X ^ 2 := by
    have hs_eq : (pauliS prm.a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      unfold pauliS rotStep; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2_X (by positivity)) (by norm_num)
      _ = pairKS * X ^ 2 := by unfold pairKS; ring
  have hN_X : (pairN prm.a : ℝ) ≤ pairKN * X ^ 4 := by
    calc (pairN prm.a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
      _ ≤ (2 : ℝ) ^ 55 * pairLambda * (65536 * X ^ 4) :=
          mul_le_mul_of_nonneg_left ha4_X (by have := pairLambda_pos; positivity)
      _ = pairKN * X ^ 4 := by unfold pairKN; ring
  have hVJ_X : (V_J : ℝ) ≤ pairKV * 16 * 65536 * X ^ 5 := by
    have hV_ub : (V_J : ℝ) ≤ pairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
    calc (V_J : ℝ) ≤ pairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := hV_ub
      _ ≤ pairKV * (16 * X) * (65536 * X ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le pairKV_pos.le) ha4_X (by positivity) (by positivity)
      _ = pairKV * 16 * 65536 * X ^ 5 := by ring
  have hT_X : (T : ℝ) ≤ 256 * X := by
    have hT_le : T ≤ 16 * prm.J := Nat.div_le_self (16 * prm.J) prm.ν
    have hT_r : (T : ℝ) ≤ 16 * (prm.J : ℝ) := by exact_mod_cast hT_le
    linarith only [hT_r, hJ_le]
  have hTν_X : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 32768 * X ^ 2 := by
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (pair_logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    calc (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := hTν
      _ ≤ 16 * (16 * X) * (128 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity)
      _ = 32768 * X ^ 2 := by ring
  have hC_loop_X : (C_loop : ℝ) ≤ pairKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ pairKC := le_max_left 1 _
    have hprod : ((T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ pairKC * X ^ 6 := by
      push_cast
      calc (T : ℝ) * (18 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 18 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by push_cast; ring
        _ ≤ 18 * (pairKN * X ^ 4) * (32768 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hTν_X (by positivity) (by positivity)
        _ = (18 * pairKN * 32768) * X ^ 6 := by ring
        _ ≤ pairKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hM_max_X : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ (pairKtmin + 1) * X ^ 5 := by
    have hceil : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ t_min⁻¹ + 1 := by
      rcases max_cases 1 (Nat.ceil (1 / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [inv_pos.mpr ht_min_pos]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t_min)).le
        linarith only [h1, show 1 / t_min = t_min⁻¹ from one_div t_min]
    have h15 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX1
    nlinarith only [hceil, htmin_inv_X, h15]
  have hvf_X : pairVerifFieldBound prm.a m_max t_min 1 ≤ pairKvf * X ^ 8 := by
    unfold pairVerifFieldBound; rw [one_pow, mul_one, div_eq_mul_inv]
    calc 64 * (m_max : ℝ) * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 64 * (2 * X) * (pairKS * X ^ 2) * (pairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X
            (Nat.cast_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = pairKvf * X ^ 8 := by unfold pairKvf; ring
  have hcMax_X : 4 * (pauliS prm.a : ℝ) / t_min ≤ pairKcMax * X ^ 7 := by
    rw [div_eq_mul_inv]
    calc 4 * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 4 * (pairKS * X ^ 2) * (pairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_a_X (by norm_num)) htmin_inv_X
            (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = pairKcMax * X ^ 7 := by unfold pairKcMax; ring
  have hB_coin_X : B_coin + 1 ≤ pairKB * X ^ 8 := by
    have h1 : (pauliS prm.a : ℝ) ≤ pairKS * X ^ 8 := hs_a_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKS_pos.le)
    have h2 : (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) ≤ 2 * (pairKtmin + 1) * X ^ 8 := by
      have hM_eq : (max 1 (Nat.ceil (1 / t_min)) : ℝ) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by push_cast; rfl
      rw [hM_eq]
      calc (m_max : ℝ) * ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ)
          ≤ (2 * X) * ((pairKtmin + 1) * X ^ 5) := mul_le_mul hm_max_X hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (pairKtmin + 1) * X ^ 6 := by ring
        _ ≤ 2 * (pairKtmin + 1) * X ^ 8 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h3 : (m_max : ℝ) / 2 + 1 ≤ 2 * X ^ 8 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h18 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
      linarith only [hm_max_X, hX18, h18]
    dsimp only [B_coin]; unfold pairKB; linarith only [h1, h2, hvf_X, h3]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_pos : 0 < α_pulse := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    dsimp only [α_pulse]; positivity
  have hα_eq : α_pulse⁻¹ = 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_pulse]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_ge1 : 1 ≤ α_pulse⁻¹ := by
    have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
    rw [hα_eq]; nlinarith only [hC1, h2J1]
  have hα_inv_X : α_pulse⁻¹ ≤ pairKα * X ^ 38 := by
    rw [hα_eq]
    calc 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 2 * (pairKC * X ^ 6) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) h2J_poly (by positivity) (by positivity)
      _ = pairKα * X ^ 38 := by unfold pairKα; ring
  have hp_bits_X : (p_bits : ℝ) ≤ pairKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn := Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * pairKC * pairKB * (4 : ℝ) ^ 32) * X ^ 46 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (pairKC * X ^ 6) * (pairKB * X ^ 8) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * pairKC * pairKB * (4 : ℝ) ^ 32) * X ^ 46 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * pairKC * pairKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ pairKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ pairKB := by unfold pairKB; linarith [show 0 ≤ pairKS + 2 * (pairKtmin + 1) + pairKvf by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (pair_log_poly hX1 (2 * pairKC * pairKB * (4 : ℝ) ^ 32) 46 h2C_ge1)
    unfold pairKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hD : D ≤ pairKD * X ^ 15 := by
    let cMax : ℝ := 4 * (pauliS prm.a : ℝ) / t_min
    let D_tr : ℝ := (m_max : ℝ) * (4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 +
      16 * (1 : ℝ) ^ 2 * cMax + 1 / 2)
    let D_v : ℝ := pairVerifFieldBound prm.a m_max t_min 1 + 1 * (m_max : ℝ) / 2
    have hDtr_le : D_tr ≤ pairKD * X ^ 15 := by
      have hc0 : 0 ≤ cMax := by dsimp only [cMax]; positivity
      have hc2 : cMax ^ 2 ≤ pairKcMax ^ 2 * X ^ 14 := by
        calc cMax ^ 2 ≤ (pairKcMax * X ^ 7) ^ 2 := pow_le_pow_left₀ hc0 hcMax_X 2
          _ = pairKcMax ^ 2 * X ^ 14 := by ring
      have hc1 : cMax ≤ pairKcMax * X ^ 14 := hcMax_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKcMax_pos.le)
      have h14 : (1 : ℝ) ≤ X ^ 14 := one_le_pow₀ hX1
      have hin : 4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax + 1 / 2 ≤
          (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1) * X ^ 14 := by
        nlinarith only [hc2, hc1, h14]
      calc D_tr ≤ (2 * X) * ((4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1) * X ^ 14) :=
            mul_le_mul hm_max_X hin (by positivity) (by positivity)
        _ = (2 * (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1)) * X ^ 15 := by ring
        _ ≤ pairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hDv_le : D_v ≤ pairKD * X ^ 15 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h8 : D_v ≤ (pairKvf + 1) * X ^ 8 := by dsimp only [D_v]; linarith only [hvf_X, hm_max_X, hX18]
      calc D_v ≤ (pairKvf + 1) * X ^ 8 := h8
        _ ≤ (pairKvf + 1) * X ^ 15 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
        _ ≤ pairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact max_le hDtr_le hDv_le
  have hD0 : 0 ≤ D := by
    unfold D pairPulseD
    dsimp only
    apply le_trans _ (le_max_left _ _)
    positivity
  have hrp := precision (K := 6*m_max) hX1 (by omega)
    (by push_cast; linarith only [hm_max_X]) hD0 hD hα_pos hα_ge1 hα_inv_X
  have hp : (p : ℝ) ≤ pairKpmax * X := by
    dsimp only [p,e4SynthBits]
    rw [← mul_assoc]
    exact hrp.2
  have hgate : (sk.gateCount p : ℝ) ≤ sk.constC * pairKpmax ^ sk.polyDeg * X ^ sk.polyDeg := by
    rw [mul_assoc, ← mul_pow]
    exact (sk.gateCount_poly p (le_max_left 1 _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp _) sk.constC_pos.le)
  have hE : (E : ℝ) ≤ t_min⁻¹ := by
    have hE' : t_min = (2 : ℝ) ^ (-(E : ℤ)) := by
      unfold t_min
      rw [prm.ha_eq]
      exact pauliStartStrength_eq_pow_neg_exp hm_max_pos
    rw [hE', _root_.zpow_neg, inv_inv, zpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := E)).le
  have hA : ((2 ^ prm.aExp : ℕ) : ℝ) = prm.a⁻¹ := by
    rw [prm.ha_eq, _root_.zpow_neg, inv_inv, zpow_natCast]
    push_cast
    rfl
  obtain ⟨hbig,hv,hc,hr,hb,ht,hs⟩ := coeff_lb sk
  have mono : ∀ {u : ℝ} {k : ℕ}, u ≤ coeff sk → k ≤ sk.polyDeg+68 → u * X^k ≤ Y :=
    fun hu hk => mul_le_mul hu (hX_mono hk) (by positivity) (by linarith only [hbig])
  have line : ∀ {u : ℝ}, u ≤ coeff sk → u * X ≤ Y :=
    fun hu => by simpa using mono (k := 1) hu (by omega)
  rw [hA]
  exact ⟨hVJ_X.trans (mono hv (by omega)),hC_loop_X.trans (mono hc (by omega)),
    hT_X.trans (line (by linarith only [hbig])),hrp.1.trans (mono hr (by omega)),
    hgate.trans (mono hs (by omega)), hE.trans (htmin_inv_X.trans (mono ht (by omega))),
    hp_bits_X.trans (line hb), ha_inv_X.trans (line (by linarith only [hbig])),
    hm_max_X.trans (line (by linarith only [hbig]))⟩


end E4Size
end WUP.PauliTomography
