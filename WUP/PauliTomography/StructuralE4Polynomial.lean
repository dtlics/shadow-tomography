import WUP.PauliTomography.StructuralE4RunReset
import WUP.PauliTomography.StructuralE4Size
noncomputable section
namespace WUP.PauliTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
set_option maxHeartbeats 3200000

namespace E4Size
set_option maxHeartbeats 400000 in
private lemma combine (sk : UniformFiniteSynth1)
    (n m u v r p t h e b a : ℕ) (Y : ℝ)
    (hy : 1 ≤ Y) (hn : (n : ℝ) ≤ Y) (hm : (m : ℝ) ≤ Y) (hu : (u : ℝ) ≤ Y)
    (hv : (v : ℝ) ≤ Y) (hr : (r : ℝ) ≤ Y) (hg : (sk.gateCount p : ℝ) ≤ Y)
    (ht : (t : ℝ) ≤ Y) (hh : ((t*h : ℕ) : ℝ) ≤ Y) (he : (e : ℝ) ≤ Y)
    (hb : (b : ℝ) ≤ Y) (ha : (a : ℝ) ≤ Y) :
    ((v * (2*n) + t * (h * detPairGateUnit sk n m r p) +
      (v * (2*n+2*n) + t * (h * detPairDrawUnit n m e b + u*b)) + a : ℕ) : ℝ) ≤
      200 * Y^4 := by
  rw [Nat.mul_add t, ← Nat.mul_assoc t h, ← Nat.mul_assoc t h]
  unfold detPairGateUnit detPairDrawUnit detPairReadUnit
  push_cast at hh ⊢
  calc
    _ ≤ Y * (2*Y) + Y * (Y * (6*Y) * (8*(2*Y+Y) + Y) + 4*Y + 2*Y) +
      (Y*(2*Y+2*Y) + (Y * (Y + (Y+Y+(2*Y+(2*Y+Y))) + Y*Y) + Y*(Y*Y))) + Y := by
        gcongr
    _ ≤ 200 * Y^4 := by
      have h4 : 0 ≤ Y ^ 4 := by positivity
      have h1 := pow_le_pow_right₀ hy (show 1 ≤ 4 by decide)
      have h2 := pow_le_pow_right₀ hy (show 2 ≤ 4 by decide)
      have h3 := pow_le_pow_right₀ hy (show 3 ≤ 4 by decide)
      linarith only [h1,h2,h3,h4]

private lemma direct (sk : UniformFiniteSynth1) {J L n : ℕ} {a X : ℝ}
    (hJ1 : 1 ≤ J) (ha_pos : 0 < a) (ha_le8 : a ≤ 1 / 8) (ha_inv_X : a⁻¹ ≤ 16 * X)
    (hJ_le : (J : ℝ) ≤ 16 * X) (hX_ge1 : 1 ≤ X)
    (hl : (L : ℝ) ≤ coeff sk * X^(sk.polyDeg+68))
    (hnY : (n : ℝ) ≤ coeff sk * X^(sk.polyDeg+68)) :
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    ((L * (K_dir * (3*n)) + L * (K_dir * (1+n)) + K_dir : ℕ) : ℝ) ≤
      200*(coeff sk * X^(sk.polyDeg+68))^4 := by
    intro K_dir
    have hcoeff := (coeff_lb sk).1
    have hpos : 0 < coeff sk := by linarith only [hcoeff]
    let Y := coeff sk * X^(sk.polyDeg+68)
    have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by linarith only [hcoeff]) (one_le_pow₀ hX_ge1)
    have hK_le : (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := by
      have hbig : (1 : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 := by
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        rw [one_le_div (sq_pos_of_pos ha_pos)]; nlinarith only [ha_pos, ha_le8, hJ1r]
      have hce : (K_dir : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 + 1 := by
        dsimp only [K_dir]
        have hpos : 1 ≤ Nat.ceil (40 * (J : ℝ) / a ^ 2) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
        rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
      rw [div_eq_mul_inv, ← inv_pow] at hce hbig; linarith only [hce, hbig]
    have hK_X : (K_dir : ℝ) ≤ 80 * (16 * X) * (256 * X ^ 2) := by
      have ha2 : a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
        rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
      exact hK_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity))
    have hk : (K_dir : ℝ) ≤ Y := by
      refine hK_X.trans ?_
      rw [show 80 * (16 * X) * (256 * X ^ 2) = 327680 * X ^ 3 by ring]
      exact mul_le_mul (by linarith only [hcoeff]) (pow_le_pow_right₀ hX_ge1 (by omega))
        (by positivity) hpos.le
    change ((L * (K_dir * (3*n)) + L * (K_dir * (1+n)) + K_dir : ℕ) : ℝ) ≤ 200*Y^4
    push_cast
    calc
      _ ≤ Y * (Y * (3*Y)) + Y * (Y * (1+Y)) + Y := by gcongr
      _ ≤ 200*Y^4 := by
        linarith only [pow_le_pow_right₀ hy (show 1 ≤ 4 by decide),
          pow_le_pow_right₀ hy (show 2 ≤ 4 by decide),pow_le_pow_right₀ hy (show 3 ≤ 4 by decide),
          show 0 ≤ Y^4 by positivity]

end E4Size
set_option maxHeartbeats 500000
open E4Size

private lemma pair_logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  have hsub : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  nlinarith

/-- A single uniform polynomial bounds gates, all charged decision bits and the
common output denominator of the deterministic paired run. -/
theorem detPairRun_poly (sk : UniformFiniteSynth1) :
    ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ (n M : ℕ) (hM : 2 ≤ M)
      (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
      ((detPairRunGates sk hM P ε hε0 hε1 + detPairRunDraws hM P ε hε0 hε1 +
        detPairOutDen hM P ε hε0 hε1 : ℕ) : ℝ) ≤
          A * ((n : ℝ) + (M : ℝ) + ε⁻¹)^d := by
  have hcoeff := (coeff_lb sk).1
  have hpos : 0 < coeff sk := by linarith only [hcoeff]
  refine ⟨200 * coeff sk ^ 4, (sk.polyDeg+68)*4, by positivity, ?_⟩
  intro n M hM P ε hε0 hε1
  let d₀ := (pauliCommMatrix P).rank / 2
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  let X := (n : ℝ) + (M : ℝ) + ε⁻¹
  have hε : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hX3 : 3 ≤ X := by unfold X; linarith only [hn,hM_r,hε]
  have hX_ge1 : 1 ≤ X := by linarith only [hX3]
  have hM_X : (M : ℝ) ≤ X := by unfold X; linarith only [hn,hε]
  have hn_X : (n : ℝ) ≤ X := by unfold X; linarith only [hM_r,hε]
  have hεinv_X : ε⁻¹ ≤ X := by unfold X; linarith only [hn,hM_r]
  have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_X, hX_ge1]
    have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (pair_logb_two_le_self (by linarith only [hX_ge1]))
    linarith only [prm.hJ_lt, h1]
  have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_X, hX_ge1]
    have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
      linarith only [prm.hJ_lt, h1]
    calc (2 : ℝ) ^ (8 * prm.J)
        = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
          rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

  let Y := coeff sk * X^(sk.polyDeg+68)
  have hXY : X ≤ Y := by
    have hx : X ≤ X^(sk.polyDeg+68) := by
      simpa using pow_le_pow_right₀ hX_ge1 (show 1 ≤ sk.polyDeg+68 by omega)
    exact hx.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hcoeff]))
  have hy := hX_ge1.trans hXY
  have hnY := hn_X.trans hXY
  have hM₀Y : (M₀ : ℝ) ≤ Y := (Nat.cast_le.mpr hM₀_le_M).trans (hM_X.trans hXY)
  rw [pow_mul, mul_assoc 200, ← mul_pow]
  let m_max := 2 * M₀
  let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
  let T := 16 * prm.J / prm.ν
  let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
  let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
    pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
  let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
  let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
  let D := pairPulseD prm.a m_max t_min 1
  let r := e4Trotter D α_pulse
  let p := e4SynthBits r m_max α_pulse
  let E := pauliStartStrengthExp ((2 ^ prm.hExp)^2) m_max prm.aExp
  let Lg := 9 * pairN prm.a * (2 ^ prm.hExp)^3
  let V := pauliV prm.a prm.J
  let a' := (2 : ℝ) ^ (-(prm.aExp : ℤ))
  let D' := pairPulseD a' m_max (pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max a') 1
  let r' := e4Trotter D' α_pulse
  let p' := e4SynthBits r' m_max α_pulse
  let K := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
  change (((if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then L * (K * (3*n))
      else V * (2*n) + T * (Lg * detPairGateUnit sk n m_max r' p')) +
      (if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then L * (K * (1+n))
      else V * (2*n+2*n) + T * (Lg * detPairDrawUnit n m_max E p_bits + M₀*p_bits)) +
      (if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then K else 2 ^ prm.aExp) : ℕ) : ℝ) ≤ 200 * Y^4
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [ite_eq_left hsmall,ite_eq_left hsmall,ite_eq_left hsmall]
    have hl : (L : ℝ) ≤ Y := (Nat.cast_le.mpr hL_le_M).trans (hM_X.trans hXY)
    exact direct sk hJ1 ha_pos ha_le8 (ha_inv_le.trans (by linarith only [hεinv_X]))
      hJ_le hX_ge1 hl hnY
  · have heq : r' = r := by
      unfold r' D' a'
      rw [← prm.ha_eq]
    have hep : p' = p := by unfold p'; rw [heq]
    rw [ite_eq_right hsmall,ite_eq_right hsmall,ite_eq_right hsmall,heq,hep]
    have h := parameters sk prm (by unfold M₀; omega) hM₀_le_M hd₀_le_M hX3
      hM_X hεinv_X ha_le8 ha_inv_le hJ_le h2J_poly
    obtain ⟨hv,hc,ht,hr,hg,he,hb,ha,hm⟩ := h
    have hh : T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := by
      refine le_trans ?_ (le_max_right _ _)
      exact Nat.mul_le_mul_left T (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 9 ≤ 18)))
    exact combine sk n m_max M₀ (pauliV prm.a prm.J) r p T (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) E p_bits (2^prm.aExp)
      Y hy hnY hm hM₀Y hv hr hg ht ((Nat.cast_le.mpr hh).trans hc) he hb ha

end WUP.PauliTomography
