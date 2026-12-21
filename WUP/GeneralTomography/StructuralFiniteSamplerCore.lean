import WUP.GeneralTomography.StructuralFreshSampler

noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

/-- Simultaneously price the coherent circuit and the b=0 address wrapper. The
96 constant dominates the 51 in coherentIndexedEffectWord_length_le. -/
theorem finiteSamplerCoherentBounds {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc : ℕ)
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hb_acc : b_acc ≤ c_acc * xExp) (len : ℕ) :
    let q_M : ℕ := Nat.clog 2 M
    let _hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))

    (len : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) →

    ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) →
    ((2 * len + 2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D *
      (108 * (q_M + q_D) + 120 * b_acc + 96) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          L_gate ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by

  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay L_gate hw_idx_le hanc_base
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
  have hPL_le_L : paperLog ((M : ℝ) / ε) ≤ L_gate := by
    apply paperLog_mono (by positivity)
    have h1 : (M : ℝ) / ε ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by
      have hmul : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
      calc (M : ℝ) / ε = (M : ℝ) * 1 / ε := by ring
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) / ε := by gcongr
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by ring
    exact le_max_of_le_right h1
  have hL1 : (1 : ℝ) ≤ L_gate := hPL_ge1.trans hPL_le_L
  -- Elementary bounds on `kExp, xExp, q_M, D, q_D, b_acc` in terms of `paperLog (M / ε)`!
  have hlog2_le : Real.logb 2 ((M : ℝ) / ε) ≤ paperLog ((M : ℝ) / ε) := le_max_right _ _
  have hkExp_le : (kExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (kExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hK_poly
    have h2 : (kExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hxExp_le : (xExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (xExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hX_poly
    have h2 : (xExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hqM_le : (q_M : ℝ) ≤ 2 * paperLog ((M : ℝ) / ε) := by
    by_cases hM1' : M ≤ 1
    · have hMeq : M = 1 := by omega
      have hc1 : Nat.clog 2 1 = 0 := by decide
      have hqM0 : q_M = 0 := by dsimp only [q_M]; rw [hMeq, hc1]
      rw [hqM0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_M := by
        by_contra h0
        have hc0 : q_M = 0 := by omega
        have hle := hqM; rw [hc0, pow_zero] at hle; omega
      have hlt : ((q_M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_M - 1 : ℕ) : ℝ) < (M : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hM_le_Meps : (M : ℝ) ≤ (M : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith only [hM1, hε1]
      have hlogM : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((M : ℝ) / ε) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hM_le_Meps
      linarith only [hlt, hlogM, hlog2_le, hPL_ge1]
  have hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by
    have hm_ceil : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) ≤ 65 * Real.sqrt (K : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * Real.sqrt (K : ℝ))).le
      linarith only [h1, hsqrtK1]
    have hm_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith only [this, hsqrtK1])
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog_two_le_two_mul hm_pos
      linarith only [h1, hm_ceil]
    have hc_le : (c_win : ℝ) ≤ 30 * paperLog ((M : ℝ) / ε) := by
      dsimp only [c_win]; push_cast; linarith only [hxExp_le, hPL_ge1]
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two).ne')
    have hD_2 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
      have := pow_clog_two_le_two_mul hcm_pos
      have hR : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_mul] using hR
    calc (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := hD_2
      _ ≤ 2 * ((30 * paperLog ((M : ℝ) / ε)) * (130 * Real.sqrt (K : ℝ))) := by
            gcongr
      _ = 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by ring
  have hqD_le : (q_D : ℝ) ≤ 40 * paperLog ((M : ℝ) / ε) := by
    by_cases hqD0 : q_D = 0
    · rw [hqD0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_D := by omega
      have hlt : ((q_D - 1 : ℕ) : ℝ) < Real.logb 2 (D : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_D - 1 : ℕ) : ℝ) < (D : ℝ) := by
          rw [Real.rpow_natCast]
          have h1 : 2 ^ (q_D - 1) < 2 ^ q_D := Nat.pow_lt_pow_right (by norm_num) (by omega)
          exact_mod_cast h1
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hlogD : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) :=
        Real.logb_le_logb_of_le one_lt_two hD_pos hD_le
      have h7800 : (7800 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
      have hPL_pow : paperLog ((M : ℝ) / ε) ≤ (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) := by
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hrpow : (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) = Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [hrpow]
        have h2 : (1 / 2 : ℝ) * (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 +
            (Real.log 2 * paperLog ((M : ℝ) / ε)) + 1 ≤ Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          have := Real.sum_le_exp_of_nonneg (x := Real.log 2 * paperLog ((M : ℝ) / ε))
            (by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, div_one, pow_one, zero_add] at this
          push_cast at this
          linarith only [this]
        have hmul1 : (1 / 2 : ℝ) * paperLog ((M : ℝ) / ε) ≤ Real.log 2 * paperLog ((M : ℝ) / ε) := by
          nlinarith only [hln2, hPL_ge1]
        have hsq1 : ((1 / 2 : ℝ) * paperLog ((M : ℝ) / ε)) ^ 2 ≤ (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 := by
          nlinarith only [hmul1, hPL_ge1]
        nlinarith only [h2, hmul1, hsq1, sq_nonneg (paperLog ((M : ℝ) / ε) - 2)]
      have hsqrt_half : Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ ((kExp : ℝ) / 2) := by
        rw [hK_eq]
        have h1 : ((2 ^ kExp : ℕ) : ℝ) = ((2 : ℝ) ^ ((kExp : ℝ) / 2)) ^ 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) kExp,
            ← Real.rpow_natCast ((2 : ℝ) ^ ((kExp : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h1, Real.sqrt_sq (by positivity)]
      have h2_bound' : 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) ≤
          (2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (13 : ℝ) = (2 : ℝ) ^ (13 : ℕ) from Real.rpow_natCast 2 13]
        gcongr
      have hlog_rhs' : Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) ≤
          13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) := by
        calc Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε))
            ≤ Real.logb 2 ((2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε))) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h2_bound'
          _ = 13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) :=
              Real.logb_rpow (by norm_num) (by norm_num)
      linarith only [hlt, hlogD, hlog_rhs', hkExp_le, hPL_ge1]
  have hb_le : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * paperLog ((M : ℝ) / ε) := by
    have h1 : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    have h2 : (c_acc : ℝ) * (xExp : ℝ) ≤ (c_acc : ℝ) * (29 * paperLog ((M : ℝ) / ε)) :=
      mul_le_mul_of_nonneg_left hxExp_le (Nat.cast_nonneg c_acc)
    linarith only [h1, h2]

  have hlen_R : ((2 * len + 2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D *
      (108 * (q_M + q_D) + 120 * b_acc + 96) : ℕ) : ℝ) ≤
      2 * (len : ℝ) + 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
        ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96) := by
    simp [D]
  constructor
  ·
    have h2qM : ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast pow_clog_two_le_two_mul hM
    have hc1 : (1 : ℝ) ≤ ((c_acc + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ c_acc + 1 by omega)
    have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
    have h1520 : (1 : ℝ) ≤ (1520 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
    have hL2_le : L_gate ^ 2 ≤ L_gate ^ (fsk.polyDeg + 3) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hL1_le : L_gate ≤ L_gate ^ (fsk.polyDeg + 3) := by
      calc L_gate = L_gate ^ 1 := (pow_one L_gate).symm
        _ ≤ L_gate ^ (fsk.polyDeg + 3) := pow_le_pow_right₀ hL1 (by omega)
    have hbase_ge_MS : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤
        (K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      le_add_of_nonneg_left (by positivity)
    have hbase_ge_1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrtK1 hM1) hS1
    have htable_factor : 108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96 ≤
        4700 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
      have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
      rw [hc_cast]
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    have htable_le : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
          (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96) ≤
        73320000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have hMD : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) ≤
          15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by
        calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ)
            ≤ (2 * (M : ℝ)) * (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
          _ = 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * 1) * paperLog ((M : ℝ) / ε) := by ring
          _ ≤ 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by gcongr
      calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
              (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96)
          ≤ (15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε)) *
              (4700 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
        _ = 73320000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
              (paperLog ((M : ℝ) / ε)) ^ 2 := by ring
        _ ≤ 73320000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hlin_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤
        62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have h1 : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
        have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
        rw [hc_cast]
        nlinarith only [hqM_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
      have hPL_L2 : paperLog ((M : ℝ) / ε) ≤ L_gate ^ 2 := by
        calc paperLog ((M : ℝ) / ε) ≤ L_gate := hPL_le_L
          _ = L_gate ^ 1 := (pow_one L_gate).symm
          _ ≤ L_gate ^ 2 := pow_le_pow_right₀ hL1 (by omega)
      calc 2 * (q_M : ℝ) + 2 * (b_acc : ℝ)
          ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * 1 * paperLog ((M : ℝ) / ε) := by linarith only [h1]
        _ ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hextra_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
          ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h74M : (73320062 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
      have hsum : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96) ≤
          73320062 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
        linarith only [hlin_le, htable_le]
      calc _ ≤ 73320062 * 1 * ((c_acc + 1 : ℕ) : ℝ) * 1 *
                (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by linarith only [hsum]
        _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
              gcongr
    have h2w_le : 2 * (len : ℝ) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h43 : 2 * (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (43 : ℕ) := by norm_num
      calc 2 * (len : ℝ)
          ≤ 2 * ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3)) := by
                gcongr
        _ = (2 * (2 : ℝ) ^ (42 : ℕ)) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by ring
        _ = (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
                rw [h43]
        _ ≤ _ := by gcongr
    have h44 : (2 : ℝ) ^ (43 : ℕ) + (2 : ℝ) ^ (43 : ℕ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num
    calc _
        ≤ 2 * (len : ℝ) + (2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96)) := by
              linarith only [hlen_R]
      _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) +
          (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) :=
            add_le_add h2w_le hextra_le
      _ = _ := by
            have : ∀ t : ℝ, (2 : ℝ) ^ (43 : ℕ) * t + (2 : ℝ) ^ (43 : ℕ) * t = (2 : ℝ) ^ (44 : ℕ) * t :=
              fun t => by rw [← add_mul, h44]
            simpa only [mul_assoc] using this _
  · -- Part 2: Total clean ancillas `≤ 75 * (S + (452 + 2 * c_acc) * paperLog (M / ε))`
    have hex_f : effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + (q_M + q_D) + 6 :=
      effExtraWidth_formula (q_M + q_D) b_acc
    have hsplit : ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) =
        ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) + (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 := by
      rw [hex_f]; push_cast; ring
    rw [hsplit]
    have htail : (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 ≤
        75 * ((2 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    linarith only [hanc_base, htail]

def transportFiniteSampler {n M a S k_q j l N_idx w_anc q_D q_M K₁ : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hK : K₁ = peelingK M k_q j l)
    (hqM_eq : q_M = Nat.clog 2 M)
    (hqM_le : M ≤ 2 ^ q_M)
    (w_idx : List (CliffordTGate N_idx))
    (w_at : Fin M → List (CliffordTGate N_idx))
    (hw_at_len : ∀ i, (w_at i).length ≤ w_idx.length + 12 * q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K₁ → QubitVec n) ≃ QubitVec N_idx)
    (addrEmb : Fin q_M ↪ Fin N_idx)
    (yEmb : Fin q_D ↪ Fin N_idx)
    (hyEmb : ∀ av y xs r, e_s ((av, y), xs) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (z : Fin (2 ^ q_D) → ℝ)
    (hD_ge : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) ≤ 2 ^ q_D)
    (htv : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      tvDist ((samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁))
        ((samplerPOVM (idealPhaseUnitary (K := K₁) (O i)
            (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) (1 + peelingAExp M l) (2 ^ q_D)
            (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega) hD_ge)).measure
          (ρ ⊗ᴹ^ K₁)) ≤ 1 / (2 * (peelingX M l : ℝ)))
    (hcpl : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin (2 ^ q_D) × (Fin K₁ → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (K₁ : ℝ)) <
          |z p.1 - copyAvgEig K₁ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ))
    (heff : ∀ (i : Fin M) (b_acc : ℕ) (acc : Fin (2 ^ q_D) → ℕ) (_hacc : ∀ y, acc y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let w_eff := compiledEffectWord (b_acc := b_acc) yEmb (w_at i) acc flipOnReject
      let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
      let E_mat := (compiledEffect (M := 1) (b := b_acc)
        (fun _ => reindexMat e_s (evalCliffordTWord (w_at i)))
        (fun _ => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))
        (fun _ => acc) 0).mat
      w_eff.length ≤ 2 * (w_at i).length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
      effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
      IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0)
    (hgate : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3))
    (haux : (w_anc : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)))
    (hcoh : ∀ (b_acc c_acc : ℕ) (_hb : b_acc ≤ c_acc * peelingAExp M l)
        (acc : Fin M → Fin (2 ^ q_D) → ℕ) (_hacc : ∀ i y, acc i y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx
        (padAccTable M hqM_le acc) flipOnReject
      let U_coh := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)
        (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag M hqM_le
        (fun i => if flipOnReject then
            (compiledEffect (b := b_acc) (fun k => reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat
          else 1 - (compiledEffect (b := b_acc) (fun k => reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat)
        (if flipOnReject then 0 else 1)
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) ∧
      ((w_anc + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) ∧
      IsBlockEncoding U_coh E_target 1 0) 
    (halign : ∃ e, CohWireAligned (q_M := q_M) e_s e)
    (hperm : ∀ av : QubitVec q_M, ∃ σ : QubitVec w_anc ≃ QubitVec w_anc,
      ∀ w y x, xorPatternEquiv addrEmb av (e_s ((w,y),x)) = e_s ((σ w,y),x))
    (hzero : ∀ x r, e_s ((0,0),x) (addrEmb r) = 0)
    (hat : ∀ i, w_at i =
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x)
    (hcost : ((2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D *
      (108 * (q_M + q_D) + 96) : ℕ) : ℝ) ≤
    (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3)) :
    {s : FreshLevelSampler (ε := ε) fsk C O k_q j l //
      HEq s.base.w_idx w_idx ∧ ∀ i, HEq (s.base.w_at i) (w_at i)} := by
  subst hK
  exact ⟨
    { base :=
        { N_idx := N_idx
          w_anc := w_anc
          q_D := q_D
          q_M := q_M
          hqM_eq := hqM_eq
          w_idx := w_idx
          w_at := w_at
          hw_at_len := hw_at_len
          e_s := e_s
          yEmb := yEmb
          hyEmb := hyEmb
          V_real := fun i => reindexMat e_s (evalCliffordTWord (w_at i))
          hV_eq := fun _ => rfl
          hV_u := fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
          z := z
          htv_ideal := fun ρ i => ⟨hD_ge, htv ρ i⟩
          hcouple := hcpl
          heffect := heff
          hgate_actual := hgate
          haux_actual := haux }
      addrEmb := addrEmb
      hqM_le := hqM_le
      hcoh_effect := hcoh
      e_coh_wire := halign.choose
      hAlign := halign.choose_spec
      hAddrPerm := hperm
      hAddrZero := hzero
      w_at_eq := hat
      hgate_coh := hcost }, HEq.rfl, fun _ => HEq.rfl⟩

end WUP.GeneralTomography.SynthesisWork
end
