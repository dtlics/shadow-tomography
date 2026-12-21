import WUP.GeneralTomography.StructuralSynthesisWork

/-! Gate, ancilla and compilation work for the finite indexed sampler. -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000


private lemma paperLog_le_two_mul {B : ℝ} (hB : 2 ≤ B) :
    paperLog B ≤ 2 * B := by
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogB : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

private lemma pow_clog2_le_two_mul (m : ℕ) (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ']
    omega

private lemma clog2_le_paperLog {m k : ℕ} {B : ℝ} (_hB : 2 ≤ B) (hm : (m : ℝ) ≤ B ^ k) :
    (Nat.clog 2 m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * paperLog B := by
  have hLB : 1 ≤ paperLog B := paperLog_ge_one B
  by_cases hm1 : m ≤ 1
  · have hc0 : Nat.clog 2 m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl <;> norm_num
    rw [hc0]; push_cast; positivity
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < (m : ℝ) := by
      have hnat := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
      rw [Nat.pred_eq_sub_one] at hnat
      exact_mod_cast hnat
    have hle_pow : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ B ^ k := by
      simpa using hlt.le.trans hm
    have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) hle_pow
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hsub] at hlog
    have hlb : Real.logb 2 B ≤ paperLog B := logb_two_le_paperLog B
    have hk_le : (k : ℝ) * Real.logb 2 B ≤ (k : ℝ) * paperLog B :=
      mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg k)
    push_cast; linarith

private lemma exp_le_paperLog_of_pow_le {e k : ℕ} {B : ℝ} (_hB : 2 ≤ B)
    (he : ((2 ^ e : ℕ) : ℝ) ≤ B ^ k) :
    (e : ℝ) ≤ (k : ℝ) * paperLog B := by
  have he' : (2 : ℝ) ^ e ≤ B ^ k := by simpa using he
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) he'
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (Nat.cast_nonneg k))

private lemma h7QLen_le_add_two (m : ℕ) : h7QLen m ≤ m + 2 := by
  unfold h7QLen
  by_contra hgt
  have h3 : 2 ^ (m + 2) ≤ 2 ^ (Nat.clog 2 (m + 2) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 2)
  rw [Nat.pred_eq_sub_one] at h4
  have h5 := Nat.lt_two_pow_self (n := m + 2)
  omega

private lemma counterBits_le_add_two (m : ℕ) : counterBits m ≤ m + 2 := by
  unfold counterBits
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · by_contra hgt
    have h3 : 2 ^ (m + 1) ≤ 2 ^ (Nat.clog 2 (m + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 1)
    rw [Nat.pred_eq_sub_one] at h4
    have h5 := Nat.lt_two_pow_self (n := m + 1)
    omega

/-- **Asymptotic Gate & Ancilla Bounds directly on the Realized Shared Word `finiteIndexedSampler`:**
    Bounds ACTUAL `w_idx.length ≤ 2^42 * max 1 fsk.constC * 1520^d * (K n + √K M S) * L_gate^(d+3)`
    and ACTUAL `h1IdxAnc + q_M ≤ 75 * (S + 450 * paperLog (M / ε))` (NO abstract cost proxies!). -/
theorem finiteRateCore {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (heq : fsk = unconditionalFiniteSynthSpec) (kExp xExp : ℕ) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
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
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := finiteIndexedSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B := max 2 ((M:ℝ) * ((n+1:ℕ):ℝ) * S / ε)
    ((M:ℝ) ≤ B ∧ (S:ℝ) ≤ B ∧ (J:ℝ) ≤ B^29 ∧ (D:ℝ) ≤ B^45 ∧ (r_g:ℝ) ≤ B^17 ∧
      (m_tay:ℝ) ≤ 159 * L_gate ∧ (p_g:ℝ) ≤ 95 * L_gate ∧
      (c_win:ℝ) ≤ 30 * L_gate ∧ (q_D:ℝ) ≤ 45 * L_gate) ∧
    (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) ∧
    ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate B
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hx1 C O hO_norm hO_zb
  have hK_eq : K = 2 ^ kExp := hmain.1
  have hw_len_nat : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by
    subst fsk
    exact finiteIndexedSampler_length_le p_g q_M hqM m_win c_win r_g C (le_max_left _ _) O hO_zb
  have hanc_eq : h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * h7QLen m_tay + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 :=
    hmain.2.2.2.2.1
  clear hmain
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  -- Key relation between `J = 2^(kExp/2)`, `2^q_b`, and `√K`
  have hJ_le_sqrtK : (J : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have hsq : J * J ≤ K := by
      dsimp only [J, K, q_J, q_b]
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (J : ℝ) ^ 2 ≤ (K : ℝ) := by rw [sq]; exact_mod_cast hsq
    calc (J : ℝ) = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq hJ_posR.le).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsqR
  have hsqrtK_le_twoJ : Real.sqrt (K : ℝ) ≤ 2 * (J : ℝ) := by
    have hsq : K ≤ 4 * (J * J) := by
      dsimp only [J, K, q_J, q_b]
      have h4 : 4 = 2 ^ 2 := by norm_num
      rw [h4, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (K : ℝ) ≤ (2 * (J : ℝ)) ^ 2 := by
      have : (4 : ℝ) * ((J : ℝ) * (J : ℝ)) = (2 * (J : ℝ)) ^ 2 := by ring
      rw [← this]; exact_mod_cast hsq
    exact (Real.sqrt_le_sqrt hsqR).trans (by rw [Real.sqrt_sq (by positivity)])
  have hsqrtK_div_J : Real.sqrt (K : ℝ) / (J : ℝ) ≤ 2 :=
    (div_le_iff₀ hJ_posR).mpr hsqrtK_le_twoJ
  -- Bound parameters uniformly for any base `B ≥ 2` dominating `M / ε`!
  have hparams_of_base : ∀ (B : ℝ), 2 ≤ B → (M : ℝ) / ε ≤ B →
      let L : ℝ := paperLog B
      (q_M : ℝ) ≤ 2 * L ∧ (q_b : ℝ) ≤ 29 * L ∧ (c_win : ℝ) ≤ 30 * L ∧
      (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) ∧
      (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) ∧ (D : ℝ) ≤ B ^ (45 : ℕ) ∧
      (q_D : ℝ) ≤ 45 * L ∧ (r_g : ℝ) ≤ 31201 * L ∧ (r_g : ℝ) ≤ B ^ (17 : ℕ) ∧
      (m_tay : ℝ) ≤ 159 * L ∧ (h7QLen m_tay : ℝ) ≤ 161 * L ∧
      (counterBits m_tay : ℝ) ≤ 161 * L ∧
      ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
    intro B hB hMepsB L
    have hL1 : 1 ≤ L := paperLog_ge_one B
    have hL2B : L ≤ 2 * B := paperLog_le_two_mul hB
    have hM_le_B : (M : ℝ) ≤ B := by
      have h1 : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)
      exact h1.trans hMepsB
    have hK_le_B29 : (K : ℝ) ≤ B ^ (29 : ℕ) := by
      rw [hK_eq]
      exact hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
      dsimp only [X]
      exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hsqrtK_le_B29 : Real.sqrt (K : ℝ) ≤ B ^ (29 : ℕ) := by
      have h1 : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
        have hsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hK1
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      exact h1.trans hK_le_B29
    have hqM_le : (q_M : ℝ) ≤ 2 * L := by
      simpa using clog2_le_paperLog (k := 1) hB (by simpa using hM_le_B)
    have hk_le : (kExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hqb_le : (q_b : ℝ) ≤ 29 * L :=
      (Nat.cast_le.mpr (Nat.sub_le kExp (kExp / 2))).trans hk_le
    have hx_le : (xExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hc_le : (c_win : ℝ) ≤ 30 * L := by
      dsimp only [c_win]; push_cast; linarith
    have hm_ceil_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
      have : (1 : ℝ) ≤ 64 * Real.sqrt (K : ℝ) := by linarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (64 * Real.sqrt (K : ℝ))
        rw [h0, Nat.cast_zero] at this; linarith)
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul _ hm_ceil_pos
      have h2 : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) < 64 * Real.sqrt (K : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.mul_pos (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two)
    have hD_le1 : (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
        have hnat := pow_clog2_le_two_mul (c_win * m_win) hcm_pos
        simpa [D, q_D, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      have h2 : (c_win : ℝ) * (m_win : ℝ) ≤ (30 * L) * (130 * Real.sqrt (K : ℝ)) :=
        mul_le_mul hc_le hm_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hcm_le_B44 : ((c_win * m_win : ℕ) : ℝ) ≤ B ^ (44 : ℕ) := by
      push_cast
      have hcB : (c_win : ℝ) ≤ B ^ (7 : ℕ) := by
        have h60 : (60 : ℝ) ≤ B ^ (6 : ℕ) :=
          (by norm_num : (60 : ℝ) ≤ 2 ^ (6 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 6)
        have : (c_win : ℝ) ≤ 60 * B := by linarith
        calc (c_win : ℝ) ≤ 60 * B := this
          _ ≤ B ^ (6 : ℕ) * B := mul_le_mul_of_nonneg_right h60 (by linarith)
          _ = B ^ (7 : ℕ) := by ring
      have hmB : (m_win : ℝ) ≤ B ^ (37 : ℕ) := by
        have h130 : (130 : ℝ) ≤ B ^ (8 : ℕ) :=
          (by norm_num : (130 : ℝ) ≤ 2 ^ (8 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 8)
        calc (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := hm_le
          _ ≤ B ^ (8 : ℕ) * B ^ (29 : ℕ) := mul_le_mul h130 hsqrtK_le_B29 (by positivity) (by positivity)
          _ = B ^ (37 : ℕ) := by ring
      calc (c_win : ℝ) * (m_win : ℝ) ≤ B ^ (7 : ℕ) * B ^ (37 : ℕ) :=
            mul_le_mul hcB hmB (Nat.cast_nonneg _) (by positivity)
        _ = B ^ (44 : ℕ) := by ring
    have hD_le_B45 : (D : ℝ) ≤ B ^ (45 : ℕ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul (c_win * m_win) hcm_pos
      calc (D : ℝ) ≤ 2 * B ^ (44 : ℕ) := by linarith [hcm_le_B44]
        _ ≤ B * B ^ (44 : ℕ) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = B ^ (45 : ℕ) := by ring
    have hqD_le : (q_D : ℝ) ≤ 45 * L := by
      simpa using clog2_le_paperLog (k := 44) hB hcm_le_B44
    have hrg_le : (r_g : ℝ) ≤ 31201 * L := by
      have hdiv : 2 * ((D : ℝ) / (J : ℝ)) ≤ 31200 * L := by
        have h1 : (D : ℝ) / (J : ℝ) ≤ (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) :=
          div_le_div_of_nonneg_right hD_le1 hJ_posR.le
        have h2 : (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) = 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) := by ring
        rw [h2] at h1
        have h3 : 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) ≤ 7800 * L * 2 :=
          mul_le_mul_of_nonneg_left hsqrtK_div_J (by positivity)
        linarith
      have hceil : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ 31201 * L := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * ((D : ℝ) / (J : ℝ)))
        linarith
      dsimp only [r_g]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hceil
    have hrg_le_B17 : (r_g : ℝ) ≤ B ^ (17 : ℕ) := by
      have h62 : (62402 : ℝ) ≤ B ^ (16 : ℕ) :=
        (by norm_num : (62402 : ℝ) ≤ 2 ^ (16 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 16)
      calc (r_g : ℝ) ≤ 31201 * (2 * B) := hrg_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 62402 * B := by ring
        _ ≤ B ^ (16 : ℕ) * B := mul_le_mul_of_nonneg_right h62 (by linarith)
        _ = B ^ (17 : ℕ) := by ring
    have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := hJ_le_sqrtK.trans hsqrtK_le_B29
    have harg_mtay : 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) ≤ B ^ (79 : ℕ) := by
      have h16 : (16 : ℝ) ≤ B ^ (4 : ℕ) :=
        (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 4)
      calc 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)
          ≤ B ^ (4 : ℕ) * B ^ (29 : ℕ) * B ^ (17 : ℕ) * B ^ (29 : ℕ) :=
            mul_le_mul (mul_le_mul (mul_le_mul h16 hJ_le_B29 (by positivity) (by positivity))
              hrg_le_B17 (by positivity) (by positivity)) hX_le_B29 (by positivity) (by positivity)
        _ = B ^ (79 : ℕ) := by ring
    have hmtay_le : (m_tay : ℝ) ≤ 159 * L := by
      have hlog : Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ 79 * L := by
        have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) harg_mtay
        rw [Real.logb_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
      have hpos : 0 ≤ 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        have hr1 : (1 : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ r_g)
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.pow_pos Nat.zero_lt_two : 0 < X)
        have hge1 : (1 : ℝ) ≤ 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by
          have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hJ1 hr1) hX1
          linarith
        have hln := Real.logb_nonneg one_lt_two hge1
        linarith
      have hceil := Nat.ceil_lt_add_one hpos
      dsimp only [m_tay]; linarith
    have hqlen_le : (h7QLen m_tay : ℝ) ≤ 161 * L := by
      have h1R : (h7QLen m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast h7QLen_le_add_two m_tay
      linarith
    have hcb_le : (counterBits m_tay : ℝ) ≤ 161 * L := by
      have h1R : (counterBits m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast counterBits_le_add_two m_tay
      linarith
    have h2qlen_le : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 2 * ((m_tay : ℝ) + 2) := by
        exact_mod_cast h7QLen_pow_le m_tay
      linarith
    exact ⟨hqM_le, hqb_le, hc_le, hm_le, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
      hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩
  -- Part 2: ACTUAL ancilla bound using base `B₀ = M / ε`!
  have hanc_bd : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
    obtain ⟨hqM0, hqb0, _, _, _, _, hqD0, _, _, _, hqlen0, hcb0, _⟩ :=
      hparams_of_base ((M : ℝ) / ε) hMeps2 le_rfl
    have haR : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
    have hL0 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hancR : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) =
        8 * (h7QLen m_tay : ℝ) + 4 * (counterBits m_tay : ℝ) + 4 * (a : ℝ) +
        5 * (q_M : ℝ) + 4 * (q_b : ℝ) + 8 * (q_D : ℝ) + 39 := by
      exact_mod_cast hanc_eq
    rw [hancR]; linarith only [hqM0, hqb0, hqD0, hqlen0, hcb0, haR, hL0]
  -- Part 1: ACTUAL Clifford+T gate bound on `w_idx.length` using base `B = max 2 (M*(n+1)*S/ε)`!
  have hB2 : 2 ≤ B := le_max_left _ _
  have hMeps_le_B : (M : ℝ) / ε ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  obtain ⟨hqM_le, hqb_le, hc_le, _, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
    hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩ := hparams_of_base B hB2 hMeps_le_B
  have hL1 : 1 ≤ L_gate := paperLog_ge_one B
  have hL2B : L_gate ≤ 2 * B := paperLog_le_two_mul hB2
  have hM_le_B : (M : ℝ) ≤ B :=
    ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)).trans hMeps_le_B
  have hS_le_B : (S : ℝ) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hmn : (1 : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hn1
    have h1 : (S : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hmn
    exact ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg S) hε1)).trans
      (div_le_div_of_nonneg_right h1 hε0.le)
  have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := by
    have h1 : (J : ℝ) ≤ (K : ℝ) := by
      have : J ≤ K := Nat.le_mul_of_pos_right J (Nat.pow_pos Nat.zero_lt_two)
      exact_mod_cast this
    rw [hK_eq] at h1
    exact h1.trans (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29))
  have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
    dsimp only [X]; exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29)
  have hpg_le : (p_g : ℝ) ≤ 95 * L_gate := by
    have hqD_B8 : (q_D : ℝ) ≤ B ^ (8 : ℕ) := by
      have h90 : (90 : ℝ) ≤ B ^ (7 : ℕ) :=
        (by norm_num : (90 : ℝ) ≤ 2 ^ (7 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 7)
      calc (q_D : ℝ) ≤ 45 * (2 * B) := hqD_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 90 * B := by ring
        _ ≤ B ^ (7 : ℕ) * B := mul_le_mul_of_nonneg_right h90 (by linarith only [hB2])
        _ = B ^ (8 : ℕ) := by ring
    have hmtay_B10 : (m_tay : ℝ) ≤ B ^ (10 : ℕ) := by
      have h318 : (318 : ℝ) ≤ B ^ (9 : ℕ) :=
        (by norm_num : (318 : ℝ) ≤ 2 ^ (9 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 9)
      calc (m_tay : ℝ) ≤ 159 * (2 * B) := hmtay_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 318 * B := by ring
        _ ≤ B ^ (9 : ℕ) * B := mul_le_mul_of_nonneg_right h318 (by linarith only [hB2])
        _ = B ^ (10 : ℕ) := by ring
    have harg_pg : 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) ≤ B ^ (94 : ℕ) := by
      have hqD2 : (q_D : ℝ) ^ 2 ≤ B ^ (45 : ℕ) := by
        calc (q_D : ℝ) ^ 2 ≤ (B ^ (8 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_B8 2
          _ = B ^ (16 : ℕ) := by ring
          _ ≤ B ^ (45 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by omega)
      have hqDD : ((q_D ^ 2 + D : ℕ) : ℝ) ≤ B ^ (46 : ℕ) := by
        push_cast
        have hsum : (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := by linarith only [hqD2, hD_le_B45]
        calc (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := hsum
          _ ≤ B * B ^ (45 : ℕ) := mul_le_mul_of_nonneg_right hB2 (by positivity)
          _ = B ^ (46 : ℕ) := by ring
      have hMS : (M : ℝ) * (S : ℝ) ≤ B ^ (2 : ℕ) := by
        calc (M : ℝ) * (S : ℝ) ≤ B * B := mul_le_mul hM_le_B hS_le_B (by positivity) (by positivity)
          _ = B ^ (2 : ℕ) := by ring
      have hinner : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2) ≤ B ^ (14 : ℕ) := by
        have h1 : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) ≤ B ^ (12 : ℕ) := by
          calc _ ≤ B ^ (10 : ℕ) * B ^ (2 : ℕ) := mul_le_mul hmtay_B10 hMS (by positivity) (by positivity)
            _ = B ^ (12 : ℕ) := by ring
        have h2 : 4 * ((m_tay : ℝ) + 2) ≤ 3 * B ^ (12 : ℕ) := by
          have hB1 : (1 : ℝ) ≤ B := by linarith only [hB2]
          have hB10 : (2 : ℝ) ≤ B ^ (10 : ℕ) := hB2.trans (le_self_pow₀ hB1 (by decide))
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          have h8 : 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := by linarith only [hmtay_B10, hB10]
          have hB12_nn : (0 : ℝ) ≤ B ^ (12 : ℕ) := by positivity
          calc 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := h8
            _ = 2 * 4 * B ^ (10 : ℕ) := by ring
            _ ≤ 2 * B ^ (2 : ℕ) * B ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_4 (by norm_num)) (by positivity)
            _ = 2 * B ^ (12 : ℕ) := by ring
            _ ≤ 3 * B ^ (12 : ℕ) := by linarith only [hB12_nn]
        have h4le : (4 : ℝ) * B ^ (12 : ℕ) ≤ B ^ (14 : ℕ) := by
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          calc 4 * B ^ (12 : ℕ) ≤ B ^ (2 : ℕ) * B ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hB2_4 (by positivity)
            _ = B ^ (14 : ℕ) := by ring
        linarith only [h1, h2, h4le]
      have hmid : 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          3 * B ^ (60 : ℕ) := by
        have hJr : (J : ℝ) * (r_g : ℝ) ≤ B ^ (46 : ℕ) := by
          calc _ ≤ B ^ (29 : ℕ) * B ^ (17 : ℕ) := mul_le_mul hJ_le_B29 hrg_le_B17 (by positivity) (by positivity)
            _ = B ^ (46 : ℕ) := by ring
        have hprod : (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤ B ^ (60 : ℕ) := by
          calc _ ≤ B ^ (46 : ℕ) * B ^ (14 : ℕ) := mul_le_mul hJr hinner (by positivity) (by positivity)
            _ = B ^ (60 : ℕ) := by ring
        linarith only [hprod]
      have hsum_le : ((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          B ^ (63 : ℕ) := by
        have h46_60 : B ^ (46 : ℕ) ≤ B ^ (60 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by decide)
        have h4_B3 : (4 : ℝ) ≤ B ^ (3 : ℕ) :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 3)
        calc _ ≤ 4 * B ^ (60 : ℕ) := by linarith only [hqDD, h46_60, hmid]
          _ ≤ B ^ (3 : ℕ) * B ^ (60 : ℕ) := mul_le_mul_of_nonneg_right h4_B3 (by positivity)
          _ = B ^ (63 : ℕ) := by ring
      have h4_B2 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
      calc 4 * (X : ℝ) * _ ≤ B ^ (2 : ℕ) * B ^ (29 : ℕ) * B ^ (63 : ℕ) :=
            mul_le_mul (mul_le_mul h4_B2 hX_le_B29 (by positivity) (by positivity))
              hsum_le (by positivity) (by positivity)
        _ = B ^ (94 : ℕ) := by ring
    have hlog : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 94 * L_gate := by
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hpos : 0 < 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) := by
        push_cast; positivity
      have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two hpos harg_pg
      rw [Real.logb_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
    have hceil : (⌈Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊ : ℝ) ≤
        95 * L_gate := by
      by_cases hneg : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hneg]; push_cast; linarith only [hL1]
      · have hlt := Nat.ceil_lt_add_one (le_of_not_ge hneg); linarith only [hlt, hlog, hL1]
    dsimp only [p_g]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hL1]) hceil
  -- Bound `fsk.gateCount 2 p_g` and `ctrl2LocalGateCount fsk p_g` by `G_syn`!
  refine ⟨⟨hM_le_B,hS_le_B,hJ_le_B29,hD_le_B45,hrg_le_B17,hmtay_le,hpg_le,hc_le,hqD_le⟩, ?_, hanc_bd⟩
  set C_syn : ℝ := max 1 fsk.constC
  set G_syn : ℝ := C_syn * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg
  have hCsyn1 : 1 ≤ C_syn := le_max_left _ _
  have hGsyn1 : 1 ≤ G_syn := by
    dsimp only [G_syn]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCsyn1 (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ hL1)
  have hgc_le : ∀ q : ℕ, q ≤ 4 → (fsk.gateCount q p_g : ℝ) ≤ G_syn := fun q hq => by
    have h1 := fsk.gateCount_poly q p_g (le_max_left 1 _)
    have h2q : ((2 : ℝ) ^ q) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num) hq).trans (by norm_num)
    have hpow : (((2 : ℝ) ^ q) ^ fsk.polyDeg) * (p_g : ℝ) ^ fsk.polyDeg ≤
        (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by
      have ha : ((2 : ℝ) ^ q) ^ fsk.polyDeg ≤ (16 : ℝ) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (by positivity) h2q _
      have hb : (p_g : ℝ) ^ fsk.polyDeg ≤ (95 * L_gate) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hpg_le _
      calc _ ≤ (16 : ℝ) ^ fsk.polyDeg * (95 * L_gate) ^ fsk.polyDeg :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (16 * 95 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by rw [mul_pow, mul_pow]; ring
        _ = (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by norm_num
    calc (fsk.gateCount q p_g : ℝ)
        ≤ fsk.constC * ((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg := h1
      _ = fsk.constC * (((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg) := by ring
      _ ≤ C_syn * ((1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg) :=
          mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)
      _ = G_syn := by ring
  have hgc2 : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn := hgc_le 2 (by omega)
  have hgc4 : (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn := by
    unfold ctrl2LocalGateCount
    rw [Nat.cast_max]
    exact max_le (hgc_le 3 (by omega)) (hgc_le 4 (by omega))
  -- Bound the pieces of `hw_len_nat` in ℝ (explicit monotonicity, zero `nlinarith`!)
  have hMS1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
  have hL2_ge1 : (1 : ℝ) ≤ L_gate ^ 2 := one_le_pow₀ hL1
  have hL_le_L2 : L_gate ≤ L_gate ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hL1
  have hL2_le_L3 : L_gate ^ 2 ≤ L_gate ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL1
  have hS_le_MS : (S : ℝ) ≤ (M : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hM1
  have ha_le_S : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
  have hL_MS : L_gate ≤ L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hSL : (S : ℝ) ≤ L_gate * ((M : ℝ) * (S : ℝ)) :=
    hS_le_MS.trans (le_mul_of_one_le_left (by positivity) hL1)
  have hGL_MS : L_gate ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hGL2_MS : L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ^ 2 ≤ G_syn * L_gate ^ 2 := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hidxAnc_le : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : idxAncWidth q_M q_b q_D a = a + q_M + q_b + 2 * q_D + 6 := by
      have := ccAncWidth_formula q_b q_D (a + q_M + 1); unfold idxAncWidth; omega
    have h1R : (idxAncWidth q_M q_b q_D a : ℝ) = (a : ℝ) + (q_M : ℝ) + (q_b : ℝ) + 2 * (q_D : ℝ) + 6 := by
      rw [h1]; push_cast; ring
    rw [h1R]; linarith only [ha_le_S, hSL, hqM_le, hqb_le, hqD_le, hL1, hL_MS]
  have hcoreAnc_le : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
      1237 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) =
        4 * (h7QLen m_tay : ℝ) + 2 * (counterBits m_tay : ℝ) + 2 * (idxAncWidth q_M q_b q_D a : ℝ) + 7 := by
      unfold h7CoreAncCount h6WorkQubits; push_cast; ring
    rw [h1]; linarith only [hqlen_le, hcb_le, hidxAnc_le, hL1, hL_MS]
  have hGcc_le : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
      34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤
      4726 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
    have hsub : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ ((2 ^ q_b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ q_b) 1
    have h1 : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) : ℕ) : ℝ) ≤
        229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast
      have ht1 : (S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate * (S : ℝ) := by
        have h1' : (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate :=
          hgc4.trans (le_mul_of_one_le_right (by positivity) hL1)
        calc (S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ)
            ≤ (S : ℝ) * (G_syn * L_gate) := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg S)
          _ = G_syn * L_gate * (S : ℝ) := by ring
      have ht2 : 108 * (q_M : ℝ) + 12 ≤ 228 * G_syn * L_gate * (S : ℝ) := by
        have hGL : L_gate ≤ G_syn * L_gate * (S : ℝ) :=
          (le_mul_of_one_le_left (by positivity) hGsyn1).trans (le_mul_of_one_le_right (by positivity) hS1)
        linarith only [hqM_le, hL1, hGL]
      calc (M : ℝ) * ((S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ) + 108 * (q_M : ℝ) + 12)
          ≤ (M : ℝ) * (G_syn * L_gate * (S : ℝ) + 228 * G_syn * L_gate * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (Nat.cast_nonneg M)
        _ = 229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
    have h2 : ((34 * (2 ^ q_b - 1) * n : ℕ) : ℝ) ≤ 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hsub' : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q_b := by push_cast at hsub; exact hsub
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub' (by norm_num)) (Nat.cast_nonneg n)
    have h3 : ((98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤ 4497 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast; linarith only [hqD_le, hqb_le, hL1, hGL_MS]
    push_cast at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
  -- Bound the three top-level summands of `w_idx.length`!
  have hw_len_R : (w_idx.length : ℝ) ≤
      (((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) +
       (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) +
       (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)) := by
    have hcast : (w_idx.length : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr hw_len_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hT1 : ((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) ≤
      2160 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    push_cast
    have hqD2 : (q_D : ℝ) ^ 2 ≤ 2025 * L_gate ^ 2 := by
      calc (q_D : ℝ) ^ 2 ≤ (45 * L_gate) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_le 2
        _ = 2025 * L_gate ^ 2 := by ring
    have ha : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) ≤ 2025 * G_syn * L_gate ^ 2 := by
      calc _ ≤ (2025 * L_gate ^ 2) * G_syn := mul_le_mul hqD2 hgc2 (Nat.cast_nonneg _) (by positivity)
        _ = 2025 * G_syn * L_gate ^ 2 := by ring
    have hb : 3 * (q_D : ℝ) ≤ 135 * L_gate := by linarith only [hqD_le]
    have hsum : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) + 3 * (q_D : ℝ) ≤ 2160 * G_syn * L_gate ^ 3 := by
      have hL23 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 3 := mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity)
      have hL13 : L_gate ≤ G_syn * L_gate ^ 3 :=
        (hL_le_L2.trans hL2_le_L3).trans (le_mul_of_one_le_left (by positivity) hGsyn1)
      linarith only [ha, hb, hL23, hL13]
    have hmul : 1 ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by
      have := one_le_mul_of_one_le_of_one_le hsqrtK_ge1 hMS1; linarith only [this]
    exact hsum.trans (le_mul_of_one_le_right (by positivity) hmul)
  have hT3 : (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12) ≤
      40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12 ≤ 4873 * G_syn * L_gate := by
      have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
        hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
      have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      linarith only [ha, hb, hqD_le, hL1]
    calc (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)
        ≤ (7800 * L_gate * Real.sqrt (K : ℝ)) * (4873 * G_syn * L_gate) :=
          mul_le_mul hD_le1 hf (by positivity) (by positivity)
      _ = 38009400 * G_syn * (L_gate ^ 2 * Real.sqrt (K : ℝ)) := by ring
      _ ≤ 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hB' : Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hMS1
          have := mul_le_mul hL2_le_L3 hB' (Real.sqrt_nonneg _) (by positivity)
          linarith only [this]
      _ ≤ 40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
          have hnn : 0 ≤ G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by positivity
          have hrew : 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) =
              38009400 * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by ring
          linarith only [hrew, hnn]
  have hT2 : (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) ≤
      (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hA : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
        34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
        120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
        31 * (counterBits m_tay : ℝ) + 28 ≤
        43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hidxG : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
        have hGL : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        have h1 : 132 * L_gate * ((M : ℝ) * (S : ℝ)) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
          calc 132 * L_gate * ((M : ℝ) * (S : ℝ))
              = 132 * (L_gate * ((M : ℝ) * (S : ℝ))) := by ring
            _ ≤ 132 * ((G_syn * L_gate) * ((M : ℝ) * (S : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGL (by positivity)) (by norm_num)
            _ = 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
        linarith only [hidxAnc_le, h1]
      linarith only [hGcc_le, hqlen_le, hidxG, hcb_le, hGL_MS, hL1]
    have hB_term : (m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) ≤
        6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      calc (m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28)
          ≤ (159 * L_gate) * (43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) +
              34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul hmtay_le hA (by positivity) (by positivity)
        _ = 6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
              5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by ring
    have hC_term : 2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) ≤
        11206244 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12 ≤ 17401 * G_syn * L_gate := by
        have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
          hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
        have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        linarith only [ha, hb, hqlen_le, hL1]
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12) ≤
          (322 * L_gate) * (17401 * G_syn * L_gate) :=
        mul_le_mul h2qlen_le hf (by positivity) (by positivity)
      have h2 : 2 * ((322 * L_gate) * (17401 * G_syn * L_gate)) = 11206244 * (G_syn * L_gate ^ 2) := by ring
      have h3 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hMS1
      linarith only [h1, h2, h3]
    have hD_term : 54 * (h7QLen m_tay : ℝ) + 8 ≤ 8702 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hL12 : L_gate ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL_le_L2.trans hGL2_MS
      linarith only [hqlen_le, hL1, hL12]
    have hE_term : 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        267224 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hcoreG : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
          1237 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
        have h1 : L_gate * ((M : ℝ) * (S : ℝ)) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right (hL_le_L2.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
        linarith only [hcoreAnc_le, h1]
      have h12 : (1 : ℝ) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL1.trans (hL_le_L2.trans hGL2_MS)
      linarith only [hcoreG, h12]
    have hinner_tot : 3 * ((m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) +
        2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
        54 * (h7QLen m_tay : ℝ) + 8) +
        2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      linarith only [hB_term, hC_term, hD_term, hE_term]
    have hrg_mul := mul_le_mul hrg_le hinner_tot (by positivity) (by positivity)
    have hJ_mul := mul_le_mul_of_nonneg_left hrg_mul hJ_posR.le
    have hJ2qb : (J : ℝ) * ((2 ^ q_b : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast rfl
    have hJ_rhs : (J : ℝ) * ((31201 * L_gate) *
        (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
          16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) ≤
        (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
      have hexp : (J : ℝ) * ((31201 * L_gate) *
          (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
            16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) =
          (31201 * 54577133 : ℝ) * (G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ)))) +
          (31201 * 16218 : ℝ) * (L_gate ^ 2 * ((K : ℝ) * (n : ℝ))) := by
        rw [← hJ2qb]; ring
      rw [hexp]
      have h1 : G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ))) ≤
          G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_le_sqrtK (by positivity)) (by positivity)
      have h2 : L_gate ^ 2 * ((K : ℝ) * (n : ℝ)) ≤ G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hL2_le_L3.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
      have hc1 : (31201 * 54577133 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      have hc2 : (31201 * 16218 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      calc _ ≤ (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)))) +
            (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ))) :=
          add_le_add
            (mul_le_mul hc1 h1 (by positivity) (by positivity))
            (mul_le_mul hc2 h2 (by positivity) (by positivity))
        _ = _ := by ring
    exact hJ_mul.trans hJ_rhs
  have hsum_all : (w_idx.length : ℝ) ≤
      ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000) * G_syn * L_gate ^ 3 *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hpad : (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    linarith only [hw_len_R, hT1, hT2, hT3, hpad]
  have hnum : ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
  have hrew : (2 : ℝ) ^ (42 : ℕ) * G_syn * L_gate ^ 3 *
      ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) =
      (2 : ℝ) ^ (42 : ℕ) * C_syn * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
    dsimp only [G_syn]; rw [pow_add]; ring
  rw [← hrew]
  exact hsum_all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity))
    (by positivity))

theorem lem_finite_indexed_projective_phase_asymptotic {M a n S : ℕ} {ε : ℝ}
    (kExp xExp : ℕ) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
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
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := finiteIndexedSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 unconditionalFiniteSynthSpec.constC * (1520 : ℝ) ^ unconditionalFiniteSynthSpec.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (unconditionalFiniteSynthSpec.polyDeg + 3) ∧
    ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
  exact (finiteRateCore unconditionalFiniteSynthSpec rfl kExp xExp hM haS hS hk1 hx1 hε0 hε1
    hMeps2 hK_poly hX_poly C O hO_norm hO_zb).2

end WUP.GeneralTomography.SynthesisWork
