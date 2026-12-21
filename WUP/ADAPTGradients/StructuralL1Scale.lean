import WUP.ADAPTGradients.StructuralL1Core

/-! Finite scale and inverse-variance amplification budget on the good calibration event. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

lemma trig_prec (m : ℕ) {A : ℝ} (ha : 0 < A) (hm : 8192 * A ≤ (2 : ℝ) ^ m) :
    let S := calibTrigPrec m
    2048 * (S : ℝ) / (2 : ℝ) ^ S ≤ 1 / (128 * A) := by
  intro S
  have h : (S : ℝ) ≤ (2 : ℝ) ^ (m + 19) := by
    change ((2 * m + 24 : ℕ) : ℝ) ≤ _
    push_cast
    clear hm S
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m + 1 + 19 = m + 19 + 1 by omega, pow_succ, Nat.cast_succ]
      linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 8192 * A * S * 32 := by ring
    _ ≤ (2 : ℝ) ^ m * 2 ^ (m + 19) * 32 := by gcongr
    _ = 1 * 2 ^ S := by
      rw [← pow_add, show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, one_mul]
      congr 1
      dsimp [S, calibTrigPrec]
      omega

set_option maxHeartbeats 1000000 in
lemma active_scale {M B w m : ℕ} (inp : GradApproxOracleInput M B w)
    (hv : inp.Valid) (ha : 1 < inp.A) {Δ : ℝ}
    (hd : 0 ≤ Δ) (hd' : Δ ≤ inp.lam)
    (hm : 8192 * inp.A ≤ (2 : ℝ) ^ m) (d : BitWord (m+1))
    (hle : (wordToNat d : ℝ) / (2 : ℝ) ^ m ≤ 1 / 2)
    (hbig : 1 / 4 < inp.A * ((wordToNat d : ℝ) / (2 : ℝ) ^ m))
    (hg : |(wordToNat d : ℝ) / (2 : ℝ) ^ m - Real.arcsin (Δ / inp.lam) / Real.pi| ≤ 1 / (1024 * inp.A)) :
    let r := wordToNat (ramLeastOddAmp m d).val
    let k := 2 * r + 1
    let S := calibTrigPrec m
    let R := (wordToNat (ramApproxCalibRatio m d k S).val : ℝ) / (2 : ℝ) ^ S
    let f := max (inp.tau / 4) (min (2 * inp.upperLam) (inp.upperLam * R))
    let t := Real.arcsin (Δ / inp.lam) / Real.pi
    let x := max 1 (Δ * inp.T / inp.eps)
    0 < Δ ∧ 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) ∧
    (k : ℝ) * x ≤ 12 * inp.beta * inp.L ∧
    |f - inp.lam * calibRatio k t| ≤ inp.tau / 16 ∧
    (Nat.ceil (f / inp.tau) : ℝ) ≤ 6 * inp.beta * x := by
  intro r k S R f t x
  let u := (wordToNat d : ℝ) / (2 : ℝ) ^ m
  have hτ := hv.tau_pos
  have hl := hv.lam_pos
  have he := hv.eps_pos
  have hT := hv.T_pos
  have hβ := hv.beta_ge1
  have hA := lt_trans zero_lt_one ha
  obtain ⟨hlo, hhi, _⟩ := approx_upperLam_bounds inp hv
  obtain ⟨hd1, hd2, j, hj, hk, hs, _⟩ :=
    (calibration_ratio_deriv_bound hτ hl hlo (by linarith) ha hd hd' hg).2 hbig
  have hu : 0 < u := pos_of_mul_pos_right (lt_trans (by norm_num) hbig : 0 < inp.A * u) hA.le
  have hdp : 0 < wordToNat d := by
    by_contra! h
    simp [u, Nat.eq_zero_of_le_zero h] at hu
  have hjr : j = r := by
    rw [show r = Nat.ceil ((1 / (4 * u) - 1) / 2) from (ramLeastOddAmp_val m d).2 hdp]
    apply le_antisymm
    · by_contra! h
      have h' : ((2 * Nat.ceil ((1 / (4 * u) - 1) / 2) + 1 : ℕ) : ℝ) * u < 1 / 4 := hj.2 _ h
      have hh := Nat.le_ceil ((1 / (4 * u) - 1) / 2)
      push_cast at h'
      have ht : 1 / (4 * u) ≤ 2 * (Nat.ceil ((1 / (4 * u) - 1) / 2) : ℝ) + 1 := by linarith
      linarith only [h', (div_le_iff₀ (by positivity)).mp ht]
    · rw [Nat.ceil_le]
      have hh : 1 / (4 * u) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 / 4 ≤ ((2 * j + 1 : ℕ) : ℝ) * u := hj.1
        linarith only [this]
      push_cast at hh
      linarith only [hh]
  subst j
  have hkt : (k : ℝ) * u ≤ 3 / 4 := hk.1
  have hkA : (k : ℝ) < 3 * inp.A := hk.2
  have hR : |R - calibRatio k u| ≤ 1 / (128 * inp.A) :=
    (ramApproxCalibRatio_spec m d k S (by dsimp [S, calibTrigPrec]; omega) hle hj.1 hkt).trans
      (trig_prec m hA hm)
  have herr := approx_stage2_scale_err_le inp hv ha hd hd' hg hbig hj.1 hj.2 hR
  have hx : 1 ≤ x := le_max_left _ _
  refine ⟨by linarith only [hd1, hd2, hτ], (hs t Set.left_mem_uIcc).1, ?_, herr.1, ?_⟩
  · have hkt' : (k : ℝ) * t ≤ 1 := by
      have het : t - u ≤ 1 / (1024 * inp.A) := by
        rw [abs_sub_comm] at hg
        exact (le_abs_self _).trans hg
      have hh := mul_le_mul_of_nonneg_left het (Nat.cast_nonneg (α := ℝ) k)
      have hb : (k : ℝ) * (1 / (1024 * inp.A)) ≤ 3 / 1024 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      linarith only [hkt, hh, hb]
    have ht : 0 ≤ t := div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg hd hl.le)) Real.pi_pos.le
    have hsin : Real.sin (Real.pi * t) = Δ / inp.lam := by
      rw [show Real.pi * t = Real.arcsin (Δ / inp.lam) from mul_div_cancel₀ _ Real.pi_pos.ne',
        Real.sin_arcsin (by linarith [div_nonneg hd hl.le]) ((div_le_one hl).mpr hd')]
    have hdel : (k : ℝ) * Δ ≤ 4 * inp.lam := by
      rw [← div_le_iff₀ hl, mul_div_assoc, ← hsin]
      calc
        _ ≤ (k : ℝ) * (Real.pi * t) := mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)
        _ = Real.pi * (k * t) := by ring
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hkt' Real.pi_pos.le
        _ ≤ 4 := by linarith [Real.pi_lt_four]
    unfold x
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg k), mul_one]
    refine max_le (by linarith only [hkA, (approx_A_le_four_beta_L inp hv ha).2]) ?_
    calc
      _ = (k * Δ) * inp.T / inp.eps := by ring
      _ ≤ (4 * inp.lam) * inp.T / inp.eps := by gcongr
      _ = 4 * inp.L := by unfold GradApproxOracleInput.L; ring
      _ ≤ 12 * inp.beta * inp.L := mul_le_mul_of_nonneg_right (by linarith) hv.L_pos.le
  · linarith only [herr.2, one_le_mul_of_one_le_of_one_le hβ hx]

end
end WUP.ADAPTGradients.L1
