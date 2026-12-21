import WUP.GeneralTomography.SharpFreshH5

/-! # Uniform binary field and simulation precision bounds before abort -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

set_option exponentiation.threshold 1024
def publicPrecision (M q X stageDen : ℕ) :=
  max 1 (Nat.clog 2 (2 ^ 441 * (M*X*q*stageDen)^14))

lemma publicPrecision_spec {M q X : ℕ} (hM : 1 ≤ M) (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    {ξ_stage : ℝ} (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) (stageDen : ℕ) (hden : 1 / ξ_stage = stageDen) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let _t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let V := 64 * Real.sqrt (fp.B : ℝ) * Real.sqrt (C_ab * L_ab) + 8
    let L := 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9
    let P := publicPrecision M q X stageDen
    1 ≤ P ∧ (P : ℝ) ≤ 2048 * L_tot ∧ 4*L ≤ 2 ^ 140 * L_tot ∧
      (M : ℝ) * (4*V) * (4*L) / ξ_shot ≤ (2 : ℝ) ^ P := by
  intro η fp T B_tot N_ab c_μ C_ab L_ab _t_max ξ_shot L_tot V L
  obtain ⟨_, hg1, _, hs1, hB1, _, hg_le, _, hs_le, hB_le, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hΛ1 := freshEngineLambda_ge_one
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hPLX_le_X : paperLog (X : ℝ) ≤ (X : ℝ) := paperLog_le_self_of_ge_one (by linarith only [hX2r])
  set Z : ℝ := (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage
  have hMX_ge2 : 2 ≤ (M : ℝ) * (X : ℝ) := by nlinarith only [hM1r, hX2r]
  have hMXq_ge4 : 4 ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) := by nlinarith only [hMX_ge2, hq2r]
  have hMXq_le_Z : (M : ℝ) * (X : ℝ) * (q : ℝ) ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ hξ0]; nlinarith only [hMXq_ge4, hξ1]
  have hZ_ge4 : 4 ≤ Z := by linarith only [hMXq_ge4, hMXq_le_Z]
  have hLtot_eq : L_tot = paperLog Z := by
    dsimp only [L_tot]; rw [max_eq_right (by linarith only [hZ_ge4])]
  have hLtot_ge2 : 2 ≤ L_tot := by
    rw [hLtot_eq]; unfold paperLog
    have h2 : (2 : ℝ) ≤ Real.logb 2 Z := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hZ_ge4])]; norm_num; linarith only [hZ_ge4]
    exact h2.trans (le_max_right _ _)
  have hXq_ge4 : 4 ≤ (X : ℝ) * (q : ℝ) := by nlinarith only [hX2r, hq2r]
  have hMq_ge2 : 2 ≤ (M : ℝ) * (q : ℝ) := by nlinarith only [hM1r, hq2r]
  have hM_le_Z : (M : ℝ) ≤ Z := by
    have : (M : ℝ) ≤ (M : ℝ) * ((X : ℝ) * (q : ℝ)) := by nlinarith only [hM1r, hXq_ge4]
    linarith only [this, hMXq_le_Z]
  have hX_le_Z : (X : ℝ) ≤ Z := by
    have : (X : ℝ) ≤ (X : ℝ) * ((M : ℝ) * (q : ℝ)) := by nlinarith only [hX2r, hMq_ge2]
    linarith only [this, hMXq_le_Z]
  have hq_le_Z : (q : ℝ) ≤ Z := by
    have : (q : ℝ) ≤ (q : ℝ) * ((M : ℝ) * (X : ℝ)) := by nlinarith only [hq2r, hMX_ge2]
    linarith only [this, hMXq_le_Z]
  have hinvξ_le_Z : 1 / ξ_stage ≤ Z :=
    div_le_div_of_nonneg_right (by linarith only [hMXq_ge4]) hξ0.le
  have hLab_le : L_ab ≤ 32 * L_tot := (freshStage_sim_param_bounds_h5 hM hq2 hX2 hξ0 hξ1).1
  have hCab_le : C_ab ≤ 16 * (WUP.FeedbackInfo.freshEngineLambda + 16) := by
    dsimp only [C_ab, c_μ]
    refine max_le (by linarith only [hΛ1]) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith only [hΛ1])]; linarith only [hΛ1]
  have hBtot_le : (B_tot : ℝ) ≤ (2 : ℝ) ^ (110 : ℕ) * Z ^ 5 := by
    have hΛ60 := freshEngineLambda_add_le_pow60
    have hg1Z : (fp.g : ℝ) + 1 ≤ 16 * Z := by linarith only [hg_le, hPLX_le_X, hX_le_Z, hZ_ge4]
    have hsZ : (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by
      calc (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ) := hs_le
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * Z * Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_le_Z (by positivity))
            (hPLX_le_X.trans hX_le_Z) ((paperLog_ge_one _).trans' zero_le_one) (by positivity)
        _ = (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by ring
    have hBZ : (fp.B : ℝ) ≤ (2 : ℝ) ^ (82 : ℕ) * Z ^ 2 := by
      have hΛ59 : WUP.FeedbackInfo.freshEngineLambda + 1 ≤ (2 : ℝ) ^ (60 : ℕ) := by linarith only [hΛ60]
      calc (fp.B : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 1) * (fp.s : ℝ) := hB_le
        _ ≤ (2 : ℝ) ^ (60 : ℕ) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (82 : ℕ) * Z ^ 2 := by ring
    dsimp only [B_tot]; push_cast
    calc ((fp.g : ℝ) + 1) * (fp.s : ℝ) * (fp.B : ℝ)
        ≤ (16 * Z) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) * ((2 : ℝ) ^ (82 : ℕ) * Z ^ 2) := by gcongr
      _ = (2 : ℝ) ^ (108 : ℕ) * Z ^ 5 := by ring
      _ ≤ (2 : ℝ) ^ (110 : ℕ) * Z ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hΛ60 := freshEngineLambda_add_le_pow60
  have hLtot_le_Z : L_tot ≤ Z := by rw [hLtot_eq]; exact paperLog_le_self_of_ge_one (by linarith only [hZ_ge4])
  have hCL : Real.sqrt (C_ab * L_ab) ≤ 2 ^ 69 * L_tot := by
    have h : C_ab * L_ab ≤ (2 : ℝ) ^ 64 * (32 * L_tot) :=
      mul_le_mul (by linarith only [hCab_le, hΛ60]) hLab_le
        (zero_le_one.trans (paperLog_ge_one _)) (by positivity)
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [hLtot_ge2]
  have hL4 : 4 * L ≤ 2 ^ 140 * L_tot := by
    have hΛ : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) ≤ 2 ^ 60 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith only [hΛ60]
    have h : 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) ≤
        64 * 2 ^ 60 * (2 ^ 69 * L_tot) := by gcongr
    dsimp only [L]
    linarith only [h, hLtot_ge2]
  have hBtot : fp.B ≤ B_tot := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hs1)
  have hB : Real.sqrt (fp.B : ℝ) ≤ 2 ^ 110 * Z ^ 5 := by
    refine le_trans ?_ ((Nat.cast_le.mpr hBtot).trans hBtot_le)
    rw [Real.sqrt_le_iff]; have ht : (1 : ℝ) ≤ fp.B := by exact_mod_cast hB1
    constructor <;> nlinarith
  have hV : V ≤ 2 ^ 186 * Z ^ 6 := by
    have h : 64 * Real.sqrt (fp.B : ℝ) * Real.sqrt (C_ab * L_ab) ≤
        64 * (2 ^ 110 * Z ^ 5) * (2 ^ 69 * Z) := by
      have hCL' := hCL.trans (mul_le_mul_of_nonneg_left hLtot_le_Z (by positivity))
      gcongr
    have hZ6 : 1 ≤ Z ^ 6 := one_le_pow₀ (by linarith only [hZ_ge4])
    dsimp only [V]
    linarith only [h, hZ6]
  have hL : L ≤ 2 ^ 140 * L_tot := by linarith only [hL4, hLtot_ge2]
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hLtot_le_Z (by positivity))
  let A := (2 : ℝ) ^ 441 * Z ^ 14
  have hA : 2 ≤ A := by
    dsimp only [A]
    exact (show (2 : ℝ) ≤ 2 ^ 441 by norm_num).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hZ_ge4])))
  have hnat : A = ((2 ^ 441 * (M*X*q*stageDen)^14 : ℕ) : ℝ) := by
    dsimp only [A,Z]
    push_cast
    rw [← hden]
    ring
  have hP : publicPrecision M q X stageDen = max 1 (Nat.clog 2 ⌈A⌉₊) := by
    rw [hnat,Nat.ceil_natCast]; rfl
  intro P
  dsimp only [P]
  rw [hP]
  refine ⟨le_max_left _ _, ?_, hL4, ?_⟩
  · rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hLtot_ge2]) ((nat_clog2_ceil_le_three_paperLog hA).trans ?_)
    have hp : paperLog A ≤ 441 + 14 * L_tot := by
      dsimp only [A]
      refine (paperLog_mul_le_add (by norm_num) (one_le_pow₀ (by linarith only [hZ_ge4]))).trans ?_
      rw [hLtot_eq]
      have ht := paperLog_pow_le (a := (2 : ℝ)) (by norm_num) (k := 441) (by omega)
      rw [paperLog_two_eq_one] at ht
      have hz := paperLog_pow_le (a := Z) (by linarith only [hZ_ge4]) (k := 14) (by omega)
      norm_num at ht hz ⊢
      linarith only [ht, hz]
    linarith only [hp, hLtot_ge2]
  · refine le_trans (b := A) ?_ ((Nat.le_ceil _).trans ?_)
    · rw [show (M : ℝ) * (4*V) * (4*L) / ξ_shot =
          (M : ℝ) * (4*V) * (4*L) * (2 * (B_tot : ℝ)) * (1 / ξ_stage) by dsimp only [ξ_shot]; rw [div_div_eq_mul_div]; ring]
      calc _ ≤ Z * (4*(2 ^ 186 * Z ^ 6)) * (4*(2 ^ 140 * Z)) * (2 * (2 ^ 110 * Z ^ 5)) * Z := by gcongr
           _ = A := by dsimp only [A]; ring
    · exact_mod_cast (Nat.le_pow_clog (by norm_num : 1 < 2) ⌈A⌉₊).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))

end WUP.GeneralTomography





