import WUP.GeneralTomography.CompiledProtoCore

/-!
# Compiled Fresh-Inputs Stage Protocol (Branch 1 of Main Theorem 2)

Constructs the genuine finite-precision `CostedBatchProtocol` for one peeling stage of the
fresh-inputs unfiltered shadow tomography protocol (`compiledFreshStageCosted`) directly on top of
`WUP.GeneralTomography.CompiledProtoCore`:

1. **Schedule & Pre-Abort Hoeffding Bounds (`§1`):**
   - Proves `rotp_freshStepU_ratio_le_two` (`u_j ≤ 2 u_k` on support of `pathCoeff`),
     `freshStepU_mul_sqrtB_le` (`u_j √B ≤ √(Λ_fresh + 1)`), and `weakMeas_probeYMean_abs_le`
     (`|probeYMean| ≤ 2 u` from `lem_conservation_readout_bias`).
   - Instantiates `hoeffding_abort_threshold_bound` (both for `k ≥ 1` with `B_nat k = B` and for
     `k = 0` via `Fin B × Fin s` block-averaging) to prove total abort probability `≤ ξ_stage / 2`
     and uniform pre-abort LCU scale bound `t_scale ≤ O(M √(log(M N_ab)))`.
2. **Compiled One-Shot Shared-QSVT Protocol (`§2`):**
   - Uses `effectBlockEnc`, `weakMeasH_of_effects_eq_sharedQSVT`, `lcu_shared_qsvt_blockEncoding`,
     `clean_sim_general_anc_of_ge`, `cleanSimPOVM`, and `unitaryEvol_add_smul_one_measure_eq`
     together with exact power-of-2 offset-cell sampling (`freshCellCount = 2^(kX + 1 + e_k)`)
     to prove per-shot `tvDist ≤ ξ_shot` uniformly over all states `ω`.
3. **Compiled Stage Protocol & Executed Resource Bounds (`§3`):**
   - Exports `compiledFreshStageCosted` plus exact `_copies_real_le`, `_tvLe`, `_work_le`,
     `_gates_le`, and `_peakQubits_le` bounds matching `freshL2EngineSpec_of_feedbackInfo`
     with ZERO undischarged TV hypotheses and `Õ(M² S / ε + M n / ε²)` total executed work.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

local instance instDecidableEqTaylorAncFresh (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

/-! ## Section 1: Fresh Feedback Schedule, Bias, & Hoeffding Pre-Abort Bounds -/

section FreshAbortBounds

open scoped Matrix.Norms.L2Operator

/-- Universal constant `1 ≤ freshEngineLambda`. -/
lemma freshEngineLambda_ge_one : 1 ≤ WUP.FeedbackInfo.freshEngineLambda := by
  have h1 : WUP.FeedbackInfo.feedbackParLambda 12 ≤ WUP.FeedbackInfo.freshEngineLambda :=
    WUP.FeedbackInfo.freshEngineLambda_bounds.1
  have h2 : (1 : ℝ) ≤ WUP.FeedbackInfo.feedbackParLambda 12 := le_max_left _ _
  exact h2.trans h1

/-- Universal constant `freshStageWorkConst ≥ 1` (depends ONLY on `freshEngineLambda`). -/
def freshStageWorkConst : ℝ :=
  (2 : ℝ) ^ (50 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 3

lemma freshStageWorkConst_ge_one : 1 ≤ freshStageWorkConst := by
  unfold freshStageWorkConst
  have hΛ := freshEngineLambda_ge_one
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
  have h2 : (1 : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 3 :=
    one_le_pow₀ (by linarith)
  nlinarith

/-- Helper: `Nat.clog 2 ⌈x⌉₊ ≤ 3 * paperLog x` for `2 ≤ x`. -/
lemma nat_clog2_ceil_le_three_paperLog {x : ℝ} (hx2 : 2 ≤ x) :
    (Nat.clog 2 ⌈x⌉₊ : ℝ) ≤ 3 * paperLog x := by
  have hx0 : 0 < x := by linarith
  have hceil2 : 2 ≤ ⌈x⌉₊ := by
    have : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    omega
  have hcpos : 0 < Nat.clog 2 ⌈x⌉₊ := Nat.clog_pos (by norm_num) (by omega)
  have hpred_lt : 2 ^ (Nat.clog 2 ⌈x⌉₊ - 1) < ⌈x⌉₊ := by
    by_contra hle; push Not at hle
    have h1 : Nat.clog 2 ⌈x⌉₊ ≤ Nat.clog 2 ⌈x⌉₊ - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
    omega
  have hceil_lt : (⌈x⌉₊ : ℝ) < 2 * x := by
    have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    linarith
  have h2lt : (2 : ℝ) ^ (Nat.clog 2 ⌈x⌉₊ - 1) < 2 * x :=
    lt_trans (by exact_mod_cast hpred_lt) hceil_lt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 ⌈x⌉₊ - 1)) h2lt
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) hx0.ne', Real.logb_self_eq_one (by norm_num)] at hlog
  have hsub : ((Nat.clog 2 ⌈x⌉₊ - 1 : ℕ) : ℝ) = (Nat.clog 2 ⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hcpos]; norm_num
  rw [hsub] at hlog
  have hL1 : 1 ≤ paperLog x := paperLog_ge_one x
  have hLge : Real.logb 2 x ≤ paperLog x := le_max_right _ _
  linarith

/-- Helper: `Nat.clog 2 m ≤ 2 * paperLog (max 2 (m : ℝ))` for all `m : ℕ`. -/
lemma nat_clog2_le_two_paperLog (m : ℕ) :
    (Nat.clog 2 m : ℝ) ≤ 2 * paperLog (max 2 (m : ℝ)) := by
  by_cases hm : m ≤ 1
  · have hc0 : Nat.clog 2 m = 0 := by
      interval_cases m <;> simp
    rw [hc0, Nat.cast_zero]
    have := paperLog_ge_one (max 2 (m : ℝ))
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hmax : max 2 (m : ℝ) = (m : ℝ) := max_eq_right (by exact_mod_cast hm2)
    rw [hmax]
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have hpred : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle; push Not at hle
      have h1 : Nat.clog 2 m ≤ Nat.clog 2 m - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have h2lt : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hpred
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h2lt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    have hL1 : 1 ≤ paperLog (m : ℝ) := paperLog_ge_one _
    have hLge : Real.logb 2 (m : ℝ) ≤ paperLog (m : ℝ) := le_max_right _ _
    linarith

/-- Helper: `paperLog (a * b) ≤ paperLog a + paperLog b` for `1 ≤ a, 1 ≤ b`. -/
lemma paperLog_mul_le_add {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    paperLog (a * b) ≤ paperLog a + paperLog b := by
  unfold paperLog
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine max_le ?_ ?_
  · have := le_max_left (1 : ℝ) (Real.logb 2 a)
    have := le_max_left (1 : ℝ) (Real.logb 2 b)
    linarith
  · rw [Real.logb_mul ha0.ne' hb0.ne']
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Helper: `paperLog (a ^ k) ≤ k * paperLog a` for `1 ≤ a` and `1 ≤ k`. -/
lemma paperLog_pow_le {a : ℝ} (_ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    paperLog (a ^ k) ≤ (k : ℝ) * paperLog a := by
  unfold paperLog
  refine max_le ?_ ?_
  · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ max 1 (Real.logb 2 a) := le_max_left _ _
    nlinarith
  · rw [Real.logb_pow]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg k)

/-- Helper: `paperLog x ≤ paperLog y` whenever `0 < x ≤ y`. -/
lemma paperLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : paperLog x ≤ paperLog y :=
  max_le (le_max_left _ _) ((Real.logb_le_logb_of_le one_lt_two hx hxy).trans (le_max_right _ _))

/-- Helper: `paperLog x ≤ x` for `1 ≤ x`. -/
lemma paperLog_le_self_of_ge_one {x : ℝ} (hx : 1 ≤ x) : paperLog x ≤ x := by
  unfold paperLog
  refine max_le hx ?_
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div (by linarith) (by norm_num)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hmul : (x - 1) * (1 / 2 : ℝ) ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hln2 (by linarith)
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith

/-- Helper: `paperLog (2 : ℝ) = 1`. -/
lemma paperLog_two_eq_one : paperLog (2 : ℝ) = 1 := by
  unfold paperLog; rw [Real.logb_self_eq_one one_lt_two]; simp

/-- Readout bias bound `|probeYMean F R u ω i| ≤ 2 * u` for `‖R i‖ ≤ 1/2` and `0 < u ≤ 1`. -/
lemma weakMeas_probeYMean_abs_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (ω : MState d) (i : Fin M) (hR_norm : ‖(R i).mat‖ ≤ 1 / 2) :
    |probeYMean F R u ω i| ≤ 2 * u := by
  have hbias := lem_conservation_readout_bias F R hu0 ω i hR_norm
  have hm := WUP.FeedbackInfo.abs_exp_val_le_l2_opNorm (replayState F R u ω) (R i)
  have hsq := (WUP.FeedbackInfo.exp_val_sq_bounds (replayState F R u ω) (R i)).2
  have hsq_le : (replayState F R u ω).exp_val (R i ^ 2) ≤ 1 / 4 := by
    have : ‖(R i).mat‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR_norm 2
    linarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hdiv : |probeYMean F R u ω i / (2 * u)| ≤ 1 := by
    have htri := abs_sub_abs_le_abs_sub (probeYMean F R u ω i / (2 * u)) ((replayState F R u ω).exp_val (R i))
    have hnn := (WUP.FeedbackInfo.exp_val_sq_bounds (replayState F R u ω) (R i)).1
    have hterm : (u ^ 2 / 2) * (replayState F R u ω).exp_val (R i ^ 2) ≤ 1 / 8 := by nlinarith
    linarith
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * u), div_le_iff₀ (by linarith)] at hdiv
  linarith

/-- Structural parameter bounds for `freshParams (X : ℝ) (1 / (64 * q)) 1 true`. -/
lemma freshParams_peeling_bounds {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    fp.N = 1 ∧ 1 ≤ fp.g ∧ fp.g ≤ fp.r ∧ 1 ≤ fp.s ∧ 1 ≤ fp.B ∧
    (fp.kX : ℝ) ≤ 3 * paperLog (X : ℝ) ∧
    (fp.g : ℝ) ≤ 8 * paperLog (X : ℝ) ∧
    (fp.r : ℝ) ≤ 5200 * (q : ℝ) * paperLog (X : ℝ) ∧
    (fp.s : ℝ) ≤ 2 ^ 22 * (q : ℝ) * paperLog (X : ℝ) ∧
    (fp.B : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 1) * (fp.s : ℝ) ∧
    (fp.aStar : ℝ) ≤ 15 * paperLog (max 2 ((q : ℝ) * (X : ℝ))) := by
  intro η fp
  have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hPLX1 : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
  have hη0 : 0 < η := by positivity
  have hkX : (fp.kX : ℝ) ≤ 3 * paperLog (X : ℝ) := nat_clog2_ceil_le_three_paperLog hX2r
  have hg1 : 1 ≤ fp.g := by dsimp only [fp, WUP.FeedbackInfo.freshParams]; omega
  have hgr : fp.g ≤ fp.r := le_max_left _ _
  have hr1 : 1 ≤ fp.r := le_trans hg1 hgr
  have hg_le : (fp.g : ℝ) ≤ 8 * paperLog (X : ℝ) := by
    have hdef : (fp.g : ℝ) = 2 * (fp.kX : ℝ) + 2 := by
      dsimp only [fp, WUP.FeedbackInfo.freshParams]; push_cast; ring
    linarith
  have hr_le : (fp.r : ℝ) ≤ 5200 * (q : ℝ) * paperLog (X : ℝ) := by
    have hceil : (⌈10 * (fp.g : ℝ) / η⌉₊ : ℝ) ≤ 10 * (fp.g : ℝ) / η + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : 10 * (fp.g : ℝ) / η = 640 * (q : ℝ) * (fp.g : ℝ) := by
      dsimp only [η]; field_simp; ring
    have hmax : (fp.r : ℝ) = max (fp.g : ℝ) (⌈10 * (fp.g : ℝ) / η⌉₊ : ℝ) := by
      dsimp only [fp, WUP.FeedbackInfo.freshParams]; push_cast; rfl
    rw [hmax]
    refine max_le (by nlinarith) ?_
    nlinarith
  obtain ⟨hs1, _, hs_ub⟩ := WUP.InfoGain.rotStep_bounds hr1 zero_lt_one le_rfl
  have hs_le : (fp.s : ℝ) ≤ 2 ^ 22 * (q : ℝ) * paperLog (X : ℝ) := by
    have h1 : (fp.s : ℝ) ≤ 512 * ((fp.r : ℝ) / 1) := hs_ub
    rw [div_one] at h1
    have h512 : (512 : ℝ) * 5200 ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
    calc (fp.s : ℝ) ≤ 512 * (fp.r : ℝ) := h1
      _ ≤ 512 * (5200 * (q : ℝ) * paperLog (X : ℝ)) := by gcongr
      _ = (512 * 5200 : ℝ) * ((q : ℝ) * paperLog (X : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (22 : ℕ) * ((q : ℝ) * paperLog (X : ℝ)) := by gcongr
      _ = 2 ^ 22 * (q : ℝ) * paperLog (X : ℝ) := by ring
  have hΛ1 := freshEngineLambda_ge_one
  have hB1 : 1 ≤ fp.B := by
    have hge : WUP.FeedbackInfo.freshEngineLambda * (fp.s : ℝ) ≤ (fp.B : ℝ) := Nat.le_ceil _
    have hs1r : (1 : ℝ) ≤ (fp.s : ℝ) := by exact_mod_cast hs1
    have hlt : (0 : ℝ) < (fp.B : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hB_le : (fp.B : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 1) * (fp.s : ℝ) := by
    have h1 : (fp.B : ℝ) ≤ WUP.FeedbackInfo.freshEngineLambda * (fp.s : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hs1r : (1 : ℝ) ≤ (fp.s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have haStar_le : (fp.aStar : ℝ) ≤ 15 * paperLog (max 2 ((q : ℝ) * (X : ℝ))) := by
    let val : ℕ := ⌈9216 * (fp.r : ℝ) / 1⌉₊
    have hval_le : (val : ℝ) ≤ 9216 * (fp.r : ℝ) + 1 := by
      dsimp only [val]; rw [div_one]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hqX : 4 ≤ (q : ℝ) * (X : ℝ) := by nlinarith
    have hmax_qX : max 2 ((q : ℝ) * (X : ℝ)) = (q : ℝ) * (X : ℝ) := max_eq_right (by linarith)
    have hval_poly : (val : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) * ((q : ℝ) * (X : ℝ)) ^ 2 := by
      have hPLX_le_X : paperLog (X : ℝ) ≤ (X : ℝ) := paperLog_le_self_of_ge_one (by linarith)
      have h1 : (fp.r : ℝ) ≤ 5200 * (q : ℝ) * (X : ℝ) := hr_le.trans (by gcongr)
      nlinarith
    rw [hmax_qX]
    by_cases ha0 : fp.aStar = 0
    · rw [ha0, Nat.cast_zero]; have := paperLog_ge_one ((q : ℝ) * (X : ℝ)); positivity
    · have ha1 : 1 ≤ fp.aStar := Nat.pos_of_ne_zero ha0
      have hpred4 : 4 ^ (fp.aStar - 1) < val := by
        by_contra hle; push Not at hle
        have h1 : fp.aStar ≤ fp.aStar - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 4)).mpr hle
        omega
      have h4lt : (4 : ℝ) ^ (fp.aStar - 1) < (2 : ℝ) ^ (26 : ℕ) * ((q : ℝ) * (X : ℝ)) ^ 2 :=
        lt_of_lt_of_le (by exact_mod_cast hpred4) hval_poly
      have h2lt : (2 : ℝ) ^ (2 * (fp.aStar - 1)) < (2 : ℝ) ^ (26 : ℕ) * ((q : ℝ) * (X : ℝ)) ^ 2 := by
        have heq : (2 : ℝ) ^ (2 * (fp.aStar - 1)) = (4 : ℝ) ^ (fp.aStar - 1) := by
          rw [pow_mul]; norm_num
        rwa [heq]
      have hlog := Real.logb_lt_logb one_lt_two (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (fp.aStar - 1))) h2lt
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Real.logb_pow] at hlog
      have hsub : ((2 * (fp.aStar - 1) : ℕ) : ℝ) = 2 * (fp.aStar : ℝ) - 2 := by
        rw [Nat.cast_mul, Nat.cast_sub ha1]; push_cast; ring
      rw [hsub] at hlog
      push_cast at hlog
      have hPL_ge2 : 2 ≤ paperLog ((q : ℝ) * (X : ℝ)) := by
        have : (2 : ℝ) ≤ Real.logb 2 ((q : ℝ) * (X : ℝ)) := by
          rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
          norm_num; linarith
        exact this.trans (le_max_right _ _)
      have hle_PL : Real.logb 2 ((q : ℝ) * (X : ℝ)) ≤ paperLog ((q : ℝ) * (X : ℝ)) := le_max_right _ _
      linarith
  exact ⟨rfl, hg1, hgr, hs1, hB1, hkX, hg_le, hr_le, hs_le, hB_le, haStar_le⟩

/-- Step-strength × √B bound: `u_j * √B ≤ √(freshEngineLambda + 1)` for all steps `j`. -/
lemma freshStepU_mul_sqrtB_le {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (j : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r 1 + 1)) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let u_j := WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j
    0 < u_j ∧ u_j ≤ 1 ∧ u_j * Real.sqrt (fp.B : ℝ) ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) := by
  intro η fp u_j
  obtain ⟨_, hg1, hgr, _, _, _, _, _, _, hB_le, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hr1 : 1 ≤ fp.r := le_trans hg1 hgr
  have hu0 : 0 < u_j := by dsimp only [u_j, WUP.FeedbackInfo.freshStepU]; positivity
  have hu1 : u_j ≤ 1 := by
    dsimp only [u_j, WUP.FeedbackInfo.freshStepU]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hu_le_ustar : u_j ≤ WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true := by
    dsimp only [u_j, WUP.FeedbackInfo.freshStepU, WUP.FeedbackInfo.freshUStar, WUP.FeedbackInfo.freshStepExp]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    split_ifs <;> omega
  have h4aStar : 9216 * (fp.r : ℝ) ≤ (4 : ℝ) ^ fp.aStar := by
    have h1 : ⌈9216 * (fp.r : ℝ) / 1⌉₊ ≤ 4 ^ fp.aStar :=
      Nat.le_pow_clog (by norm_num : 1 < 4) _
    have h2 : 9216 * (fp.r : ℝ) / 1 ≤ (⌈9216 * (fp.r : ℝ) / 1⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_one] at h2
    have h1r : (⌈9216 * (fp.r : ℝ) / 1⌉₊ : ℝ) ≤ ((4 ^ fp.aStar : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [div_one, Nat.cast_pow, Nat.cast_ofNat] at h1r
    exact h2.trans h1r
  have hustar_sq : (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true) ^ 2 ≤ 1 / (9216 * (fp.r : ℝ)) := by
    dsimp only [WUP.FeedbackInfo.freshUStar]
    rw [← pow_mul, mul_comm fp.aStar 2, pow_mul]
    have h14 : ((1 / 2 : ℝ) ^ 2) ^ fp.aStar = ((4 : ℝ) ^ fp.aStar)⁻¹ := by
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [h14, one_div]
    exact inv_anti₀ (by positivity) h4aStar
  have hs_le_r : (fp.s : ℝ) ≤ 512 * (fp.r : ℝ) := by
    obtain ⟨_, _, hs_ub⟩ := WUP.InfoGain.rotStep_bounds hr1 zero_lt_one le_rfl
    have h1 : (fp.s : ℝ) ≤ 512 * ((fp.r : ℝ) / 1) := hs_ub
    rwa [div_one] at h1
  have hΛ0 : 0 ≤ WUP.FeedbackInfo.freshEngineLambda + 1 := by
    have := freshEngineLambda_ge_one; linarith
  have hsq : (u_j * Real.sqrt (fp.B : ℝ)) ^ 2 ≤ WUP.FeedbackInfo.freshEngineLambda + 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu_sq : u_j ^ 2 ≤ 1 / (9216 * (fp.r : ℝ)) :=
      (pow_le_pow_left₀ hu0.le hu_le_ustar 2).trans hustar_sq
    have hB_r : (fp.B : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 1) * (512 * (fp.r : ℝ)) :=
      hB_le.trans (mul_le_mul_of_nonneg_left hs_le_r hΛ0)
    calc u_j ^ 2 * (fp.B : ℝ)
        ≤ (1 / (9216 * (fp.r : ℝ))) * ((WUP.FeedbackInfo.freshEngineLambda + 1) * (512 * (fp.r : ℝ))) :=
          mul_le_mul hu_sq hB_r (Nat.cast_nonneg _) (by positivity)
      _ = (512 / 9216 : ℝ) * (WUP.FeedbackInfo.freshEngineLambda + 1) := by
          have hrpos : (0 : ℝ) < (fp.r : ℝ) := Nat.cast_pos.mpr hr1
          field_simp [hrpos.ne']
      _ ≤ WUP.FeedbackInfo.freshEngineLambda + 1 := by nlinarith
  have hsqrt : u_j * Real.sqrt (fp.B : ℝ) ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) := by
    calc u_j * Real.sqrt (fp.B : ℝ)
        = Real.sqrt ((u_j * Real.sqrt (fp.B : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) := Real.sqrt_le_sqrt hsq
  exact ⟨hu0, hu1, hsqrt⟩

/-- On the support of `pathCoeff (rotp fp.r fp.g 1) j k` (`k < j`), `u_j ≤ 2 * u_k`. -/
lemma rotp_freshStepU_ratio_le_two {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (j k : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r 1 + 1))
    (hj : 0 < j.val) (hkj : k < j)
    (hne : WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp
      (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r
      (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g 1) j k ≠ 0) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    0 < WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k ∧
    WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j ≤ 2 * WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k := by
  intro η
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  obtain ⟨_, hg1, hgr, hs1, _, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
  have huk_pos : 0 < WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k := by
    unfold WUP.FeedbackInfo.freshStepU; positivity
  refine ⟨huk_pos, ?_⟩
  have hgram_ne : WUP.InfoGain.pathGram (WUP.InfoGain.rotp fp.r fp.g 1) j k ≠ 0 := by
    intro h0; apply hne; unfold WUP.InfoGain.pathCoeff
    change -WUP.InfoGain.pathGram (WUP.InfoGain.rotp fp.r fp.g 1) j k / _ = 0
    rw [h0, neg_zero, zero_div]
  obtain ⟨_, _, _, _, _, _, hj_coord, _, _⟩ :=
    WUP.InfoGain.rotp_step_coords hg1 hgr zero_lt_one le_rfl j hj
  let qj : ℕ := (j.val - 1) / WUP.InfoGain.rotStep fp.r 1
  by_cases hk0 : k.val = 0
  · have hqj0 : qj = 0 := by
      by_contra hqj_ne
      apply hgram_ne
      unfold WUP.InfoGain.pathGram WUP.InfoGain.vecDot
      refine Finset.sum_eq_zero fun c _ => ?_
      have hkc : WUP.InfoGain.rotp fp.r fp.g 1 k c = if c.val = 0 then (4 * fp.r : ℝ) else 0 := by
        simp only [WUP.InfoGain.rotp, hk0, ↓reduceDIte, WUP.InfoGain.rotP, ↓reduceIte]
      rw [hj_coord c, hkc]
      by_cases hc0 : c.val = 0
      · have hne1 : c.val ≠ qj := by dsimp only [qj]; omega
        have hne2 : c.val ≠ qj + 1 := by rw [hc0]; exact Nat.zero_ne_add_one _
        change (if c.val = qj then _ else if c.val = qj + 1 then _ else 0) * _ = 0
        simp [hne1, hne2]
      · simp [hc0]
    have hexp_j : WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true j.val = fp.aStar + fp.g - 1 := by
      unfold WUP.FeedbackInfo.freshStepExp
      simp only [hj.ne', ↓reduceIte]
      have hqj' : (j.val - 1) / fp.s = 0 := hqj0
      change fp.aStar + (fp.g - 1 - (j.val - 1) / fp.s) = fp.aStar + fp.g - 1
      rw [hqj', Nat.sub_zero]
      have hg1' : 1 ≤ fp.g := hg1
      omega
    have hexp_k : WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true k.val = fp.aStar + fp.g := by
      unfold WUP.FeedbackInfo.freshStepExp; simp [hk0, fp]
    have hg1' : 1 ≤ fp.g := hg1
    unfold WUP.FeedbackInfo.freshStepU
    rw [hexp_j, hexp_k, show fp.aStar + fp.g = (fp.aStar + fp.g - 1) + 1 by omega, pow_succ]
    have hmul : 2 * ((1 / 2 : ℝ) ^ (fp.aStar + fp.g - 1) * (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ (fp.aStar + fp.g - 1) := by ring
    rw [hmul]
    exact le_rfl
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    obtain ⟨_, _, _, _, _, _, hk_coord, _, _⟩ :=
      WUP.InfoGain.rotp_step_coords hg1 hgr zero_lt_one le_rfl k hk_pos
    let qk : ℕ := (k.val - 1) / WUP.InfoGain.rotStep fp.r 1
    have hqk_le_qj : qk ≤ qj := Nat.div_le_div_right (by have : k.val < j.val := hkj; omega)
    have hqj_le_qk1 : qj ≤ qk + 1 := by
      by_contra hgt; push Not at hgt
      apply hgram_ne
      unfold WUP.InfoGain.pathGram WUP.InfoGain.vecDot
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hj_coord c, hk_coord c]
      by_cases hc1 : c.val = qj
      · have hne1 : c.val ≠ qk := by omega
        have hne2 : c.val ≠ qk + 1 := by omega
        change (if c.val = qj then _ else if c.val = qj + 1 then _ else 0) *
          (if c.val = qk then _ else if c.val = qk + 1 then _ else 0) = 0
        simp [hne1, hne2]
      · by_cases hc2 : c.val = qj + 1
        · have hne1 : c.val ≠ qk := by omega
          have hne2 : c.val ≠ qk + 1 := by omega
          change (if c.val = qj then _ else if c.val = qj + 1 then _ else 0) *
            (if c.val = qk then _ else if c.val = qk + 1 then _ else 0) = 0
          simp [hne1, hne2]
        · change (if c.val = qj then _ else if c.val = qj + 1 then _ else 0) * _ = 0
          simp [hc1, hc2]
    have hexp_le : WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true k.val ≤
        WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true j.val + 1 := by
      unfold WUP.FeedbackInfo.freshStepExp
      simp only [hj.ne', hk_pos.ne', ↓reduceIte]
      change fp.aStar + (fp.g - 1 - qk) ≤ fp.aStar + (fp.g - 1 - qj) + 1
      omega
    unfold WUP.FeedbackInfo.freshStepU
    calc (1 / 2 : ℝ) ^ WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true j.val
        = 2 * (1 / 2 : ℝ) ^ (WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true j.val + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ WUP.FeedbackInfo.freshStepExp (X : ℝ) η 1 true k.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le) (by norm_num)

/-- Step-`k` threshold excess indicator for `freshFeedbackSpec`. -/
def freshStepExceeds {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ}
    (S : StateIndepFeedbackSpec d r g M B 1) (C_ab L_ab : ℝ)
    (k : Fin (g * WUP.InfoGain.rotStep r 1 + 1)) (y_step : S.StepOut k.val) : Bool :=
  open Classical in
  decide (∃ i : Fin M, C_ab * L_ab / (B : ℝ) < (2 * S.u k * S.stepReadout k y_step i) ^ 2)

/-- Monotone prefix abort flag for `freshFeedbackSpec`. -/
def freshAborted {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ}
    (S : StateIndepFeedbackSpec d r g M B 1) (C_ab L_ab : ℝ) :
    (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r 1 + 1 → WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool
  | 0, _, _ => false
  | t + 1, ht, (h, y) =>
      freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h ||
        freshStepExceeds S C_ab L_ab ⟨t, ht⟩ y

lemma freshAborted_mono {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ}
    (S : StateIndepFeedbackSpec d r g M B 1) (C_ab L_ab : ℝ) :
    ∀ (t : ℕ) (ht : t + 1 ≤ g * WUP.InfoGain.rotStep r 1 + 1) h y,
      freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true →
      freshAborted S C_ab L_ab (t + 1) ht (h, y) = true := by
  intro t ht h y hab
  simp [freshAborted, hab]

/-- If `freshAborted t ht h = false`, then EVERY prior step `k < t` and observable `i` obeys
    `(2 * S.u k * yPast k i)^2 ≤ C_ab * L_ab / B`. -/
lemma freshAborted_false_bound {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ}
    (S : StateIndepFeedbackSpec d r g M B 1) (C_ab L_ab : ℝ) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r 1 + 1)
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut t),
      freshAborted S C_ab L_ab t ht h = false →
      ∀ (k : Fin t) (i : Fin M),
        (2 * S.u ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ * S.yPastOfPrefix ht h k i) ^ 2 ≤
          C_ab * L_ab / (B : ℝ)
  | 0, _, _, _, k, _ => Fin.elim0 k
  | t + 1, ht, (h_prev, y_last), hab, k, i => by
      simp only [freshAborted, Bool.or_eq_false_iff] at hab
      rcases k with ⟨kv, hkv⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkv) with hlt | heq
      · have hprev := freshAborted_false_bound S C_ab L_ab t (Nat.le_of_succ_le ht) h_prev hab.1 ⟨kv, hlt⟩ i
        have hne : kv ≠ t := Nat.ne_of_lt hlt
        unfold StateIndepFeedbackSpec.yPastOfPrefix at hprev ⊢
        simp only [WUP.FeedbackInfo.depGet, hne, ↓reduceDIte]
        exact hprev
      · subst heq
        have hnot : ¬ ∃ i' : Fin M, C_ab * L_ab / (B : ℝ) <
            (2 * S.u ⟨kv, ht⟩ * S.stepReadout ⟨kv, ht⟩ y_last i') ^ 2 := by
          simpa [freshStepExceeds] using hab.2
        have hle := not_lt.mp (fun hgt => hnot ⟨i, hgt⟩)
        have hy : S.yPastOfPrefix ht (h_prev, y_last) ⟨kv, hkv⟩ i = S.stepReadout ⟨kv, ht⟩ y_last i := by
          unfold StateIndepFeedbackSpec.yPastOfPrefix
          simp [WUP.FeedbackInfo.depGet]
        rw [hy]; exact hle

/-- Exact readout identity for `freshFeedbackSpec`: since `fp.N = 1` and `d_mult = 1`,
    `2 * S.u k * S.stepReadout k out i` is the exact `B_nat k`-sample average of
    `signVal + cellMidpoint` at coordinate `i`! -/
lemma freshFeedbackSpec_two_u_stepReadout {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (X η : ℝ)
    (k : Fin ((WUP.FeedbackInfo.freshParams X η 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams X η 1 true).r 1 + 1))
    (hB : 0 < (freshFeedbackSpec tests X η 1).B_nat k.val)
    (out : (freshFeedbackSpec tests X η 1).StepOut k.val) (i : Fin M) :
    let S := freshFeedbackSpec tests X η 1
    let q_i : Fin (S.S_shot k.val) := S.shotEquiv k.val ⟨i, ⟨0, S.hN_cnt k.val i⟩⟩
    2 * S.u k * S.stepReadout k out i =
      ((S.B_nat k.val : ℝ)⁻¹) * ∑ l : Fin (S.B_nat k.val),
        (WUP.InfoGain.signVal (out l q_i).1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q_i) (out l q_i).2) := by
  intro S q_i
  unfold StateIndepFeedbackSpec.stepReadout
  have hN1 : S.N_cnt k.val i = 1 := by
    dsimp only [S, freshFeedbackSpec]; split_ifs <;> rfl
  have hd1 : S.d_mult k i = 1 := by
    dsimp only [S, freshFeedbackSpec]; split_ifs <;> rfl
  have hu0 : (0 : ℝ) < S.u k := S.hu_pos k
  have hB0 : (0 : ℝ) < (S.B_nat k.val : ℝ) := Nat.cast_pos.mpr hB
  have hfilt : Finset.univ.filter (fun q : Fin (S.S_shot k.val) => S.shotCoord k.val q = i) = {q_i} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hq
      have h1 : ((S.shotEquiv k.val).symm q).1 = i := hq
      have hsub : (S.shotEquiv k.val).symm q = ⟨i, ⟨0, S.hN_cnt k.val i⟩⟩ := by
        rcases hpair : (S.shotEquiv k.val).symm q with ⟨i', ⟨m, hm⟩⟩
        rw [hpair] at h1; dsimp only at h1; subst h1
        have hm0 : m = 0 := by
          have : S.N_cnt k.val i' = 1 := by dsimp only [S, freshFeedbackSpec]; split_ifs <;> rfl
          omega
        subst hm0; rfl
      simpa [q_i] using congrArg (S.shotEquiv k.val) hsub
    · intro hq; subst hq
      simp [StateIndepFeedbackSpec.shotCoord, q_i]
  rw [hd1, hN1, Nat.cast_one, Real.sqrt_one, div_one]
  simp_rw [one_mul, hfilt, Finset.sum_singleton]
  field_simp [hu0.ne', hB0.ne']

/-- Exact conditional expectation of one fresh shot's `(signVal + cellMidpoint)` at coordinate `i`
    equals `probeYMean`, hence has absolute value `≤ 2 * u_k`! -/
lemma freshFeedbackSpec_oneShot_expect_abs_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (k : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r 1 + 1))
    (y_past : Fin k.val → Fin M → ℝ) (i : Fin M) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let q_i : Fin (S.S_shot k.val) := S.shotEquiv k.val ⟨i, ⟨0, S.hN_cnt k.val i⟩⟩
    |probExpect ((S.oneShotProto k y_past).protocolLaw ω)
      (fun val => WUP.InfoGain.signVal (val q_i).1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q_i) (val q_i).2)| ≤
      2 * S.u k := by
  intro η S q_i
  rw [S.protocolLaw_oneShotProto k y_past ω]
  let P := S.toFeedbackProtocol ω
  have hexp_eq : probExpect (P.oneShotDist k.val (P.shotLaw k y_past))
      (fun val => WUP.InfoGain.signVal (val q_i).1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q_i) (val q_i).2) =
      probExpect (P.shotLaw k y_past) (fun b => WUP.InfoGain.signVal (b q_i)) := by
    rw [probExpect_add,
      P.probExpect_oneShotDist_sign k.val (P.shotLaw k y_past) (fun b => WUP.InfoGain.signVal (b q_i))]
    have hcell : probExpect (P.oneShotDist k.val (P.shotLaw k y_past))
        (fun val => WUP.InfoGain.cellMidpoint (S.M_shot k.val q_i) (val q_i).2) = 0 :=
      P.probExpect_oneShotDist_cellMidpoint k.val (P.shotLaw k y_past) q_i
    rw [hcell, add_zero]
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let R_rep := WUP.FeedbackInfo.repTestsR (N := fp.N) tests
  let uk := WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k
  let F_k : HermitianMat d ℂ :=
    if k.val = 0 then 0
    else
      let y_ext : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) → Fin M → ℝ :=
        fun j i' => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i' else 0
      WUP.FeedbackInfo.feedbackFieldOp tests uk 1 (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1) y_ext k)
  let eShot : (Σ _i : Fin M, Fin fp.N) ≃ Fin (∑ _i : Fin M, (if k.val = 0 then fp.N else fp.N)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  let perm : Fin (∑ _i : Fin M, (if k.val = 0 then fp.N else fp.N)) ≃ Fin (M * fp.N) :=
    eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  let p_i : Fin (M * fp.N) := perm q_i
  have hmean_eq : probExpect (P.shotLaw k y_past) (fun b => WUP.InfoGain.signVal (b q_i)) =
      probeYMean F_k R_rep (uk / Real.sqrt (fp.N : ℝ)) ω p_i := by
    change probExpect (probMap (S.decode k.val) ((S.shotPOVM k y_past).measure ω))
      (fun b => WUP.InfoGain.signVal (b q_i)) = _
    rw [probExpect_map, probeYMean_eq_sum]
    change probExpect ((weakMeas1CopyPOVM F_k R_rep (uk / Real.sqrt (fp.N : ℝ))).measure ω)
      (fun y => WUP.InfoGain.signVal (WUP.FeedbackInfo.boolToQubit.symm (y p_i))) = _
    rw [weakMeas1CopyPOVM_measure]
    unfold probExpect
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [WUP.FeedbackInfo.signVal_boolToQubit_symm, probeYProb_eq_povm, mul_comm]
  have hfpN : fp.N = 1 := rfl
  have hu_eq : uk / Real.sqrt (fp.N : ℝ) = uk := by rw [hfpN]; simp
  have hu_bds := freshStepU_mul_sqrtB_le hq2 hX2 k
  have hR_rep_norm : ‖(R_rep p_i).mat‖ ≤ 1 / 2 := hR_norm (finProdFinEquiv.symm p_i).1
  have hbound : |probExpect (P.shotLaw k y_past) (fun b => WUP.InfoGain.signVal (b q_i))| ≤ 2 * S.u k := by
    rw [hmean_eq, hu_eq]
    exact weakMeas_probeYMean_abs_le F_k R_rep hu_bds.1 hu_bds.2.1 ω p_i hR_rep_norm
  exact (congrArg abs hexp_eq).trans_le hbound

open Classical in
/-- Total abort probability across all `T + 1` steps and `M` observables is `≤ ξ_stage / 2`! -/
theorem freshFeedback_hoeffding_abort_prob_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    {ξ_stage : ℝ} (hξ : 0 < ξ_stage) (ω : MState d) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    probEvent (S.toFeedbackProtocol ω).stepLaw
      (fun rec => freshAborted S C_ab L_ab (T + 1) le_rfl rec = true) ≤ ξ_stage / 2 := by
  intro η fp T N_ab c_μ C_ab L_ab S
  obtain ⟨_, hg1, hgr, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hN_ab1 : 1 ≤ N_ab := Nat.mul_pos (Nat.succ_pos T) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hΛ1 := freshEngineLambda_ge_one
  have hcμ_nn : 0 ≤ c_μ := by positivity
  have hhoeff := hoeffding_abort_threshold_bound (M := M) (N := N_ab) (s := fp.B)
    hM hN_ab1 hB1 hcμ_nn (le_max_right _ _) (le_max_left _ _)
  -- Step-`k` conditional abort probability bound (uniform over EVERY prefix `h`!)
  have hstep_prob : ∀ (k : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut k.val),
      probEvent ((S.toFeedbackProtocol ω).stepKernel k.val h)
        (fun y => freshStepExceeds S C_ab L_ab k y = true) ≤
        (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := by
    intro k h
    have hK_eq : (S.toFeedbackProtocol ω).stepKernel k.val h =
        probProdPi (fun _ : Fin (S.B_nat k.val) =>
          (S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω) := by
      unfold WUP.FeedbackInfo.FeedbackProtocol.stepKernel
      have hk : k.val < (WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true).g *
          WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true).r 1 + 1 := k.isLt
      simp only [hk, ↓reduceDIte]
      congr 1; funext _
      exact (S.protocolLaw_oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h) ω).symm
    rw [hK_eq]
    set μ1 := (S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω
    have hunion : probEvent (probProdPi fun _ : Fin (S.B_nat k.val) => μ1)
        (fun y => freshStepExceeds S C_ab L_ab k y = true) ≤
        ∑ i : Fin M, probEvent (probProdPi fun _ : Fin (S.B_nat k.val) => μ1)
          (fun y => C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2) := by
      rw [probEvent_eq_expect]
      have hle_sum : ∀ y : S.StepOut k.val,
          (if freshStepExceeds S C_ab L_ab k y = true then (1 : ℝ) else 0) ≤
          ∑ i : Fin M, if C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2 then (1 : ℝ) else 0 := by
        intro y
        by_cases hy : freshStepExceeds S C_ab L_ab k y = true
        · have hex : ∃ i : Fin M, C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2 := by
            simpa [freshStepExceeds] using hy
          obtain ⟨i₀, hi₀⟩ := hex
          simp only [hy, ↓reduceIte]
          calc (1 : ℝ) = (if C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i₀) ^ 2 then (1 : ℝ) else 0) := by
                simp only [hi₀, ↓reduceIte]
            _ ≤ ∑ i : Fin M, (if C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2 then (1 : ℝ) else 0) :=
                Finset.single_le_sum
                  (f := fun i : Fin M => if C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2 then (1 : ℝ) else 0)
                  (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        · simp only [hy]; exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      refine (probExpect_mono _ hle_sum).trans_eq ?_
      unfold probExpect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [probEvent_eq_expect]; rfl
    refine (le_of_eq ?_).trans (hunion.trans ?_)
    · congr 1
    calc ∑ i : Fin M, probEvent (probProdPi fun _ : Fin (S.B_nat k.val) => μ1)
            (fun y => C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2)
        ≤ ∑ _i : Fin M, (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := Finset.sum_le_sum fun i _ => ?_
      _ = (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    -- Per-coordinate Hoeffding bound via `hhoeff`
    set q_i : Fin (S.S_shot k.val) := S.shotEquiv k.val ⟨i, ⟨0, S.hN_cnt k.val i⟩⟩
    let Z1 : S.ShotVal k.val → ℝ := fun val =>
      WUP.InfoGain.signVal (val q_i).1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q_i) (val q_i).2
    have hZ1_bd : ∀ val, -2 ≤ Z1 val ∧ Z1 val ≤ 2 := fun val => by
      have hc := WUP.InfoGain.cellMidpoint_mem_Icc (S.hM_shot k.val q_i) (val q_i).2
      dsimp only [Z1]
      cases (val q_i).1 <;> simp only [WUP.InfoGain.signVal, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> linarith [hc.1, hc.2]
    have hmean1 : |probExpect μ1 Z1| ≤ c_μ / Real.sqrt (fp.B : ℝ) := by
      have h1 := freshFeedbackSpec_oneShot_expect_abs_le tests hR_norm ω hq2 hX2 k
        (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h) i
      have h2 := (freshStepU_mul_sqrtB_le hq2 hX2 k).2.2
      have hBpos : 0 < Real.sqrt (fp.B : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB1)
      have h3 : 2 * S.u k ≤ c_μ / Real.sqrt (fp.B : ℝ) := by
        rw [le_div_iff₀ hBpos]; dsimp only [S, freshFeedbackSpec, c_μ]; linarith
      exact h1.trans h3
    by_cases hk0 : k.val = 0
    · -- `k = 0`: `S.B_nat 0 = fp.s * fp.B`; group into `Fin fp.B` blocks of size `fp.s`!
      have hBnat0 : S.B_nat k.val = fp.s * fp.B := by simp [StateIndepFeedbackSpec.B_nat, hk0]; rfl
      have hBpos0 : 0 < S.B_nat k.val := by rw [hBnat0]; exact Nat.mul_pos hs1 hB1
      let eBS : Fin (S.B_nat k.val) ≃ Fin fp.B × Fin fp.s :=
        (finCongr (by rw [hBnat0, mul_comm] : S.B_nat k.val = fp.B * fp.s)).trans finProdFinEquiv.symm
      let eArr : (Fin (S.B_nat k.val) → S.ShotVal k.val) ≃ (Fin fp.B → Fin fp.s → S.ShotVal k.val) :=
        { toFun := fun y b m => y (eBS.symm (b, m))
          invFun := fun g l => g (eBS l).1 (eBS l).2
          left_inv := fun y => funext fun l => by simp
          right_inv := fun g => funext fun b => funext fun m => by simp }
      have hpush : probMap eArr (probProdPi fun _ : Fin (S.B_nat k.val) => μ1) =
          probProdPi fun _ : Fin fp.B => probProdPi fun _ : Fin fp.s => μ1 := by
        ext g
        rw [probMap_apply, probProdPi_apply]
        have hfilt : Finset.univ.filter (fun y => eArr y = g) = {eArr.symm g} := by
          ext y; simp [Finset.mem_filter, Finset.mem_singleton, eArr.eq_symm_apply]
        rw [hfilt, Finset.sum_singleton, probProdPi_apply]
        simp_rw [probProdPi_apply]
        rw [← Fintype.prod_prod_type', ← Equiv.prod_comp eBS (fun p : Fin fp.B × Fin fp.s => (μ1 (g p.1 p.2) : ℝ))]
        refine Finset.prod_congr rfl fun l _ => by
          dsimp only [eArr, Equiv.coe_fn_symm_mk]
      let Zblk : (Fin fp.s → S.ShotVal k.val) → ℝ := fun x => (fp.s : ℝ)⁻¹ * ∑ m : Fin fp.s, Z1 (x m)
      have hZblk_bd : ∀ x, -2 ≤ Zblk x ∧ Zblk x ≤ 2 := fun x => by
        have hs_pos : (0 : ℝ) < (fp.s : ℝ) := Nat.cast_pos.mpr hs1
        have hlo : ∑ m : Fin fp.s, (-2 : ℝ) ≤ ∑ m : Fin fp.s, Z1 (x m) :=
          Finset.sum_le_sum fun m _ => (hZ1_bd (x m)).1
        have hhi : ∑ m : Fin fp.s, Z1 (x m) ≤ ∑ m : Fin fp.s, (2 : ℝ) :=
          Finset.sum_le_sum fun m _ => (hZ1_bd (x m)).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
        constructor <;> dsimp only [Zblk]
        · rw [le_inv_mul_iff₀ hs_pos]; linarith
        · rw [inv_mul_le_iff₀ hs_pos]; linarith
      have hZblk_mean : probExpect (probProdPi fun _ : Fin fp.s => μ1) Zblk = probExpect μ1 Z1 := by
        have hs_pos : (0 : ℝ) < (fp.s : ℝ) := Nat.cast_pos.mpr hs1
        dsimp only [Zblk]
        rw [probExpect_smul]
        have hsum_exp : probExpect (probProdPi fun _ : Fin fp.s => μ1) (fun x => ∑ m : Fin fp.s, Z1 (x m)) =
            ∑ m : Fin fp.s, probExpect (probProdPi fun _ : Fin fp.s => μ1) (fun x => Z1 (x m)) := by
          unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsum_exp]
        have hcoord : ∀ m : Fin fp.s,
            probExpect (probProdPi fun _ : Fin fp.s => μ1) (fun x => Z1 (x m)) = probExpect μ1 Z1 := fun m => by
          have hmarg : probMap (fun x : Fin fp.s → S.ShotVal k.val => x m)
              (probProdPi fun _ : Fin fp.s => μ1) = μ1 := by
            ext v
            rw [probMap_apply]
            let eM : (Fin fp.s → S.ShotVal k.val) ≃ S.ShotVal k.val × ({m' : Fin fp.s // m' ≠ m} → S.ShotVal k.val) :=
              { toFun := fun x => (x m, fun m' => x m'.1)
                invFun := fun p j => if h : j = m then p.1 else p.2 ⟨j, h⟩
                left_inv := fun x => funext fun j => by by_cases h : j = m <;> simp [h]
                right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
            rw [Finset.sum_filter, ← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single v]
            · simp only [eM, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
              have hprod_split : ∀ r : {m' : Fin fp.s // m' ≠ m} → S.ShotVal k.val,
                  (probProdPi (fun _ : Fin fp.s => μ1) (fun j => if h : j = m then v else r ⟨j, h⟩) : ℝ) =
                    (μ1 v : ℝ) * ∏ m' : {m' : Fin fp.s // m' ≠ m}, (μ1 (r m') : ℝ) := fun r => by
                rw [probProdPi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
                simp only [↓reduceDIte]
                congr 1
                refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
                  (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
              simp_rw [hprod_split, ← Finset.mul_sum]
              rw [← Fintype.prod_sum (fun (_ : {m' : Fin fp.s // m' ≠ m}) (a : S.ShotVal k.val) => (μ1 a : ℝ))]
              simp [μ1.normalized]
            · intro a _ ha; refine Finset.sum_eq_zero fun r _ => by simp [eM, ha]
            · simp
          calc probExpect (probProdPi fun _ : Fin fp.s => μ1) (fun x => Z1 (x m))
              = probExpect (probMap (fun x : Fin fp.s → S.ShotVal k.val => x m)
                  (probProdPi fun _ : Fin fp.s => μ1)) Z1 := (probExpect_map _ _ _).symm
            _ = probExpect μ1 Z1 := by rw [hmarg]
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hs_pos.ne']
      have havg_eq : ∀ y : S.StepOut k.val,
          2 * S.u k * S.stepReadout k y i = (fp.B : ℝ)⁻¹ * ∑ b : Fin fp.B, Zblk (eArr y b) := fun y => by
        rw [freshFeedbackSpec_two_u_stepReadout tests (X : ℝ) η k hBpos0 y i]
        dsimp only [Zblk, Z1, eArr, Equiv.coe_fn_mk]
        rw [← Equiv.sum_comp eBS.symm, Fintype.sum_prod_type, ← Finset.mul_sum]
        have hBn : (S.B_nat k.val : ℝ) = (fp.s : ℝ) * (fp.B : ℝ) := by exact_mod_cast hBnat0
        rw [hBn, _root_.mul_inv_rev]
        ring
      have hrew : probEvent (probProdPi fun _ : Fin (S.B_nat k.val) => μ1)
          (fun y => C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2) =
          probEvent (probProdPi fun _ : Fin fp.B => probProdPi fun _ : Fin fp.s => μ1)
            (fun g => C_ab * L_ab / (fp.B : ℝ) < ((fp.B : ℝ)⁻¹ * ∑ b : Fin fp.B, Zblk (g b)) ^ 2) := by
        rw [← hpush, probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [havg_eq y]
      rw [hrew]
      refine hhoeff.1 (fun _ => probProdPi fun _ : Fin fp.s => μ1) (fun _ => Zblk) (fun _ => hZblk_bd) ?_
      simp_rw [hZblk_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hBpos : (0 : ℝ) < (fp.B : ℝ) := Nat.cast_pos.mpr hB1
      rw [inv_mul_cancel_left₀ hBpos.ne']
      exact hmean1
    · -- `k ≥ 1`: `S.B_nat k.val = fp.B`, apply `hhoeff` directly!
      have hBnat1 : S.B_nat k.val = fp.B := by simp [StateIndepFeedbackSpec.B_nat, hk0]; rfl
      have hBpos1 : 0 < S.B_nat k.val := by rw [hBnat1]; exact hB1
      let eB : Fin (S.B_nat k.val) ≃ Fin fp.B := finCongr hBnat1
      let eArr : (Fin (S.B_nat k.val) → S.ShotVal k.val) ≃ (Fin fp.B → S.ShotVal k.val) :=
        { toFun := fun y b => y (eB.symm b)
          invFun := fun g l => g (eB l)
          left_inv := fun y => funext fun l => by simp
          right_inv := fun g => funext fun b => by simp }
      have hpush : probMap eArr (probProdPi fun _ : Fin (S.B_nat k.val) => μ1) =
          probProdPi fun _ : Fin fp.B => μ1 := by
        ext g
        rw [probMap_apply, probProdPi_apply]
        have hfilt : Finset.univ.filter (fun y => eArr y = g) = {eArr.symm g} := by
          ext y; simp [Finset.mem_filter, Finset.mem_singleton, eArr.eq_symm_apply]
        rw [hfilt, Finset.sum_singleton, probProdPi_apply, ← Equiv.prod_comp eB (fun b : Fin fp.B => (μ1 (g b) : ℝ))]
        refine Finset.prod_congr rfl fun l _ => by
          dsimp only [eArr, Equiv.coe_fn_symm_mk]
      have havg_eq : ∀ y : S.StepOut k.val,
          2 * S.u k * S.stepReadout k y i = (fp.B : ℝ)⁻¹ * ∑ b : Fin fp.B, Z1 (eArr y b) := fun y => by
        rw [freshFeedbackSpec_two_u_stepReadout tests (X : ℝ) η k hBpos1 y i]
        dsimp only [Z1, eArr, Equiv.coe_fn_mk]
        have hBn : (S.B_nat k.val : ℝ) = (fp.B : ℝ) := by exact_mod_cast hBnat1
        rw [hBn]
        congr 1
        rw [← Equiv.sum_comp eB.symm]
      have hrew : probEvent (probProdPi fun _ : Fin (S.B_nat k.val) => μ1)
          (fun y => C_ab * L_ab / (fp.B : ℝ) < (2 * S.u k * S.stepReadout k y i) ^ 2) =
          probEvent (probProdPi fun _ : Fin fp.B => μ1)
            (fun g => C_ab * L_ab / (fp.B : ℝ) < ((fp.B : ℝ)⁻¹ * ∑ b : Fin fp.B, Z1 (g b)) ^ 2) := by
        rw [← hpush, probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [havg_eq y]
      rw [hrew]
      refine hhoeff.1 (fun _ => μ1) (fun _ => Z1) (fun _ => hZ1_bd) ?_
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hBpos : (0 : ℝ) < (fp.B : ℝ) := Nat.cast_pos.mpr hB1
      rw [inv_mul_cancel_left₀ hBpos.ne']
      exact hmean1
  -- Induction over `t ≤ fp.g * rotStep fp.r 1 + 1` summing conditional abort probabilities!
  have hind : ∀ (t : ℕ) (ht : t ≤ fp.g * WUP.InfoGain.rotStep fp.r 1 + 1),
      probEvent (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
        (fun h => freshAborted S C_ab L_ab t ht h = true) ≤
        (t : ℝ) * ((M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)))) := by
    intro t
    induction t with
    | zero =>
        intro ht
        rw [probEvent_eq_expect]
        have hz : probExpect (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel 0)
            (fun _ => if (false : Bool) = true then (1 : ℝ) else 0) = 0 := by
          unfold probExpect; simp
        simpa [freshAborted] using hz.le
    | succ t ih =>
        intro ht
        have hprev_le := ih (Nat.le_of_succ_le ht)
        have hstep_eq : probEvent (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel (t + 1))
            (fun x => freshAborted S C_ab L_ab (t + 1) ht x = true) =
            probExpect (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
              (fun h => probExpect ((S.toFeedbackProtocol ω).stepKernel t h)
                (fun y => if freshAborted S C_ab L_ab (t + 1) ht (h, y) = true then (1 : ℝ) else 0)) := by
          rw [probEvent_eq_expect]
          refine Eq.trans ?_ ((probExpect_bind (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
            ((S.toFeedbackProtocol ω).stepKernel t)
            (fun x : WUP.FeedbackInfo.DepPrefix S.StepOut t × S.StepOut t =>
              if freshAborted S C_ab L_ab (t + 1) ht x = true then (1 : ℝ) else 0)).trans ?_)
          · unfold probExpect
            refine Finset.sum_congr (congrArg (fun inst => @Finset.univ _ inst) (Subsingleton.elim _ _)) fun x _ => ?_
            exact congrArg₂ (· * ·) rfl (by dsimp only; congr 1)
          · unfold probExpect
            refine Finset.sum_congr rfl fun h _ => ?_
            congr 1
        rw [hstep_eq]
        have hpt : ∀ h : WUP.FeedbackInfo.DepPrefix (S.toFeedbackProtocol ω).StepOut t,
            probExpect ((S.toFeedbackProtocol ω).stepKernel t h)
              (fun y => if freshAborted S C_ab L_ab (t + 1) ht (h, y) = true then (1 : ℝ) else 0) ≤
            (if freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true then (1 : ℝ) else 0) +
              (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := fun h => by
          simp only [freshAborted]
          by_cases hab : freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true
          · simp only [hab, Bool.true_or, ↓reduceIte, probExpect_const]
            have hnn : 0 ≤ (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := by positivity
            linarith
          · have habf : freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = false :=
              Bool.eq_false_iff.mpr hab
            simp only [habf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
            have heq : probExpect ((S.toFeedbackProtocol ω).stepKernel t h)
                (fun y => if freshStepExceeds S C_ab L_ab ⟨t, ht⟩ y = true then (1 : ℝ) else 0) =
                probEvent ((S.toFeedbackProtocol ω).stepKernel t h)
                  (fun y => freshStepExceeds S C_ab L_ab ⟨t, ht⟩ y = true) := by
              rw [probEvent_eq_expect]; congr 1; funext y; congr 1
            rw [heq]
            exact hstep_prob ⟨t, ht⟩ h
        refine (probExpect_mono _ fun h => hpt h).trans ?_
        have hadd := probExpect_add (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
          (fun h : WUP.FeedbackInfo.DepPrefix (S.toFeedbackProtocol ω).StepOut t =>
            if freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true then (1 : ℝ) else 0)
          (fun _ => (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))))
        have hconst := probExpect_const (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
          ((M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))))
        have hsum_eq : probExpect (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
            (fun h => (if freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true then (1 : ℝ) else 0) +
              (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)))) =
            probEvent (WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t)
              (fun h => freshAborted S C_ab L_ab t (Nat.le_of_succ_le ht) h = true) +
              (M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ))) := by
          rw [hadd, hconst, probEvent_eq_expect]
          congr 1; unfold probExpect
          refine Finset.sum_congr rfl fun h _ => ?_
          exact congrArg₂ (· * ·) rfl (by dsimp only; congr 1)
        refine (le_of_eq hsum_eq).trans
          ((add_le_add hprev_le (le_refl ((M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)))))).trans ?_)
        push_cast; linarith
  have hfinal := hind (T + 1) le_rfl
  refine hfinal.trans ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNab_ge : ((T + 1 : ℕ) : ℝ) * (1 / (20 * (M : ℝ) ^ 2 * ξ_stage)) ≤ (N_ab : ℝ) := by
    dsimp only [N_ab]; push_cast
    exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)) (by positivity)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hden : 40 * (M : ℝ) ^ 3 * (N_ab : ℝ) ≥ ((T + 1 : ℕ) : ℝ) * (M : ℝ) * (2 / ξ_stage) := by
    calc 40 * (M : ℝ) ^ 3 * (N_ab : ℝ)
        ≥ 40 * (M : ℝ) ^ 3 * (((T + 1 : ℕ) : ℝ) * (1 / (20 * (M : ℝ) ^ 2 * ξ_stage))) :=
          mul_le_mul_of_nonneg_left hNab_ge (by positivity)
      _ = ((T + 1 : ℕ) : ℝ) * (M : ℝ) * (2 / ξ_stage) := by field_simp [hMpos.ne', hξ.ne']; ring
  have hpos_den : 0 < 40 * (M : ℝ) ^ 3 * (N_ab : ℝ) := by positivity
  have hrew : ((T + 1 : ℕ) : ℝ) * ((M : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)))) =
      (((T + 1 : ℕ) : ℝ) * (M : ℝ)) / (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)) := by ring
  rw [hrew, div_le_iff₀ hpos_den]
  calc ((T + 1 : ℕ) : ℝ) * (M : ℝ)
      = (ξ_stage / 2) * (((T + 1 : ℕ) : ℝ) * (M : ℝ) * (2 / ξ_stage)) := by field_simp [hξ.ne']
    _ ≤ (ξ_stage / 2) * (40 * (M : ℝ) ^ 3 * (N_ab : ℝ)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- Uniform pre-abort LCU scale bound `t_scale ≤ t_max` from `hoeffding_abort_threshold_bound` Part 3! -/
lemma freshFeedback_preabort_tscale_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) {q X : ℕ} (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (tests : Fin M → QuantumTest d) {ξ_stage : ℝ} (_hξ : 0 < ξ_stage)
    (k : Fin ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
      WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).r 1 + 1))
    (h : WUP.FeedbackInfo.DepPrefix (freshFeedbackSpec tests (X : ℝ) (1 / (64 * (q : ℝ))) 1).StepOut k.val)
    (hab : freshAborted (freshFeedbackSpec tests (X : ℝ) (1 / (64 * (q : ℝ))) 1)
      (max 256 (4 * (2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)) ^ 2))
      (paperLog ((M * (((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).g *
        (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).s + 1) *
        max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊) : ℕ) : ℝ))
      k.val (Nat.le_of_lt k.isLt) h = false) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let y_past := S.yPastOfPrefix (Nat.le_of_lt k.isLt) h
    let y_ext : Fin (T + 1) → Fin M → ℝ :=
      fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
    let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1) y_ext k
    let uk : ℝ := WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true k
    let v : Fin M → ℝ := fun i => if k.val = 0 then 0 else 32 * uk * (cHat i - 1 / 4)
    (uk / 2) * ∑ i : Fin M, (|v i| + 1) ≤
      ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
        Real.sqrt (C_ab * L_ab) + 9) := by
  intro η fp T N_ab c_μ C_ab L_ab S y_past y_ext cHat uk v
  obtain ⟨_, hg1, hgr, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hu_bds := freshStepU_mul_sqrtB_le hq2 hX2 k
  by_cases hk0 : k.val = 0
  · simp only [v, hk0, ↓reduceIte, abs_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) := by positivity
    nlinarith [hu_bds.1, hu_bds.2.1]
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hN_ab1 : 1 ≤ N_ab := Nat.mul_pos (Nat.succ_pos T) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hhoeff := hoeffding_abort_threshold_bound (M := M) (N := N_ab) (s := fp.B)
      hM hN_ab1 hB1 (by positivity : 0 ≤ c_μ) (le_max_right _ _) (le_max_left _ _)
    let a_vec : Fin k.val → ℝ := fun l =>
      WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp fp.r fp.g 1) k ⟨l.val, lt_trans l.isLt k.isLt⟩
    let u_vec : Fin k.val → ℝ := fun l =>
      WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true ⟨l.val, lt_trans l.isLt k.isLt⟩
    have ha_sum : ∑ l : Fin k.val, |a_vec l| ≤ 2 * (fp.B : ℝ) := by
      have hrot := WUP.InfoGain.rotp_coeff_l1_bound hg1 hgr zero_lt_one le_rfl k hk_pos
      have hbij : ∑ l : Fin k.val, |a_vec l| =
          ∑ l ∈ Finset.univ.filter (· < k), |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp fp.r fp.g 1) k l| := by
        refine Finset.sum_bij (fun l _ => ⟨l.val, lt_trans l.isLt k.isLt⟩)
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hs_le_B : (WUP.InfoGain.rotStep fp.r 1 : ℝ) ≤ (fp.B : ℝ) := by
        change (fp.s : ℝ) ≤ (fp.B : ℝ)
        have h1 : WUP.FeedbackInfo.freshEngineLambda * (fp.s : ℝ) ≤ (fp.B : ℝ) := Nat.le_ceil _
        have hΛ := freshEngineLambda_ge_one
        nlinarith [Nat.cast_nonneg (α := ℝ) fp.s]
      exact hrot.trans (by linarith)
    have hu_ratio : ∀ l : Fin k.val, a_vec l ≠ 0 → 0 < u_vec l ∧ uk ≤ 2 * u_vec l := fun l hne =>
      rotp_freshStepU_ratio_le_two hq2 hX2 k ⟨l.val, lt_trans l.isLt k.isLt⟩ hk_pos l.isLt hne
    have hno_ab : ∀ l i, (2 * u_vec l * y_past l i) ^ 2 ≤ C_ab * L_ab / (fp.B : ℝ) :=
      freshAborted_false_bound S C_ab L_ab k.val (Nat.le_of_lt k.isLt) h hab
    have hpred_eq : ∀ i : Fin M, cHat i = ∑ l : Fin k.val, a_vec l * y_past l i := fun i => by
      dsimp only [cHat, WUP.InfoGain.pathPred]
      refine (Finset.sum_bij (fun l _ => ⟨l.val, lt_trans l.isLt k.isLt⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by injection h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun l _ => by dsimp only [a_vec, y_ext]; simp [l.isLt])).symm
    have hmain := (hhoeff.2.2 a_vec u_vec y_past hu_bds.1.le (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      ha_sum hu_ratio hno_ab hu_bds.2.2).2
    have hv_eq : ∀ i, v i = 32 * uk * ((∑ l : Fin k.val, a_vec l * y_past l i) - 1 / 4) := fun i => by
      dsimp only [v]; simp only [hk0, ↓reduceIte, hpred_eq i]
    simp_rw [hv_eq]
    refine hmain.trans ?_
    have hu2 : uk ^ 2 ≤ 1 := by nlinarith [hu_bds.1, hu_bds.2.1]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith [hu_bds.2.1]) hM0

end FreshAbortBounds

/-! ## Section 2: Concrete Compiled One-Shot Shared-QSVT Protocol (`compiledFreshShotCosted`) -/

section CompiledFreshShot

open scoped Matrix.Norms.L2Operator

/-- Reindex equivalence `weakMeas1CopyPOVM` when `m₁ = m₂` (used for `M * 1 = M`). -/
lemma weakMeas1CopyPOVM_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂) {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R₁ : Fin m₁ → HermitianMat d ℂ) (R₂ : Fin m₂ → HermitianMat d ℂ)
    (hR : ∀ i : Fin m₁, R₁ i = R₂ (finCongr hm i)) (u₁ u₂ : ℝ) (hu : u₁ = u₂) (ω : MState d) :
    probMap (Equiv.piCongrLeft' (fun _ => Qubit) (finCongr hm))
      ((weakMeas1CopyPOVM F R₁ u₁).measure ω) =
    (weakMeas1CopyPOVM F R₂ u₂).measure ω := by
  subst hm; subst hu
  have hReq : R₁ = R₂ := funext fun i => hR i
  subst hReq
  ext y
  rw [probMap_apply]
  have hfilt : Finset.univ.filter (fun z : QubitVec m₁ =>
      Equiv.piCongrLeft' (fun _ => Qubit) (finCongr rfl) z = y) = {y} := by
    ext z; simp [Finset.mem_filter, Finset.mem_singleton]
  rw [hfilt, Finset.sum_singleton]

/-- Pull back a `POVM Y (QubitVec M × d)` by the `|+⟩^M` preparation isometry `ψ ↦ |+⟩^M ⊗ ψ`
    (`H^{⊗ M}` on `|0⟩^M`). -/
def prepPlusPullbackPOVM {M : ℕ} {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM Y (QubitVec M × d)) : POVM Y d :=
  let K₀ : Matrix (QubitVec M × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll M).vec p.1 else 0
  have hK0K0 : K₀ᴴ * K₀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have hinner : ∀ z : QubitVec M,
          ∑ w : d, star (if w = x then (ketPlusAll M).vec z else 0) *
            (if w = x then (ketPlusAll M).vec z else 0) =
          star ((ketPlusAll M).vec z) * (ketPlusAll M).vec z := fun z => by
        rw [Finset.sum_eq_single x]; · simp
        · intro w _ hw; simp [hw]
        · simp
      simp_rw [hinner]
      simp only [↓reduceIte]
      have h1 : ∀ z : QubitVec M, star ((ketPlusAll M).vec z) * (ketPlusAll M).vec z =
          ((‖(ketPlusAll M).vec z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum]
      exact_mod_cast (ketPlusAll M).normalized'
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hwx : w = x
      · subst hwx; simp [hxy]
      · simp [hwx]
  let M_of : Y → HermitianMat d ℂ := fun y =>
    ⟨K₀ᴴ * (Λ.mats y).mat * K₀, by
      show (K₀ᴴ * (Λ.mats y).mat * K₀)ᴴ = K₀ᴴ * (Λ.mats y).mat * K₀
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (Λ.mats y).H, Matrix.mul_assoc]⟩
  { mats := M_of
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff]
      simpa [M_of, Matrix.conjTranspose_conjTranspose] using
        (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).mul_mul_conjTranspose_same K₀ᴴ
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, M_of y).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : (∑ y : Y, K₀ᴴ * (Λ.mats y).mat * K₀) =
          K₀ᴴ * (∑ y : Y, (Λ.mats y).mat) * K₀ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      have hnorm : (∑ y : Y, (Λ.mats y).mat) = 1 := by
        simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using congrArg HermitianMat.mat Λ.normalized
      change (∑ y : Y, K₀ᴴ * (Λ.mats y).mat * K₀) = 1
      rw [hsum, hnorm, Matrix.mul_one, hK0K0] }

lemma prepPlusPullbackPOVM_measure {M : ℕ} {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM Y (QubitVec M × d)) (ω : MState d) :
    (prepPlusPullbackPOVM Λ).measure ω = Λ.measure ((MState.pure (ketPlusAll M)) ⊗ᴹ ω) := by
  let K₀ : Matrix (QubitVec M × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll M).vec p.1 else 0
  have hKωK : K₀ * ω.m * K₀ᴴ = ((MState.pure (ketPlusAll M)) ⊗ᴹ ω).m := by
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change ((ketPlusAll M).vec z₁ * ω.m x₁ x₂) * star ((ketPlusAll M).vec z₂) =
          ((ketPlusAll M).vec z₁ * star ((ketPlusAll M).vec z₂)) * ω.m x₁ x₂
        ring
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  ext y
  change Complex.re (((prepPlusPullbackPOVM Λ).mats y).mat * ω.m).trace =
    Complex.re ((Λ.mats y).mat * ((MState.pure (ketPlusAll M)) ⊗ᴹ ω).m).trace
  dsimp only [prepPlusPullbackPOVM]
  congr 1
  change (K₀ᴴ * (Λ.mats y).mat * K₀ * ω.m).trace = _
  rw [← hKωK]
  calc (K₀ᴴ * (Λ.mats y).mat * K₀ * ω.m).trace
      = (K₀ᴴ * ((Λ.mats y).mat * K₀ * ω.m)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * K₀ * ω.m * K₀ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((Λ.mats y).mat * (K₀ * ω.m * K₀ᴴ)).trace := by simp only [Matrix.mul_assoc]

private lemma cleanSim_vec_err_of_liftRef {W d_sys : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d_sys] [DecidableEq d_sys]
    (W_sim : Matrix (W × d_sys) (W × d_sys) ℂ)
    (U_id : Matrix d_sys d_sys ℂ) {ξ : ℝ}
    (herr : ∀ (ψ : EuclideanSpace ℂ (d_sys × PUnit)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) W_sim) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) U_id) ψ)‖ ≤ ξ) :
    ∀ ψ : EuclideanSpace ℂ d_sys, ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (W × d_sys) := WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) W_sim φ_in
      let φ_i : EuclideanSpace ℂ (W × d_sys) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ := by
  intro ψ hψ φ_in φ_c φ_i
  let ψ_ref : EuclideanSpace ℂ (d_sys × PUnit) := WithLp.toLp 2 (fun p => ψ.ofLp p.1)
  have hψ_ref : ‖ψ_ref‖ = 1 := by
    have hsq : ‖ψ_ref‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_unique]
    rw [hψ, one_pow] at hsq
    have hnn : 0 ≤ ‖ψ_ref‖ := norm_nonneg _
    nlinarith only [hsq, hnn]
  have h1 := herr ψ_ref hψ_ref
  have hnorm_eq : ‖φ_c - φ_i‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) W_sim) (embedClean ψ_ref) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) U_id) ψ_ref)‖ := by
    have hsq : ‖φ_c - φ_i‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) W_sim) (embedClean ψ_ref) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) U_id) ψ_ref)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_unique]
      congr 2
      change φ_c.ofLp (w, x) - φ_i.ofLp (w, x) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) W_sim) (embedClean ψ_ref)).ofLp (w, (x, PUnit.unit)) -
          (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) U_id) ψ_ref)).ofLp (w, (x, PUnit.unit))
      congr 1
      · simp only [φ_c, φ_in, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftWorkRef, embedClean,
          Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ↓reduceIte, ψ_ref]
      · by_cases hw : w = 0
        · simp only [φ_i, hw, ↓reduceIte, embedClean, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            liftRef, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ψ_ref]
        · simp [φ_i, hw, embedClean]
    have hnn1 : 0 ≤ ‖φ_c - φ_i‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := PUnit) W_sim) (embedClean ψ_ref) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := PUnit) U_id) ψ_ref)‖ := norm_nonneg _
    nlinarith only [hsq, hnn1, hnn2]
  exact hnorm_eq.le.trans h1

/-- Concrete clean-simulated one-shot POVM for step `k` of `freshFeedbackSpec`, with uniform
    mixed-state TV error `≤ ξ_shot` whenever `t_scale ≤ t_max`! -/
theorem compiledFreshShotPOVM_exists {M : ℕ} {W_anc d : Type} [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc]
    [Fintype d] [DecidableEq d] {D : ℕ} [NeZero D]
    (hM : 1 ≤ M)
    (V : Fin M → Matrix ((W_anc × Fin D) × d) ((W_anc × Fin D) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (acc : Fin M → Fin D → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0)
    (tests : Fin M → QuantumTest d)
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • compiledEffect (b := 0) V hV acc i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • compiledEffect (b := 0) V hV acc i)
    {u : ℝ} (hu : 0 < u) (isZero : Bool) (cHat : Fin M → ℝ)
    {t_max ξ_shot : ℝ} (_ht_pos : 0 < t_max) (hξ : 0 < ξ_shot) (hξ1 : ξ_shot < 1)
    (ht_le : (u / 2) * ∑ i : Fin M, (|(if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4))| + 1) ≤ t_max) :
    let F : HermitianMat d ℂ := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    let R_rep := WUP.FeedbackInfo.repTestsR (N := 1) tests
    ∃ Λ_comp : POVM (QubitVec (M * 1)) d,
      ∀ ω : MState d,
        tvDist (Λ_comp.measure ω) ((weakMeas1CopyPOVM F R_rep (u / Real.sqrt (1 : ℕ))).measure ω) ≤ ξ_shot := by
  intro F R_rep
  let E := fun i => compiledEffect (b := 0) V hV acc i
  have : NeZero M := ⟨by omega⟩
  let v : Fin M → ℝ := fun i => if isZero then 0 else 32 * u * (cHat i - 1 / 4)
  let t_scale : ℝ := (u / 2) * ∑ i : Fin M, (|v i| + 1)
  have ht_scale_pos : 0 < t_scale := by
    have hsum : (0 : ℝ) < ∑ i : Fin M, (|v i| + 1) := by
      calc (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        _ = ∑ _i : Fin M, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin M, (|v i| + 1) := Finset.sum_le_sum fun i _ => by linarith [abs_nonneg (v i)]
    exact mul_pos (by linarith) hsum
  let U_E := fun i => effectBlockEnc V acc true i
  have hUE_u : ∀ i, U_E i ∈ Matrix.unitaryGroup (EffectAnc W_anc (Fin D) 0 × d) ℂ :=
    fun i => effectBlockEnc_unitary V hV acc true i
  have hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat :=
    fun i => effectBlockEnc_true_zeroBlock V hV acc hacc i
  obtain ⟨U_H, hUH_be⟩ := lcu_shared_qsvt_blockEncoding (by omega : 0 < M) hu v E U_E hUE_u hUE_zb
  -- Rescale `sharedQSVTHam u v E` by `t_scale` so `unitaryEvol H_norm t_scale = unitaryEvol H_shared 1`!
  let H_shared : HermitianMat (QubitVec M × d) ℂ := sharedQSVTHam u v E
  let H_norm : HermitianMat (QubitVec M × d) ℂ := (t_scale⁻¹) • H_shared
  have hUH_norm : IsBlockEncoding U_H H_norm.mat 1 0 := by
    refine ⟨hUH_be.1, ?_⟩
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUH_be.2)
    have hzb : zeroBlock U_H = H_norm.mat := by
      have h1 : (t_scale : ℂ) • zeroBlock U_H = H_shared.mat := by
        ext p q
        have hpq := congrFun₂ h0.symm p q
        simpa [t_scale, H_shared, sharedQSVTHam, Matrix.sum_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply] using hpq
      have h2 := congrArg (fun X => ((t_scale⁻¹ : ℝ) : ℂ) • X) h1
      simp only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_scale_pos.ne',
        Complex.ofReal_one, one_smul] at h2
      rw [h2]
      ext p q
      simp [H_norm, Complex.real_smul]
    rw [Complex.ofReal_one, one_smul, hzb, sub_self, norm_zero]
  have hUH_zb : zeroBlock U_H = H_norm.mat := by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUH_norm.2)
    simpa [Complex.ofReal_one, one_smul] using h0.symm
  let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
  let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
  have hr_ge : 2 * |t_scale| ≤ (r_seg : ℝ) := by
    have ht_le' : t_scale ≤ t_max := ht_le
    rw [abs_of_pos ht_scale_pos]
    exact (by linarith [ht_le'] : 2 * t_scale ≤ 2 * t_max).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
  have hm_ge : 2 * Real.logb 2 (4 * (r_seg : ℝ) / (ξ_shot / 2)) ≤ (2 : ℝ) * (m_tay : ℝ) := by
    have harg : 4 * (r_seg : ℝ) / (ξ_shot / 2) ≤ 32 * (r_seg : ℝ) / ξ_shot := by
      have hrew : 4 * (r_seg : ℝ) / (ξ_shot / 2) = 8 * (r_seg : ℝ) / ξ_shot := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r_seg]) hξ.le
    have hlog : Real.logb 2 (4 * (r_seg : ℝ) / (ξ_shot / 2)) ≤ (m_tay : ℝ) := by
      have hpow_nat : ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊ ≤ 2 ^ m_tay :=
        (Nat.le_pow_clog (by norm_num : 1 < 2) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      have hpow_r : (⌈32 * (r_seg : ℝ) / ξ_shot⌉₊ : ℝ) ≤ (2 : ℝ) ^ m_tay := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hpow_nat
      have hpow : 4 * (r_seg : ℝ) / (ξ_shot / 2) ≤ (2 : ℝ) ^ m_tay :=
        harg.trans ((Nat.le_ceil _).trans hpow_r)
      have hrpos : (0 : ℝ) < (r_seg : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      simpa [Real.rpow_natCast] using hpow
    linarith
  have hm_ge' : 2 * Real.logb 2 (4 * (r_seg : ℝ) / (ξ_shot / 2)) ≤ ((2 * m_tay : ℕ) : ℝ) := by
    simpa [Nat.cast_mul] using hm_ge
  suffices ∀ (r_sim m_sim : ℕ), 1 ≤ r_sim → 2 * |t_scale| ≤ (r_sim : ℝ) →
      2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_shot / 2)) ≤ (m_sim : ℝ) →
      ∃ Λ_comp : POVM (QubitVec (M * 1)) d,
        ∀ ω : MState d,
          tvDist (Λ_comp.measure ω) ((weakMeas1CopyPOVM F R_rep (u / Real.sqrt (1 : ℕ))).measure ω) ≤ ξ_shot from
    this r_seg (2 * m_tay) (le_max_left 1 _) hr_ge hm_ge'
  intro r_sim m_sim hr1 hr_ge_s hm_ge_s
  let W_sim := cleanSimUnitary U_H t_scale r_sim m_sim
  obtain ⟨hW_u, hW_err⟩ := clean_sim_general_anc_of_ge U_H hUH_be.1 H_norm hUH_zb t_scale
    (by positivity : 0 < ξ_shot / 2) (by linarith : ξ_shot / 2 < 1) hr1 hr_ge_s hm_ge_s
  let Λ_sim : POVM (QubitVec M) (QubitVec M × d) := cleanSimPOVM W_sim hW_u (probeYPOVM M d)
  let Λ_M : POVM (QubitVec M) d := prepPlusPullbackPOVM Λ_sim
  let eQ : QubitVec (M * 1) ≃ QubitVec M := Equiv.piCongrLeft' (fun _ => Qubit) (finCongr (Nat.mul_one M))
  let Λ_comp : POVM (QubitVec (M * 1)) d := reindexPOVM eQ Λ_M
  refine ⟨Λ_comp, fun ω => ?_⟩
  -- Relate `Λ_comp.measure ω` to `Λ_M.measure ω` and ideal `weakMeas1CopyPOVM` via `eQ`!
  have hcomp_push : probMap eQ (Λ_comp.measure ω) = Λ_M.measure ω := by
    ext y
    rw [probMap_apply]
    have hfilt : Finset.univ.filter (fun z : QubitVec (M * 1) => eQ z = y) = {eQ.symm y} := by
      ext z; simp [Finset.mem_filter, Finset.mem_singleton, eQ.eq_symm_apply]
    rw [hfilt, Finset.sum_singleton, reindexPOVM_measure]; simp
  have hid_push : probMap eQ ((weakMeas1CopyPOVM F R_rep (u / Real.sqrt (1 : ℕ))).measure ω) =
      (weakMeas1CopyPOVM F (fun i => (tests i).R) u).measure ω := by
    refine weakMeas1CopyPOVM_congr (Nat.mul_one M) F R_rep (fun i => (tests i).R) ?_ _ _ (by simp) ω
    intro p
    dsimp only [R_rep, WUP.FeedbackInfo.repTestsR]
    congr 2
    ext
    change p.val / 1 = p.val
    exact Nat.div_one p.val
  have htv_eq : tvDist (Λ_comp.measure ω) ((weakMeas1CopyPOVM F R_rep (u / Real.sqrt (1 : ℕ))).measure ω) =
      tvDist (Λ_M.measure ω) ((weakMeas1CopyPOVM F (fun i => (tests i).R) u).measure ω) := by
    rw [← hcomp_push, ← hid_push]
    unfold tvDist
    congr 1
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hpm : ∀ μ : ProbDistribution (QubitVec (M * 1)), (probMap eQ μ (eQ z) : ℝ) = (μ z : ℝ) := fun μ => by
      rw [probMap_apply]
      have hf : Finset.univ.filter (fun w => eQ w = eQ z) = {z} := by
        ext w; simp [Finset.mem_filter, Finset.mem_singleton]
      rw [hf, Finset.sum_singleton]
    rw [hpm, hpm]
  rw [htv_eq]
  -- Match ideal `weakMeas1CopyPOVM` with `unitaryEvol H_norm t_scale` via global phase invariance!
  have hEvol_scale : unitaryEvol H_norm t_scale = unitaryEvol H_shared 1 := by
    unfold unitaryEvol
    congr 1
    ext p q
    simp only [H_norm, Matrix.smul_apply, Complex.ofReal_one, mul_one, smul_eq_mul]
    have ht_ne : (t_scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_scale_pos.ne'
    change (-Complex.I * (t_scale : ℂ)) * (((t_scale⁻¹ : ℝ) : ℂ) * H_shared.mat p q) =
      -Complex.I * H_shared.mat p q
    push_cast
    field_simp [ht_ne]
  have hid_eq : (weakMeas1CopyPOVM F (fun i => (tests i).R) u).measure ω =
      (probeYPOVM M d).measure (mstateConj (unitaryEvol H_norm t_scale) (unitaryEvol_unitary H_norm t_scale)
        ((MState.pure (ketPlusAll M)) ⊗ᴹ ω)) := by
    have hm_eq : mstateConj (unitaryEvol H_norm t_scale) (unitaryEvol_unitary H_norm t_scale)
        ((MState.pure (ketPlusAll M)) ⊗ᴹ ω) =
        mstateConj (unitaryEvol H_shared 1) (unitaryEvol_unitary H_shared 1)
          ((MState.pure (ketPlusAll M)) ⊗ᴹ ω) := by
      apply MState.ext_m
      simp [mstateConj, hEvol_scale]
    rw [weakMeas1CopyPOVM_measure, hm_eq]
    unfold weakMeasState
    have hH_eq := weakMeasH_of_effects_eq_sharedQSVT E tests hR hD u isZero cHat
    have h1 := unitaryEvol_add_smul_one_measure_eq H_shared
      (if isZero then 0 else -16 * u ^ 2 * ∑ i : Fin M, (cHat i) ^ 2) 1 (probeYPOVM M d)
      ((MState.pure (ketPlusAll M)) ⊗ᴹ ω)
    rw [← hH_eq] at h1
    exact h1
  rw [hid_eq]
  dsimp only [Λ_M]
  rw [prepPlusPullbackPOVM_measure]
  have hvec_err := cleanSim_vec_err_of_liftRef W_sim (unitaryEvol H_norm t_scale)
    (fun ψ hψ => hW_err (ref := PUnit) ψ hψ)
  exact (cleanSimPOVM_tvDist_le W_sim hW_u (unitaryEvol H_norm t_scale) (unitaryEvol_unitary H_norm t_scale)
    (probeYPOVM M d) (by positivity) hvec_err ((MState.pure (ketPlusAll M)) ⊗ᴹ ω)).trans (by linarith)

end CompiledFreshShot

/-! ## Section 3: Concrete Compiled Fresh Peeling Stage (`compiledFreshStageCosted`) -/

section CompiledFreshStage

open scoped Matrix.Norms.L2Operator

/-- Explicit numerical upper bound `freshEngineLambda + 16 ≤ 2^60` (using `Real.exp 1 < 3`). -/
lemma freshEngineLambda_add_le_pow60 :
    WUP.FeedbackInfo.freshEngineLambda + 16 ≤ (2 : ℝ) ^ (60 : ℕ) := by
  norm_num [WUP.FeedbackInfo.freshEngineLambda]

open Classical in
/-- Concrete compiled fresh-inputs peeling stage `CostedBatchProtocol` on `Fin K → QubitVec n`,
    with ZERO undischarged TV hypotheses and full per-step executed gate/oracle/bit-op/qubit accounting! -/
def compiledFreshStageCosted {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (_hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (PeelingSigns M) 1 :=
  if hξ1 : 1 ≤ ξ_stage then
    .halt σ 0 0
  else
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let u_star := WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    have hB_tot_pos : 0 < B_tot := by
      obtain ⟨_, hg1, _, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
      positivity
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    have hξ_shot_pos : 0 < ξ_shot := by positivity
    have hξ_shot_lt1 : ξ_shot < 1 := by
      have hξlt : ξ_stage < 1 := lt_of_not_ge hξ1
      have hB1r : (1 : ℝ) ≤ (B_tot : ℝ) := by exact_mod_cast hB_tot_pos
      dsimp only [ξ_shot]
      rw [div_lt_one (by positivity)]; linarith
    have ht_max_pos : 0 < t_max := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hnn : 0 ≤ 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) := by positivity
      dsimp only [t_max]; nlinarith
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let shotGates : ℕ := 10 * r_seg * m_tay * (2 * perCallGates + 16 * M) + M
    let shotOracles : ℕ := 10 * r_seg * m_tay * (2 * perCallOracles)
    let shotBitOps : ℕ := M * (fp.kX + fp.aStar + fp.g + T + 4)
    let shotLiveQubits : ℕ := n * K + M + auxQubits + Nat.clog 2 (2 * M) + 2 * Nat.clog 2 (2 * m_tay + 1) + 4
    let postBitOps : ℕ := M * (T + 2)
    let defaultShot : ∀ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), S.ShotVal j.val :=
      fun j q_idx => (false, ⟨0, S.hM_shot j.val q_idx⟩)
    let compShot : (j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1)) → (Fin j.val → Fin M → ℝ) →
        CostedBatchProtocol (Fin K → QubitVec n) (S.ShotVal j.val) 1 := fun j y_past =>
      let y_ext : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) → Fin M → ℝ :=
        fun l i => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i else 0
      let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1) y_ext j
      let uk : ℝ := WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j
      let isZero : Bool := decide (j.val = 0)
      let v : Fin M → ℝ := fun i => if isZero then 0 else 32 * uk * (cHat i - 1 / 4)
      let Λ_comp : POVM (QubitVec (M * 1)) (Fin K → QubitVec n) :=
        if ht_ok : (uk / 2) * ∑ i : Fin M, (|v i| + 1) ≤ t_max then
          (compiledFreshShotPOVM_exists hM V hV (stageAccTable z p_mid Δ k σ)
            (stageAccTable_le_one z p_mid Δ k σ) tests
            (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1)
            (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).2)
            (freshStepU_mul_sqrtB_le hq2 hX2 j).1 isZero cHat ht_max_pos hξ_shot_pos hξ_shot_lt1 ht_ok).choose
        else
          { mats := fun y => if y = Classical.arbitrary (QubitVec (M * 1)) then 1 else 0
            nonneg := fun y => by
              by_cases hy : y = Classical.arbitrary (QubitVec (M * 1))
              · simp only [hy, ↓reduceIte]; exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
              · simp only [hy, ↓reduceIte]; exact le_rfl
            normalized := by
              rw [Finset.sum_ite_eq' Finset.univ (Classical.arbitrary (QubitVec (M * 1)))
                (fun _ => (1 : HermitianMat (Fin K → QubitVec n) ℂ))]
              simp }
      let Λ_prod : POVM (QubitVec (M * 1) × S.CellType j.val) (Fin K → QubitVec n) :=
        prodClassicalPOVM Λ_comp (S.cellDist j.val)
      let e : Fin (Fintype.card (QubitVec (M * 1) × S.CellType j.val)) ≃ QubitVec (M * 1) × S.CellType j.val :=
        (Fintype.equivFin _).symm
      have : Nonempty (QubitVec (M * 1) × S.CellType j.val) :=
        ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
      CostedBatchProtocol.step 1 le_rfl (Fintype.card (QubitVec (M * 1) × S.CellType j.val)) Fintype.card_pos
        (singleCopyPOVM (reindexPOVM e Λ_prod))
        shotGates shotOracles shotBitOps shotLiveQubits
        (fun idx =>
          let p := e idx
          .halt (fun q_idx => (S.decode j.val p.1 q_idx, p.2 q_idx)) 0 shotLiveQubits)
    CostedBatchProtocol.costedMap (nextPeelingSigns σ) M 0
      (compiledFeedbackEstCosted S u_star (freshAborted S C_ab L_ab) defaultShot compShot postBitOps)

/-- Exact copy bound of `compiledFreshStageCosted` matching `freshL2EngineSpec_of_feedbackInfo`. -/
theorem compiledFreshStageCosted_copies_real_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hC := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hPL := paperLog_ge_one (X : ℝ)
    positivity
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have h1 := CostedBatchProtocol.costedMap_transcriptCopies_le (nextPeelingSigns σ) M 0 _
      (compiledFeedbackEstCosted_copies_le _ _ _ _ _ _ fun j yp τ' => by
        rcases τ' with ⟨idx, ⟨⟩⟩; exact le_rfl) τ
    have h1r : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ((WUP.FeedbackInfo.freshEngineNumCopies (X : ℝ) (1 / (64 * (q : ℝ))) 1 true : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    refine h1r.trans ?_
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
      0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
      (by exact_mod_cast hXM) (by exact_mod_cast hX2)
      (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
      (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
    refine hthm.trans ?_
    have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
      rw [one_mul, one_div, inv_inv]
    rw [hinv]
    have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have := paperLog_ge_one (X : ℝ); positivity
    have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
      le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hC hfac
    simpa [mul_assoc, paperLog] using hmul

/-- **UNIFORM BORN-RULE TV DISCHARGE (ZERO TV HYPOTHESES!):**
    For EVERY `K`-copy block state `ω : MState (Fin K → QubitVec n)`,
    `tvDist (compiledFreshStageCosted.protocolLaw ω) (idealFreshStage.protocolLaw ω) ≤ ξ_stage`! -/
theorem compiledFreshStageCosted_tvLe {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let eng := freshL2EngineSpec_of_feedbackInfo.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
      (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2)
      (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
      (by exact_mod_cast hXM) (by exact_mod_cast hX2)
      (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          rw [div_le_one (by linarith)]; linarith)
      zero_lt_one le_rfl
    tvDist ((compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).protocolLaw ω)
      ((protoMapOut (nextPeelingSigns σ) eng.proto).protocolLaw ω) ≤ ξ_stage := by
  intro E hE_bd hop eng
  by_cases hξ1 : 1 ≤ ξ_stage
  · exact (tvDist_le_one _ _).trans hξ1
  · let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    obtain ⟨_, hg1, _, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
    have hB_tot_pos : 0 < B_tot := by positivity
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    have hξ_shot_pos : 0 < ξ_shot := by positivity
    have hξ_shot_lt1 : ξ_shot < 1 := by
      have hξlt : ξ_stage < 1 := lt_of_not_ge hξ1
      have hB1r : (1 : ℝ) ≤ (B_tot : ℝ) := by exact_mod_cast hB_tot_pos
      dsimp only [ξ_shot]
      rw [div_lt_one (by positivity)]; linarith
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    have ht_max_pos : 0 < t_max := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hnn : 0 ≤ 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) := by positivity
      dsimp only [t_max]; nlinarith
    unfold compiledFreshStageCosted
    simp only [hξ1, ↓reduceDIte]
    refine (compiledFeedbackEstCosted_map_tvLe S (WUP.FeedbackInfo.freshUStar (X : ℝ) η 1 true)
      (freshAborted S C_ab L_ab) (freshAborted_mono S C_ab L_ab)
      (fun j q_idx => (false, ⟨0, S.hM_shot j.val q_idx⟩))
      _ _ (nextPeelingSigns σ) M (fun _ => ξ_shot) (fun _ => hξ_shot_pos.le) ?_ ω).trans ?_
    · intro j h ω' hab
      let y_past := S.yPastOfPrefix (Nat.le_of_lt j.isLt) h
      have ht_ok := freshFeedback_preabort_tscale_le hM hq2 hX2 tests hξ j h hab
      have ht_ok' : (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j / 2) *
          ∑ i : Fin M, (|(if decide (j.val = 0) = true then (0 : ℝ) else
            32 * WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j *
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j i - 1 / 4))| + 1) ≤
          t_max := by
        simp only [decide_eq_true_eq]
        exact ht_ok
      let Λ_comp : POVM (QubitVec (M * 1)) (Fin K → QubitVec n) :=
        (compiledFreshShotPOVM_exists hM V hV (stageAccTable z p_mid Δ k σ)
          (stageAccTable_le_one z p_mid Δ k σ) tests
          (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1)
          (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).2)
          (freshStepU_mul_sqrtB_le hq2 hX2 j).1 (decide (j.val = 0))
          (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
            (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j)
          ht_max_pos hξ_shot_pos hξ_shot_lt1 ht_ok').choose
      have hΛ_tv : tvDist (Λ_comp.measure ω') ((S.shotPOVM j y_past).measure ω') ≤ ξ_shot := by
        have hspec := (compiledFreshShotPOVM_exists hM V hV (stageAccTable z p_mid Δ k σ)
          (stageAccTable_le_one z p_mid Δ k σ) tests
          (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1)
          (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).2)
          (freshStepU_mul_sqrtB_le hq2 hX2 j).1 (decide (j.val = 0))
          (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
            (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j)
          ht_max_pos hξ_shot_pos hξ_shot_lt1 ht_ok').choose_spec ω'
        have hF_eq : (if decide (j.val = 0) = true then (0 : HermitianMat (Fin K → QubitVec n) ℂ)
            else WUP.FeedbackInfo.feedbackFieldOp tests (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j) 1
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j)) =
            (if j.val = 0 then (0 : HermitianMat (Fin K → QubitVec n) ℂ)
            else WUP.FeedbackInfo.feedbackFieldOp tests (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j) 1
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j)) := by
          simp only [decide_eq_true_eq]
        change tvDist (Λ_comp.measure ω')
          ((weakMeas1CopyPOVM
            (if j.val = 0 then (0 : HermitianMat (Fin K → QubitVec n) ℂ)
              else WUP.FeedbackInfo.feedbackFieldOp tests (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j) 1
                (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                  (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j))
            (WUP.FeedbackInfo.repTestsR (N := 1) tests)
            (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j / Real.sqrt (1 : ℕ))).measure ω') ≤ ξ_shot
        rw [← hF_eq]
        exact hspec
      let e : Fin (Fintype.card (QubitVec (M * 1) × S.CellType j.val)) ≃ QubitVec (M * 1) × S.CellType j.val :=
        (Fintype.equivFin _).symm
      let dec : QubitVec (M * 1) × S.CellType j.val → S.ShotVal j.val := fun p q_idx => (S.decode j.val p.1 q_idx, p.2 q_idx)
      have hsingle_law : ∀ (Λ : POVM (QubitVec (M * 1)) (Fin K → QubitVec n)),
          let _ : Nonempty (QubitVec (M * 1) × S.CellType j.val) := ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
          AdaptiveBatchProtocol.protocolLaw
            (.step 1 le_rfl (Fintype.card (QubitVec (M * 1) × S.CellType j.val)) Fintype.card_pos
              (singleCopyPOVM (reindexPOVM e (prodClassicalPOVM Λ (S.cellDist j.val))))
              (fun idx => .halt (dec (e idx)))) ω' =
          probMap dec ((prodClassicalPOVM Λ (S.cellDist j.val)).measure ω') := fun Λ => by
        ext s
        rw [probMap_apply]
        change (probMap AdaptiveBatchProtocol.transcriptOut _ s : ℝ) = _
        rw [probMap_apply, Finset.sum_filter, Finset.sum_filter]
        have hL : ∑ tr : AdaptiveBatchProtocol.Transcript (.step 1 le_rfl _ Fintype.card_pos
              (singleCopyPOVM (reindexPOVM e (prodClassicalPOVM Λ (S.cellDist j.val))))
              (fun idx => .halt (dec (e idx)))),
              (if AdaptiveBatchProtocol.transcriptOut tr = s then
                (AdaptiveBatchProtocol.transcriptLaw _ (AdaptiveBatchProtocol.iidSupply ω') tr : ℝ) else 0) =
            ∑ idx : Fin (Fintype.card (QubitVec (M * 1) × S.CellType j.val)),
              if dec (e idx) = s then ((prodClassicalPOVM Λ (S.cellDist j.val)).measure ω' (e idx) : ℝ) else 0 := by
          rw [AdaptiveBatchProtocol.sum_transcript_step]
          refine Finset.sum_congr rfl fun idx _ => ?_
          change ∑ t : PUnit, (if dec (e idx) = s then
            (((singleCopyPOVM (reindexPOVM e (prodClassicalPOVM Λ (S.cellDist j.val)))).measure (ω' ⊗ᴹ^ 1) idx : ℝ) *
              (ProbDistribution.constant PUnit.unit t : ℝ)) else 0) = _
          rw [Fintype.sum_unique]
          simp [ProbDistribution.constant, singleCopyPOVM_measure, reindexPOVM_measure]
        rw [hL, Equiv.sum_comp e (fun p => if dec p = s then ((prodClassicalPOVM Λ (S.cellDist j.val)).measure ω' p : ℝ) else 0)]
      have hsingle_costed : ∀ (Λ : POVM (QubitVec (M * 1)) (Fin K → QubitVec n)) (g o b q_l : ℕ),
          let _ : Nonempty (QubitVec (M * 1) × S.CellType j.val) := ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
          CostedBatchProtocol.protocolLaw
            (.step 1 le_rfl (Fintype.card (QubitVec (M * 1) × S.CellType j.val)) Fintype.card_pos
              (singleCopyPOVM (reindexPOVM e (prodClassicalPOVM Λ (S.cellDist j.val))))
              g o b q_l
              (fun idx => .halt (dec (e idx)) 0 q_l)) ω' =
            probMap dec ((prodClassicalPOVM Λ (S.cellDist j.val)).measure ω') :=
        fun Λ _ _ _ _ => hsingle_law Λ
      have hif : (if ht_ok : (WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j / 2) *
            ∑ i : Fin M, (|(if decide (j.val = 0) = true then (0 : ℝ) else
              32 * WUP.FeedbackInfo.freshStepU (X : ℝ) η 1 true j *
                (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                  (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j i - 1 / 4))| + 1) ≤
            t_max then
              (compiledFreshShotPOVM_exists hM V hV (stageAccTable z p_mid Δ k σ)
                (stageAccTable_le_one z p_mid Δ k σ) tests
                (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1)
                (fun i => (mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).2)
                (freshStepU_mul_sqrtB_le hq2 hX2 j).1 (decide (j.val = 0))
                (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
                  (fun l i' => if hl : l.val < j.val then y_past ⟨l.val, hl⟩ i' else 0) j)
                ht_max_pos hξ_shot_pos hξ_shot_lt1 ht_ok).choose
            else
              { mats := fun y => if y = Classical.arbitrary (QubitVec (M * 1)) then 1 else 0
                nonneg := fun y => by
                  by_cases hy : y = Classical.arbitrary (QubitVec (M * 1))
                  · simp only [hy, ↓reduceIte]; exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
                  · simp only [hy, ↓reduceIte]; exact le_rfl
                normalized := by
                  rw [Finset.sum_ite_eq' Finset.univ (Classical.arbitrary (QubitVec (M * 1)))
                    (fun _ => (1 : HermitianMat (Fin K → QubitVec n) ℂ))]
                  simp }) = Λ_comp := by
        simp only [ht_ok', ↓reduceDIte]; rfl
      have hid_eq : (S.oneShotProto j y_past).protocolLaw ω' =
          probMap dec ((prodClassicalPOVM (S.shotPOVM j y_past) (S.cellDist j.val)).measure ω') :=
        hsingle_law (S.shotPOVM j y_past)
      refine (le_of_eq (congrArg₂ tvDist ((hsingle_costed _ _ _ _ _).trans (by rw [hif])) hid_eq)).trans ?_
      exact (tvDist_pushforward_le dec _ _).trans
        ((tvDist_prodClassicalPOVM_le Λ_comp (S.shotPOVM j y_past) (S.cellDist j.val) (S.cellDist j.val) ω').trans
          (by have hz : tvDist (S.cellDist j.val) (S.cellDist j.val) = 0 := by simp [tvDist]
              rw [hz, add_zero]; exact hΛ_tv))
    · classical
      have hab_le : probEvent (S.toFeedbackProtocol ω).stepLaw
          (fun rec => freshAborted S C_ab L_ab (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl rec = true) ≤
          ξ_stage / 2 := by
        refine (le_of_eq ?_).trans (freshFeedback_hoeffding_abort_prob_le hM hq2 hX2 tests hR_norm hξ ω)
        rw [probEvent_eq_expect, probEvent_eq_expect]
        unfold probExpect
        refine Finset.sum_congr rfl fun rec _ => ?_
        exact congrArg₂ (· * ·) rfl (by dsimp only; congr 1)
      have hsum_B : ∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), (S.B_nat j.val : ℝ) * ξ_shot = ξ_stage / 2 := by
        rw [← Finset.sum_mul]
        have hBsum : (∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), (S.B_nat j.val : ℝ)) = (B_tot : ℝ) := by
          have hnat : ∑ j : Fin (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1), S.B_nat j.val = B_tot := by
            rw [Fin.sum_univ_eq_sum_range (fun t => S.B_nat t), Finset.sum_range_succ']
            have h0 : S.B_nat 0 = fp.s * fp.B := by simp [StateIndepFeedbackSpec.B_nat]; rfl
            have hp : ∀ t, S.B_nat (t + 1) = fp.B := fun t => by simp [StateIndepFeedbackSpec.B_nat]; rfl
            simp_rw [h0, hp, Finset.sum_const, Finset.card_range, smul_eq_mul]
            change fp.g * fp.s * fp.B + fp.s * fp.B = (fp.g + 1) * fp.s * fp.B; ring
          exact_mod_cast hnat
        rw [hBsum]
        dsimp only [ξ_shot]
        have hBt_ne : (B_tot : ℝ) ≠ 0 := by positivity
        field_simp [hBt_ne]
      rw [hsum_B]
      linarith [hab_le]

/-- Helper: bound `L_ab`, `r_seg`, `m_tay`, and ancilla count in terms of
    `L_tot := paperLog (max 2 (M * X * q / ξ_stage))` when `0 < ξ_stage < 1`. -/
private lemma freshStage_sim_param_bounds {M q X : ℕ} (hM : 1 ≤ M) (hq2 : 2 ≤ q) (_hXM : M ≤ X) (hX2 : 2 ≤ X)
    {ξ_stage : ℝ} (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    L_ab ≤ 32 * L_tot ∧
    (r_seg : ℝ) ≤ 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ∧
    (m_tay : ℝ) ≤ 2 ^ 10 * L_tot ∧
    (Nat.clog 2 (2 * M) : ℝ) + 2 * (Nat.clog 2 (2 * m_tay + 1) : ℝ) + 4 ≤ 64 * (L_tot + 1) := by
  intro η fp T B_tot N_ab c_μ C_ab L_ab t_max ξ_shot r_seg m_tay L_tot
  obtain ⟨_, hg1, _, hs1, hB1, hkX, hg_le, _, hs_le, hB_le, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hΛ1 := freshEngineLambda_ge_one
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hPLX1 : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
  have hPLX_le_X : paperLog (X : ℝ) ≤ (X : ℝ) := paperLog_le_self_of_ge_one (by linarith only [hX2r])
  set Z : ℝ := (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage
  have hMX_ge2 : 2 ≤ (M : ℝ) * (X : ℝ) := by nlinarith only [hM1r, hX2r]
  have hMXq_ge4 : 4 ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) := by nlinarith only [hMX_ge2, hq2r]
  have hMXq_le_Z : (M : ℝ) * (X : ℝ) * (q : ℝ) ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ hξ0]; nlinarith only [hMXq_ge4, hξ1]
  have hZ_ge4 : 4 ≤ Z := by linarith only [hMXq_ge4, hMXq_le_Z]
  have hmaxZ : max 2 Z = Z := max_eq_right (by linarith only [hZ_ge4])
  have hLtot_eq : L_tot = paperLog Z := by dsimp only [L_tot]; rw [hmaxZ]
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
  have hinvξ_le_Z : 1 / ξ_stage ≤ Z := by
    dsimp only [Z]
    exact div_le_div_of_nonneg_right (by linarith only [hMXq_ge4]) hξ0.le
  have hT_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (26 : ℕ) * Z ^ 3 := by
    have hgZ : (fp.g : ℝ) ≤ 8 * Z := hg_le.trans (by linarith only [hPLX_le_X, hX_le_Z])
    have hsZ : (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by
      calc (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ) := hs_le
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * Z * Z := by gcongr; exact hPLX_le_X.trans hX_le_Z
        _ = (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by ring
    have hTZ : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 := by
      dsimp only [T]; push_cast
      calc (fp.g : ℝ) * (fp.s : ℝ) ≤ (8 * Z) * ((2 : ℝ) ^ (22 : ℕ) * Z ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 := by ring
    have hZ3 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith only [hZ_ge4])
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 :=
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 := mul_le_mul (by norm_num) hZ3 zero_le_one (by positivity)
    have h2 : (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 + (2 : ℝ) ^ (25 : ℕ) * Z ^ 3 = (2 : ℝ) ^ (26 : ℕ) * Z ^ 3 := by
      rw [show (26 : ℕ) = 25 + 1 by rfl, pow_succ]; ring
    linarith only [hTZ, h1, h2]
  have hMNab_le : ((M * N_ab : ℕ) : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * Z ^ 5 := by
    have hceil_le : (max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊ : ℝ) ≤ 2 * Z := by
      refine max_le (by linarith only [hZ_ge4]) ?_
      have h1 : (⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊ : ℝ) ≤ 1 / (20 * (M : ℝ) ^ 2 * ξ_stage) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 1 / (20 * (M : ℝ) ^ 2 * ξ_stage) ≤ 1 / ξ_stage := by
        have hM2 : (1 : ℝ) ≤ 20 * (M : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1r
          linarith only [this]
        exact div_le_div_of_nonneg_left zero_le_one hξ0 (by nlinarith only [hM2, hξ0])
      linarith only [h1, h2, hinvξ_le_Z, hZ_ge4]
    have hNab : (N_ab : ℝ) ≤ ((2 : ℝ) ^ (26 : ℕ) * Z ^ 3) * (2 * Z) := by
      dsimp only [N_ab]; push_cast; exact mul_le_mul hT_le hceil_le (by positivity) (by positivity)
    push_cast
    calc (M : ℝ) * (N_ab : ℝ) ≤ Z * (((2 : ℝ) ^ (26 : ℕ) * Z ^ 3) * (2 * Z)) := by gcongr
      _ = (2 : ℝ) ^ (27 : ℕ) * Z ^ 5 := by ring
  have hLab_le : L_ab ≤ 32 * L_tot := by
    have hMNpos : (0 : ℝ) < ((M * N_ab : ℕ) : ℝ) := by
      have : 1 ≤ N_ab := Nat.mul_pos (Nat.succ_pos T) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      exact_mod_cast Nat.mul_pos hM this
    rw [hLtot_eq]
    calc L_ab ≤ paperLog ((2 : ℝ) ^ (27 : ℕ) * Z ^ 5) := paperLog_mono hMNpos hMNab_le
      _ ≤ paperLog ((2 : ℝ) ^ (27 : ℕ)) + paperLog (Z ^ 5) :=
          paperLog_mul_le_add (by norm_num) (one_le_pow₀ (by linarith only [hZ_ge4]))
      _ ≤ 27 * paperLog (2 : ℝ) + 5 * paperLog Z :=
          add_le_add (paperLog_pow_le (by norm_num) (by omega)) (paperLog_pow_le (by linarith only [hZ_ge4]) (by omega))
      _ = 27 + 5 * paperLog Z := by rw [paperLog_two_eq_one]; ring
      _ ≤ 32 * paperLog Z := by rw [← hLtot_eq]; linarith only [hLtot_ge2]
  -- Bound `r_seg`
  have hCab_le : C_ab ≤ 16 * (WUP.FeedbackInfo.freshEngineLambda + 16) := by
    dsimp only [C_ab, c_μ]
    refine max_le (by linarith only [hΛ1]) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith only [hΛ1])]; linarith only [hΛ1]
  have htmax_le : t_max ≤ 2 ^ 12 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
    have hsq1 : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) :=
      Real.sqrt_le_sqrt (by linarith only [hΛ1])
    have hsq2 : Real.sqrt (C_ab * L_ab) ≤ Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) :=
      Real.sqrt_le_sqrt (mul_le_mul hCab_le hLab_le ((paperLog_ge_one _).trans' zero_le_one) (by positivity))
    have hprod_sq : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) ≤
        24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
      have h1 : Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
          Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) ≤
          24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
        have hsq : (Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
            Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot))) ^ 2 ≤
            (24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith only [hΛ1]), Real.sq_sqrt (by positivity)]
          have hL2 : L_tot ≤ L_tot ^ 2 := by nlinarith only [hLtot_ge2]
          have hΛ2 : 0 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) ^ 2 := sq_nonneg _
          nlinarith only [hL2, hΛ2]
        have hnn : 0 ≤ Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
            Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot)) := by positivity
        calc _ = Real.sqrt ((Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 16) *
              Real.sqrt (16 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (32 * L_tot))) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt ((24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 24 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := Real.sqrt_sq (by positivity)
      exact (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans h1
    dsimp only [t_max]
    have h9 : (9 : ℝ) ≤ 9 * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by
      have : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by nlinarith only [hΛ1, hLtot_ge2]
      linarith only [this]
    have hsum : 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9 ≤
        (64 * 24 + 9 : ℝ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot := by linarith only [hprod_sq, h9]
    calc ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9)
        ≤ ((M : ℝ) / 2) * ((64 * 24 + 9 : ℝ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((64 * 24 + 9) / 2 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) := by ring
      _ ≤ (2 ^ 12 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ 12 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by ring
  have hrseg_le : (r_seg : ℝ) ≤ 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
    have hbase : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by
      have h1 : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) := by nlinarith only [hΛ1, hM1r]
      nlinarith only [h1, hLtot_ge2]
    dsimp only [r_seg]; push_cast
    refine max_le (by linarith only [hbase]) ?_
    have h1 : (⌈2 * t_max⌉₊ : ℝ) ≤ 2 * t_max + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 2 * t_max + 1 ≤ (2 * 2 ^ 12 + 1) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) := by
      linarith only [htmax_le, hbase]
    exact h1.trans (h2.trans (by
      have hcoef : (2 * 2 ^ 12 + 1 : ℝ) ≤ 2 ^ 14 := by norm_num
      calc _ ≤ (2 ^ 14 : ℝ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 2 ^ 14 * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := by ring))
  -- Bound `m_tay`
  have hBtot_le : (B_tot : ℝ) ≤ (2 : ℝ) ^ (110 : ℕ) * Z ^ 5 := by
    have hΛ60 := freshEngineLambda_add_le_pow60
    have hg1Z : (fp.g : ℝ) + 1 ≤ 16 * Z := by linarith only [hg_le, hPLX_le_X, hX_le_Z, hZ_ge4]
    have hsZ : (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * Z ^ 2 := by
      calc (fp.s : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ) := hs_le
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * Z * Z := by gcongr; exact hPLX_le_X.trans hX_le_Z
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
  have harg_mtay : 32 * (r_seg : ℝ) / ξ_shot ≤ (2 : ℝ) ^ (192 : ℕ) * Z ^ 8 := by
    have hΛ60 := freshEngineLambda_add_le_pow60
    have hrew : 32 * (r_seg : ℝ) / ξ_shot = 64 * (r_seg : ℝ) * (B_tot : ℝ) * (1 / ξ_stage) := by
      dsimp only [ξ_shot]; field_simp [hξ0.ne']; ring
    rw [hrew]
    have hLtot_le_Z : L_tot ≤ Z := by rw [hLtot_eq]; exact paperLog_le_self_of_ge_one (by linarith only [hZ_ge4])
    have hr_Z : (r_seg : ℝ) ≤ (2 : ℝ) ^ (74 : ℕ) * Z ^ 2 := by
      calc (r_seg : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot := hrseg_le
        _ ≤ (2 : ℝ) ^ (14 : ℕ) * (2 : ℝ) ^ (60 : ℕ) * Z * Z := by gcongr
        _ = (2 : ℝ) ^ (74 : ℕ) * Z ^ 2 := by ring
    calc 64 * (r_seg : ℝ) * (B_tot : ℝ) * (1 / ξ_stage)
        ≤ 64 * ((2 : ℝ) ^ (74 : ℕ) * Z ^ 2) * ((2 : ℝ) ^ (110 : ℕ) * Z ^ 5) * Z := by gcongr
      _ = (2 : ℝ) ^ (190 : ℕ) * Z ^ 8 := by ring
      _ ≤ (2 : ℝ) ^ (192 : ℕ) * Z ^ 8 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hmtay_le : (m_tay : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) * L_tot := by
    have harg_ge2 : 2 ≤ 32 * (r_seg : ℝ) / ξ_shot := by
      have h1 : (1 : ℝ) ≤ (r_seg : ℝ) := by exact_mod_cast le_max_left 1 _
      have h2 : (1 : ℝ) ≤ (B_tot : ℝ) := by exact_mod_cast (by positivity : 0 < B_tot)
      have hrew : 32 * (r_seg : ℝ) / ξ_shot = 64 * (r_seg : ℝ) * (B_tot : ℝ) / ξ_stage := by
        dsimp only [ξ_shot]; field_simp [hξ0.ne']; ring
      rw [hrew, le_div_iff₀ hξ0]
      have h12 : 1 ≤ (r_seg : ℝ) * (B_tot : ℝ) := by nlinarith only [h1, h2]
      nlinarith only [h12, hξ1]
    have hcl := nat_clog2_ceil_le_three_paperLog harg_ge2
    have hpl : paperLog (32 * (r_seg : ℝ) / ξ_shot) ≤ 192 + 8 * L_tot := by
      rw [hLtot_eq]
      calc paperLog (32 * (r_seg : ℝ) / ξ_shot)
          ≤ paperLog ((2 : ℝ) ^ (192 : ℕ) * Z ^ 8) := paperLog_mono (by linarith only [harg_ge2]) harg_mtay
        _ ≤ paperLog ((2 : ℝ) ^ (192 : ℕ)) + paperLog (Z ^ 8) :=
            paperLog_mul_le_add (by norm_num) (one_le_pow₀ (by linarith only [hZ_ge4]))
        _ ≤ 192 * paperLog (2 : ℝ) + 8 * paperLog Z :=
            add_le_add (paperLog_pow_le (by norm_num) (by omega)) (paperLog_pow_le (by linarith only [hZ_ge4]) (by omega))
        _ = 192 + 8 * paperLog Z := by rw [paperLog_two_eq_one]; ring
    dsimp only [m_tay]; push_cast
    refine max_le (by linarith only [hLtot_ge2]) ?_
    linarith only [hcl, hpl, hLtot_ge2]
  -- Bound ancilla qubits `Nat.clog 2 (2 * M) + 2 * Nat.clog 2 (2 * m_tay + 1) + 4 ≤ 64 * (L_tot + 1)`
  have hanc_le : (Nat.clog 2 (2 * M) : ℝ) + 2 * (Nat.clog 2 (2 * m_tay + 1) : ℝ) + 4 ≤ 64 * (L_tot + 1) := by
    have hc1 : (Nat.clog 2 (2 * M) : ℝ) ≤ 2 * (1 + L_tot) := by
      have h1 := nat_clog2_le_two_paperLog (2 * M)
      have h2 : max 2 ((2 * M : ℕ) : ℝ) ≤ 2 * Z := by
        push_cast; refine max_le (by linarith only [hZ_ge4]) (by linarith only [hM_le_Z])
      have h3 : paperLog (max 2 ((2 * M : ℕ) : ℝ)) ≤ 1 + L_tot := by
        rw [hLtot_eq]
        calc paperLog (max 2 ((2 * M : ℕ) : ℝ)) ≤ paperLog (2 * Z) := paperLog_mono (by positivity) h2
          _ ≤ paperLog 2 + paperLog Z := paperLog_mul_le_add (by norm_num) (by linarith only [hZ_ge4])
          _ = 1 + paperLog Z := by rw [paperLog_two_eq_one]
      linarith only [h1, h3]
    have hc2 : (Nat.clog 2 (2 * m_tay + 1) : ℝ) ≤ 2 * (12 + L_tot) := by
      have h1 := nat_clog2_le_two_paperLog (2 * m_tay + 1)
      have h2 : max 2 ((2 * m_tay + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) * L_tot := by
        push_cast; refine max_le (by linarith only [hLtot_ge2]) (by linarith only [hmtay_le, hLtot_ge2])
      have h3 : paperLog (max 2 ((2 * m_tay + 1 : ℕ) : ℝ)) ≤ 12 + L_tot := by
        calc paperLog (max 2 ((2 * m_tay + 1 : ℕ) : ℝ))
            ≤ paperLog ((2 : ℝ) ^ (12 : ℕ) * L_tot) := paperLog_mono (by positivity) h2
          _ ≤ paperLog ((2 : ℝ) ^ (12 : ℕ)) + paperLog L_tot :=
              paperLog_mul_le_add (by norm_num) (by linarith only [hLtot_ge2])
          _ ≤ 12 * paperLog 2 + L_tot :=
              add_le_add (paperLog_pow_le (by norm_num) (by omega)) (paperLog_le_self_of_ge_one (by linarith only [hLtot_ge2]))
          _ = 12 + L_tot := by rw [paperLog_two_eq_one]; ring
      linarith only [h1, h3]
    linarith only [hc1, hc2, hLtot_ge2]
  exact ⟨hLab_le, hrseg_le, hmtay_le, hanc_le⟩

/-- Executed total work bound (`transcriptWork = transcriptGates + transcriptOracleCalls + transcriptBitOps`)
    for EVERY transcript of `compiledFreshStageCosted`: `Õ(C_fresh * q^3 * M * (perCallGates + perCallOracles + M + 1))`! -/
theorem compiledFreshStageCosted_work_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 5 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))) ^ 2 *
        ((perCallGates : ℝ) + (perCallOracles : ℝ) + (M : ℝ) + 1) := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hW := freshStageWorkConst_ge_one
    have hC := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hPLX := paperLog_ge_one (X : ℝ)
    have hPLt := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    positivity
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have hξ_lt : ξ_stage < 1 := lt_of_not_ge hξ1
    obtain ⟨_, hg1, _, hs1, hB1, hkX, hg_le, _, hs_le, hB_le, haStar_le⟩ := freshParams_peeling_bounds hq2 hX2
    obtain ⟨_, hrseg_le, hmtay_le, _⟩ := freshStage_sim_param_bounds hM hq2 hXM hX2 hξ hξ_lt
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let shotGates : ℕ := 10 * r_seg * m_tay * (2 * perCallGates + 16 * M) + M
    let shotOracles : ℕ := 10 * r_seg * m_tay * (2 * perCallOracles)
    let shotBitOps : ℕ := M * (fp.kX + fp.aStar + fp.g + T + 4)
    let postBitOps : ℕ := M * (T + 2)
    let L_tot : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    let S := freshFeedbackSpec tests (X : ℝ) η 1
    -- Structural work bound via `compiledFeedbackPrefixCosted_work_le`!
    have hmap_w := CostedBatchProtocol.costedMap_transcriptWork_le (nextPeelingSigns σ) M 0 _
      (CostedBatchProtocol.costedMap_transcriptWork_le _ postBitOps 0 _
        (compiledFeedbackPrefixCosted_work_le S _ _ _
          (fun _ => shotGates + shotOracles + shotBitOps)
          (fun j yp τ' => by
            rcases τ' with ⟨idx, ⟨⟩⟩
            change (shotGates + 0) + (shotOracles + 0) + (shotBitOps + 0) ≤ _
            omega)
          (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl)) τ
    have hsum_B : ∑ t ∈ Finset.range (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1),
        S.B_nat t * (shotGates + shotOracles + shotBitOps) =
        B_tot * (shotGates + shotOracles + shotBitOps) := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_range_succ']
      have h0 : S.B_nat 0 = fp.s * fp.B := by
        simp [StateIndepFeedbackSpec.B_nat]; rfl
      have hp : ∀ t, S.B_nat (t + 1) = fp.B := fun t => by
        simp [StateIndepFeedbackSpec.B_nat]; rfl
      simp_rw [h0, hp, Finset.sum_const, Finset.card_range, smul_eq_mul]
      change fp.g * fp.s * fp.B + fp.s * fp.B = (fp.g + 1) * fp.s * fp.B; ring
    have hnat_w : CostedBatchProtocol.transcriptWork τ ≤
        B_tot * (shotGates + shotOracles + shotBitOps) + postBitOps + M := by
      have h1 : CostedBatchProtocol.transcriptWork τ ≤
          (∑ t ∈ Finset.range (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1),
            S.B_nat t * (shotGates + shotOracles + shotBitOps)) + postBitOps + M :=
        hmap_w.trans (by omega)
      rwa [hsum_B] at h1
    -- Convert to `ℝ` and bound each factor cleanly!
    have hr_w : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        (B_tot : ℝ) * ((shotGates : ℝ) + (shotOracles : ℝ) + (shotBitOps : ℝ)) + (postBitOps : ℝ) + (M : ℝ) := by
      exact_mod_cast hnat_w
    -- Bound `B_tot ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * q)^2 * (paperLog X)^3`
    have hBtot_r : (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
        rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
      have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
        0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
        (by exact_mod_cast hXM) (by exact_mod_cast hX2)
        (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
        (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
      refine hthm.trans ?_
      have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
        rw [one_mul, one_div, inv_inv]
      rw [hinv]
      have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
        have := paperLog_ge_one (X : ℝ); positivity
      have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
        le_max_right _ _
      simpa [mul_assoc, paperLog] using mul_le_mul_of_nonneg_right hC hfac
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    have hPLX1 : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
    have hLtot1 : 1 ≤ L_tot := paperLog_ge_one _
    have hΛ1 := freshEngineLambda_ge_one
    have hC1 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hBtot1 : (1 : ℝ) ≤ (B_tot : ℝ) := by exact_mod_cast (by positivity : 0 < B_tot)
    set U_cost : ℝ := (perCallGates : ℝ) + (perCallOracles : ℝ) + (M : ℝ) + 1
    have hU1 : 1 ≤ U_cost := by
      dsimp only [U_cost]
      linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles, hM1r]
    -- Bound `shotGates + shotOracles ≤ 2^32 * (Λ + 16) * M * L_tot^2 * U_cost`
    have hq_shot : (shotGates : ℝ) + (shotOracles : ℝ) ≤
        (2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost := by
      have hrm : (r_seg : ℝ) * (m_tay : ℝ) ≤
          (2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 := by
        calc (r_seg : ℝ) * (m_tay : ℝ)
            ≤ ((2 : ℝ) ^ (14 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot) *
              ((2 : ℝ) ^ (10 : ℕ) * L_tot) := by gcongr
          _ = (2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 := by ring
      have hlin : (2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + 2 * (perCallOracles : ℝ) ≤ 16 * U_cost := by
        dsimp only [U_cost]
        linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles, hM1r]
      have h1 : (shotGates : ℝ) + (shotOracles : ℝ) =
          10 * ((r_seg : ℝ) * (m_tay : ℝ)) * ((2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + 2 * (perCallOracles : ℝ)) + (M : ℝ) := by
        dsimp only [shotGates, shotOracles]; push_cast; ring
      rw [h1]
      have hterm1 : 10 * ((r_seg : ℝ) * (m_tay : ℝ)) * ((2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + 2 * (perCallOracles : ℝ)) ≤
          ((160 : ℝ) * (2 : ℝ) ^ (24 : ℕ)) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost) := by
        calc _ ≤ 10 * ((2 : ℝ) ^ (24 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2) * (16 * U_cost) := by gcongr
          _ = _ := by ring
      have hM_le : (M : ℝ) ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost := by
        have hL2 : 1 ≤ L_tot ^ 2 := one_le_pow₀ hLtot1
        have h1a : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot ^ 2 := by nlinarith only [hΛ1, hL2]
        have h1b : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * L_tot ^ 2 * U_cost := by nlinarith only [h1a, hU1]
        nlinarith only [h1b, hM1r]
      have h161 : (160 : ℝ) * (2 : ℝ) ^ (24 : ℕ) + 1 ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
      have hcore_nn : 0 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost := by positivity
      calc 10 * ((r_seg : ℝ) * (m_tay : ℝ)) * ((2 * (perCallGates : ℝ) + 16 * (M : ℝ)) + 2 * (perCallOracles : ℝ)) + (M : ℝ)
          ≤ ((160 : ℝ) * (2 : ℝ) ^ (24 : ℕ) + 1) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost) :=
            (add_le_add hterm1 hM_le).trans_eq (by ring)
        _ ≤ (2 : ℝ) ^ (32 : ℕ) * ((WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost) :=
            mul_le_mul_of_nonneg_right h161 hcore_nn
        _ = _ := by ring
    -- Bound `shotBitOps ≤ 2^27 * q * M * (paperLog X)^2 * L_tot`
    have hT_r : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
      dsimp only [T]; push_cast
      calc (fp.g : ℝ) * (fp.s : ℝ)
          ≤ (8 * paperLog (X : ℝ)) * ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * paperLog (X : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by ring
    have hqX_le_Ltot : paperLog (max 2 ((q : ℝ) * (X : ℝ))) ≤ L_tot := by
      dsimp only [L_tot]
      refine paperLog_mono (by positivity) (max_le (le_max_left _ _) ?_)
      have h1 : (q : ℝ) * (X : ℝ) ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage := by
        rw [le_div_iff₀ hξ]
        have hqX : (0 : ℝ) < (q : ℝ) * (X : ℝ) := by positivity
        nlinarith only [hM1r, hξ_lt, hqX]
      exact h1.trans (le_max_right _ _)
    have hbit_r : (shotBitOps : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
      have haS : (fp.aStar : ℝ) ≤ 15 * L_tot := haStar_le.trans (by linarith)
      have hinner : (fp.kX : ℝ) + (fp.aStar : ℝ) + (fp.g : ℝ) + (T : ℝ) + 4 ≤
          (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
        have hPL2 : paperLog (X : ℝ) ≤ (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hPLX1]
        have hbase : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
          have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hq2r, hPLX1, hPL2]
          nlinarith only [h1, hLtot1]
        have hT_L : (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by
          calc (T : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := hT_r
            _ ≤ ((2 : ℝ) ^ (25 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2) * L_tot :=
                le_mul_of_one_le_right (by positivity) hLtot1
            _ = _ := by ring
        have hqL : paperLog (X : ℝ) ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
          calc paperLog (X : ℝ) ≤ (paperLog (X : ℝ)) ^ 2 := hPL2
            _ ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
            _ ≤ ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) * L_tot := le_mul_of_one_le_right (by positivity) hLtot1
        have hL_le : L_tot ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by
          have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hq2r, hPLX1, hPL2]
          exact le_mul_of_one_le_left (by positivity) h1
        have hcoef : (2 : ℝ) ^ (25 : ℕ) + 30 ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
        calc (fp.kX : ℝ) + (fp.aStar : ℝ) + (fp.g : ℝ) + (T : ℝ) + 4
            ≤ ((2 : ℝ) ^ (25 : ℕ) + 30) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by
              linarith [hkX, hg_le, haS, hT_L, hqL, hL_le, hbase]
          _ ≤ (2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = _ := by ring
      dsimp only [shotBitOps]; push_cast
      calc (M : ℝ) * ((fp.kX : ℝ) + (fp.aStar : ℝ) + (fp.g : ℝ) + (T : ℝ) + 4)
          ≤ (M : ℝ) * ((2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot) := by gcongr
        _ = (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot := by ring
    have hpost_r : (postBitOps : ℝ) + (M : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
      dsimp only [postBitOps]; push_cast
      have h1 : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by
        have h2 : 1 ≤ (paperLog (X : ℝ)) ^ 2 := one_le_pow₀ hPLX1
        nlinarith only [hq2r, h2]
      have hcoef : (2 : ℝ) ^ (25 : ℕ) + 3 ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
      have hinner : (T : ℝ) + 3 ≤ (2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) := by
        calc (T : ℝ) + 3 ≤ ((2 : ℝ) ^ (25 : ℕ) + 3) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) := by linarith [hT_r, h1]
          _ ≤ (2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      calc (M : ℝ) * ((T : ℝ) + 2) + (M : ℝ) = (M : ℝ) * ((T : ℝ) + 3) := by ring
        _ ≤ (M : ℝ) * ((2 : ℝ) ^ (27 : ℕ) * ((q : ℝ) * (paperLog (X : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = _ := by ring
    have hper_shot : (shotGates : ℝ) + (shotOracles : ℝ) + (shotBitOps : ℝ) ≤
        (2 : ℝ) ^ (33 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (q : ℝ) * (M : ℝ) *
          (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2 * U_cost := by
      have hPLX2 : 1 ≤ (paperLog (X : ℝ)) ^ 2 := one_le_pow₀ hPLX1
      have h1 : (2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost ≤
          (2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (q : ℝ) * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2 * U_cost := by
        have hqP : 1 ≤ (q : ℝ) * (paperLog (X : ℝ)) ^ 2 := by nlinarith only [hq2r, hPLX2]
        calc _ ≤ ((2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (M : ℝ) * L_tot ^ 2 * U_cost) *
              ((q : ℝ) * (paperLog (X : ℝ)) ^ 2) := le_mul_of_one_le_right (by positivity) hqP
          _ = _ := by ring
      have h2 : (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot ≤
          (2 : ℝ) ^ (32 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (q : ℝ) * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2 * U_cost := by
        have hL2 : L_tot ≤ L_tot ^ 2 := by nlinarith only [hLtot1]
        have hfac : 1 ≤ (WUP.FeedbackInfo.freshEngineLambda + 16) * U_cost := by nlinarith only [hΛ1, hU1]
        have h27 : (2 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
        calc (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot
            ≤ (2 : ℝ) ^ (32 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2 := by gcongr
          _ ≤ ((2 : ℝ) ^ (32 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2) *
                ((WUP.FeedbackInfo.freshEngineLambda + 16) * U_cost) := le_mul_of_one_le_right (by positivity) hfac
          _ = _ := by ring
      have h33 : (2 : ℝ) ^ (32 : ℕ) + (2 : ℝ) ^ (32 : ℕ) = (2 : ℝ) ^ (33 : ℕ) := by
        rw [show (33 : ℕ) = 32 + 1 by rfl, pow_succ]; ring
      exact (add_le_add (hq_shot.trans h1) (hbit_r.trans h2)).trans_eq (by rw [← h33]; ring)
    refine hr_w.trans ?_
    have hmain_prod : (B_tot : ℝ) * ((shotGates : ℝ) + (shotOracles : ℝ) + (shotBitOps : ℝ)) ≤
        ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost := by
      calc (B_tot : ℝ) * ((shotGates : ℝ) + (shotOracles : ℝ) + (shotBitOps : ℝ))
          ≤ (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3) *
            ((2 : ℝ) ^ (33 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) * (q : ℝ) * (M : ℝ) *
              (paperLog (X : ℝ)) ^ 2 * L_tot ^ 2 * U_cost) := by gcongr
        _ = ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
            freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost := by ring
    have hpost_absorb : (postBitOps : ℝ) + (M : ℝ) ≤
        ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost := by
      have hq3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
        have hq2' : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2r]
        nlinarith only [hq2r, hq2']
      have hPL5 : (paperLog (X : ℝ)) ^ 2 ≤ (paperLog (X : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hPLX1 (by omega)
      have hL2 : 1 ≤ L_tot ^ 2 := one_le_pow₀ hLtot1
      have hbig : (2 : ℝ) ^ (27 : ℕ) ≤ ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot ^ 2 * U_cost := by
        have h1 : (2 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) := by
          have : (2 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (45 : ℕ) := by norm_num
          have h17 : (1 : ℝ) ≤ WUP.FeedbackInfo.freshEngineLambda + 16 := by linarith only [hΛ1]
          exact this.trans (le_mul_of_one_le_right (by positivity) h17)
        have h2 : 1 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot ^ 2 * U_cost := by
          have : 1 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot ^ 2 := by nlinarith only [hC1, hL2]
          nlinarith only [this, hU1]
        calc (2 : ℝ) ^ (27 : ℕ)
            ≤ (2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16) := h1
          _ ≤ ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
              (freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot ^ 2 * U_cost) :=
                le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) h2
          _ = _ := by ring
      refine hpost_r.trans ?_
      calc (2 : ℝ) ^ (27 : ℕ) * (q : ℝ) * (M : ℝ) * (paperLog (X : ℝ)) ^ 2
          ≤ (((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) *
              freshL2EngineSpec_of_feedbackInfo.C_fresh * L_tot ^ 2 * U_cost) *
            (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X : ℝ)) ^ 5 := by gcongr
        _ = _ := by ring
    have hconst : 2 * ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16)) ≤ freshStageWorkConst := by
      unfold freshStageWorkConst
      have h1 : WUP.FeedbackInfo.freshEngineLambda + 16 ≤ (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 3 := by
        have hge : 1 ≤ WUP.FeedbackInfo.freshEngineLambda + 256 := by linarith only [hΛ1]
        have hsq : WUP.FeedbackInfo.freshEngineLambda + 256 ≤ (WUP.FeedbackInfo.freshEngineLambda + 256) ^ 2 := by
          nlinarith only [hge]
        nlinarith only [hge, hsq]
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (45 : ℕ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
      nlinarith only [h1, h2, hΛ1]
    have hcore_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost := by positivity
    calc (B_tot : ℝ) * ((shotGates : ℝ) + (shotOracles : ℝ) + (shotBitOps : ℝ)) + (postBitOps : ℝ) + (M : ℝ)
        ≤ (2 * ((2 : ℝ) ^ (45 : ℕ) * (WUP.FeedbackInfo.freshEngineLambda + 16))) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost) := by
          rw [add_assoc]
          exact (add_le_add hmain_prod hpost_absorb).trans_eq (by ring)
      _ ≤ freshStageWorkConst * (freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
            (paperLog (X : ℝ)) ^ 5 * L_tot ^ 2 * U_cost) := mul_le_mul_of_nonneg_right hconst hcore_nn
      _ = _ := by ring

/-- Executed gate bound (`transcriptGates ≤ transcriptWork`) for `compiledFreshStageCosted`. -/
theorem compiledFreshStageCosted_gates_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 5 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))) ^ 2 *
        ((perCallGates : ℝ) + (perCallOracles : ℝ) + (M : ℝ) + 1) := by
  have hgw : (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ (CostedBatchProtocol.transcriptWork τ : ℝ) := by
    exact_mod_cast (by unfold CostedBatchProtocol.transcriptWork; omega :
      CostedBatchProtocol.transcriptGates τ ≤ CostedBatchProtocol.transcriptWork τ)
  exact hgw.trans (compiledFreshStageCosted_work_le hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits τ)

/-- Executed peak live-qubit bound for `compiledFreshStageCosted`. -/
theorem compiledFreshStageCosted_peakQubits_le {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      ((n * K : ℕ) : ℝ) + (M : ℝ) + (auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage)) + 1) := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates perCallOracles auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    rcases τ with ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have hPL := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    positivity
  · unfold compiledFreshStageCosted at hPeq
    simp only [hξ1, ↓reduceDIte] at hPeq
    subst hPeq
    have hξ_lt : ξ_stage < 1 := lt_of_not_ge hξ1
    obtain ⟨_, _, _, hanc_le⟩ := freshStage_sim_param_bounds hM hq2 hXM hX2 hξ hξ_lt
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let T := fp.g * fp.s
    let B_tot : ℕ := (fp.g + 1) * fp.s * fp.B
    let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
    let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
    let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
    let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
    let t_max : ℝ := ((M : ℝ) / 2) * (64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) *
      Real.sqrt (C_ab * L_ab) + 9)
    let ξ_shot : ℝ := ξ_stage / (2 * (B_tot : ℝ))
    let r_seg : ℕ := max 1 ⌈2 * t_max⌉₊
    let m_tay : ℕ := max 1 (Nat.clog 2 ⌈32 * (r_seg : ℝ) / ξ_shot⌉₊)
    let shotLiveQubits : ℕ := n * K + M + auxQubits + Nat.clog 2 (2 * M) + 2 * Nat.clog 2 (2 * m_tay + 1) + 4
    have hmap_q := CostedBatchProtocol.costedMap_transcriptPeakQubits_le (nextPeelingSigns σ) M 0 _
      (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
        (compiledFeedbackPrefixCosted_peakQubits_le _ _ _ _ shotLiveQubits
          (fun j yp τ' => by
            rcases τ' with ⟨idx, ⟨⟩⟩
            change max shotLiveQubits shotLiveQubits ≤ shotLiveQubits
            exact max_le le_rfl le_rfl)
          (fp.g * WUP.InfoGain.rotStep fp.r 1 + 1) le_rfl)) τ
    have hq_nat : CostedBatchProtocol.transcriptPeakQubits τ ≤ shotLiveQubits :=
      hmap_q.trans (by omega)
    have hq_r : (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ (shotLiveQubits : ℝ) := by
      exact_mod_cast hq_nat
    refine hq_r.trans ?_
    have hanc' : ((Nat.clog 2 (2 * M) : ℝ) + 2 * (Nat.clog 2 (2 * m_tay + 1) : ℝ) + 4) ≤
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage)) + 1) := hanc_le
    simp only [shotLiveQubits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hanc']

end CompiledFreshStage

end WUP.GeneralTomography

end

