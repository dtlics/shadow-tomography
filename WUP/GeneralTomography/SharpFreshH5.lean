/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.GeneralTomography.SharpFreshH5Core
import WUP.GeneralTomography.FeedbackControllerR4

/-!
# Sharp Main Theorem 2 Fresh-Input Master & R4 Controller Integration (`WUP.GeneralTomography.SharpFreshH5`)

Completes **Item 07 (`H.5 · Main 2 fresh`, `app_general_circuits.tex:10–20, 120–141`,
`sec_general_st.tex:119–169`)** by integrating the sharp `q²`-gate / `1*M + O(S + log(M / ε))`-aux-wire /
named-ideal-process / same-run-amplified core (`WUP.GeneralTomography.SharpFreshH5Core`) with the
exact R4 rational circular-rotation arithmetic and computable incremental Word-RAM feedback controller
(`WUP.GeneralTomography.FeedbackControllerR4`), with ZERO edits to any baseline or sibling Sprint module:

1. **Unconditional Safely-Rounded Word-RAM Abort Cutoff (`§1`):**
   - `freshStageCutoffExact M q X ξ_stage`: exact Hoeffding abort cutoff `C_ab * L_ab / fp.B` matching
     `freshStepExceeds` and `freshFeedback_hoeffding_abort_prob_le` in `CompiledFresh.lean`.
   - `safeCeilRatWord` / `freshStageSafeCutoff` / `freshStageSafeCutoff_spec`: explicit computable
     `RatWord` ceiling cutoff for EVERY `(M, q, X, ξ_stage)` (using `min 4 θ_exact` together with
     `(stepAvgOfShots shots i)² ≤ 4` for unconditional overflow-free two-sided soundness!).
2. **Per-Stage R4 Controller & Hoeffding Abort Integration (`§2`):**
   - `thm_freshStage_R4_controller_integrated`: ties every fresh peeling stage `(M, q, X, ξ_stage)` to:
     - exact rational circular-rotation coefficients (`rotp_step_exact_rationals`, `ramRotStepCoeffs_spec`),
     - two-accumulator `O(1)`-in-`T` prediction factorization (`pathPred_eq_two_acc`) and computable
       `ramFreshCtrlRun` accuracy across ALL `T = fp.g * fp.s` steps,
     - exact last-turn final estimator (`hHat_eq_last_turn_sum`) and computable `ramFreshCtrlFinalize`
       delivering exact `nextPeelingSigns`,
     - unconditional two-sided abort soundness directly against `freshStageCutoffExact M q X ξ_stage`,
     - linear-in-`T` total Word-RAM cost (`ramFreshCtrlRun_totalOps_le`, `ramFreshCtrlFinalize_totalOps_le`),
     - exact Hoeffding abort probability bound `≤ ξ_stage / 2` (`freshFeedback_hoeffding_abort_prob_le`).
3. **Master Item 07 + R4 Theorems (`§3`):**
   - `thm_sharpFresh_H5_master`: unified headline theorem binding ALL single-run, same-run `costedMedianAmp`,
     named `freshIdealProcess` TV `≤ 1 / (20 M²)`, exact `q²` Clifford+T gates, `0` oracle calls, separate
     polynomial `transcriptBitOps`, literal `1 * M + O(S + log(M / ε))` auxiliary wires, unconditional
     accuracy `≤ δ`, AND per-level R4 computable feedback controller + safely-rounded abort cutoff to the
     **EXACT SAME** compiled fresh protocol!
   - `thm_sharpFresh_H5_circuitInput_master`: 100% unconditional gate-level `LocalGateCircuitDesc a n S`
     + `WUP.Foundations.solovayKitaevInstance` specialization.
4. **Full Acceptance Check (`§4`):**
   - `item07_full_acceptance_check`: combines `item07_q_eq_M_power_of_two_scaling_check` (`q = M = 2^k`
     genuine `q²` vs `q³` scaling & literal `1 * M` aux-wire separation), `r4_exact_params_and_a21`,
     `regression_abort_threshold_boundary`, and `regression_R4_fresh_feedback_controller`.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix Matrix.Norms.L2Operator
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding WUP.InfoGain WUP.FeedbackInfo

/-! ## Section 1: Unconditional Safely-Rounded Word-RAM Abort Cutoff -/

section SafeAbortCutoffBridge

/-- Exact Hoeffding abort cutoff `C_ab * L_ab / fp.B` used by `freshStepExceeds` and
    `freshFeedback_hoeffding_abort_prob_le` in `CompiledFresh.lean` for a fresh peeling stage. -/
def freshStageCutoffExact (M q X : ℕ) (ξ_stage : ℝ) : ℝ :=
  let η : ℝ := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let T := fp.g * fp.s
  let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
  let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
  let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
  let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
  C_ab * L_ab / (fp.B : ℝ)

lemma freshStageCutoffExact_nonneg (M q X : ℕ) (ξ_stage : ℝ) :
    0 ≤ freshStageCutoffExact M q X ξ_stage := by
  unfold freshStageCutoffExact
  dsimp only
  have hC : (0 : ℝ) ≤ max 256 (4 * (2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)) ^ 2) :=
    le_trans (by norm_num) (le_max_left _ _)
  exact div_nonneg (mul_nonneg hC ((paperLog_ge_one _).trans' zero_le_one)) (Nat.cast_nonneg _)

/-- Explicit computable ceiling-rounded dyadic `RatWord (w + 1)` representing `⌈θ * 2^p_ab⌉₊ / 2^p_ab`. -/
def safeCeilRatWord (w p_ab : ℕ) (θ : ℝ) : RatWord (w + 1) :=
  ⟨natToWord (w + 1) ⌈θ * (2 : ℝ) ^ p_ab⌉₊, natToWord (w + 1) (2 ^ p_ab)⟩

/-- Exact bracketing specification of `safeCeilRatWord`:
    whenever `0 ≤ θ`, `⌈θ * 2^p_ab⌉₊ < 2^w`, and `p_ab ≤ w`, the denominator is positive and
    `θ ≤ ratWordToReal (safeCeilRatWord w p_ab θ) ≤ θ + 1 / 2^p_ab`. -/
lemma safeCeilRatWord_spec {w p_ab : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hnum_lt : ⌈θ * (2 : ℝ) ^ p_ab⌉₊ < 2 ^ w) (hpw : p_ab ≤ w) :
    0 < wordToNat (safeCeilRatWord w p_ab θ).den ∧
    θ ≤ ratWordToReal (safeCeilRatWord w p_ab θ) ∧
    ratWordToReal (safeCeilRatWord w p_ab θ) ≤ θ + 1 / (2 : ℝ) ^ p_ab := by
  have hden_lt : 2 ^ p_ab < 2 ^ (w + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hden_eq : wordToNat (safeCeilRatWord w p_ab θ).den = 2 ^ p_ab :=
    wordToNat_natToWord_of_lt hden_lt
  have hnum_eq : intWordToInt (safeCeilRatWord w p_ab θ).num = (⌈θ * (2 : ℝ) ^ p_ab⌉₊ : ℤ) :=
    intWordToInt_natToWord_of_lt hnum_lt
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_ab := by positivity
  have hreal : ratWordToReal (safeCeilRatWord w p_ab θ) =
      (⌈θ * (2 : ℝ) ^ p_ab⌉₊ : ℝ) / (2 : ℝ) ^ p_ab := by
    unfold ratWordToReal
    rw [hnum_eq, hden_eq]
    push_cast
    rfl
  refine ⟨by rw [hden_eq]; positivity, ?_, ?_⟩
  · rw [hreal, le_div_iff₀ h2p_pos]
    exact Nat.le_ceil (θ * (2 : ℝ) ^ p_ab)
  · rw [hreal]
    have hlt : (⌈θ * (2 : ℝ) ^ p_ab⌉₊ : ℝ) ≤ θ * (2 : ℝ) ^ p_ab + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hθ0 h2p_pos.le)).le
    calc (⌈θ * (2 : ℝ) ^ p_ab⌉₊ : ℝ) / (2 : ℝ) ^ p_ab
        ≤ (θ * (2 : ℝ) ^ p_ab + 1) / (2 : ℝ) ^ p_ab := div_le_div_of_nonneg_right hlt h2p_pos.le
      _ = θ + 1 / (2 : ℝ) ^ p_ab := by field_simp [h2p_pos.ne']

/-- Uniform safe precision exponent `p_ab` across all `T + 1` steps of a fresh peeling stage. -/
def freshStageCutoffPrec (q X : ℕ) : ℕ :=
  let η : ℝ := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  sqRatWidth fp.B (fp.kX + 1 + fp.aStar) - 3

lemma freshStageCutoffPrec_ge_five (q X : ℕ) : 5 ≤ freshStageCutoffPrec q X := by
  unfold freshStageCutoffPrec sqRatWidth tallyWidth
  dsimp only
  omega

/-- Unconditional overflow-free safely-rounded `RatWord` abort cutoff for step `(B_k, m_k)` of a
    fresh peeling stage: rounds `min 4 (freshStageCutoffExact M q X ξ_stage)` upward at precision
    `freshStageCutoffPrec q X`! -/
def freshStageSafeCutoff (M q X : ℕ) (ξ_stage : ℝ) (B_k m_k : ℕ) :
    RatWord (sqRatWidth B_k m_k + 1) :=
  safeCeilRatWord (sqRatWidth B_k m_k) (freshStageCutoffPrec q X)
    (min 4 (freshStageCutoffExact M q X ξ_stage))

/-- Exact unconditional bracketing specification of `freshStageSafeCutoff` for any step `(B_k, m_k)`
    with `fp.B ≤ B_k` and `fp.kX + 1 + fp.aStar ≤ m_k`. -/
lemma freshStageSafeCutoff_spec {M q X B_k m_k : ℕ} {ξ_stage : ℝ}
    (hBk : (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).B ≤ B_k)
    (hmk : (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).kX + 1 +
      (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).aStar ≤ m_k) :
    let p_ab := freshStageCutoffPrec q X
    let θ_eff := min 4 (freshStageCutoffExact M q X ξ_stage)
    0 < wordToNat (freshStageSafeCutoff M q X ξ_stage B_k m_k).den ∧
    θ_eff ≤ ratWordToReal (freshStageSafeCutoff M q X ξ_stage B_k m_k) ∧
    ratWordToReal (freshStageSafeCutoff M q X ξ_stage B_k m_k) ≤ θ_eff + 1 / (2 : ℝ) ^ p_ab := by
  intro p_ab θ_eff
  have hθ0 : 0 ≤ θ_eff := le_min (by norm_num) (freshStageCutoffExact_nonneg M q X ξ_stage)
  have hθ4 : θ_eff ≤ 4 := min_le_left _ _
  have hw_mono : sqRatWidth (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).B
      ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).kX + 1 +
        (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).aStar) ≤
      sqRatWidth B_k m_k := by
    unfold sqRatWidth tallyWidth
    have hclog : Nat.clog 2 ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).B + 1) ≤
        Nat.clog 2 (B_k + 1) := Nat.clog_mono_right 2 (by omega)
    omega
  have hp3 : p_ab + 3 ≤ sqRatWidth B_k m_k := by
    dsimp only [p_ab, freshStageCutoffPrec]
    have hge8 : 8 ≤ sqRatWidth (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).B
        ((WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).kX + 1 +
          (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).aStar) := by
      unfold sqRatWidth tallyWidth; omega
    omega
  have hnum_lt : ⌈θ_eff * (2 : ℝ) ^ p_ab⌉₊ < 2 ^ sqRatWidth B_k m_k := by
    have hle : ⌈θ_eff * (2 : ℝ) ^ p_ab⌉₊ ≤ 2 ^ (p_ab + 2) := by
      refine Nat.ceil_le.mpr ?_
      have h4eq : (4 : ℝ) * (2 : ℝ) ^ p_ab = ((2 ^ (p_ab + 2) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]; norm_num; ring
      calc θ_eff * (2 : ℝ) ^ p_ab ≤ 4 * (2 : ℝ) ^ p_ab :=
            mul_le_mul_of_nonneg_right hθ4 (by positivity)
        _ = ((2 ^ (p_ab + 2) : ℕ) : ℝ) := h4eq
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by omega))
  exact safeCeilRatWord_spec hθ0 hnum_lt (by omega)

/-- Elementary uniform bound `|stepAvgOfShots shots i| ≤ 2` and `(stepAvgOfShots shots i)² ≤ 4`. -/
lemma stepAvgOfShots_sq_le_four {M B_k m_k : ℕ} (hB : 1 ≤ B_k)
    (shots : FreshStepShots M B_k m_k) (i : Fin M) :
    (stepAvgOfShots shots i) ^ 2 ≤ 4 := by
  have habs : |stepAvgOfShots shots i| ≤ 2 := by
    unfold stepAvgOfShots
    have hBpos : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB
    rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos), inv_mul_le_iff₀ hBpos]
    calc |∑ l : Fin B_k, (signVal (shots.b i l) +
            cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩)|
        ≤ ∑ l : Fin B_k, |signVal (shots.b i l) +
            cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin B_k, (2 : ℝ) := Finset.sum_le_sum fun l _ => by
          have hc := cellMidpoint_mem_Icc (by positivity : 0 < 2 ^ m_k)
            ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩
          have hs : |signVal (shots.b i l)| = 1 := by unfold signVal; cases shots.b i l <;> norm_num
          have hc_abs : |cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩| ≤ 1 := by
            rw [abs_le]; exact ⟨hc.1, hc.2⟩
          linarith only [abs_add_le (signVal (shots.b i l))
            (cellMidpoint (2 ^ m_k) ⟨wordToNat (shots.c i l), wordToNat_lt (shots.c i l)⟩), hs, hc_abs]
      _ = (B_k : ℝ) * 2 := by simp [Finset.sum_const]
  have hsq : |stepAvgOfShots shots i| ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  linarith only [hsq]

end SafeAbortCutoffBridge

/-! ## Section 2: Per-Stage R4 Word-RAM Feedback Controller & Hoeffding Abort Integration -/

section StageR4ControllerIntegration

/-- Step-`k` weak-measurement exponent `e_k` for fresh peeling stage `(q, X)`. -/
def freshStageExpOf (q X : ℕ) (k : ℕ) : ℕ :=
  WUP.FeedbackInfo.freshStepExp (X : ℝ) (1 / (64 * (q : ℝ))) 1 true k

/-- Step-`k` cell-count exponent `m_k = kX + 1 + e_k` (`2^{m_k} = freshCellCount`) for stage `(q, X)`. -/
def freshStageCellBitsOf (q X : ℕ) (k : ℕ) : ℕ :=
  (WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true).kX + 1 + freshStageExpOf q X k

lemma freshStageExpOf_bounds (q X k : ℕ) :
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true
    fp.aStar ≤ freshStageExpOf q X k ∧ freshStageExpOf q X k ≤ fp.aStar + fp.g := by
  intro fp
  unfold freshStageExpOf WUP.FeedbackInfo.freshStepExp
  dsimp only [fp]
  split_ifs
  · exact ⟨Nat.le_add_right _ _, le_rfl⟩
  · exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _⟩

lemma freshStageCellBitsOf_bounds (q X k : ℕ) :
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true
    fp.kX + 1 + fp.aStar ≤ freshStageCellBitsOf q X k ∧
      freshStageCellBitsOf q X k ≤ fp.kX + 1 + fp.aStar + fp.g := by
  intro fp
  have h := freshStageExpOf_bounds q X k
  dsimp only [fp] at h ⊢
  unfold freshStageCellBitsOf
  omega

lemma two_pow_freshStageCellBitsOf_eq (q X k : ℕ) :
    2 ^ freshStageCellBitsOf q X k =
      WUP.FeedbackInfo.freshCellCount (X : ℝ) (1 / (64 * (q : ℝ))) 1 true k := by
  unfold freshStageCellBitsOf freshStageExpOf WUP.FeedbackInfo.freshCellCount
  rfl

open Classical in
/-- **Full Per-Stage R4 Feedback Controller & Safe-Abort Integration (`thm_freshStage_R4_controller_integrated`):**
    Directly ties ANY compiled fresh peeling stage `(M, q, X, ξ_stage)` (`1 ≤ M, 2 ≤ q, M ≤ X, 2 ≤ X, 0 < ξ_stage`)
    to `WUP.GeneralTomography.FeedbackControllerR4`:
    1. Exact `freshParams` invariants (`1 ≤ fp.g`, `fp.g ≤ fp.r`, `fp.s = rotStep fp.r 1`, `1 ≤ fp.B`),
    2. Exact rational rotation-schedule step coefficients (`ramRotStepCoeffs_spec` at EVERY step `j > 0`)
       matching `rotp fp.r fp.g 1`,
    3. Exact computable incremental two-accumulator Word-RAM controller (`ramFreshCtrlRun` +
       `ramFreshCtrlFinalize`) with our unconditional safely-rounded cutoff `freshStageSafeCutoff M q X ξ_stage`:
       - uniform prediction accuracy against `pathPred (rotp fp.r fp.g 1) yAll` across ALL `T = fp.g * fp.s` steps,
       - exact final `hHatRat` / `hHatHat` accuracy against `hHat_exact` AND exact `nextPeelingSigns`,
       - **unconditional two-sided abort soundness DIRECTLY against `freshStageCutoffExact M q X ξ_stage`**,
       - strictly linear-in-`T` total Word-RAM cost (`ramFreshCtrlRun_totalOps_le`) and `O(1)`-in-`T`
         finalization cost (`ramFreshCtrlFinalize_totalOps_le`),
    4. Exact Hoeffding abort probability bound **`≤ ξ_stage / 2`** (`freshFeedback_hoeffding_abort_prob_le`)
       on the matching stage `freshFeedbackSpec` for EVERY state `ρ : MState (QubitVec n)`! -/
theorem thm_freshStage_R4_controller_integrated {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (p_fp p_out : ℕ) :
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let e_max := fp.aStar + fp.g
    let m_max := fp.kX + 1 + e_max
    let B0 := fp.s * fp.B
    let e0 := freshStageExpOf q X 0
    let m0 := freshStageCellBitsOf q X 0
    let eOf : ℕ → ℕ := fun t => freshStageExpOf q X (t + 1)
    let mOf : ℕ → ℕ := fun t => freshStageCellBitsOf q X (t + 1)
    let θ_exact := freshStageCutoffExact M q X ξ_stage
    let p_ab := freshStageCutoffPrec q X
    let θ_cut0 := freshStageSafeCutoff M q X ξ_stage B0 m0
    let θ_cut : (t : Fin (fp.g * fp.s)) → RatWord (sqRatWidth fp.B (mOf t.val) + 1) :=
      fun t => freshStageSafeCutoff M q X ξ_stage fp.B (mOf t.val)
    -- (1) Exact stage parameters match `FeedbackControllerR4` preconditions
    (1 ≤ fp.g ∧ fp.g ≤ fp.r ∧ fp.s = rotStep fp.r 1 ∧ 1 ≤ fp.s ∧ 1 ≤ fp.B ∧ 1 ≤ B0) ∧
    -- (2) Exact computable rational step coefficients at EVERY step `j ∈ {1, ..., g * s}`
    (∀ (j : Fin (fp.g * rotStep fp.r 1 + 1)) (hj : 0 < j.val),
      let q_turn := (j.val - 1) / fp.s
      let step := (j.val - 1) % fp.s + 1
      let out := (ramRotStepCoeffs fp.r fp.s p_fp q_turn step).val
      have hq_lt : q_turn < fp.g := (rotp_step_coords (freshParams_peeling_bounds hq2 hX2).2.1
        (freshParams_peeling_bounds hq2 hX2).2.2.1 zero_lt_one le_rfl j hj).1
      let p0 := rotp fp.r fp.g 1 j ⟨q_turn, by omega⟩
      let p1 := rotp fp.r fp.g 1 j ⟨q_turn + 1, by omega⟩
      0 < wordToNat out.p0Rat.den ∧ 0 < wordToNat out.alphaRat.den ∧
      ratWordToReal out.p0Rat = p0 ∧ ratWordToReal out.p1Rat = p1 ∧
      ratWordToReal out.alphaRat = -p0 / pathWeight (rotp fp.r fp.g 1) j ∧
      ratWordToReal out.betaRat = -p1 / pathWeight (rotp fp.r fp.g 1) j) ∧
    -- (3) Full computable incremental Word-RAM controller + safely-rounded abort cutoff + linear-in-`T` ops
    (∀ (shots0 : FreshStepShots M B0 m0)
       (shots : (t : Fin (fp.g * fp.s)) → FreshStepShots M fp.B (mOf t.val)),
      let st0 := (ramFreshCtrlInit fp.r fp.s M B0 fp.B m0 e0 e_max p_fp shots0 θ_cut0).val
      let stateAt : (t : ℕ) → t ≤ fp.g * fp.s →
          FreshCtrlState M (freshAccWidth fp.r fp.s e_max p_fp) (freshHAccWidth fp.s fp.B p_fp) :=
        fun t ht => (RAMComp.iter t st0 (fun idx =>
          ramFreshCtrlStep fp.r fp.g fp.s M fp.B e_max p_fp mOf eOf shots θ_cut
            ⟨idx.val, lt_of_lt_of_le idx.isLt ht⟩)).val
      let runComp := ramFreshCtrlRun fp.r fp.g fp.s M B0 fp.B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut
      let stFinal := runComp.val
      let finComp := ramFreshCtrlFinalize fp.r fp.g fp.s M fp.B fp.aStar p_fp p_out stFinal σ
      let finOut := finComp.val
      let avgAll : Fin (fp.g * fp.s + 1) → Fin M → ℝ := fun idx i =>
        if h0 : idx.val = 0 then stepAvgOfShots shots0 i
        else stepAvgOfShots (shots ⟨idx.val - 1, by omega⟩) i
      let yAll : Fin (fp.g * fp.s + 1) → Fin M → ℝ := fun idx i =>
        if h0 : idx.val = 0 then stepYOfShots e0 shots0 i
        else stepYOfShots (eOf (idx.val - 1)) (shots ⟨idx.val - 1, by omega⟩) i
      let signAll : Fin (fp.g * fp.s + 1) → Fin M → ℝ := fun idx i =>
        if h0 : idx.val = 0 then stepSignSumOfShots shots0 i
        else stepSignSumOfShots (shots ⟨idx.val - 1, by omega⟩) i
      let hHat_exact : Fin M → ℝ := fun i =>
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin (fp.g * fp.s + 1) => (fp.g - 1) * fp.s < idx.val),
          rotp fp.r fp.g 1 idx ⟨fp.g, Nat.lt_succ_self fp.g⟩ * signAll idx i) /
        (((4 * fp.r - 2 * fp.g : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ fp.aStar * (fp.B : ℝ)))
      -- (3a) Uniform prediction accuracy at EVERY step `j = t + 1 ∈ {1, ..., g * s}`
      (∀ (t : Fin (fp.g * fp.s)) (i : Fin M),
        let pred := (ramFreshCtrlPredict fp.r fp.s M fp.B e_max p_fp t.val (stateAt t.val (Nat.le_of_lt t.isLt))).val
        |(intWordToInt (pred.cHatHat i) : ℝ) / (2 : ℝ) ^ p_fp -
          pathPred (rotp fp.r fp.g 1) yAll ⟨t.val + 1, by change t.val + 1 < fp.g * fp.s + 1; omega⟩ i| ≤
          ((8 * (fp.r : ℝ) + 8 * (fp.s : ℝ) + 1) * ((2 : ℝ) ^ e_max + 2)) / (2 : ℝ) ^ p_fp) ∧
      -- (3b) Final estimator accuracy & EXACT `nextPeelingSigns`
      (∀ i : Fin M,
        0 < wordToNat (finOut.hHatRat i).den ∧
        |ratWordToReal (finOut.hHatRat i) - hHat_exact i| ≤
          ((fp.s : ℝ) * (2 : ℝ) ^ fp.aStar) / (2 * ((4 * fp.r - 2 * fp.g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) ∧
        |(intWordToInt (finOut.hHatHat i) : ℝ) / (2 : ℝ) ^ p_out - hHat_exact i| ≤
          ((fp.s : ℝ) * (2 : ℝ) ^ fp.aStar) / (2 * ((4 * fp.r - 2 * fp.g : ℕ) : ℝ) * (2 : ℝ) ^ p_fp) +
            (1 : ℝ) / (2 : ℝ) ^ p_out) ∧
      finOut.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (finOut.hHatRat i)) ∧
      -- (3c) Unconditional two-sided abort soundness directly against `freshStageCutoffExact M q X ξ_stage`
      (stFinal.aborted = true → ∃ idx : Fin (fp.g * fp.s + 1), ∃ i : Fin M, θ_exact < (avgAll idx i) ^ 2) ∧
      (stFinal.aborted = false → ∀ (idx : Fin (fp.g * fp.s + 1)) (i : Fin M),
        (avgAll idx i) ^ 2 ≤ θ_exact + 1 / (2 : ℝ) ^ p_ab) ∧
      -- (3d) Linear-in-`T` total Word-RAM cost + `O(1)`-in-`T` finalization cost
      (let addrM := Nat.clog 2 (max 2 M)
       let wAcc := freshAccWidth fp.r fp.s e_max p_fp
       let wPred := freshPredWidth fp.r fp.s e_max p_fp
       let wMul := freshMulWidth fp.r fp.s e_max p_fp
       let wH := freshHAccWidth fp.s fp.B p_fp
       let wT := tallyWidth fp.B m_max
       let wSq := sqRatWidth fp.B m_max
       let wY := readoutRatWidth fp.B m_max e_max
       let wTallyOut := wT + signTallyWidth fp.B + 2 * wSq + 3 * wY + p_fp + 8
       let stepPredictOps :=
         1216 * (rotGeomWidth fp.r fp.s + p_fp + 2) ^ 2 +
         M * (72 * (wMul + 2) ^ 2 + 3 * max 1 (addrM + (wAcc + 1)) + max 1 (addrM + (wPred + 1)))
       let stepUpdateOps :=
         M * (fp.B * (40 * (wT + 2) + 2 * (Nat.clog 2 (max 2 fp.B) + m_max + 2)) +
           144 * (wSq + 2) ^ 2 + 80 * (wSq + 2) + 48 * (wY + p_fp + 2) ^ 2 +
           80 * (wAcc + 2) ^ 2 + 40 * (wH + 2) ^ 2 +
           max 1 (addrM + wTallyOut) + max 1 (addrM + 2 * (wSq + 1)) +
           4 * max 1 (addrM + (wAcc + 1)) + 2 * max 1 (addrM + (wY + p_fp + 2)) +
           2 * max 1 (addrM + (wH + 1)) + max 1 (addrM + (signTallyWidth fp.B + 1)) + 4) + 1
       runComp.cost.totalOps ≤
         (ramFreshCtrlInit fp.r fp.s M B0 fp.B m0 e0 e_max p_fp shots0 θ_cut0).cost.totalOps +
         (fp.g * fp.s) * (stepPredictOps + stepUpdateOps)) ∧
      finComp.cost.totalOps ≤
        M * (140 * (freshHFinWidth fp.r fp.s fp.B fp.aStar p_fp + p_out + 2) ^ 2 +
          200 * (freshHFinWidth fp.r fp.s fp.B fp.aStar p_fp + p_out + 2) +
          3 * max 1 (Nat.clog 2 (max 2 M) + (3 * freshHFinWidth fp.r fp.s fp.B fp.aStar p_fp + p_out + 5)) + 10)) ∧
    -- (4) Exact Hoeffding abort probability bound `≤ ξ_stage / 2` on the stage's `freshFeedbackSpec` for EVERY `ρ`
    (∀ ρ : MState (QubitVec n),
      let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
      let hE_bd := fun i => compiledEffect_bounds V hV
        (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
      let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
      let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
        mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
      let S_fb := freshFeedbackSpec tests (X : ℝ) η 1
      let T := fp.g * fp.s
      let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
      let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
      let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
      let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
      probEvent (S_fb.toFeedbackProtocol (ρ ⊗ᴹ^ K)).stepLaw
        (fun rec => freshAborted S_fb C_ab L_ab (T + 1) le_rfl rec = true) ≤ ξ_stage / 2) := by
  intro η fp e_max m_max B0 e0 m0 eOf mOf θ_exact p_ab θ_cut0 θ_cut
  obtain ⟨_, hg1, hgr, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds hq2 hX2
  have hs_eq : fp.s = rotStep fp.r 1 := rfl
  have hB0_ge : fp.B ≤ B0 := Nat.le_mul_of_pos_left fp.B hs1
  have hB0_1 : 1 ≤ B0 := le_trans hB1 hB0_ge
  refine ⟨⟨hg1, hgr, hs_eq, hs1, hB1, hB0_1⟩, ?_, ?_, ?_⟩
  · -- (2) Exact computable rational step coefficients
    intro j hj
    have hspec := ramRotStepCoeffs_spec hg1 hgr zero_lt_one le_rfl p_fp j hj
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
  · -- (3) Incremental Word-RAM controller + unconditional safe abort cutoff + linear-in-`T` ops
    intro shots0 shots
    have he0_le : e0 ≤ e_max := (freshStageExpOf_bounds q X 0).2
    have he_le : ∀ t : Fin (fp.g * rotStep fp.r 1), eOf t.val ≤ e_max :=
      fun t => (freshStageExpOf_bounds q X (t.val + 1)).2
    have hm_le : ∀ t : Fin (fp.g * fp.s), mOf t.val ≤ m_max := fun t => by
      have h := (freshStageCellBitsOf_bounds q X (t.val + 1)).2
      dsimp only [mOf, m_max, e_max, fp, η] at h ⊢
      omega
    have hcut0 := freshStageSafeCutoff_spec (M := M) (q := q) (X := X) (ξ_stage := ξ_stage)
      hB0_ge (freshStageCellBitsOf_bounds q X 0).1
    have hcut_t : ∀ t : Fin (fp.g * rotStep fp.r 1),
        0 < wordToNat (θ_cut t).den ∧
        min 4 θ_exact ≤ ratWordToReal (θ_cut t) ∧
        ratWordToReal (θ_cut t) ≤ min 4 θ_exact + 1 / (2 : ℝ) ^ p_ab := fun t =>
      freshStageSafeCutoff_spec (M := M) (q := q) (X := X) (ξ_stage := ξ_stage)
        le_rfl (freshStageCellBitsOf_bounds q X (t.val + 1)).1
    have hrun := ramFreshCtrlRun_spec (B0 := B0) (B := fp.B) (m0 := m0) (e0 := e0)
      (e_max := e_max) (p_fp := p_fp) hg1 hgr zero_lt_one le_rfl hB0_1 hB1 he0_le
      mOf eOf he_le shots0 θ_cut0 shots θ_cut
      (θ_exact := min 4 θ_exact) (δ_thr := 1 / (2 : ℝ) ^ p_ab)
      hcut0.1 hcut0.2.1 hcut0.2.2
      (fun t => (hcut_t t).1) (fun t => (hcut_t t).2.1) (fun t => (hcut_t t).2.2)
    have hfin := ramFreshCtrlFinalize_spec (aStar := fp.aStar) (e_max := e_max) (p_fp := p_fp) (p_out := p_out)
      hg1 hgr zero_lt_one le_rfl hB1
      (ramFreshCtrlRun fp.r fp.g fp.s M B0 fp.B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut).val
      σ
      (fun i => ∑ idx ∈ Finset.univ.filter (fun idx : Fin (fp.g * fp.s + 1) => (fp.g - 1) * fp.s < idx.val),
        rotp fp.r fp.g 1 idx ⟨fp.g, Nat.lt_succ_self fp.g⟩ *
          (if h0 : idx.val = 0 then stepSignSumOfShots shots0 i
           else stepSignSumOfShots (shots ⟨idx.val - 1, by have := idx.isLt; omega⟩) i))
      hrun.2.1
    refine ⟨hrun.1, hfin.1, hfin.2, ?_, ?_,
      ramFreshCtrlRun_totalOps_le fp.r fp.g fp.s M B0 fp.B m0 e0 m_max e_max p_fp mOf eOf
        hm_le he_le shots0 θ_cut0 shots θ_cut,
      ramFreshCtrlFinalize_totalOps_le fp.r fp.g fp.s M fp.B fp.aStar p_fp p_out _ σ⟩
    · -- Unconditional `aborted = true → ∃ idx i, θ_exact < avgAll^2` via `avgAll^2 ≤ 4`!
      intro hab
      obtain ⟨idx, i, hlt⟩ := hrun.2.2.1 hab
      refine ⟨idx, i, ?_⟩
      have hsq4 : (if h0 : idx.val = 0 then stepAvgOfShots shots0 i
          else stepAvgOfShots (shots ⟨idx.val - 1, by have := idx.isLt; change idx.val < fp.g * fp.s + 1 at this; omega⟩) i) ^ 2 ≤ 4 := by
        split_ifs with h0
        · exact stepAvgOfShots_sq_le_four hB0_1 shots0 i
        · exact stepAvgOfShots_sq_le_four hB1 (shots ⟨idx.val - 1, by have := idx.isLt; change idx.val < fp.g * fp.s + 1 at this; omega⟩) i
      have hmin_lt4 : min 4 θ_exact < 4 := lt_of_lt_of_le hlt hsq4
      have hθ_lt4 : θ_exact < 4 := by
        by_contra hge
        have h4 : min 4 θ_exact = 4 := min_eq_left (not_lt.mp hge)
        linarith only [hmin_lt4, h4]
      rw [min_eq_right hθ_lt4.le] at hlt
      exact hlt
    · -- Unconditional `aborted = false → ∀ idx i, avgAll^2 ≤ θ_exact + 1 / 2^p_ab`!
      intro hno idx i
      have hle := hrun.2.2.2 hno idx i
      dsimp only at hle ⊢
      have hmin_le : min 4 θ_exact ≤ θ_exact := min_le_right _ _
      exact hle.trans (by linarith only [hmin_le])
  · -- (4) Exact Hoeffding abort probability bound `≤ ξ_stage / 2`
    intro ρ
    let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE_bd := fun i => compiledEffect_bounds V hV
      (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
    let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
      mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
    have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    exact freshFeedback_hoeffding_abort_prob_le hM hq2 hX2 tests hR_norm hξ (ρ ⊗ᴹ^ K)

end StageR4ControllerIntegration

/-! ## Section 3: Unified Master Item 07 + R4 Fresh Theorems -/

section UnifiedMasterH5Theorem

private lemma h5_eps_half_bounds_local {M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) :
    0 < min ε (1 / 2) ∧ min ε (1 / 2) ≤ 1 ∧ 2 ≤ (M : ℝ) / min ε (1 / 2) := by
  have h1 : 0 < min ε (1 / 2) := lt_min hε0 (by norm_num)
  have h2 : min ε (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h3 : 2 ≤ (M : ℝ) / min ε (1 / 2) := by
    rw [le_div_iff₀ h1]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  exact ⟨h1, h2, h3⟩

/-- Exact Hoeffding abort probability for one compiled fresh peeling stage. -/
def freshStageHoeffdingAbortProb {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (q X : ℕ)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (ρ : MState (QubitVec n)) : ℝ :=
  open Classical in
  let η : ℝ := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
    mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
  let S_fb := freshFeedbackSpec tests (X : ℝ) η 1
  let T := fp.g * fp.s
  let N_ab : ℕ := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
  let c_μ : ℝ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
  let C_ab : ℝ := max 256 (4 * c_μ ^ 2)
  let L_ab : ℝ := paperLog ((M * N_ab : ℕ) : ℝ)
  probEvent (S_fb.toFeedbackProtocol (ρ ⊗ᴹ^ K)).stepLaw
    (fun rec => freshAborted S_fb C_ab L_ab (T + 1) le_rfl rec = true)

/-- Stage-level R4 computable Word-RAM controller + exact `nextPeelingSigns` + unconditional
    two-sided abort soundness against `freshStageCutoffExact M q X ξ_stage`. -/
def freshStageR4ControllerOK (M q X : ℕ) (ξ_stage : ℝ) (σ : PeelingSigns M) (p_fp p_out : ℕ) : Prop :=
  let η : ℝ := 1 / (64 * (q : ℝ))
  let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
  let e_max := fp.aStar + fp.g
  let B0 := fp.s * fp.B
  let e0 := freshStageExpOf q X 0
  let m0 := freshStageCellBitsOf q X 0
  let eOf : ℕ → ℕ := fun t => freshStageExpOf q X (t + 1)
  let mOf : ℕ → ℕ := fun t => freshStageCellBitsOf q X (t + 1)
  let θ_exact := freshStageCutoffExact M q X ξ_stage
  let p_ab := freshStageCutoffPrec q X
  let θ_cut0 := freshStageSafeCutoff M q X ξ_stage B0 m0
  let θ_cut : (t : Fin (fp.g * fp.s)) → RatWord (sqRatWidth fp.B (mOf t.val) + 1) :=
    fun t => freshStageSafeCutoff M q X ξ_stage fp.B (mOf t.val)
  ∀ (shots0 : FreshStepShots M B0 m0)
    (shots : (t : Fin (fp.g * fp.s)) → FreshStepShots M fp.B (mOf t.val)),
    let runComp := ramFreshCtrlRun fp.r fp.g fp.s M B0 fp.B m0 e0 e_max p_fp mOf eOf shots0 θ_cut0 shots θ_cut
    let stFinal := runComp.val
    let finOut := (ramFreshCtrlFinalize fp.r fp.g fp.s M fp.B fp.aStar p_fp p_out stFinal σ).val
    let avgAll : Fin (fp.g * fp.s + 1) → Fin M → ℝ := fun idx i =>
      if h0 : idx.val = 0 then stepAvgOfShots shots0 i
      else stepAvgOfShots (shots ⟨idx.val - 1, Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr h0) idx.isLt⟩) i
    finOut.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (finOut.hHatRat i)) ∧
    (stFinal.aborted = true → ∃ idx : Fin (fp.g * fp.s + 1), ∃ i : Fin M, θ_exact < (avgAll idx i) ^ 2) ∧
    (stFinal.aborted = false → ∀ (idx : Fin (fp.g * fp.s + 1)) (i : Fin M),
      (avgAll idx i) ^ 2 ≤ θ_exact + 1 / (2 : ℝ) ^ p_ab)

/-- **Item 07 Master Theorem (`H.5 · Main 2 fresh` + `R4` Controller Integration):**
    Binds ALL Item 07 sharp resource & semantic guarantees AND the full per-level R4 computable
    Word-RAM feedback controller + safely-rounded abort cutoff to the **EXACT SAME** named
    compiled fresh-input protocols `(P_one, idealLaw, P_amp)`! -/
theorem thm_sharpFresh_H5_master {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε'
    let sp := sharpFreshRunSpace n M a S k_q ε' sk
    let P_one := sharpFreshSingleRunProto hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hU_zb sk
    let idealLaw := freshIdealProcess hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hU_zb sk
    let P_amp := sharpFreshAmplifiedProto hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hU_zb sk δ
    let S_of := sharpFreshSamplers hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hU_zb sk
    -- (1) Amplified estimator runs on the EXACT SAME single-run protocol `P_one`
    P_amp = costedMedianAmp (sharpFreshMedK M δ) P_one (medianPostBitOps M J (2 * sharpFreshMedK M δ + 1)) ∧
    -- (2) Batch size
    (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    -- (3) Explicit named ideal-process TV `≤ 1 / (20 M²)` & ideal failure `≤ 1 / (10 M²)`
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) ∧
    -- (4) Exact `q²` Clifford+T gates (single-run & amplified)
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (177 : ℕ) *
          (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    -- (5) Zero oracle calls
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    -- (6) Separate polynomial classical `transcriptBitOps`
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (87 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8) ∧
    -- (7) Amplified copies
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    -- (8) Strict wire separation with literal coefficient `1` on `M`
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 74028 * paperLog ((M : ℝ) / ε) ∧
    -- (9) Unconditional accuracy `≤ δ` on `P_amp` for EVERY `ρ`
    (∀ ρ : MState (QubitVec n),
      probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) ∧
    -- (10) Per-level R4 computable Word-RAM feedback controller + safe abort cutoff + Hoeffding bound
    (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M)
       (k_st : Fin (peelingStages M k_q (J - 1 - j.val))) (σ : PeelingSigns M) (p_fp p_out : ℕ),
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε' j
      freshStageR4ControllerOK M q X_l ξ_j σ p_fp p_out ∧
      (∀ ρ : MState (QubitVec n),
        freshStageHoeffdingAbortProb q X_l (S_of j).V (S_of j).hV (S_of j).z
          (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k_st.val σ ξ_j ρ ≤ ξ_j / 2)) := by
  intro ε' J q L_gate B_f sp P_one idealLaw P_amp S_of
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    thm_sharpFreshMain2_amplified hM haS hS hε0 hε1 hδ0 hδ1 hkq hkq_le O hO U_O hU_O hU_zb sk
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_⟩
  intro j hist k_st σ p_fp p_out l X_l ξ_j
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hX2 : 2 ≤ X_l := by have := (peelingX_ge_bounds M l).2.1; omega
  have hξ0 : 0 < ξ_j := stageTVBudget_pos hM hkq hkq_le j
  have hint := thm_freshStage_R4_controller_integrated hM q X_l hq2 hX2
    (S_of j).V (S_of j).hV (S_of j).z (peelingMidAt j.val hist)
    (peelingDelta M k_q j.val l) k_st.val σ ξ_j hξ0 p_fp p_out
  refine ⟨fun shots0 shots => ?_, fun ρ => hint.2.2.2 ρ⟩
  have hr := hint.2.2.1 shots0 shots
  exact ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩

/-- **100% Unconditional Gate-Level Circuit-Input Master Theorem (`LocalGateCircuitDesc a n S` +
    `WUP.Foundations.solovayKitaevInstance` + Full R4 Controller Integration):**
    ZERO abstract `U_O` oracle premise, ZERO `SolovayKitaevSpec` premise! -/
theorem thm_sharpFresh_H5_circuitInput_master {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hC_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let sk := WUP.Foundations.solovayKitaevInstance
    let J := peelingLevels ε'
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let B_f := sharpFreshBatchSize M k_q ε'
    let sp := sharpFreshRunSpace n M a S k_q ε' sk
    let U_O := fun i => evalLocalCircuit (C i)
    let hU_O := fun i => evalLocalCircuit_mem_unitary (C i)
    let P_one := sharpFreshSingleRunProto hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hC_zb sk
    let idealLaw := freshIdealProcess hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hC_zb sk
    let P_amp := sharpFreshAmplifiedProto hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hC_zb sk δ
    let S_of := sharpFreshSamplers hM haS hS (h5_eps_half_bounds_local hM hε0).1
      (h5_eps_half_bounds_local hM hε0).2.1 (h5_eps_half_bounds_local hM hε0).2.2 hkq hkq_le O hO U_O hU_O hC_zb sk
    P_amp = costedMedianAmp (sharpFreshMedK M δ) P_one (medianPostBitOps M J (2 * sharpFreshMedK M δ + 1)) ∧
    (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    (∀ ρ : MState (QubitVec n),
      tvDist (P_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
      probEvent (idealLaw ρ)
        (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
        1 / (10 * (M : ℝ) ^ 2)) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (173 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
        freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (177 : ℕ) *
          (paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11)) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
    (∀ τ : P_one.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (82 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptBitOps τ : ℝ) ≤
        (2 : ℝ) ^ (87 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (q : ℝ) ^ 3 * (M : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * L_gate ^ 8) ∧
    (∀ τ : P_amp.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
          freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
    (∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (∀ τ : P_amp.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ sp.totalPeakQubits) ∧
    (sp.batchDataQubits : ℝ) ≤
      (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    sp.probeQubits = M ∧
    (sp.extraAuxQubits : ℝ) ≤ (M : ℝ) + 75 * (S : ℝ) + 74028 * paperLog ((M : ℝ) / ε) ∧
    (∀ ρ : MState (QubitVec n),
      probEvent (P_amp.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) ∧
    (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M)
       (k_st : Fin (peelingStages M k_q (J - 1 - j.val))) (σ : PeelingSigns M) (p_fp p_out : ℕ),
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε' j
      freshStageR4ControllerOK M q X_l ξ_j σ p_fp p_out ∧
      (∀ ρ : MState (QubitVec n),
        freshStageHoeffdingAbortProb q X_l (S_of j).V (S_of j).hV (S_of j).z
          (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k_st.val σ ξ_j ρ ≤ ξ_j / 2)) :=
  thm_sharpFresh_H5_master hM haS hS hε0 hε1 hδ0 hδ1 hkq hkq_le O hO
    (fun i => evalLocalCircuit (C i)) (fun i => evalLocalCircuit_mem_unitary (C i)) hC_zb
    WUP.Foundations.solovayKitaevInstance

end UnifiedMasterH5Theorem

/-! ## Section 4: Complete Item 07 + R4 Acceptance Check -/

section Item07FullAcceptanceCheck

/-- **Complete Item 07 + R4 Acceptance Check (`item07_full_acceptance_check`):**
    Combines:
    1. **Genuine `q²` vs `q³` scaling separation along `q = M = 2^k`:** for ANY `A > 0`,
       `G_ub(2^k) < A * q³ * (M² S / ε + M n / ε²)` for all large `k` (proving a factor of `q`
       cannot hide in polylogs!),
    2. **Exact coefficient `1` on `M` in `M + O(S + log(M / ε))` aux wires along `M = 2^k`:**
       for ANY `c > 1`, `extraAuxWidth(2^k) < c * M` for all large `k`,
    3. **Exact R4 arithmetic & non-dyadic `a₂₁` at `M = q = 2, ε = 1/2`:** `g = 32, r = 40960,
       s = 10485760, T = 335544320, a₂₁ = -11528933573668728995840 / 374699453811557987942399`,
    4. **Safely-rounded abort cutoff boundary perturbation (`regression_abort_threshold_boundary`)**,
    5. **Full `335,544,320`-step computable R4 controller instantiated directly with our explicit
       unconditional `freshStageSafeCutoff 2 2 32768 ξ_stage` (ZERO external cutoff assumptions!):**
       `≤ 2^(-64)` prediction error across all `335,544,320` steps, `O(1)`-in-`T` step cost
       `≤ 4 * 10^8` ops, `≤ 2^(-64)` final `hHat` error, exact `nextPeelingSigns`, and unconditional
       two-sided abort soundness directly against `freshStageCutoffExact 2 2 32768 ξ_stage`! -/
theorem item07_full_acceptance_check
    {n a S : ℕ} (haS : a ≤ S) (hS : 1 ≤ S)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (sk : SolovayKitaevSpec) :
    -- (1) Genuine `q²` vs `q³` scaling separation along `q = M = 2^k`
    (∀ A : ℝ, 0 < A → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let M : ℕ := 2 ^ k
      let q : ℕ := 2 ^ k
      let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
        max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 11) <
      A * (q : ℝ) ^ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2)) ∧
    -- (2) Exact coefficient `1` on `M` in `M + O(S + log(M / ε))` aux wires along `M = 2^k`
    (∀ c : ℝ, 1 < c → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
      let M : ℕ := 2 ^ k
      (M : ℝ) + 75 * (S : ℝ) + 37014 * paperLog ((M : ℝ) / ε) < c * (M : ℝ)) ∧
    -- (3) Exact R4 non-dyadic `a₂₁` & `L_cap = 3 < 335544320`
    (let fp := WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true
     fp.g = 32 ∧ fp.r = 40960 ∧ fp.s = 10485760 ∧ fp.g * fp.s = 335544320 ∧ fp.aStar = 15 ∧
     WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp 40960 32 1)
       ⟨2, by unfold rotStep; rw [div_one, Nat.ceil_natCast]; norm_num⟩
       ⟨1, by unfold rotStep; rw [div_one, Nat.ceil_natCast]; norm_num⟩ =
       (-11528933573668728995840 : ℝ) / 374699453811557987942399 ∧
     (∀ (m : ℤ) (k : ℕ),
       (-11528933573668728995840 : ℝ) / 374699453811557987942399 ≠ (m : ℝ) / (2 : ℝ) ^ k)) ∧
    -- (4) Concrete safely-rounded abort boundary perturbation check
    ((ramSafeRoundedAbortDecision 24 (natToWord 24 21846) (natToWord 24 21847)).val = false ∧
     (ramSafeRoundedAbortDecision 24 (natToWord 24 21847) (natToWord 24 21847)).val = false ∧
     (ramSafeRoundedAbortDecision 24 (natToWord 24 21848) (natToWord 24 21847)).val = true ∧
     (ramSafeRoundedAbortDecision 24 (natToWord 24 21848) (natToWord 24 21847)).cost.totalOps ≤ 195) ∧
    -- (5) Full `335,544,320`-step R4 controller wired to our explicit `freshStageSafeCutoff`!
    (∀ (ξ_stage : ℝ) (_hξ : 0 < ξ_stage) (σ : PeelingSigns 2),
      let fp := WUP.FeedbackInfo.freshParams (32768 : ℝ) (1 / (64 * (2 : ℝ))) 1 true
      let B0 := fp.s * fp.B
      let e0 := freshStageExpOf 2 32768 0
      let m0 := freshStageCellBitsOf 2 32768 0
      let eOf : ℕ → ℕ := fun t => freshStageExpOf 2 32768 (t + 1)
      let mOf : ℕ → ℕ := fun t => freshStageCellBitsOf 2 32768 (t + 1)
      let θ_cut0 := freshStageSafeCutoff 2 2 32768 ξ_stage B0 m0
      let θ_cut : (t : Fin (32 * rotStep 40960 1)) → RatWord (sqRatWidth fp.B (mOf t.val) + 1) :=
        fun t => freshStageSafeCutoff 2 2 32768 ξ_stage fp.B (mOf t.val)
      ∀ (shots0 : FreshStepShots 2 B0 m0)
        (shots : (t : Fin (32 * rotStep 40960 1)) → FreshStepShots 2 fp.B (mOf t.val)),
        let s := rotStep 40960 1
        let st0 := (ramFreshCtrlInit 40960 s 2 B0 fp.B m0 e0 47 140 shots0 θ_cut0).val
        let stateAt : (t : ℕ) → t ≤ 32 * s →
            FreshCtrlState 2 (freshAccWidth 40960 s 47 140) (freshHAccWidth s fp.B 140) := fun t ht =>
          (RAMComp.iter t st0 (fun idx =>
            ramFreshCtrlStep 40960 32 s 2 fp.B 47 140 mOf eOf shots θ_cut
              ⟨idx.val, lt_of_lt_of_le idx.isLt ht⟩)).val
        let stFinal := (ramFreshCtrlRun 40960 32 s 2 B0 fp.B m0 e0 47 140 mOf eOf shots0 θ_cut0 shots θ_cut).val
        let finOut := (ramFreshCtrlFinalize 40960 32 s 2 fp.B 15 140 70 stFinal σ).val
        let yAll : Fin (32 * s + 1) → Fin 2 → ℝ := fun k i =>
          if hk : k.val = 0 then stepYOfShots e0 shots0 i
          else stepYOfShots (eOf (k.val - 1)) (shots ⟨k.val - 1, by omega⟩) i
        let signAll : Fin (32 * s + 1) → Fin 2 → ℝ := fun k i =>
          if hk : k.val = 0 then stepSignSumOfShots shots0 i
          else stepSignSumOfShots (shots ⟨k.val - 1, by omega⟩) i
        let hHat_exact : Fin 2 → ℝ := fun i =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (32 * s + 1) => 31 * s < j.val),
            rotp 40960 32 1 j ⟨32, by norm_num⟩ * signAll j i) /
          (((4 * 40960 - 2 * 32 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ (15 : ℕ) * (fp.B : ℝ)))
        (∀ (t : Fin (32 * s)) (i : Fin 2),
          let predComp := ramFreshCtrlPredict 40960 s 2 fp.B 47 140 t.val (stateAt t.val (Nat.le_of_lt t.isLt))
          |(intWordToInt (predComp.val.cHatHat i) : ℝ) / (2 : ℝ) ^ (140 : ℕ) -
            pathPred (rotp 40960 32 1) yAll ⟨t.val + 1, by omega⟩ i| ≤ (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) ∧
          predComp.cost.totalOps ≤ 400000000) ∧
        (∀ i : Fin 2,
          |(intWordToInt (finOut.hHatHat i) : ℝ) / (2 : ℝ) ^ (70 : ℕ) - hHat_exact i| ≤
            (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) ∧
        finOut.nextSigns = nextPeelingSigns σ (fun i => ratWordToReal (finOut.hHatRat i))) := by
  have hsc := item07_q_eq_M_power_of_two_scaling_check (n := n) haS hS hε0 hε1 hδ0 hδ1 sk
  have hr4 := r4_exact_params_and_a21
  have hab := regression_abort_threshold_boundary
  have hXeq : peelingX 2 0 = 32768 := hr4.2.1
  have hfp_a_peel : (WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true).aStar = 15 := by
    have hfp_r : (WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true).r = 40960 :=
      hr4.2.2.2.2.1
    change Nat.clog 4 ⌈9216 * (((WUP.FeedbackInfo.freshParams (peelingX 2 0 : ℝ) (1 / (64 * (2 : ℝ))) 1 true).r : ℕ) : ℝ) / 1⌉₊ = 15
    rw [hfp_r, div_one, Nat.cast_ofNat]
    have hceil : ⌈(9216 : ℝ) * (40960 : ℝ)⌉₊ = 9216 * 40960 := by
      have h : (9216 : ℝ) * (40960 : ℝ) = ((9216 * 40960 : ℕ) : ℝ) := by norm_num
      rw [h, Nat.ceil_natCast]
    rw [hceil]
    have hle : Nat.clog 4 (9216 * 40960) ≤ 15 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
    have hlt : 14 < Nat.clog 4 (9216 * 40960) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num)
    omega
  refine ⟨hsc.1, hsc.2.1, ?_, ⟨hab.1.2.1, hab.2.1.2.2.1, hab.2.1.2.2.2.2.1, hab.2.2.2.2.2⟩, ?_⟩
  · exact ⟨hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1, hr4.2.2.2.2.2.2.1, hfp_a_peel,
      hr4.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro ξ_stage _hξ σ fp B0 e0 m0 eOf mOf θ_cut0 θ_cut shots0 shots
    obtain ⟨_, _, _, hs1, hB1, _, _, _, _, _, _⟩ := freshParams_peeling_bounds (q := 2) (X := 32768) (by norm_num) (by norm_num)
    have hfp_g : fp.g = 32 := by
      have := hr4.2.2.2.1; rw [hXeq] at this; exact this
    have hfp_a : fp.aStar = 15 := by
      have := hfp_a_peel; rw [hXeq] at this; exact this
    have hB0_ge : fp.B ≤ B0 := Nat.le_mul_of_pos_left fp.B hs1
    have hB0_1 : 1 ≤ B0 := le_trans hB1 hB0_ge
    have he0_le : e0 ≤ 47 := by
      have h := (freshStageExpOf_bounds 2 32768 0).2
      change e0 ≤ fp.aStar + fp.g at h
      omega
    have he_le : ∀ t : Fin (32 * rotStep 40960 1), eOf t.val ≤ 47 := fun t => by
      have h := (freshStageExpOf_bounds 2 32768 (t.val + 1)).2
      change eOf t.val ≤ fp.aStar + fp.g at h
      omega
    have hcut0 := freshStageSafeCutoff_spec (M := 2) (q := 2) (X := 32768) (ξ_stage := ξ_stage)
      hB0_ge (freshStageCellBitsOf_bounds 2 32768 0).1
    have hcut_t : ∀ t : Fin (32 * rotStep 40960 1),
        0 < wordToNat (θ_cut t).den ∧
        min 4 (freshStageCutoffExact 2 2 32768 ξ_stage) ≤ ratWordToReal (θ_cut t) ∧
        ratWordToReal (θ_cut t) ≤ min 4 (freshStageCutoffExact 2 2 32768 ξ_stage) +
          1 / (2 : ℝ) ^ freshStageCutoffPrec 2 32768 := fun t =>
      freshStageSafeCutoff_spec (M := 2) (q := 2) (X := 32768) (ξ_stage := ξ_stage)
        le_rfl (freshStageCellBitsOf_bounds 2 32768 (t.val + 1)).1
    have hreg := regression_R4_fresh_feedback_controller hB0_1 hB1 he0_le mOf eOf he_le
      shots0 θ_cut0 shots θ_cut σ hcut0.1 hcut0.2.1 hcut0.2.2
      (fun t => (hcut_t t).1) (fun t => (hcut_t t).2.1) (fun t => (hcut_t t).2.2)
    exact ⟨hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩

end Item07FullAcceptanceCheck

end WUP.GeneralTomography
