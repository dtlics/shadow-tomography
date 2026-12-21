import Mathlib.Analysis.Complex.ExponentialBounds
import WUP.FeedbackInfo.Core
import WUP.FeedbackInfo.Noise
import WUP.FeedbackInfo.Coupling
import WUP.FeedbackInfo.RatesGeneral
import WUP.FeedbackInfo.Rates

/-!
# Feedback Estimator & Fresh-Inputs L² Engine (WUP.FeedbackInfo)

Imports and re-exports WUP.FeedbackInfo.Core, WUP.FeedbackInfo.Noise,
WUP.FeedbackInfo.Coupling, WUP.FeedbackInfo.RatesGeneral, and WUP.FeedbackInfo.Rates,
and formalizes Section 4 (Theorem A.1 Fresh-Inputs Half: cold_start_replay_bound,
thm_l2_engine_fresh, and thm_l2_engine_fresh_single_probe).
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 4: Cold-Start Bound & Theorem A.1 Fresh-Inputs Half (`thm_l2_engine_fresh`) -/

section FreshL2Engine

open WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator

/-- **Cold-start zero-field replay bound (`sec_estimator.tex:295–299`)**:
    Starting with zero field (`F = 0`) and `N` parallel probes per test at strength `u₀ / √N`,
    `lem_start_pulse` yields `|Tr((σ₀ - ω) A)| ≤ (M u₀² / 2) ‖A‖` for EVERY Hermitian `A`. -/
theorem cold_start_replay_bound {M N : ℕ} (hN : 0 < N) {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (hR_norm : ∀ i, ‖(R i).mat‖ ≤ 1 / 2)
    (u₀ : ℝ) (ω : MState d) (A : HermitianMat d ℂ) :
    let R_rep : Fin (M * N) → HermitianMat d ℂ := fun p => R (finProdFinEquiv.symm p).1
    let σ₀ : MState d := replayState (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) ω
    |σ₀.exp_val A - ω.exp_val A| ≤ ((M : ℝ) * u₀ ^ 2 / 2) * ‖A.mat‖ := by
  intro R_rep σ₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let p_unif : QubitVec (M * N) → ℝ := fun _ => (2 ^ (M * N) : ℝ)⁻¹
  have hp_nn : ∀ z, 0 ≤ p_unif z := fun _ => by positivity
  have hp_sum : ∑ z : QubitVec (M * N), p_unif z = 1 := by
    simp only [p_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Qubit = 2 from rfl, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let G : QubitVec (M * N) → HermitianMat d ℂ := fun z =>
    ∑ p : Fin (M * N), (WeakMeasurement.qubitSign (z p) / Real.sqrt (N : ℝ)) • R_rep p
  let flipAll : Equiv.Perm (QubitVec (M * N)) :=
    { toFun := fun z p => 1 - z p
      invFun := fun z p => 1 - z p
      left_inv := fun z => funext fun p => by dsimp only; generalize h : z p = b; fin_cases b <;> decide
      right_inv := fun z => funext fun p => by dsimp only; generalize h : z p = b; fin_cases b <;> decide }
  have hsym : ∃ σ : Equiv.Perm (QubitVec (M * N)), (∀ z, p_unif (σ z) = p_unif z) ∧ (∀ z, G (σ z) = -G z) := by
    refine ⟨flipAll, fun _ => rfl, fun z => ?_⟩
    apply Subtype.ext
    change (G (flipAll z)).mat = (-G z).mat
    rw [HermitianMat.mat_neg, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [HermitianMat.mat_smul, HermitianMat.mat_smul, ← neg_smul]
    congr 1
    have hq : WeakMeasurement.qubitSign (1 - z p) = -WeakMeasurement.qubitSign (z p) := by
      generalize h : z p = b; fin_cases b <;> simp [WeakMeasurement.qubitSign]
    dsimp only [flipAll, Equiv.coe_fn_mk]
    rw [hq]; ring
  have hbranch : ∀ z : QubitVec (M * N),
      branchH (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) z = u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ) := by
    intro z; apply Subtype.ext
    change (branchH (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) z).mat =
      (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)).mat
    simp only [branchH, G, zero_add, smul_zero, add_zero, HermitianMat.mat_finset_sum,
      HermitianMat.mat_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul]; congr 1; ring
  -- Compute `E[G²] = ∑_i R_i²`, hence `‖E[G²]‖ ≤ M / 4`!
  have hEG2_eq : ∑ z : QubitVec (M * N), (p_unif z : ℂ) • (G z ^ 2).mat =
      ∑ i : Fin M, (R i ^ 2).mat := by
    have hexp : ∀ z : QubitVec (M * N), (G z ^ 2).mat =
        ∑ p₁ : Fin (M * N), ∑ p₂ : Fin (M * N),
          (((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₂).mat) := by
      intro z
      rw [HermitianMat.mat_pow, sq, HermitianMat.mat_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hreal : (WeakMeasurement.qubitSign (z p₁) / Real.sqrt (N : ℝ)) * (WeakMeasurement.qubitSign (z p₂) / Real.sqrt (N : ℝ)) =
          (WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) := by
        rw [div_mul_div_comm, hsq]
      exact hreal
    simp_rw [hexp, Finset.smul_sum]; rw [Finset.sum_comm]
    have hdiag : ∀ p₁ : Fin (M * N),
        ∑ z : QubitVec (M * N), ∑ p₂ : Fin (M * N), (p_unif z : ℂ) •
          ((((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₂).mat)) =
        (((1 / (N : ℝ) : ℝ) : ℂ)) • ((R_rep p₁ ^ 2).mat) := by
      intro p₁
      rw [Finset.sum_comm, Finset.sum_eq_single p₁]
      · have h1 : ∀ z : QubitVec (M * N),
            (p_unif z : ℂ) • ((((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₁)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₁).mat)) =
            (p_unif z : ℂ) • ((((1 / (N : ℝ) : ℝ) : ℂ)) • ((R_rep p₁ ^ 2).mat)) := fun z => by
          have hq : WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₁) = 1 := by
            generalize h : z p₁ = b; fin_cases b <;> simp [WeakMeasurement.qubitSign]
          rw [hq, HermitianMat.mat_pow, sq]
        simp_rw [h1, ← Finset.sum_smul]
        have hsumC : ∑ z : QubitVec (M * N), (p_unif z : ℂ) = 1 := by exact_mod_cast hp_sum
        rw [hsumC, one_smul]
      · intro p₂ _ hne
        -- Flipping bit `p₁` negates `qubitSign (z p₁) * qubitSign (z p₂)`!
        let flip1 : Equiv.Perm (QubitVec (M * N)) :=
          { toFun := fun z p => if p = p₁ then 1 - z p else z p
            invFun := fun z p => if p = p₁ then 1 - z p else z p
            left_inv := fun z => funext fun p => by
              by_cases hp : p = p₁
              · subst hp; simp
              · simp [hp]
            right_inv := fun z => funext fun p => by
              by_cases hp : p = p₁
              · subst hp; simp
              · simp [hp] }
        have hneg : ∑ z : QubitVec (M * N), (p_unif z : ℂ) •
              ((((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₂).mat)) =
            - ∑ z : QubitVec (M * N), (p_unif z : ℂ) •
              ((((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₂).mat)) := by
          conv_lhs => rw [← Equiv.sum_comp flip1]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : flip1 z p₁ = 1 - z p₁ := by simp [flip1]
          have h2 : flip1 z p₂ = z p₂ := by simp [flip1, hne]
          have hq : WeakMeasurement.qubitSign (1 - z p₁) = -WeakMeasurement.qubitSign (z p₁) := by
            generalize h : z p₁ = b; fin_cases b <;> simp [WeakMeasurement.qubitSign]
          rw [h1, h2, hq, ← smul_neg, ← neg_smul]
          congr 2; push_cast; ring
        have h2eq : (2 : ℂ) • (∑ z : QubitVec (M * N), (p_unif z : ℂ) •
            ((((WeakMeasurement.qubitSign (z p₁) * WeakMeasurement.qubitSign (z p₂)) / (N : ℝ) : ℝ) : ℂ) • ((R_rep p₁).mat * (R_rep p₂).mat))) = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
        have hne2 : (2 : ℂ) ≠ 0 := by norm_num
        exact (smul_eq_zero.mp h2eq).resolve_left hne2
      · simp
    simp_rw [hdiag]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ t : Fin N, (((1 / (N : ℝ) : ℝ) : ℂ)) • ((R_rep (finProdFinEquiv (i, t)) ^ 2).mat) =
        (((1 / (N : ℝ) : ℝ) : ℂ)) • ((R i ^ 2).mat) := fun t => by
      dsimp only [R_rep]; rw [Equiv.symm_apply_apply]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hcancel : (N : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ)) = 1 := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [one_div]; exact mul_inv_cancel₀ hNne
    rw [hcancel, one_smul]
  have hEG2_norm : ‖∑ z : QubitVec (M * N), (p_unif z : ℂ) • (G z ^ 2).mat‖ ≤ (M : ℝ) / 4 := by
    rw [hEG2_eq]
    calc ‖∑ i : Fin M, (R i ^ 2).mat‖
        ≤ ∑ i : Fin M, ‖(R i ^ 2).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin M, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsq : ‖(R i ^ 2).mat‖ = ‖(R i).mat‖ ^ 2 := by
            rw [HermitianMat.mat_pow, sq, sq]; simpa [(R i).H] using Matrix.l2_opNorm_conjTranspose_mul_self (R i).mat
          rw [hsq]; have := hR_norm i; nlinarith [norm_nonneg (R i).mat]
      _ = (M : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Pointwise time-`t` bound via `lem_start_pulse` + `abs_exp_val_le_l2_opNorm`!
  have ht_bound : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      |(reducedDataState (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).exp_val A - ω.exp_val A| ≤
        ((M : ℝ) * u₀ ^ 2 / 2) * ‖A.mat‖ := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hsp := lem_start_pulse p_unif G hp_nn hp_sum hsym 0 A u₀ ht.1 ht.2
    simp only [HermitianMat.mat_zero, norm_zero, add_zero] at hsp
    let D_t : HermitianMat d ℂ :=
      ⟨(∑ z : QubitVec (M * N), (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)) t A.mat) - A.mat, by
        show ((∑ z : QubitVec (M * N), (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • 0) t A.mat) - A.mat)ᴴ = _
        rw [Matrix.conjTranspose_sub, A.H, Matrix.conjTranspose_sum]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1; unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, A.H, Matrix.mul_assoc]⟩
    have hdiff_eq : (reducedDataState (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).exp_val A - ω.exp_val A =
        ω.exp_val D_t := by
      change ((reducedDataState 0 R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).m * A.mat).trace.re -
          (ω.m * A.mat).trace.re = (ω.m * D_t.mat).trace.re
      rw [reducedDataState_eq_avg, ← Complex.sub_re, ← Matrix.trace_sub]
      congr 1
      change _ = (ω.m * ((∑ z : QubitVec (M * N),
        (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)) t A.mat) - A.mat)).trace
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
      congr 1
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
        Matrix.mul_sum, Matrix.trace_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, hbranch z]
      have hcoef : (((1 : ℝ) / (2 ^ (M * N) : ℝ) : ℂ)) = (p_unif z : ℂ) := by
        dsimp only [p_unif]; simp [one_div]
      rw [hcoef]; congr 1
      unfold heis
      calc (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t * ω.m * (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat).trace
          = (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t * (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat) * unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t).trace :=
            Matrix.trace_mul_comm _ _
        _ = (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat * unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)).trace := by
            simp only [Matrix.mul_assoc]
    rw [hdiff_eq]
    calc |ω.exp_val D_t| ≤ ‖D_t.mat‖ := abs_exp_val_le_l2_opNorm ω D_t
      _ ≤ 2 * u₀ ^ 2 * ‖∑ z : QubitVec (M * N), (p_unif z : ℂ) • (G z ^ 2).mat‖ * ‖A.mat‖ := hsp
      _ ≤ 2 * u₀ ^ 2 * ((M : ℝ) / 4) * ‖A.mat‖ := by gcongr
      _ = ((M : ℝ) * u₀ ^ 2 / 2) * ‖A.mat‖ := by ring
  -- Integrate `t ∈ [0, 1]` via `replayState_exp_val`!
  have hcont : Continuous (fun t => (reducedDataState (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).exp_val A) := by
    have heq : (fun t => (reducedDataState (0 : HermitianMat d ℂ) R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).exp_val A) =
        fun t => ∑ x : d, ∑ y : d, ((reducedDataState 0 R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).m x y * A.mat y x).re :=
      funext fun t => by
        change ((reducedDataState 0 R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).m * A.mat).trace.re = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [heq]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      Complex.continuous_re.comp ((continuous_reducedDataState_entry _ _ _ _ x y).mul continuous_const)
  have hsub_int : σ₀.exp_val A - ω.exp_val A =
      ∫ t in (0 : ℝ)..1, ((reducedDataState 0 R_rep (u₀ / Real.sqrt (N : ℝ)) ω t).exp_val A - ω.exp_val A) := by
    rw [replayState_exp_val, intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_int, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((M : ℝ) * u₀ ^ 2 / 2) * ‖A.mat‖)
    fun t ht => ?_).trans_eq (by norm_num)
  rw [Real.norm_eq_abs]; exact ht_bound t (Set.uIoc_subset_uIcc ht)

/-! ### Concrete Fresh-Inputs L² Engine (`thm_l2_engine_fresh` & `thm_l2_engine_fresh_single_probe`) -/

/-- Universal batch multiplier `Λ_fresh` for Theorem A.1 Fresh Inputs (`≥ feedbackParLambda 12` and
    `≥ 16384 * subgaussianMGFConst`). -/
def freshEngineLambda : ℝ :=
  (2 : ℝ) ^ (59 : ℕ)

/-- The integer multiplier dominates both analytic lower bounds. -/
lemma freshEngineLambda_bounds :
    feedbackParLambda 12 ≤ freshEngineLambda ∧
    16384 * subgaussianMGFConst ≤ freshEngineLambda := by
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hexp8 : Real.exp 8 ≤ 3 ^ 8 := by
    have h1 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 8
  have hexp23 : Real.exp 23 ≤ 3 ^ 23 := by
    have h1 : Real.exp 23 = (Real.exp 1) ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 23
  have hsubg : 16384 * WUP.FeedbackInfo.subgaussianMGFConst ≤ (2 : ℝ) ^ (59 : ℕ) := by
    unfold WUP.FeedbackInfo.subgaussianMGFConst
    calc 16384 * Real.exp 23 ≤ 16384 * (3 : ℝ) ^ 23 := by gcongr
      _ ≤ (2 : ℝ) ^ (59 : ℕ) := by norm_num
  have hpar : WUP.FeedbackInfo.feedbackParLambda 12 ≤ (2 : ℝ) ^ (59 : ℕ) := by
    unfold WUP.FeedbackInfo.feedbackParLambda WUP.FeedbackInfo.feedbackGeneralLambda
      WUP.FeedbackInfo.feedbackNoiseConst
    dsimp only
    have hmax12 : max (12 : ℝ) 12 = 12 := max_self 12
    rw [hmax12]
    refine max_le (by norm_num) ?_
    have hCfb : Real.sqrt (8 * Real.exp 8 * max 1 ((1 : ℝ) / 1024) *
        (max (18 * (4 : ℝ) ^ 2 * 1) (4 * 0 / 32) + 3 * (12 + 1) / 512 +
          1 / 8 * (1 / (16 * (1 + 1 / 8))) ^ 2 / 512 + 1 / 512)) ≤ 2 ^ 14 := by
      have harg : 8 * Real.exp 8 * max 1 ((1 : ℝ) / 1024) *
          (max (18 * (4 : ℝ) ^ 2 * 1) (4 * 0 / 32) + 3 * (12 + 1) / 512 +
            1 / 8 * (1 / (16 * (1 + 1 / 8))) ^ 2 / 512 + 1 / 512) ≤ ((2 : ℝ) ^ 14) ^ 2 := by
        have hm1 : max (1 : ℝ) ((1 : ℝ) / 1024) = 1 := max_eq_left (by norm_num)
        have hm2 : max (18 * (4 : ℝ) ^ 2 * 1) (4 * 0 / 32) = 288 := by norm_num
        rw [hm1, hm2]
        nlinarith [hexp8]
      exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by positivity))
    have hCz : Real.sqrt (3 * (12 + 1 : ℝ) / 1024) ≤ 1 := by
      refine (Real.sqrt_le_sqrt (by norm_num : 3 * (12 + 1 : ℝ) / 1024 ≤ 1)).trans_eq Real.sqrt_one
    have hbase : 0 ≤ 8192 * (2 * Real.sqrt (8 * Real.exp 8 * max 1 ((1 : ℝ) / 1024) *
        (max (18 * (4 : ℝ) ^ 2 * 1) (4 * 0 / 32) + 3 * (12 + 1) / 512 +
          1 / 8 * (1 / (16 * (1 + 1 / 8))) ^ 2 / 512 + 1 / 512)) +
        Real.sqrt (3 * (12 + 1) / 1024)) := by positivity
    calc (8192 * (2 * Real.sqrt _ + Real.sqrt _)) ^ 2
        ≤ (8192 * (2 * (2 : ℝ) ^ 14 + 1)) ^ 2 :=
          pow_le_pow_left₀ hbase (by linarith) 2
      _ ≤ (2 : ℝ) ^ (59 : ℕ) := by norm_num
  exact ⟨hpar, hsubg⟩

/-- Universal copy-budget constant `C_fresh` for `O((γ η)⁻² log³ X)` copies in Theorem A.1 Fresh Inputs. -/
def freshEngineCopyConst : ℝ :=
  9 * (freshEngineLambda + 1) * 45056 ^ 2

/-- Concrete parameters of the Fresh-Inputs L² Engine (`app_measurement.tex:38–56`, `sec_estimator.tex:288–312`).
    `singleProbe = false` uses `N = 4^⌈log₂ X⌉` parallel probes (`V_ω + M / X`);
    `singleProbe = true` uses `N = 1` single probe per test (`∑_i Tr(ω D_i) + M / X`). -/
structure FreshEngineParams (X η γ : ℝ) (singleProbe : Bool) where
  kX : ℕ := Nat.clog 2 ⌈X⌉₊
  N : ℕ := if singleProbe then 1 else 4 ^ (Nat.clog 2 ⌈X⌉₊)
  g : ℕ := 2 * (Nat.clog 2 ⌈X⌉₊) + 2
  r : ℕ := max (2 * (Nat.clog 2 ⌈X⌉₊) + 2) ⌈10 * ((2 * (Nat.clog 2 ⌈X⌉₊) + 2 : ℕ) : ℝ) / η⌉₊
  s : ℕ := rotStep (max (2 * (Nat.clog 2 ⌈X⌉₊) + 2) ⌈10 * ((2 * (Nat.clog 2 ⌈X⌉₊) + 2 : ℕ) : ℝ) / η⌉₊) γ
  B : ℕ := ⌈freshEngineLambda * (rotStep (max (2 * (Nat.clog 2 ⌈X⌉₊) + 2) ⌈10 * ((2 * (Nat.clog 2 ⌈X⌉₊) + 2 : ℕ) : ℝ) / η⌉₊) γ : ℝ)⌉₊
  aStar : ℕ := Nat.clog 4 ⌈9216 * ((max (2 * (Nat.clog 2 ⌈X⌉₊) + 2) ⌈10 * ((2 * (Nat.clog 2 ⌈X⌉₊) + 2 : ℕ) : ℝ) / η⌉₊ : ℕ) : ℝ) / γ⌉₊

/-- Canonical default instance of `FreshEngineParams X η γ singleProbe`. -/
def freshParams (X η γ : ℝ) (singleProbe : Bool) : FreshEngineParams X η γ singleProbe := {}

/-- Total single-copy budget `(g + 1) * s * B` of the Fresh-Inputs L² Engine. -/
def freshEngineNumCopies (X η γ : ℝ) (singleProbe : Bool) : ℕ :=
  let P := freshParams X η γ singleProbe
  (P.g + 1) * P.s * P.B

/-- Step-`k` power-of-2 exponent `e_k` (`u_k = 2^{-e_k}`): `e_0 = a_* + g`, `e_j = a_* + (g - 1 - q_j)`. -/
def freshStepExp (X η γ : ℝ) (singleProbe : Bool) (k : ℕ) : ℕ :=
  let P := freshParams X η γ singleProbe
  if k = 0 then P.aStar + P.g else P.aStar + (P.g - 1 - (k - 1) / P.s)

/-- Step-`k` weak-measurement strength `u_k = (1 / 2) ^ e_k`. -/
def freshStepU (X η γ : ℝ) (singleProbe : Bool) (k : Fin ((freshParams X η γ singleProbe).g * rotStep (freshParams X η γ singleProbe).r γ + 1)) : ℝ :=
  (1 / 2 : ℝ) ^ (freshStepExp X η γ singleProbe k.val)

/-- Final-turn strength `u_* = (1 / 2) ^ a_*`. -/
def freshUStar (X η γ : ℝ) (singleProbe : Bool) : ℝ :=
  (1 / 2 : ℝ) ^ (freshParams X η γ singleProbe).aStar

/-- Positive-integer offset cell count `M_cell k i = √N / τ_k ∈ ℕ⁺` (Blueprint §4.2). -/
def freshCellCount (X η γ : ℝ) (singleProbe : Bool) (k : ℕ) : ℕ :=
  let P := freshParams X η γ singleProbe
  if singleProbe then 2 ^ (P.kX + 1 + freshStepExp X η γ singleProbe k)
  else 2 ^ (2 * P.kX + 1 + freshStepExp X η γ singleProbe k)

lemma freshParams_N_pos (X η γ : ℝ) (singleProbe : Bool) : 0 < (freshParams X η γ singleProbe).N := by
  dsimp only [freshParams]; split_ifs <;> positivity

/-- Concrete Protocol C.2 instance for Theorem A.1 Fresh Inputs (`singleProbe = false` for `N = 4^kX`,
    `singleProbe = true` for `N = 1`), starting with zero field at step 0 and field `-16 u_j² Q(ĉ_j) / γ`
    at steps `j = 1, ..., g * s`. -/
def freshEngineProtocol {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (X η γ : ℝ) (singleProbe : Bool) :
    FeedbackProtocol (freshParams X η γ singleProbe).r (freshParams X η γ singleProbe).g M
      (freshParams X η γ singleProbe).B γ :=
  let fp := freshParams X η γ singleProbe
  let R_rep := repTestsR (N := fp.N) tests
  let u0 := freshStepU X η γ singleProbe 0
  let Q0_q := (probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)
  let eShot0 : (Σ _i : Fin M, Fin fp.N) ≃ Fin (∑ _i : Fin M, fp.N) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  let perm0 : Fin (∑ _i : Fin M, fp.N) ≃ Fin (M * fp.N) :=
    eShot0.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  let shotLaw0 : ProbDistribution (Fin (∑ _i : Fin M, fp.N) → Bool) :=
    probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q))) Q0_q
  parallelProbeProtocol (r := fp.r) (g := fp.g) (B := fp.B) (γ := γ)
    (freshParams_N_pos X η γ singleProbe) tests ω
    (freshStepU X η γ singleProbe) (fun _ => by unfold freshStepU; positivity)
    (fun _ => fp.N) (fun _ => freshParams_N_pos X η γ singleProbe)
    (fun k _ => freshCellCount X η γ singleProbe k) (fun k _ => by unfold freshCellCount; split_ifs <;> positivity)
    (fun _ => 1) (fun _ => by norm_num) shotLaw0

/-- Classical transcript type of `freshEngineProtocol`. -/
abbrev FreshEngineRecord {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (X η γ : ℝ) (singleProbe : Bool) : Type :=
  DepPrefix (freshEngineProtocol tests ω X η γ singleProbe).StepOut
    ((freshParams X η γ singleProbe).g * rotStep (freshParams X η γ singleProbe).r γ + 1)

/-- Genuine randomized replay output state `σ(rec) = ∑_{j > 0} π_j σ_j(rec)` on one more copy of `ω`
    (drawing step `j > 0` from `π` and forgetting the setting, `sec_estimator.tex:310–311`). -/
def freshEngineReplayState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) {X η γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (singleProbe : Bool)
    (rec : FreshEngineRecord tests ω X η γ singleProbe) : MState d :=
  let fp := freshParams X η γ singleProbe
  let P := freshEngineProtocol tests ω X η γ singleProbe
  let R_rep := repTestsR (N := fp.N) tests
  let PosIdx := { j : Fin (fp.g * rotStep fp.r γ + 1) // 0 < j.val }
  have hg : 1 ≤ fp.g := by dsimp only [fp, freshParams]; omega
  have hgr : fp.g ≤ fp.r := le_max_left _ _
  have hsched := circular_rotation_schedule fp.r fp.g γ hg hgr hγ0 hγ1
  let piDist : ProbDistribution PosIdx :=
    ProbDistribution.mk' (fun j => P.piWeight j.1)
      (fun j => (hsched.2.2.2.2.2.1 j.1 j.2).1)
      (by
        have hsum := hsched.2.2.2.2.2.2
        have hbij : ∑ j : PosIdx, P.piWeight j.1 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val), P.piWeight j := by
          refine Finset.sum_bij (fun j _ => j.1)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]; exact hsum)
  mixState piDist fun j =>
    let y_past := P.yPastOf rec j.1
    let y_ext : Fin (fp.g * rotStep fp.r γ + 1) → Fin M → ℝ :=
      fun k i => if hk : k.val < j.1.val then y_past ⟨k.val, hk⟩ i else 0
    replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j.1) γ
      (pathPred (rotp fp.r fp.g γ) y_ext j.1)) R_rep
      (freshStepU X η γ singleProbe j.1 / Real.sqrt (fp.N : ℝ)) ω

set_option maxHeartbeats 3200000 in
/-- Unified master proof for BOTH `thm_l2_engine_fresh` (`singleProbe = false`) and
    `thm_l2_engine_fresh_single_probe` (`singleProbe = true`)! -/
private theorem thm_l2_engine_fresh_aux {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v : ℝ) (hv_min : ∀ τ : MState d, v ≤ totalVar tests τ)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (singleProbe : Bool) :
    let P := freshEngineProtocol tests ω X η γ singleProbe
    let u_star := freshUStar X η γ singleProbe
    let W_target : ℝ := if singleProbe then (∑ i : Fin M, ω.exp_val (tests i).D) + (M : ℝ) / X
                        else totalVar tests ω + (M : ℝ) / X
    ((freshEngineNumCopies X η γ singleProbe : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) -
        (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v + γ * W_target)) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i -
          (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)|) ≤
      1 / X) := by
  intro P u_star W_target
  let fp := freshParams X η γ singleProbe
  let b : Fin M → ℝ := fun i => (tests i).testMean ω
  have hX_pos : 0 < X := by linarith
  have hkX_pos : 0 < fp.kX := by
    dsimp only [fp, freshParams]
    have hceil2 : 2 ≤ ⌈X⌉₊ := by
      have h1 : (1 : ℝ) < X := by linarith
      have : 1 < ⌈X⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
      omega
    exact Nat.clog_pos (by norm_num) (by omega)
  have h2kX_ge : X ≤ (2 : ℝ) ^ fp.kX := by
    have h1 : ⌈X⌉₊ ≤ 2 ^ fp.kX := Nat.le_pow_clog (by norm_num) ⌈X⌉₊
    exact (Nat.le_ceil X).trans (by exact_mod_cast h1)
  have h4kX_ge : X ^ 2 ≤ (4 : ℝ) ^ fp.kX := by
    have h1 : X ^ 2 ≤ ((2 : ℝ) ^ fp.kX) ^ 2 := pow_le_pow_left₀ hX_pos.le h2kX_ge 2
    have h2 : ((2 : ℝ) ^ fp.kX) ^ 2 = (4 : ℝ) ^ fp.kX := by
      rw [← pow_mul, mul_comm fp.kX 2, pow_mul]; norm_num
    linarith
  have hL_ge1 : 1 ≤ Real.logb 2 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hX_pos]
    simpa using hX_2
  have hL_eq : max 1 (Real.logb 2 X) = Real.logb 2 X := max_eq_right hL_ge1
  have hkX_le : (fp.kX : ℝ) ≤ 3 * Real.logb 2 X := by
    have hpred_lt : 2 ^ (fp.kX - 1) < ⌈X⌉₊ := by
      by_contra hle; push Not at hle
      have h1 : fp.kX ≤ fp.kX - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hceil_lt : (⌈X⌉₊ : ℝ) < 2 * X := by
      have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
      linarith
    have h2lt : (2 : ℝ) ^ (fp.kX - 1) < 2 * X := lt_trans (by exact_mod_cast hpred_lt) hceil_lt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (fp.kX - 1)) h2lt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) hX_pos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
    have hk_sub : ((fp.kX - 1 : ℕ) : ℝ) = (fp.kX : ℝ) - 1 := by
      rw [Nat.cast_sub hkX_pos]; norm_num
    rw [hk_sub] at hlog; linarith
  have hg_ge1 : 1 ≤ fp.g := by dsimp only [fp, freshParams]; omega
  have hgr : fp.g ≤ fp.r := le_max_left _ _
  have hr1 : 1 ≤ fp.r := le_trans hg_ge1 hgr
  have hr_pos : (0 : ℝ) < (fp.r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_ge_eta : 10 * (fp.g : ℝ) / η ≤ (fp.r : ℝ) := by
    have h1 : ⌈10 * (fp.g : ℝ) / η⌉₊ ≤ fp.r := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨hs_pos_nat, hs_ge, hs_le⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (fp.s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hΛ_ge_par : feedbackParLambda 12 ≤ freshEngineLambda := freshEngineLambda_bounds.1
  have hΛ_ge_1 : 1 ≤ freshEngineLambda := le_trans (le_max_left _ _) hΛ_ge_par
  have hΛ_pos : 0 < freshEngineLambda := lt_of_lt_of_le zero_lt_one hΛ_ge_1
  have hB_ge : freshEngineLambda * (fp.s : ℝ) ≤ (fp.B : ℝ) := Nat.le_ceil _
  have hB_r : 0 < (fp.B : ℝ) := lt_of_lt_of_le (mul_pos hΛ_pos hs_pos) hB_ge
  -- =========================================================================
  -- PART 1: Copy budget `(g + 1) * s * B ≤ freshEngineCopyConst * (γ η)⁻² * (max 1 (log₂ X))³`
  -- =========================================================================
  have hcopies : (freshEngineNumCopies X η γ singleProbe : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3 := by
    rw [hL_eq]
    have hg_le : (fp.g : ℝ) ≤ 8 * Real.logb 2 X := by
      have : (fp.g : ℝ) = 2 * (fp.kX : ℝ) + 2 := by dsimp only [fp, freshParams]; push_cast; ring
      linarith
    have hg1_le : ((fp.g + 1 : ℕ) : ℝ) ≤ 9 * Real.logb 2 X := by push_cast; linarith
    have hr_le : (fp.r : ℝ) ≤ 88 * Real.logb 2 X / η := by
      have hmax : (fp.r : ℝ) = (⌈10 * (fp.g : ℝ) / η⌉₊ : ℝ) := by
        have hle : fp.g ≤ ⌈10 * (fp.g : ℝ) / η⌉₊ := by
          have : (fp.g : ℝ) ≤ 10 * (fp.g : ℝ) / η := by
            rw [le_div_iff₀ hη0]; nlinarith [Nat.cast_nonneg (α := ℝ) fp.g]
          exact Nat.le_ceil _ |> fun h => by exact_mod_cast this.trans h
        change ((max fp.g ⌈10 * (fp.g : ℝ) / η⌉₊ : ℕ) : ℝ) = _
        rw [max_eq_right hle]
      rw [hmax]
      have hceil_lt : (⌈10 * (fp.g : ℝ) / η⌉₊ : ℝ) ≤ 10 * (fp.g : ℝ) / η + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hg1_r : (1 : ℝ) ≤ (fp.g : ℝ) := by exact_mod_cast hg_ge1
      have h1_le : (1 : ℝ) ≤ (fp.g : ℝ) / η := by rw [le_div_iff₀ hη0]; linarith
      have hdiv11 : 10 * (fp.g : ℝ) / η + (fp.g : ℝ) / η = 11 * (fp.g : ℝ) / η := by ring
      have h11 : 10 * (fp.g : ℝ) / η + 1 ≤ 11 * (fp.g : ℝ) / η := by linarith
      calc (⌈10 * (fp.g : ℝ) / η⌉₊ : ℝ) ≤ 11 * (fp.g : ℝ) / η := hceil_lt.trans h11
        _ ≤ 11 * (8 * Real.logb 2 X) / η := by gcongr
        _ = 88 * Real.logb 2 X / η := by ring
    have hs_le' : (fp.s : ℝ) ≤ 45056 * Real.logb 2 X / (γ * η) := by
      calc (fp.s : ℝ) ≤ 512 * ((fp.r : ℝ) / γ) := hs_le
        _ ≤ 512 * ((88 * Real.logb 2 X / η) / γ) := by gcongr
        _ = 45056 * Real.logb 2 X / (γ * η) := by ring
    have hB_le : (fp.B : ℝ) ≤ (freshEngineLambda + 1) * (fp.s : ℝ) := by
      have h1 : (fp.B : ℝ) ≤ freshEngineLambda * (fp.s : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (1 : ℝ) ≤ (fp.s : ℝ) := by exact_mod_cast hs_pos_nat
      linarith
    have hnum_eq : (freshEngineNumCopies X η γ singleProbe : ℝ) = ((fp.g + 1 : ℕ) : ℝ) * (fp.s : ℝ) * (fp.B : ℝ) := by
      unfold freshEngineNumCopies; push_cast; rfl
    rw [hnum_eq]
    calc ((fp.g + 1 : ℕ) : ℝ) * (fp.s : ℝ) * (fp.B : ℝ)
        ≤ (9 * Real.logb 2 X) * (fp.s : ℝ) * ((freshEngineLambda + 1) * (fp.s : ℝ)) := by gcongr
      _ = 9 * (freshEngineLambda + 1) * (fp.s : ℝ) ^ 2 * Real.logb 2 X := by ring
      _ ≤ 9 * (freshEngineLambda + 1) * (45056 * Real.logb 2 X / (γ * η)) ^ 2 * Real.logb 2 X := by gcongr
      _ = freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (Real.logb 2 X) ^ 3 := by
          unfold freshEngineCopyConst; field_simp [hγ0.ne', hη0.ne']
  -- =========================================================================
  -- PART 2: Strength bounds `γ / (36868 r) < u_*² ≤ γ / (9216 r)` & `W` setup
  -- =========================================================================
  have haStar_pos : 0 < fp.aStar := by
    have hgt1 : 1 < ⌈9216 * (fp.r : ℝ) / γ⌉₊ := Nat.lt_ceil.mpr (by
      have hr1_r : (1 : ℝ) ≤ (fp.r : ℝ) := by exact_mod_cast hr1
      have h1 : (1 : ℝ) ≤ (fp.r : ℝ) / γ := by rw [le_div_iff₀ hγ0]; linarith
      have h9216 : 9216 * (fp.r : ℝ) / γ = 9216 * ((fp.r : ℝ) / γ) := by ring
      push_cast; linarith)
    exact Nat.clog_pos (by norm_num) hgt1
  have hu_star_sq_eq : u_star ^ 2 = ((4 : ℝ) ^ fp.aStar)⁻¹ := by
    dsimp only [u_star, freshUStar, fp]
    rw [← pow_mul, mul_comm _ 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  have hu_star_sq_le : u_star ^ 2 ≤ γ / (9216 * (fp.r : ℝ)) := by
    have h1 : 9216 * (fp.r : ℝ) / γ ≤ (4 : ℝ) ^ fp.aStar := by
      have hceil := Nat.le_ceil (9216 * (fp.r : ℝ) / γ)
      have hclog : ⌈9216 * (fp.r : ℝ) / γ⌉₊ ≤ 4 ^ fp.aStar := Nat.le_pow_clog (by norm_num) _
      exact hceil.trans (by exact_mod_cast hclog)
    rw [hu_star_sq_eq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 hγ0.le
    rw [div_mul_cancel₀ _ hγ0.ne'] at hmul; linarith
  have hu_star_sq_gt : γ / (36868 * (fp.r : ℝ)) < u_star ^ 2 := by
    have hr1_r : (1 : ℝ) ≤ (fp.r : ℝ) := by exact_mod_cast hr1
    have h2 : (1 : ℝ) ≤ (fp.r : ℝ) / γ := by rw [le_div_iff₀ hγ0]; linarith
    have hdiv1 : 9216 * (fp.r : ℝ) / γ + (fp.r : ℝ) / γ = 9217 * (fp.r : ℝ) / γ := by ring
    have hceil_lt : (⌈9216 * (fp.r : ℝ) / γ⌉₊ : ℝ) < 9217 * (fp.r : ℝ) / γ := by
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9216 * (fp.r : ℝ) / γ by positivity)
      linarith
    have hpred_nat : 4 ^ (fp.aStar - 1) < ⌈9216 * (fp.r : ℝ) / γ⌉₊ := by
      by_contra hle; push Not at hle
      have h1 : fp.aStar ≤ fp.aStar - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hpred : (4 : ℝ) ^ (fp.aStar - 1) < (⌈9216 * (fp.r : ℝ) / γ⌉₊ : ℝ) := by exact_mod_cast hpred_nat
    have h4a_lt : (4 : ℝ) ^ fp.aStar < 36868 * (fp.r : ℝ) / γ := by
      have hpow : (4 : ℝ) ^ fp.aStar = 4 * (4 : ℝ) ^ (fp.aStar - 1) := by
        conv_lhs => rw [show fp.aStar = (fp.aStar - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h4_9217 : 4 * (9217 * (fp.r : ℝ) / γ) = 36868 * (fp.r : ℝ) / γ := by ring
      linarith
    rw [hu_star_sq_eq, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right h4a_lt hγ0
    rw [div_mul_cancel₀ _ hγ0.ne'] at hmul; linarith
  -- Choose tight `W := (if singleProbe then ∑_i Tr(ω D_i) else V_ω) + M / (4 X) ≤ W_target`!
  let W : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / (4 * X)
  have hW_le_target : W ≤ W_target := by
    dsimp only [W, W_target]
    have hM_nn : 0 ≤ (M : ℝ) / X := by positivity
    have h4 : (M : ℝ) / (4 * X) = (1 / 4 : ℝ) * ((M : ℝ) / X) := by ring
    split_ifs <;> linarith
  have hW_ge_Vb : totalVar tests ω + vecNormSq b / (fp.N : ℝ) ≤ W := by
    by_cases hsp : singleProbe = true
    · have hN1 : (fp.N : ℝ) = 1 := by dsimp only [fp, freshParams]; simp [hsp]
      have hW_eq : W = (∑ i : Fin M, ω.exp_val (tests i).D) + (M : ℝ) / (4 * X) := by dsimp only [W]; simp [hsp]
      rw [hN1, div_one, hW_eq]
      have hsumD : totalVar tests ω + vecNormSq b = ∑ i : Fin M, ω.exp_val (tests i).D := by
        unfold totalVar vecNormSq QuantumTest.testVar QuantumTest.testMean
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp only [b, QuantumTest.testMean]; ring
      linarith [show 0 ≤ (M : ℝ) / (4 * X) by positivity]
    · have hN4 : (fp.N : ℝ) = (4 : ℝ) ^ fp.kX := by
        have : fp.N = 4 ^ fp.kX := by dsimp only [fp, freshParams]; simp [hsp]
        rw [this]; push_cast; rfl
      have hW_eq : W = totalVar tests ω + (M : ℝ) / (4 * X) := by dsimp only [W]; simp [hsp]
      rw [hN4, hW_eq]
      have hb_le : vecNormSq b ≤ (M : ℝ) / 4 := by
        unfold vecNormSq
        calc ∑ i : Fin M, (b i) ^ 2
            ≤ ∑ _i : Fin M, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => by
              have h1 := (abs_exp_val_le_l2_opNorm ω (tests i).R).trans (hR_norm i)
              rw [abs_le] at h1; dsimp only [b, QuantumTest.testMean]; nlinarith
          _ = (M : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h4X : (4 : ℝ) ^ fp.kX ≥ X := le_trans (by nlinarith [hX_2]) h4kX_ge
      have hdiv : vecNormSq b / (4 : ℝ) ^ fp.kX ≤ (M : ℝ) / (4 * X) := by
        calc vecNormSq b / (4 : ℝ) ^ fp.kX
            ≤ ((M : ℝ) / 4) / (4 : ℝ) ^ fp.kX := div_le_div_of_nonneg_right hb_le (by positivity)
          _ ≤ ((M : ℝ) / 4) / X := div_le_div_of_nonneg_left (by positivity) hX_pos h4X
          _ = (M : ℝ) / (4 * X) := by ring
      linarith
  -- =========================================================================
  -- PART 3: Step-0 cold-start verification (`hnoise0` with `C_noise0 = 12` & `‖β₀‖² ≤ M³ u₀⁴`)
  -- =========================================================================
  have hu0_eq : freshStepU X η γ singleProbe 0 = u_star / (2 : ℝ) ^ fp.g := by
    dsimp only [u_star]
    unfold freshStepU freshStepExp freshUStar
    simp only [Fin.val_zero, ↓reduceIte, pow_add, one_div, inv_pow]; ring
  have h2g_ge : 4 * X ^ 2 ≤ (2 : ℝ) ^ fp.g := by
    have hg_eq : fp.g = 2 * fp.kX + 2 := rfl
    have h1 : (2 : ℝ) ^ fp.g = 4 * (4 : ℝ) ^ fp.kX := by
      rw [hg_eq, pow_add, pow_mul]; norm_num; ring
    rw [h1]; linarith
  have hu0_sq_le : (freshStepU X η γ singleProbe 0) ^ 2 ≤ u_star ^ 2 / (16 * X ^ 4) := by
    rw [hu0_eq, div_pow]
    have hsq : 16 * X ^ 4 ≤ ((2 : ℝ) ^ fp.g) ^ 2 := by
      calc 16 * X ^ 4 = (4 * X ^ 2) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ fp.g) ^ 2 := pow_le_pow_left₀ (by positivity) h2g_ge 2
    exact div_le_div_of_nonneg_left (sq_nonneg u_star) (by positivity) hsq
  have hM2u0_le : (M : ℝ) ^ 2 * (freshStepU X η γ singleProbe 0) ^ 2 ≤ (M : ℝ) / (4 * X) := by
    by_cases hM0 : M = 0
    · simp [hM0]
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
      have hu1 : u_star ^ 2 ≤ 1 := hu_star_sq_le.trans (by
        rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ (fp.r : ℝ) by exact_mod_cast hr1])
      have hM2 : (M : ℝ) ^ 2 ≤ (M : ℝ) * X := by nlinarith [hX_M, Nat.cast_nonneg (α := ℝ) M]
      calc (M : ℝ) ^ 2 * (freshStepU X η γ singleProbe 0) ^ 2
          ≤ (M : ℝ) ^ 2 * (u_star ^ 2 / (16 * X ^ 4)) := mul_le_mul_of_nonneg_left hu0_sq_le (sq_nonneg _)
        _ ≤ (M : ℝ) ^ 2 * (1 / (16 * X ^ 4)) := by gcongr
        _ ≤ ((M : ℝ) * X) * (1 / (16 * X ^ 4)) := by gcongr
        _ = (M : ℝ) / (16 * X ^ 3) := by field_simp [hX_pos.ne']
        _ ≤ (M : ℝ) / (4 * X) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith : 0 < 4 * X) (by nlinarith [hX_2, sq_nonneg X])
  let R_rep := repTestsR (N := fp.N) tests
  let u0 := freshStepU X η γ singleProbe 0
  let σ₀ := replayState (0 : HermitianMat d ℂ) R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω
  have hN_pos : (0 : ℝ) < (fp.N : ℝ) := Nat.cast_pos.mpr (freshParams_N_pos X η γ singleProbe)
  have hsqrtN_pos : 0 < Real.sqrt (fp.N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hu0_pos : 0 < u0 := by dsimp only [u0, freshStepU]; positivity
  -- Perm at step 0 for `shotLaw0`
  let eShot0 : (Σ _i : Fin M, Fin fp.N) ≃ Fin (P.S_shot 0) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ _i : Fin M, (if 0 = 0 then fp.N else fp.N)
      simp [Fintype.card_sigma, Fintype.card_fin])
  let perm0 : Fin (P.S_shot 0) ≃ Fin (M * fp.N) :=
    eShot0.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  have hperm0_coord : ∀ q : Fin (P.S_shot 0), (finProdFinEquiv.symm (perm0 q)).1 = P.shotCoord 0 q := fun q => by
    dsimp only [perm0, FeedbackProtocol.shotCoord]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
    have heq_type : (fun i : Fin M => P.N_cnt 0 i) = (fun _ : Fin M => fp.N) := funext fun _ => by
      dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
    have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => fp.N) (q' : Fin (∑ i : Fin M, f i)),
        ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ i : Fin M, Fin (f i)) = ∑ i : Fin M, f i)).symm q').1 =
        ((Fintype.equivFinOfCardEq (by simp [hf, Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ i : Fin M, f i)).symm q').1 := by
      intro f hf; subst hf; intro q'; rfl
    exact (h1 (fun i => P.N_cnt 0 i) heq_type q).symm
  have hshot0_eq : (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) =
      probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
        ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)) := by
    dsimp only [P, freshEngineProtocol, parallelProbeProtocol]
    simp only [Fin.val_zero, ↓reduceDIte]; rfl
  -- Step-0 noise condition (`C_noise0 = 12`) via `cold_start_replay_bound` + `lem_conservation_cond_spin`!
  have hnoise0 : ∃ d' : Fin (P.S_shot 0) → ℝ,
      ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
        let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
        (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
      12 * u0 ^ 2 * W := by
    refine ⟨fun q => Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q)), ?_⟩
    have hcond0 : ∀ (q : Fin (P.S_shot 0)) (c : ℝ),
        probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - c) ^ 2) =
        ∑ y_rest : {p : Fin (M * fp.N) // p ≠ perm0 q} → Qubit,
          probeYOtherProb 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (perm0 q) y_rest *
            (probeYCondMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (perm0 q) y_rest - c) ^ 2 := by
      intro q c
      have hmap0 : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
            (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - c) ^ 2) =
          probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
            (fun y => (signFullMean (probMap (fun y' : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y' (perm0 q')))
              ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))) q
                (fun r' => boolToQubit.symm (y (perm0 r'.1))) - c) ^ 2) := by
        calc probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
              (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - c) ^ 2)
            = probExpect (probMap (fun y' : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y' (perm0 q')))
                ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)))
              (fun y => (signFullMean (probMap (fun y' : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y' (perm0 q')))
                ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))) q
                  (fun r' => y r'.1) - c) ^ 2) := by rw [← hshot0_eq]; rfl
          _ = _ := probExpect_map _ _ _
      rw [hmap0]
      let Q_q := (probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)
      let p0_idx := perm0 q
      let eY : Qubit × ({p : Fin (M * fp.N) // p ≠ p0_idx} → Qubit) ≃ QubitVec (M * fp.N) :=
        { toFun := fun qr => insertBit p0_idx qr.1 qr.2
          invFun := fun y => (y p0_idx, fun p => y p.1)
          left_inv := fun ⟨b₀, yr⟩ => Prod.ext (by simp [insertBit]) (funext fun ⟨p, hp⟩ => by simp [insertBit, hp])
          right_inv := fun y => funext fun p => by
            by_cases hp : p = p0_idx
            · subst hp; simp [insertBit]
            · simp [insertBit, hp] }
      let phi : QubitVec (M * fp.N) ≃ (Fin (P.S_shot 0) → Bool) :=
        { toFun := fun y q' => boolToQubit.symm (y (perm0 q'))
          invFun := fun s p => boolToQubit (s (perm0.symm p))
          left_inv := fun y => funext fun p => by simp [perm0.apply_symm_apply]
          right_inv := fun s => funext fun q' => by simp [perm0.symm_apply_apply] }
      have hmap_val : ∀ s : Fin (P.S_shot 0) → Bool, (probMap phi Q_q s : ℝ) = (Q_q (phi.symm s) : ℝ) := fun s => by
        rw [probMap_apply, Finset.sum_eq_single (phi.symm s)]
        · intro y hy hne; exfalso; apply hne; exact phi.injective ((Finset.mem_filter.mp hy).2.trans (phi.apply_symm_apply s).symm)
        · intro hnot; exfalso; apply hnot; simp
      have hsf : ∀ (y_rest : {p : Fin (M * fp.N) // p ≠ p0_idx} → Qubit) (b₀ : Qubit),
          signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx b₀ y_rest) r'.1) =
            probeYCondMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω p0_idx y_rest := fun y_rest b₀ => by
        have hinv : ∀ b_bool : Bool,
            phi.symm (fun j => if h : j = q then b_bool else phi (insertBit p0_idx b₀ y_rest) j) =
              insertBit p0_idx (boolToQubit b_bool) y_rest := fun b_bool => by
          funext p; dsimp only [phi, Equiv.coe_fn_symm_mk, insertBit]
          by_cases hp : p = p0_idx
          · subst hp; simp [p0_idx, perm0.symm_apply_apply]
          · have hne : perm0.symm p ≠ q := fun hc => hp ((perm0.apply_symm_apply p).symm.trans (congrArg perm0 hc))
            simp [hne, hp, perm0.apply_symm_apply, insertBit]
        unfold signFullMean probeYCondMean probeYOtherProb
        simp_rw [hmap_val, hinv, probeYProb_eq_povm]
        have hT : boolToQubit true = (0 : Qubit) := rfl
        have hF : boolToQubit false = (1 : Qubit) := rfl
        rw [hT, hF, add_comm]
      unfold probExpect
      rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y_rest _ => ?_
      rw [Fin.sum_univ_two]
      change (Q_q (insertBit p0_idx 0 y_rest) : ℝ) * (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 0 y_rest) r'.1) - c) ^ 2 +
          (Q_q (insertBit p0_idx 1 y_rest) : ℝ) * (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 1 y_rest) r'.1) - c) ^ 2 = _
      rw [hsf y_rest 0, hsf y_rest 1, ← add_mul]
      unfold probeYOtherProb; simp_rw [probeYProb_eq_povm]; rfl
    have hslot0 : ∀ q : Fin (P.S_shot 0),
        probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
          (μ - Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q))) ^ 2 +
            μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
        4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
        4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) := by
      intro q
      have hNq : P.N_cnt 0 (P.shotCoord 0 q) = fp.N := by
        dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
      rw [hNq, probExpect_add]
      have h1 := lem_conservation_cond_spin 0 R_rep (div_nonneg hu0_pos.le hsqrtN_pos.le) ω
        (fun p => b (finProdFinEquiv.symm p).1) (perm0 q)
      have h2 := lem_conservation_cond_spin 0 R_rep (div_nonneg hu0_pos.le hsqrtN_pos.le) ω
        (fun _ => (0 : ℝ)) (perm0 q)
      dsimp only [R_rep, repTestsR] at h1 h2
      rw [hperm0_coord q] at h1 h2
      simp only [mul_zero, Real.sin_zero, sub_zero, zero_smul] at h2
      rw [hcond0 q (Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q)))]
      have hdiv : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
            (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)) ^ 2 / (fp.N : ℝ)) =
          (fp.N : ℝ)⁻¹ * probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
            (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - 0) ^ 2) := by
        rw [← probExpect_smul]; congr 1; funext y; ring
      rw [hdiv, hcond0 q 0]
      have hsqN : (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 = u0 ^ 2 / (fp.N : ℝ) := by rw [div_pow, Real.sq_sqrt hN_pos.le]
      rw [hsqN] at h1 h2
      have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)
      have hsub0 : ∀ x : ℝ, (x - 0) ^ 2 = x ^ 2 := fun x => by ring
      simp_rw [hsub0] at h2' ⊢
      have h2_simp : (fp.N : ℝ)⁻¹ * (4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2)) =
          4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) := by ring
      linarith
    -- Sum `hslot0` over `q` and apply `cold_start_replay_bound`!
    have hsum_q : ∑ q : Fin (P.S_shot 0),
          (4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
           4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2)) =
        4 * u0 ^ 2 * (∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • 1) ^ 2)) +
        4 * u0 ^ 2 * ((∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (fp.N : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.shotCoord 0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcard : (Finset.univ.filter (fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = i)).card = fp.N := by
        rw [P.card_filter_shotCoord]; dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
      have hcongr : ∀ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = i),
          4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
            4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) =
          4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests i).R - b i • 1) ^ 2) +
            4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests i).R ^ 2) := fun q hq => by
        rw [(Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hcent0 : ∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
        totalVar tests ω + (M : ℝ) ^ 2 * u0 ^ 2 / 2 := by
      have hterm : ∀ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
          (tests i).testVar ω + (M : ℝ) * u0 ^ 2 / 2 := fun i => by
        let A_i : HermitianMat d ℂ := ((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2
        have hcs := cold_start_replay_bound (freshParams_N_pos X η γ singleProbe)
          (fun j => (tests j).R) hR_norm u0 ω A_i
        have hnormA : ‖A_i.mat‖ ≤ 1 := by
          have h1 : ‖((tests i).R - b i • (1 : HermitianMat d ℂ)).mat‖ ≤ 1 := by
            have hb_abs : |b i| ≤ 1 / 2 := (abs_exp_val_le_l2_opNorm ω (tests i).R).trans (hR_norm i)
            have h1norm : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
              rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
              intro _; simp
            calc ‖(tests i).R.mat - (b i : ℂ) • (1 : Matrix d d ℂ)‖
                ≤ ‖(tests i).R.mat‖ + ‖(b i : ℂ) • (1 : Matrix d d ℂ)‖ := norm_sub_le _ _
              _ = ‖(tests i).R.mat‖ + |b i| * ‖(1 : Matrix d d ℂ)‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 1 / 2 + (1 / 2) * 1 := by gcongr; exact hR_norm i
              _ = 1 := by ring
          have hsq : ‖A_i.mat‖ = ‖((tests i).R - b i • (1 : HermitianMat d ℂ)).mat‖ ^ 2 := by
            dsimp only [A_i]; rw [HermitianMat.mat_pow, sq, sq]
            simpa [((tests i).R - b i • (1 : HermitianMat d ℂ)).H] using
              Matrix.l2_opNorm_conjTranspose_mul_self ((tests i).R - b i • (1 : HermitianMat d ℂ)).mat
          rw [hsq]; nlinarith [norm_nonneg ((tests i).R - b i • (1 : HermitianMat d ℂ)).mat]
        have hωA : ω.exp_val A_i ≤ (tests i).testVar ω := by
          have hsq : A_i = (tests i).R ^ 2 - (2 * b i) • (tests i).R + (b i ^ 2) • (1 : HermitianMat d ℂ) := by
            ext x y; dsimp only [A_i]
            simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_sub,
              HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
            push_cast; ring
          rw [hsq, ω.exp_val_add, ω.exp_val_sub, ω.exp_val_smul, ω.exp_val_smul, ω.exp_val_one]
          have hDR := ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq
          dsimp only [b]; unfold QuantumTest.testVar QuantumTest.testMean; linarith
        have hle : σ₀.exp_val A_i - ω.exp_val A_i ≤ (M : ℝ) * u0 ^ 2 / 2 * ‖A_i.mat‖ := (le_abs_self _).trans hcs
        nlinarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0)]
      calc ∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • 1) ^ 2)
          ≤ ∑ i : Fin M, ((tests i).testVar ω + (M : ℝ) * u0 ^ 2 / 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = totalVar tests ω + (M : ℝ) ^ 2 * u0 ^ 2 / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold totalVar; ring
    have huncent0 : (∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (fp.N : ℝ) ≤
        totalVar tests ω + vecNormSq b / (fp.N : ℝ) + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
      have hterm : ∀ i : Fin M, σ₀.exp_val ((tests i).R ^ 2) ≤
          (tests i).testVar ω + (b i) ^ 2 + (M : ℝ) * u0 ^ 2 / 8 := fun i => by
        have hcs := cold_start_replay_bound (freshParams_N_pos X η γ singleProbe)
          (fun j => (tests j).R) hR_norm u0 ω ((tests i).R ^ 2)
        have hnormR2 : ‖((tests i).R ^ 2).mat‖ ≤ 1 / 4 := by
          have hsq : ‖((tests i).R ^ 2).mat‖ = ‖(tests i).R.mat‖ ^ 2 := by
            rw [HermitianMat.mat_pow, sq, sq]; simpa [(tests i).R.H] using Matrix.l2_opNorm_conjTranspose_mul_self (tests i).R.mat
          rw [hsq]; have := hR_norm i; nlinarith [norm_nonneg (tests i).R.mat]
        have hωR2 : ω.exp_val ((tests i).R ^ 2) ≤ (tests i).testVar ω + (b i) ^ 2 := by
          have hDR := ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq
          dsimp only [b]; unfold QuantumTest.testVar QuantumTest.testMean; linarith
        have hle : σ₀.exp_val ((tests i).R ^ 2) - ω.exp_val ((tests i).R ^ 2) ≤ (M : ℝ) * u0 ^ 2 / 2 * ‖((tests i).R ^ 2).mat‖ :=
          (le_abs_self _).trans hcs
        nlinarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0)]
      have hN1 : (1 : ℝ) ≤ (fp.N : ℝ) := by exact_mod_cast freshParams_N_pos X η γ singleProbe
      have hsum : ∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2) ≤
          totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
        calc ∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)
            ≤ ∑ i : Fin M, ((tests i).testVar ω + (b i) ^ 2 + (M : ℝ) * u0 ^ 2 / 8) := Finset.sum_le_sum fun i _ => hterm i
          _ = totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              unfold totalVar vecNormSq; ring
      have hdiv := div_le_div_of_nonneg_right hsum hN_pos.le
      have hVdiv : totalVar tests ω / (fp.N : ℝ) ≤ totalVar tests ω := div_le_self (totalVar_nonneg tests ω) hN1
      have hMdiv : ((M : ℝ) ^ 2 * u0 ^ 2 / 8) / (fp.N : ℝ) ≤ (M : ℝ) ^ 2 * u0 ^ 2 / 8 :=
        div_le_self (by positivity) hN1
      have hsplit : (totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8) / (fp.N : ℝ) =
          totalVar tests ω / (fp.N : ℝ) + vecNormSq b / (fp.N : ℝ) + ((M : ℝ) ^ 2 * u0 ^ 2 / 8) / (fp.N : ℝ) := by ring
      linarith
    have hM2_le_W : (M : ℝ) ^ 2 * u0 ^ 2 ≤ W := by
      have h1 : (M : ℝ) / (4 * X) ≤ W := by
        dsimp only [W]; split_ifs
        · have hDnn : 0 ≤ ∑ i : Fin M, ω.exp_val (tests i).D :=
            Finset.sum_nonneg fun i _ => le_trans (exp_val_sq_bounds ω (tests i).R).1 (ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq)
          linarith
        · linarith [totalVar_nonneg tests ω]
      exact hM2u0_le.trans h1
    have hVω_le_W : totalVar tests ω ≤ W := by
      have hnn : 0 ≤ vecNormSq b / (fp.N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
      linarith [hW_ge_Vb]
    calc ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) _
        ≤ 4 * u0 ^ 2 * (∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • 1) ^ 2)) +
          4 * u0 ^ 2 * ((∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (fp.N : ℝ)) :=
          (Finset.sum_le_sum fun q _ => hslot0 q).trans (le_of_eq hsum_q)
      _ ≤ 4 * u0 ^ 2 * (W + W / 2) + 4 * u0 ^ 2 * (W + W / 8) := by
          gcongr <;> linarith
      _ = (21 / 2 : ℝ) * u0 ^ 2 * W := by ring
      _ ≤ 12 * u0 ^ 2 * W := by
          have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) hVω_le_W
          nlinarith [sq_nonneg u0]
  -- =========================================================================
  -- PART 4: Invoke `prop_feedback_rates`!
  -- =========================================================================
  have hu_mono : Monotone (freshStepU X η γ singleProbe) := by
    intro k₁ k₂ hk12
    unfold freshStepU
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold freshStepExp
    by_cases hk1 : k₁.val = 0
    · by_cases hk2 : k₂.val = 0
      · simp [hk1, hk2]
      · simp only [hk1, hk2, ↓reduceIte]
        exact Nat.add_le_add_left (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) _
    · have hk2 : k₂.val ≠ 0 := by omega
      simp only [hk1, hk2, ↓reduceIte]
      have hdiv : (k₁.val - 1) / (freshParams X η γ singleProbe).s ≤ (k₂.val - 1) / (freshParams X η γ singleProbe).s :=
        Nat.div_le_div_right (by omega)
      exact Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _
  have hu_le : ∀ k, freshStepU X η γ singleProbe k ≤ u_star := fun k => by
    dsimp only [u_star]; unfold freshStepU freshUStar
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold freshStepExp; split_ifs
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  have hu_step : ∀ k j, k < j → pathGram (rotp fp.r fp.g γ) j k ≠ 0 →
      freshStepU X η γ singleProbe j ≤ 2 * freshStepU X η γ singleProbe k := by
    intro k j hkj hgram
    have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hkj
    have hex : ∃ c : Fin (fp.g + 1), rotp fp.r fp.g γ j c ≠ 0 ∧ rotp fp.r fp.g γ k c ≠ 0 := by
      by_contra hall; push Not at hall; apply hgram; unfold pathGram vecDot
      exact Finset.sum_eq_zero fun c _ => by by_cases h1 : rotp fp.r fp.g γ j c = 0 <;> [simp [h1]; simp [hall c h1]]
    rcases hex with ⟨c, hcj, hck⟩
    have hj_supp := (rotp_row_support_iff hg_ge1 hgr hγ0 hγ1 j hjpos c).mp hcj
    have hexp_le : freshStepExp X η γ singleProbe k.val ≤ freshStepExp X η γ singleProbe j.val + 1 := by
      unfold freshStepExp
      simp only [hjpos.ne', ↓reduceIte]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hk : k = 0 := Fin.ext hk0; subst hk
        rw [rotp_zero_coord] at hck
        have hc0 : c.val = 0 := by by_contra hne; simp [hne] at hck
        rw [hc0] at hj_supp
        have hqj0 : (j.val - 1) / (freshParams X η γ singleProbe).s = 0 := by
          rcases hj_supp with h | h
          · exact h.symm
          · exact absurd h.symm (Nat.succ_ne_zero _)
        have hg1' : 1 ≤ (freshParams X η γ singleProbe).g := hg_ge1
        rw [hqj0]; omega
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hk0, ↓reduceIte]
        have hk_supp := (rotp_row_support_iff hg_ge1 hgr hγ0 hγ1 k hkpos c).mp hck
        have hq_le : (j.val - 1) / (freshParams X η γ singleProbe).s ≤ (k.val - 1) / (freshParams X η γ singleProbe).s + 1 := by
          change c.val = (j.val - 1) / (freshParams X η γ singleProbe).s ∨
            c.val = (j.val - 1) / (freshParams X η γ singleProbe).s + 1 at hj_supp
          change c.val = (k.val - 1) / (freshParams X η γ singleProbe).s ∨
            c.val = (k.val - 1) / (freshParams X η γ singleProbe).s + 1 at hk_supp
          generalize (j.val - 1) / (freshParams X η γ singleProbe).s = qj at hj_supp ⊢
          generalize (k.val - 1) / (freshParams X η γ singleProbe).s = qk at hk_supp ⊢
          rcases hj_supp with h1 | h1 <;> rcases hk_supp with h2 | h2 <;> omega
        have hqj_lt : (j.val - 1) / (freshParams X η γ singleProbe).s < (freshParams X η γ singleProbe).g :=
          (rotp_step_coords hg_ge1 hgr hγ0 hγ1 j hjpos).1
        omega
    unfold freshStepU
    calc (1 / 2 : ℝ) ^ freshStepExp X η γ singleProbe j.val
        = 2 * (1 / 2 : ℝ) ^ (freshStepExp X η γ singleProbe j.val + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ freshStepExp X η γ singleProbe k.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le) (by norm_num)
  have hu_last : ∀ j : Fin (fp.g * rotStep fp.r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep fp.r γ = fp.g - 1 → freshStepU X η γ singleProbe j = u_star := by
    intro j hj hturn
    have hturn' : (j.val - 1) / (freshParams X η γ singleProbe).s = (freshParams X η γ singleProbe).g - 1 := hturn
    dsimp only [u_star]; unfold freshStepU freshStepExp freshUStar
    simp only [hj.ne', ↓reduceIte, hturn', Nat.sub_self, add_zero]
  have hmesh : ∀ k : Fin (fp.g * rotStep fp.r γ + 1),
      ∑ i : Fin M, ((if k.val = 0 then fp.N else fp.N : ℕ) : ℝ) / ((freshCellCount X η γ singleProbe k.val : ℝ) ^ 2) ≤
        (freshStepU X η γ singleProbe k) ^ 2 * W := by
    intro k
    have hterm : ((fp.N : ℝ) / ((freshCellCount X η γ singleProbe k.val : ℝ) ^ 2)) =
        (freshStepU X η γ singleProbe k) ^ 2 / (4 * (4 : ℝ) ^ fp.kX) := by
      unfold freshStepU
      set e := freshStepExp X η γ singleProbe k.val
      have h4ne : (4 : ℝ) ^ fp.kX ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ (2 * e) ≠ 0 := by positivity
      have hpow_u : ((1 / 2 : ℝ) ^ e) ^ 2 = 1 / (2 : ℝ) ^ (2 * e) := by
        rw [← pow_mul, mul_comm e 2, one_div, inv_pow, one_div]
      rw [hpow_u]
      by_cases hsp : singleProbe = true
      · have hN1 : (fp.N : ℝ) = 1 := by dsimp only [fp, freshParams]; simp [hsp]
        have hC1 : (freshCellCount X η γ singleProbe k.val : ℝ) = (2 : ℝ) ^ (fp.kX + 1 + e) := by
          have : freshCellCount X η γ singleProbe k.val = 2 ^ (fp.kX + 1 + e) := by
            unfold freshCellCount; simp [hsp]; rfl
          rw [this]; push_cast; rfl
        rw [hN1, hC1]
        have hpow : ((2 : ℝ) ^ (fp.kX + 1 + e)) ^ 2 = 4 * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by
          rw [← pow_mul]
          calc (2 : ℝ) ^ ((fp.kX + 1 + e) * 2)
              = (2 : ℝ) ^ (2 + 2 * fp.kX + 2 * e) := by congr 1; ring
            _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * e) := by rw [pow_add, pow_add]
            _ = 4 * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by rw [pow_mul]; norm_num
        rw [hpow]; field_simp [h4ne, h2ne]
      · have hN4 : (fp.N : ℝ) = (4 : ℝ) ^ fp.kX := by
          have : fp.N = 4 ^ fp.kX := by dsimp only [fp, freshParams]; simp [hsp]
          rw [this]; push_cast; rfl
        have hC4 : (freshCellCount X η γ singleProbe k.val : ℝ) = (2 : ℝ) ^ (2 * fp.kX + 1 + e) := by
          have : freshCellCount X η γ singleProbe k.val = 2 ^ (2 * fp.kX + 1 + e) := by
            unfold freshCellCount; simp [hsp]; rfl
          rw [this]; push_cast; rfl
        rw [hN4, hC4]
        have hpow : ((2 : ℝ) ^ (2 * fp.kX + 1 + e)) ^ 2 =
            4 * (4 : ℝ) ^ fp.kX * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by
          rw [← pow_mul]
          calc (2 : ℝ) ^ ((2 * fp.kX + 1 + e) * 2)
              = (2 : ℝ) ^ (2 + 2 * fp.kX + 2 * fp.kX + 2 * e) := by congr 1; ring
            _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * e) := by
                rw [pow_add, pow_add, pow_add]
            _ = 4 * (4 : ℝ) ^ fp.kX * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by rw [pow_mul]; norm_num
        rw [hpow]; field_simp [h4ne, h2ne]
    simp only [ite_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4X : 4 * X ≤ 4 * (4 : ℝ) ^ fp.kX := by nlinarith [h4kX_ge, hX_2]
    have h1 : (M : ℝ) / (4 * X) ≤ W := by
      dsimp only [W]; split_ifs
      · have hDnn : 0 ≤ ∑ i : Fin M, ω.exp_val (tests i).D :=
          Finset.sum_nonneg fun i _ => le_trans (exp_val_sq_bounds ω (tests i).R).1 (ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq)
        linarith
      · linarith [totalVar_nonneg tests ω]
    calc (M : ℝ) * ((freshStepU X η γ singleProbe k) ^ 2 / (4 * (4 : ℝ) ^ fp.kX))
        = (freshStepU X η γ singleProbe k) ^ 2 * ((M : ℝ) / (4 * (4 : ℝ) ^ fp.kX)) := by ring
      _ ≤ (freshStepU X η γ singleProbe k) ^ 2 * ((M : ℝ) / (4 * X)) := by
          gcongr
      _ ≤ (freshStepU X η γ singleProbe k) ^ 2 * W := by gcongr
  have hrates := prop_feedback_rates hg_ge1 hgr hγ0 hγ1 (freshParams_N_pos X η γ singleProbe)
    tests hR_norm ω v W hv_min hW_ge_Vb (freshStepU X η γ singleProbe) u_star
    (fun _ => by unfold freshStepU; positivity) hu_le hu_mono hu_step hu_last hu_star_sq_le
    (fun _ => fp.N) (fun _ => freshParams_N_pos X η γ singleProbe)
    (fun k _ => freshCellCount X η γ singleProbe k) (fun k _ => by unfold freshCellCount; split_ifs <;> positivity)
    hmesh (fun _ => 1) (fun _ => by norm_num)
    (probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
      ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)))
    12 freshEngineLambda (by norm_num) hΛ_ge_par hB_ge
    (by
      dsimp only
      have h0 := hnoise0
      change ∃ d' : Fin (P.S_shot 0) → ℝ,
        ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) (fun y =>
          let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) q (fun r' => y r'.1)
          (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤ 12 * u0 ^ 2 * W at h0
      rw [hshot0_eq] at h0
      exact h0)
  -- Identify `(tests i).testMean (freshEngineReplayState rec)` = `mBar rec i`!
  have hmean_replay : ∀ (rec : FreshEngineRecord tests ω X η γ singleProbe) (i : Fin M),
      (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
          P.piWeight j * (tests i).testMean
            (if j.val = 0 then ω
             else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
               (pathPred (rotp fp.r fp.g γ)
                 (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
               R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω) := by
    intro rec i
    have hmat : (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec).m =
        ∑ j : {j : Fin (fp.g * rotStep fp.r γ + 1) // 0 < j.val},
          (P.piWeight j.1 : ℝ) •
            (replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j.1) γ
              (pathPred (rotp fp.r fp.g γ)
                (fun k i' => if hk : k.val < j.1.val then P.yPastOf rec j.1 ⟨k.val, hk⟩ i' else 0) j.1))
              R_rep (freshStepU X η γ singleProbe j.1 / Real.sqrt (fp.N : ℝ)) ω).m := by
      unfold freshEngineReplayState; rw [mixState_mat]; rfl
    unfold QuantumTest.testMean
    change ((freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec).m * (tests i).R.mat).trace.re = _
    rw [hmat, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        simp only [j.2.ne', ↓reduceIte]; rfl)
  -- Bound `32 * ‖β₀‖² ≤ (g / r) * (γ * W)`!
  have hβ0_bound : 32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
      ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) := by
    by_cases hM0 : M = 0
    · have h0 : vecNormSq (fun i : Fin M => P.hVal 0 (fun j => Fin.elim0 j) i - b i) = 0 := by
        subst hM0; simp [vecNormSq]
      rw [h0, mul_zero]
      have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) (by
        have hnn : 0 ≤ vecNormSq b / (fp.N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
        linarith [hW_ge_Vb])
      positivity
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
      have hβ0_i : ∀ i : Fin M, |P.hVal 0 (fun j => Fin.elim0 j) i - b i| ≤ (M : ℝ) * u0 ^ 2 := by
        intro i
        have h1 : |P.hVal 0 (fun j => Fin.elim0 j) i - (tests i).testMean σ₀| ≤ u0 ^ 2 / 8 := by
          have hh_eq : P.hVal 0 (fun j => Fin.elim0 j) i = (1 / (fp.N : ℝ)) * ∑ t : Fin fp.N,
              probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
                (2 * (u0 / Real.sqrt (fp.N : ℝ))) := by
            unfold FeedbackProtocol.hVal
            have hd1 : P.d_mult 0 i = 1 := rfl
            rw [hd1]
            have hmap0 : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j))
                  (fun y => P.shotSignSum (0 : Fin (fp.g * rotStep fp.r γ + 1)).val y i) =
                probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
                  (fun y => P.shotSignSum 0 (fun q => boolToQubit.symm (y (perm0 q))) i) := by
              calc probExpect (P.shotLaw 0 (fun j => Fin.elim0 j))
                    (fun y => P.shotSignSum (0 : Fin (fp.g * rotStep fp.r γ + 1)).val y i)
                  = probExpect (probMap (fun y' : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y' (perm0 q')))
                      ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)))
                    (fun y => P.shotSignSum 0 y i) := by rw [← hshot0_eq]; rfl
                _ = _ := probExpect_map _ _ _
            rw [hmap0]
            have hsign : ∀ y : QubitVec (M * fp.N),
                P.shotSignSum 0 (fun q => boolToQubit.symm (y (perm0 q))) i =
                (1 / Real.sqrt (fp.N : ℝ)) * ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t))) := fun y => by
              unfold FeedbackProtocol.shotSignSum
              have hNi : P.N_cnt 0 i = fp.N := by
                dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
              rw [hNi]; congr 1
              refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm0 q)).2)
                (fun _ _ => Finset.mem_univ _)
                (fun q₁ hq₁ q₂ hq₂ heq => perm0.injective (finProdFinEquiv.symm.injective
                  (Prod.ext ((hperm0_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
                    ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm0_coord q₂).symm))) heq)))
                (fun t _ => ⟨perm0.symm (finProdFinEquiv (i, t)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [← hperm0_coord, perm0.apply_symm_apply, Equiv.symm_apply_apply]⟩,
                  by simp [perm0.apply_symm_apply, Equiv.symm_apply_apply]⟩)
                (fun q hq => by
                  rw [signVal_boolToQubit_symm]
                  have h1 : (finProdFinEquiv.symm (perm0 q)).1 = i := (hperm0_coord q).trans (Finset.mem_filter.mp hq).2
                  have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm0 q)).2) = perm0 q := by
                    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm0 q)]
                    congr 1; exact Prod.ext h1.symm rfl
                  rw [hp_eq])
            simp_rw [hsign, probExpect_smul]
            have hsum_E : probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
                  (fun y => ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) =
                ∑ t : Fin fp.N, probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) := by
              unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [probeYMean_eq_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
            rw [hsum_E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hPu : P.u 0 = u0 := rfl
            have hsqN : Real.sqrt (fp.N : ℝ) ^ 2 = (fp.N : ℝ) := Real.sq_sqrt hN_pos.le
            rw [hPu]; field_simp [hu0_pos.ne', hsqrtN_pos.ne', hN_pos.ne']; rw [hsqN]; ring
          rw [hh_eq]
          have hm_avg : (tests i).testMean σ₀ = (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, (tests i).testMean σ₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
          rw [hm_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (fp.N : ℝ))]
          have hterm : ∀ t : Fin fp.N,
              |probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
                (2 * (u0 / Real.sqrt (fp.N : ℝ))) - (tests i).testMean σ₀| ≤ u0 ^ 2 / 8 := fun t => by
            have hbias := lem_conservation_readout_bias 0 R_rep (div_pos hu0_pos hsqrtN_pos) ω
              (finProdFinEquiv (i, t)) (by dsimp only [R_rep, repTestsR]; rw [Equiv.symm_apply_apply]; exact hR_norm i)
            dsimp only [R_rep, repTestsR] at hbias; rw [Equiv.symm_apply_apply] at hbias
            have hqi : σ₀.exp_val ((tests i).R ^ 2) ≤ 1 / 4 := (exp_val_sq_bounds σ₀ (tests i).R).2.trans (by
              have h1 := pow_le_pow_left₀ (norm_nonneg (tests i).R.mat) (hR_norm i) 2
              norm_num at h1; exact h1)
            have hN1 : (1 : ℝ) ≤ (fp.N : ℝ) := by exact_mod_cast freshParams_N_pos X η γ singleProbe
            have hsq : (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 ≤ u0 ^ 2 / 2 := by
              rw [div_pow, Real.sq_sqrt hN_pos.le]; exact div_le_div_of_nonneg_right (div_le_self (sq_nonneg u0) hN1) (by norm_num)
            exact hbias.trans (by
              calc (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 * σ₀.exp_val ((tests i).R ^ 2)
                  ≤ (u0 ^ 2 / 2) * (1 / 4) := mul_le_mul hsq hqi (exp_val_sq_bounds σ₀ (tests i).R).1 (by positivity)
                _ = u0 ^ 2 / 8 := by ring)
          calc (1 / (fp.N : ℝ)) * |∑ t : Fin fp.N, _|
              ≤ (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, u0 ^ 2 / 8 :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hterm t)) (by positivity)
            _ = u0 ^ 2 / 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
        have h2 : |(tests i).testMean σ₀ - b i| ≤ (M : ℝ) * u0 ^ 2 / 4 := by
          have hcs : |(tests i).testMean σ₀ - b i| ≤ ((M : ℝ) * u0 ^ 2 / 2) * ‖(tests i).R.mat‖ :=
            cold_start_replay_bound (freshParams_N_pos X η γ singleProbe)
              (fun j => (tests j).R) hR_norm u0 ω (tests i).R
          calc |(tests i).testMean σ₀ - b i|
              ≤ ((M : ℝ) * u0 ^ 2 / 2) * ‖(tests i).R.mat‖ := hcs
            _ ≤ ((M : ℝ) * u0 ^ 2 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left (hR_norm i) (by positivity)
            _ = (M : ℝ) * u0 ^ 2 / 4 := by ring
        calc |P.hVal 0 (fun j => Fin.elim0 j) i - b i|
            ≤ |P.hVal 0 (fun j => Fin.elim0 j) i - (tests i).testMean σ₀| + |(tests i).testMean σ₀ - b i| :=
              abs_sub_le _ _ _
          _ ≤ u0 ^ 2 / 8 + (M : ℝ) * u0 ^ 2 / 4 := add_le_add h1 h2
          _ ≤ (M : ℝ) * u0 ^ 2 := by
              have hMu : u0 ^ 2 ≤ (M : ℝ) * u0 ^ 2 := le_mul_of_one_le_left (sq_nonneg u0) hM1
              linarith [sq_nonneg u0]
      have hvec : vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤ (M : ℝ) ^ 3 * u0 ^ 4 := by
        unfold vecNormSq
        calc ∑ i : Fin M, (P.hVal 0 (fun j => Fin.elim0 j) i - b i) ^ 2
            ≤ ∑ _i : Fin M, ((M : ℝ) * u0 ^ 2) ^ 2 := Finset.sum_le_sum fun i _ =>
              sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0))]; exact hβ0_i i)
          _ = (M : ℝ) ^ 3 * u0 ^ 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hu0_4 : u0 ^ 4 ≤ (u_star ^ 2) ^ 2 / (256 * X ^ 8) := by
        have h1 := pow_le_pow_left₀ (sq_nonneg u0) hu0_sq_le 2
        calc u0 ^ 4 = (u0 ^ 2) ^ 2 := by ring
          _ ≤ (u_star ^ 2 / (16 * X ^ 4)) ^ 2 := h1
          _ = (u_star ^ 2) ^ 2 / (256 * X ^ 8) := by ring
      have hu_star_le1 : u_star ^ 2 ≤ 1 := hu_star_sq_le.trans (by
        rw [div_le_one (by positivity)]
        have hr1' : (1 : ℝ) ≤ (fp.r : ℝ) := by exact_mod_cast hr1
        linarith)
      have hMW : (M : ℝ) / (4 * X) ≤ W := by
        dsimp only [W]; split_ifs
        · have hDnn : 0 ≤ ∑ i : Fin M, ω.exp_val (tests i).D :=
            Finset.sum_nonneg fun i _ => le_trans (exp_val_sq_bounds ω (tests i).R).1 (ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq)
          linarith
        · linarith [totalVar_nonneg tests ω]
      have hW_nn0 : 0 ≤ W := le_trans (by positivity) hMW
      have hg1 : (1 : ℝ) ≤ (fp.g : ℝ) := by exact_mod_cast hg_ge1
      calc 32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i)
          ≤ 32 * ((M : ℝ) ^ 3 * u0 ^ 4) := mul_le_mul_of_nonneg_left hvec (by norm_num)
        _ ≤ 32 * ((M : ℝ) ^ 3 * ((u_star ^ 2) ^ 2 / (256 * X ^ 8))) := by gcongr
        _ ≤ 32 * ((M : ℝ) * X ^ 2 * (1 * (γ / (9216 * (fp.r : ℝ))) / (256 * X ^ 8))) := by
            have hM3 : (M : ℝ) ^ 3 ≤ (M : ℝ) * X ^ 2 := by
              calc (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 := by ring
                _ ≤ (M : ℝ) * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) hX_M 2) (Nat.cast_nonneg M)
            have hu4 : (u_star ^ 2) ^ 2 ≤ 1 * (γ / (9216 * (fp.r : ℝ))) := by
              rw [sq]; exact mul_le_mul hu_star_le1 hu_star_sq_le (sq_nonneg u_star) zero_le_one
            gcongr
        _ = ((M : ℝ) / (4 * X)) * (γ / (fp.r : ℝ)) * (1 / (18432 * X ^ 5)) := by
            field_simp [hX_pos.ne', hr_pos.ne']; ring
        _ ≤ W * (γ / (fp.r : ℝ)) * 1 := by
            have hX5 : 1 / (18432 * X ^ 5) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have h1 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ (by linarith)
              linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right hMW (by positivity)) hX5 (by positivity)
              (mul_nonneg hW_nn0 (by positivity))
        _ ≤ ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) := by
            have h1 : W * (γ / (fp.r : ℝ)) * 1 = (1 / (fp.r : ℝ)) * (γ * W) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg1 hr_pos.le) (mul_nonneg hγ0.le hW_nn0)
  -- =========================================================================
  -- PART 5: Drift guarantee `E[‖m - b‖²] ≤ η (V_ω - v + γ W_target)` & Tail `≤ 1 / X`!
  -- =========================================================================
  have hdrift : probExpect P.stepLaw (fun rec =>
        ∑ i : Fin M, ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) - b i) ^ 2) ≤
      η * (totalVar tests ω - v + γ * W_target) := by
    have hrew : probExpect P.stepLaw (fun rec =>
          ∑ i : Fin M, ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) - b i) ^ 2) =
        probExpect P.stepLaw (fun rec => vecNormSq (fun i =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
            P.piWeight j * (tests i).testMean
              (if j.val = 0 then ω
               else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
                 (pathPred (rotp fp.r fp.g γ)
                   (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
                 R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω)) - b i)) := by
      congr 1; funext rec; unfold vecNormSq; refine Finset.sum_congr rfl fun i _ => by rw [hmean_replay rec i]
    rw [hrew]
    have h10gr : 10 * ((fp.g : ℝ) / (fp.r : ℝ)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_left hr_ge_eta hη0.le
      rw [mul_div_cancel₀ _ hη0.ne'] at this; linarith
    have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) (by
      have hnn : 0 ≤ vecNormSq b / (fp.N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
      linarith [hW_ge_Vb])
    have hV_nn : 0 ≤ totalVar tests ω - v + γ * W := by linarith [hv_min ω, mul_nonneg hγ0.le hW_nn]
    calc probExpect P.stepLaw _
        ≤ 9 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v + γ * W) +
            32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) := hrates.1
      _ ≤ 9 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v + γ * W) + ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) :=
          add_le_add le_rfl hβ0_bound
      _ ≤ 10 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v + γ * W) := by
          have : ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) ≤ ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v + γ * W) :=
            mul_le_mul_of_nonneg_left (by linarith [hv_min ω]) (by positivity)
          linarith
      _ ≤ η * (totalVar tests ω - v + γ * W) := mul_le_mul_of_nonneg_right h10gr hV_nn
      _ ≤ η * (totalVar tests ω - v + γ * W_target) := by gcongr
  -- Coordinatewise tail `Pr[|m̂_i - m_i| > √η / 32] ≤ 1 / X`!
  have htail : ∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i -
          (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)|) ≤ 1 / X := by
    intro i
    -- Pointwise bias `|hBar rec i - mBar rec i| ≤ u_*² / 8 ≤ √η / 64`!
    have hbias_pt : ∀ rec : FreshEngineRecord tests ω X η γ singleProbe,
        |P.hBar rec i - (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)| ≤
          Real.sqrt η / 64 := by
      intro rec
      rw [hmean_replay rec i]
      unfold FeedbackProtocol.hBar
      rw [← Finset.sum_sub_distrib]
      have hsched := circular_rotation_schedule fp.r fp.g γ hg_ge1 hgr hγ0 hγ1
      have hpi_b := hsched.2.2.2.2.2.1
      have hpi_s := hsched.2.2.2.2.2.2
      have hj_bias : ∀ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
          |P.hVal j (P.yPastOf rec j) i - (tests i).testMean
            (if j.val = 0 then ω
             else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
               (pathPred (rotp fp.r fp.g γ)
                 (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
               R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω)| ≤ u_star ^ 2 / 8 := by
        intro j hj
        have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
        simp only [hjpos.ne', ↓reduceIte]
        let y_past := P.yPastOf rec j
        let y_ext : Fin (fp.g * rotStep fp.r γ + 1) → Fin M → ℝ :=
          fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
        let F_j := feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ (pathPred (rotp fp.r fp.g γ) y_ext j)
        let σ := replayState F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω
        let eShot : (Σ _i : Fin M, Fin fp.N) ≃ Fin (P.S_shot j.val) :=
          Fintype.equivFinOfCardEq (by
            change Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ _i : Fin M, (if j.val = 0 then fp.N else fp.N)
            rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ite_self])
        let perm : Fin (P.S_shot j.val) ≃ Fin (M * fp.N) :=
          eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
        have hperm_c : ∀ q : Fin (P.S_shot j.val), (finProdFinEquiv.symm (perm q)).1 = P.shotCoord j.val q := fun q => by
          dsimp only [perm, FeedbackProtocol.shotCoord]
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
          have heq_f : (fun i' : Fin M => P.N_cnt j.val i') = fun _ => fp.N := funext fun _ => by
            dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp [hjpos.ne']
          have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => fp.N) (q' : Fin (∑ i' : Fin M, f i')),
              ((Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin] :
                Fintype.card (Σ i' : Fin M, Fin (f i')) = ∑ i' : Fin M, f i')).symm q').1 =
              ((Fintype.equivFinOfCardEq (by rw [hf, Fintype.card_sigma]; simp only [Fintype.card_fin] :
                Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ i' : Fin M, f i')).symm q').1 := by
            intro f hf; subst hf; intro q'; rfl
          exact (h1 (fun i' => P.N_cnt j.val i') heq_f q).symm
        have hh_eq : P.hVal j y_past i = (1 / (fp.N : ℝ)) * ∑ t : Fin fp.N,
            probeYMean F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
              (2 * (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ))) := by
          unfold FeedbackProtocol.hVal
          have hd1 : P.d_mult j i = 1 := P.hd_mult_pos j hjpos i
          have hlaw_j : P.shotLaw j y_past =
              probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm q)))
                ((probeYPOVM (M * fp.N) d).measure (weakMeasState F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω 1)) := by
            dsimp only [P, freshEngineProtocol, parallelProbeProtocol]
            simp only [hjpos.ne', ↓reduceDIte]; rfl
          rw [hd1, hlaw_j, probExpect_map]
          have hsign : ∀ y : QubitVec (M * fp.N),
              P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i =
              (1 / Real.sqrt (fp.N : ℝ)) * ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t))) := fun y => by
            unfold FeedbackProtocol.shotSignSum
            have hNi : P.N_cnt j.val i = fp.N := by
              dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp [hjpos.ne']
            rw [hNi]; congr 1
            refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm q)).2)
              (fun _ _ => Finset.mem_univ _)
              (fun q₁ hq₁ q₂ hq₂ heq => perm.injective (finProdFinEquiv.symm.injective
                (Prod.ext ((hperm_c q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
                  ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm_c q₂).symm))) heq)))
              (fun t _ => ⟨perm.symm (finProdFinEquiv (i, t)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hperm_c, perm.apply_symm_apply, Equiv.symm_apply_apply]⟩,
                by simp [perm.apply_symm_apply, Equiv.symm_apply_apply]⟩)
              (fun q hq => by
                rw [signVal_boolToQubit_symm]
                have h1 : (finProdFinEquiv.symm (perm q)).1 = i := (hperm_c q).trans (Finset.mem_filter.mp hq).2
                have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm q)).2) = perm q := by
                  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm q)]
                  congr 1; exact Prod.ext h1.symm rfl
                rw [hp_eq])
          simp_rw [hsign, probExpect_smul]
          have hsum_E : probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω 1))
                (fun y => ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) =
              ∑ t : Fin fp.N, probeYMean F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) := by
            unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [probeYMean_eq_sum]; refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
          rw [hsum_E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have huj : 0 < freshStepU X η γ singleProbe j := by unfold freshStepU; positivity
          have hPu : P.u j = freshStepU X η γ singleProbe j := rfl
          have hsqN : Real.sqrt (fp.N : ℝ) ^ 2 = (fp.N : ℝ) := Real.sq_sqrt hN_pos.le
          rw [hPu]; field_simp [huj.ne', hsqrtN_pos.ne', hN_pos.ne']; rw [hsqN]; ring
        rw [hh_eq]
        have hm_avg : (tests i).testMean σ = (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, (tests i).testMean σ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
        rw [hm_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (fp.N : ℝ))]
        have hterm : ∀ t : Fin fp.N,
            |probeYMean F_j R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
              (2 * (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ))) - (tests i).testMean σ| ≤ u_star ^ 2 / 8 := fun t => by
          have huj : 0 < freshStepU X η γ singleProbe j := by unfold freshStepU; positivity
          have hbias := lem_conservation_readout_bias F_j R_rep (div_pos huj hsqrtN_pos) ω
            (finProdFinEquiv (i, t)) (by dsimp only [R_rep, repTestsR]; rw [Equiv.symm_apply_apply]; exact hR_norm i)
          dsimp only [R_rep, repTestsR] at hbias; rw [Equiv.symm_apply_apply] at hbias
          have hqi : σ.exp_val ((tests i).R ^ 2) ≤ 1 / 4 := (exp_val_sq_bounds σ (tests i).R).2.trans (by
            have h1 := pow_le_pow_left₀ (norm_nonneg (tests i).R.mat) (hR_norm i) 2
            norm_num at h1; exact h1)
          have hN1 : (1 : ℝ) ≤ (fp.N : ℝ) := by exact_mod_cast freshParams_N_pos X η γ singleProbe
          have huj_le : (freshStepU X η γ singleProbe j) ^ 2 ≤ u_star ^ 2 := pow_le_pow_left₀ huj.le (hu_le j) 2
          have hsq : (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 ≤ u_star ^ 2 / 2 := by
            rw [div_pow, Real.sq_sqrt hN_pos.le]; exact div_le_div_of_nonneg_right ((div_le_self (sq_nonneg _) hN1).trans huj_le) (by norm_num)
          exact hbias.trans (by
            calc (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 * σ.exp_val ((tests i).R ^ 2)
                ≤ (u_star ^ 2 / 2) * (1 / 4) := mul_le_mul hsq hqi (exp_val_sq_bounds σ (tests i).R).1 (by positivity)
              _ = u_star ^ 2 / 8 := by ring)
        calc (1 / (fp.N : ℝ)) * |∑ t : Fin fp.N, _|
            ≤ (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, u_star ^ 2 / 8 :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hterm t)) (by positivity)
          _ = u_star ^ 2 / 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
      have hu2_le_sqrtη : u_star ^ 2 / 8 ≤ Real.sqrt η / 64 := by
        have hr_ge10 : 10 / η ≤ (fp.r : ℝ) := by
          have hg1 : (1 : ℝ) ≤ (fp.g : ℝ) := by exact_mod_cast hg_ge1
          exact (div_le_div_of_nonneg_right (by linarith) hη0.le).trans hr_ge_eta
        have h1 : γ / (9216 * (fp.r : ℝ)) ≤ η / 92160 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 92160)]
          have hmul := mul_le_mul_of_nonneg_left hr_ge10 hη0.le
          rw [mul_div_cancel₀ _ hη0.ne'] at hmul
          have h2 : γ * 92160 ≤ 1 * 92160 := mul_le_mul_of_nonneg_right hγ1 (by norm_num)
          have h3 : 92160 ≤ η * (9216 * (fp.r : ℝ)) := by linarith
          linarith
        have hη_le_sqrt : η ≤ Real.sqrt η := by
          have hsq : η ^ 2 ≤ η := by
            calc η ^ 2 = η * η := sq η
              _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0.le
              _ = η := mul_one η
          exact (Real.sqrt_sq hη0.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
        linarith
      let m_j : Fin (fp.g * rotStep fp.r γ + 1) → ℝ := fun j =>
        (tests i).testMean
          (if j.val = 0 then ω
           else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
             (pathPred (rotp fp.r fp.g γ)
               (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
             R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω)
      calc |∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
              (P.piWeight j * P.hVal j (P.yPastOf rec j) i - P.piWeight j * m_j j)|
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
              |P.piWeight j * (P.hVal j (P.yPastOf rec j) i - m_j j)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [← mul_sub]))
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
              P.piWeight j * (u_star ^ 2 / 8) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hpnn : 0 ≤ P.piWeight j := (hpi_b j (Finset.mem_filter.mp hj).2).1
            rw [abs_mul, abs_of_nonneg hpnn]
            exact mul_le_mul_of_nonneg_left (hj_bias j hj) hpnn
        _ = u_star ^ 2 / 8 := by dsimp only [FeedbackProtocol.piWeight]; rw [← Finset.sum_mul, hpi_s, one_mul]
        _ ≤ Real.sqrt η / 64 := hu2_le_sqrtη
    -- Transfer event to `|hHat - hBar| ≥ √η / 64` and apply `hrates.2.2`!
    have hsub_ev : ∀ rec : FreshEngineRecord tests ω X η γ singleProbe,
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)| →
        Real.sqrt η / 64 ≤ |P.hHat u_star rec i - P.hBar rec i| := fun rec hgt => by
      have htri := abs_sub_le (P.hHat u_star rec i) (P.hBar rec i)
        ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec))
      linarith [hbias_pt rec]
    have h1 := (probEvent_mono P.stepLaw hsub_ev).trans (hrates.2.2 i (θ := Real.sqrt η / 64) (by positivity))
    -- Show `B * s * u_*² * (√η / 64)² / (4 * C_sg) ≥ Real.log (2 * X)`!
    have hexp_ge : Real.log (2 * X) ≤
        (fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst) := by
      have hlog_le_g : Real.log (2 * X) ≤ (fp.g : ℝ) := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ (fp.kX + 1) ≤ Real.exp ((fp.kX + 1 : ℕ) : ℝ) := by
          have := pow_le_pow_left₀ (by norm_num) h2e (fp.kX + 1)
          rwa [← Real.exp_nat_mul, mul_one] at this
        have h2X : 2 * X ≤ (2 : ℝ) ^ (fp.kX + 1) := by rw [pow_succ]; linarith
        have hk_le_g : ((fp.kX + 1 : ℕ) : ℝ) ≤ (fp.g : ℝ) := by dsimp only [fp, freshParams]; push_cast; linarith
        exact h2X.trans (hpow.trans (Real.exp_le_exp.mpr hk_le_g))
      have hs_ge' : 256 * (fp.r : ℝ) / γ ≤ (fp.s : ℝ) := by
        change 256 * (fp.r : ℝ) / γ ≤ (rotStep fp.r γ : ℝ)
        simpa only [mul_div_assoc'] using hs_ge
      have hsu_gt : (256 / 36868 : ℝ) ≤ (fp.s : ℝ) * u_star ^ 2 := by
        have h1 := mul_le_mul hs_ge' hu_star_sq_gt.le (by positivity) (by positivity)
        have h2 : 256 * (fp.r : ℝ) / γ * (γ / (36868 * (fp.r : ℝ))) = 256 / 36868 := by
          field_simp [hγ0.ne', hr_pos.ne']
        linarith
      have hB_ge_sg : 16384 * subgaussianMGFConst * (256 * (fp.r : ℝ) / γ) ≤ (fp.B : ℝ) := by
        have hΛ_sg : 16384 * subgaussianMGFConst ≤ freshEngineLambda := freshEngineLambda_bounds.2
        calc 16384 * subgaussianMGFConst * (256 * (fp.r : ℝ) / γ)
            ≤ freshEngineLambda * (fp.s : ℝ) := mul_le_mul hΛ_sg hs_ge' (by positivity) hΛ_pos.le
          _ ≤ (fp.B : ℝ) := hB_ge
      have hBη : 16384 * subgaussianMGFConst * (2560 * (fp.g : ℝ)) ≤ (fp.B : ℝ) * η := by
        have h1 : 2560 * (fp.g : ℝ) ≤ 256 * (fp.r : ℝ) / γ * η := by
          have h2 := mul_le_mul_of_nonneg_left hr_ge_eta hη0.le
          rw [mul_div_cancel₀ _ hη0.ne'] at h2
          have h3 : 256 * (fp.r : ℝ) ≤ 256 * (fp.r : ℝ) / γ := by
            rw [le_div_iff₀ hγ0]
            calc 256 * (fp.r : ℝ) * γ ≤ 256 * (fp.r : ℝ) * 1 := mul_le_mul_of_nonneg_left hγ1 (by positivity)
              _ = 256 * (fp.r : ℝ) := mul_one _
          have h4 := mul_le_mul_of_nonneg_right h3 hη0.le
          have h5 : 256 * (fp.r : ℝ) * η = 256 * (η * (fp.r : ℝ)) := by ring
          linarith
        calc 16384 * subgaussianMGFConst * (2560 * (fp.g : ℝ))
            ≤ 16384 * subgaussianMGFConst * (256 * (fp.r : ℝ) / γ * η) :=
              mul_le_mul_of_nonneg_left h1 (by unfold subgaussianMGFConst; positivity)
          _ = 16384 * subgaussianMGFConst * (256 * (fp.r : ℝ) / γ) * η := by ring
          _ ≤ (fp.B : ℝ) * η := mul_le_mul_of_nonneg_right hB_ge_sg hη0.le
      have hsq : (Real.sqrt η / 64) ^ 2 = η / 4096 := by rw [div_pow, Real.sq_sqrt hη0.le]; norm_num
      rw [hsq]
      have hCsg_pos : 0 < subgaussianMGFConst := Real.exp_pos 23
      calc Real.log (2 * X) ≤ (fp.g : ℝ) := hlog_le_g
        _ ≤ (2560 * 256 / 36868 : ℝ) * (fp.g : ℝ) := by
            have hg_nn : 0 ≤ (fp.g : ℝ) := Nat.cast_nonneg _
            linarith
        _ = (16384 * subgaussianMGFConst * (2560 * (fp.g : ℝ))) * (256 / 36868) / (4096 * (4 * subgaussianMGFConst)) := by
            field_simp [hCsg_pos.ne']; ring
        _ ≤ ((fp.B : ℝ) * η) * ((fp.s : ℝ) * u_star ^ 2) / (4096 * (4 * subgaussianMGFConst)) := by
            gcongr
        _ = (fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (η / 4096) / (4 * subgaussianMGFConst) := by ring
    refine h1.trans ?_
    have hneg_exp : -((fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst)) ≤
        -Real.log (2 * X) := neg_le_neg hexp_ge
    have harg : -(fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst) =
        -((fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst)) := by ring
    change 2 * Real.exp (-(fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst)) ≤ 1 / X
    rw [harg]
    calc 2 * Real.exp (-((fp.B : ℝ) * (fp.s : ℝ) * u_star ^ 2 * (Real.sqrt η / 64) ^ 2 / (4 * subgaussianMGFConst)))
        ≤ 2 * Real.exp (-Real.log (2 * X)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_exp) (by norm_num)
      _ = 2 * (2 * X)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = 1 / X := by field_simp [hX_pos.ne']
  exact ⟨hcopies, hdrift, htail⟩

/-- **Theorem A.1 (Fresh-Inputs Half, `thm:l2-engine`, `app_measurement.tex:38–52`):**
    From `O((γ η)⁻² log³ X)` single copies processed one at a time via concrete Protocol C.2
    (`freshEngineProtocol ... false`), we obtain estimates `m̂` (computed purely from the
    classical transcript!) and randomized replay output `σ(rec)` (genuine `mixState` of
    `replayState` on one more copy of `ω`) satisfying:
    - `E[‖m_σ - b‖²] ≤ η [V_ω - v + γ (V_ω + M / X)]`,
    - `Pr[|m̂_i - m_{σ, i}| > √η / 32] ≤ 1 / X` for every `i : Fin M`. -/
theorem thm_l2_engine_fresh {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v : ℝ) (hv_min : ∀ τ : MState d, v ≤ totalVar tests τ)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := freshEngineProtocol tests ω X η γ false
    let u_star := freshUStar X η γ false
    let σ_out := freshEngineReplayState tests ω hγ0 hγ1 false
    ((freshEngineNumCopies X η γ false : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v + γ * (totalVar tests ω + (M : ℝ) / X))) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
      1 / X) :=
  thm_l2_engine_fresh_aux tests hR_norm ω v hv_min hX_M hX_2 hη0 hη1 hγ0 hγ1 false

/-- **Theorem A.1 (Single-Probe Fresh-Inputs Variant, `app_measurement.tex:53–55`):**
    A single probe qubit per test (`N = 1`, `freshEngineProtocol ... true`) suffices with the
    same `O((γ η)⁻² log³ X)` single-copy budget if we replace `γ (V_ω + M / X)` by
    `γ (∑_i Tr(ω D_i) + M / X)`. -/
theorem thm_l2_engine_fresh_single_probe {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v : ℝ) (hv_min : ∀ τ : MState d, v ≤ totalVar tests τ)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := freshEngineProtocol tests ω X η γ true
    let u_star := freshUStar X η γ true
    let σ_out := freshEngineReplayState tests ω hγ0 hγ1 true
    ((freshEngineNumCopies X η γ true : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v + γ * ((∑ i : Fin M, ω.exp_val (tests i).D) + (M : ℝ) / X))) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
      1 / X) :=
  thm_l2_engine_fresh_aux tests hR_norm ω v hv_min hX_M hX_2 hη0 hη1 hγ0 hγ1 true

end FreshL2Engine

end WUP.FeedbackInfo
