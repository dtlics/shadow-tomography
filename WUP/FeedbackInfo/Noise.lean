import WUP.FeedbackInfo.Core
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Feedback Information Bound — Lemma D.1 (`WUP.FeedbackInfo.Noise`)

Formalizes Lemma D.1 (`lem:feedback-noise`, `sec_information.tex:104–273`),
the martingale remainder bound (`sec_information.tex:63–71`), and the row-noise
bound (`eq:row-noise`, `sec_information.tex:128, 271–272`) on top of
`WUP.FeedbackInfo.Core` and `WUP.InfoGain.lem_gain`.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

private lemma trace_mstate_mul_sq_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : Matrix d d ℂ) (hA : Aᴴ = A) :
    0 ≤ (ρ.m * (A * A)).trace.re := by
  have htr : (ρ.m * (A * A)).trace = (A * ρ.m * Aᴴ).trace := by
    rw [hA, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hpsd : (A * ρ.m * Aᴴ).PosSemidef := ρ.psd.mul_mul_conjTranspose_same A
  have hspec := hpsd.isHermitian.spectral_theorem
  let U := (hpsd.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let lam := hpsd.isHermitian.eigenvalues
  have hσ_eq : A * ρ.m * Aᴴ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
  have h1 : (A * ρ.m * Aᴴ).trace = ∑ i : d, (lam i : ℂ) := by
    rw [hσ_eq, Matrix.trace_mul_cycle,
      show Uᴴ * U = 1 from (Matrix.mem_unitaryGroup_iff').mp hpsd.isHermitian.eigenvectorUnitary.2,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i

/-! ## Section 2A: Single-Step `ReplayStepSpec` Continuity & `lem_gain` Wrappers -/

section StepAvgHelpers

variable {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]

lemma continuous_stateAt_mat (spec : ReplayStepSpec k m d) (s : SignVec k) :
    Continuous (fun t : spec.StopType => (spec.stateAt t s).m) := by
  cases spec with
  | field σ₀ H₀ lam x T_op α =>
    have heq : (fun t : ℝ => (evolveState (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t σ₀).m) =
        fun t => unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t * σ₀.m *
          (unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t)ᴴ :=
      funext fun t => evolveState_mat _ t σ₀
    change Continuous (fun t : ℝ => (evolveState (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t σ₀).m)
    rw [heq]
    have hU := continuous_unitaryEvol_entrywise (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s)
    have hUH : Continuous (fun t => (unitaryEvol (ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s) t)ᴴ) :=
      continuous_pi fun a => continuous_pi fun b =>
        Complex.continuous_conj.comp ((continuous_apply a).comp ((continuous_apply b).comp hU))
    exact continuousOn_univ.mp (continuousOn_matrix_mul'
      (continuousOn_matrix_mul' hU.continuousOn continuousOn_const) hUH.continuousOn)
  | holevo Stop _ _ _ =>
    let : TopologicalSpace Stop := ⊥
    let : DiscreteTopology Stop := ⟨rfl⟩
    exact continuous_of_discreteTopology

lemma continuous_stateAt_trace (spec : ReplayStepSpec k m d) (s : SignVec k) (A : Matrix d d ℂ) :
    Continuous (fun t : spec.StopType => ((spec.stateAt t s).m * A).trace.re) :=
  Complex.continuous_re.comp (continuousOn_univ.mp
    (continuousOn_matrix_trace' (continuousOn_matrix_mul'
      (continuous_stateAt_mat spec s).continuousOn continuousOn_const)))

/-- Pointwise Option (i) field entropy-prediction + Young bound for a single `ReplayStepSpec`. -/
lemma stepAvg_field_young_bound {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : ReplayStepSpec k m d)
    (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (x : Fin m → SignVec k → ℝ)
    (T_op : Fin m → HermitianMat d ℂ) (α : SignVec k → ℝ)
    {C_coeff γ ξ : ℝ} (hCcoeff : 0 ≤ C_coeff) (hγ : 0 < γ) (hξ : 0 < ξ)
    (hsp : spec = ReplayStepSpec.field σ₀ H₀ (32 * ξ ^ 2 / γ) x T_op α) :
    (C_coeff / 32) * (γ ^ 2 / ξ ^ 2) *
      (∑ a : Fin k, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (signCoord a))) ≤
    18 * C_coeff ^ 2 * γ ^ 2 *
      spec.stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec k, (p sv : ℝ) *
          (((spec.stateAt t sv).m * ((T_op i).mat * (T_op i).mat)).trace.re)) +
    (1 / 6) * ∑ i : Fin m, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (x i)) := by
  subst hsp
  have hst : ∀ (t : ℝ) (sv : SignVec k),
      (ReplayStepSpec.field σ₀ H₀ (32 * ξ ^ 2 / γ) x T_op α).stateAt t sv =
      evolveState (H₀ + ∑ i : Fin m, ((32 * ξ ^ 2 / γ) * x i sv) • T_op i) t σ₀ := fun t sv =>
    evolveState_add_scalar _ (α sv) t σ₀
  have hst_fn : ∀ (t : ℝ),
      (ReplayStepSpec.field σ₀ H₀ (32 * ξ ^ 2 / γ) x T_op α).stateAt t =
      fun sv => evolveState (H₀ + ∑ i : Fin m, ((32 * ξ ^ 2 / γ) * x i sv) • T_op i) t σ₀ :=
    fun t => funext (hst t)
  simp_rw [ReplayStepSpec.stepAvg, hst_fn]
  have hent := (lem_gain_entropy_prediction (ProbDistribution.constant ()) p
    (fun _ => τ_prev) (fun _ => σ₀) (fun _ => H₀) (32 * ξ ^ 2 / γ) (fun _ => x) (fun _ => T_op)).2
  have hconst : (ProbDistribution.constant () default : ℝ) = 1 := by
    simp [ProbDistribution.constant]
  simp only [Finset.univ_unique, Finset.sum_singleton, hconst, one_mul] at hent
  set E_loc := ∫ t in (0 : ℝ)..1, ∑ i : Fin m, ∑ sv : SignVec k, (p sv : ℝ) *
    ((evolveState (H₀ + ∑ i' : Fin m, ((32 * ξ ^ 2 / γ) * x i' sv) • T_op i') t σ₀).m *
      ((T_op i).mat * (T_op i).mat)).trace.re
  set Γ_loc := ∑ i : Fin m, ∫ t in (0 : ℝ)..1,
    replayGain p τ_prev (fun sv => evolveState (H₀ + ∑ i' : Fin m, ((32 * ξ ^ 2 / γ) * x i' sv) • T_op i') t σ₀) (x i)
  have hE_nn : 0 ≤ E_loc := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p sv)
      (trace_mstate_mul_sq_nonneg (evolveState _ t σ₀) (T_op i).mat (T_op i).H)
  have hΓ_nn : 0 ≤ Γ_loc := Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => (replayGain_hasPSDBilin p _ _).nonneg _
  rw [abs_of_pos (by positivity : 0 < 32 * ξ ^ 2 / γ)] at hent
  have hmul := mul_le_mul_of_nonneg_left hent (by positivity : 0 ≤ (C_coeff / 32) * (γ ^ 2 / ξ ^ 2))
  have hcoef : (C_coeff / 32) * (γ ^ 2 / ξ ^ 2) * (2 * Real.sqrt 3 * (32 * ξ ^ 2 / γ) * Real.sqrt (E_loc * Γ_loc)) =
      (2 * Real.sqrt 3 * C_coeff * γ) * Real.sqrt (E_loc * Γ_loc) := by
    field_simp [hγ.ne', hξ.ne']
  rw [hcoef] at hmul
  -- Young: `(2 √3 C γ) √(E Γ) ≤ 18 C² γ² E + (1/6) Γ`
  have hyoung : (2 * Real.sqrt 3 * C_coeff * γ) * Real.sqrt (E_loc * Γ_loc) ≤
      18 * C_coeff ^ 2 * γ ^ 2 * E_loc + (1 / 6) * Γ_loc := by
    rw [Real.sqrt_mul hE_nn Γ_loc]
    have hdiff := sq_nonneg (3 * Real.sqrt 2 * C_coeff * γ * Real.sqrt E_loc - (1 / Real.sqrt 6) * Real.sqrt Γ_loc)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsqE : Real.sqrt E_loc ^ 2 = E_loc := Real.sq_sqrt hE_nn
    have hsqΓ : Real.sqrt Γ_loc ^ 2 = Γ_loc := Real.sq_sqrt hΓ_nn
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hrt : 3 * (Real.sqrt 2 / Real.sqrt 6) = Real.sqrt 3 := by
      rw [h6]; field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]; linarith
    have hcross : 2 * (3 * Real.sqrt 2 * C_coeff * γ * Real.sqrt E_loc) * ((1 / Real.sqrt 6) * Real.sqrt Γ_loc) =
        2 * Real.sqrt 3 * C_coeff * γ * (Real.sqrt E_loc * Real.sqrt Γ_loc) := by
      calc _ = 2 * (3 * (Real.sqrt 2 / Real.sqrt 6)) * C_coeff * γ * (Real.sqrt E_loc * Real.sqrt Γ_loc) := by ring
        _ = _ := by rw [hrt]
    have ht1 : (3 * Real.sqrt 2 * C_coeff * γ * Real.sqrt E_loc) ^ 2 = 18 * C_coeff ^ 2 * γ ^ 2 * E_loc := by
      calc _ = 9 * (Real.sqrt 2) ^ 2 * C_coeff ^ 2 * γ ^ 2 * (Real.sqrt E_loc) ^ 2 := by ring
        _ = _ := by rw [hsq2, hsqE]; ring
    have ht2 : ((1 / Real.sqrt 6) * Real.sqrt Γ_loc) ^ 2 = (1 / 6) * Γ_loc := by
      rw [mul_pow, one_div, inv_pow, hsq6, hsqΓ]; ring
    nlinarith
  exact hmul.trans hyoung

/-- Pointwise Option (ii) Holevo gain bound for a discrete `ReplayStepSpec`. -/
lemma stepAvg_holevo_gain_bound {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : ReplayStepSpec k m d) (hholevo : spec.isHolevo) :
    ∑ a : Fin k, spec.stepAvg (fun t => replayGain p τ_prev (spec.stateAt t) (signCoord a)) ≤
      (3 / Real.pi) * spec.stepAvg (fun t => WUP.InfoGain.holevoInfo p (spec.stateAt t)) := by
  cases spec with
  | field _ _ _ _ _ _ => exact absurd hholevo id
  | holevo Stop instFin q τ =>
    let : Fintype Stop := instFin
    have hb := lem_gain_holevo_bound q p (fun _ => τ_prev) τ
    change ∑ a : Fin k, ∑ t : Stop, (q t : ℝ) * replayGain p τ_prev (τ t) (signCoord a) ≤
      (3 / Real.pi) * ∑ t : Stop, (q t : ℝ) * WUP.InfoGain.holevoInfo p (τ t)
    rw [Finset.sum_comm]
    have heq : ∑ t : Stop, ∑ a : Fin k, (q t : ℝ) * replayGain p τ_prev (τ t) (signCoord a) =
        ∑ t : Stop, (q t : ℝ) * ∑ a : Fin k, replayGain p τ_prev (τ t) (signCoord a) :=
      Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [heq]; exact hb

/-- Unified target-update second-moment bound for any `ReplayStepSpec` (`.field` or `.holevo`). -/
lemma stepAvg_target_update_sq {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (spec : ReplayStepSpec k m d) (c_sc : ℝ) (T_op : HermitianMat d ℂ)
    (x y : SignVec k → ℝ)
    (hunb : ∀ sv : SignVec k, spec.stepAvg (fun t => ((spec.stateAt t sv).m * T_op.mat).trace.re) = y sv) :
    spec.stepAvg (fun t => replayRisk p (fun sv => τ_prev sv ⊗ᴹ spec.stateAt t sv) (fun sv => x sv + c_sc * y sv)) ≤
      replayRisk p τ_prev x +
      c_sc ^ 2 * spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re) := by
  let Umat : Matrix d d ℂ := (c_sc : ℂ) • T_op.mat
  have hUherm : Umatᴴ = Umat := by
    dsimp only [Umat]; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, T_op.H]
  have hunbU : ∀ sv : SignVec k,
      spec.stepAvg (fun t => ((spec.stateAt t sv).m * Umat).trace.re) = c_sc * y sv := fun sv => by
    have hrew : (fun t => ((spec.stateAt t sv).m * Umat).trace.re) =
        fun t => c_sc * ((spec.stateAt t sv).m * T_op.mat).trace.re := funext fun t => by
      dsimp only [Umat]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrew, stepAvg_smul, hunb sv]
  have hlem : spec.stepAvg (fun t => replayRisk p (fun sv => τ_prev sv ⊗ᴹ spec.stateAt t sv)
        (fun sv => x sv + c_sc * y sv)) ≤
      replayRisk p τ_prev x +
      spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re) := by
    cases spec with
    | field σ₀ H₀ lam xf Tf α =>
      exact lem_gain_target_update_uniform p τ_prev σ₀ (ReplayStepSpec.fieldH σ₀ H₀ lam xf Tf α)
        (fun _ => Umat) (fun _ => hUherm) continuous_const x (fun sv => c_sc * y sv) hunbU
    | holevo Stop instFin q τ =>
      let : Fintype Stop := instFin
      exact lem_gain_target_update_discrete p q τ_prev τ (fun _ => Umat) (fun _ => hUherm)
        x (fun sv => c_sc * y sv) hunbU
  -- Drop `- ∑_sv p_sv (c_sc * y sv)^2 ≤ 0` from the variance term
  have hvar_eq : spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * ((Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) *
          (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re) =
      c_sc ^ 2 * spec.stepAvg (fun t => ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re) -
      ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
    have hpt : ∀ t, ∑ sv : SignVec k, (p sv : ℝ) *
          ((spec.stateAt t sv).m * ((Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) *
            (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re =
        c_sc ^ 2 * (∑ sv : SignVec k, (p sv : ℝ) * ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re) -
        (∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) * ((spec.stateAt t sv).m * T_op.mat).trace.re) +
        ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
      intro t
      have hterm : ∀ sv : SignVec k,
          ((spec.stateAt t sv).m * ((Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) *
            (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1))).trace.re =
          c_sc ^ 2 * ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re -
          (2 * c_sc * y sv * c_sc) * ((spec.stateAt t sv).m * T_op.mat).trace.re + (c_sc * y sv) ^ 2 := by
        intro sv
        have hexp : (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) * (Umat - ((c_sc * y sv : ℝ) : ℂ) • 1) =
            ((c_sc ^ 2 : ℝ) : ℂ) • (T_op.mat * T_op.mat) -
            ((2 * c_sc * y sv * c_sc : ℝ) : ℂ) • T_op.mat +
            (((c_sc * y sv) ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
          dsimp only [Umat]
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul]
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
          ring
        rw [hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
          Complex.add_re, Complex.sub_re, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, (spec.stateAt t sv).tr', mul_one]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1 <;> refine Finset.sum_congr rfl fun sv _ => by ring
    simp_rw [hpt]
    have hc1 : Continuous (fun t => c_sc ^ 2 * ∑ sv : SignVec k, (p sv : ℝ) *
        ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun sv _ =>
        continuous_const.mul (continuous_stateAt_trace spec sv _))
    have hc2 : Continuous (fun t => ∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) *
        ((spec.stateAt t sv).m * T_op.mat).trace.re) :=
      continuous_finsetSum Finset.univ fun sv _ =>
        continuous_const.mul (continuous_stateAt_trace spec sv _)
    rw [stepAvg_add spec
        (fun t => c_sc ^ 2 * (∑ sv : SignVec k, (p sv : ℝ) * ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re) -
          ∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) * ((spec.stateAt t sv).m * T_op.mat).trace.re)
        (fun _ => ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2) (hc1.sub hc2) continuous_const,
      stepAvg_sub spec
        (fun t => c_sc ^ 2 * (∑ sv : SignVec k, (p sv : ℝ) * ((spec.stateAt t sv).m * (T_op.mat * T_op.mat)).trace.re))
        (fun t => ∑ sv : SignVec k, ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) * ((spec.stateAt t sv).m * T_op.mat).trace.re)
        hc1 hc2,
      stepAvg_const, stepAvg_smul,
      stepAvg_finsetSum spec Finset.univ
        (fun sv t => ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) * ((spec.stateAt t sv).m * T_op.mat).trace.re)
        (fun sv _ => continuous_const.mul (continuous_stateAt_trace spec sv _))]
    have hmid : ∑ sv : SignVec k, spec.stepAvg (fun t => ((p sv : ℝ) * (2 * c_sc * y sv * c_sc)) *
          ((spec.stateAt t sv).m * T_op.mat).trace.re) =
        2 * ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sv _ => ?_
      rw [stepAvg_smul, hunb sv]; ring
    rw [hmid]; ring
  have hnn : 0 ≤ ∑ sv : SignVec k, (p sv : ℝ) * (c_sc * y sv) ^ 2 :=
    Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p sv) (sq_nonneg _)
  linarith

end StepAvgHelpers

/-! ## Section 2B: Row Replay Observable `rowReplayOp` (`sec_information.tex:187–197`) -/

section FeedbackNoise

/-- Row-wise aggregate Hermitian observable `Y_full(q, i)` on `ReplayReg d (rowLast q)` whose
    mean over replay stops equals row `q`, entry `i` of `F_T` (`sec_information.tex:187–197`). -/
def rowReplayOp {r g : ℕ} {γ : ℝ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (f0 : ℝ) (T_op : ∀ j, HermitianMat (d j) ℂ) (q : Fin (g + 1)) :
    Matrix (ReplayReg d (rowLast r g γ q).val) (ReplayReg d (rowLast r g γ q).val) ℂ :=
  (((rotp r g γ 0 q * f0 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
    ∑ j' : Fin (rowLast r g γ q).val,
      ((rotp r g γ ⟨j'.val + 1, by omega⟩ q : ℝ) : ℂ) •
        liftReplayOp j'.val (T_op j'.val).mat (rowLast r g γ q).val j'.isLt

lemma rowReplayOp_herm {r g : ℕ} {γ : ℝ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (f0 : ℝ) (T_op : ∀ j, HermitianMat (d j) ℂ) (q : Fin (g + 1)) :
    (rowReplayOp (r := r) (g := g) (γ := γ) f0 T_op q)ᴴ =
      rowReplayOp (r := r) (g := g) (γ := γ) f0 T_op q := by
  unfold rowReplayOp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    liftReplayOp_herm j'.val (T_op j'.val).mat (T_op j'.val).H]

private lemma trace_mstate_mul_herm_im {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) :
    (ρ.m * A.mat).trace.im = 0 := by
  have hρH : ρ.mᴴ = ρ.m := ρ.M.H
  have hAH : A.matᴴ = A.mat := A.H
  have hstar : star (ρ.m * A.mat).trace = (ρ.m * A.mat).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hAH, hρH, Matrix.trace_mul_comm]
  have him : -(ρ.m * A.mat).trace.im = (ρ.m * A.mat).trace.im := by
    simpa [Complex.star_def] using congrArg Complex.im hstar
  linarith

/-- Mean and second-moment identities for `rowReplayOp` averaged over independent replay stops. -/
lemma rowReplayOp_mean_and_second_moment {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec K m (d j))
    (T_op : ∀ j, HermitianMat (d j) ℂ)
    (f : Fin (g * rotStep r γ + 1) → ℝ) (q : Fin (g + 1)) (s : SignVec K)
    (hmean : ∀ j' : Fin (rowLast r g γ q).val,
      (specs j'.val).stepAvg (fun t => (((specs j'.val).stateAt t s).m * (T_op j'.val).mat).trace.re) =
        f ⟨j'.val + 1, by omega⟩) :
    let rq := (rowLast r g γ q).val
    let Q := rowReplayOp (r := r) (g := g) (γ := γ) (f 0) T_op q
    let FT_q : ℝ := ∑ k : Fin (g * rotStep r γ + 1), rotp r g γ k q * f k
    prefixAvg specs rq (fun tp => ((prefixState specs rq tp s).m * Q).trace.re) = FT_q ∧
    prefixAvg specs rq (fun tp => ((prefixState specs rq tp s).m * (Q * Q)).trace.re) ≤
      FT_q ^ 2 + ∑ j' : Fin rq, (rotp r g γ ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        (specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m * ((T_op j'.val).mat * (T_op j'.val).mat)).trace.re) := by
  intro rq Q FT_q
  let p := rotp r g γ
  let T := g * rotStep r γ
  have hFT_eq : FT_q = p 0 q * f 0 + ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩ := by
    dsimp only [FT_q]
    have hzero : ∀ k : Fin (T + 1), k ∉ Finset.univ.filter (fun k : Fin (T + 1) => k ≤ rowLast r g γ q) →
        p k q * f k = 0 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      have hpk0 : p k q = 0 := by
        by_contra hne
        exact absurd (mem_rowSupp_le_rowLast hg hgr hγ0 hγ1 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          (not_le.mpr hk)
      rw [hpk0, zero_mul]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk => hzero k hk)]
    let Spos := Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k ≤ rowLast r g γ q)
    have hsplit : Finset.univ.filter (fun k : Fin (T + 1) => k ≤ rowLast r g γ q) = insert 0 Spos := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Spos,
        Fin.ext_iff, Fin.val_zero, Fin.le_def]; omega
    have hnot0 : (0 : Fin (T + 1)) ∉ Spos := by simp [Spos]
    rw [hsplit, Finset.sum_insert hnot0]
    congr 1
    refine (Finset.sum_bij (fun (j' : Fin rq) _ => (⟨j'.val + 1, by omega⟩ : Fin (T + 1)))
      (fun j' _ => by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact ⟨Nat.succ_pos _, j'.isLt⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk => by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
        exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)).symm
  have hcont_slot : ∀ (j' : Fin rq) (A : Matrix (d j'.val) (d j'.val) ℂ),
      Continuous (fun tp : StopPrefix specs rq =>
        (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * A).trace.re) := by
    intro j' A
    have heq : (fun tp : StopPrefix specs rq =>
          (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * A).trace.re) =
        fun tp => ((prefixState specs rq tp s).m * liftReplayOp j'.val A rq j'.isLt).trace.re :=
      funext fun tp => by rw [trace_prefixState_liftOp]
    rw [heq]; exact continuous_trace_prefixState specs rq s _
  have hMean : prefixAvg specs rq (fun tp => ((prefixState specs rq tp s).m * Q).trace.re) = FT_q := by
    have hexp : (fun tp : StopPrefix specs rq => ((prefixState specs rq tp s).m * Q).trace.re) =
        fun tp => p 0 q * f 0 + ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q *
          (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * (T_op j'.val).mat).trace.re := by
      funext tp; dsimp only [Q, rowReplayOp]
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, (prefixState specs rq tp s).tr', mul_one, Complex.ofReal_re,
        Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, trace_prefixState_liftOp]
    rw [hexp, prefixAvg_add specs rq
        (fun _ => p 0 q * f 0)
        (fun tp => ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q *
          (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * (T_op j'.val).mat).trace.re)
        continuous_const
        (continuous_finsetSum Finset.univ fun j' _ => continuous_const.mul (hcont_slot j' _)),
      prefixAvg_const, prefixAvg_finsetSum specs rq Finset.univ
        (fun j' tp => p ⟨j'.val + 1, by omega⟩ q *
          (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * (T_op j'.val).mat).trace.re)
        (fun j' _ => continuous_const.mul (hcont_slot j' _)), hFT_eq]
    congr 1; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [prefixAvg_smul,
      prefixAvg_slotFun specs j'.val (fun t => (((specs j'.val).stateAt t s).m * (T_op j'.val).mat).trace.re) rq j'.isLt,
      hmean j']
  refine ⟨hMean, ?_⟩
  let X : Fin rq → StopPrefix specs rq → ℝ := fun j' tp =>
    (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m * (T_op j'.val).mat).trace.re
  let X2 : Fin rq → StopPrefix specs rq → ℝ := fun j' tp =>
    (((specs j'.val).stateAt (slotStop specs j'.val rq j'.isLt tp) s).m *
      ((T_op j'.val).mat * (T_op j'.val).mat)).trace.re
  have hQ2_exp : ∀ tp : StopPrefix specs rq,
      ((prefixState specs rq tp s).m * (Q * Q)).trace.re =
        (p 0 q * f 0) ^ 2 +
        2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp +
        ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
          (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
            if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp := by
    intro tp; set c0 : ℝ := p 0 q * f 0
    let S_op : Matrix (ReplayReg d rq) (ReplayReg d rq) ℂ :=
      ∑ j' : Fin rq, ((p ⟨j'.val + 1, by omega⟩ q : ℝ) : ℂ) • liftReplayOp j'.val (T_op j'.val).mat rq j'.isLt
    have hQ2 : Q * Q = ((c0 ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) + ((2 * c0 : ℝ) : ℂ) • S_op + S_op * S_op := by
      have hQeq : Q = ((c0 : ℂ) • (1 : Matrix _ _ ℂ)) + S_op := rfl
      rw [hQeq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [hQ2, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      (prefixState specs rq tp s).tr', mul_one, Complex.ofReal_re]
    have htrS : ((prefixState specs rq tp s).m * (((2 * c0 : ℝ) : ℂ) • S_op)).trace.re =
        2 * c0 * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1; dsimp only [S_op]; rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, trace_prefixState_liftOp]
    have htrS2 : ((prefixState specs rq tp s).m * (S_op * S_op)).trace.re =
        ∑ j₁ : Fin rq, ∑ j₂ : Fin rq,
          (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
            if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp := by
      dsimp only [S_op]; rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      by_cases h12 : j₁ = j₂
      · subst h12; simp only [↓reduceIte, liftReplayOp_mul_self, trace_prefixState_liftOp, X2]
      · have hne : j₁.val ≠ j₂.val := fun h => h12 (Fin.ext h)
        simp only [h12, ↓reduceIte, trace_prefixState_liftOp_mul_ne specs hne]
        rw [Complex.mul_re,
          trace_mstate_mul_herm_im ((specs j₁.val).stateAt (slotStop specs j₁.val rq j₁.isLt tp) s) (T_op j₁.val),
          trace_mstate_mul_herm_im ((specs j₂.val).stateAt (slotStop specs j₂.val rq j₂.isLt tp) s) (T_op j₂.val),
          mul_zero, sub_zero]
    rw [htrS, htrS2]
  have hcont_pair : ∀ j₁ j₂ : Fin rq, Continuous (fun tp : StopPrefix specs rq =>
      (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) := fun j₁ j₂ => by
    refine continuous_const.mul ?_
    by_cases h12 : j₁ = j₂
    · simp only [h12, ↓reduceIte]; exact hcont_slot j₂ _
    · simp only [h12, ↓reduceIte]; exact (hcont_slot j₁ _).mul (hcont_slot j₂ _)
  rw [show (fun tp => ((prefixState specs rq tp s).m * (Q * Q)).trace.re) = _ from funext hQ2_exp]
  have hc1 : Continuous (fun tp : StopPrefix specs rq =>
      2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j' _ => continuous_const.mul (hcont_slot j' _))
  have hc2 : Continuous (fun tp : StopPrefix specs rq =>
      ∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) :=
    continuous_finsetSum Finset.univ fun j₁ _ => continuous_finsetSum Finset.univ fun j₂ _ => hcont_pair j₁ j₂
  rw [prefixAvg_add specs rq
      (fun tp => (p 0 q * f 0) ^ 2 + 2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp)
      (fun tp => ∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp)
      (continuous_const.add hc1) hc2,
    prefixAvg_add specs rq
      (fun _ => (p 0 q * f 0) ^ 2)
      (fun tp => 2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * X j' tp)
      continuous_const hc1, prefixAvg_const,
    prefixAvg_smul, prefixAvg_finsetSum specs rq Finset.univ
      (fun j' tp => p ⟨j'.val + 1, by omega⟩ q * X j' tp)
      (fun j' _ => continuous_const.mul (hcont_slot j' _)),
    prefixAvg_finsetSum specs rq Finset.univ
      (fun j₁ tp => ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp)
      (fun j₁ _ => continuous_finsetSum Finset.univ fun j₂ _ => hcont_pair j₁ j₂)]
  have hlin1 : ∑ j' : Fin rq, prefixAvg specs rq (fun tp => p ⟨j'.val + 1, by omega⟩ q * X j' tp) =
      ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun j' _ => by
      rw [prefixAvg_smul]
      dsimp only [X]
      rw [prefixAvg_slotFun specs j'.val (fun t => (((specs j'.val).stateAt t s).m * (T_op j'.val).mat).trace.re) rq j'.isLt,
        hmean j']
  have hlin2 : ∑ j₁ : Fin rq, prefixAvg specs rq (fun tp => ∑ j₂ : Fin rq,
        (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp) =
      ∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then (specs j₁.val).stepAvg (fun t =>
          (((specs j₁.val).stateAt t s).m * ((T_op j₁.val).mat * (T_op j₁.val).mat)).trace.re)
        else f ⟨j₁.val + 1, by omega⟩ * f ⟨j₂.val + 1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [prefixAvg_finsetSum specs rq Finset.univ
      (fun j₂ tp => (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then X2 j₁ tp else X j₁ tp * X j₂ tp)
      (fun j₂ _ => hcont_pair j₁ j₂)]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [prefixAvg_smul]; congr 1
    by_cases h12 : j₁ = j₂
    · subst h12; simp only [↓reduceIte]; dsimp only [X2]
      exact prefixAvg_slotFun specs j₁.val
        (fun t => (((specs j₁.val).stateAt t s).m * ((T_op j₁.val).mat * (T_op j₁.val).mat)).trace.re) rq j₁.isLt
    · simp only [h12, ↓reduceIte]; dsimp only [X]
      rw [prefixAvg_slotFun_mul_ne specs (fun h => h12 (Fin.ext h))
          (fun t => (((specs j₁.val).stateAt t s).m * (T_op j₁.val).mat).trace.re)
          (fun t => (((specs j₂.val).stateAt t s).m * (T_op j₂.val).mat).trace.re) rq j₁.isLt j₂.isLt,
        hmean j₁, hmean j₂]
  rw [hlin1, hlin2, hFT_eq]
  have hsq_exp : (p 0 q * f 0 + ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩) ^ 2 =
      (p 0 q * f 0) ^ 2 +
      2 * (p 0 q * f 0) * ∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩ +
      ∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        (f ⟨j₁.val + 1, by omega⟩ * f ⟨j₂.val + 1, by omega⟩) := by
    have hsum_sq : (∑ j' : Fin rq, p ⟨j'.val + 1, by omega⟩ q * f ⟨j'.val + 1, by omega⟩) ^ 2 =
        ∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
          (f ⟨j₁.val + 1, by omega⟩ * f ⟨j₂.val + 1, by omega⟩) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
    linear_combination hsum_sq
  rw [hsq_exp]
  have hdiag : (∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        if j₁ = j₂ then (specs j₁.val).stepAvg (fun t =>
          (((specs j₁.val).stateAt t s).m * ((T_op j₁.val).mat * (T_op j₁.val).mat)).trace.re)
        else f ⟨j₁.val + 1, by omega⟩ * f ⟨j₂.val + 1, by omega⟩) -
      (∑ j₁ : Fin rq, ∑ j₂ : Fin rq, (p ⟨j₁.val + 1, by omega⟩ q * p ⟨j₂.val + 1, by omega⟩ q) *
        (f ⟨j₁.val + 1, by omega⟩ * f ⟨j₂.val + 1, by omega⟩)) =
      ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        ((specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m * ((T_op j'.val).mat * (T_op j'.val).mat)).trace.re) -
          (f ⟨j'.val + 1, by omega⟩) ^ 2) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₁]
    · simp only [↓reduceIte]; ring
    · intro j₂ _ hne; simp [hne.symm]
    · simp
  have hsq_nn : 0 ≤ ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 * (f ⟨j'.val + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsub_le : ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        ((specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m * ((T_op j'.val).mat * (T_op j'.val).mat)).trace.re) -
          (f ⟨j'.val + 1, by omega⟩) ^ 2) ≤
      ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
        (specs j'.val).stepAvg (fun t =>
          (((specs j'.val).stateAt t s).m * ((T_op j'.val).mat * (T_op j'.val).mat)).trace.re) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  linarith

/-! ## Section 2C: Modular Helper Lemmas for `lem_feedback_noise` -/

private def avgGain {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (j' : ℕ) (X : Ω → SignVec K → ℝ) : ℝ :=
  ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
    replayGain (uniformSigns K) (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (X ω))

private def avgRisk {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (r' : ℕ) (X : Ω → SignVec K → ℝ) : ℝ :=
  ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r' (fun tp =>
    replayRisk (uniformSigns K) (prefixState (specs ω) r' tp) (X ω))

private lemma avgGain_eq_sub {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (j' : ℕ) (X : Ω → SignVec K → ℝ) :
    avgGain pub specs j' X = avgRisk pub specs j' X - avgRisk pub specs (j' + 1) X := by
  dsimp only [avgGain, avgRisk]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_sub]; congr 1
  have hsub : (fun tp : StopPrefix (specs ω) (j' + 1) =>
        replayGain (uniformSigns K) (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (X ω)) =
      fun tp => replayRisk (uniformSigns K) (prefixState (specs ω) j' tp.1) (X ω) -
        replayRisk (uniformSigns K) (prefixState (specs ω) (j' + 1) tp) (X ω) := rfl
  rw [hsub, prefixAvg_sub (specs ω) (j' + 1)
      (fun tp : StopPrefix (specs ω) (j' + 1) => replayRisk (uniformSigns K) (prefixState (specs ω) j' tp.1) (X ω))
      (fun tp : StopPrefix (specs ω) (j' + 1) => replayRisk (uniformSigns K) (prefixState (specs ω) (j' + 1) tp) (X ω))
      ((continuous_replayRisk_prefixState (uniformSigns K) (specs ω) j' (X ω)).comp continuous_fst)
      (continuous_replayRisk_prefixState (uniformSigns K) (specs ω) (j' + 1) (X ω)),
    prefixAvg_ignore_last (specs ω) j'
      (fun tp : StopPrefix (specs ω) j' => replayRisk (uniformSigns K) (prefixState (specs ω) j' tp) (X ω))]

private lemma avgRisk_nonneg {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (r' : ℕ) (X : Ω → SignVec K → ℝ) :
    0 ≤ avgRisk pub specs r' X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
    (prefixAvg_nonneg (specs ω) r' _ (continuous_replayRisk_prefixState (uniformSigns K) (specs ω) r' (X ω))
      fun _ => (replayRisk_hasPSDBilin (uniformSigns K) _).nonneg _)

private lemma avgRisk_le_L2 {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (r' : ℕ) (X : Ω → SignVec K → ℝ) :
    avgRisk pub specs r' X ≤ ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * (X ω sv) ^ 2 := by
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg pub ω)
  have hle := prefixAvg_mono (specs ω) r' _ (fun _ => probExpect (uniformSigns K) (fun sv => (X ω sv) ^ 2))
    (continuous_replayRisk_prefixState (uniformSigns K) (specs ω) r' (X ω)) continuous_const
    (fun tp => (lem_gain_quad_form (uniformSigns K) (prefixState (specs ω) r' tp) (fun _ => unitMState)).2.2 (X ω))
  rwa [prefixAvg_const] at hle

private lemma avgGain_nonneg {K m : ℕ} {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) (j' : ℕ) (X : Ω → SignVec K → ℝ) :
    0 ≤ avgGain pub specs j' X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
    (prefixAvg_nonneg (specs ω) (j' + 1) _ (continuous_replayGain_prefixState (uniformSigns K) (specs ω) j' (X ω))
      fun _ => (replayGain_hasPSDBilin (uniformSigns K) _ _).nonneg _)

private def signNoise {T K m : ℕ} {Ω : Type}
    (stepOf : Fin K → Fin (T + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (ω : Ω) (k : Fin (T + 1)) (i : Fin m) (sv : SignVec K) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
    coeff ω a * signCoord a sv

private def rowNoise {r g K m : ℕ} {γ : ℝ} {Ω : Type}
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (ω : Ω) (q : Fin (g + 1)) (i : Fin m) (sv : SignVec K) : ℝ :=
  ∑ k ∈ rowSupp r g γ q, rotp r g γ k q * signNoise stepOf coordOf coeff ω k i sv

/-- Step 1 of `lem_feedback_noise`: row-noise gain bounded by total sign gain `G_j`
    (`sec_information.tex:202–221`). -/
private lemma fb_step1_row_le_G
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 0 < Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (u ξ : Fin (g * rotStep r γ + 1) → ℝ)
    (hu_pos : ∀ k, 0 < u k) (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (C_coeff : ℝ) (hCcoeff : 0 ≤ C_coeff)
    (hcoeff_sq : ∀ ω k i,
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 ≤
        C_coeff / ((u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)))
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j))
    (j' : ℕ) (hj : j' < g * rotStep r γ) :
    Λ * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          ∑ i : Fin m, avgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i)) ≤
      (C_coeff / 32) * (γ ^ 2 / (ξ ⟨j' + 1, by omega⟩) ^ 2) *
        ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a) := by
  let p := rotp r g γ
  let p_unif := uniformSigns K
  let s := rotStep r γ
  let jFin : Fin (g * s + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds hr1 hγ0 hγ1).1
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos hΛ hs_pos) hB
  have hξj_pos : 0 < ξ jFin := hξ_pos jFin
  let Bk : Fin (g * s + 1) → ℕ := fun k => if k.val = 0 then s * B else B
  have hrow_pt : ∀ (ω : Ω) (tp : StopPrefix (specs ω) (j' + 1)) (q : Fin (g + 1))
      (hq : j' < (rowLast r g γ q).val) (i : Fin m),
      replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2)
          (rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i) ≤
        ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i),
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a) := by
    intro ω tp q hq i
    let Sqi := Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i)
    have hbi_eq : Sqi = (rowSupp r g γ q).biUnion
        (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) := by
      ext a; simp only [Sqi, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨stepOf a, h1, rfl, h2⟩, fun ⟨_, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩⟩
    have hdisj : Set.PairwiseDisjoint (rowSupp r g γ q : Set (Fin (g * s + 1)))
        (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) := by
      intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.1.symm.trans (Finset.mem_filter.mp ha2).2.1)
    have hnRow_eq : rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i =
        fun sv => ∑ a ∈ Sqi, (p (stepOf a) q * coeff ω a) * signCoord a sv := by
      funext sv; unfold rowNoise signNoise
      rw [hbi_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2.1]; ring
    rw [hnRow_eq]
    have hcs := (replayGain_hasPSDBilin p_unif (prefixState (specs ω) j' tp.1)
      ((specs ω j').stateAt tp.2)).finset_sum_weighted_le Sqi
      (fun a => p (stepOf a) q * coeff ω a) (fun a => signCoord a)
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => (replayGain_hasPSDBilin p_unif _ _).nonneg _))
    rw [hbi_eq, Finset.sum_biUnion hdisj]
    have hsq_in : ∑ k ∈ rowSupp r g γ q,
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
            (p (stepOf a) q * coeff ω a) ^ 2 =
        ∑ k ∈ rowSupp r g γ q, (p k q) ^ 2 *
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2.1]; ring
    rw [hsq_in]
    have hterm_le : ∀ k ∈ rowSupp r g γ q,
        (p k q) ^ 2 * (∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2) ≤
        (4 * C_coeff / (ξ jFin) ^ 2) * ((p k q) ^ 2 / (Bk k : ℝ)) := by
      intro k hk
      have hξ_ratio : ξ jFin ≤ 2 * u k := by
        have h1 := scale_le_two_mul_of_mem_rowSupp hg hgr hγ0 hγ1 hξ_pos hξ_mono hξ_step q hk
          (show jFin ≤ rowLast r g γ q by rw [Fin.le_def]; dsimp [jFin]; omega)
        linarith [hξ_le_u k]
      have hu_inv : 1 / (u k) ^ 2 ≤ 4 / (ξ jFin) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (hu_pos k)) (sq_pos_of_pos hξj_pos)]
        nlinarith [hξj_pos, hu_pos k]
      have hBk_pos : (0 : ℝ) < (Bk k : ℝ) := by
        dsimp [Bk]; split_ifs
        · exact Nat.cast_pos.mpr (Nat.mul_pos (rotStep_bounds hr1 hγ0 hγ1).1 (Nat.cast_pos.mp hB_pos))
        · exact hB_pos
      calc (p k q) ^ 2 * _
          ≤ (p k q) ^ 2 * (C_coeff / ((u k) ^ 2 * (Bk k : ℝ))) :=
            mul_le_mul_of_nonneg_left (hcoeff_sq ω k i) (sq_nonneg _)
        _ = C_coeff * (1 / (u k) ^ 2) * ((p k q) ^ 2 / (Bk k : ℝ)) := by
            field_simp [(hu_pos k).ne', hBk_pos.ne']
        _ ≤ C_coeff * (4 / (ξ jFin) ^ 2) * ((p k q) ^ 2 / (Bk k : ℝ)) := by gcongr
        _ = (4 * C_coeff / (ξ jFin) ^ 2) * ((p k q) ^ 2 / (Bk k : ℝ)) := by ring
    calc ∑ k ∈ rowSupp r g γ q, _
        ≤ (4 * C_coeff / (ξ jFin) ^ 2) * ∑ k ∈ rowSupp r g γ q, (p k q) ^ 2 / (Bk k : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ (4 * C_coeff / (ξ jFin) ^ 2) * (γ ^ 2 / (256 * Λ)) :=
          mul_le_mul_of_nonneg_left (rotp_row_sum_sq_div_B hg hgr hγ0 hγ1 hΛ hB q) (by positivity)
      _ = (C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2)) := by
          field_simp [hΛ.ne', hξj_pos.ne']; ring
  have hErow : ∀ (q : Fin (g + 1)), j' < (rowLast r g γ q).val → ∀ i : Fin m,
      avgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i) ≤
        ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i),
            avgGain pub specs j' (fun _ => signCoord a) := by
    intro q hq i
    let Sqi := Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i)
    dsimp only [avgGain]
    rw [Finset.mul_sum]
    have hrhs : ∑ a ∈ Sqi, ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
          ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) =
        ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
            ∑ a ∈ Sqi, replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)) := by
      calc ∑ a ∈ Sqi, ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
            ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
              replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))
          = ∑ a ∈ Sqi, ∑ ω : Ω, (pub ω : ℝ) * (((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
              prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        _ = ∑ ω : Ω, (pub ω : ℝ) * ∑ a ∈ Sqi, (((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
              prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => congrArg ((pub ω : ℝ) * ·) ?_
            rw [prefixAvg_smul (specs ω) (j' + 1) ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2)))
                (fun tp => ∑ a ∈ Sqi, replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)),
              prefixAvg_finsetSum (specs ω) (j' + 1) Sqi
                (fun a tp => replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))
                (fun a _ => continuous_replayGain_prefixState p_unif (specs ω) j' (signCoord a)),
              Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (prefixAvg_mono (specs ω) (j' + 1) _ _
        (continuous_replayGain_prefixState p_unif (specs ω) j' _)
        (continuous_const.mul (continuous_finsetSum Sqi fun a _ =>
          continuous_replayGain_prefixState p_unif (specs ω) j' (signCoord a)))
        (fun tp => hrow_pt ω tp q hq i)) (prob_nonneg pub ω)
  have hsum_R : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
        ∑ i : Fin m, avgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i) ≤
      ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
        (2 * ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a)) := by
    calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            ∑ i : Fin m, ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i),
                avgGain pub specs j' (fun _ => signCoord a) :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun i _ => hErow q (Finset.mem_filter.mp hq).2 i
      _ = ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
            ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q),
                avgGain pub specs j' (fun _ => signCoord a) := by
          simp_rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_biUnion]
          · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨coordOf a, h1, rfl⟩⟩
          · intro i₁ _ i₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
            exact hne ((Finset.mem_filter.mp ha1).2.2.symm.trans (Finset.mem_filter.mp ha2).2.2)
      _ ≤ ((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
            (2 * ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                  ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q),
                    avgGain pub specs j' (fun _ => signCoord a)
              ≤ ∑ q : Fin (g + 1), ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q),
                  avgGain pub specs j' (fun _ => signCoord a) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs j' _
            _ = ∑ a : Fin K, ((Finset.univ.filter fun q : Fin (g + 1) => rotp r g γ (stepOf a) q ≠ 0).card : ℝ) *
                  avgGain pub specs j' (fun _ => signCoord a) := by
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                congr 3; ext q; simp [rowSupp]
            _ ≤ ∑ a : Fin K, 2 * avgGain pub specs j' (fun _ => signCoord a) :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast rotp_step_row_card_le_two hg hgr hγ0 hγ1 (stepOf a))
                  (avgGain_nonneg pub specs j' _)
            _ = 2 * ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a) := (Finset.mul_sum _ _ _).symm
  have hmul := mul_le_mul_of_nonneg_left hsum_R hΛ.le
  have hrhs : Λ * (((C_coeff / 64) * (γ ^ 2 / (Λ * (ξ jFin) ^ 2))) *
      (2 * ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a))) =
      (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a) := by
    field_simp [hΛ.ne', hξj_pos.ne']; ring
  linarith

/-- Step 3 of `lem_feedback_noise`: causal decomposition of `Γ_{j'}(ĉ_j)` (`sec_information.tex:228–250`). -/
private lemma fb_step3_cHat_decomp
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (b : Fin m → ℝ)
    (f β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    (hβ0_const : ∀ ω i s₁ s₂, β ω 0 i s₁ = β ω 0 i s₂)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j))
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s, (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (j' : ℕ) (hj : j' < g * rotStep r γ) :
    let p := rotp r g γ
    let s := rotStep r γ
    let T := g * s
    let n := signNoise stepOf coordOf coeff
    let y : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      b i + f ω k i sv + β ω k i sv + n ω k i sv + z ω k i sv
    let dVec : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      z ω k i sv + if 0 < k.val then β ω k i sv else 0
    let F' : Ω → Fin (g + 1) → Fin m → SignVec K → ℝ := fun ω q i sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv
    ∑ i : Fin m, avgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, by omega⟩ i) ≤
      3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            ∑ i : Fin m, avgGain pub specs j' (fun ω => rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff ω q i)) +
      3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i) +
      3 * ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j' (fun ω => F' ω q i) := by
  intro p s T n y dVec F'
  let p_unif := uniformSigns K
  let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
  have hj_pos : 0 < jFin.val := Nat.succ_pos j'
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 jFin hj_pos
  have hw_pos : 0 < pathWeight p jFin := lt_of_lt_of_le (by positivity) hgeom.2.2.2.2.1
  have hnormSq_div_w : vecNormSq (p jFin) / (pathWeight p jFin) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hw_pos)]
    have hnn : 0 ≤ vecNormSq (p jFin) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p jFin))]) hgeom.2.2.2.2.2.2.1
    rwa [Real.sq_sqrt hnn] at h1
  let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
  have hpt : ∀ (ω : Ω) (tp : StopPrefix (specs ω) (j' + 1)) (i : Fin m),
      let τp := prefixState (specs ω) j' tp.1
      let τB := (specs ω j').stateAt tp.2
      replayGain p_unif τp τB (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) ≤
        3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              replayGain p_unif τp τB (nRow ω q i)) +
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) +
        3 * ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
    intro ω tp i τp τB
    have hQ := replayGain_hasPSDBilin p_unif τp τB
    have hfut0 : ∀ a : Fin K, j' + 1 ≤ (stepOf a).val → replayGain p_unif τp τB (signCoord a) = 0 := by
      intro a ha
      have hprev_inv : ∀ (r' : ℕ) (hr' : r' ≤ j') (tp' : StopPrefix (specs ω) r') (sv : SignVec K),
          prefixState (specs ω) r' tp' (flipSign a sv) = prefixState (specs ω) r' tp' sv := by
        intro r'; induction r' with
        | zero => intro _ _ _; rfl
        | succ r' ih => intro hr' tp' sv; dsimp only [prefixState]
                        rw [ih (by omega) tp'.1 sv, hcausal ω r' (by omega) a (by omega) tp'.2 sv]
      exact replayGain_future_sign_eq_zero τp τB a (fun sv => hprev_inv j' le_rfl tp.1 sv)
        (fun sv => hcausal ω j' hj a ha tp.2 sv)
    let Term1 : SignVec K → ℝ := fun sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k < jFin ∧ pathGram p jFin k ≠ 0),
        pathCoeff p jFin k * dVec ω k i sv
    let Term2 : SignVec K → ℝ := fun sv =>
      -(1 / pathWeight p jFin) * ∑ q : Fin (g + 1), p jFin q * F' ω q i sv
    let Term3 : SignVec K → ℝ := fun sv =>
      -(1 / pathWeight p jFin) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          p jFin q * nRow ω q i sv
    let c0_val : ℝ := b i + pathCoeff p jFin 0 * (f ω 0 i (fun _ => false) + β ω 0 i (fun _ => false))
    let Fut : SignVec K → ℝ := fun sv =>
      (1 / pathWeight p jFin) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          p jFin q * ∑ k ∈ (rowSupp r g γ q).filter (fun k : Fin (T + 1) => jFin ≤ k),
            p k q * n ω k i sv
    have hdecomp_sv : ∀ sv : SignVec K,
        pathPred p (fun k i' => y ω k i' sv) jFin i = c0_val + Fut sv + (Term1 sv + Term2 sv + Term3 sv) := by
      intro sv; unfold pathPred
      have ha_sum := pathCoeff_sum_eq_one p jFin hw_pos.ne'
      have hlt_eq : Finset.univ.filter (· < jFin) =
          insert 0 (Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j')) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, Fin.val_zero, jFin]; omega
      have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j') := by simp
      have hT1 : Term1 sv = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * dVec ω k i sv := by
        dsimp only [Term1]
        refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1) ?_
        intro k hk hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
        have hK0 : pathGram p jFin k = 0 := by by_contra hne; exact hnot ⟨hk, hne⟩
        simp [pathCoeff, hK0]
      have hT2 : Term2 sv = ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'),
          pathCoeff p jFin k * f ω k i sv := by
        dsimp only [Term2, F']; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold pathCoeff pathGram vecDot
        rw [neg_div, neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      have hT3_Fut : Fut sv + Term3 sv = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv := by
        have hsub_q : ∀ q : Fin (g + 1),
            (∑ k ∈ (rowSupp r g γ q).filter (fun k => jFin ≤ k), p k q * n ω k i sv) -
            (∑ k ∈ rowSupp r g γ q, p k q * n ω k i sv) =
            -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) := by
          intro q
          have hpart := Finset.sum_filter_add_sum_filter_not (rowSupp r g γ q) (fun k => k < jFin)
            (fun k => p k q * n ω k i sv)
          have hnot_lt : (rowSupp r g γ q).filter (fun k => ¬ k < jFin) =
              (rowSupp r g γ q).filter (fun k => jFin ≤ k) := by ext k; simp [not_lt]
          rw [hnot_lt] at hpart; linarith
        have hcomb : Fut sv + Term3 sv =
            (1 / pathWeight p jFin) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) := by
          dsimp only [Fut, Term3, nRow, rowNoise]
          rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun q _ => ?_; rw [← mul_sub, hsub_q q]
        rw [hcomb]
        have hdrop_q : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv) =
            ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
          calc ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ (rowSupp r g γ q).filter (fun k => k < jFin), p k q * n ω k i sv)
              = ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
                refine Finset.sum_congr rfl fun q _ => ?_; congr 1; congr 1
                refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2) ?_
                intro k hk hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowSupp] at hk hnot
                have hpk0 : p k q = 0 := by by_contra hne; exact hnot ⟨hne, hk⟩
                rw [hpk0, zero_mul]
            _ = ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv) := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                have hpj0 : p jFin q = 0 := by
                  by_contra hne
                  have hle := mem_rowSupp_le_rowLast hg hgr hγ0 hγ1 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                  rw [Fin.le_def] at hle; dsimp [jFin] at hle; omega
                rw [hpj0, zero_mul]
        rw [hdrop_q]
        calc (1 / pathWeight p jFin) * ∑ q : Fin (g + 1), p jFin q * -(∑ k ∈ Finset.univ.filter (· < jFin), p k q * n ω k i sv)
            = ∑ q : Fin (g + 1), ∑ k ∈ Finset.univ.filter (· < jFin),
                (-(1 / pathWeight p jFin) * (p jFin q * p k q)) * n ω k i sv := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k ∈ Finset.univ.filter (· < jFin), ∑ q : Fin (g + 1),
                (-(1 / pathWeight p jFin) * (p jFin q * p k q)) * n ω k i sv := Finset.sum_comm
          _ = ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv := by
              refine Finset.sum_congr rfl fun k _ => ?_
              unfold pathCoeff pathGram vecDot
              rw [neg_div, neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun q _ => by ring
      rw [hT1, hT2]
      have hstep_sum : ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * y ω k i sv =
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k) * b i +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * (f ω k i sv + (if k.val = 0 then β ω 0 i sv else 0))) +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * dVec ω k i sv) +
          (∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * n ω k i sv) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [y, dVec]
        by_cases hk0 : k.val = 0
        · have hk : k = 0 := Fin.ext hk0; subst hk; simp; ring
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0; simp only [hk0, hkpos, ↓reduceIte]; ring
      have hfirst : ∑ k ∈ Finset.univ.filter (· < jFin), pathCoeff p jFin k * (f ω k i sv + (if k.val = 0 then β ω 0 i sv else 0)) =
          pathCoeff p jFin 0 * (f ω 0 i (fun _ => false) + β ω 0 i (fun _ => false)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), pathCoeff p jFin k * f ω k i sv := by
        rw [hlt_eq, Finset.sum_insert hnot0]
        simp only [Fin.val_zero, ↓reduceIte]
        have hpos_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'),
              pathCoeff p jFin k * (f ω k i sv + if k.val = 0 then β ω 0 i sv else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'),
              pathCoeff p jFin k * f ω k i sv :=
          Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2.1.ne']
        rw [hpos_eq, hf0_const ω i sv (fun _ => false), hβ0_const ω i sv (fun _ => false)]
      rw [hstep_sum, ha_sum, one_mul, hfirst]; dsimp only [c0_val]; linarith [hT3_Fut]
    have hFut_zero : replayGain p_unif τp τB Fut = 0 := by
      let Sfut := Finset.univ.filter (fun a : Fin K => j' + 1 ≤ (stepOf a).val)
      let cfut : Fin K → ℝ := fun a =>
        (1 / pathWeight p jFin) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p jFin q * (p (stepOf a) q * coeff ω a) else 0
      have hFut_lin : Fut = fun sv => ∑ a ∈ Sfut, cfut a * signCoord a sv := by
        funext sv; dsimp only [Fut, n, signNoise, cfut]
        rw [Finset.mul_sum]
        have hR : ∑ a ∈ Sfut, ((1 / pathWeight p jFin) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p jFin q * (p (stepOf a) q * coeff ω a) else 0) *
              signCoord a sv =
            ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              ∑ a ∈ Sfut, (1 / pathWeight p jFin) *
                (if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p jFin q * (p (stepOf a) q * coeff ω a) else 0) *
                signCoord a sv := by
          have h1 : ∀ a ∈ Sfut, ((1 / pathWeight p jFin) *
                ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                  if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p jFin q * (p (stepOf a) q * coeff ω a) else 0) *
                signCoord a sv =
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                (1 / pathWeight p jFin) *
                  (if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p jFin q * (p (stepOf a) q * coeff ω a) else 0) *
                  signCoord a sv := fun a _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        rw [hR]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hL : (1 / pathWeight p jFin) * (p jFin q *
              ∑ k ∈ (rowSupp r g γ q).filter (fun k => jFin ≤ k),
                p k q * ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                  coeff ω a * signCoord a sv) =
            ∑ k ∈ (rowSupp r g γ q).filter (fun k => jFin ≤ k),
              ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
                (1 / pathWeight p jFin) * (p jFin q * (p (stepOf a) q * (coeff ω a * signCoord a sv))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2.1]
        rw [hL, ← Finset.sum_biUnion]
        · have hS_eq : ((rowSupp r g γ q).filter (fun k => jFin ≤ k)).biUnion
              (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) =
              Sfut.filter (fun a => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i) := by
            ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Sfut, Fin.le_def, jFin]
            exact ⟨fun ⟨_, ⟨h1, h2⟩, h3, h4⟩ => ⟨h3 ▸ h2, h3 ▸ h1, h4⟩,
              fun ⟨h1, h2, h3⟩ => ⟨stepOf a, ⟨h2, h1⟩, rfl, h3⟩⟩
          rw [hS_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
          exact hne ((Finset.mem_filter.mp ha1).2.1.symm.trans (Finset.mem_filter.mp ha2).2.1)
      rw [hFut_lin]
      exact hQ.zero_of_finset_sum Sfut cfut (fun a => signCoord a) fun a ha => hfut0 a (Finset.mem_filter.mp ha).2
    have hdrop : replayGain p_unif τp τB (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) =
        replayGain p_unif τp τB (fun sv => Term1 sv + Term2 sv + Term3 sv) := by
      rw [show (fun sv => pathPred p (fun k i' => y ω k i' sv) jFin i) =
          fun sv => (c0_val + Fut sv) + (Term1 sv + Term2 sv + Term3 sv) from funext hdecomp_sv]
      have hz : replayGain p_unif τp τB (fun sv => c0_val + Fut sv) = 0 := by
        rw [hQ.add_eq_of_zero (replayGain_const_eq_zero p_unif τp τB c0_val) Fut, hFut_zero]
      exact hQ.add_eq_of_zero hz _
    rw [hdrop]
    have h3 := hQ.three_sum_le Term1 Term2 Term3
    have hB3 : replayGain p_unif τp τB Term3 ≤
        ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif τp τB (nRow ω q i) := by
      dsimp only [Term3]; rw [hQ.scale]
      have hcs := hQ.finset_sum_weighted_le
        (Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val))
        (fun q => p jFin q) (fun q => nRow ω q i)
      have hsum_p : ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          (p jFin q) ^ 2 ≤ vecNormSq (p jFin) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hnn_sum : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif τp τB (nRow ω q i) := Finset.sum_nonneg fun _ _ => hQ.nonneg _
      calc (-(1 / pathWeight p jFin)) ^ 2 * _
          ≤ (vecNormSq (p jFin) / (pathWeight p jFin) ^ 2) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                replayGain p_unif τp τB (nRow ω q i) := by
            calc (-(1 / pathWeight p jFin)) ^ 2 * _
                = (1 / (pathWeight p jFin) ^ 2) * _ := by ring
              _ ≤ (1 / (pathWeight p jFin) ^ 2) * (vecNormSq (p jFin) *
                    ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
                      replayGain p_unif τp τB (nRow ω q i)) :=
                  mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hsum_p hnn_sum))
                    (by positivity)
              _ = _ := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hnormSq_div_w hnn_sum
        _ = _ := one_mul _
    have hB2 : replayGain p_unif τp τB Term2 ≤ ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
      dsimp only [Term2]; rw [hQ.scale]
      have hcs := hQ.finset_sum_weighted_le Finset.univ (fun q => p jFin q) (fun q => F' ω q i)
      have hnn_sum : 0 ≤ ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := Finset.sum_nonneg fun _ _ => hQ.nonneg _
      calc (-(1 / pathWeight p jFin)) ^ 2 * _
          ≤ (vecNormSq (p jFin) / (pathWeight p jFin) ^ 2) * ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i) := by
            calc (-(1 / pathWeight p jFin)) ^ 2 * _
                = (1 / (pathWeight p jFin) ^ 2) * _ := by ring
              _ ≤ (1 / (pathWeight p jFin) ^ 2) * (vecNormSq (p jFin) *
                    ∑ q : Fin (g + 1), replayGain p_unif τp τB (F' ω q i)) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = _ := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hnormSq_div_w hnn_sum
        _ = _ := one_mul _
    have hB1 : replayGain p_unif τp τB Term1 ≤
        (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) := by
      let Snb := Finset.univ.filter (fun k : Fin (T + 1) => k < jFin ∧ pathGram p jFin k ≠ 0)
      rw [show Term1 = fun sv => ∑ k ∈ Snb, (1 : ℝ) * (fun sv' => pathCoeff p jFin k * dVec ω k i sv') sv from
        funext fun sv => by simp [Term1, Snb]]
      have hcs := hQ.finset_sum_weighted_le Snb (fun _ => (1 : ℝ)) (fun k sv => pathCoeff p jFin k * dVec ω k i sv)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcard : (Snb.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast rotp_prev_neighbors_card_le hg hgr hγ0 hγ1 jFin hj_pos
      have hsum_le : ∑ k ∈ Snb, replayGain p_unif τp τB (fun sv => pathCoeff p jFin k * dVec ω k i sv) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) := by
        calc ∑ k ∈ Snb, replayGain p_unif τp τB (fun sv => pathCoeff p jFin k * dVec ω k i sv)
            = ∑ k ∈ Snb, (pathCoeff p jFin k) ^ 2 * replayGain p_unif τp τB (dVec ω k i) :=
              Finset.sum_congr rfl fun k _ => hQ.scale _ _
          _ ≤ ∑ k ∈ Snb, vecNormSq (p k) * replayGain p_unif τp τB (dVec ω k i) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by
                have habs := rotp_abs_pathCoeff_le_norm hg hgr hγ0 hγ1 jFin k hj_pos
                have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hsq : (pathCoeff p jFin k) ^ 2 ≤ (Real.sqrt (vecNormSq (p k))) ^ 2 := by
                  refine sq_le_sq.mpr ?_
                  rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
                rwa [Real.sq_sqrt hnn] at hsq) (hQ.nonneg _)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by simp only [Snb, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, jFin] at hk ⊢; exact hk.1)
              (fun k _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hQ.nonneg _))
      exact hcs.trans ((mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => hQ.nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    linarith
  -- Average `hpt` over `(ω, tp)` and sum over `i`
  have hE_i : ∀ i : Fin m,
      avgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i) ≤
        3 * (∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              avgGain pub specs j' (fun ω => nRow ω q i)) +
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * avgGain pub specs j' (fun ω => dVec ω k i) +
        3 * ∑ q : Fin (g + 1), avgGain pub specs j' (fun ω => F' ω q i) := by
    intro i; dsimp only [avgGain]
    have hpull : ∀ {ι : Type} (S : Finset ι) (c : ι → ℝ) (X : ι → Ω → SignVec K → ℝ),
        ∑ a ∈ S, c a * ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (X a ω)) =
        ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          ∑ a ∈ S, c a * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (X a ω)) := by
      intro ι S c X; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [prefixAvg_finsetSum (specs ω) (j' + 1) S
        (fun a tp => c a * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (X a ω))
        (fun a _ => continuous_const.mul (continuous_replayGain_prefixState p_unif (specs ω) j' (X a ω))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [prefixAvg_smul]; ring
    have h1 := hpull (Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val)) (fun _ => 1) (fun q ω => nRow ω q i)
    have h2 := hpull (Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1)) (fun k => vecNormSq (p k)) (fun k ω => dVec ω k i)
    have h3 := hpull Finset.univ (fun _ => 1) (fun q ω => F' ω q i)
    simp only [one_mul] at h1 h3
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hcA : Continuous (fun tp : StopPrefix (specs ω) (j' + 1) =>
        3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
          replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) :=
      continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_replayGain_prefixState p_unif (specs ω) j' _)
    have hcB : Continuous (fun tp : StopPrefix (specs ω) (j' + 1) =>
        3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i)) :=
      continuous_const.mul (continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (continuous_replayGain_prefixState p_unif (specs ω) j' _))
    have hcC : Continuous (fun tp : StopPrefix (specs ω) (j' + 1) =>
        3 * ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) :=
      continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_replayGain_prefixState p_unif (specs ω) j' _)
    have hrhs_ω : (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i)) +
        (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i)) +
        (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          3 * ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) =
        (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i) +
          3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i) +
          3 * ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) := by
      rw [prefixAvg_add (specs ω) (j' + 1)
          (fun tp =>
            3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i) +
            3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
              vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i))
          (fun tp =>
            3 * ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i))
          (hcA.add hcB) hcC,
        prefixAvg_add (specs ω) (j' + 1)
          (fun tp =>
            3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
              replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))
          (fun tp =>
            3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
              vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i))
          hcA hcB]; ring
    have hsmul : 3 * ((pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))) +
        3 * (2 * (s : ℝ)) * ((pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i))) +
        3 * ((pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i))) =
        (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
          3 * ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
            replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i) +
          3 * (2 * (s : ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
            vecNormSq (p k) * replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (dVec ω k i) +
          3 * ∑ q : Fin (g + 1), replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω q i)) := by
      rw [← hrhs_ω, prefixAvg_smul, prefixAvg_smul, prefixAvg_smul]; ring
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left (prefixAvg_mono (specs ω) (j' + 1) _ _
      (continuous_replayGain_prefixState p_unif (specs ω) j' _) ((hcA.add hcB).add hcC)
      fun tp => hpt ω tp i) (prob_nonneg pub ω)
  calc ∑ i : Fin m, avgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) jFin i)
      ≤ _ := Finset.sum_le_sum fun i _ => hE_i i
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1; exact Finset.sum_comm
        · congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      · congr 1; exact Finset.sum_comm

/-- Step 4 of `lem_feedback_noise`: telescoping the remainder + bias gains (`sec_information.tex:252–257`). -/
private lemma fb_step4_dVec_sum
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (u_star C_su : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ C_su) (_hCsu : 0 ≤ C_su)
    (β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_z C_β : ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k) (hCz : 0 ≤ C_z) (hCβ : 0 ≤ C_β)
    (hz_L2 : ∀ k,
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2) ≤
        C_z * E k)
    (hβ_L2 : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * ∑ i : Fin m, (β ω j i sv) ^ 2 ≤
        C_β * (u j) ^ 4 * E j)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j)) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let dVec : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
      z ω k i sv + if 0 < k.val then β ω k i sv else 0
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i) ≤
      (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * D := by
  intro s T p dVec D
  set p_unif := uniformSigns K
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one hΛ) hs_pos) hB
  have hswap : ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i) =
      ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'),
          avgGain pub specs j' (fun ω => dVec ω k i) := by
    calc ∑ j' ∈ Finset.range T, (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
          vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i)
        = ∑ j' ∈ Finset.range T, ∑ k : Fin (T + 1),
            if k.val ≤ j' then (s : ℝ) * vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i) else 0 := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hiff : k.val < j' + 1 ↔ k.val ≤ j' := by omega
          by_cases hkj : k.val ≤ j'
          · simp only [eq_true (hiff.mpr hkj), eq_true hkj, ↓reduceIte]; ring
          · simp only [eq_false (mt hiff.mp hkj), eq_false hkj, ↓reduceIte]
      _ = ∑ k : Fin (T + 1), ∑ j' ∈ Finset.range T,
            if k.val ≤ j' then (s : ℝ) * vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω => dVec ω k i) else 0 :=
          Finset.sum_comm
      _ = ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
            ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'),
              avgGain pub specs j' (fun ω => dVec ω k i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have htele : ∀ (k : Fin (T + 1)) (i : Fin m),
      ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'), avgGain pub specs j' (fun ω => dVec ω k i) ≤
        ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * (dVec ω k i sv) ^ 2 := by
    intro k i
    rw [show (Finset.range T).filter (fun j' => k.val ≤ j') = Finset.Ico k.val T by
      ext j'; simp [Finset.mem_Ico, and_comm]]
    have htele_eq : ∀ n : ℕ, k.val ≤ n →
        ∑ j' ∈ Finset.Ico k.val n, avgGain pub specs j' (fun ω => dVec ω k i) =
          avgRisk pub specs k.val (fun ω => dVec ω k i) - avgRisk pub specs n (fun ω => dVec ω k i) := by
      intro n hn; induction n with
      | zero =>
        have hk0 : k.val = 0 := by omega
        simp [hk0]
      | succ n ih =>
        by_cases hkn : k.val ≤ n
        · rw [Finset.sum_Ico_succ_top hkn, ih hkn, avgGain_eq_sub]; ring
        · have hkeq : k.val = n + 1 := by omega
          simp [hkeq]
    rw [htele_eq T (Nat.lt_succ_iff.mp k.isLt)]
    linarith [avgRisk_nonneg pub specs T (fun ω => dVec ω k i), avgRisk_le_L2 pub specs k.val (fun ω => dVec ω k i)]
  have hstep1 : ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        ∑ i : Fin m, ∑ j' ∈ (Finset.range T).filter (fun j' => k.val ≤ j'), avgGain pub specs j' (fun ω => dVec ω k i) ≤
      ∑ k : Fin (T + 1), (s : ℝ) * vecNormSq (p k) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hs_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc _ ≤ ∑ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * (dVec ω k i sv) ^ 2 :=
          Finset.sum_le_sum fun i _ => htele k i
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm
  have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
      insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos k.val
  have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val) := by simp
  refine hstep1.trans ?_
  rw [hsplit, Finset.sum_insert hnot0]
  have h0_le : (s : ℝ) * vecNormSq (p 0) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω 0 i sv) ^ 2) ≤
      (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * ((s : ℝ) * W) := by
    have hd0 : ∀ ω i sv, dVec ω 0 i sv = z ω 0 i sv := fun _ _ _ => by simp [dVec]
    simp_rw [hd0]
    have hz0 := hz_L2 0; simp only [Fin.val_zero, ↓reduceIte, hE0] at hz0
    have hL2_le : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω 0 i sv) ^ 2 ≤
        C_z * W / ((s : ℝ) * (B : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hs_pos hB_pos)]
      have hcast : ((s * B : ℕ) : ℝ) = (s : ℝ) * (B : ℝ) := by push_cast; rfl
      change ((s * B : ℕ) : ℝ) * _ ≤ _ at hz0
      rw [hcast] at hz0
      linarith
    rw [rotp_zero_normSq]
    have hs2 : 65536 * (r : ℝ) ^ 2 ≤ γ ^ 2 * (s : ℝ) ^ 2 := by
      have h1 : 256 * (r : ℝ) ≤ γ * (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs_ge hγ0.le
        have hmul : γ * (256 * ((r : ℝ) / γ)) = 256 * (r : ℝ) := by field_simp [hγ0.ne']
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hs_le_B : (s : ℝ) ≤ (B : ℝ) := by nlinarith
    calc (s : ℝ) * (16 * (r : ℝ) ^ 2) * _
        ≤ (s : ℝ) * (16 * (r : ℝ) ^ 2) * (C_z * W / ((s : ℝ) * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hL2_le (by positivity)
      _ = (16 * (r : ℝ) ^ 2 / (B : ℝ)) * (C_z * W) := by field_simp [hs_pos.ne', hB_pos.ne']
      _ ≤ (16 * (γ ^ 2 * (s : ℝ) ^ 2 / 65536) / (s : ℝ)) * (C_z * W) := by gcongr; linarith
      _ = (C_z / 4096) * γ ^ 2 * ((s : ℝ) * W) := by field_simp [hs_pos.ne']; ring
      _ ≤ (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * ((s : ℝ) * W) := by
          have : C_z / 4096 ≤ C_z / 512 + C_β * C_su ^ 2 / 512 := by
            have : 0 ≤ C_β * C_su ^ 2 / 512 := by positivity
            linarith
          gcongr
  have hpos_le : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
        (s : ℝ) * vecNormSq (p k) *
          (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
        (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * E k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
    have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 k hkpos).2.2.2.1
    have hpk_sq : vecNormSq (p k) ≤ γ ^ 2 / 1024 := by
      have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p k))]) hnorm
      rw [Real.sq_sqrt hnn] at h1; linarith
    have hd_sq : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ≤
        2 * (C_z * E k / (B : ℝ)) + 2 * (C_β * (u k) ^ 4 * E k) := by
      have hsum2 : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ≤
          2 * (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2) +
          2 * (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (β ω k i sv) ^ 2) := by
        have h1 : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 ≤
            ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
              ∑ i : Fin m, (2 * (z ω k i sv) ^ 2 + 2 * (β ω k i sv) ^ 2) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sv _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
                dsimp only [dVec]; simp only [hkpos, ↓reduceIte]
                nlinarith [sq_nonneg (z ω k i sv - β ω k i sv)]) (prob_nonneg p_unif sv)) (prob_nonneg pub ω)
        refine h1.trans (le_of_eq ?_)
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1 <;> (
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc]; congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun sv _ => by ring)
      have hzk := hz_L2 k; simp only [hkpos.ne', ↓reduceIte] at hzk
      have hzk_div : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (z ω k i sv) ^ 2 ≤
          C_z * E k / (B : ℝ) := (le_div_iff₀ hB_pos).mpr (by linarith)
      linarith [hβ_L2 k hkpos]
    have hs_div_B : (s : ℝ) / (B : ℝ) ≤ 1 :=
      (div_le_one hB_pos).mpr ((le_mul_of_one_le_left hs_pos.le hΛ).trans hB)
    have hs_u4 : (s : ℝ) * (u k) ^ 4 ≤ C_su ^ 2 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
      have huk_4 : (u k) ^ 4 ≤ u_star ^ 4 := pow_le_pow_left₀ (hu_pos k).le (hu_le k) 4
      have h1 : (s : ℝ) * (u k) ^ 4 ≤ (s : ℝ) * u_star ^ 4 :=
        mul_le_mul_of_nonneg_left huk_4 hs_pos.le
      have h2 : (s : ℝ) * u_star ^ 4 ≤ ((s : ℝ) * u_star ^ 2) ^ 2 := by
        have hrew : ((s : ℝ) * u_star ^ 2) ^ 2 = (s : ℝ) * ((s : ℝ) * u_star ^ 4) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left (mul_nonneg hs_pos.le (by positivity)) hs1
      have h3 : ((s : ℝ) * u_star ^ 2) ^ 2 ≤ C_su ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs_pos.le (sq_nonneg _)) hsu 2
      exact h1.trans (h2.trans h3)
    calc (s : ℝ) * vecNormSq (p k) * _
        ≤ (s : ℝ) * (γ ^ 2 / 1024) * (2 * (C_z * E k / (B : ℝ)) + 2 * (C_β * (u k) ^ 4 * E k)) := by
          have hnn1 : 0 ≤ ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m, (dVec ω k i sv) ^ 2 :=
            Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
              (Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk_sq hs_pos.le) hnn1).trans
            (mul_le_mul_of_nonneg_left hd_sq (by positivity))
      _ = ((s : ℝ) / (B : ℝ)) * (C_z / 512) * γ ^ 2 * E k + ((s : ℝ) * (u k) ^ 4) * (C_β / 512) * γ ^ 2 * E k := by
          field_simp [hB_pos.ne']; ring
      _ ≤ 1 * (C_z / 512) * γ ^ 2 * E k + C_su ^ 2 * (C_β / 512) * γ ^ 2 * E k := by
          have := hE_nn k; gcongr
      _ = (C_z / 512 + C_β * C_su ^ 2 / 512) * γ ^ 2 * E k := by ring
  rw [← Finset.mul_sum] at hpos_le; dsimp only [D]; linarith

/-- Step 5 of `lem_feedback_noise`: midpoint telescoping for `F'` (`sec_information.tex:259–268`). -/
private lemma fb_step5_F'_sum
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (f : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_T : ℝ)
    (hW_nn : 0 ≤ W) (_hE_nn : ∀ k, 0 ≤ E k) (hCT : 0 ≤ C_T)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, Fin m → HermitianMat (d ω j) ℂ)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      (specs ω j').stepAvg (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i sv)
    (hdrift_sq : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ sv : SignVec K, (uniformSigns K sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) ≤
        C_T * E ⟨j' + 1, by omega⟩) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let F' : Ω → ℕ → Fin (g + 1) → Fin m → SignVec K → ℝ := fun ω r' q i sv =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ r'), p k q * f ω k i sv
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j' (fun ω => F' ω j' q i) ≤
      (C_T / 256) * γ ^ 2 * D := by
  intro s T p F' D
  set p_unif := uniformSigns K
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  have hmid_step : ∀ (j' : ℕ) (hj : j' < T) (q : Fin (g + 1)) (i : Fin m),
      2 * avgRisk pub specs (j' + 1) (fun ω => F' ω (j' + 1) q i) ≤
        2 * avgRisk pub specs j' (fun ω => F' ω j' q i) - avgGain pub specs j' (fun ω => F' ω j' q i) +
        4 * (p ⟨j' + 1, Nat.succ_lt_succ hj⟩ q) ^ 2 *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg (fun t =>
            ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) := by
    intro j' hj q i
    let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
    have hF_step : ∀ ω sv, F' ω (j' + 1) q i sv = F' ω j' q i sv + p jFin q * f ω jFin i sv := fun ω sv => by
      dsimp only [F']
      have hset : Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j' + 1) =
          insert jFin (Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j')) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jFin]; omega
      have hnot : jFin ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j') := by simp [jFin]
      rw [hset, Finset.sum_insert hnot, add_comm]
    have hpt_ω : ∀ (ω : Ω) (tp : StopPrefix (specs ω) j'),
        2 * (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)) ≤
        2 * replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i) -
          (specs ω j').stepAvg (fun t => replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)) +
          4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t =>
            ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) := by
      intro ω tp
      let xF := F' ω j' q i
      have h2z : (fun sv => 2 * F' ω (j' + 1) q i sv - xF sv) = fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv := by
        funext sv; rw [hF_step ω sv]; dsimp [xF]; ring
      have hupd := stepAvg_target_update_sq p_unif (prefixState (specs ω) j' tp) (specs ω j')
        (2 * p jFin q) (T_op ω j' i) xF (fun sv => f ω jFin i sv) (hdrift_mean ω j' hj i)
      have hmid_t : ∀ t : (specs ω j').StopType,
          2 * replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i) ≤
            replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF +
            replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv) := by
        intro t; rw [← h2z]
        exact (replayRisk_hasPSDBilin p_unif (prefixState (specs ω) (j' + 1) (tp, t))).midpoint_le xF _
      have hc1 : Continuous (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)) :=
        (continuous_replayRisk_prefixState p_unif (specs ω) (j' + 1) _).comp (continuous_const.prodMk continuous_id)
      have hc2 : Continuous (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF) :=
        (continuous_replayRisk_prefixState p_unif (specs ω) (j' + 1) xF).comp (continuous_const.prodMk continuous_id)
      have hc3 : Continuous (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t))
          (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv)) :=
        (continuous_replayRisk_prefixState p_unif (specs ω) (j' + 1) _).comp (continuous_const.prodMk continuous_id)
      have havg_mid := stepAvg_mono (specs ω j')
        (fun t => 2 * replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i))
        (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF +
          replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv))
        (continuous_const.mul hc1) (hc2.add hc3) hmid_t
      rw [stepAvg_smul, stepAvg_add (specs ω j')
        (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF)
        (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv))
        hc2 hc3] at havg_mid
      have hsub_eq : (specs ω j').stepAvg (fun t =>
            replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) xF) =
          replayRisk p_unif (prefixState (specs ω) j' tp) xF -
            (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF) := by
        change (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) j' tp) xF -
          replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) xF) = _
        rw [stepAvg_sub (specs ω j') _ _ continuous_const hc2, stepAvg_const]
      have hsq4 : (2 * p jFin q) ^ 2 = 4 * (p jFin q) ^ 2 := by ring
      rw [hsq4] at hupd
      change (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t))
          (fun sv => xF sv + (2 * p jFin q) * f ω jFin i sv)) ≤ _ at hupd
      linarith
    dsimp only [avgRisk, avgGain]
    have hω_avg : ∀ ω : Ω,
        2 * prefixAvg (specs ω) (j' + 1) (fun tp => replayRisk p_unif (prefixState (specs ω) (j' + 1) tp) (F' ω (j' + 1) q i)) ≤
        2 * prefixAvg (specs ω) j' (fun tp => replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i)) -
        prefixAvg (specs ω) (j' + 1) (fun tp =>
          replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (F' ω j' q i)) +
        4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) := by
      intro ω
      have hcL : Continuous (fun tp : StopPrefix (specs ω) j' =>
          2 * (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i))) :=
        continuous_const.mul (continuous_stepAvg_param (specs ω j') _ (continuous_replayRisk_prefixState p_unif (specs ω) (j' + 1) _))
      have hcR1 : Continuous (fun tp : StopPrefix (specs ω) j' =>
          2 * replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i)) :=
        continuous_const.mul (continuous_replayRisk_prefixState p_unif (specs ω) j' _)
      have hcR2 : Continuous (fun tp : StopPrefix (specs ω) j' =>
          (specs ω j').stepAvg (fun t => replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i))) :=
        continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _)
      have hmono := prefixAvg_mono (specs ω) j'
        (fun tp => 2 * (specs ω j').stepAvg (fun t => replayRisk p_unif (prefixState (specs ω) (j' + 1) (tp, t)) (F' ω (j' + 1) q i)))
        (fun tp => 2 * replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i) -
          (specs ω j').stepAvg (fun t => replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)) +
          4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re))
        hcL ((hcR1.sub hcR2).add continuous_const) (hpt_ω ω)
      rw [prefixAvg_smul,
        prefixAvg_add (specs ω) j'
          (fun tp => 2 * replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i) -
            (specs ω j').stepAvg (fun t => replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)))
          (fun _ => 4 * (p jFin q) ^ 2 * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re))
          (hcR1.sub hcR2) continuous_const,
        prefixAvg_sub (specs ω) j'
          (fun tp => 2 * replayRisk p_unif (prefixState (specs ω) j' tp) (F' ω j' q i))
          (fun tp => (specs ω j').stepAvg (fun t => replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (F' ω j' q i)))
          hcR1 hcR2,
        prefixAvg_smul, prefixAvg_const] at hmono
      exact hmono
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hω_avg ω) (prob_nonneg pub ω)
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    have hpull : ∀ (c : ℝ) (g : Ω → ℝ), ∑ ω : Ω, (pub ω : ℝ) * (c * g ω) = c * ∑ ω : Ω, (pub ω : ℝ) * g ω :=
      fun c g => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hpull 2, hpull 2, hpull (4 * (p jFin q) ^ 2)] at hsum
    linarith
  have htele_qi : ∀ (q : Fin (g + 1)) (i : Fin m),
      ∑ j' ∈ Finset.range T, avgGain pub specs j' (fun ω => F' ω j' q i) ≤
        ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
    intro q i
    let rhsTerm : ℕ → ℝ := fun j' =>
      if h : j' < T then
        4 * (p ⟨j' + 1, Nat.succ_lt_succ h⟩ q) ^ 2 *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re)
      else 0
    have hgen : ∀ n : ℕ, n ≤ T →
        2 * avgRisk pub specs n (fun ω => F' ω n q i) +
          ∑ j' ∈ Finset.range n, avgGain pub specs j' (fun ω => F' ω j' q i) ≤
        ∑ j' ∈ Finset.range n, rhsTerm j' := by
      intro n hn; induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have hEV0 : avgRisk pub specs 0 (fun ω => F' ω 0 q i) = 0 := by
          dsimp only [avgRisk]; refine Finset.sum_eq_zero fun ω _ => ?_
          have hF0 : F' ω 0 q i = fun _ => 0 := funext fun sv => by
            dsimp only [F']; refine Finset.sum_eq_zero fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
          rw [hF0, show prefixAvg (specs ω) 0 (fun tp => replayRisk p_unif (prefixState (specs ω) 0 tp) (fun _ => 0)) =
            replayRisk p_unif (fun _ => unitMState) (fun _ => 0) from rfl,
            (replayRisk_hasPSDBilin p_unif _).zero, mul_zero]
        linarith
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hnt : n < T := Nat.lt_of_succ_le hn
        have hrhs_n : rhsTerm n = 4 * (p ⟨n + 1, Nat.succ_lt_succ hnt⟩ q) ^ 2 *
            ∑ ω : Ω, (pub ω : ℝ) * (specs ω n).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω n).stateAt t sv).m * ((T_op ω n i).mat * (T_op ω n i).mat)).trace.re) := by
          dsimp only [rhsTerm]; simp only [hnt, ↓reduceDIte]
        rw [hrhs_n]
        linarith [hmid_step n hnt q i, ih (Nat.le_of_succ_le hn)]
    have hfin : ∑ j' ∈ Finset.range T, rhsTerm j' =
        ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j' _ => by dsimp only [rhsTerm]; simp only [j'.isLt, ↓reduceDIte]
    linarith [hgen T le_rfl, avgRisk_nonneg pub specs T (fun ω => F' ω T q i), hfin]
  have hsum_inner : ∀ q : Fin (g + 1),
      ∑ i : Fin m, ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
        ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) =
      ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
        ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
    intro q; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact (stepAvg_finsetSum (specs ω j'.val) Finset.univ
      (fun i t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
        (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re)
      fun i _ => continuous_finsetSum Finset.univ fun sv _ =>
        continuous_const.mul (continuous_stateAt_trace (specs ω j'.val) sv _)).symm
  calc ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j' (fun ω => F' ω j' q i)
      = ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ j' ∈ Finset.range T, avgGain pub specs j' (fun ω => F' ω j' q i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ ≤ ∑ q : Fin (g + 1), ∑ j' : Fin T, 4 * (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
        refine Finset.sum_le_sum fun q _ => (Finset.sum_le_sum fun i _ => htele_qi q i).trans (le_of_eq (hsum_inner q))
    _ = ∑ j' : Fin T, 4 * vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) *
          ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    _ ≤ ∑ j' : Fin T, 4 * (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
        refine Finset.sum_le_sum fun j' _ => ?_
        have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_pos j'.val)).2.2.2.1
        have hpk_sq : vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) ≤ γ ^ 2 / 1024 := by
          have hnn : 0 ≤ vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))]) hnorm
          rw [Real.sq_sqrt hnn] at h1; linarith
        have hnn_tr : 0 ≤ ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t =>
            ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
              (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
            (stepAvg_nonneg (specs ω j'.val) _ (continuous_finsetSum Finset.univ fun i _ =>
              continuous_finsetSum Finset.univ fun sv _ =>
                continuous_const.mul (continuous_stateAt_trace (specs ω j'.val) sv _)) fun t =>
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
                (trace_mstate_mul_sq_nonneg ((specs ω j'.val).stateAt t sv) (T_op ω j'.val i).mat (T_op ω j'.val i).H))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk_sq (by norm_num)) hnn_tr).trans
          (mul_le_mul_of_nonneg_left (hdrift_sq j'.val j'.isLt) (by positivity))
    _ ≤ (C_T / 256) * γ ^ 2 * D := by
        have hpull : ∑ j' : Fin T, 4 * (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) =
            (C_T / 256) * γ ^ 2 * ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
        rw [hpull]
        have hsum_E : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
          Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
            (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
            (fun _ _ => rfl)
        rw [hsum_E]
        exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)

/-- Step 7 of `lem_feedback_noise`: per-`(q, i)` information-Rademacher pairing (`sec_information.tex:193–200`). -/
private lemma fb_step7_pair_qi
    {r g K m : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1)) (coordOf : Fin K → Fin m) (coeff : Ω → Fin K → ℝ)
    (f : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, Fin m → HermitianMat (d ω j) ℂ)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (sv : SignVec K),
      (specs ω j').stepAvg (fun t => (((specs ω j').stateAt t sv).m * (T_op ω j' i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i sv)
    (q : Fin (g + 1)) (i : Fin m) :
    let p := rotp r g γ
    let T := g * rotStep r γ
    let p_unif := uniformSigns K
    let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
    (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv) ^ 2 ≤
      (4 * Real.exp 8) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re))) *
        (∑ j' ∈ Finset.range (rowLast r g γ q).val, avgGain pub specs j' (fun ω => nRow ω q i)) := by
  intro p T p_unif nRow
  set rq := (rowLast r g γ q).val
  let Qop : ∀ ω : Ω, Matrix (ReplayReg (d ω) rq) (ReplayReg (d ω) rq) ℂ :=
    fun ω => rowReplayOp (r := r) (g := g) (γ := γ) (f ω 0 i (fun _ => false)) (fun j => T_op ω j i) q
  have hQop_herm : ∀ ω, (Qop ω)ᴴ = Qop ω := fun ω => rowReplayOp_herm _ _ q
  let aFun : ∀ ω : Ω, StopPrefix (specs ω) rq → ℝ := fun ω tp =>
    ∑ sv : SignVec K, (p_unif sv : ℝ) * nRow ω q i sv * ((prefixState (specs ω) rq tp sv).m * Qop ω).trace.re
  let bFun : ∀ ω : Ω, StopPrefix (specs ω) rq → ℝ := fun ω tp =>
    ∑ sv : SignVec K, (p_unif sv : ℝ) * ((prefixState (specs ω) rq tp sv).m * (Qop ω * Qop ω)).trace.re
  let cFun : ∀ ω : Ω, StopPrefix (specs ω) rq → ℝ := fun ω tp =>
    ∑ j' ∈ Finset.range rq, replayGamma p_unif (slotStateAt (specs ω) tp) j' (nRow ω q i)
  let dCoeff : Ω → Fin K → ℝ := fun ω a =>
    if stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i then p (stepOf a) q * coeff ω a else 0
  have hnRow_lin : ∀ ω sv, nRow ω q i sv = ∑ a : Fin K, dCoeff ω a * signCoord a sv := by
    intro ω sv; dsimp only [nRow, rowNoise, signNoise, dCoeff]
    have hbi : ∑ k ∈ rowSupp r g γ q, p k q *
          ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), coeff ω a * signCoord a sv =
        ∑ k ∈ rowSupp r g γ q, ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
          (p (stepOf a) q * coeff ω a) * signCoord a sv := by
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2.1]; ring
    rw [hbi, ← Finset.sum_biUnion]
    · have hS : (rowSupp r g γ q).biUnion
          (fun k => Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i)) =
          Finset.univ.filter (fun a : Fin K => stepOf a ∈ rowSupp r g γ q ∧ coordOf a = i) := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩, fun ⟨h1, h2⟩ => ⟨stepOf a, h1, rfl, h2⟩⟩
      rw [hS, Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.1.symm.trans (Finset.mem_filter.mp ha2).2.1)
  have hpt_rad : ∀ ω (tp : StopPrefix (specs ω) rq),
      (aFun ω tp) ^ 2 ≤ (4 * Real.exp 8) * bFun ω tp * cFun ω tp := by
    intro ω tp
    have hrad := lem_gain_information_rademacher (r := rq) (ProbDistribution.constant ())
      (fun _ => slotStateAt (specs ω) tp) (fun _ => dCoeff ω) (fun _ => Qop ω) (fun _ => hQop_herm ω)
    simp [ProbDistribution.constant] at hrad
    have hpre : ∀ sv, replayPrefix (slotStateAt (specs ω) tp) rq sv = prefixState (specs ω) rq tp sv := fun sv => by
      rw [replayPrefix_slotStateAt (specs ω) tp rq le_rfl sv, prefixTake_self]
    dsimp only [aFun, bFun, cFun, p_unif]
    simp_rw [← hnRow_lin ω] at hrad
    simpa only [hpre] using hrad
  have hcont_c : ∀ ω, Continuous (cFun ω) := fun ω =>
    continuous_finsetSum (Finset.range rq) fun j' hj' => by
      have hlt : j' < rq := Finset.mem_range.mp hj'
      have heq : (fun tp : StopPrefix (specs ω) rq => replayGamma p_unif (slotStateAt (specs ω) tp) j' (nRow ω q i)) =
          fun tp => replayGain p_unif (prefixState (specs ω) j' (prefixTake (specs ω) (j' + 1) hlt tp).1)
            ((specs ω j').stateAt (prefixTake (specs ω) (j' + 1) hlt tp).2) (nRow ω q i) := funext fun tp => by
        rw [replayGamma_slotStateAt p_unif (specs ω) tp j' hlt, prefixTake_succ (specs ω) j' hlt tp]
      rw [heq]; exact (continuous_replayGain_prefixState p_unif (specs ω) j' _).comp (continuous_prefixTake (specs ω) (j' + 1) hlt)
  have hcs := pub_prefixAvg_sq_le_mul pub specs rq aFun bFun cFun
    (fun ω => continuous_finsetSum Finset.univ fun sv _ => continuous_const.mul (continuous_trace_prefixState (specs ω) rq sv (Qop ω)))
    (fun ω => continuous_finsetSum Finset.univ fun sv _ => continuous_const.mul (continuous_trace_prefixState (specs ω) rq sv (Qop ω * Qop ω)))
    hcont_c
    (fun ω tp => Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
      (trace_mstate_mul_sq_nonneg (prefixState (specs ω) rq tp sv) (Qop ω) (hQop_herm ω)))
    (fun ω tp => Finset.sum_nonneg fun j' hj' => by
      rw [replayGamma_slotStateAt p_unif (specs ω) tp j' (Finset.mem_range.mp hj')]
      exact (replayGain_hasPSDBilin p_unif _ _).nonneg _)
    (4 * Real.exp 8) (by positivity) hpt_rad
  have hFT_eq : ∀ ω sv, driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i =
      ∑ k : Fin (T + 1), p k q * f ω k i sv := fun ω sv => by
    unfold driftMatrix; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; exact Nat.lt_succ_iff.mp k.isLt
  have hA_eval : ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) rq (aFun ω) =
      ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv := by
    refine Finset.sum_congr rfl fun ω _ => ?_; congr 1
    dsimp only [aFun]
    rw [prefixAvg_finsetSum (specs ω) rq Finset.univ
      (fun sv tp => ((p_unif sv : ℝ) * nRow ω q i sv) * ((prefixState (specs ω) rq tp sv).m * Qop ω).trace.re)
      (fun sv _ => continuous_const.mul (continuous_trace_prefixState (specs ω) rq sv (Qop ω)))]
    refine Finset.sum_congr rfl fun sv _ => ?_; rw [prefixAvg_smul]
    have hms := (rowReplayOp_mean_and_second_moment hg hgr hγ0 hγ1 (specs ω) (fun j => T_op ω j i)
      (fun k => f ω k i sv) q sv (fun j' => hdrift_mean ω j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv)).1
    have hQ_sv : Qop ω = rowReplayOp (r := r) (g := g) (γ := γ) (f ω 0 i sv) (fun j => T_op ω j i) q := by
      dsimp only [Qop]; rw [hf0_const ω i (fun _ => false) sv]
    rw [hQ_sv, hms, hFT_eq]; ring
  have hB_eval : ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) rq (bFun ω) ≤
      ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
        ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 +
          ∑ j' : Fin rq, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re)) := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg pub ω)
    dsimp only [bFun]
    rw [prefixAvg_finsetSum (specs ω) rq Finset.univ
      (fun sv tp => (p_unif sv : ℝ) * ((prefixState (specs ω) rq tp sv).m * (Qop ω * Qop ω)).trace.re)
      (fun sv _ => continuous_const.mul (continuous_trace_prefixState (specs ω) rq sv (Qop ω * Qop ω)))]
    refine Finset.sum_le_sum fun sv _ => ?_; rw [prefixAvg_smul]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg p_unif sv)
    have hms := (rowReplayOp_mean_and_second_moment hg hgr hγ0 hγ1 (specs ω) (fun j => T_op ω j i)
      (fun k => f ω k i sv) q sv (fun j' => hdrift_mean ω j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega) i sv)).2
    have hQ_sv : Qop ω = rowReplayOp (r := r) (g := g) (γ := γ) (f ω 0 i sv) (fun j => T_op ω j i) q := by
      dsimp only [Qop]; rw [hf0_const ω i (fun _ => false) sv]
    rw [hQ_sv, hFT_eq]; exact hms
  have hC_eval : ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) rq (cFun ω) =
      ∑ j' ∈ Finset.range rq, avgGain pub specs j' (fun ω => nRow ω q i) := by
    dsimp only [avgGain]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]; congr 1; dsimp only [cFun]
    rw [prefixAvg_finsetSum (specs ω) rq (Finset.range rq) _ (fun j' hj' => by
      have hlt : j' < rq := Finset.mem_range.mp hj'
      have heq : (fun tp : StopPrefix (specs ω) rq => replayGamma p_unif (slotStateAt (specs ω) tp) j' (nRow ω q i)) =
          fun tp => replayGain p_unif (prefixState (specs ω) j' (prefixTake (specs ω) (j' + 1) hlt tp).1)
            ((specs ω j').stateAt (prefixTake (specs ω) (j' + 1) hlt tp).2) (nRow ω q i) := funext fun tp => by
        rw [replayGamma_slotStateAt p_unif (specs ω) tp j' hlt, prefixTake_succ (specs ω) j' hlt tp]
      rw [heq]; exact (continuous_replayGain_prefixState p_unif (specs ω) j' _).comp (continuous_prefixTake (specs ω) (j' + 1) hlt))]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hlt : j' < rq := Finset.mem_range.mp hj'
    have heq : (fun tp : StopPrefix (specs ω) rq => replayGamma p_unif (slotStateAt (specs ω) tp) j' (nRow ω q i)) =
        fun tp => replayGain p_unif (prefixState (specs ω) j' (prefixTake (specs ω) (j' + 1) hlt tp).1)
          ((specs ω j').stateAt (prefixTake (specs ω) (j' + 1) hlt tp).2) (nRow ω q i) := funext fun tp => by
      rw [replayGamma_slotStateAt p_unif (specs ω) tp j' hlt, prefixTake_succ (specs ω) j' hlt tp]
    rw [heq]
    exact prefixAvg_prefixTake (specs ω) (j' + 1) hlt
      (f := fun tp : StopPrefix (specs ω) (j' + 1) =>
        replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (nRow ω q i))
  rw [hA_eval, hC_eval] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_eval (by positivity))
    (Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs _ _))

/-! ## Section 2D: Main Lemma D.1 (`lem_feedback_noise`), Remainder, & Row-Noise Bounds -/

/-- Explicit constant in Lemma D.1 (`eq:shared-correlation`). -/
def feedbackNoiseConst (C_coeff C_z C_β C_su C_T C_hol : ℝ) : ℝ :=
  let C1 := max (18 * C_coeff ^ 2 * C_T) (C_coeff * C_hol / 32)
  let CR := C1 + C_z / 512 + C_β * C_su ^ 2 / 512 + C_T / 512
  Real.sqrt (8 * Real.exp 8 * max 1 (C_T / 1024) * CR)

/-- **Lemma D.1 (`lem_feedback_noise`, `lem:feedback-noise`, `sec_information.tex:104–273`)**:
    For the circular rotation schedule `p = rotp r g γ` (`1 ≤ g ≤ r`, `0 < γ ≤ 1`), batch sizes
    `B ≥ Λ s` (`Λ ≥ 1`, `B_0 = s B`, `B_k = B`), strengths `u_k ≤ u_*` with `s u_*^2 ≤ C_su`,
    nondecreasing scales `0 < ξ_j ≤ u_j` obeying `ξ_j ≤ 2 ξ_k` whenever `k < j` and `K_{jk} ≠ 0`,
    and product replays `specs` satisfying causality, drift tests `T_{ji}`, and at every step
    `j > 0` EITHER Option (i) (uniform-stop replay field `H_j^0 + (32 ξ_j² / γ) ĉ_j · T_j` up to
    a scalar) OR Option (ii) (Holevo bound `E I(χ : B_j) ≤ C_hol ξ_j² E_j`):
    `C ≤ feedbackNoiseConst * γ * √((A + γ² D) D / Λ)` (`eq:shared-correlation`). -/
theorem lem_feedback_noise
    {r g K m : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 1 ≤ Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    {Ω : Type} [Fintype Ω] (pub : ProbDistribution Ω)
    (stepOf : Fin K → Fin (g * rotStep r γ + 1))
    (coordOf : Fin K → Fin m)
    (coeff : Ω → Fin K → ℝ)
    (u ξ : Fin (g * rotStep r γ + 1) → ℝ) (u_star C_su : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star)
    (hsu : (rotStep r γ : ℝ) * u_star ^ 2 ≤ C_su) (hCsu : 0 ≤ C_su)
    (hξ_pos : ∀ k, 0 < ξ k) (hξ_le_u : ∀ k, ξ k ≤ u k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (C_coeff C_z C_β C_T C_hol : ℝ)
    (hCcoeff : 0 ≤ C_coeff) (hCz : 0 ≤ C_z) (hCβ : 0 ≤ C_β) (hCT : 0 ≤ C_T) (_hChol : 0 ≤ C_hol)
    (hcoeff_sq : ∀ ω k i,
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i), (coeff ω a) ^ 2 ≤
        C_coeff / ((u k) ^ 2 * ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ)))
    (b : Fin m → ℝ)
    (f β z : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ)
    (hf0_const : ∀ ω i s₁ s₂, f ω 0 i s₁ = f ω 0 i s₂)
    (hβ0_const : ∀ ω i s₁ s₂, β ω 0 i s₁ = β ω 0 i s₂)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k)
    (hz_L2 : ∀ k,
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec K, (uniformSigns K s : ℝ) *
          ∑ i : Fin m, (z ω k i s) ^ 2) ≤ C_z * E k)
    (hβ_L2 : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      ∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec K, (uniformSigns K s : ℝ) *
        ∑ i : Fin m, (β ω j i s) ^ 2 ≤ C_β * (u j) ^ 4 * E j)
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (specs : ∀ ω j, ReplayStepSpec K m (d ω j))
    (T_op : ∀ ω j, Fin m → HermitianMat (d ω j) ℂ)
    (hcausal : ∀ ω (j' : ℕ), j' < g * rotStep r γ → ∀ (a : Fin K),
      j' + 1 ≤ (stepOf a).val → ∀ t s,
        (specs ω j').stateAt t (flipSign a s) = (specs ω j').stateAt t s)
    (hdrift_mean : ∀ ω (j' : ℕ) (hj : j' < g * rotStep r γ) (i : Fin m) (s : SignVec K),
      (specs ω j').stepAvg (fun t =>
        (((specs ω j').stateAt t s).m * (T_op ω j' i).mat).trace.re) =
        f ω ⟨j' + 1, by omega⟩ i s)
    (hdrift_sq : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg (fun t =>
        ∑ i : Fin m, ∑ s : SignVec K, (uniformSigns K s : ℝ) *
          (((specs ω j').stateAt t s).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) ≤
        C_T * E ⟨j' + 1, by omega⟩)
    (hopt : ∀ (j' : ℕ) (hj : j' < g * rotStep r γ),
      let p := rotp r g γ
      let n : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
        ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
          coeff ω a * signCoord a s
      let y : Ω → Fin (g * rotStep r γ + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
        b i + f ω k i s + β ω k i s + n ω k i s + z ω k i s
      (∀ ω, ∃ σ₀ H₀ α, specs ω j' =
        ReplayStepSpec.field σ₀ H₀ (32 * (ξ ⟨j' + 1, by omega⟩) ^ 2 / γ)
          (fun i s => pathPred p (fun k i' => y ω k i' s) ⟨j' + 1, by omega⟩ i)
          (T_op ω j') α) ∨
      ((∀ ω, (specs ω j').isHolevo) ∧
        ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg
          (fun t => WUP.InfoGain.holevoInfo (uniformSigns K) ((specs ω j').stateAt t)) ≤
          C_hol * (ξ ⟨j' + 1, by omega⟩) ^ 2 * E ⟨j' + 1, by omega⟩)) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let p_unif := uniformSigns K
    let n : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i s =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin K => stepOf a = k ∧ coordOf a = i),
        coeff ω a * signCoord a s
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec K, (p_unif s : ℝ) *
      frobSq (driftMatrix p (fun k i => f ω k i s) ⟨T, Nat.lt_succ_self T⟩)
    let C_corr : ℝ := |∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec K, (p_unif s : ℝ) *
      ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (fun k i' => f ω k i' s) ⟨T, Nat.lt_succ_self T⟩ q i *
          ∑ k : Fin (T + 1), p k q * n ω k i s|
    C_corr ≤ feedbackNoiseConst C_coeff C_z C_β C_su C_T C_hol * γ *
      Real.sqrt ((A + γ ^ 2 * D) * D / Λ) := by
  intro s T p p_unif n D A C_corr
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (rotStep_bounds hr1 hγ0 hγ1).1
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let nRow := rowNoise (r := r) (g := g) (γ := γ) stepOf coordOf coeff
  let y : Ω → Fin (T + 1) → Fin m → SignVec K → ℝ := fun ω k i sv =>
    b i + f ω k i sv + β ω k i sv + n ω k i sv + z ω k i sv
  let R_gain : ℕ → ℝ := fun j' =>
    ∑ q ∈ Finset.univ.filter (fun q : Fin (g + 1) => j' < (rowLast r g γ q).val),
      ∑ i : Fin m, avgGain pub specs j' (fun ω => nRow ω q i)
  let G_gain : ℕ → ℝ := fun j' => ∑ a : Fin K, avgGain pub specs j' (fun _ => signCoord a)
  let C1 : ℝ := max (18 * C_coeff ^ 2 * C_T) (C_coeff * C_hol / 32)
  let CR : ℝ := C1 + C_z / 512 + C_β * C_su ^ 2 / 512 + C_T / 512
  -- Step 2: `eq:block-length` combining Option (i) and Option (ii)
  have hblock : ∀ (j' : ℕ) (hj : j' < T),
      Λ * R_gain j' ≤ C1 * γ ^ 2 * E ⟨j' + 1, Nat.succ_lt_succ hj⟩ +
        (1 / 6) * ∑ i : Fin m, avgGain pub specs j' (fun ω sv => pathPred p (fun k i' => y ω k i' sv) ⟨j' + 1, Nat.succ_lt_succ hj⟩ i) := by
    intro j' hj
    let jFin : Fin (T + 1) := ⟨j' + 1, Nat.succ_lt_succ hj⟩
    have hξj_pos : 0 < ξ jFin := hξ_pos jFin
    have hR := fb_step1_row_le_G hg hgr hγ0 hγ1 hΛ_pos hB pub stepOf coordOf coeff u ξ
      hu_pos hξ_pos hξ_le_u hξ_mono hξ_step C_coeff hCcoeff hcoeff_sq specs j' hj
    let cHat : Ω → Fin m → SignVec K → ℝ := fun ω i sv => pathPred p (fun k i' => y ω k i' sv) jFin i
    rcases hopt j' hj with hfield | ⟨hholevo, hhol_bound⟩
    · -- Option (i)
      have hLHS : (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * G_gain j' =
          ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) j' (fun tp =>
            (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
              ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
                replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))) := by
        dsimp only [G_gain, avgGain]
        calc (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
              ∑ a : Fin K, ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a))
            = ∑ a : Fin K, ∑ ω : Ω, (pub ω : ℝ) * (((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2)) *
                prefixAvg (specs ω) j' (fun tp => (specs ω j').stepAvg (fun t =>
                  replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
              change _ = (pub ω : ℝ) * (((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2)) *
                prefixAvg (specs ω) (j' + 1) (fun tp =>
                  replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (signCoord a)))
              ring
          _ = ∑ ω : Ω, (pub ω : ℝ) * ∑ a : Fin K, (((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2)) *
                prefixAvg (specs ω) j' (fun tp => (specs ω j').stepAvg (fun t =>
                  replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
          _ = _ := by
              refine Finset.sum_congr rfl fun ω _ => congrArg ((pub ω : ℝ) * ·) ?_
              rw [prefixAvg_smul (specs ω) j' ((C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2))
                  (fun tp => ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
                    replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))),
                prefixAvg_finsetSum (specs ω) j' Finset.univ
                  (fun a tp => (specs ω j').stepAvg (fun t =>
                    replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a)))
                  (fun a _ => continuous_stepAvg_param (specs ω j') _
                    (continuous_replayGain_prefixState p_unif (specs ω) j' (signCoord a))),
                Finset.mul_sum]
      have hmono : ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) j' (fun tp =>
            (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) *
              ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
                replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))) ≤
          ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) j' (fun tp =>
            18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) +
            (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (prefixAvg_mono (specs ω) j' _ _
            (continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
              continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _)))
            (continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
              continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _))))
            fun tp => by
              obtain ⟨σ₀, H₀, α, hsp⟩ := hfield ω
              exact stepAvg_field_young_bound p_unif (prefixState (specs ω) j' tp) (specs ω j')
                σ₀ H₀ (cHat ω) (T_op ω j') α hCcoeff hγ0 hξj_pos hsp) (prob_nonneg pub ω)
      have hRHS : ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) j' (fun tp =>
            18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) +
            (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i))) =
          18 * C_coeff ^ 2 * γ ^ 2 * (∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re)) +
          (1 / 6) * ∑ i : Fin m, avgGain pub specs j' (fun ω => cHat ω i) := by
        have hω : ∀ ω : Ω,
            prefixAvg (specs ω) j' (fun tp =>
              18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
                ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                  (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) +
              (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
                replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i))) =
            18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
                ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                  (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re) +
            (1 / 6) * ∑ i : Fin m, prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i)) := fun ω => by
          rw [prefixAvg_add (specs ω) j'
              (fun _ => 18 * C_coeff ^ 2 * γ ^ 2 * (specs ω j').stepAvg (fun t =>
                ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                  (((specs ω j').stateAt t sv).m * ((T_op ω j' i).mat * (T_op ω j' i).mat)).trace.re))
              (fun tp => (1 / 6) * ∑ i : Fin m, (specs ω j').stepAvg (fun t =>
                replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
              continuous_const
              (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
                continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _))),
            prefixAvg_const, prefixAvg_smul,
            prefixAvg_finsetSum (specs ω) j' Finset.univ
              (fun i tp => (specs ω j').stepAvg (fun t =>
                replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (cHat ω i)))
              (fun i _ => continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _))]
          rfl
        simp_rw [hω, mul_add, Finset.sum_add_distrib]; congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
        · dsimp only [avgGain]
          calc ∑ ω : Ω, (pub ω : ℝ) * ((1 / 6) * ∑ i : Fin m, prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i)))
              = ∑ ω : Ω, ∑ i : Fin m, (1 / 6) * ((pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i))) := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin m, ∑ ω : Ω, (1 / 6) * ((pub ω : ℝ) * prefixAvg (specs ω) (j' + 1) (fun tp =>
                replayGain p_unif (prefixState (specs ω) j' tp.1) ((specs ω j').stateAt tp.2) (cHat ω i))) := Finset.sum_comm
            _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hLHS] at hR; rw [hRHS] at hmono
      have hsq := mul_le_mul_of_nonneg_left (hdrift_sq j' hj) (by positivity : 0 ≤ 18 * C_coeff ^ 2 * γ ^ 2)
      have hC1 : 18 * C_coeff ^ 2 * C_T ≤ C1 := le_max_left _ _
      have hE_ge0 : 0 ≤ γ ^ 2 * E jFin := mul_nonneg (sq_nonneg _) (hE_nn jFin)
      nlinarith
    · -- Option (ii)
      have hG_le_hol : G_gain j' ≤ (3 / Real.pi) * ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg
          (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)) := by
        have hLHS : G_gain j' = ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) j' (fun tp =>
            ∑ a : Fin K, (specs ω j').stepAvg (fun t =>
              replayGain p_unif (prefixState (specs ω) j' tp) ((specs ω j').stateAt t) (signCoord a))) := by
          dsimp only [G_gain, avgGain]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, prefixAvg_finsetSum (specs ω) j' Finset.univ _
            (fun a _ => continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _))]
          rfl
        rw [hLHS, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ => ?_
        have hm := prefixAvg_mono (specs ω) j' _ (fun _ => (3 / Real.pi) * (specs ω j').stepAvg
            (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)))
          (continuous_finsetSum Finset.univ fun a _ =>
            continuous_stepAvg_param (specs ω j') _ (continuous_replayGain_prefixState p_unif (specs ω) j' _))
          continuous_const (fun tp => stepAvg_holevo_gain_bound p_unif (prefixState (specs ω) j' tp) (specs ω j') (hholevo ω))
        rw [prefixAvg_const] at hm
        have := mul_le_mul_of_nonneg_left hm (prob_nonneg pub ω); linarith
      have h3pi : 3 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      have hhol_nn : 0 ≤ ∑ ω : Ω, (pub ω : ℝ) * (specs ω j').stepAvg
          (fun t => WUP.InfoGain.holevoInfo p_unif ((specs ω j').stateAt t)) := by
        have h1 : 0 ≤ G_gain j' := Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs j' _
        have hpos : 0 < 3 / Real.pi := div_pos (by norm_num) Real.pi_pos
        nlinarith
      have hG_le : G_gain j' ≤ C_hol * (ξ jFin) ^ 2 * E jFin :=
        hG_le_hol.trans ((mul_le_mul_of_nonneg_right h3pi hhol_nn).trans (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2))
      have hsimp : (C_coeff / 32) * (γ ^ 2 / (ξ jFin) ^ 2) * (C_hol * (ξ jFin) ^ 2 * E jFin) =
          (C_coeff * C_hol / 32) * γ ^ 2 * E jFin := by field_simp [hξj_pos.ne']
      rw [hsimp] at hmul
      have hC1 : C_coeff * C_hol / 32 ≤ C1 := le_max_right _ _
      have hΓ_nn : 0 ≤ ∑ i : Fin m, avgGain pub specs j' (fun ω => cHat ω i) :=
        Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs j' _
      have hE_ge0 : 0 ≤ γ ^ 2 * E jFin := mul_nonneg (sq_nonneg _) (hE_nn jFin)
      nlinarith
  -- Step 6: Combine Steps 2–5 to get `∑_{j' < T} R_gain j' ≤ (2 * CR / Λ) * γ² * D`
  have hsum_dVec := fb_step4_dVec_sum hg hgr hγ0 hγ1 hΛ hB pub u u_star C_su hu_pos hu_le hsu hCsu
    β z W E C_z C_β hE0 hW_nn hE_nn hCz hCβ hz_L2 hβ_L2 specs
  have hsum_F' := fb_step5_F'_sum hg hgr hγ0 hγ1 pub f W E C_T hW_nn hE_nn hCT specs T_op hdrift_mean hdrift_sq
  have hsum_R_bound : ∑ j' ∈ Finset.range T, R_gain j' ≤ (2 * CR / Λ) * γ ^ 2 * D := by
    have hper : ∀ j' : Fin T,
        (Λ / 2) * R_gain j'.val ≤
          C1 * γ ^ 2 * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ +
          (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j'.val + 1),
            vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j'.val (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0) +
          (1 / 2) * ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j'.val (fun ω sv =>
            ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'.val), p k q * f ω k i sv) := by
      intro j'
      have h1 := hblock j'.val j'.isLt
      have h2 := fb_step3_cHat_decomp hg hgr hγ0 hγ1 pub stepOf coordOf coeff b f β z hf0_const hβ0_const specs hcausal j'.val j'.isLt
      have hR_nn : 0 ≤ R_gain j'.val := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs j'.val _
      dsimp only [y, n] at h1
      dsimp only [signNoise, rowNoise] at h2
      change Λ * R_gain j'.val ≤ _ at h1
      change _ ≤ 3 * R_gain j'.val + 3 * (2 * (s : ℝ)) * _ + 3 * _ at h2
      have hhalf : (Λ / 2) * R_gain j'.val ≤ (Λ - 1 / 2) * R_gain j'.val :=
        mul_le_mul_of_nonneg_right (by linarith) hR_nn
      linarith
    have hsum_all := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) => hper j'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
    have hsum_F_pull : ∑ j' : Fin T, (1 / 2 : ℝ) * ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j'.val (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'.val), p k q * f ω k i sv) =
        (1 / 2 : ℝ) * ∑ j' ∈ Finset.range T, ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j' (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv) := by
      rw [← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j' => ∑ q : Fin (g + 1), ∑ i : Fin m, avgGain pub specs j' (fun ω sv =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val ∧ k.val ≤ j'), p k q * f ω k i sv))]
    rw [hsum_F_pull, Fin.sum_univ_eq_sum_range R_gain,
      Fin.sum_univ_eq_sum_range (fun j' => (s : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => k.val < j' + 1),
        vecNormSq (p k) * ∑ i : Fin m, avgGain pub specs j' (fun ω sv => z ω k i sv + if 0 < k.val then β ω k i sv else 0))] at hsum_all
    have hsum_E : ∑ j' : Fin T, C1 * γ ^ 2 * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ≤ C1 * γ ^ 2 * D := by
      rw [← Finset.mul_sum]
      have hsum_pos : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
        Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
          (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [hsum_pos]
      have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)
    have hcomb : (Λ / 2) * ∑ j' ∈ Finset.range T, R_gain j' ≤ CR * γ ^ 2 * D := by
      dsimp only [CR]; linarith [hsum_all, hsum_E, hsum_dVec, hsum_F']
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / Λ)
    have hL : (2 / Λ) * ((Λ / 2) * ∑ j' ∈ Finset.range T, R_gain j') = ∑ j' ∈ Finset.range T, R_gain j' := by
      field_simp [hΛ_pos.ne']
    have hR : (2 / Λ) * (CR * γ ^ 2 * D) = (2 * CR / Λ) * γ ^ 2 * D := by ring
    linarith
  -- Step 8: Sum `fb_step7_pair_qi` over `(q, i)` via discrete Cauchy–Schwarz
  let Bqi : Fin (g + 1) × Fin m → ℝ := fun qi =>
    ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
      ((driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ qi.1 qi.2) ^ 2 +
        ∑ j' : Fin (rowLast r g γ qi.1).val, (p ⟨j'.val + 1, by omega⟩ qi.1) ^ 2 *
          (specs ω j'.val).stepAvg (fun t =>
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val qi.2).mat * (T_op ω j'.val qi.2).mat)).trace.re))
  let Cqi : Fin (g + 1) × Fin m → ℝ := fun qi =>
    ∑ j' ∈ Finset.range (rowLast r g γ qi.1).val, avgGain pub specs j' (fun ω => nRow ω qi.1 qi.2)
  have hBqi_nn : ∀ qi, 0 ≤ Bqi qi := fun qi =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
      (Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j' _ => mul_nonneg (sq_nonneg _)
          (stepAvg_nonneg (specs ω j'.val) _ (continuous_stateAt_trace (specs ω j'.val) sv _) fun t =>
            trace_mstate_mul_sq_nonneg ((specs ω j'.val).stateAt t sv) (T_op ω j'.val qi.2).mat (T_op ω j'.val qi.2).H))))
  have hCqi_nn : ∀ qi, 0 ≤ Cqi qi := fun qi => Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs _ _
  have hC_eq : C_corr = |∑ q : Fin (g + 1), ∑ i : Fin m,
      ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
        driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv| := by
    dsimp only [C_corr]; congr 1
    have hinner : ∀ ω sv q i, ∑ k : Fin (T + 1), p k q * n ω k i sv = nRow ω q i sv := fun ω sv q i => by
      dsimp only [nRow, rowNoise, signNoise]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; rw [hk, zero_mul]
    simp_rw [hinner]
    have h1 : ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ∑ q : Fin (g + 1), ∑ i : Fin m,
            driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv =
        ∑ ω : Ω, ∑ q : Fin (g + 1), ∑ i : Fin m, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i * nRow ω q i sv := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun sv _ => by ring
    rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have hC_sq : C_corr ^ 2 ≤ (4 * Real.exp 8) * (∑ qi : Fin (g + 1) × Fin m, Bqi qi) *
      (∑ qi : Fin (g + 1) × Fin m, Cqi qi) := by
    have htri : C_corr ≤ ∑ qi : Fin (g + 1) × Fin m,
        |∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ qi.1 qi.2 * nRow ω qi.1 qi.2 sv| := by
      rw [hC_eq, ← Fintype.sum_prod_type']; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_le : C_corr ≤ Real.sqrt (4 * Real.exp 8) *
        ∑ qi : Fin (g + 1) × Fin m, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi) := by
      refine htri.trans ((Finset.sum_le_sum fun qi _ => ?_).trans (le_of_eq (Finset.mul_sum _ _ _).symm))
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hBqi_nn qi), ← Real.sqrt_mul (by positivity)]
      have h := fb_step7_pair_qi hg hgr hγ0 hγ1 pub stepOf coordOf coeff f hf0_const specs T_op hdrift_mean qi.1 qi.2
      have heq : 4 * Real.exp 8 * (Bqi qi * Cqi qi) = 4 * Real.exp 8 * Bqi qi * Cqi qi := by ring
      rw [heq]; exact Real.sqrt_le_sqrt h
    have hsq1 : C_corr ^ 2 ≤ (Real.sqrt (4 * Real.exp 8) *
        ∑ qi : Fin (g + 1) × Fin m, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi)) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
      exact hsum_le
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun qi : Fin (g + 1) × Fin m => Real.sqrt (Bqi qi))
      (fun qi : Fin (g + 1) × Fin m => Real.sqrt (Cqi qi))
    simp_rw [Real.sq_sqrt (hBqi_nn _), Real.sq_sqrt (hCqi_nn _)] at hcs
    calc C_corr ^ 2 ≤ (4 * Real.exp 8) * (∑ qi, Real.sqrt (Bqi qi) * Real.sqrt (Cqi qi)) ^ 2 := hsq1
      _ ≤ (4 * Real.exp 8) * ((∑ qi, Bqi qi) * (∑ qi, Cqi qi)) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 * Real.exp 8) * (∑ qi, Bqi qi) * (∑ qi, Cqi qi) := by ring
  have hsum_Cqi : ∑ qi : Fin (g + 1) × Fin m, Cqi qi = ∑ j' ∈ Finset.range T, R_gain j' := by
    rw [Fintype.sum_prod_type]; dsimp only [Cqi, R_gain]
    have h1 : ∀ q : Fin (g + 1),
        ∑ i : Fin m, ∑ j' ∈ Finset.range (rowLast r g γ q).val, avgGain pub specs j' (fun ω => nRow ω q i) =
        ∑ j' ∈ Finset.range T, if j' < (rowLast r g γ q).val then ∑ i : Fin m, avgGain pub specs j' (fun ω => nRow ω q i) else 0 := by
      intro q; rw [Finset.sum_comm, ← Finset.sum_filter]; congr 1; ext j'
      have hle : (rowLast r g γ q).val ≤ T := Nat.lt_succ_iff.mp (rowLast r g γ q).isLt
      simp only [Finset.mem_range, Finset.mem_filter]; omega
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ => (Finset.sum_filter _ _).symm
  have hsum_Bqi : ∑ qi : Fin (g + 1) × Fin m, Bqi qi ≤ A + (C_T / 1024) * γ ^ 2 * D := by
    rw [Fintype.sum_prod_type]; dsimp only [Bqi]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hA_part : ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 = A := by
      dsimp only [A, frobSq]
      have h1 : ∀ q : Fin (g + 1), ∑ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 =
          ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ i : Fin m,
            (driftMatrix p (fun k i' => f ω k i' sv) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 := fun q => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun sv _ => (Finset.mul_sum _ _ _).symm
    have hL_part : ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            (specs ω j'.val).stepAvg (fun t =>
              (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) ≤
        (C_T / 1024) * γ ^ 2 * D := by
      have hq_rew : ∀ q : Fin (g + 1),
          ∑ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              (specs ω j'.val).stepAvg (fun t =>
                (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) =
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := by
        intro q
        have h1 : ∀ i : Fin m, ∑ ω : Ω, (pub ω : ℝ) * ∑ sv : SignVec K, (p_unif sv : ℝ) *
              ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
                (specs ω j'.val).stepAvg (fun t =>
                  (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) =
            ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
              ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := fun i => by
          have hω : ∀ ω : Ω, ∑ sv : SignVec K, (p_unif sv : ℝ) * ∑ j' : Fin (rowLast r g γ q).val,
                (p ⟨j'.val + 1, by omega⟩ q) ^ 2 * (specs ω j'.val).stepAvg (fun t =>
                  (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) =
              ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
                (specs ω j'.val).stepAvg (fun t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
                  (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) := fun ω => by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
            rw [stepAvg_finsetSum (specs ω j'.val) Finset.univ
              (fun sv t => (p_unif sv : ℝ) * (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re)
              (fun sv _ => continuous_const.mul (continuous_stateAt_trace (specs ω j'.val) sv _)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun sv _ => by rw [stepAvg_smul]; ring
          simp_rw [hω, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
          exact Finset.sum_congr rfl fun ω _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum]; congr 1
        exact (stepAvg_finsetSum (specs ω j'.val) Finset.univ
          (fun i t => ∑ sv : SignVec K, (p_unif sv : ℝ) *
            (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re)
          fun i _ => continuous_finsetSum Finset.univ fun sv _ =>
            continuous_const.mul (continuous_stateAt_trace (specs ω j'.val) sv _)).symm
      simp_rw [hq_rew]
      have hterm_q : ∀ q : Fin (g + 1),
          ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 *
            ∑ ω : Ω, (pub ω : ℝ) * (specs ω j'.val).stepAvg (fun t =>
              ∑ i : Fin m, ∑ sv : SignVec K, (p_unif sv : ℝ) *
                (((specs ω j'.val).stateAt t sv).m * ((T_op ω j'.val i).mat * (T_op ω j'.val i).mat)).trace.re) ≤
          ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
        intro q
        have h1 : _ ≤ ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 * (C_T * E ⟨j'.val + 1, by omega⟩) :=
          Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left
            (hdrift_sq j'.val (by have := j'.isLt; have := (rowLast r g γ q).isLt; omega)) (sq_nonneg _)
        refine h1.trans ?_
        let gq : ℕ → ℝ := fun n => if h : n < T then (p ⟨n + 1, Nat.succ_lt_succ h⟩ q) ^ 2 * (C_T * E ⟨n + 1, Nat.succ_lt_succ h⟩) else 0
        have hL_eq : ∑ j' : Fin (rowLast r g γ q).val, (p ⟨j'.val + 1, by omega⟩ q) ^ 2 * (C_T * E ⟨j'.val + 1, by omega⟩) =
            ∑ n ∈ Finset.range (rowLast r g γ q).val, gq n := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hlt : j'.val < T := lt_of_lt_of_le j'.isLt (Nat.lt_succ_iff.mp (rowLast r g γ q).isLt)
          dsimp only [gq]; simp only [hlt, ↓reduceDIte]
        have hR_eq : ∑ n ∈ Finset.range T, gq n =
            ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j' _ => by dsimp only [gq]; simp only [j'.isLt, ↓reduceDIte]
        rw [hL_eq, ← hR_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_succ_iff.mp (rowLast r g γ q).isLt))
          fun n hn _ => by
            dsimp only [gq]; simp only [Finset.mem_range.mp hn, ↓reduceDIte]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg hCT (hE_nn _))
      calc ∑ q : Fin (g + 1), _
          ≤ ∑ q : Fin (g + 1), ∑ j' : Fin T, (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ q) ^ 2 * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) :=
            Finset.sum_le_sum fun q _ => hterm_q q
        _ = ∑ j' : Fin T, vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ j' : Fin T, (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) :=
            Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_right (by
              have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_pos j'.val)).2.2.2.1
              have hnn : 0 ≤ vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))]) hnorm
              rw [Real.sq_sqrt hnn] at h1; linarith) (mul_nonneg hCT (hE_nn _))
        _ ≤ (C_T / 1024) * γ ^ 2 * D := by
            have hpull : ∑ j' : Fin T, (γ ^ 2 / 1024) * (C_T * E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) =
                (C_T / 1024) * γ ^ 2 * ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hpull]
            have hsum_pos : ∑ j' : Fin T, E ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j :=
              Finset.sum_bij (fun j' _ => (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (T + 1)))
                (fun j' _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos j'.val)
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩, Finset.mem_univ _,
                  Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
                (fun _ _ => rfl)
            rw [hsum_pos]
            exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [mul_nonneg hs_pos.le hW_nn]) (by positivity)
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_le_add (le_of_eq hA_part) hL_part
  -- Final square-root assembly
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
    (Finset.sum_nonneg fun sv _ => mul_nonneg (prob_nonneg p_unif sv)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hCR_nn : 0 ≤ CR := by
    have : 0 ≤ C1 := le_trans (by positivity) (le_max_left _ _); dsimp only [CR]; positivity
  have hB_max : A + (C_T / 1024) * γ ^ 2 * D ≤ max 1 (C_T / 1024) * (A + γ ^ 2 * D) := by
    calc A + (C_T / 1024) * γ ^ 2 * D
        ≤ max 1 (C_T / 1024) * A + max 1 (C_T / 1024) * (γ ^ 2 * D) := by
          refine add_le_add (le_mul_of_one_le_left hA_nn (le_max_left _ _)) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg γ) hD_nn)
      _ = max 1 (C_T / 1024) * (A + γ ^ 2 * D) := by ring
  have hC_sq_final : C_corr ^ 2 ≤
      (feedbackNoiseConst C_coeff C_z C_β C_su C_T C_hol * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ)) ^ 2 := by
    have hM_nn : 0 ≤ max 1 (C_T / 1024) := le_trans zero_le_one (le_max_left _ _)
    unfold feedbackNoiseConst; dsimp only
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [hsum_Cqi] at hC_sq
    have hsum_R_nn : 0 ≤ ∑ j' ∈ Finset.range T, R_gain j' :=
      Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => avgGain_nonneg pub specs j' _
    calc C_corr ^ 2
        ≤ (4 * Real.exp 8) * (∑ qi, Bqi qi) * (∑ j' ∈ Finset.range T, R_gain j') := hC_sq
      _ ≤ (4 * Real.exp 8) * (max 1 (C_T / 1024) * (A + γ ^ 2 * D)) * ((2 * CR / Λ) * γ ^ 2 * D) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_Bqi.trans hB_max) (by positivity)) hsum_R_nn).trans
            (mul_le_mul_of_nonneg_left hsum_R_bound (by positivity))
      _ = 8 * Real.exp 8 * max 1 (C_T / 1024) * CR * γ ^ 2 * ((A + γ ^ 2 * D) * D / Λ) := by
          field_simp [hΛ_pos.ne']; ring
  have h1 := Real.sqrt_le_sqrt hC_sq_final
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by unfold feedbackNoiseConst; positivity)] at h1

/-- **Martingale remainder bound (`sec_information.tex:63–71`)**:
    When `z_k` are martingale differences (pairwise orthogonal across `k ≠ k'`) obeying
    `B_k * E[‖z_k‖²] ≤ C_z E_k`, the inner product with `F_T` satisfies
    `|E[⟨F_T, ∑_k p_k ⊗ z_k⟩]| ≤ √(C_z / 1024) * γ * √(A D / B)`. -/
theorem feedback_martingale_remainder
    {r g m : ℕ} {γ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB_pos : 0 < B)
    {Ω : Type} [Fintype Ω] (P : ProbDistribution Ω)
    (f z : Ω → Fin (g * rotStep r γ + 1) → Fin m → ℝ)
    (W : ℝ) (E : Fin (g * rotStep r γ + 1) → ℝ) (C_z : ℝ)
    (hE0 : E 0 = W) (hW_nn : 0 ≤ W) (hE_nn : ∀ k, 0 ≤ E k) (hCz : 0 ≤ C_z)
    (hz_orth : ∀ k₁ k₂ : Fin (g * rotStep r γ + 1), k₁ ≠ k₂ → ∀ i : Fin m,
      probExpect P (fun ω => z ω k₁ i * z ω k₂ i) = 0)
    (hz_L2 : ∀ k : Fin (g * rotStep r γ + 1),
      ((if k.val = 0 then rotStep r γ * B else B : ℕ) : ℝ) *
        probExpect P (fun ω => ∑ i : Fin m, (z ω k i) ^ 2) ≤ C_z * E k) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let D : ℝ := (s : ℝ) * W + ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), E j
    let A : ℝ := probExpect P (fun ω => frobSq (driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩))
    |probExpect P (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
        driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i)| ≤
      Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ)) := by
  intro s T p D A
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  let lhs := probExpect P (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
    driftMatrix p (f ω) ⟨T, Nat.lt_succ_self T⟩ q i * ∑ k : Fin (T + 1), p k q * z ω k i)
  let Bz := probExpect P (fun ω => ∑ q : Fin (g + 1), ∑ i : Fin m,
    (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2)
  have hcs : lhs ^ 2 ≤ A * Bz := by
    have hlhs_eq : lhs = ∑ x : Ω × Fin (g + 1) × Fin m,
        (Real.sqrt (P x.1 : ℝ) * driftMatrix p (f x.1) ⟨T, Nat.lt_succ_self T⟩ x.2.1 x.2.2) *
        (Real.sqrt (P x.1 : ℝ) * ∑ k : Fin (T + 1), p k x.2.1 * z x.1 k x.2.2) := by
      dsimp only [lhs, probExpect]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (P ω : ℝ) * Real.sqrt (P ω : ℝ) = (P ω : ℝ) := Real.mul_self_sqrt (prob_nonneg P ω)
      calc (P ω : ℝ) * _ = (Real.sqrt (P ω : ℝ) * Real.sqrt (P ω : ℝ)) * _ := by rw [hsq]
        _ = _ := by ring
    have hA_eq : A = ∑ x : Ω × Fin (g + 1) × Fin m,
        (Real.sqrt (P x.1 : ℝ) * driftMatrix p (f x.1) ⟨T, Nat.lt_succ_self T⟩ x.2.1 x.2.2) ^ 2 := by
      dsimp only [A, probExpect, frobSq]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg P ω)]
    have hBz_eq : Bz = ∑ x : Ω × Fin (g + 1) × Fin m,
        (Real.sqrt (P x.1 : ℝ) * ∑ k : Fin (T + 1), p k x.2.1 * z x.1 k x.2.2) ^ 2 := by
      dsimp only [Bz, probExpect]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg P ω)]
    rw [hlhs_eq, hA_eq, hBz_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hBz_orth : Bz = ∑ k : Fin (T + 1), vecNormSq (p k) * probExpect P (fun ω => ∑ i : Fin m, (z ω k i) ^ 2) := by
    dsimp only [Bz, probExpect]
    have hexp : ∀ ω q i, (∑ k : Fin (T + 1), p k q * z ω k i) ^ 2 =
        ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * (z ω k₁ i * z ω k₂ i) := fun ω q i => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ => by ring
    simp_rw [hexp]
    have hswap : ∑ ω : Ω, (P ω : ℝ) * ∑ q : Fin (g + 1), ∑ i : Fin m,
          ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * (z ω k₁ i * z ω k₂ i) =
        ∑ q : Fin (g + 1), ∑ i : Fin m, ∑ k₁ : Fin (T + 1), ∑ k₂ : Fin (T + 1),
          p k₁ q * p k₂ q * probExpect P (fun ω => z ω k₁ i * z ω k₂ i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
      unfold probExpect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hswap]
    have hdiag : ∀ q i k₁,
        ∑ k₂ : Fin (T + 1), p k₁ q * p k₂ q * probExpect P (fun ω => z ω k₁ i * z ω k₂ i) =
          (p k₁ q) ^ 2 * probExpect P (fun ω => (z ω k₁ i) ^ 2) := fun q i k₁ => by
      rw [Finset.sum_eq_single k₁]
      · congr 1
        · ring
        · unfold probExpect; exact Finset.sum_congr rfl fun ω _ => by ring
      · intro k₂ _ hne; rw [hz_orth k₁ k₂ hne.symm i, mul_zero]
      · simp
    simp_rw [hdiag]; rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m, ∑ q : Fin (g + 1), ∑ k₁ : Fin (T + 1), (p k₁ q) ^ 2 * probExpect P (fun ω => (z ω k₁ i) ^ 2) =
        ∑ k₁ : Fin (T + 1), vecNormSq (p k₁) * probExpect P (fun ω => (z ω k₁ i) ^ 2) := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k₁ _ => (Finset.sum_mul _ _ _).symm
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.mul_sum]; congr 1; unfold probExpect; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  have hBz_le : Bz ≤ (C_z / 1024) * γ ^ 2 * D / (B : ℝ) := by
    rw [hBz_orth]
    have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
        insert 0 (Finset.univ.filter fun k : Fin (T + 1) => 0 < k.val) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos k.val
    have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val) := by simp
    rw [hsplit, Finset.sum_insert hnot0]
    have h0 : vecNormSq (p 0) * probExpect P (fun ω => ∑ i : Fin m, (z ω 0 i) ^ 2) ≤
        (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by
      rw [rotp_zero_normSq]; have hz0 := hz_L2 0; simp only [Fin.val_zero, ↓reduceIte, hE0] at hz0
      have hdiv0 : probExpect P (fun ω => ∑ i : Fin m, (z ω 0 i) ^ 2) ≤ C_z * W / ((s : ℝ) * (B : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hs_pos hB_r)]
        have hcast : ((s * B : ℕ) : ℝ) = (s : ℝ) * (B : ℝ) := by push_cast; rfl
        change ((s * B : ℕ) : ℝ) * _ ≤ _ at hz0
        rw [hcast] at hz0
        linarith
      have hs2 : 65536 * (r : ℝ) ^ 2 ≤ γ ^ 2 * (s : ℝ) ^ 2 := by
        have h1 : 256 * (r : ℝ) ≤ γ * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hs_ge hγ0.le
          have hmul : γ * (256 * ((r : ℝ) / γ)) = 256 * (r : ℝ) := by field_simp [hγ0.ne']
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      calc 16 * (r : ℝ) ^ 2 * _ ≤ 16 * (r : ℝ) ^ 2 * (C_z * W / ((s : ℝ) * (B : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv0 (by positivity)
        _ ≤ 16 * (γ ^ 2 * (s : ℝ) ^ 2 / 65536) * (C_z * W / ((s : ℝ) * (B : ℝ))) := by gcongr; linarith
        _ = (C_z / 4096) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by field_simp [hs_pos.ne', hB_r.ne']; ring
        _ ≤ (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) := by
            have : C_z / 4096 ≤ C_z / 1024 := by linarith
            gcongr
    have hpos : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val),
          vecNormSq (p k) * probExpect P (fun ω => ∑ i : Fin m, (z ω k i) ^ 2) ≤
        (C_z / 1024) * γ ^ 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
      have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 k hkpos).2.2.2.1
      have hpk_sq : vecNormSq (p k) ≤ γ ^ 2 / 1024 := by
        have hnn : 0 ≤ vecNormSq (p k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (p k))]) hnorm
        rw [Real.sq_sqrt hnn] at h1; linarith
      have hzk := hz_L2 k; simp only [hkpos.ne', ↓reduceIte] at hzk
      have hdivk : probExpect P (fun ω => ∑ i : Fin m, (z ω k i) ^ 2) ≤ C_z * E k / (B : ℝ) :=
        (le_div_iff₀ hB_r).mpr (by linarith)
      have hnn_E : 0 ≤ probExpect P (fun ω => ∑ i : Fin m, (z ω k i) ^ 2) :=
        probExpect_nonneg P fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc vecNormSq (p k) * _ ≤ (γ ^ 2 / 1024) * (C_z * E k / (B : ℝ)) :=
            (mul_le_mul_of_nonneg_right hpk_sq hnn_E).trans (mul_le_mul_of_nonneg_left hdivk (by positivity))
        _ = (C_z / 1024) * γ ^ 2 * E k / (B : ℝ) := by ring
    dsimp only [D]
    have hadd : (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W) / (B : ℝ) +
        (C_z / 1024) * γ ^ 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) =
        (C_z / 1024) * γ ^ 2 * ((s : ℝ) * W + ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) => 0 < k.val), E k) / (B : ℝ) := by ring
    linarith
  have hA_nn : 0 ≤ A := probExpect_nonneg P fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg hs_pos.le hW_nn) (Finset.sum_nonneg fun k _ => hE_nn k)
  have hsq : lhs ^ 2 ≤ (Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc lhs ^ 2 ≤ A * ((C_z / 1024) * γ ^ 2 * D / (B : ℝ)) := hcs.trans (mul_le_mul_of_nonneg_left hBz_le hA_nn)
      _ = C_z / 1024 * γ ^ 2 * (A * D / (B : ℝ)) := by ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1

/-- **Row-noise bound (`eq:row-noise`, `sec_information.tex:128, 271–272`)**:
    Combining `lem_feedback_noise` and `feedback_martingale_remainder` gives
    `N ≤ ((2 C_fb + √(C_z / 1024)) / √Λ) * (A + γ² D)`, hence `N ≤ δ₀ (A + γ² D)`
    whenever `Λ ≥ max 1 (((2 C_fb + √(C_z / 1024)) / δ₀)²)`. -/
theorem feedback_row_noise_bound
    {A D γ Λ C_fb C_z : ℝ} {B : ℕ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hΛ : 1 ≤ Λ)
    (hB : Λ ≤ (B : ℝ)) (hCfb : 0 ≤ C_fb) (_hCz : 0 ≤ C_z)
    {C_corr Rem N_val : ℝ}
    (hN_le : N_val ≤ 2 * C_corr + 2 * Rem)
    (hC_le : C_corr ≤ C_fb * γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ))
    (hR_le : Rem ≤ Real.sqrt (C_z / 1024) * γ * Real.sqrt (A * D / (B : ℝ))) :
    N_val ≤ ((2 * C_fb + Real.sqrt (C_z / 1024)) / Real.sqrt Λ) * (A + γ ^ 2 * D) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hAM1 : γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ) ≤ (A + γ ^ 2 * D) / Real.sqrt Λ := by
    have hsq : (γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ)) ^ 2 ≤ ((A + γ ^ 2 * D) / Real.sqrt Λ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hΛ_pos.le]
      have h1 : γ ^ 2 * ((A + γ ^ 2 * D) * D) ≤ (A + γ ^ 2 * D) ^ 2 := by
        have hrew : γ ^ 2 * ((A + γ ^ 2 * D) * D) = (A + γ ^ 2 * D) * (γ ^ 2 * D) := by ring
        have hsqA : (A + γ ^ 2 * D) ^ 2 = (A + γ ^ 2 * D) * (A + γ ^ 2 * D) := by ring
        rw [hrew, hsqA]
        exact mul_le_mul_of_nonneg_left (show γ ^ 2 * D ≤ A + γ ^ 2 * D by linarith) (by positivity)
      have hdiv := div_le_div_of_nonneg_right h1 hΛ_pos.le
      calc γ ^ 2 * ((A + γ ^ 2 * D) * D / Λ) = (γ ^ 2 * ((A + γ ^ 2 * D) * D)) / Λ := by ring
        _ ≤ (A + γ ^ 2 * D) ^ 2 / Λ := hdiv
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  have hAM2 : 2 * γ * Real.sqrt (A * D / (B : ℝ)) ≤ (A + γ ^ 2 * D) / Real.sqrt Λ := by
    have hsq : (2 * γ * Real.sqrt (A * D / (B : ℝ))) ^ 2 ≤ ((A + γ ^ 2 * D) / Real.sqrt Λ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hΛ_pos.le]
      have hB_le : A * D / (B : ℝ) ≤ A * D / Λ := div_le_div_of_nonneg_left (mul_nonneg hA hD) hΛ_pos hB
      have h1 : 4 * γ ^ 2 * (A * D) ≤ (A + γ ^ 2 * D) ^ 2 := by
        nlinarith [sq_nonneg (A - γ ^ 2 * D)]
      calc 2 ^ 2 * γ ^ 2 * (A * D / (B : ℝ))
          ≤ 2 ^ 2 * γ ^ 2 * (A * D / Λ) := mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = (4 * γ ^ 2 * (A * D)) / Λ := by ring
        _ ≤ (A + γ ^ 2 * D) ^ 2 / Λ := div_le_div_of_nonneg_right h1 hΛ_pos.le
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  calc N_val ≤ 2 * C_corr + 2 * Rem := hN_le
    _ ≤ (2 * C_fb) * (γ * Real.sqrt ((A + γ ^ 2 * D) * D / Λ)) +
        Real.sqrt (C_z / 1024) * (2 * γ * Real.sqrt (A * D / (B : ℝ))) := by linarith
    _ ≤ (2 * C_fb) * ((A + γ ^ 2 * D) / Real.sqrt Λ) +
        Real.sqrt (C_z / 1024) * ((A + γ ^ 2 * D) / Real.sqrt Λ) := by gcongr
    _ = ((2 * C_fb + Real.sqrt (C_z / 1024)) / Real.sqrt Λ) * (A + γ ^ 2 * D) := by ring

end FeedbackNoise

end WUP.FeedbackInfo
