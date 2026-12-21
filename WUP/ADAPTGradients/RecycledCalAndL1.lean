import WUP.ADAPTGradients.RecycledCalController

/-!
# Continuous-Evolution Corollary L.1 & Regression Test R6 (`WUP.ADAPTGradients.RecycledCalAndL1`)

Completes **Items 09 + 10** and **Regression Tests R5 + R6** on top of:
- `WUP.ADAPTGradients.RecycledCalCore` (1-qubit recycled Griffiths–Niu QPE, single allowed-oracle
  program `GradOracleStep`, `RecycledTwoStageProtocol`, **R5** `regression_R5_pair_width_cap`, and
  Item 09 acceptance checks);
- `WUP.ADAPTGradients.RecycledCalTrig` (100% computable `RAMComp` Machin `π`, Taylor `sin`, and
  `ramApproxCalibRatio` — NO exact real `sin`!);
- `WUP.ADAPTGradients.RecycledCalController` (100% computable `GradFiniteInput`, exact early-exit
  and stopping checks including ties, linear-time `ramFoldedMedian`, `ramLeastOddAmp`,
  `ramComputeClampedScaleAndY`, `ramClipAndTiedOutput`, zero-table `ramDyadicTimeGridSample`,
  `independent_grid_copies_eq_iidSupply`, and `shared_vs_independent_suffix_bell_separation`).

This headline module delivers:
1. **Section 1 (Continuous-Evolution Grid, Precision & Shared Error/Work Helpers):**
   - Dyadic time-grid exponent `contGridBits inp`, output rounding precision `contOutPrec inp`,
     continuous suffix family `contGridSuffix H₀ T m_grid`, exact signed continuous-evolution
     derivative target `contTiedTarget` (`contTiedTarget_hasDerivAt` via `grad_continuous_tied_deriv`),
     Riemann-grid bias bound `cont_tied_grid_bias_le` (`≤ ε / 8` via `continuous_suffix_grid_bias_le`),
     early-exit/early-stop bound `cont_tied_abs_le_of_Delta` (`≤ β T Δ`), Stage 2 combined
     continuous-derivative error bound `recycled_stage2_continuous_err_le` (`≤ 13/32 ε < ε`), and
     clean all-branch polynomial `S_base` bounds.
2. **Section 2 (Headline Theorem 1 — Pauli Pair-Query Branch `cor_adapt_uccsd_pairs_recycled_continuous`):**
   - ONE state-independent `RecycledTwoStageProtocol` backed by `pauliTomoCompiledFullWitness sk`
     (`transcriptOracleCalls = 0`), driven by the executable `RAMComp` controller and zero-table
     `ramDyadicTimeGridSample`, achieving **joint** peak live width `≤ 2 * (n + 1) + a_H` across
     BOTH Stage 1 AND Stage 2, full `actualOracleCalls` (including Stage 1 initial prep +
     reflections + Stage 2 `V_s†`) inside the joint accuracy event, `runStage1` schedule agreement,
     all-branch polynomial `actualWork`, and exact signed continuous-evolution `HasDerivAt` target.
3. **Section 3 (Headline Theorem 2 — General Fresh & Retained Branches `cor_adapt_uccsd_general_recycled_continuous`):**
   - State-independent `RecycledTwoStageProtocol`s for BOTH fresh-batch (with joint Stage 1 +
     Stage 2 live-qubit bound) AND retained-batch branches, using the same 1-qubit recycled
     Stage 1, computable `RAMComp` controller (NO exact real `sin`), zero-table dyadic time grid
     sampler, all-branch polynomial `actualWork`, explicit Stage 1 + Stage 2 preparation/suffix
     query count (including Stage 1 initial prep + `V_s†`), and exact signed continuous-evolution
     `HasDerivAt` target.
4. **Section 4 (Concrete Regression Test R6 & Item 10 Acceptance Checks):**
   - `regression_R6_sampler_arithmetic_and_zero_table_fix`: exact R6 failure arithmetic
     (`base = 10, W_cap = 44, pmin = 146, budget = 736, 7 * 146 = 1022 > 736, 146 > 44`) and
     zero-table `ramDyadicTimeGridSample 1` passing with ZERO enlarged caps (`totalOps = 1 ≤ 736`).
   - `regression_R6_sqrt2_sub_one_tied_third_two_point_near_zero`: exact `GradFiniteInput 2 1 16`
     at `λ = T = β = 1, ε = 1/2, κ = 1/16, δ = 1/4`, tied row `[1/3, 2/3]` (`1/3` proved
     non-dyadic), folded phase `1/8`, `A = 4`, `k = 3`, exact `calibRatio 3 (1/8) = √2 - 1`
     approximated within `1/256 = τ/64` by computable `ramComputeClampedScaleAndY` (`y = 2`,
     `0` RAM ops), exact tie at `1/16`, `ramClipAndTiedOutput` rounding error `≤ 1/16 = ε/8`,
     two-point time grid (`m_grid = 1`, grid bias `≤ 1/16 = ε/8`), and concrete nearly zero
     residual (`Δ_H = 1/100` on 1-qubit `H = Z` state).
-/

namespace WUP.ADAPTGradients

noncomputable section

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Continuous-Evolution Grid, Precision & Shared Error/Work Helpers -/

section ContinuousHelpers

/-- Number of dyadic time-grid bits `m_grid` for continuous evolution (`N_grid = 2 ^ m_grid`),
    giving Riemann-grid bias `≤ ε / 8` whenever `‖H₀‖ ≤ inp.kappa` and `Δ_H ≤ inp.lam`. -/
def contGridBits {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (max 1 (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps)))

/-- Dyadic output-rounding precision `s_out` for `ramClipAndTiedOutput`, giving post-processing
    rounding error `≤ ε / 8`. -/
def contOutPrec {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (max 2 (Nat.ceil (8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps)))

/-- Uniform dyadic time-grid suffixes `V_i = exp(-i (T - i T / 2^m_grid) H₀)` for `i : Fin (2^m_grid)`. -/
def contGridSuffix {n : ℕ} (H₀ : HermitianMat (QubitVec n) ℂ) (T : ℝ) (m_grid : ℕ) :
    Fin (2 ^ m_grid) → Matrix (QubitVec n) (QubitVec n) ℂ :=
  fun i => unitaryEvol H₀ (T - (i.val : ℝ) * (T / ((2 ^ m_grid : ℕ) : ℝ)))

lemma contGridSuffix_unitary {n : ℕ} (H₀ : HermitianMat (QubitVec n) ℂ) (T : ℝ) (m_grid : ℕ)
    (i : Fin (2 ^ m_grid)) :
    contGridSuffix H₀ T m_grid i ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
  unitaryEvol_unitary H₀ _

/-- Exact signed continuous-evolution tied derivative `∑_j β_{b,j} ∫_0^T g(V_s Q_j V_s†) ds`. -/
def contTiedTarget {n M B_tied : ℕ}
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (T : ℝ) (ρ₀ : MState (QubitVec n)) : Fin B_tied → ℝ :=
  fun b => ∑ j : Fin M, β_mat b j *
    ∫ s in (0 : ℝ)..T, gradDir H ρ₀ (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j))

/-- Uniform `2^m_grid`-point Riemann-grid approximation to `contTiedTarget`. -/
def contGridTiedTarget {n M B_tied : ℕ}
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (T : ℝ) (m_grid : ℕ) (ρ₀ : MState (QubitVec n)) :
    Fin B_tied → ℝ :=
  fun b => ∑ j : Fin M, β_mat b j *
    (T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
      (fun i => gradDir H ρ₀ (unitaryConjHerm (contGridSuffix H₀ T m_grid i) (Q j))))

/-- Exact derivative identity linking `contTiedTarget` to `HasDerivAt` of the continuous-evolution
    energy `θ ↦ Tr(U(θ) |0⟩⟨0| U(θ)† H)` at `θ = 0` (`grad_continuous_tied_deriv`). -/
theorem contTiedTarget_hasDerivAt {n M B_tied : ℕ}
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (T : ℝ)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (b : Fin B_tied) :
    let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, β_mat b j • Q j
    let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
    let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) T * U_ref
    let hU : ∀ θ, U θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
      Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) T) hU_ref
    let U_evol := unitaryEvol H₀ T * U_ref
    let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ T) hU_ref
    HasDerivAt
      (fun θ : ℝ => (unitaryConjState (U θ) (hU θ) (MState.pure (zeroQubitKet n))).exp_val H)
      (contTiedTarget H H₀ Q β_mat T (MState.pure (unitaryMulKet U_evol hU_evol (zeroQubitKet n))) b)
      0 := by
  intro Q_tied K U hU U_evol hU_evol
  have h0 := grad_continuous_tied_deriv H H₀ Q (β_mat b) T U_ref hU_ref (MState.pure (zeroQubitKet n))
  have hK0 : K 0 = H₀ := by simp [K]
  have hU0 : U 0 = U_evol := by dsimp only [U, U_evol]; rw [hK0]
  have hρ_eq : unitaryConjState (U 0) (hU 0) (MState.pure (zeroQubitKet n)) =
      MState.pure (unitaryMulKet U_evol hU_evol (zeroQubitKet n)) := by
    rw [unitaryConjState_pure]
    congr 1; apply Ket.ext; intro x; simp [unitaryMulKet, hU0]
  refine h0.congr_deriv ?_
  unfold contTiedTarget
  rw [hρ_eq]

/-- Continuous Riemann-grid bias bound: `|contTiedTarget - contGridTiedTarget| ≤ inp.eps / 8`. -/
theorem cont_tied_grid_bias_le {n M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (ψ : Ket (QubitVec n))
    (hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam)
    (b : Fin B_tied) :
    |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b -
      contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b| ≤
      inp.eps / 8 := by
  let m_grid := contGridBits inp
  let N := 2 ^ m_grid
  have hN : 0 < N := Nat.two_pow_pos m_grid
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge : 16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps ≤ (N : ℝ) := by
    have hpow : max 1 (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps)) ≤ N :=
      Nat.le_pow_clog (by norm_num) _
    have h1 : (Nat.ceil (16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hpow
    exact (Nat.le_ceil _).trans h1
  unfold contTiedTarget contGridTiedTarget
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin M,
      |inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| ≤
      |inp.betaMat b j| * (2 * inp.T ^ 2 * inp.lam * inp.kappa / (N : ℝ)) := by
    intro j
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hgb := continuous_suffix_grid_bias_le H H₀ (Q j) (hQ j) ψ hV.T_pos hN
    refine hgb.trans ?_
    refine div_le_div_of_nonneg_right ?_ hNR.le
    have hΔ0 := vecNorm_nonneg ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
    have hT2 : 0 ≤ 2 * inp.T ^ 2 := by have := hV.T_pos; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le hT2) hH₀ (norm_nonneg _)
      (mul_nonneg hT2 hV.lam_pos.le)
  calc |∑ j : Fin M, (inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))))|
      ≤ ∑ j : Fin M, |inp.betaMat b j *
          (∫ s in (0 : ℝ)..inp.T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (inp.T - s)) (Q j))) -
        inp.betaMat b j *
          (inp.T * probExpect (finUniformDist N hN)
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |inp.betaMat b j| * (2 * inp.T ^ 2 * inp.lam * inp.kappa / (N : ℝ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin M, |inp.betaMat b j|) * (2 * inp.T ^ 2 * inp.lam * inp.kappa / (N : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ inp.beta * (2 * inp.T ^ 2 * inp.lam * inp.kappa / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (hV.beta_row b)
          (by have := hV.T_pos; have := hV.lam_pos; have := hV.kappa_pos; positivity)
    _ ≤ inp.eps / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hNR (by norm_num : (0 : ℝ) < 8)]
        have hmul := (div_le_iff₀ hV.eps_pos).mp hN_ge
        linarith

/-- Early-exit / early-stop continuous-derivative bound: `|contTiedTarget ... b| ≤ β T Δ`. -/
theorem cont_tied_abs_le_of_Delta {n M B_tied : ℕ}
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (β_mat : Fin B_tied → Fin M → ℝ) {β T : ℝ} (hT : 0 < T)
    (hβ_row : ∀ b, ∑ j : Fin M, |β_mat b j| ≤ β)
    (ψ : Ket (QubitVec n)) (b : Fin B_tied) :
    let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
    |contTiedTarget H H₀ Q β_mat T (MState.pure ψ) b| ≤ β * T * Δ := by
  intro Δ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  unfold contTiedTarget
  have hint_le : ∀ j : Fin M,
      |∫ s in (0 : ℝ)..T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j))| ≤ T * Δ := by
    intro j
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (C := Δ)
      (f := fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j)))
      (fun s _ => by
        rw [Real.norm_eq_abs]
        exact gradDir_abs_le_Delta_of_norm_le_one H ψ _
          ((unitaryConjHerm_norm_le _ (unitaryEvol_unitary H₀ (T - s)) (Q j)).trans (hQ j)))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbd
    linarith
  calc |∑ j : Fin M, β_mat b j *
          ∫ s in (0 : ℝ)..T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j))|
      ≤ ∑ j : Fin M, |β_mat b j *
          ∫ s in (0 : ℝ)..T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (Q j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_mat b j| * (T * Δ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hint_le j) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_mat b j|) * (T * Δ) := (Finset.sum_mul _ _ _).symm
    _ ≤ β * (T * Δ) := mul_le_mul_of_nonneg_right (hβ_row b) (mul_nonneg hT.le hΔ0)
    _ = β * T * Δ := by ring

/-- Stage 1 early-stop continuous-derivative bound: on the good calibration event with
    `A * t̂ ≤ 1 / 4`, returning `0` incurs error `≤ inp.eps / 2 < inp.eps` against `contTiedTarget`. -/
lemma recycled_early_stop_continuous_err_le {n M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (ψ : Ket (QubitVec n))
    (hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam)
    {t_hat : ℝ}
    (hstop : inp.A * t_hat ≤ 1 / 4)
    (hgood : |t_hat - Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi| ≤
      1 / (1024 * inp.A))
    (b : Fin B_tied) :
    |(0 : ℝ) - contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps := by
  let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hA_pos := hV.A_pos
  have hτ_pos := hV.tau_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have ht_le : t ≤ 257 / (1024 * inp.A) := by
    have hsub : -(1 / (1024 * inp.A)) ≤ t_hat - t := (abs_le.mp hgood).1
    have hth : t_hat ≤ 1 / (4 * inp.A) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * inp.A)]; linarith
    have hfrac : 1 / (4 * inp.A) + 1 / (1024 * inp.A) = 257 / (1024 * inp.A) := by
      field_simp [hA_pos.ne']; ring
    linarith
  have hΔ_div_le : Δ / inp.lam ≤ 1 / inp.A := by
    have hsin_eq : Real.sin (Real.pi * t) = Δ / inp.lam := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ hpi.ne', Real.sin_arcsin]
      · exact (div_nonneg hΔ0 hV.lam_pos.le).trans' (by norm_num)
      · exact (div_le_one hV.lam_pos).mpr hΔ_le
    have ht0 : 0 ≤ t := div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg hΔ0 hV.lam_pos.le)) hpi.le
    have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le (mul_nonneg hpi.le ht0)
    have hpi_le : Real.pi * t ≤ 4 * (257 / (1024 * inp.A)) := by
      calc Real.pi * t ≤ Real.pi * (257 / (1024 * inp.A)) := mul_le_mul_of_nonneg_left ht_le hpi.le
        _ ≤ 4 * (257 / (1024 * inp.A)) := mul_le_mul_of_nonneg_right hpi4.le (by positivity)
    have h1 : Real.pi * t ≤ 1 / inp.A := by
      have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : Real.pi * t ≤ 3.15 * (257 / (1024 * inp.A)) :=
        (mul_le_mul_of_nonneg_left ht_le hpi.le).trans
          (mul_le_mul_of_nonneg_right hpi315.le (by positivity))
      have h3 : 3.15 * (257 / (1024 * inp.A)) ≤ 1 / inp.A := by
        rw [show 3.15 * (257 / (1024 * inp.A)) = (3.15 * 257 / 1024) / inp.A by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hA_pos.le
      exact h2.trans h3
    linarith
  have hΔ_le_τ : Δ ≤ inp.tau := by
    have h1 := (div_le_iff₀ hV.lam_pos).mp hΔ_div_le
    have h2 : 1 / inp.A * inp.lam = inp.tau := by
      unfold GradFiniteInput.A; field_simp [hV.lam_pos.ne', hτ_pos.ne']
    linarith
  rw [zero_sub, abs_neg]
  have habs := cont_tied_abs_le_of_Delta H H₀ Q hQ inp.betaMat hV.T_pos hV.beta_row ψ b
  calc |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b|
      ≤ inp.beta * inp.T * Δ := habs
    _ ≤ inp.beta * inp.T * inp.tau :=
        mul_le_mul_of_nonneg_left hΔ_le_τ (mul_nonneg hV.beta_pos.le hV.T_pos.le)
    _ = inp.eps / 2 := by
        unfold GradFiniteInput.tau; field_simp [hV.beta_pos.ne', hV.T_pos.ne']
    _ ≤ inp.eps := by linarith [hV.eps_pos]

/-- **Stage 2 Continuous-Evolution Error Composition (`recycled_stage2_continuous_err_le`):**
    Combines ALL four error sources against the exact signed continuous derivative `contTiedTarget`:
    1. `ramClipAndTiedOutput` rounding (`≤ ε / 8`),
    2. Tomography estimation (`≤ 1 / (4 * y)`) + clipping + computable `ramComputeClampedScaleAndY`
       rational scale error (`≤ τ / 16`) (`≤ 5 / 32 * ε`),
    3. Riemann time-grid bias (`≤ ε / 8`, `cont_tied_grid_bias_le`),
    4. Zero-table dyadic grid sampler error (`= 0`) → total `≤ (13 / 32) * ε ≤ ε`! -/
theorem recycled_stage2_continuous_err_le {n M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA : 1 < inp.A)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (ψ : Ket (QubitVec n))
    (hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam)
    (m_bits : ℕ) (hm : 8192 * inp.A ≤ (2 : ℝ) ^ m_bits)
    (d_med : BitWord (m_bits + 1)) (hd_le : (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2)
    (hbig : 1 / 4 < inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits))
    (hgood : |(wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits -
        Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi| ≤
      1 / (1024 * inp.A))
    (negFlag : Bool) (raw exact_mu : Fin M → ℝ)
    (hmu_le1 : ∀ j, |exact_mu j| ≤ 1)
    (hmean : ∀ j,
      inp.T * probExpect (finUniformDist (2 ^ contGridBits inp) (Nat.two_pow_pos (contGridBits inp)))
        (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T (contGridBits inp) i) (Q j))) =
      inp.T * (inp.lam * calibRatio (2 * wordToNat (ramLeastOddAmp m_bits d_med).val + 1)
        (Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi)) *
        exact_mu j)
    (hraw : ∀ j,
      |(if negFlag then -raw j else raw j) - exact_mu j| ≤
        1 / (4 * (wordToNat (ramComputeClampedScaleAndY inp m_bits d_med
          (2 * wordToNat (ramLeastOddAmp m_bits d_med).val + 1) (calibTrigPrec m_bits)).val.2 : ℝ)))
    (b : Fin B_tied) :
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let S_trig := calibTrigPrec m_bits
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let f_clamped := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.1
    let s_out := contOutPrec inp
    let outWord := (ramClipAndTiedOutput W_f s_out inp f_clamped negFlag
      (fun j => encodeRawForClip s_out (raw j))).val b
    |(intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) -
      contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps := by
  intro r k S_trig W_f f_clamped s_out outWord
  let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  let y := wordToNat (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.2
  let η : ℝ := 1 / (4 * (y : ℝ))
  let f_tilde := ratWordToReal f_clamped
  let f_true := inp.lam * calibRatio k t
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hall := ramComputeClampedScaleAndY_all_branches inp hV hA m_bits d_med k S_trig
  have hgood_sc := ramComputeClampedScaleAndY_good_err inp hV hA m_bits hm d_med hd_le hbig hΔ0 hΔ_le hgood
  have hfd : 0 < wordToNat f_clamped.den := hall.1
  have hf_lo : inp.tau / 4 ≤ f_tilde := hall.2.2.2.1.1
  have hf_hi : f_tilde ≤ 2 * inp.lam := hall.2.2.2.1.2
  have hf0 : 0 ≤ f_tilde := le_trans (by have := hV.tau_pos; positivity) hf_lo
  have hy_ceil : y = Nat.ceil (f_tilde / inp.tau) := hall.2.2.2.2.1
  have hy_ge1 : 1 ≤ y := hall.2.2.2.2.2.1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hf_err : |f_tilde - f_true| ≤ inp.tau / 16 := hgood_sc.1
  -- 1. Rounding error of `ramClipAndTiedOutput`: `≤ ε / 8`.
  let clippedSum : ℝ := ∑ j : Fin M, inp.betaMat b j *
    (inp.T * f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)))
  have herr_round : |(intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) - clippedSum| ≤ inp.eps / 8 := by
    have h1 := ramClipAndTiedOutput_err_le W_f s_out inp hV f_clamped hfd hf0 hf_hi negFlag raw b
    refine h1.trans ?_
    have hpow : max 2 (Nat.ceil (8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps)) ≤ 2 ^ s_out :=
      Nat.le_pow_clog (by norm_num) _
    have h2s_ge : 8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps ≤ (2 : ℝ) ^ s_out := by
      have hc : (Nat.ceil (8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps) : ℝ) ≤ (2 : ℝ) ^ s_out := by
        exact_mod_cast (le_max_right 2 _).trans hpow
      exact (Nat.le_ceil _).trans hc
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s_out) (by norm_num : (0 : ℝ) < 8)]
    have hmul := (div_le_iff₀ hV.eps_pos).mp h2s_ge
    linarith
  -- 2. Estimation + scale error against `contGridTiedTarget`: `≤ (5 / 32) * ε`.
  have herr_est : |clippedSum - contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b| ≤
      (5 / 32 : ℝ) * inp.eps := by
    have hgrid_eq : contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b =
        ∑ j : Fin M, inp.betaMat b j * (inp.T * f_true * exact_mu j) := by
      unfold contGridTiedTarget
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmean j]
    rw [hgrid_eq]
    have hdiff : clippedSum - ∑ j : Fin M, inp.betaMat b j * (inp.T * f_true * exact_mu j) =
        ∑ j : Fin M, inp.betaMat b j * (inp.T *
          (f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - f_true * exact_mu j)) := by
      dsimp only [clippedSum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    have hft_η : f_tilde * η ≤ inp.tau / 4 := by
      dsimp only [η]
      have hceil : f_tilde / inp.tau ≤ (y : ℝ) := by rw [hy_ceil]; exact Nat.le_ceil _
      have hf_le_y : f_tilde ≤ (y : ℝ) * inp.tau := (div_le_iff₀ hV.tau_pos).mp hceil
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hcoord : ∀ j : Fin M,
        |f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - f_true * exact_mu j| ≤
          (5 / 16 : ℝ) * inp.tau := fun j => by
      have hclip_err : |max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - exact_mu j| ≤ η :=
        (abs_clip_sub_le (hmu_le1 j)).trans (hraw j)
      have hsp : f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - f_true * exact_mu j =
          f_tilde * (max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - exact_mu j) +
            (f_tilde - f_true) * exact_mu j := by ring
      rw [hsp]
      calc |f_tilde * (max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - exact_mu j) +
              (f_tilde - f_true) * exact_mu j|
          ≤ |f_tilde * (max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - exact_mu j)| +
            |(f_tilde - f_true) * exact_mu j| := abs_add_le _ _
        _ = f_tilde * |max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - exact_mu j| +
            |f_tilde - f_true| * |exact_mu j| := by rw [abs_mul, abs_mul, abs_of_nonneg hf0]
        _ ≤ f_tilde * η + (inp.tau / 16) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hclip_err hf0)
              (mul_le_mul hf_err (hmu_le1 j) (abs_nonneg _) (by have := hV.tau_pos; positivity))
        _ ≤ inp.tau / 4 + inp.tau / 16 := by linarith only [hft_η]
        _ = (5 / 16 : ℝ) * inp.tau := by ring
    calc |∑ j : Fin M, inp.betaMat b j * (inp.T *
            (f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - f_true * exact_mu j))|
        ≤ ∑ j : Fin M, |inp.betaMat b j * (inp.T *
            (f_tilde * max (-1 : ℝ) (min 1 (if negFlag then -raw j else raw j)) - f_true * exact_mu j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |inp.betaMat b j| * (inp.T * ((5 / 16 : ℝ) * inp.tau)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hV.T_pos]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord j) hV.T_pos.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |inp.betaMat b j|) * (inp.T * ((5 / 16 : ℝ) * inp.tau)) := (Finset.sum_mul _ _ _).symm
      _ ≤ inp.beta * (inp.T * ((5 / 16 : ℝ) * inp.tau)) :=
          mul_le_mul_of_nonneg_right (hV.beta_row b) (by have := hV.T_pos; have := hV.tau_pos; positivity)
      _ = (5 / 32 : ℝ) * inp.eps := by
          unfold GradFiniteInput.tau
          field_simp [hV.beta_pos.ne', hV.T_pos.ne']; ring
  -- 3. Riemann grid bias: `≤ ε / 8`.
  have herr_grid := cont_tied_grid_bias_le inp hV H H₀ hH₀ Q hQ ψ hΔ_le b
  have htri : (intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) -
        contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b =
      ((intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) - clippedSum) +
      (clippedSum - contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b) -
      (contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b -
        contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b) := by ring
  rw [htri]
  have h1 := abs_sub_le ((intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) - clippedSum +
      (clippedSum - contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b))
    0 (contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b -
      contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b)
  have h2 := abs_add_le ((intWordToInt outWord : ℝ) / (2 : ℝ) ^ (2 * s_out) - clippedSum)
    (clippedSum - contGridTiedTarget H H₀ Q inp.betaMat inp.T (contGridBits inp) (MState.pure ψ) b)
  rw [sub_zero, zero_sub, abs_neg] at h1
  linarith [hV.eps_pos]

/-! ### Elementary `S_base` Parameter & Controller Work Bounds (All Branches!) -/

private lemma unitary_opNorm_le_one {d : Type} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = vecNormSq (U *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hR : ‖v‖ ^ 2 = vecNormSq v.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hL, hR, vecNormSq_unitary_mulVec hU]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ≤ ‖v‖ := by
    nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U v), norm_nonneg v]
  exact hle

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le

private lemma real_le_two_pow_ceil (x : ℝ) : x ≤ (2 : ℝ) ^ (Nat.ceil x) := by
  refine (Nat.le_ceil x).trans ?_
  exact_mod_cast nat_le_two_pow (Nat.ceil x)

private lemma clog_max_ceil_le_of_le_pow {a : ℕ} {u : ℝ} {K : ℕ}
    (ha : a ≤ 2 ^ K) (hu : u ≤ (2 : ℝ) ^ K) :
    Nat.clog 2 (max a (Nat.ceil u)) ≤ K := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  refine max_le ha (Nat.ceil_le.mpr ?_)
  exact_mod_cast hu

private lemma clog_nat_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact nat_le_two_pow k

/-- Unified parameter & Stage 1 bounds in terms of `S_base` (`4 ≤ S_base`). -/
private lemma recycled_sbase_param_bounds {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hw_S : (w_in : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base)
    (h1βL_S : 1 + inp.beta * inp.L ≤ S_base)
    (hδ_S : paperLog (1 / inp.delta) ≤ S_base) :
    let m_grid := contGridBits inp
    let s_out := contOutPrec inp
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * inp.A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / inp.delta))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta)))
    (m_grid : ℝ) ≤ 5 * S_base ∧
    (s_out : ℝ) ≤ 5 * S_base ∧
    (m_bits : ℝ) ≤ 5 * S_base ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base ∧
    (p_qft : ℝ) ≤ 6 * S_base ∧
    (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
  intro m_grid s_out m_bits k_med p_qft
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hS_pow : S_base ≤ (2 : ℝ) ^ (Nat.ceil S_base) := real_le_two_pow_ceil S_base
  have hSc_le : (Nat.ceil S_base : ℝ) ≤ S_base + 1 := (Nat.ceil_lt_add_one hS0).le
  have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith
  have h1δ_pow : 1 / inp.delta ≤ (2 : ℝ) ^ (Nat.ceil S_base) := by
    have hpos : (0 : ℝ) < 1 / inp.delta := by have := hV.delta_pos; positivity
    have h1 : 1 / inp.delta = (2 : ℝ) ^ (Real.logb 2 (1 / inp.delta)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    have h2 : (2 : ℝ) ^ (Real.logb 2 (1 / inp.delta)) ≤ (2 : ℝ) ^ (Nat.ceil S_base : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((logb_two_le_paperLog (1 / inp.delta)).trans (hδ_S.trans (Nat.le_ceil S_base)))
    rw [Real.rpow_natCast] at h2
    exact h1.le.trans h2
  -- 1. `contGridBits inp ≤ 5 * S_base`
  have hmg : (m_grid : ℝ) ≤ 5 * S_base := by
    have hval : 16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps ≤
        (2 : ℝ) ^ (4 + Nat.ceil S_base + 2 * w_in) := by
      have heq : 16 * inp.beta * inp.T ^ 2 * inp.lam * inp.kappa / inp.eps =
          8 * inp.A * inp.T * inp.kappa := by
        rw [hV.A_eq]; unfold GradFiniteInput.L; field_simp [hV.eps_pos.ne']; ring
      rw [heq]
      calc 8 * inp.A * inp.T * inp.kappa
          ≤ 8 * (2 * S_base) * (2 : ℝ) ^ w_in * (2 : ℝ) ^ w_in := by
            have hT := hV.T_lt_pow.le
            have hκ := hV.kappa_lt_pow.le
            have := hV.A_pos.le; have := hV.T_pos.le; have := hV.kappa_pos.le
            gcongr
        _ = (2 : ℝ) ^ 4 * S_base * (2 : ℝ) ^ (2 * w_in) := by
            rw [show (2 : ℝ) ^ (2 * w_in) = (2 : ℝ) ^ w_in * (2 : ℝ) ^ w_in by rw [two_mul, pow_add]]; ring
        _ ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (Nat.ceil S_base) * (2 : ℝ) ^ (2 * w_in) := by gcongr
        _ = (2 : ℝ) ^ (4 + Nat.ceil S_base + 2 * w_in) := by rw [pow_add, pow_add]
    have hcl : m_grid ≤ 4 + Nat.ceil S_base + 2 * w_in :=
      clog_max_ceil_le_of_le_pow (Nat.one_le_pow _ 2 (by norm_num)) hval
    have hclR : (m_grid : ℝ) ≤ 4 + (Nat.ceil S_base : ℝ) + 2 * (w_in : ℝ) := by exact_mod_cast hcl
    linarith
  -- 2. `contOutPrec inp ≤ 5 * S_base`
  have hsout : (s_out : ℝ) ≤ 5 * S_base := by
    have hval : 8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps ≤
        (2 : ℝ) ^ (6 + 2 * Nat.ceil S_base + w_in) := by
      have heq : 8 * (M : ℝ) * (2 * inp.beta * inp.T * inp.lam + 2) / inp.eps =
          8 * (M : ℝ) * (inp.A + 2 * inp.eps⁻¹) := by
        rw [hV.A_eq]; unfold GradFiniteInput.L; field_simp [hV.eps_pos.ne']
      rw [heq]
      have hA_pow : inp.A ≤ 2 * (2 : ℝ) ^ (Nat.ceil S_base) := by linarith
      have he_pow : 2 * inp.eps⁻¹ ≤ 4 * (2 : ℝ) ^ w_in := by
        have h1 := hV.inv_eps_lt_pow.le; rw [pow_succ'] at h1; linarith
      have hsum : inp.A + 2 * inp.eps⁻¹ ≤ 6 * (2 : ℝ) ^ (Nat.ceil S_base + w_in) := by
        have h1 : (2 : ℝ) ^ (Nat.ceil S_base) ≤ (2 : ℝ) ^ (Nat.ceil S_base + w_in) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ w_in ≤ (2 : ℝ) ^ (Nat.ceil S_base + w_in) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      calc 8 * (M : ℝ) * (inp.A + 2 * inp.eps⁻¹)
          ≤ 8 * (2 : ℝ) ^ (Nat.ceil S_base) * (6 * (2 : ℝ) ^ (Nat.ceil S_base + w_in)) := by
            have hMp : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil S_base) := hM_S.trans hS_pow
            have := hV.A_pos.le; have := hV.eps_pos.le
            gcongr
        _ = 48 * (2 : ℝ) ^ (2 * Nat.ceil S_base + w_in) := by
            rw [show 2 * Nat.ceil S_base + w_in = Nat.ceil S_base + (Nat.ceil S_base + w_in) by omega,
              pow_add]; ring
        _ ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (2 * Nat.ceil S_base + w_in) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (6 + 2 * Nat.ceil S_base + w_in) := by
            rw [← pow_add]; congr 1; omega
    have hcl : s_out ≤ 6 + 2 * Nat.ceil S_base + w_in :=
      clog_max_ceil_le_of_le_pow
        ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hval
    have hclR : (s_out : ℝ) ≤ 6 + 2 * (Nat.ceil S_base : ℝ) + (w_in : ℝ) := by exact_mod_cast hcl
    linarith
  -- 3. `m_bits ≤ 5 * S_base`
  have hmb : (m_bits : ℝ) ≤ 5 * S_base := by
    have hval : 8192 * inp.A ≤ (2 : ℝ) ^ (14 + Nat.ceil S_base) := by
      rw [pow_add]; norm_num; linarith
    have hcl : m_bits ≤ 14 + Nat.ceil S_base := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (m_bits : ℝ) ≤ 14 + (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    linarith
  -- 4. `2 * k_med + 1 ≤ 11 * S_base` (and sharper `≤ 4 * S_base` for `p_qft`)
  have hkmed_4 : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 4 * S_base := by
    have hval : 4 / inp.delta ≤ (2 : ℝ) ^ (2 + Nat.ceil S_base) := by
      rw [pow_add]; norm_num; rw [show 4 / inp.delta = 4 * (1 / inp.delta) by ring]; linarith
    have hcl : k_med ≤ 2 + Nat.ceil S_base := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (k_med : ℝ) ≤ 2 + (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    push_cast; linarith
  have hkmed : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := by linarith
  -- 5. `p_qft ≤ 6 * S_base`
  have hpq : (p_qft : ℝ) ≤ 6 * S_base := by
    have hval : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤
        (2 : ℝ) ^ (8 + 3 * Nat.ceil S_base) := by
      have hprod : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ 21 * S_base ^ 2 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have h1 := mul_le_mul hkmed_4 hmb (Nat.cast_nonneg _) (by positivity)
        nlinarith
      have hS2 : S_base ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.ceil S_base) := by
        rw [two_mul, pow_add, sq]; exact mul_le_mul hS_pow hS_pow hS0 (by positivity)
      calc 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta
          = 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) * (1 / inp.delta) := by ring
        _ ≤ 8 * (21 * (2 : ℝ) ^ (2 * Nat.ceil S_base)) * (2 : ℝ) ^ (Nat.ceil S_base) := by
            have := hV.delta_pos.le
            have h21 : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ 21 * (2 : ℝ) ^ (2 * Nat.ceil S_base) :=
              hprod.trans (by linarith)
            gcongr
        _ = 168 * (2 : ℝ) ^ (3 * Nat.ceil S_base) := by
            rw [show 3 * Nat.ceil S_base = 2 * Nat.ceil S_base + Nat.ceil S_base by omega, pow_add]; ring
        _ ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ (3 * Nat.ceil S_base) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (8 + 3 * Nat.ceil S_base) := by rw [pow_add]
    have hcl : p_qft ≤ 8 + 3 * Nat.ceil S_base := by
      dsimp only [p_qft]
      refine max_le (by omega) ?_
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact Nat.ceil_le.mpr (by exact_mod_cast hval)
    have hclR : (p_qft : ℝ) ≤ 8 + 3 * (Nat.ceil S_base : ℝ) := by exact_mod_cast hcl
    linarith
  -- 6. Stage 1 SK TV error `≤ δ / 8`
  have htv : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
    have hpow_le : (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) : ℝ) ≤ (2 : ℝ) ^ p_qft := by
      have h1 : Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) ≤ 2 ^ p_qft :=
        (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      exact_mod_cast h1
    have hge : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤ (2 : ℝ) ^ p_qft :=
      (Nat.le_ceil _).trans hpow_le
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    have hmul := (div_le_iff₀ hV.delta_pos).mp hge
    have hlt : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) ≤ (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith [hV.delta_pos]
  exact ⟨hmg, hsout, hmb, hkmed, hpq, htv⟩

/-- All-branch `totalOps` bound on Stage 1 + Stage 2 controller routines (`ramCheckEarlyA`,
    `ramFoldedMedian`, `ramCheckStage1Stop`, `ramLeastOddAmp`, `ramComputeClampedScaleAndY`,
    `ramClipAndTiedOutput`, and 1-qubit recycled SK synthesis + Stage 1 gates/oracles). -/
private lemma recycled_stage1_and_ctrl_work_le (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base) (hw_S : (w_in : ℝ) ≤ S_base)
    (hM_S : (M : ℝ) ≤ S_base)
    (h1βL_S : 1 + inp.beta * inp.L ≤ S_base) (hδ_S : paperLog (1 / inp.delta) ≤ S_base)
    {m_bits k_med p_qft : ℕ}
    (hm_eq : m_bits = Nat.clog 2 (Nat.ceil (8192 * inp.A)))
    (hk_eq : k_med = Nat.clog 2 (Nat.ceil (4 / inp.delta)))
    (hp_eq : p_qft = max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta)))) :
    let st1Gates := (2 * k_med + 1) * (m_bits * (2 + sk.gateCount 1 p_qft) + 12 * (2 ^ m_bits - 1) * (n + a_H + 1))
    let st1Oracles := (2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1))
    let st1BitOps := (ramCheckEarlyA inp).cost.totalOps + (2 * k_med + 1) * m_bits * sk.bitOps 1 p_qft
    ((st1Gates + st1Oracles + st1BitOps : ℕ) : ℝ) ≤
      30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
  intro st1Gates st1Oracles st1BitOps
  have hp1 : 1 ≤ p_qft := by rw [hp_eq]; exact le_max_left _ _
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hpar := recycled_sbase_param_bounds inp hV hS_ge4 hw_S hM_S h1βL_S hδ_S
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hm_eq ▸ hpar.2.2.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hk_eq ▸ hpar.2.2.2.1
  have hp_bd : (p_qft : ℝ) ≤ 6 * S_base := by rw [hp_eq, hk_eq, hm_eq]; exact hpar.2.2.2.2.1
  have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith
  have h2m_bd : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 32770 * S_base := by
    have hle : 2 ^ m_bits ≤ 2 * Nat.ceil (8192 * inp.A) := by
      rw [hm_eq]
      by_cases h1 : Nat.ceil (8192 * inp.A) = 1
      · rw [h1]; norm_num
      · have hpos : 1 ≤ Nat.ceil (8192 * inp.A) := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (by have := hV.A_pos; positivity)).ne'
        have hgt : 1 < Nat.ceil (8192 * inp.A) := by omega
        have hc_pos : 1 ≤ Nat.clog 2 (Nat.ceil (8192 * inp.A)) := Nat.clog_pos (by norm_num) hgt
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hgt
        rw [Nat.pred_eq_sub_one] at hlt
        have heq : 2 ^ Nat.clog 2 (Nat.ceil (8192 * inp.A)) =
            2 * 2 ^ (Nat.clog 2 (Nat.ceil (8192 * inp.A)) - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
    have hleR : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * inp.A) : ℝ) := by exact_mod_cast hle
    have hcl : (Nat.ceil (8192 * inp.A) : ℝ) ≤ 8192 * inp.A + 1 := (Nat.ceil_lt_add_one (by have := hV.A_pos; positivity)).le
    have hsub : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    linarith
  have hsk_g : (sk.gateCount 1 p_qft : ℝ) ≤ sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.gateCount_poly 1 p_qft hp1
    have h2 : ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [pow_one, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) sk.polyDeg
    have h3 : sk.constC * ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤
        sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 sk.constC_pos.le
    exact h1.trans h3
  have hsk_b : (sk.bitOps 1 p_qft : ℝ) ≤ sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.bitOps_poly 1 p_qft hp1
    have h2 : ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [pow_one, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) sk.polyDeg
    have h3 : sk.constC * ((2 ^ (1 : ℕ) : ℝ) ^ sk.polyDeg) * (p_qft : ℝ) ^ sk.polyDeg ≤
        sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 sk.constC_pos.le
    exact h1.trans h3
  have hpow_mono : ∀ d : ℕ, d ≤ sk.polyDeg + 3 →
      S_base ^ d ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := fun d hd => by
    have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have hSp : S_base ^ d ≤ S_base ^ (sk.polyDeg + 3) := pow_le_pow_right₀ hS1 hd
    nlinarith only [h12, hSp, pow_nonneg hS0 (sk.polyDeg + 3)]
  have hS_pow_sk2 : S_base ^ sk.polyDeg * S_base ^ 2 ≤ S_base ^ (sk.polyDeg + 3) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by omega)
  have hearly : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 14700 * S_base ^ 2 := by
    have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 300 * (earlyCheckWidth w_in : ℝ) ^ 2 := by
      exact_mod_cast ramCheckEarlyA_totalOps_le inp
    have hW : (earlyCheckWidth w_in : ℝ) ≤ 7 * S_base := by
      unfold earlyCheckWidth; push_cast; linarith
    have hsq : (earlyCheckWidth w_in : ℝ) ^ 2 ≤ (7 * S_base) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
    nlinarith only [h1, hsq]
  have horac : (st1Oracles : ℝ) ≤ 2200000 * S_base ^ 2 := by
    dsimp only [st1Oracles]
    rw [Nat.cast_mul]
    have hr : ((2 + 6 * (2 ^ m_bits - 1) : ℕ) : ℝ) = 2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [hr]
    have h1 : (2 : ℝ) + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 200000 * S_base := by linarith
    have h2 : ((2 * k_med + 1 : ℕ) : ℝ) * (2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ)) ≤
        (11 * S_base) * (200000 * S_base) := mul_le_mul hkmed_bd h1 (by positivity) (by positivity)
    linarith only [h2, show (11 * S_base) * (200000 * S_base) = 2200000 * S_base ^ 2 by ring]
  have hgates : (st1Gates : ℝ) ≤
      (9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    dsimp only [st1Gates]
    rw [Nat.cast_mul]
    have hr : ((m_bits * (2 + sk.gateCount 1 p_qft) + 12 * (2 ^ m_bits - 1) * (n + a_H + 1) : ℕ) : ℝ) =
        (m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ)) +
        12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [hr]
    have hna1 : ((n + a_H : ℕ) : ℝ) + 1 ≤ 2 * S_base := by linarith
    have ht1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) ≤
        (110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hkm : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ≤ 55 * S_base ^ 2 := by
        have h1 := mul_le_mul hkmed_bd hm_bd (Nat.cast_nonneg _) (by positivity)
        linarith only [h1, show 11 * S_base * (5 * S_base) = 55 * S_base ^ 2 by ring]
      have ha : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * 2 ≤
          110 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        have hS2 := hpow_mono 2 (by omega)
        linarith only [hkm, hS2]
      have hb : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.gateCount 1 p_qft : ℝ) ≤
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        have hmul := mul_le_mul hkm hsk_g (Nat.cast_nonneg _) (by positivity)
        have hrew : 55 * S_base ^ 2 * (sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
            55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * (S_base ^ sk.polyDeg * S_base ^ 2) := by ring
        rw [hrew] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_left hS_pow_sk2
          (mul_nonneg (mul_nonneg (by norm_num) sk.constC_pos.le) (by positivity)))
      have hrew_t1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) =
          ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * 2 +
          ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.gateCount 1 p_qft : ℝ) := by ring
      have hrew_r : (110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
          110 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by ring
      linarith only [ha, hb, hrew_t1, hrew_r]
    have ht2 : ((2 * k_med + 1 : ℕ) : ℝ) * (12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) ≤
        8700000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have h1 : 12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤
          12 * (32770 * S_base) * (2 * S_base) := by
        have h12 : 12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 12 * (32770 * S_base) := by linarith only [h2m_bd]
        exact mul_le_mul h12 hna1 (by positivity) (by positivity)
      have h2 := mul_le_mul hkmed_bd h1 (by positivity) (by positivity)
      have hS3 := hpow_mono 3 (by omega)
      have hS3_nn : 0 ≤ S_base ^ 3 := pow_nonneg hS0 3
      linarith only [h2, hS3, hS3_nn, show 11 * S_base * (12 * (32770 * S_base) * (2 * S_base)) = 8651280 * S_base ^ 3 by ring]
    have hbase_nn : 0 ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by positivity
    have heq1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ)) +
          12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) =
        ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) * (2 + (sk.gateCount 1 p_qft : ℝ))) +
        ((2 * k_med + 1 : ℕ) : ℝ) * (12 * ((2 ^ m_bits - 1 : ℕ) : ℝ) * (((n + a_H : ℕ) : ℝ) + 1)) := by ring
    have heq2 : (9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) -
        ((110 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
         8700000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) =
        299890 * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) := by ring
    rw [heq1]; linarith only [ht1, ht2, hbase_nn, heq2]
  have hbits : (st1BitOps : ℝ) ≤
      (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    dsimp only [st1BitOps]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hkm : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ≤ 55 * S_base ^ 2 := by
      have h1 := mul_le_mul hkmed_bd hm_bd (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, show 11 * S_base * (5 * S_base) = 55 * S_base ^ 2 by ring]
    have hb : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) * (sk.bitOps 1 p_qft : ℝ) ≤
        55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hmul := mul_le_mul hkm hsk_b (Nat.cast_nonneg _) (by positivity)
      have hrew : 55 * S_base ^ 2 * (sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
          55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * (S_base ^ sk.polyDeg * S_base ^ 2) := by ring
      rw [hrew] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hS_pow_sk2
        (mul_nonneg (mul_nonneg (by norm_num) sk.constC_pos.le) (by positivity)))
    have hS2 := hpow_mono 2 (by omega)
    have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤
        14700 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by linarith only [hearly, hS2]
    have hrew_r : (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        14700 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        55 * sk.constC * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by ring
    linarith only [h1, hb, hrew_r]
  have horac2 : (st1Oracles : ℝ) ≤ 2200000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    have hS2 := hpow_mono 2 (by omega); linarith only [horac, hS2]
  have hbase_nn : 0 ≤ (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by positivity
  have hsk_nn : 0 ≤ sk.constC * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) :=
    mul_nonneg sk.constC_pos.le hbase_nn
  have hdiff : 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) -
      ((9000000 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
       2200000 * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
       (14700 + 55 * sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) =
      18785300 * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) +
      29999890 * (sk.constC * ((12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3))) := by ring
  rw [Nat.cast_add, Nat.cast_add]
  linarith only [hgates, horac2, hbits, hbase_nn, hsk_nn, hdiff]

/-- Explicit data-independent upper bound on `(ramClipAndTiedOutput ...).cost.totalOps`
    (matching `ramClipAndTiedOutput_totalOps_le` verbatim). -/
def clipAndTiedMaxOps (M B_tied w_in W_f s_out : ℕ) : ℕ :=
  let Wc := scaleCoeffWidth w_in W_f
  let Wdot := Wc + s_out + 2
  M * (40 * (s_out + 3) + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
  B_tied * (M * (288 * Wdot ^ 2 + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
    32 * M * (Wdot + M + 1) ^ 2 + 4 * M * max 1 (Nat.clog 2 (max 2 M) + Wdot) +
    max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out))

/-- All-branch Stage 1/2 classical controller `totalOps` bound (`≤ 200,000,000 * S_base ^ 4`)
    covering BOTH early stop AND Stage 2 (including failing calibration records!). -/
private lemma recycled_branch_ctrl_ops_le {M B_tied w_in : ℕ}
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    {S_base : ℝ} (hS_ge4 : 4 ≤ S_base)
    (hw_S : (w_in : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base) (hBt_S : (B_tied : ℝ) ≤ S_base)
    (h1βL_S : 1 + inp.beta * inp.L ≤ S_base) (hδ_S : paperLog (1 / inp.delta) ≤ S_base)
    {m_bits k_med : ℕ}
    (hm_eq : m_bits = Nat.clog 2 (Nat.ceil (8192 * inp.A)))
    (hk_eq : k_med = Nat.clog 2 (Nat.ceil (4 / inp.delta)))
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :
    let d_med := (ramFoldedMedian m_bits k_med runs).val
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let S_trig := calibTrigPrec m_bits
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let s_out := contOutPrec inp
    (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℕ) : ℝ) ≤ 100000 * S_base ^ 3 ∧
    (1 / 4 < inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) →
      (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
        (ramLeastOddAmp m_bits d_med).cost.totalOps +
        (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
        clipAndTiedMaxOps M B_tied w_in W_f s_out : ℕ) : ℝ) ≤ 200000000 * S_base ^ 4) := by
  intro d_med r k S_trig W_f s_out
  have hS0 : 0 ≤ S_base := by linarith
  have hS1 : 1 ≤ S_base := by linarith
  have hpar := recycled_sbase_param_bounds inp hV hS_ge4 hw_S hM_S h1βL_S hδ_S
  have hsout_bd : (s_out : ℝ) ≤ 5 * S_base := hpar.2.1
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hm_eq ▸ hpar.2.2.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hk_eq ▸ hpar.2.2.2.1
  have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith
  -- Bound `ramFoldedMedian`
  have hmed_ops : ((ramFoldedMedian m_bits k_med runs).cost.totalOps : ℝ) ≤ 15000 * S_base ^ 3 := by
    have h0 : ((ramFoldedMedian m_bits k_med runs).cost.totalOps : ℝ) ≤
        ((2 * k_med + 1 : ℕ) : ℝ) * (16 * ((m_bits : ℝ) + 1) +
          ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ)) +
        ((m_bits : ℝ) + 1) * (((2 * k_med + 1 : ℕ) : ℝ) *
          (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
                4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) +
          18 * ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) + 1 : ℝ) + 1) := by
      have h := ramFoldedMedian_totalOps_le m_bits k_med runs
      exact_mod_cast h
    have hcl1 : (Nat.clog 2 (max 2 (2 * k_med + 1)) : ℝ) ≤ 12 * S_base := by
      have h1 : Nat.clog 2 (max 2 (2 * k_med + 1)) ≤ max 2 (2 * k_med + 1) := clog_nat_le_self _
      have h2 : ((max 2 (2 * k_med + 1) : ℕ) : ℝ) ≤ 12 * S_base := by
        rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by linarith)
      exact (by exact_mod_cast h1 : (Nat.clog 2 (max 2 (2 * k_med + 1)) : ℝ) ≤ _).trans h2
    have hcl2 : (Nat.clog 2 ((2 * k_med + 1) + 1) : ℝ) ≤ 12 * S_base := by
      have h1 : Nat.clog 2 ((2 * k_med + 1) + 1) ≤ (2 * k_med + 1) + 1 := clog_nat_le_self _
      have h2 : ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hmx1 : ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) ≤ 18 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have hmx2 : ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ) ≤ 13 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have hA1 : ((2 * k_med + 1 : ℕ) : ℝ) * (16 * ((m_bits : ℝ) + 1) +
        ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ)) ≤
        (11 * S_base) * (102 * S_base) :=
      mul_le_mul hkmed_bd (by linarith) (by positivity) (by positivity)
    have hB1 : ((2 * k_med + 1 : ℕ) : ℝ) *
        (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
              4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) ≤
        (11 * S_base) * (127 * S_base) :=
      mul_le_mul hkmed_bd (by linarith) (by positivity) (by positivity)
    have hB2 : ((m_bits : ℝ) + 1) * (((2 * k_med + 1 : ℕ) : ℝ) *
          (12 + 4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + (m_bits + 1)) : ℕ) : ℝ) +
                4 * ((max 1 (Nat.clog 2 (max 2 (2 * k_med + 1)) + 1) : ℕ) : ℝ)) +
          18 * ((Nat.clog 2 ((2 * k_med + 1) + 1) : ℕ) + 1 : ℝ) + 1) ≤
        (6 * S_base) * (1620 * S_base ^ 2) :=
      mul_le_mul (by linarith) (by nlinarith only [hB1, hcl2, hS_ge4]) (by positivity) (by positivity)
    nlinarith only [h0, hA1, hB2, hS_ge4]
  -- Bound `ramCheckStage1Stop`
  have hstop_ops : ((ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℝ) ≤ 57600 * S_base ^ 2 := by
    have h1 : ((ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℝ) ≤
        400 * (stage1StopWidth w_in m_bits : ℝ) ^ 2 := by exact_mod_cast ramCheckStage1Stop_totalOps_le inp m_bits d_med
    have hW : (stage1StopWidth w_in m_bits : ℝ) ≤ 12 * S_base := by
      unfold stage1StopWidth; push_cast; linarith
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
    nlinarith only [h1, hsq]
  refine ⟨by rw [Nat.cast_add]; nlinarith only [hmed_ops, hstop_ops, hS_ge4], fun hbig => ?_⟩
  -- Unconditional bound `k ≤ 6 * S_base` whenever `1 / 4 < A * t̂`!
  have hd_pos : 0 < wordToNat d_med := by
    by_contra h0; push Not at h0
    have h0' : wordToNat d_med = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div, mul_zero] at hbig; norm_num at hbig
  have hr_eq : r = Nat.ceil ((1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2) :=
    (ramLeastOddAmp_val m_bits d_med).2 hd_pos
  have hk_bd : (k : ℝ) ≤ 6 * S_base := by
    have ht_pos : (0 : ℝ) < (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits := by
      have : (0 : ℝ) < (wordToNat d_med : ℝ) := Nat.cast_pos.mpr hd_pos; positivity
    have hdiv_lt : 1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) < inp.A := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hr_le : (r : ℝ) ≤ (inp.A + 1) / 2 := by
      rw [hr_eq]
      by_cases h0 : (1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2 ≤ 0
      · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]; have := hV.A_pos; positivity
      · push Not at h0
        have hlt := Nat.ceil_lt_add_one h0.le; linarith
    have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
    linarith
  have hStrig_bd : (S_trig : ℝ) ≤ 16 * S_base := by
    dsimp only [S_trig, calibTrigPrec]; push_cast; linarith
  have hWcr_bd : (calibRatioWidth m_bits k S_trig : ℝ) ≤ 54 * S_base := by
    unfold calibRatioWidth
    have hcl : (Nat.clog 2 (k + 1) : ℝ) ≤ 7 * S_base := by
      have h1 : Nat.clog 2 (k + 1) ≤ k + 1 := clog_nat_le_self _
      have h2 : ((Nat.clog 2 (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have htW : (trigWordWidth S_trig S_trig : ℝ) ≤ 54 * S_base := by
      unfold trigWordWidth; push_cast; linarith
    have hsW : ((sinWordWidth S_trig S_trig + 2 : ℕ) : ℝ) ≤ 54 * S_base := by
      unfold sinWordWidth; push_cast; linarith
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le htW (max_le hsW (by push_cast; linarith))
  have hWfp_bd : (W_f : ℝ) ≤ 77 * S_base := by
    dsimp only [W_f, calibScaleWidthPred]; push_cast; linarith
  have hWy_bd : (calibYWidth w_in m_bits k S_trig : ℝ) ≤ 83 * S_base := by
    unfold calibYWidth calibScaleWidth
    have hWfp' : (calibScaleWidthPred w_in m_bits k S_trig : ℝ) ≤ 77 * S_base := hWfp_bd
    push_cast; linarith
  have hodd_ops : ((ramLeastOddAmp m_bits d_med).cost.totalOps : ℝ) ≤ 5000 * S_base ^ 2 := by
    have h1 : ((ramLeastOddAmp m_bits d_med).cost.totalOps : ℝ) ≤ 96 * ((m_bits : ℝ) + 5) ^ 2 := by
      exact_mod_cast ramLeastOddAmp_totalOps_le m_bits d_med
    have h2 : ((m_bits : ℝ) + 5) ^ 2 ≤ (7 * S_base) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [h1, h2]
  have hsc_ops : ((ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps : ℝ) ≤
      170000000 * S_base ^ 3 := by
    have h1 : ((ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps : ℝ) ≤
        1400 * ((S_trig : ℝ) + 1) * (calibYWidth w_in m_bits k S_trig : ℝ) ^ 2 := by
      exact_mod_cast ramComputeClampedScaleAndY_totalOps_le inp m_bits d_med k S_trig
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hWy_bd 2
    have h2 := mul_le_mul (show 1400 * ((S_trig : ℝ) + 1) ≤ 1400 * (17 * S_base) by linarith) hsq
      (sq_nonneg _) (by positivity)
    nlinarith only [h1, h2, hS0]
  have hclip_ops : (clipAndTiedMaxOps M B_tied w_in W_f s_out : ℝ) ≤ 3000000 * S_base ^ 4 := by
    dsimp only [clipAndTiedMaxOps]
    let Wc := scaleCoeffWidth w_in W_f
    let Wdot := Wc + s_out + 2
    have hWc : (Wc : ℝ) ≤ 81 * S_base := by dsimp only [Wc, scaleCoeffWidth]; push_cast; linarith
    have hWdot : (Wdot : ℝ) ≤ 87 * S_base := by dsimp only [Wdot]; push_cast; linarith
    have hclM : (Nat.clog 2 (max 2 M) : ℝ) ≤ 2 * S_base := by
      have h1 : Nat.clog 2 (max 2 M) ≤ max 2 M := clog_nat_le_self _
      have h2 : ((max 2 M : ℕ) : ℝ) ≤ 2 * S_base := by
        rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by linarith)
      exact (by exact_mod_cast h1 : (Nat.clog 2 (max 2 M) : ℝ) ≤ _).trans h2
    have hclB : (Nat.clog 2 (max 2 B_tied) : ℝ) ≤ 2 * S_base := by
      have h1 : Nat.clog 2 (max 2 B_tied) ≤ max 2 B_tied := clog_nat_le_self _
      have h2 : ((max 2 B_tied : ℕ) : ℝ) ≤ 2 * S_base := by
        rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by linarith)
      exact (by exact_mod_cast h1 : (Nat.clog 2 (max 2 B_tied) : ℝ) ≤ _).trans h2
    have hmxM : ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) ≤ 89 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have htw : (tiedOutWordWidth M w_in W_f s_out : ℝ) ≤ 175 * S_base := by
      unfold tiedOutWordWidth; change ((2 * Wdot + M : ℕ) : ℝ) ≤ 175 * S_base; push_cast; linarith
    have hmxB : ((max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out) : ℕ) : ℝ) ≤ 177 * S_base := by
      rw [Nat.cast_max]; exact max_le (by push_cast; linarith) (by push_cast; linarith)
    have hWdot_sq : (Wdot : ℝ) ^ 2 ≤ 7569 * S_base ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWdot 2
      linarith only [h1, show (87 * S_base) ^ 2 = 7569 * S_base ^ 2 by ring]
    have hWdotM_sq : ((Wdot : ℝ) + (M : ℝ) + 1) ^ 2 ≤ 7921 * S_base ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (show (Wdot : ℝ) + (M : ℝ) + 1 ≤ 89 * S_base by linarith) 2
      linarith only [h1, show (89 * S_base) ^ 2 = 7921 * S_base ^ 2 by ring]
    have hpart1 : (M : ℝ) * (40 * ((s_out : ℝ) + 3) + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) ≤
        400 * S_base ^ 2 := by
      have h1 := mul_le_mul hM_S
        (show 40 * ((s_out : ℝ) + 3) + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) ≤ 400 * S_base by linarith)
        (by positivity) (by positivity)
      linarith only [h1, show S_base * (400 * S_base) = 400 * S_base ^ 2 by ring]
    have hpart2 : (B_tied : ℝ) * ((M : ℝ) * (288 * (Wdot : ℝ) ^ 2 + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) +
        32 * (M : ℝ) * ((Wdot : ℝ) + (M : ℝ) + 1) ^ 2 +
        4 * (M : ℝ) * ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) +
        ((max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out) : ℕ) : ℝ)) ≤
        2500000 * S_base ^ 4 := by
      have hS12 : S_base ≤ S_base ^ 2 := by nlinarith only [hS1]
      have hS23 : S_base ^ 2 ≤ S_base ^ 3 := by nlinarith only [hS1]
      have hS13 : S_base ≤ S_base ^ 3 := hS12.trans hS23
      have htA : (M : ℝ) * (288 * (Wdot : ℝ) ^ 2 + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) ≤
          2200000 * S_base ^ 3 := by
        have h1 := mul_le_mul hM_S
          (show 288 * (Wdot : ℝ) ^ 2 + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) ≤ 2200000 * S_base ^ 2 by
            linarith only [hWdot_sq, hmxM, hS12])
          (by positivity) (by positivity)
        linarith only [h1, show S_base * (2200000 * S_base ^ 2) = 2200000 * S_base ^ 3 by ring]
      have htB : 32 * (M : ℝ) * ((Wdot : ℝ) + (M : ℝ) + 1) ^ 2 ≤ 260000 * S_base ^ 3 := by
        have h1 := mul_le_mul (show 32 * (M : ℝ) ≤ 32 * S_base by linarith) hWdotM_sq
          (sq_nonneg _) (by positivity)
        have hS3_nn : 0 ≤ S_base ^ 3 := pow_nonneg hS0 3
        linarith only [h1, hS3_nn, show 32 * S_base * (7921 * S_base ^ 2) = 253472 * S_base ^ 3 by ring]
      have htC : 4 * (M : ℝ) * ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) ≤ 400 * S_base ^ 2 := by
        have h1 := mul_le_mul (show 4 * (M : ℝ) ≤ 4 * S_base by linarith) hmxM (by positivity) (by positivity)
        have hS2_nn : 0 ≤ S_base ^ 2 := sq_nonneg S_base
        linarith only [h1, hS2_nn, show 4 * S_base * (89 * S_base) = 356 * S_base ^ 2 by ring]
      have hsum : (M : ℝ) * (288 * (Wdot : ℝ) ^ 2 + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) +
          32 * (M : ℝ) * ((Wdot : ℝ) + (M : ℝ) + 1) ^ 2 +
          4 * (M : ℝ) * ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) +
          ((max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out) : ℕ) : ℝ) ≤
          2500000 * S_base ^ 3 := by
        have hS3_nn : 0 ≤ S_base ^ 3 := pow_nonneg hS0 3
        linarith only [htA, htB, htC, hmxB, hS23, hS13, hS3_nn]
      have h1 := mul_le_mul hBt_S hsum (by positivity) (by positivity)
      linarith only [h1, show S_base * (2500000 * S_base ^ 3) = 2500000 * S_base ^ 4 by ring]
    have hcast_eq : ((M * (40 * (s_out + 3) + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
        B_tied * (M * (288 * Wdot ^ 2 + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
          32 * M * (Wdot + M + 1) ^ 2 + 4 * M * max 1 (Nat.clog 2 (max 2 M) + Wdot) +
          max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out)) : ℕ) : ℝ) =
        (M : ℝ) * (40 * ((s_out : ℝ) + 3) + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) +
        (B_tied : ℝ) * ((M : ℝ) * (288 * (Wdot : ℝ) ^ 2 + ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ)) +
          32 * (M : ℝ) * ((Wdot : ℝ) + (M : ℝ) + 1) ^ 2 +
          4 * (M : ℝ) * ((max 1 (Nat.clog 2 (max 2 M) + Wdot) : ℕ) : ℝ) +
          ((max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out) : ℕ) : ℝ)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hS24 : S_base ^ 2 ≤ S_base ^ 4 := pow_le_pow_right₀ hS1 (by omega)
    have hS4_nn : 0 ≤ S_base ^ 4 := pow_nonneg hS0 4
    change ((M * (40 * (s_out + 3) + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
        B_tied * (M * (288 * Wdot ^ 2 + max 1 (Nat.clog 2 (max 2 M) + Wdot)) +
          32 * M * (Wdot + M + 1) ^ 2 + 4 * M * max 1 (Nat.clog 2 (max 2 M) + Wdot) +
          max 1 (Nat.clog 2 (max 2 B_tied) + tiedOutWordWidth M w_in W_f s_out)) : ℕ) : ℝ) ≤ 3000000 * S_base ^ 4
    rw [hcast_eq]; linarith only [hpart1, hpart2, hS24, hS4_nn]
  have hS34 : S_base ^ 3 ≤ S_base ^ 4 := pow_le_pow_right₀ hS1 (by omega)
  have hS24 : S_base ^ 2 ≤ S_base ^ 4 := pow_le_pow_right₀ hS1 (by omega)
  have hS4_nn : 0 ≤ S_base ^ 4 := pow_nonneg hS0 4
  simp only [Nat.cast_add]
  linarith only [hmed_ops, hstop_ops, hodd_ops, hsc_ops, hclip_ops, hS34, hS24, hS4_nn]

/-- Helper bounding `paperLog (M / (δ / 4)) ≤ 3 * paperLog (M / δ)` for `2 ≤ M` and `0 < δ < 1/2`. -/
private lemma l1_paperLog_M_div_delta4 {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
  have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
    rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have h4eq : (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
  rw [h4eq]; exact paperLog_four_mul_le hMδ_ge1

/-- Helper bounding `paperLog (M / (δ / 4)) ≤ 3 * S_base` when `M ≤ S_base` and `paperLog (1/δ) ≤ S_base`. -/
private lemma l1_paperLog_M_div_delta4_S {M : ℕ} (hM : 2 ≤ M) {δ S_base : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hS_ge4 : 4 ≤ S_base)
    (hM_S : (M : ℝ) ≤ S_base) (hδ_S : paperLog (1 / δ) ≤ S_base) :
    paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have h1δ_ge1 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
  have hrew : (M : ℝ) / (δ / 4) = (4 * (M : ℝ)) * (1 / δ) := by field_simp [hδ0.ne']
  have h4M_ge1 : (1 : ℝ) ≤ 4 * (M : ℝ) := by linarith
  have hpl : paperLog ((M : ℝ) / (δ / 4)) ≤ paperLog (4 * (M : ℝ)) + paperLog (1 / δ) := by
    rw [hrew]; exact paperLog_mul_le h4M_ge1 h1δ_ge1
  have h4M_le : paperLog (4 * (M : ℝ)) ≤ 2 * S_base := by
    have h1 : paperLog (4 * (M : ℝ)) ≤ paperLog 4 + paperLog (M : ℝ) :=
      paperLog_mul_le (by norm_num) hM1
    have h2 : paperLog (M : ℝ) ≤ (M : ℝ) := paperLog_le_self hM1
    have h4 : paperLog 4 = 2 := by
      unfold paperLog
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  linarith

/-- Helper bounding `((n + 1 : ℕ) + M + extra + η⁻¹ + paperLog (1 / (δ / 4))) ^ deg` in terms of `S_base`. -/
private lemma l1_tomo_work_poly_le {n M extra deg : ℕ} {η δ timeConst S_base : ℝ}
    (hS_ge4 : 4 ≤ S_base) (hC0 : 0 ≤ timeConst) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hη0 : 0 < η)
    (hn_S : (n : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base) (he_S : (extra : ℝ) ≤ S_base)
    (hη_S : η⁻¹ ≤ 17 * S_base) (hδ_S : paperLog (1 / δ) ≤ S_base)
    {work : ℕ}
    (hwk : (work : ℝ) ≤ timeConst * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + (extra : ℝ) + η⁻¹ + paperLog (1 / (δ / 4))) ^ deg) :
    (work : ℝ) ≤ timeConst * (24 : ℝ) ^ deg * S_base ^ deg := by
  have h1δ_ge1 : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
  have hpl : paperLog (1 / (δ / 4)) ≤ 3 * S_base := by
    have h4 : 1 / (δ / 4) = 4 * (1 / δ) := by field_simp [hδ0.ne']
    rw [h4]; exact (paperLog_four_mul_le h1δ_ge1).trans (by linarith)
  have hsum : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (extra : ℝ) + η⁻¹ + paperLog (1 / (δ / 4)) ≤ 24 * S_base := by
    push_cast; linarith
  have hpow := pow_le_pow_left₀ (by have := (paperLog_pos (1 / (δ / 4))).le; positivity) hsum deg
  rw [mul_pow] at hpow
  exact hwk.trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring))

/-- Stage 1 recycled oracle calls on `1 < A`: `≤ 2,200,000 * β * L * paperLog (M / δ)`. -/
private lemma recycled_stage1_oracles_le {M : ℕ} (hM : 2 ≤ M)
    {A β L δ : ℝ} (hA_gt : 1 < A) (hA_eq : A = 2 * β * L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      2200000 * β * L * paperLog ((M : ℝ) / δ) := by
  intro m_bits k_med
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
  have hmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by
    have h1 := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have h2 : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
    linarith
  have h2m_le : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 16386 * A := by
    have hle : 2 ^ m_bits ≤ 2 * Nat.ceil (8192 * A) := by
      have hgt : 1 < Nat.ceil (8192 * A) := by
        have : (1 : ℝ) < 8192 * A := by linarith
        exact_mod_cast this.trans_le (Nat.le_ceil _)
      have hc_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) hgt
      have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hgt
      rw [Nat.pred_eq_sub_one] at hlt
      have heq : 2 ^ m_bits = 2 * 2 ^ (m_bits - 1) := by rw [← pow_succ']; congr 1; omega
      dsimp only [m_bits] at heq hc_pos ⊢; omega
    have hleR : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * A) : ℝ) := by exact_mod_cast hle
    have hcl : (Nat.ceil (8192 * A) : ℝ) ≤ 8192 * A + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hsub : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    linarith
  have hinner : (2 : ℝ) + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 98318 * A := by linarith
  have hprod := mul_le_mul hmed_bd hinner (by positivity) (by have := (paperLog_pos ((M : ℝ) / δ)).le; positivity)
  have hlog0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
  rw [Nat.cast_mul]
  have hr : ((2 + 6 * (2 ^ m_bits - 1) : ℕ) : ℝ) = 2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hr]
  rw [hA_eq] at hprod
  have hβL0 : 0 ≤ β * L := by rw [hA_eq] at hA_pos; linarith
  nlinarith only [hprod, hlog0, hβL0]

/-- Probability transport from `P.idealLaw` to `P.runLaw` via `P.tvDist_runLaw_idealLaw_le`. -/
private lemma recycled_runLaw_probEvent_ge {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out ι : Type}
    [Fintype ι] [DecidableEq ι]
    (P : RecycledTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E : P.Transcript → Prop) [DecidablePred E]
    {δ : ℝ} (hδ0 : 0 < δ)
    (hideal : 1 - (δ / 2) ≤ probEvent (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) E)
    (htv : (if P.runStage1 then (((2 * P.k_med + 1) * P.m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) else 0) ≤ δ / 8) :
    1 - δ ≤ probEvent (P.runLaw U hU U_H hU_H p_suf V_suf hV_suf) E := by
  let p := P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf
  let q := P.runLaw U hU U_H hU_H p_suf V_suf hV_suf
  have hsub : probEvent p E - probEvent q E ≤ tvDist q p := by
    have hdiff : 2 * (probEvent p E - probEvent q E) =
        ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) := by
      have hp1 : ∑ x : P.Transcript, (p x : ℝ) = 1 := p.2
      have hq1 : ∑ x : P.Transcript, (q x : ℝ) = 1 := q.2
      have hsum_all : ∑ x : P.Transcript, ((p x : ℝ) - (q x : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
      have hsplit : ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) =
          2 * (∑ x : P.Transcript, if E x then (p x : ℝ) - (q x : ℝ) else 0) -
          ∑ x : P.Transcript, ((p x : ℝ) - (q x : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hsplit, hsum_all, sub_zero]
      congr 1
      rw [probEvent_eq_expect, probEvent_eq_expect, probExpect, probExpect, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hle : ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) ≤
        ∑ x : P.Transcript, |(q x : ℝ) - (p x : ℝ)| := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · rw [abs_sub_comm]; exact le_abs_self _
      · exact le_abs_self _
    unfold tvDist; linarith
  have htv' := (P.tvDist_runLaw_idealLaw_le U hU U_H hU_H p_suf V_suf hV_suf).trans htv
  linarith

/-- Union bound on `P.idealLaw` (`runStage1 = true`): if Stage 1 fails with probability `≤ δ / 4`
    and Stage 2 fails with probability `≤ δ / 4` on every good Stage 1 record, then `idealLaw`
    succeeds with probability `≥ 1 - δ / 2`. -/
private lemma recycled_idealLaw_probEvent_ge {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out ι : Type}
    [Fintype ι] [DecidableEq ι]
    (P : RecycledTwoStageProtocol sk n a_H Out) (hrun : P.runStage1 = true)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (Good : P.CalRuns → Prop) [DecidablePred Good]
    (E : P.Transcript → Prop) [DecidablePred E] {δ : ℝ}
    (hcal_fail : probEvent (qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n)))
      (fun runs => ¬ Good runs) ≤ δ / 4)
    (hstage2_succ : ∀ runs : P.CalRuns, Good runs →
      1 - δ / 4 ≤ probEvent ((P.stage2CostedOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n)))))
        (fun t => E ⟨runs, t⟩)) :
    1 - δ / 2 ≤ probEvent (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) E := by
  let p1 := qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n))
  let K : (runs : P.CalRuns) → ProbDistribution (P.stage2CostedOf runs).Transcript := fun runs =>
    (P.stage2CostedOf runs).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply
        (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n))))
  have hid_eq : P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf = probBindSigma p1 K := by
    unfold RecycledTwoStageProtocol.idealLaw; rw [hrun]; rfl
  rw [hid_eq]
  have hfail : probEvent (probBindSigma p1 K) (fun τ => ¬ E τ) ≤ δ / 2 := by
    rw [probEvent_eq_expect, probExpect, Fintype.sum_sigma]
    have hsplit : ∀ runs : P.CalRuns,
        ∑ t : (P.stage2CostedOf runs).Transcript,
          ((probBindSigma p1 K ⟨runs, t⟩ : ℝ)) * (if ¬ E ⟨runs, t⟩ then (1 : ℝ) else 0) =
        (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) := fun runs => by
      rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      change ((p1 runs : ℝ) * (K runs t : ℝ)) * _ = _
      ring
    simp_rw [hsplit]
    have hbd : ∀ runs : P.CalRuns,
        (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤
        (p1 runs : ℝ) * (if ¬ Good runs then (1 : ℝ) else 0) + (p1 runs : ℝ) * (δ / 4) := fun runs => by
      by_cases hg : Good runs
      · rw [ite_eq_right_iff.mpr (fun hng => absurd hg hng), mul_zero, zero_add]
        have hf : probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤ δ / 4 := by
          have hcomp := probEvent_compl (K runs) (fun t => E ⟨runs, t⟩)
          linarith [hstage2_succ runs hg]
        exact mul_le_mul_of_nonneg_left hf (prob_nonneg p1 runs)
      · rw [ite_eq_left_iff.mpr (fun hng => absurd hg hng), mul_one]
        have h1 : probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤ 1 := probEvent_le_one _ _
        have h2 : 0 ≤ (p1 runs : ℝ) * (δ / 4) := by
          have h0 : 0 ≤ δ / 4 := le_trans (probEvent_nonneg _ _) hcal_fail
          exact mul_nonneg (prob_nonneg p1 runs) h0
        have h3 := mul_le_mul_of_nonneg_left h1 (prob_nonneg p1 runs)
        linarith
    have hp1_sum : ∑ runs : P.CalRuns, (p1 runs : ℝ) = 1 := p1.2
    calc ∑ runs : P.CalRuns, (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩)
        ≤ ∑ runs : P.CalRuns, ((p1 runs : ℝ) * (if ¬ Good runs then (1 : ℝ) else 0) + (p1 runs : ℝ) * (δ / 4)) :=
          Finset.sum_le_sum fun runs _ => hbd runs
      _ = probEvent p1 (fun runs => ¬ Good runs) + (∑ runs : P.CalRuns, (p1 runs : ℝ)) * (δ / 4) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, probEvent_eq_expect, probExpect]
      _ = probEvent p1 (fun runs => ¬ Good runs) + δ / 4 := by rw [hp1_sum, one_mul]
      _ ≤ δ / 4 + δ / 4 := by linarith
      _ = δ / 2 := by ring
  have hcomp := probEvent_compl (probBindSigma p1 K) E
  linarith

private lemma probEvent_eq_one_of_forall {α : Type} [Fintype α]
    (p : ProbDistribution α) {E : α → Prop} [DecidablePred E]
    (hE : ∀ x, E x) : probEvent p E = 1 := by
  rw [probEvent_eq_expect, probExpect]
  have h1 : ∀ x : α, (p x : ℝ) * (if E x then (1 : ℝ) else 0) = (p x : ℝ) := fun x => by
    rw [ite_eq_left_iff.mpr (fun hx => absurd (hE x) hx), mul_one]
  simp_rw [h1]; exact p.2

private lemma l1_Cwork_ge {c t s d k1 k2 k3 : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hs : 0 < s) (hd : 1 ≤ d)
    (hk1 : k1 ≤ 30000000) (hk2 : k2 ≤ 50000000) (hk3 : k3 ≤ 200000000) :
    k1 * (1 + s) * d + k2 * c + t * d + k3 ≤ 300000000 * (1 + c + t) ^ 2 * (1 + s) * d := by
  have h1ct : 1 ≤ 1 + c + t := by linarith
  have h1sq : 1 ≤ (1 + c + t) ^ 2 := one_le_pow₀ h1ct
  have hs1 : 1 ≤ 1 + s := by linarith
  have h1sd : 1 ≤ (1 + s) * d := one_le_mul_of_one_le_of_one_le hs1 hd
  have hprod : 1 ≤ (1 + c + t) ^ 2 * (1 + s) * d :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1sq hs1) hd
  have hcsq : c ≤ (1 + c + t) ^ 2 := by nlinarith only [hc, ht]
  have htsq : t ≤ (1 + c + t) ^ 2 := by nlinarith only [hc, ht]
  have hsd0 : 0 ≤ (1 + s) * d := by linarith only [h1sd]
  have hc_term : c ≤ (1 + c + t) ^ 2 * (1 + s) * d := by
    rw [mul_assoc]; exact hcsq.trans (le_mul_of_one_le_right (sq_nonneg _) h1sd)
  have ht_term : t * d ≤ (1 + c + t) ^ 2 * (1 + s) * d := by
    have hd0 : 0 ≤ d := by linarith only [hd]
    exact (mul_le_mul_of_nonneg_right htsq hd0).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hs1) hd0)
  have hs_term : (1 + s) * d ≤ (1 + c + t) ^ 2 * (1 + s) * d := by
    rw [mul_assoc]; exact le_mul_of_one_le_left hsd0 h1sq
  have hA : k1 * (1 + s) * d ≤ 30000000 * ((1 + c + t) ^ 2 * (1 + s) * d) := by
    have : k1 * ((1 + s) * d) ≤ 30000000 * ((1 + s) * d) := mul_le_mul_of_nonneg_right hk1 hsd0
    linarith only [this, hs_term, show k1 * (1 + s) * d = k1 * ((1 + s) * d) by ring]
  have hB : k2 * c ≤ 50000000 * ((1 + c + t) ^ 2 * (1 + s) * d) := by
    have : k2 * c ≤ 50000000 * c := mul_le_mul_of_nonneg_right hk2 hc.le
    linarith only [this, hc_term]
  have hC : t * d ≤ 1 * ((1 + c + t) ^ 2 * (1 + s) * d) := by linarith only [ht_term]
  have hD : k3 ≤ 200000000 * ((1 + c + t) ^ 2 * (1 + s) * d) := by linarith only [hk3, hprod]
  have hrew : 300000000 * (1 + c + t) ^ 2 * (1 + s) * d =
      300000000 * ((1 + c + t) ^ 2 * (1 + s) * d) := by ring
  linarith only [hA, hB, hC, hD, hprod, hrew]

private def l1CalibBits {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (Nat.ceil (8192 * inp.A))

private def l1MedReps {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 / inp.delta))

private def l1QftPrec {M B_tied w_in : ℕ} (inp : GradFiniteInput M B_tied w_in) : ℕ :=
  max 1 (Nat.clog 2 (Nat.ceil (8 * (((2 * l1MedReps inp + 1) * l1CalibBits inp + 1 : ℕ) : ℝ) / inp.delta)))

private lemma costedMap_transcriptCopies_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptCopies x =
      P.transcriptCopies (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptCopies P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.add_zero _)

private lemma costedMap_transcriptWork_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptWork x =
      P.transcriptWork (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 + ops := by
  have h := CostedBatchProtocol.costedBind_transcriptWork P (fun a => CostedBatchProtocol.halt (f a) ops 0) x
  exact h.trans (by change P.transcriptWork _ + (0 + 0 + ops) = _; simp)

private lemma costedMap_transcriptOracleCalls_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptOracleCalls x =
      P.transcriptOracleCalls (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptOracleCalls P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.add_zero _)

private lemma costedMap_transcriptOut_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptOut x =
      f (P.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1) :=
  CostedBatchProtocol.costedBind_transcriptOut P (fun a => CostedBatchProtocol.halt (f a) ops 0) x

private lemma costedMap_transcriptPeakQubits_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptPeakQubits x =
      P.transcriptPeakQubits (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptPeakQubits P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.max_zero _)

private lemma costedMap_transcriptLaw_apply {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (P : CostedBatchProtocol d α B) (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript),
      ((CostedBatchProtocol.costedMap f ops 0 P).transcriptLaw S x : ℝ) =
        (P.transcriptLaw S (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 : ℝ)
  | .halt _ _ _, ⟨⟩ => rfl
  | .step _ _ _ _ _ _ _ _ _ next, ⟨y, t⟩ => by
      change (_ : ℝ) * ((CostedBatchProtocol.costedMap f ops 0 (next y)).transcriptLaw S t : ℝ) =
        (_ : ℝ) * _
      rw [costedMap_transcriptLaw_apply f ops S (next y) t]

private lemma costedMap_transcriptLaw_probEvent {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : P.Transcript → Prop) [DecidablePred E] :
    probEvent ((CostedBatchProtocol.costedMap f ops 0 P).transcriptLaw S)
      (fun t => E (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) t).1) =
    probEvent (P.transcriptLaw S) E := by
  let e := CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0)
  rw [probEvent_eq_expect, probEvent_eq_expect]
  unfold probExpect
  refine (Fintype.sum_equiv e _ (fun p => (P.transcriptLaw S p.1 : ℝ) * (if E p.1 then 1 else 0)) (fun x => ?_)).trans ?_
  · dsimp only; rw [costedMap_transcriptLaw_apply f ops S P x]
  · refine Fintype.sum_equiv
      { toFun := fun p => p.1
        invFun := fun t₀ => ⟨t₀, PUnit.unit⟩
        left_inv := fun ⟨_, ⟨⟩⟩ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl

private lemma ramFoldedMedian_div_le_half (m_bits k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :
    (wordToNat (ramFoldedMedian m_bits k_med runs).val : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2 := by
  have hmed_eq := (ramFoldedMedian_val m_bits k_med runs).2
  have h1 : ∀ i, circTurnDist (runs i) ≤ 1 / 2 := fun i => by
    unfold circTurnDist
    rcases le_total ((runs i).val / ((2 ^ m_bits : ℕ) : ℝ)) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [show (wordToNat (ramFoldedMedian m_bits k_med runs).val : ℝ) / (2 : ℝ) ^ m_bits =
      realMedian (fun i => circTurnDist (runs i)) from hmed_eq]
  unfold realMedian
  set L := (List.ofFn (fun i => circTurnDist (runs i))).mergeSort (· ≤ ·)
  have hlen : k_med < L.length := by
    have : L.length = 2 * k_med + 1 := by rw [List.length_mergeSort, List.length_ofFn]
    omega
  rw [List.getD_eq_getElem L 0 hlen]
  rcases List.mem_ofFn.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hlen)) with ⟨i, hi⟩
  rw [← hi]; exact h1 i

end ContinuousHelpers

/-! ## Section 2: Headline Theorem 1 — Pauli Pair-Query Branch (Items 09 + 10) -/

section ContinuousPauliHeadline

private def pauliRecycledStage2 (sk : SolovayKitaevSpec)
    {n M B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (P : Fin M → PauliString n)
    (runs : Fin (2 * l1MedReps inp + 1) → Fin (2 ^ l1CalibBits inp)) :
    CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2 :=
  let ptomo := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  if (ramCheckStage1Stop inp m_bits d_med).val = true then
    .halt (fun _ => 0)
      ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
       (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) 0
  else
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let sc := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val
    let f_clamped := sc.1
    let y := wordToNat sc.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hy_ge1 : 1 ≤ y := (ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits d_med k S_trig).2.2.2.2.2.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hy_pos])]; linarith only [hy1]
    let rawProt := ptomo.proto hM liftedP η (inp.delta / 4) hη0 hη1
      (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half])
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped true
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    CostedBatchProtocol.costedMap postProc postOps 0 rawProt

private def pauliRecycledProto (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (P : Fin M → PauliString n) :
    RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ) where
  m_bits := l1CalibBits inp
  k_med := l1MedReps inp
  p_qft := l1QftPrec inp
  hp_qft := le_max_left _ _
  runStage1 := true
  hrunStage1_false := fun h => Bool.noConfusion h
  stage1BitOps := (ramCheckEarlyA inp).cost.totalOps +
    (2 * l1MedReps inp + 1) * l1CalibBits inp * sk.bitOps 1 (l1QftPrec inp)
  rOf := fun runs =>
    if (ramCheckStage1Stop inp (l1CalibBits inp) (ramFoldedMedian (l1CalibBits inp) (l1MedReps inp) runs).val).val then 0
    else wordToNat (ramLeastOddAmp (l1CalibBits inp) (ramFoldedMedian (l1CalibBits inp) (l1MedReps inp) runs).val).val
  batchOf := fun _ => 2
  prepBitOpsPerCopyOf := fun _ => contGridBits inp
  stage2CostedOf := pauliRecycledStage2 sk hM inp hV hA_le P

private lemma pauliRecycledProto_peakLiveQubits (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (P : Fin M → PauliString n) :
    ∀ τ : (pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P).Transcript,
      (pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P).peakLiveQubits τ ≤ 2 * (n + 1) + a_H := by
  let P_rec := pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P
  let ptomo := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  intro τ
  refine P_rec.peakLiveQubits_le_pair_cap τ ?_
  rcases τ with ⟨runs, t⟩
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  have htr_pk : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2},
      Q₁ = Q₂ → (∀ x, Q₂.transcriptPeakQubits x ≤ 2 * (n + 1)) →
      ∀ y, Q₁.transcriptPeakQubits y ≤ 2 * (n + 1) := by
    intro Q₁ Q₂ hQ h0 y; subst hQ; exact h0 y
  by_cases hst : (ramCheckStage1Stop inp m_bits d_med).val = true
  · have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.halt (B := 2) (d := QubitVec (n + 1))
        (fun _ : Fin B_tied => (0 : ℝ))
        ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
         (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) 0 := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_left_iff.mpr fun h => absurd hst h
    exact htr_pk hPeq (fun x => by cases x; simp [CostedBatchProtocol.transcriptPeakQubits]) t
  · let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let sc := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val
    let f_clamped := sc.1
    let y := wordToNat sc.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hy_ge1 : 1 ≤ y := (ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits d_med k S_trig).2.2.2.2.2.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hy_pos])]; linarith only [hy1]
    let rawProt := ptomo.proto hM liftedP η (inp.delta / 4) hη0 hη1
      (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half])
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped true
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.costedMap postProc postOps 0 rawProt := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_right_iff.mpr fun h => absurd h hst
    exact htr_pk hPeq (fun x =>
      CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
        (ptomo.peakQubits_le hM liftedP _ _ _ _ _ _) x) t

private lemma pauliRecycledProto_actualWork (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (P : Fin M → PauliString n) :
    let ptomo := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 300000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    ∀ τ : (pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P).Transcript,
      ((pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P).actualWork τ : ℝ) ≤
        C_work * S_base ^ D_work := by
  intro ptomo D_work C_work S_base
  let P_rec := pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P
  let m_grid := contGridBits inp
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  let d₀ : ℕ := (pauliCommMatrix P).rank / 2
  have hS_ge4 : 4 ≤ S_base := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpl : 1 ≤ paperLog (1 / inp.delta) := paperLog_ge_one _
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge4]
  have hS0 : 0 ≤ S_base := by linarith only [hS_ge4]
  have hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    have h1 : ((n + a_H : ℕ) : ℝ) ≤ ((n + a_H + w_in : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (n + a_H) w_in
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hn_S : (n : ℝ) ≤ S_base := le_trans (by exact_mod_cast Nat.le_add_right n a_H) hna_S
  have hw_S : (w_in : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    have h1 : (w_in : ℝ) ≤ ((n + a_H + w_in : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left w_in (n + a_H)
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hM_S : (M : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
  have hBt_S : (B_tied : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) M]
  have h1βL_S : 1 + inp.beta * inp.L ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hδ_S : paperLog (1 / inp.delta) ≤ S_base := by
    dsimp only [S_base]
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hpar := recycled_sbase_param_bounds inp hV hS_ge4 hw_S hM_S h1βL_S hδ_S
  have hmg_S : (m_grid : ℝ) ≤ 5 * S_base := hpar.1
  have hD_ge8 : 8 ≤ D_work := le_trans (by omega) (le_max_right _ _)
  have hD_sk3 : sk.polyDeg + 3 ≤ D_work := le_trans (by omega) (le_max_right _ _)
  have hD_pt : ptomo.polyDeg ≤ D_work := le_max_left _ _
  have h24D : (1 : ℝ) ≤ (24 : ℝ) ^ D_work := one_le_pow₀ (by norm_num)
  have hS_mono : ∀ d : ℕ, d ≤ D_work → S_base ^ d ≤ S_base ^ D_work := fun d hd => pow_le_pow_right₀ hS1 hd
  have hSD0 : 0 ≤ S_base ^ D_work := pow_nonneg hS0 D_work
  have hd0_eq : (pauliCommMatrix liftedP).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedP, d₀]; rw [hcomm]
  have hd0_le_M : d₀ ≤ M := by
    have hrank : (pauliCommMatrix P).rank ≤ M := by
      unfold Matrix.rank; exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    exact (Nat.div_le_self _ 2).trans hrank
  have hlogd_S : paperLog (2 + (d₀ : ℝ)) ≤ 2 * S_base := by
    have h1 : paperLog (2 + (d₀ : ℝ)) ≤ 2 + (d₀ : ℝ) :=
      paperLog_le_self (by linarith [Nat.cast_nonneg (α := ℝ) d₀])
    have h2 : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd0_le_M
    linarith only [h1, h2, hM_S, hS_ge4]
  have hlog4Mδ_S := l1_paperLog_M_div_delta4_S hM hV.delta_pos hV.delta_lt_half hS_ge4 hM_S hδ_S
  have hst1_wk := recycled_stage1_and_ctrl_work_le sk inp hV hS_ge4 hna_S hw_S hM_S h1βL_S hδ_S rfl rfl rfl
  have hst1_D : ((P_rec.stage1Gates + P_rec.stage1OracleCalls + P_rec.stage1BitOps : ℕ) : ℝ) ≤
      30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work * S_base ^ D_work := by
    have h12_24 : (12 : ℝ) ^ sk.polyDeg ≤ (24 : ℝ) ^ D_work :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (12 : ℝ) ≤ 24) sk.polyDeg).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hS_d := hS_mono (sk.polyDeg + 3) hD_sk3
    have hc0 : 0 ≤ 30000000 * (1 + sk.constC) := by have := sk.constC_pos; positivity
    have h2 : 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) ≤
        30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work * S_base ^ D_work := by
      rw [mul_assoc (30000000 * (1 + sk.constC)), mul_assoc (30000000 * (1 + sk.constC))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h12_24 hS_d (pow_nonneg hS0 _) (by positivity)) hc0
    exact hst1_wk.trans h2
  rintro ⟨runs, t⟩
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  have hbr := recycled_branch_ctrl_ops_le inp hV hS_ge4 hw_S hM_S hBt_S h1βL_S hδ_S rfl rfl runs
  have hwk_eq : P_rec.actualWork ⟨runs, t⟩ =
      (P_rec.stage1Gates + P_rec.stage1OracleCalls + P_rec.stage1BitOps) +
      (P_rec.prepGatesPerCopyOf runs + P_rec.prepOraclesPerCopyOf runs + P_rec.prepBitOpsPerCopyOf runs) *
        (P_rec.stage2CostedOf runs).transcriptCopies t +
      (P_rec.stage2CostedOf runs).transcriptWork t := by
    unfold RecycledTwoStageProtocol.actualWork RecycledTwoStageProtocol.actualGates
      RecycledTwoStageProtocol.actualOracleCalls RecycledTwoStageProtocol.actualBitOps
      CostedBatchProtocol.transcriptWork
    ring
  rw [hwk_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
  by_cases hst : (ramCheckStage1Stop inp m_bits d_med).val = true
  · have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.halt (B := 2) (d := QubitVec (n + 1))
        (fun _ : Fin B_tied => (0 : ℝ))
        ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
         (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) 0 := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_left_iff.mpr fun h => absurd hst h
    have htr_halt : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2} (v : ℕ),
        Q₁ = Q₂ → (∀ x, Q₂.transcriptCopies x = 0 ∧ Q₂.transcriptWork x = v) →
        ∀ y, Q₁.transcriptCopies y = 0 ∧ Q₁.transcriptWork y = v := by
      intro Q₁ Q₂ v hQ h0 y; subst hQ; exact h0 y
    rcases htr_halt ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) hPeq (fun x => by
        cases x
        refine ⟨rfl, ?_⟩
        change 0 + 0 + _ = _; simp only [Nat.zero_add]; rfl) t with ⟨hcp0, hwk0⟩
    change ((P_rec.stage1Gates + P_rec.stage1OracleCalls + P_rec.stage1BitOps : ℕ) : ℝ) +
      _ * ((CostedBatchProtocol.transcriptCopies (B := 2) (P := P_rec.stage2CostedOf runs) t : ℕ) : ℝ) +
      ((CostedBatchProtocol.transcriptWork (B := 2) (P := P_rec.stage2CostedOf runs) t : ℕ) : ℝ) ≤ _
    rw [hcp0, hwk0, Nat.cast_zero, mul_zero, add_zero]
    have hS3 := hS_mono 3 (by omega)
    have hbr1 : (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℕ) : ℝ) ≤ 100000 * S_base ^ D_work :=
      hbr.1.trans (mul_le_mul_of_nonneg_left hS3 (by norm_num))
    have hC_ge := l1_Cwork_ge ptomo.constC_pos ptomo.timeConst_pos sk.constC_pos h24D
      (k1 := 30000000) (k2 := 0) (k3 := 100000) (by norm_num) (by norm_num) (by norm_num)
    have hcoef : 30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work + 100000 ≤ C_work := by
      dsimp only [C_work]
      have htd0 : 0 ≤ ptomo.timeConst * (24 : ℝ) ^ D_work := by have := ptomo.timeConst_pos; positivity
      linarith only [hC_ge, htd0]
    have hsum : ((P_rec.stage1Gates + P_rec.stage1OracleCalls + P_rec.stage1BitOps : ℕ) : ℝ) +
        (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
          (ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℕ) : ℝ) ≤
        (30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work + 100000) * S_base ^ D_work := by
      linarith only [hst1_D, hbr1]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef hSD0)
  · have hbig : 1 / 4 < inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) := by
      have hval := ramCheckStage1Stop_val inp hV m_bits d_med
      have hne : ¬ (inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4) := fun hle => by
        rw [decide_eq_true hle] at hval; exact hst hval
      linarith only [hne]
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let sc := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val
    let f_clamped := sc.1
    let y := wordToNat sc.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hall := ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits d_med k S_trig
    have hy_ge1 : 1 ≤ y := hall.2.2.2.2.2.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hy_pos])]; linarith only [hy1]
    have hy_le : (y : ℝ) ≤ 2 * inp.A + 1 := hall.2.2.2.2.2.2
    have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith only [h1βL_S]
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; rw [one_div, inv_inv]
    have hη_S : η⁻¹ ≤ 17 * S_base := by rw [hη_inv]; linarith only [hy_le, hA_le2S, hS_ge4]
    have hr_eq : P_rec.rOf runs = r := by
      dsimp only [P_rec, pauliRecycledProto]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hd_pos : 0 < wordToNat d_med := by
      by_contra h0; push Not at h0
      have h0' : wordToNat d_med = 0 := by omega
      rw [h0', Nat.cast_zero, zero_div, mul_zero] at hbig; norm_num at hbig
    have hk_S : (k : ℝ) ≤ 6 * S_base := by
      have hrc := (ramLeastOddAmp_val m_bits d_med).2 hd_pos
      have ht_pos : (0 : ℝ) < (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits := by
        have : (0 : ℝ) < (wordToNat d_med : ℝ) := Nat.cast_pos.mpr hd_pos; positivity
      have hdiv_lt : 1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) < inp.A := by
        rw [div_lt_iff₀ (by positivity)]; linarith only [hbig]
      have hr_le : (r : ℝ) ≤ (inp.A + 1) / 2 := by
        change (wordToNat (ramLeastOddAmp m_bits d_med).val : ℝ) ≤ _
        rw [hrc]
        by_cases h0 : (1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2 ≤ 0
        · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]; have := hV.A_pos; positivity
        · push Not at h0; linarith only [Nat.ceil_lt_add_one h0.le, hdiv_lt]
      have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      linarith only [hcast, hr_le, hA_le2S, hS_ge4]
    have hprep_S : ((P_rec.prepGatesPerCopyOf runs + P_rec.prepOraclesPerCopyOf runs +
        P_rec.prepBitOpsPerCopyOf runs : ℕ) : ℝ) ≤ 96 * S_base ^ 2 := by
      unfold RecycledTwoStageProtocol.prepGatesPerCopyOf RecycledTwoStageProtocol.prepOraclesPerCopyOf
      rw [hr_eq]
      change ((1 + 12 * r * (n + a_H + 1) + (6 * r + 3) + m_grid : ℕ) : ℝ) ≤ 96 * S_base ^ 2
      have hr_S : (r : ℝ) ≤ 3 * S_base := by
        have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
        linarith only [hcast, hk_S]
      have hna1 : ((n + a_H : ℕ) : ℝ) + 1 ≤ 2 * S_base := by linarith only [hna_S, hS_ge4]
      have h12 : 12 * (r : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤ (36 * S_base) * (2 * S_base) :=
        mul_le_mul (by linarith only [hr_S]) hna1 (by positivity) (by linarith only [hS0])
      have hcast : ((1 + 12 * r * (n + a_H + 1) + (6 * r + 3) + m_grid : ℕ) : ℝ) =
          1 + 12 * (r : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) + (6 * (r : ℝ) + 3) + (m_grid : ℝ) := by
        push_cast; ring
      rw [hcast]
      nlinarith only [h12, hr_S, hmg_S, hS_ge4]
    let rawProt := ptomo.proto hM liftedP η (inp.delta / 4) hη0 hη1
      (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half])
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped true
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.costedMap postProc postOps 0 rawProt := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hcp_mapped : ∀ x : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).Transcript,
        ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies x : ℝ) ≤
          501126 * ptomo.constC * S_base ^ 6 := fun x => by
      rw [costedMap_transcriptCopies_eq]
      set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ x).1
      have h0 := ptomo.copies_le hM liftedP η (inp.delta / 4) hη0 hη1 _ _ t₀
      rw [hd0_eq] at h0
      have hpow4 : η⁻¹ ^ 4 ≤ (17 * S_base) ^ 4 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_S 4
      have h1 : ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (inp.delta / 4)) ≤
          ptomo.constC * (17 * S_base) ^ 4 * (2 * S_base) * (3 * S_base) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow4 ptomo.constC_pos.le) hlogd_S
            (paperLog_pos _).le (mul_nonneg ptomo.constC_pos.le (pow_nonneg (by linarith only [hS0]) 4)))
          hlog4Mδ_S (paperLog_pos _).le
          (mul_nonneg (mul_nonneg ptomo.constC_pos.le (pow_nonneg (by linarith only [hS0]) 4)) (by linarith only [hS0]))
      have hring : ∀ (c s : ℝ), c * (17 * s) ^ 4 * (2 * s) * (3 * s) = 501126 * c * s ^ 6 := fun c s => by ring
      exact (h0.trans h1).trans_eq (hring ptomo.constC S_base)
    have hwk_mapped : ∀ x : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).Transcript,
        ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptWork x : ℝ) ≤
          ptomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work + 200000000 * S_base ^ D_work := fun x => by
      rw [costedMap_transcriptWork_eq, Nat.cast_add]
      set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ x).1
      have h0 := ptomo.work_le hM liftedP η (inp.delta / 4) hη0 hη1 _ _ t₀
      have h1 := l1_tomo_work_poly_le (extra := 0) (deg := ptomo.polyDeg) hS_ge4 ptomo.timeConst_pos.le
        hV.delta_pos hV.delta_lt_half hη0
        hn_S hM_S (by simp; linarith only [hS0]) hη_S hδ_S (by simpa only [Nat.cast_zero, add_zero] using h0)
      have h24 : (24 : ℝ) ^ ptomo.polyDeg ≤ (24 : ℝ) ^ D_work := pow_le_pow_right₀ (by norm_num) hD_pt
      have hSd := hS_mono ptomo.polyDeg hD_pt
      have h1' : (rawProt.transcriptWork t₀ : ℝ) ≤ ptomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work := by
        have h2 : ptomo.timeConst * (24 : ℝ) ^ ptomo.polyDeg * S_base ^ ptomo.polyDeg ≤
            ptomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work := by
          rw [mul_assoc ptomo.timeConst, mul_assoc ptomo.timeConst]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h24 hSd (pow_nonneg hS0 _) (by positivity)) ptomo.timeConst_pos.le
        exact h1.trans h2
      have h2' : (postOps : ℝ) ≤ 200000000 * S_base ^ D_work :=
        (hbr.2 hbig).trans (mul_le_mul_of_nonneg_left (hS_mono 4 (by omega)) (by norm_num))
      linarith only [h1', h2']
    have hcp_t : ((P_rec.stage2CostedOf runs).transcriptCopies t : ℝ) ≤ 501126 * ptomo.constC * S_base ^ 6 := by
      have htr : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2} (U : ℝ),
          Q₁ = Q₂ → (∀ x, (Q₂.transcriptCopies x : ℝ) ≤ U) → ∀ y, (Q₁.transcriptCopies y : ℝ) ≤ U := by
        intro Q₁ Q₂ U hQ hU y; subst hQ; exact hU y
      exact htr _ hPeq hcp_mapped t
    have hwk_t : ((P_rec.stage2CostedOf runs).transcriptWork t : ℝ) ≤
        ptomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work + 200000000 * S_base ^ D_work := by
      have htr : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2} (U : ℝ),
          Q₁ = Q₂ → (∀ x, (Q₂.transcriptWork x : ℝ) ≤ U) → ∀ y, (Q₁.transcriptWork y : ℝ) ≤ U := by
        intro Q₁ Q₂ U hQ hU y; subst hQ; exact hU y
      exact htr _ hPeq hwk_mapped t
    have hprep_mul : ((P_rec.prepGatesPerCopyOf runs + P_rec.prepOraclesPerCopyOf runs +
          P_rec.prepBitOpsPerCopyOf runs : ℕ) : ℝ) * ((P_rec.stage2CostedOf runs).transcriptCopies t : ℝ) ≤
        50000000 * ptomo.constC * S_base ^ D_work := by
      have h1 := mul_le_mul hprep_S hcp_t (Nat.cast_nonneg _) (by positivity)
      have hS8 := hS_mono 8 hD_ge8
      have hring : ∀ (c s : ℝ), 96 * s ^ 2 * (501126 * c * s ^ 6) = 48108096 * c * s ^ 8 := fun c s => by ring
      rw [hring ptomo.constC S_base] at h1
      have h2 : 48108096 * ptomo.constC * S_base ^ 8 ≤ 50000000 * ptomo.constC * S_base ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ptomo.constC_pos.le) (pow_nonneg hS0 8)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hS8 (by have := ptomo.constC_pos; positivity))
    have hC_ge : 30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work +
        50000000 * ptomo.constC + ptomo.timeConst * (24 : ℝ) ^ D_work + 200000000 ≤ C_work :=
      l1_Cwork_ge ptomo.constC_pos ptomo.timeConst_pos sk.constC_pos h24D le_rfl le_rfl le_rfl
    have hsum_le : ((P_rec.stage1Gates + P_rec.stage1OracleCalls + P_rec.stage1BitOps : ℕ) : ℝ) +
        ((P_rec.prepGatesPerCopyOf runs + P_rec.prepOraclesPerCopyOf runs +
          P_rec.prepBitOpsPerCopyOf runs : ℕ) : ℝ) * ((P_rec.stage2CostedOf runs).transcriptCopies t : ℝ) +
        ((P_rec.stage2CostedOf runs).transcriptWork t : ℝ) ≤
        (30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work +
          50000000 * ptomo.constC + ptomo.timeConst * (24 : ℝ) ^ D_work + 200000000) * S_base ^ D_work := by
      linarith only [hst1_D, hprep_mul, hwk_t]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hC_ge hSD0)

private lemma pauliRecycledProto_accuracy (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ptomo := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
    let m_grid := contGridBits inp
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample m_grid c).val) (ramUnifBitWordDist m_grid)
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 300000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    let P_rec := pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P
    let U_evol := unitaryEvol H₀ inp.T * U_ref
    let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
    let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
    let E := (MState.pure ψ).exp_val H
    let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    let x := max 1 (Δ * inp.T / inp.eps)
    let contTarget := contTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T (MState.pure ψ)
    1 - inp.delta ≤ probEvent (P_rec.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
      (P_rec.actualOracleCalls τ : ℝ) ≤
        (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
          paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
      (P_rec.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      (∀ b : Fin B_tied, |P_rec.output τ b - contTarget b| ≤ inp.eps)) := by
  intro ptomo m_grid V_grid hV_grid p_grid d₀ D_work C_work S_base P_rec U_evol hU_evol ψ E Δ x contTarget
  have hwork_all := pauliRecycledProto_actualWork sk (a_H := a_H) hM inp hV hA_le P
  have hQ_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    change ‖pauliMat (P j)‖ ≤ 1
    exact unitary_opNorm_le_one (pauliMat_unitary (P j))
  have hp_grid_eq : p_grid = finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) :=
    (ramDyadicTimeGridSample_spec m_grid).1
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let p_qft := l1QftPrec inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  have hd0_eq : (pauliCommMatrix liftedP).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedP, d₀]; rw [hcomm]
  have hAA := grover_residual_aa_identity H hV.lam_pos U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ inp.lam := hAA.2.1.2.2.1
  set t := Real.arcsin (Δ / inp.lam) / Real.pi
  have hQPE := grover_qpe_calibration H hV.lam_pos hA_le hV.delta_pos U_H hBE_H ψ
  let dMedOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → BitWord (m_bits + 1) :=
    fun runs => (ramFoldedMedian m_bits k_med runs).val
  let Good : P_rec.CalRuns → Prop := fun runs =>
    |(wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits - t| ≤ 1 / (1024 * inp.A)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_rec.m_bits P_rec.k_med ψ) (fun runs => ¬ Good runs) ≤
      inp.delta / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hmed_eq := (ramFoldedMedian_val m_bits k_med runs).2
    dsimp only [Good, dMedOf] at hng
    rw [hmed_eq] at hng
    exact lt_of_not_ge hng
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hlog4 := l1_paperLog_M_div_delta4 hM hV.delta_pos hV.delta_lt_half
  have hst1_orac_dom : (P_rec.stage1OracleCalls : ℝ) ≤
      2200000 * inp.beta ^ 5 * inp.L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) := by
    have h1 := recycled_stage1_oracles_le hM hA_le hV.A_eq hV.delta_pos hV.delta_lt_half
    have hmul1 : 1 ≤ inp.beta ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV.beta_ge1) (one_le_pow₀ hx_ge1))
        (paperLog_ge_one _)
    have hbase : 0 ≤ 2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta) := by
      have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
    have hst1_eq : (P_rec.stage1OracleCalls : ℝ) =
        (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ) := rfl
    rw [hst1_eq]
    calc (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ)
        ≤ 2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta) := h1
      _ ≤ (2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta)) *
          (inp.beta ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ))) :=
          le_mul_of_one_le_right hbase hmul1
      _ = 2200000 * inp.beta ^ 5 * inp.L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) := by ring
  have hpqft_err : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
    have hce : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤ (2 : ℝ) ^ p_qft := by
      have h1 : Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) ≤ 2 ^ p_qft :=
        (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p_qft := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ h2p]
    have hmul : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ inp.delta * (2 : ℝ) ^ p_qft := by
      have := (div_le_iff₀ hV.delta_pos).mp hce; linarith only [this]
    have hcast : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) = (((2 * k_med + 1) * m_bits : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith only [hmul, hcast]
  refine recycled_runLaw_probEvent_ge P_rec U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid _ hV.delta_pos ?_
    (by simp only [P_rec, pauliRecycledProto, ↓reduceIte]; exact hpqft_err)
  refine recycled_idealLaw_probEvent_ge P_rec rfl U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid
    Good _ hcal_fail fun runs hgood => ?_
  have hd_le_half : (wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2 :=
    ramFoldedMedian_div_le_half m_bits k_med runs
  have hm_ge : 8192 * inp.A ≤ (2 : ℝ) ^ m_bits := by
    have h1 : Nat.ceil (8192 * inp.A) ≤ 2 ^ m_bits := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  by_cases hst : (ramCheckStage1Stop inp m_bits (dMedOf runs)).val = true
  · have hstop : inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4 := by
      have hval := ramCheckStage1Stop_val inp hV m_bits (dMedOf runs)
      exact of_decide_eq_true (hval.symm.trans hst)
    have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.halt (B := 2) (d := QubitVec (n + 1))
        (fun _ : Fin B_tied => (0 : ℝ))
        ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
         (ramCheckStage1Stop inp m_bits (dMedOf runs)).cost.totalOps) 0 := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_left_iff.mpr fun h => absurd hst h
    have htr_halt : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2},
        Q₁ = Q₂ →
        (∀ x, Q₂.transcriptCopies x = 0 ∧ Q₂.transcriptOracleCalls x = 0 ∧ ∀ b, Q₂.transcriptOut x b = 0) →
        ∀ y, Q₁.transcriptCopies y = 0 ∧ Q₁.transcriptOracleCalls y = 0 ∧ ∀ b, Q₁.transcriptOut y b = 0 := by
      intro Q₁ Q₂ hQ h0 y; subst hQ; exact h0 y
    have hall_halt : ∀ t : (P_rec.stage2CostedOf runs).Transcript,
        (P_rec.actualOracleCalls ⟨runs, t⟩ : ℝ) ≤
          (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
        (P_rec.actualWork ⟨runs, t⟩ : ℝ) ≤ C_work * S_base ^ D_work ∧
        (∀ b : Fin B_tied, |P_rec.output ⟨runs, t⟩ b - contTarget b| ≤ inp.eps) := by
      intro t
      rcases htr_halt hPeq (fun x => by cases x; exact ⟨rfl, rfl, fun _ => rfl⟩) t with ⟨hcp0, hoc0, hout0⟩
      refine ⟨?_, hwork_all _, fun b => ?_⟩
      · have hor_eq : P_rec.actualOracleCalls ⟨runs, t⟩ = P_rec.stage1OracleCalls := by
          change P_rec.stage1OracleCalls + P_rec.prepOraclesPerCopyOf runs *
            CostedBatchProtocol.transcriptCopies (B := 2) (P := P_rec.stage2CostedOf runs) t +
            CostedBatchProtocol.transcriptOracleCalls (B := 2) (P := P_rec.stage2CostedOf runs) t = P_rec.stage1OracleCalls
          rw [hcp0, hoc0]; omega
        rw [hor_eq]
        have hcore : 0 ≤ inp.beta ^ 5 * inp.L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) := by
          have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos (2 + (d₀ : ℝ))).le
          have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
        have h1 : 2200000 ≤ 20000000 * (1 + ptomo.constC) := by linarith only [ptomo.constC_pos]
        nlinarith only [hst1_orac_dom, hcore, h1]
      · change |CostedBatchProtocol.transcriptOut (B := 2) (P := P_rec.stage2CostedOf runs) t b - contTarget b| ≤ inp.eps
        rw [hout0 b]
        exact recycled_early_stop_continuous_err_le inp hV H H₀ (fun j => pauliHerm (P j)) hQ_norm ψ hΔ_le hstop hgood b
    rw [probEvent_eq_one_of_forall _ hall_halt]
    linarith only [hV.delta_pos]
  · have hbig : 1 / 4 < inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) := by
      have hval := ramCheckStage1Stop_val inp hV m_bits (dMedOf runs)
      have hne : ¬ (inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4) := fun hle => by
        rw [decide_eq_true hle] at hval; exact hst hval
      linarith only [hne]
    let r := wordToNat (ramLeastOddAmp m_bits (dMedOf runs)).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let sc := (ramComputeClampedScaleAndY inp m_bits (dMedOf runs) k S_trig).val
    let f_clamped := sc.1
    let y := wordToNat sc.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hall := ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits (dMedOf runs) k S_trig
    have hgood_sc := ramComputeClampedScaleAndY_good_err inp hV hA_le m_bits hm_ge (dMedOf runs) hd_le_half hbig hΔ0 hΔ_le hgood
    have hy_ge1 : 1 ≤ y := hall.2.2.2.2.2.1
    have hy_bd : (y : ℝ) ≤ 6 * inp.beta * x := hgood_sc.2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hy_pos])]; linarith only [hy1]
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; rw [one_div, inv_inv]
    have hη_bd : η⁻¹ ≤ 24 * inp.beta * x := by rw [hη_inv]; linarith only [hy_bd]
    have hd_pos : 0 < wordToNat (dMedOf runs) := by
      by_contra h0; push Not at h0
      have h0' : wordToNat (dMedOf runs) = 0 := by omega
      rw [h0', Nat.cast_zero, zero_div, mul_zero] at hbig; norm_num at hbig
    have hr_ceil : r = Nat.ceil ((1 / (4 * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2) :=
      (ramLeastOddAmp_val m_bits (dMedOf runs)).2 hd_pos
    have hprops := calib_least_odd_props hV.eps_pos hV.T_pos hV.beta_ge1 hV.lam_pos hΔ0 hΔ_le hA_le
      (by positivity) hd_le_half hbig
    rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd_c, hsin_kt_c, _, _, _⟩
    have hk_bd : (k : ℝ) ≤ 6 * inp.beta * (inp.L / x) := by dsimp only [k]; rw [hr_ceil]; exact hk_bd_c
    have hsin_kt : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := by dsimp only [k]; rw [hr_ceil]; exact hsin_kt_c
    have hr_P : P_rec.rOf runs = r := by
      dsimp only [P_rec, pauliRecycledProto]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    let ρ_tomo := ampSuffixState U_H hBE_H.1 p_grid V_grid hV_grid r ψ
    have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
        (inp.lam * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
          (negYFlagOp D) = gradDir H (MState.pure ψ) D := fun D => by
      rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
      have hsin_t : Real.sin (Real.pi * t) = Δ / inp.lam := hAA.2.1.2.2.2.2.2
      have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt]
      unfold calibRatio; rw [hsin_t]
      change inp.lam * (Δ / inp.lam / Real.sin (Real.pi * (k : ℝ) * t)) *
        (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
      field_simp [hV.lam_pos.ne', hΔ_pos.ne', hsin_k_ne]
    have hcommon := grad_common_suffix_identity H (MState.pure ψ)
      (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
      (inp.lam * calibRatio k t) inp.T hSigma p_grid V_grid hV_grid
    have hmean : ∀ j : Fin M,
        inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
          (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (pauliHerm (P j)))) =
        inp.T * (inp.lam * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j)))) := fun j => by
      rw [← hp_grid_eq, hcommon (pauliHerm (P j))]
      rw [← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))), liftFlagHerm_negY_pauli (P j)]
      change inp.T * (inp.lam * calibRatio k t) * ρ_tomo.exp_val (-(pauliHerm (liftedP j))) = _
      rw [MState.exp_val, MState.exp_val, inner_neg_right]
    have hmu_le1 : ∀ j : Fin M, |-(ρ_tomo.exp_val (pauliHerm (liftedP j)))| ≤ 1 := fun j => by
      rw [abs_neg]
      exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans
        (unitary_opNorm_le_one (pauliMat_unitary (liftedP j)))
    set rawProt := ptomo.proto hM liftedP η (inp.delta / 4) hη0 hη1
      (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half])
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped true
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits (dMedOf runs)).cost.totalOps +
      (ramLeastOddAmp m_bits (dMedOf runs)).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits (dMedOf runs) k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hPeq : P_rec.stage2CostedOf runs = CostedBatchProtocol.costedMap postProc postOps 0 rawProt := by
      change pauliRecycledStage2 sk hM inp hV hA_le P runs = _
      dsimp only [pauliRecycledStage2]
      exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hacc_raw := ptomo.accuracy_ge hM liftedP η (inp.delta / 4) hη0 hη1
      (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half]) ρ_tomo
    have hacc_mapped : 1 - inp.delta / 4 ≤
        probEvent ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo))
          (fun t => ∀ j : Fin M, |rawProt.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1 j -
            ρ_tomo.exp_val (pauliHerm (liftedP j))| ≤ η) := by
      rw [costedMap_transcriptLaw_probEvent postProc postOps rawProt (AdaptiveBatchProtocol.iidSupply ρ_tomo)
        (fun t₀ => ∀ j : Fin M, |rawProt.transcriptOut t₀ j - ρ_tomo.exp_val (pauliHerm (liftedP j))| ≤ η)]
      exact hacc_raw
    have hmapped_prob : 1 - inp.delta / 4 ≤
        probEvent ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_rec.stage1OracleCalls + (6 * r + 3) * (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies t +
              (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptOracleCalls t : ℕ) : ℝ) ≤
            (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
          (∀ b : Fin B_tied, |(CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptOut t b - contTarget b| ≤ inp.eps)) := by
      refine hacc_mapped.trans (probEvent_mono _ fun t hraw_t => ?_)
      set t₀ := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt
        (fun a => CostedBatchProtocol.halt (postProc a) postOps 0) t).1
      have hcp_eq : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies t = rawProt.transcriptCopies t₀ :=
        costedMap_transcriptCopies_eq postProc postOps rawProt t
      have hoc0 : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptOracleCalls t = 0 := by
        rw [costedMap_transcriptOracleCalls_eq]
        exact ptomo.oracleCalls_eq_zero hM liftedP η (inp.delta / 4) hη0 hη1
          (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half]) t₀
      refine ⟨?_, fun b => ?_⟩
      · have hor_eq : P_rec.stage1OracleCalls + (6 * r + 3) * (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies t +
            (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptOracleCalls t =
            P_rec.stage1OracleCalls + (3 * k) * rawProt.transcriptCopies t₀ := by
          rw [hcp_eq, hoc0]; dsimp only [k]; ring
        rw [hor_eq, Nat.cast_add, Nat.cast_mul]
        have hNt := ptomo.copies_le hM liftedP η (inp.delta / 4) hη0 hη1
          (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half]) t₀
        rw [hd0_eq] at hNt
        have hNt' : (rawProt.transcriptCopies t₀ : ℝ) ≤
            ptomo.constC * (24 * inp.beta * x) ^ 4 * paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / inp.delta)) := by
          have hpow4 : η⁻¹ ^ 4 ≤ (24 * inp.beta * x) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_bd 4
          exact hNt.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 ptomo.constC_pos.le) (paperLog_pos _).le)
            hlog4 (paperLog_pos _).le (by have := ptomo.constC_pos; have := hV.beta_pos; have := (paperLog_pos (2 + (d₀ : ℝ))).le; positivity))
        have h3k : ((3 * k : ℕ) : ℝ) ≤ 18 * inp.beta * (inp.L / x) := by push_cast; linarith only [hk_bd]
        have hst2_orac : ((3 * k : ℕ) : ℝ) * (rawProt.transcriptCopies t₀ : ℝ) ≤
            17915904 * ptomo.constC * inp.beta ^ 5 * inp.L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) := by
          have h1 := mul_le_mul h3k hNt' (Nat.cast_nonneg _) (by have := hV.beta_pos; have := hV.L_pos; positivity)
          have hsimp : ∀ (c b l xv lg1 lg2 : ℝ), xv ≠ 0 →
              18 * b * (l / xv) * (c * (24 * b * xv) ^ 4 * lg1 * (3 * lg2)) =
              17915904 * c * b ^ 5 * l * xv ^ 3 * lg1 * lg2 := fun c b l xv lg1 lg2 hxv => by
            field_simp [hxv]; ring
          exact h1.trans_eq (hsimp ptomo.constC inp.beta inp.L x (paperLog (2 + (d₀ : ℝ))) (paperLog ((M : ℝ) / inp.delta)) (by linarith only [hx_ge1]))
        have hcore : 0 ≤ inp.beta ^ 5 * inp.L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) := by
          have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos (2 + (d₀ : ℝ))).le
          have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
        nlinarith only [hst1_orac_dom, hst2_orac, hcore, ptomo.constC_pos]
      · rw [congrFun (costedMap_transcriptOut_eq postProc postOps rawProt t) b]
        exact recycled_stage2_continuous_err_le inp hV hA_le H H₀ hH₀ (fun j => pauliHerm (P j)) hQ_norm ψ hΔ_le
          m_bits hm_ge (dMedOf runs) hd_le_half hbig hgood true (rawProt.transcriptOut t₀)
          (fun j => -(ρ_tomo.exp_val (pauliHerm (liftedP j)))) hmu_le1 hmean
          (fun j => by
            simp only [↓reduceIte, show -rawProt.transcriptOut t₀ j - -ρ_tomo.exp_val (pauliHerm (liftedP j)) =
              -(rawProt.transcriptOut t₀ j - ρ_tomo.exp_val (pauliHerm (liftedP j))) by ring, abs_neg]
            exact hraw_t j) b
    have htrans : ∀ {Q₁ Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 2},
        Q₁ = Q₂ →
        probEvent (Q₁.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_rec.stage1OracleCalls + (6 * r + 3) * Q₁.transcriptCopies t + Q₁.transcriptOracleCalls t : ℕ) : ℝ) ≤
            (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
          (∀ b : Fin B_tied, |Q₁.transcriptOut t b - contTarget b| ≤ inp.eps)) =
        probEvent (Q₂.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_rec.stage1OracleCalls + (6 * r + 3) * Q₂.transcriptCopies t + Q₂.transcriptOracleCalls t : ℕ) : ℝ) ≤
            (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
          (∀ b : Fin B_tied, |Q₂.transcriptOut t b - contTarget b| ≤ inp.eps)) := by
      intro Q₁ Q₂ hQ; subst hQ; rfl
    have hstage2_eq := htrans hPeq
    rw [hr_P]
    refine (hmapped_prob.trans_eq hstage2_eq.symm).trans (probEvent_mono _ fun t ht => ?_)
    have hprep_eq : P_rec.prepOraclesPerCopyOf runs = 6 * r + 3 := by
      unfold RecycledTwoStageProtocol.prepOraclesPerCopyOf; rw [hr_P]
    refine ⟨?_, hwork_all _, ht.2⟩
    unfold RecycledTwoStageProtocol.actualOracleCalls
    rw [hprep_eq]; exact ht.1

/-- **Corollary L.1 — Pauli Pair-Query Branch with 1-Qubit Recycled Calibration, Computable
    `RAMComp` Controller (NO exact real `sin`), Zero-Table Dyadic Time Grid & Continuous
    `HasDerivAt` Target (`cor_adapt_uccsd_pairs_recycled_continuous`, Items 09 + 10):**
    Under `SolovayKitaevSpec` ONLY, given finite-word `RAMBitModel.RatWord` parameters
    `inp : GradFiniteInput M B_tied w_in`, constructs ONE state-independent
    `RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ)` before seeing `U_ref`, such that:
    1. `runStage1 = !(ramCheckEarlyA inp).val` agrees with `0 < stage1OracleCalls` and
       `0 < stage1LiveQubits`, and pays initial state preparation `2 * (2 * k_med + 1)` on
       every executed Stage 1 repetition;
    2. Across **BOTH** Stage 1 AND Stage 2 on EVERY transcript `τ`:
       - `batchSize τ ≤ 2`,
       - **Joint peak live width `peakLiveQubits τ ≤ 2 * (n + 1) + a_H`** (NEVER `m_bits`!),
       - All-branch polynomial work `actualWork τ ≤ C_work * S_base ^ D_work`;
    3. For EVERY `U_ref ∈ U(2^n)`, the exact continuous-evolution tied derivative `contTarget b`
       satisfies `HasDerivAt ... (contTarget b) 0` for all `b : Fin B_tied`, and with operational
       Born-rule probability `≥ 1 - inp.delta` (using independent per-copy zero-table dyadic
       time sampling `ramDyadicTimeGridSample (contGridBits inp)`):
       - Full executed oracle count `actualOracleCalls τ` (including Stage 1 initial prep +
         reflections + Stage 2 `V_s†`) obeys
         `actualOracleCalls τ ≤ O(β^5 * L * x^3 * paperLog (2 + d₀) * paperLog (M / δ))`,
       - `actualWork τ ≤ C_work * S_base ^ D_work`,
       - `∀ b : Fin B_tied, |output τ b - contTarget b| ≤ inp.eps`! -/
theorem cor_adapt_uccsd_pairs_recycled_continuous (sk : SolovayKitaevSpec)
    {n M a_H B_tied w_in : ℕ} (hM : 2 ≤ M)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n) :
    let ptomo := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
    let m_grid := contGridBits inp
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample m_grid c).val) (ramUnifBitWordDist m_grid)
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 300000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    ∃ P_rec : RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ),
      P_rec.runStage1 = !(ramCheckEarlyA inp).val ∧
      (P_rec.runStage1 = true ↔ 0 < P_rec.stage1OracleCalls) ∧
      (P_rec.runStage1 = true ↔ 0 < P_rec.stage1LiveQubits) ∧
      (P_rec.runStage1 = true → P_rec.stage1InitialPrepCalls = 2 * (2 * P_rec.k_med + 1)) ∧
      (∀ τ : P_rec.Transcript,
        P_rec.batchSize τ ≤ 2 ∧
        P_rec.peakLiveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (P_rec.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let U_evol := unitaryEvol H₀ inp.T * U_ref
        let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
        let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * inp.T / inp.eps)
        let Q : Fin M → HermitianMat (QubitVec n) ℂ := fun j => pauliHerm (P j)
        let contTarget := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
        (∀ b : Fin B_tied,
          let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, inp.betaMat b j • Q j
          let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
          let Uθ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) inp.T * U_ref
          let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
            Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) inp.T) hU_ref
          HasDerivAt (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
            (contTarget b) 0) ∧
        1 - inp.delta ≤ probEvent (P_rec.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
          (P_rec.actualOracleCalls τ : ℝ) ≤
            (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
          (P_rec.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_rec.output τ b - contTarget b| ≤ inp.eps)) := by
  intro ptomo m_grid V_grid hV_grid p_grid d₀ D_work C_work S_base
  have hearly_val := ramCheckEarlyA_val inp hV
  by_cases hA_le : inp.A ≤ 1
  · have hearly_t : (ramCheckEarlyA inp).val = true := by rw [hearly_val, decide_eq_true hA_le]
    have hQ_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
      change ‖pauliMat (P j)‖ ≤ 1
      exact unitary_opNorm_le_one (pauliMat_unitary (P j))
    have hS_ge4 : 4 ≤ S_base := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hpl : 1 ≤ paperLog (1 / inp.delta) := paperLog_ge_one _
      have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
      dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
    have hw_S : (w_in : ℝ) ≤ S_base := by
      dsimp only [S_base]
      have hpl := (paperLog_pos (1 / inp.delta)).le
      have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
      have h1 : (w_in : ℝ) ≤ ((n + a_H + w_in : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left w_in (n + a_H)
      linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
    let P0 := RecycledTwoStageProtocol.constZero sk n a_H (fun _ : Fin B_tied => (0 : ℝ)) (ramCheckEarlyA inp).cost.totalOps
    have hw0 : ∀ τ : P0.Transcript, (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
      rcases τ with ⟨runs, t⟩; cases t
      have heq : P0.actualWork ⟨runs, PUnit.unit⟩ = (ramCheckEarlyA inp).cost.totalOps := by
        change (0 + _ * 0 + 0) + (0 + _ * 0 + 0) + ((ramCheckEarlyA inp).cost.totalOps + 0 * 0 + 0) = _
        omega
      rw [heq]
      have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 300 * (earlyCheckWidth w_in : ℝ) ^ 2 := by
        exact_mod_cast ramCheckEarlyA_totalOps_le inp
      have hW : (earlyCheckWidth w_in : ℝ) ≤ 7 * S_base := by unfold earlyCheckWidth; push_cast; linarith only [hw_S, hS_ge4]
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
      have hD_ge8 : 8 ≤ D_work := le_trans (by omega) (le_max_right _ _)
      have hS2 : S_base ^ 2 ≤ S_base ^ D_work := pow_le_pow_right₀ (by linarith only [hS_ge4]) (by omega)
      have hCw : 14700 ≤ C_work := by
        have hC_ge1 : 1 ≤ 1 + ptomo.constC + ptomo.timeConst := by linarith only [ptomo.constC_pos, ptomo.timeConst_pos]
        have h1sq : (1 : ℝ) ≤ (1 + ptomo.constC + ptomo.timeConst) ^ 2 := one_le_pow₀ hC_ge1
        have hsk1 : (1 : ℝ) ≤ 1 + sk.constC := by linarith only [sk.constC_pos]
        have h24D : (1 : ℝ) ≤ (24 : ℝ) ^ D_work := one_le_pow₀ (by norm_num)
        have hprod : (1 : ℝ) ≤ (1 + ptomo.constC + ptomo.timeConst) ^ 2 * (1 + sk.constC) * (24 : ℝ) ^ D_work :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1sq hsk1) h24D
        have hCdef : C_work = 300000000 * ((1 + ptomo.constC + ptomo.timeConst) ^ 2 * (1 + sk.constC) * (24 : ℝ) ^ D_work) := by
          dsimp only [C_work]; ring
        linarith only [hprod, hCdef]
      have hSD0 : 0 ≤ S_base ^ D_work := pow_nonneg (by linarith only [hS_ge4]) D_work
      have hsqR : 300 * (7 * S_base) ^ 2 = 14700 * S_base ^ 2 := by ring
      nlinarith only [h1, hsq, hsqR, hS2, hCw, hSD0]
    refine ⟨P0, by simp [P0, RecycledTwoStageProtocol.constZero, hearly_t],
      P0.runStage1_iff_stage1OracleCalls_pos, P0.runStage1_iff_stage1LiveQubits_pos,
      fun h => Bool.noConfusion h, fun τ => ⟨by simp [P0, RecycledTwoStageProtocol.constZero, RecycledTwoStageProtocol.batchSize],
        by rw [RecycledTwoStageProtocol.constZero_peakLiveQubits]; omega, hw0 τ⟩,
      fun U_ref hU_ref => ?_⟩
    refine ⟨fun b => contTiedTarget_hasDerivAt H H₀ _ inp.betaMat inp.T U_ref hU_ref b, ?_⟩
    set U_evol := unitaryEvol H₀ inp.T * U_ref
    have hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
    set ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
    have hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam :=
      (grover_residual_aa_identity H hV.lam_pos U_H hBE_H ψ).2.1.2.2.1
    have hgood_all : ∀ τ : P0.Transcript,
        (P0.actualOracleCalls τ : ℝ) ≤
          (20000000 * (1 + ptomo.constC)) * inp.beta ^ 5 * inp.L *
            max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / inp.delta) ∧
        (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
        (∀ b : Fin B_tied, |P0.output τ b - contTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps) := by
      intro τ
      refine ⟨?_, hw0 τ, fun b => ?_⟩
      · rw [RecycledTwoStageProtocol.constZero_actualOracleCalls, Nat.cast_zero]
        have := ptomo.constC_pos; have := hV.beta_pos; have := hV.L_pos
        have := (paperLog_pos (2 + (d₀ : ℝ))).le; have := (paperLog_pos ((M : ℝ) / inp.delta)).le
        have : (0 : ℝ) ≤ max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) :=
          le_trans zero_le_one (le_max_left _ _)
        positivity
      · rw [congrFun (RecycledTwoStageProtocol.constZero_output _ _ _ _ _ τ) b, zero_sub, abs_neg]
        have habs := cont_tied_abs_le_of_Delta H H₀ (fun j => pauliHerm (P j)) hQ_norm inp.betaMat hV.T_pos hV.beta_row ψ b
        have hβTlam : inp.beta * inp.T * inp.lam ≤ inp.eps / 2 := by
          rw [hV.A_eq] at hA_le; unfold GradFiniteInput.L at hA_le
          have hdiv : (2 * inp.beta * inp.T * inp.lam) / inp.eps ≤ 1 := by
            have heq : 2 * inp.beta * (inp.lam * inp.T / inp.eps) = (2 * inp.beta * inp.T * inp.lam) / inp.eps := by ring
            linarith only [hA_le, heq]
          have hmul := (div_le_iff₀ hV.eps_pos).mp hdiv
          linarith only [hmul]
        calc |contTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T (MState.pure ψ) b|
            ≤ inp.beta * inp.T * vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := habs
          _ ≤ inp.beta * inp.T * inp.lam := mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg hV.beta_pos.le hV.T_pos.le)
          _ ≤ inp.eps / 2 := hβTlam
          _ ≤ inp.eps := by linarith only [hV.eps_pos]
    have h1 : probEvent (P0.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) _ = 1 :=
      probEvent_eq_one_of_forall _ hgood_all
    rw [h1]; linarith only [hV.delta_pos]
  · push Not at hA_le
    have hearly_f : (ramCheckEarlyA inp).val = false := by rw [hearly_val, decide_eq_false (not_le.mpr hA_le)]
    let P_rec := pauliRecycledProto sk (a_H := a_H) hM inp hV hA_le P
    exact ⟨P_rec, by simp [P_rec, pauliRecycledProto, hearly_f],
      P_rec.runStage1_iff_stage1OracleCalls_pos, P_rec.runStage1_iff_stage1LiveQubits_pos,
      fun _ => rfl,
      fun τ => ⟨le_rfl, pauliRecycledProto_peakLiveQubits sk hM inp hV hA_le P τ,
        pauliRecycledProto_actualWork sk hM inp hV hA_le P τ⟩,
      fun U_ref hU_ref =>
        ⟨fun b => contTiedTarget_hasDerivAt H H₀ _ inp.betaMat inp.T U_ref hU_ref b,
         pauliRecycledProto_accuracy sk hM inp hV hA_le H H₀ hH₀ U_H hBE_H P U_ref hU_ref⟩⟩

end ContinuousPauliHeadline

/-! ## Section 3: Headline Theorem 2 — General Fresh & Retained Branches (Items 09 + 10) -/

section ContinuousGeneralHeadline

private lemma generalRecycledRawExists (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (runs : Fin (2 * l1MedReps inp + 1) → Fin (2 ^ l1CalibBits inp)) :
    let gtomo := generalTomoCompiledFullOracle sk
    let m_bits := l1CalibBits inp
    let k_med := l1MedReps inp
    let S_trig := calibTrigPrec m_bits
    let p_copy : ℕ := if isFresh then 5 else 4
    let p_batch : ℕ := if isFresh then 2 else 4
    let liftedO : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
    let d_med := (ramFoldedMedian m_bits k_med runs).val
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let y := wordToNat (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    ∃ (B : ℕ) (rawProt : CostedBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) B),
      (B : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ p_batch ∧
      (∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptCopies t₀ : ℝ) ≤
          gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / (inp.delta / 4))) ∧
      (isFresh = true → ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptPeakQubits t₀ : ℝ) ≤
          gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
      (∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptWork t₀ : ℝ) ≤
          gtomo.timeConst * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S_Q : ℝ) + η⁻¹ + paperLog (1 / (inp.delta / 4))) ^ gtomo.polyDeg) ∧
      (∀ ρ : MState (QubitVec (n + 1)),
        1 - inp.delta / 4 ≤ probEvent (rawProt.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun t₀ =>
          ∀ j : Fin M, |rawProt.transcriptOut t₀ j - ρ.exp_val (liftedO j)| ≤ η)) := by
  intro gtomo m_bits k_med S_trig p_copy p_batch liftedO d_med r k y η
  have hliftedO_norm : ∀ j, ‖(liftedO j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le (Q j))).trans (hQ j)
  let liftedU : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hliftedBE : ∀ j, IsBlockEncoding (liftedU j) (liftedO j).mat 1 0 :=
    fun j => liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hy_ge1 : 1 ≤ y := (ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits d_med k S_trig).2.2.2.2.2.1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by
    dsimp only [η]; have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
    rw [div_lt_one (by linarith only [hy_pos])]; linarith only [hy1]
  cases isFresh
  · rcases gtomo.estimateRetainedCompiledFull (n + 1) M a_Q S_Q hM hSQ liftedO hliftedO_norm
        liftedU hliftedBE η (inp.delta / 4) hη0 hη1 (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half]) with
      ⟨B, rawProt, hB, hN, hW, hA_t⟩
    exact ⟨B, rawProt, hB, hN, fun h => Bool.noConfusion h, hW, hA_t⟩
  · rcases gtomo.estimateFreshCompiledFull (n + 1) M a_Q S_Q hM hSQ liftedO hliftedO_norm
        liftedU hliftedBE η (inp.delta / 4) hη0 hη1 (by linarith only [hV.delta_pos]) (by linarith only [hV.delta_lt_half]) with
      ⟨B, rawProt, hB, hN, hPk, hW, hA_t⟩
    exact ⟨B, rawProt, hB, hN, fun _ => hPk, hW, hA_t⟩

private def generalRecycledBatchOf (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (runs : Fin (2 * l1MedReps inp + 1) → Fin (2 ^ l1CalibBits inp)) : ℕ :=
  if (ramCheckStage1Stop inp (l1CalibBits inp) (ramFoldedMedian (l1CalibBits inp) (l1MedReps inp) runs).val).val = true then 0
  else (generalRecycledRawExists sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).choose

private def generalRecycledStage2 (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (runs : Fin (2 * l1MedReps inp + 1) → Fin (2 ^ l1CalibBits inp)) :
    CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ)
      (generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs) :=
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  if hst : (ramCheckStage1Stop inp m_bits d_med).val = true then
    have hBeq : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs = 0 := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_left_iff.mpr fun h => absurd hst h
    cast (congrArg (CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ)) hBeq.symm)
      (CostedBatchProtocol.halt (B := 0) (d := QubitVec (n + 1)) (fun _ : Fin B_tied => (0 : ℝ))
        ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
         (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) 0)
  else
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let f_clamped := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.1
    let rawProt := (generalRecycledRawExists sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).choose_spec.choose
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped false
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hBeq : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs =
        (generalRecycledRawExists sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).choose := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    cast (congrArg (CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ)) hBeq.symm)
      (CostedBatchProtocol.costedMap postProc postOps 0 rawProt)

private def generalRecycledProto (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_H a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0) :
    RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ) where
  m_bits := l1CalibBits inp
  k_med := l1MedReps inp
  p_qft := l1QftPrec inp
  hp_qft := le_max_left _ _
  runStage1 := true
  hrunStage1_false := fun h => Bool.noConfusion h
  stage1BitOps := (ramCheckEarlyA inp).cost.totalOps +
    (2 * l1MedReps inp + 1) * l1CalibBits inp * sk.bitOps 1 (l1QftPrec inp)
  rOf := fun runs =>
    if (ramCheckStage1Stop inp (l1CalibBits inp) (ramFoldedMedian (l1CalibBits inp) (l1MedReps inp) runs).val).val then 0
    else wordToNat (ramLeastOddAmp (l1CalibBits inp) (ramFoldedMedian (l1CalibBits inp) (l1MedReps inp) runs).val).val
  batchOf := generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q
  prepBitOpsPerCopyOf := fun _ => contGridBits inp
  stage2CostedOf := generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q

private lemma generalRecycledProto_actualWork (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_H a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0) :
    let gtomo := generalTomoCompiledFullOracle sk
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 300000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + S_Q + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    ∀ τ : (generalRecycledProto sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q).Transcript,
      ((generalRecycledProto sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q).actualWork τ : ℝ) ≤
        C_work * S_base ^ D_work := by
  intro gtomo D_work C_work S_base
  let P_gen := generalRecycledProto sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q
  let m_grid := contGridBits inp
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let p_copy : ℕ := if isFresh then 5 else 4
  have hS_ge4 : 4 ≤ S_base := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpl : 1 ≤ paperLog (1 / inp.delta) := paperLog_ge_one _
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge4]
  have hS0 : 0 ≤ S_base := by linarith only [hS_ge4]
  have hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    have h1 : ((n + a_H : ℕ) : ℝ) ≤ ((n + a_H + S_Q + w_in : ℕ) : ℝ) := by exact_mod_cast (by omega : n + a_H ≤ n + a_H + S_Q + w_in)
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hn_S : (n : ℝ) ≤ S_base := le_trans (by exact_mod_cast Nat.le_add_right n a_H) hna_S
  have hSQ_S : (S_Q : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    have h1 : (S_Q : ℝ) ≤ ((n + a_H + S_Q + w_in : ℕ) : ℝ) := by exact_mod_cast (by omega : S_Q ≤ n + a_H + S_Q + w_in)
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hw_S : (w_in : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    have h1 : (w_in : ℝ) ≤ ((n + a_H + S_Q + w_in : ℕ) : ℝ) := by exact_mod_cast (by omega : w_in ≤ n + a_H + S_Q + w_in)
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hM_S : (M : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
  have hBt_S : (B_tied : ℝ) ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) M]
  have h1βL_S : 1 + inp.beta * inp.L ≤ S_base := by
    dsimp only [S_base]
    have hpl := (paperLog_pos (1 / inp.delta)).le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hδ_S : paperLog (1 / inp.delta) ≤ S_base := by
    dsimp only [S_base]
    have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hpar := recycled_sbase_param_bounds inp hV hS_ge4 hw_S hM_S h1βL_S hδ_S
  have hmg_S : (m_grid : ℝ) ≤ 5 * S_base := hpar.1
  have hD_ge10 : 10 ≤ D_work := le_trans (by omega) (le_max_right _ _)
  have hD_sk3 : sk.polyDeg + 3 ≤ D_work := le_trans (by omega) (le_max_right _ _)
  have hD_gt : gtomo.polyDeg ≤ D_work := le_max_left _ _
  have h24D : (1 : ℝ) ≤ (24 : ℝ) ^ D_work := one_le_pow₀ (by norm_num)
  have hS_mono : ∀ d : ℕ, d ≤ D_work → S_base ^ d ≤ S_base ^ D_work := fun d hd => pow_le_pow_right₀ hS1 hd
  have hSD0 : 0 ≤ S_base ^ D_work := pow_nonneg hS0 D_work
  have hlogM_S : paperLog (M : ℝ) ≤ S_base :=
    (paperLog_le_self (by exact_mod_cast (show 1 ≤ M by omega))).trans hM_S
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hlog4Mδ_S := l1_paperLog_M_div_delta4_S hM hV.delta_pos hV.delta_lt_half hS_ge4 hM_S hδ_S
  have hst1_wk := recycled_stage1_and_ctrl_work_le sk inp hV hS_ge4 hna_S hw_S hM_S h1βL_S hδ_S rfl rfl rfl
  have hst1_D : ((P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps : ℕ) : ℝ) ≤
      30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work * S_base ^ D_work := by
    have h12_24 : (12 : ℝ) ^ sk.polyDeg ≤ (24 : ℝ) ^ D_work :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (12 : ℝ) ≤ 24) sk.polyDeg).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hS_d := hS_mono (sk.polyDeg + 3) hD_sk3
    have hc0 : 0 ≤ 30000000 * (1 + sk.constC) := by have := sk.constC_pos; positivity
    have h2 : 30000000 * (1 + sk.constC) * (12 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) ≤
        30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work * S_base ^ D_work := by
      rw [mul_assoc (30000000 * (1 + sk.constC)), mul_assoc (30000000 * (1 + sk.constC))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h12_24 hS_d (pow_nonneg hS0 _) (by positivity)) hc0
    exact hst1_wk.trans h2
  rintro ⟨runs, t⟩
  let d_med := (ramFoldedMedian m_bits k_med runs).val
  have hbr := recycled_branch_ctrl_ops_le inp hV hS_ge4 hw_S hM_S hBt_S h1βL_S hδ_S rfl rfl runs
  have hwk_eq : P_gen.actualWork ⟨runs, t⟩ =
      (P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps) +
      (P_gen.prepGatesPerCopyOf runs + P_gen.prepOraclesPerCopyOf runs + P_gen.prepBitOpsPerCopyOf runs) *
        (P_gen.stage2CostedOf runs).transcriptCopies t +
      (P_gen.stage2CostedOf runs).transcriptWork t := by
    unfold RecycledTwoStageProtocol.actualWork RecycledTwoStageProtocol.actualGates
      RecycledTwoStageProtocol.actualOracleCalls RecycledTwoStageProtocol.actualBitOps
      CostedBatchProtocol.transcriptWork
    ring
  rw [hwk_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
  by_cases hst : (ramCheckStage1Stop inp m_bits d_med).val = true
  · have hB0 : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs = 0 := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_left_iff.mpr fun h => absurd hst h
    have hPeq : HEq (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs)
        (CostedBatchProtocol.halt (B := 0) (d := QubitVec (n + 1)) (fun _ : Fin B_tied => (0 : ℝ))
          ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
           (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) 0) := by
      dsimp only [generalRecycledStage2]
      split
      · exact cast_heq _ _
      · exact absurd hst ‹_›
    have hcp0 : (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t = 0 := by
      have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
          (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂),
          HEq Q₁ Q₂ → (∀ x, Q₂.transcriptCopies x = 0) → ∀ y, Q₁.transcriptCopies y = 0 := by
        intro B₁ B₂ hB Q₁ Q₂ hQ h0 y; subst hB; cases hQ; exact h0 y
      exact htr hB0 _ _ hPeq (fun x => by cases x; rfl) t
    have hwk0 : (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptWork t =
        (ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps := by
      have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
          (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂) (v : ℕ),
          HEq Q₁ Q₂ → (∀ x, Q₂.transcriptWork x = v) → ∀ y, Q₁.transcriptWork y = v := by
        intro B₁ B₂ hB Q₁ Q₂ v hQ hv y; subst hB; cases hQ; exact hv y
      exact htr hB0 _ _ ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps) hPeq (fun x => by
        cases x; change 0 + 0 + _ = _; simp only [Nat.zero_add]; rfl) t
    change ((P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps : ℕ) : ℝ) +
      _ * ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t : ℝ) +
      ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptWork t : ℝ) ≤ _
    rw [hcp0, hwk0, Nat.cast_zero, mul_zero, add_zero]
    have hS3 := hS_mono 3 (by omega)
    have hbr1 : (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
        (ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℕ) : ℝ) ≤ 100000 * S_base ^ D_work :=
      hbr.1.trans (mul_le_mul_of_nonneg_left hS3 (by norm_num))
    have hC_ge := l1_Cwork_ge gtomo.constC_pos gtomo.timeConst_pos sk.constC_pos h24D
      (k1 := 30000000) (k2 := 0) (k3 := 100000) (by norm_num) (by norm_num) (by norm_num)
    have hcoef : 30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work + 100000 ≤ C_work := by
      dsimp only [C_work]
      have htd0 : 0 ≤ gtomo.timeConst * (24 : ℝ) ^ D_work := by have := gtomo.timeConst_pos; positivity
      linarith only [hC_ge, htd0]
    have hsum : ((P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps : ℕ) : ℝ) +
        (((ramFoldedMedian m_bits k_med runs).cost.totalOps +
          (ramCheckStage1Stop inp m_bits d_med).cost.totalOps : ℕ) : ℝ) ≤
        (30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work + 100000) * S_base ^ D_work := by
      linarith only [hst1_D, hbr1]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef hSD0)
  · have hbig : 1 / 4 < inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) := by
      have hval := ramCheckStage1Stop_val inp hV m_bits d_med
      have hne : ¬ (inp.A * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4) := fun hle => by
        rw [decide_eq_true hle] at hval; exact hst hval
      linarith only [hne]
    let r := wordToNat (ramLeastOddAmp m_bits d_med).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let f_clamped := (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.1
    let y := wordToNat (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).val.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hall := ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits d_med k S_trig
    have hy_ge1 : 1 ≤ y := hall.2.2.2.2.2.1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hy_le : (y : ℝ) ≤ 2 * inp.A + 1 := hall.2.2.2.2.2.2
    have hA_le2S : inp.A ≤ 2 * S_base := by rw [hV.A_eq]; linarith only [h1βL_S]
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; rw [one_div, inv_inv]
    have hη_S : η⁻¹ ≤ 17 * S_base := by rw [hη_inv]; linarith only [hy_le, hA_le2S, hS_ge4]
    have hr_eq : P_gen.rOf runs = r := by
      dsimp only [P_gen, generalRecycledProto]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hd_pos : 0 < wordToNat d_med := by
      by_contra h0; push Not at h0
      have h0' : wordToNat d_med = 0 := by omega
      rw [h0', Nat.cast_zero, zero_div, mul_zero] at hbig; norm_num at hbig
    have hk_S : (k : ℝ) ≤ 6 * S_base := by
      have hrc := (ramLeastOddAmp_val m_bits d_med).2 hd_pos
      have ht_pos : (0 : ℝ) < (wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits := by
        have : (0 : ℝ) < (wordToNat d_med : ℝ) := Nat.cast_pos.mpr hd_pos; positivity
      have hdiv_lt : 1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) < inp.A := by
        rw [div_lt_iff₀ (by positivity)]; linarith only [hbig]
      have hr_le : (r : ℝ) ≤ (inp.A + 1) / 2 := by
        change (wordToNat (ramLeastOddAmp m_bits d_med).val : ℝ) ≤ _
        rw [hrc]
        by_cases h0 : (1 / (4 * ((wordToNat d_med : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2 ≤ 0
        · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]; have := hV.A_pos; positivity
        · push Not at h0; linarith only [Nat.ceil_lt_add_one h0.le, hdiv_lt]
      have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      linarith only [hcast, hr_le, hA_le2S, hS_ge4]
    have hprep_S : ((P_gen.prepGatesPerCopyOf runs + P_gen.prepOraclesPerCopyOf runs +
        P_gen.prepBitOpsPerCopyOf runs : ℕ) : ℝ) ≤ 96 * S_base ^ 2 := by
      unfold RecycledTwoStageProtocol.prepGatesPerCopyOf RecycledTwoStageProtocol.prepOraclesPerCopyOf
      rw [hr_eq]
      change ((1 + 12 * r * (n + a_H + 1) + (6 * r + 3) + m_grid : ℕ) : ℝ) ≤ 96 * S_base ^ 2
      have hr_S : (r : ℝ) ≤ 3 * S_base := by
        have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
        linarith only [hcast, hk_S]
      have hna1 : ((n + a_H : ℕ) : ℝ) + 1 ≤ 2 * S_base := by linarith only [hna_S, hS_ge4]
      have h12 : 12 * (r : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤ (36 * S_base) * (2 * S_base) :=
        mul_le_mul (by linarith only [hr_S]) hna1 (by positivity) (by linarith only [hS0])
      have hcast : ((1 + 12 * r * (n + a_H + 1) + (6 * r + 3) + m_grid : ℕ) : ℝ) =
          1 + 12 * (r : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) + (6 * (r : ℝ) + 3) + (m_grid : ℝ) := by
        push_cast; ring
      rw [hcast]
      nlinarith only [h12, hr_S, hmg_S, hS_ge4]
    let hraw := generalRecycledRawExists sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs
    let B := hraw.choose
    let rawProt := hraw.choose_spec.choose
    have hspec := hraw.choose_spec.choose_spec
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped false
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits d_med).cost.totalOps +
      (ramLeastOddAmp m_bits d_med).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits d_med k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hBeq : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs = B := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hPeq : HEq (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs)
        (CostedBatchProtocol.costedMap postProc postOps 0 rawProt) := by
      dsimp only [generalRecycledStage2]
      split
      · exact absurd ‹_› hst
      · exact cast_heq _ _
    have hcp_mapped : ∀ x : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).Transcript,
        ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies x : ℝ) ≤
          867 * gtomo.constC * S_base ^ 8 := fun x => by
      rw [costedMap_transcriptCopies_eq]
      set t₀ := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ x).1
      have h0 := hspec.2.1 t₀
      have hpow2 : η⁻¹ ^ 2 ≤ (17 * S_base) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_S 2
      have hlp5 : (paperLog (M : ℝ)) ^ p_copy ≤ S_base ^ 5 := by
        have h1 : (paperLog (M : ℝ)) ^ p_copy ≤ (paperLog (M : ℝ)) ^ 5 :=
          pow_le_pow_right₀ hlogM_ge1 (by dsimp only [p_copy]; cases isFresh <;> decide)
        exact h1.trans (pow_le_pow_left₀ (paperLog_pos _).le hlogM_S 5)
      have h1 : gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / (inp.delta / 4)) ≤
          gtomo.constC * (17 * S_base) ^ 2 * S_base ^ 5 * (3 * S_base) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 gtomo.constC_pos.le) hlp5
            (pow_nonneg (paperLog_pos _).le _) (mul_nonneg gtomo.constC_pos.le (pow_nonneg (by linarith only [hS0]) 2)))
          hlog4Mδ_S (paperLog_pos _).le
          (mul_nonneg (mul_nonneg gtomo.constC_pos.le (pow_nonneg (by linarith only [hS0]) 2)) (pow_nonneg hS0 5))
      have hring : ∀ (c s : ℝ), c * (17 * s) ^ 2 * s ^ 5 * (3 * s) = 867 * c * s ^ 8 := fun c s => by ring
      exact (h0.trans h1).trans_eq (hring gtomo.constC S_base)
    have hwk_mapped : ∀ x : (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).Transcript,
        ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptWork x : ℝ) ≤
          gtomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work + 200000000 * S_base ^ D_work := fun x => by
      rw [costedMap_transcriptWork_eq, Nat.cast_add]
      set t₀ := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ x).1
      have h0 := hspec.2.2.2.1 t₀
      have h1 := l1_tomo_work_poly_le (extra := S_Q) (deg := gtomo.polyDeg) hS_ge4 gtomo.timeConst_pos.le
        hV.delta_pos hV.delta_lt_half hη0
        hn_S hM_S hSQ_S hη_S hδ_S h0
      have h24 : (24 : ℝ) ^ gtomo.polyDeg ≤ (24 : ℝ) ^ D_work := pow_le_pow_right₀ (by norm_num) hD_gt
      have hSd := hS_mono gtomo.polyDeg hD_gt
      have h1' : (rawProt.transcriptWork t₀ : ℝ) ≤ gtomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work := by
        have h2 : gtomo.timeConst * (24 : ℝ) ^ gtomo.polyDeg * S_base ^ gtomo.polyDeg ≤
            gtomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work := by
          rw [mul_assoc gtomo.timeConst, mul_assoc gtomo.timeConst]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h24 hSd (pow_nonneg hS0 _) (by positivity)) gtomo.timeConst_pos.le
        exact h1.trans h2
      have h2' : (postOps : ℝ) ≤ 200000000 * S_base ^ D_work :=
        (hbr.2 hbig).trans (mul_le_mul_of_nonneg_left (hS_mono 4 (by omega)) (by norm_num))
      linarith only [h1', h2']
    have hcp_t : ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t : ℝ) ≤
        867 * gtomo.constC * S_base ^ 8 := by
      have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
          (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂) (U : ℝ),
          HEq Q₁ Q₂ → (∀ x, (Q₂.transcriptCopies x : ℝ) ≤ U) → ∀ y, (Q₁.transcriptCopies y : ℝ) ≤ U := by
        intro B₁ B₂ hB Q₁ Q₂ U hQ hU y; subst hB; cases hQ; exact hU y
      exact htr hBeq _ _ _ hPeq hcp_mapped t
    have hwk_t : ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptWork t : ℝ) ≤
        gtomo.timeConst * (24 : ℝ) ^ D_work * S_base ^ D_work + 200000000 * S_base ^ D_work := by
      have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
          (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂) (U : ℝ),
          HEq Q₁ Q₂ → (∀ x, (Q₂.transcriptWork x : ℝ) ≤ U) → ∀ y, (Q₁.transcriptWork y : ℝ) ≤ U := by
        intro B₁ B₂ hB Q₁ Q₂ U hQ hU y; subst hB; cases hQ; exact hU y
      exact htr hBeq _ _ _ hPeq hwk_mapped t
    have hprep_mul : ((P_gen.prepGatesPerCopyOf runs + P_gen.prepOraclesPerCopyOf runs +
          P_gen.prepBitOpsPerCopyOf runs : ℕ) : ℝ) *
        ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t : ℝ) ≤
        85000 * gtomo.constC * S_base ^ D_work := by
      have h1 := mul_le_mul hprep_S hcp_t (Nat.cast_nonneg _) (by positivity)
      have hS10 := hS_mono 10 hD_ge10
      have hring : ∀ (c s : ℝ), 96 * s ^ 2 * (867 * c * s ^ 8) = 83232 * c * s ^ 10 := fun c s => by ring
      rw [hring gtomo.constC S_base] at h1
      have h2 : 83232 * gtomo.constC * S_base ^ 10 ≤ 85000 * gtomo.constC * S_base ^ 10 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) gtomo.constC_pos.le) (pow_nonneg hS0 10)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hS10 (by have := gtomo.constC_pos; positivity))
    have hC_ge : 30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work +
        85000 * gtomo.constC + gtomo.timeConst * (24 : ℝ) ^ D_work + 200000000 ≤ C_work :=
      l1_Cwork_ge gtomo.constC_pos gtomo.timeConst_pos sk.constC_pos h24D le_rfl (by norm_num) le_rfl
    change ((P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps : ℕ) : ℝ) +
      ((P_gen.prepGatesPerCopyOf runs + P_gen.prepOraclesPerCopyOf runs + P_gen.prepBitOpsPerCopyOf runs : ℕ) : ℝ) *
        ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t : ℝ) +
      ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptWork t : ℝ) ≤
      C_work * S_base ^ D_work
    have hsum_le : ((P_gen.stage1Gates + P_gen.stage1OracleCalls + P_gen.stage1BitOps : ℕ) : ℝ) +
        ((P_gen.prepGatesPerCopyOf runs + P_gen.prepOraclesPerCopyOf runs + P_gen.prepBitOpsPerCopyOf runs : ℕ) : ℝ) *
          ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptCopies t : ℝ) +
        ((generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs).transcriptWork t : ℝ) ≤
        (30000000 * (1 + sk.constC) * (24 : ℝ) ^ D_work +
          85000 * gtomo.constC + gtomo.timeConst * (24 : ℝ) ^ D_work + 200000000) * S_base ^ D_work := by
      linarith only [hst1_D, hprep_mul, hwk_t]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hC_ge hSD0)

private lemma generalRecycledProto_accuracy (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_H a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid) (hA_le : 1 < inp.A)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let gtomo := generalTomoCompiledFullOracle sk
    let m_grid := contGridBits inp
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample m_grid c).val) (ramUnifBitWordDist m_grid)
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 300000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + S_Q + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    let p_copy : ℕ := if isFresh then 5 else 4
    let p_batch : ℕ := if isFresh then 2 else 4
    let P_gen := generalRecycledProto sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q
    let U_evol := unitaryEvol H₀ inp.T * U_ref
    let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
    let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
    let E := (MState.pure ψ).exp_val H
    let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    let x := max 1 (Δ * inp.T / inp.eps)
    let contTarget := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
    1 - inp.delta ≤ probEvent (P_gen.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
      ((P_gen.stage1OracleCalls +
          P_gen.prepOraclesPerCopyOf τ.1 * (P_gen.stage2CostedOf τ.1).transcriptCopies τ.2 : ℕ) : ℝ) ≤
        (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
          (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
      (P_gen.batchSize τ : ℝ) ≤
        (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ p_batch ∧
      (isFresh = true →
        (P_gen.peakLiveQubits τ : ℝ) ≤
          (576 * (1 + gtomo.constC)) *
            (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
      (P_gen.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      (∀ b : Fin B_tied, |P_gen.output τ b - contTarget b| ≤ inp.eps)) := by
  intro gtomo m_grid V_grid hV_grid p_grid D_work C_work S_base p_copy p_batch P_gen U_evol hU_evol ψ E Δ x contTarget
  have hwork_all := generalRecycledProto_actualWork sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q
  have hp_grid_eq : p_grid = finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) :=
    (ramDyadicTimeGridSample_spec m_grid).1
  let m_bits := l1CalibBits inp
  let k_med := l1MedReps inp
  let p_qft := l1QftPrec inp
  let S_trig := calibTrigPrec m_bits
  let s_out := contOutPrec inp
  let liftedO : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hliftedO_norm : ∀ j, ‖(liftedO j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le (Q j))).trans (hQ j)
  let dMedOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → BitWord (m_bits + 1) :=
    fun runs => (ramFoldedMedian m_bits k_med runs).val
  have hAA := grover_residual_aa_identity H hV.lam_pos U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ inp.lam := hAA.2.1.2.2.1
  set t := Real.arcsin (Δ / inp.lam) / Real.pi
  have hQPE := grover_qpe_calibration H hV.lam_pos hA_le hV.delta_pos U_H hBE_H ψ
  let Good : P_gen.CalRuns → Prop := fun runs =>
    |(wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits - t| ≤ 1 / (1024 * inp.A)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_gen.m_bits P_gen.k_med ψ) (fun runs => ¬ Good runs) ≤
      inp.delta / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hmed_eq := (ramFoldedMedian_val m_bits k_med runs).2
    dsimp only [Good, dMedOf] at hng
    rw [hmed_eq] at hng
    exact lt_of_not_ge hng
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hlog4 := l1_paperLog_M_div_delta4 hM hV.delta_pos hV.delta_lt_half
  have hst1_orac_dom : (P_gen.stage1OracleCalls : ℝ) ≤
      2200000 * inp.beta ^ 3 * inp.L * x * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) := by
    have h1 := recycled_stage1_oracles_le hM hA_le hV.A_eq hV.delta_pos hV.delta_lt_half
    have hmul1 : 1 ≤ inp.beta ^ 2 * x * (paperLog (M : ℝ)) ^ p_copy :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV.beta_ge1) hx_ge1)
        (one_le_pow₀ hlogM_ge1)
    have hbase : 0 ≤ 2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta) := by
      have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
    have hst1_eq : (P_gen.stage1OracleCalls : ℝ) =
        (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ) := rfl
    rw [hst1_eq]
    calc (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ)
        ≤ 2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta) := h1
      _ ≤ (2200000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta)) *
          (inp.beta ^ 2 * x * (paperLog (M : ℝ)) ^ p_copy) := le_mul_of_one_le_right hbase hmul1
      _ = 2200000 * inp.beta ^ 3 * inp.L * x * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) := by ring
  have hst1_lq_dom : (P_gen.stage1LiveQubits : ℝ) ≤
      (576 * (1 + gtomo.constC)) *
        (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
    have h1 : (P_gen.stage1LiveQubits : ℝ) = ((1 + a_H + n : ℕ) : ℝ) := rfl
    rw [h1]
    have hna : ((1 + a_H + n : ℕ) : ℝ) ≤ ((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : 1 ≤ inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV.beta_ge1) (one_le_pow₀ hx_ge1))
        (one_le_pow₀ hlogM_ge1)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hmul
    have hsum : ((1 + a_H + n : ℕ) : ℝ) ≤
        ((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
      linarith only [hna, hn1]
    have hc : (1 : ℝ) ≤ 576 * (1 + gtomo.constC) := by linarith only [gtomo.constC_pos]
    have hnonneg : 0 ≤ ((1 + a_H + n : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hsum, hc, hnonneg]
  have hpqft_err : (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ inp.delta / 8 := by
    have hce : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta ≤ (2 : ℝ) ^ p_qft := by
      have h1 : Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / inp.delta) ≤ 2 ^ p_qft :=
        (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p_qft := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ h2p]
    have hmul : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ inp.delta * (2 : ℝ) ^ p_qft := by
      have := (div_le_iff₀ hV.delta_pos).mp hce; linarith only [this]
    have hcast : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) = (((2 * k_med + 1) * m_bits : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith only [hmul, hcast]
  refine recycled_runLaw_probEvent_ge P_gen U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid _ hV.delta_pos ?_
    (by simp only [P_gen, generalRecycledProto, ↓reduceIte]; exact hpqft_err)
  refine recycled_idealLaw_probEvent_ge P_gen rfl U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid
    Good _ hcal_fail fun runs hgood => ?_
  have hd_le_half : (wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2 :=
    ramFoldedMedian_div_le_half m_bits k_med runs
  have hm_ge : 8192 * inp.A ≤ (2 : ℝ) ^ m_bits := by
    have h1 : Nat.ceil (8192 * inp.A) ≤ 2 ^ m_bits := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  by_cases hst : (ramCheckStage1Stop inp m_bits (dMedOf runs)).val = true
  · have hstop : inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4 := by
      have hval := ramCheckStage1Stop_val inp hV m_bits (dMedOf runs)
      exact of_decide_eq_true (hval.symm.trans hst)
    have hB0 : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs = 0 := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_left_iff.mpr fun h => absurd hst h
    have hPeq : HEq (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs)
        (CostedBatchProtocol.halt (B := 0) (d := QubitVec (n + 1)) (fun _ : Fin B_tied => (0 : ℝ))
          ((ramFoldedMedian m_bits k_med runs).cost.totalOps +
           (ramCheckStage1Stop inp m_bits (dMedOf runs)).cost.totalOps) 0) := by
      dsimp only [generalRecycledStage2]
      split
      · exact cast_heq _ _
      · exact absurd hst ‹_›
    have hall_halt : ∀ t : (P_gen.stage2CostedOf runs).Transcript,
        ((P_gen.stage1OracleCalls + P_gen.prepOraclesPerCopyOf runs * (P_gen.stage2CostedOf runs).transcriptCopies t : ℕ) : ℝ) ≤
          (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
            (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
        (P_gen.batchSize ⟨runs, t⟩ : ℝ) ≤
          (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ p_batch ∧
        (isFresh = true →
          (P_gen.peakLiveQubits ⟨runs, t⟩ : ℝ) ≤
            (576 * (1 + gtomo.constC)) *
              (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
        (P_gen.actualWork ⟨runs, t⟩ : ℝ) ≤ C_work * S_base ^ D_work ∧
        (∀ b : Fin B_tied, |P_gen.output ⟨runs, t⟩ b - contTarget b| ≤ inp.eps) := by
      intro t
      have hcp0 : (P_gen.stage2CostedOf runs).transcriptCopies t = 0 := by
        have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
            (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂),
            HEq Q₁ Q₂ → (∀ x, Q₂.transcriptCopies x = 0) → ∀ y, Q₁.transcriptCopies y = 0 := by
          intro B₁ B₂ hB Q₁ Q₂ hQ h0 y; subst hB; cases hQ; exact h0 y
        exact htr hB0 _ _ hPeq (fun x => by cases x; rfl) t
      have hpk0 : (P_gen.stage2CostedOf runs).transcriptPeakQubits t = 0 := by
        have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
            (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂),
            HEq Q₁ Q₂ → (∀ x, Q₂.transcriptPeakQubits x = 0) → ∀ y, Q₁.transcriptPeakQubits y = 0 := by
          intro B₁ B₂ hB Q₁ Q₂ hQ h0 y; subst hB; cases hQ; exact h0 y
        exact htr hB0 _ _ hPeq (fun x => by cases x; rfl) t
      have hout0 : ∀ b, P_gen.output ⟨runs, t⟩ b = 0 := fun b => by
        have htr : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂) (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
            (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂),
            HEq Q₁ Q₂ → (∀ x, Q₂.transcriptOut x b = 0) → ∀ y, Q₁.transcriptOut y b = 0 := by
          intro B₁ B₂ hB Q₁ Q₂ hQ h0 y; subst hB; cases hQ; exact h0 y
        exact htr hB0 _ _ hPeq (fun x => by cases x; rfl) t
      refine ⟨?_, ?_, fun _ => ?_, hwork_all _, fun b => ?_⟩
      · rw [hcp0, mul_zero, add_zero]
        have hcore : 0 ≤ inp.beta ^ 3 * inp.L * x * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) := by
          have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos (M : ℝ)).le
          have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
        have h1 : 2200000 ≤ 2500000 * (1 + gtomo.constC) := by linarith only [gtomo.constC_pos]
        nlinarith only [hst1_orac_dom, hcore, h1]
      · change (generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs : ℝ) ≤ _
        rw [hB0, Nat.cast_zero]
        have := gtomo.constC_pos; have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity
      · unfold RecycledTwoStageProtocol.peakLiveQubits RecycledTwoStageProtocol.stage2LiveQubits
        rw [hpk0, zero_add, Nat.cast_max]
        refine max_le hst1_lq_dom ?_
        have h1 : (a_H : ℝ) ≤ ((S_Q + a_H : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a_H S_Q
        have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity
        have h3 : (1 : ℝ) ≤ 576 * (1 + gtomo.constC) := by linarith only [gtomo.constC_pos]
        nlinarith only [h1, h2, h3, Nat.cast_nonneg (α := ℝ) a_H]
      · rw [hout0 b]
        exact recycled_early_stop_continuous_err_le inp hV H H₀ Q hQ ψ hΔ_le hstop hgood b
    rw [probEvent_eq_one_of_forall _ hall_halt]
    linarith only [hV.delta_pos]
  · have hbig : 1 / 4 < inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) := by
      have hval := ramCheckStage1Stop_val inp hV m_bits (dMedOf runs)
      have hne : ¬ (inp.A * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits) ≤ 1 / 4) := fun hle => by
        rw [decide_eq_true hle] at hval; exact hst hval
      linarith only [hne]
    let r := wordToNat (ramLeastOddAmp m_bits (dMedOf runs)).val
    let k := 2 * r + 1
    let W_f := calibScaleWidthPred w_in m_bits k S_trig
    let f_clamped := (ramComputeClampedScaleAndY inp m_bits (dMedOf runs) k S_trig).val.1
    let y := wordToNat (ramComputeClampedScaleAndY inp m_bits (dMedOf runs) k S_trig).val.2
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hall := ramComputeClampedScaleAndY_all_branches inp hV hA_le m_bits (dMedOf runs) k S_trig
    have hgood_sc := ramComputeClampedScaleAndY_good_err inp hV hA_le m_bits hm_ge (dMedOf runs) hd_le_half hbig hΔ0 hΔ_le hgood
    have hy_ge1 : 1 ≤ y := hall.2.2.2.2.2.1
    have hy_bd : (y : ℝ) ≤ 6 * inp.beta * x := hgood_sc.2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; rw [one_div, inv_inv]
    have hη_bd : η⁻¹ ≤ 24 * inp.beta * x := by rw [hη_inv]; linarith only [hy_bd]
    have hd_pos : 0 < wordToNat (dMedOf runs) := by
      by_contra h0; push Not at h0
      have h0' : wordToNat (dMedOf runs) = 0 := by omega
      rw [h0', Nat.cast_zero, zero_div, mul_zero] at hbig; norm_num at hbig
    have hr_ceil : r = Nat.ceil ((1 / (4 * ((wordToNat (dMedOf runs) : ℝ) / (2 : ℝ) ^ m_bits)) - 1) / 2) :=
      (ramLeastOddAmp_val m_bits (dMedOf runs)).2 hd_pos
    have hprops := calib_least_odd_props hV.eps_pos hV.T_pos hV.beta_ge1 hV.lam_pos hΔ0 hΔ_le hA_le
      (by positivity) hd_le_half hbig
    rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd_c, hsin_kt_c, _, _, _⟩
    have hk_bd : (k : ℝ) ≤ 6 * inp.beta * (inp.L / x) := by dsimp only [k]; rw [hr_ceil]; exact hk_bd_c
    have hsin_kt : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := by dsimp only [k]; rw [hr_ceil]; exact hsin_kt_c
    have hr_P : P_gen.rOf runs = r := by
      dsimp only [P_gen, generalRecycledProto]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    let ρ_tomo := ampSuffixState U_H hBE_H.1 p_grid V_grid hV_grid r ψ
    have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
        (inp.lam * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
          (negYFlagOp D) = gradDir H (MState.pure ψ) D := fun D => by
      rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
      have hsin_t : Real.sin (Real.pi * t) = Δ / inp.lam := hAA.2.1.2.2.2.2.2
      have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt]
      unfold calibRatio; rw [hsin_t]
      change inp.lam * (Δ / inp.lam / Real.sin (Real.pi * (k : ℝ) * t)) *
        (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
      field_simp [hV.lam_pos.ne', hΔ_pos.ne', hsin_k_ne]
    have hcommon := grad_common_suffix_identity H (MState.pure ψ)
      (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
      (inp.lam * calibRatio k t) inp.T hSigma p_grid V_grid hV_grid
    have hmean : ∀ j : Fin M,
        inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
          (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j))) =
        inp.T * (inp.lam * calibRatio k t) * (ρ_tomo.exp_val (liftedO j)) := fun j => by
      rw [← hp_grid_eq, hcommon (Q j), ← liftFlagState_exp_val _ (negYFlagOp (Q j))]; rfl
    have hmu_le1 : ∀ j : Fin M, |ρ_tomo.exp_val (liftedO j)| ≤ 1 :=
      fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedO j)).trans (hliftedO_norm j)
    let hraw := generalRecycledRawExists sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs
    let B := hraw.choose
    let rawProt := hraw.choose_spec.choose
    have hspec := hraw.choose_spec.choose_spec
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      (intWordToInt ((ramClipAndTiedOutput W_f s_out inp f_clamped false
        (fun j => encodeRawForClip s_out (raw j))).val b) : ℝ) / (2 : ℝ) ^ (2 * s_out)
    let postOps : ℕ :=
      (ramFoldedMedian m_bits k_med runs).cost.totalOps +
      (ramCheckStage1Stop inp m_bits (dMedOf runs)).cost.totalOps +
      (ramLeastOddAmp m_bits (dMedOf runs)).cost.totalOps +
      (ramComputeClampedScaleAndY inp m_bits (dMedOf runs) k S_trig).cost.totalOps +
      clipAndTiedMaxOps M B_tied w_in W_f s_out
    have hBeq : generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs = B := by
      dsimp only [generalRecycledBatchOf]; exact ite_eq_right_iff.mpr fun h => absurd h hst
    have hPeq : HEq (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs)
        (CostedBatchProtocol.costedMap postProc postOps 0 rawProt) := by
      dsimp only [generalRecycledStage2]
      split
      · exact absurd ‹_› hst
      · exact cast_heq _ _
    have hbatch_bd : (B : ℝ) ≤ (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ p_batch := by
      have hpow2 : η⁻¹ ^ 2 ≤ (24 * inp.beta * x) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_bd 2
      have h1 := hspec.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow2 gtomo.constC_pos.le) (pow_nonneg (paperLog_pos _).le _))
      have hring : ∀ (c b xv lg : ℝ), c * (24 * b * xv) ^ 2 * lg = 576 * c * b ^ 2 * xv ^ 2 * lg :=
        fun c b xv lg => by ring
      exact h1.trans_eq (hring gtomo.constC inp.beta x ((paperLog (M : ℝ)) ^ p_batch))
    have hmapped_prob : 1 - inp.delta / 4 ≤
        probEvent ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_gen.stage1OracleCalls + (6 * r + 3) * (CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptCopies t : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
          (isFresh = true →
            ((max P_gen.stage1LiveQubits ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptPeakQubits t + a_H) : ℕ) : ℝ) ≤
              (576 * (1 + gtomo.constC)) *
                (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
          (∀ b : Fin B_tied, |(CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptOut t b - contTarget b| ≤ inp.eps)) := by
      have hacc_m : 1 - inp.delta / 4 ≤
          probEvent ((CostedBatchProtocol.costedMap postProc postOps 0 rawProt).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo))
            (fun t => ∀ j : Fin M, |rawProt.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1 j -
              ρ_tomo.exp_val (liftedO j)| ≤ η) := by
        rw [costedMap_transcriptLaw_probEvent postProc postOps rawProt (AdaptiveBatchProtocol.iidSupply ρ_tomo)
          (fun t₀ => ∀ j : Fin M, |rawProt.transcriptOut t₀ j - ρ_tomo.exp_val (liftedO j)| ≤ η)]
        exact hspec.2.2.2.2 ρ_tomo
      refine hacc_m.trans (probEvent_mono _ fun t hraw_t => ?_)
      set t₀ := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt
        (fun a => CostedBatchProtocol.halt (postProc a) postOps 0) t).1
      have hpow2 : η⁻¹ ^ 2 ≤ (24 * inp.beta * x) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_bd 2
      refine ⟨?_, fun hf => ?_, fun b => ?_⟩
      · rw [costedMap_transcriptCopies_eq, Nat.cast_add, Nat.cast_mul]
        have hNt := hspec.2.1 t₀
        have hNt' : (rawProt.transcriptCopies t₀ : ℝ) ≤
            gtomo.constC * (24 * inp.beta * x) ^ 2 * (paperLog (M : ℝ)) ^ p_copy * (3 * paperLog ((M : ℝ) / inp.delta)) :=
          hNt.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 gtomo.constC_pos.le)
              (pow_nonneg (paperLog_pos _).le _))
            hlog4 (paperLog_pos _).le
            (by have := gtomo.constC_pos; have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity))
        have h6r3 : ((6 * r + 3 : ℕ) : ℝ) ≤ 18 * inp.beta * (inp.L / x) := by
          have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
          push_cast; linarith only [hcast, hk_bd]
        have hst2_orac : ((6 * r + 3 : ℕ) : ℝ) * (rawProt.transcriptCopies t₀ : ℝ) ≤
            31104 * gtomo.constC * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) := by
          have h1 := mul_le_mul h6r3 hNt' (Nat.cast_nonneg _) (by have := hV.beta_pos; have := hV.L_pos; positivity)
          have hsimp : ∀ (c b l xv lg1 lg2 : ℝ), xv ≠ 0 →
              18 * b * (l / xv) * (c * (24 * b * xv) ^ 2 * lg1 * (3 * lg2)) =
              31104 * c * b ^ 3 * l * xv * lg1 * lg2 := fun c b l xv lg1 lg2 hxv => by
            field_simp [hxv]; ring
          exact h1.trans_eq (hsimp gtomo.constC inp.beta inp.L x ((paperLog (M : ℝ)) ^ p_copy)
            (paperLog ((M : ℝ) / inp.delta)) (by linarith only [hx_ge1]))
        have hcore : 0 ≤ inp.beta ^ 3 * inp.L * x * (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) := by
          have := hV.beta_pos; have := hV.L_pos; have := (paperLog_pos (M : ℝ)).le
          have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
        nlinarith only [hst1_orac_dom, hst2_orac, hcore, gtomo.constC_pos]
      · rw [costedMap_transcriptPeakQubits_eq, Nat.cast_max]
        refine max_le hst1_lq_dom ?_
        have hpk0 := hspec.2.2.1 hf t₀
        have h1 : (rawProt.transcriptPeakQubits t₀ : ℝ) ≤
            gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (24 * inp.beta * x) ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          refine hpk0.trans (mul_le_mul_of_nonneg_left ?_ gtomo.constC_pos.le)
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _)) (pow_nonneg (paperLog_pos _).le _))
        have h2 : (gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (24 * inp.beta * x) ^ 2 * (paperLog (M : ℝ)) ^ 2)) + (a_H : ℝ) ≤
            (576 * (1 + gtomo.constC)) *
              (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          have hS0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
          have ha0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg _
          have hterm0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
            have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity
          have hC0 := gtomo.constC_pos.le
          have hsq24 : ((n + 1 : ℕ) : ℝ) * (24 * inp.beta * x) ^ 2 * (paperLog (M : ℝ)) ^ 2 =
              576 * (((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ring
          rw [hsq24, Nat.cast_add S_Q a_H]; nlinarith only [hS0, ha0, hterm0, hC0]
        rw [Nat.cast_add]; linarith only [h1, h2]
      · rw [congrFun (costedMap_transcriptOut_eq postProc postOps rawProt t) b]
        exact recycled_stage2_continuous_err_le inp hV hA_le H H₀ hH₀ Q hQ ψ hΔ_le
          m_bits hm_ge (dMedOf runs) hd_le_half hbig hgood false (rawProt.transcriptOut t₀)
          (fun j => ρ_tomo.exp_val (liftedO j)) hmu_le1 hmean
          (fun j => by simp only [Bool.false_eq_true, ↓reduceIte]; exact hraw_t j) b
    have htrans : ∀ {B₁ B₂ : ℕ} (hB : B₁ = B₂)
        (Q₁ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₁)
        (Q₂ : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B₂),
        HEq Q₁ Q₂ →
        probEvent (Q₁.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_gen.stage1OracleCalls + (6 * r + 3) * Q₁.transcriptCopies t : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
          (isFresh = true →
            ((max P_gen.stage1LiveQubits (Q₁.transcriptPeakQubits t + a_H) : ℕ) : ℝ) ≤
              (576 * (1 + gtomo.constC)) *
                (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
          (∀ b : Fin B_tied, |Q₁.transcriptOut t b - contTarget b| ≤ inp.eps)) =
        probEvent (Q₂.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) (fun t =>
          ((P_gen.stage1OracleCalls + (6 * r + 3) * Q₂.transcriptCopies t : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
          (isFresh = true →
            ((max P_gen.stage1LiveQubits (Q₂.transcriptPeakQubits t + a_H) : ℕ) : ℝ) ≤
              (576 * (1 + gtomo.constC)) *
                (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
          (∀ b : Fin B_tied, |Q₂.transcriptOut t b - contTarget b| ≤ inp.eps)) := by
      intro B₁ B₂ hB Q₁ Q₂ hQ; subst hB; cases hQ; rfl
    have hstage2_eq : probEvent ((P_gen.stage2CostedOf runs).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_tomo)) _ = _ :=
      htrans hBeq (generalRecycledStage2 sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs)
        (CostedBatchProtocol.costedMap postProc postOps 0 rawProt) hPeq
    rw [hr_P]
    refine (hmapped_prob.trans_eq hstage2_eq.symm).trans (probEvent_mono _ fun t ht => ?_)
    have hprep_eq : P_gen.prepOraclesPerCopyOf runs = 6 * r + 3 := by
      unfold RecycledTwoStageProtocol.prepOraclesPerCopyOf; rw [hr_P]
    refine ⟨by rw [hprep_eq]; exact ht.1,
      by change (generalRecycledBatchOf sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q runs : ℝ) ≤ _; rw [hBeq]; exact hbatch_bd,
      fun hf => by
        unfold RecycledTwoStageProtocol.peakLiveQubits RecycledTwoStageProtocol.stage2LiveQubits; dsimp only
        exact ht.2.1 hf,
      hwork_all _, ht.2.2⟩

/-- Shared general-branch builder for BOTH fresh-batch (`isFresh = true`) and retained-batch
    (`isFresh = false`) continuous-evolution Corollary L.1 using 1-qubit recycled Stage 1,
    100% computable `RAMComp` controller (NO exact real `sin`), and zero-table
    `ramDyadicTimeGridSample`! -/
private lemma cor_adapt_uccsd_general_recycled_branch (sk : SolovayKitaevSpec) (isFresh : Bool)
    {n M a_H a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0) :
    let gtomo := generalTomoCompiledFullOracle sk
    let m_grid := contGridBits inp
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample m_grid c).val) (ramUnifBitWordDist m_grid)
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 300000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + S_Q + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    let p_copy : ℕ := if isFresh then 5 else 4
    let p_batch : ℕ := if isFresh then 2 else 4
    ∃ P_gen : RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ),
      P_gen.runStage1 = !(ramCheckEarlyA inp).val ∧
      (P_gen.runStage1 = true ↔ 0 < P_gen.stage1OracleCalls) ∧
      (P_gen.runStage1 = true ↔ 0 < P_gen.stage1LiveQubits) ∧
      (P_gen.runStage1 = true → P_gen.stage1InitialPrepCalls = 2 * (2 * P_gen.k_med + 1)) ∧
      P_gen.stage1LiveQubits ≤ 1 + a_H + n ∧
      (∀ τ : P_gen.Transcript, (P_gen.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let U_evol := unitaryEvol H₀ inp.T * U_ref
        let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
        let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * inp.T / inp.eps)
        let contTarget := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
        (∀ b : Fin B_tied,
          let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, inp.betaMat b j • Q j
          let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
          let Uθ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) inp.T * U_ref
          let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
            Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) inp.T) hU_ref
          HasDerivAt (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
            (contTarget b) 0) ∧
        1 - inp.delta ≤ probEvent (P_gen.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
          ((P_gen.stage1OracleCalls +
              P_gen.prepOraclesPerCopyOf τ.1 * (P_gen.stage2CostedOf τ.1).transcriptCopies τ.2 : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
          (P_gen.batchSize τ : ℝ) ≤
            (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ p_batch ∧
          (isFresh = true →
            (P_gen.peakLiveQubits τ : ℝ) ≤
              (576 * (1 + gtomo.constC)) *
                (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
          (P_gen.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_gen.output τ b - contTarget b| ≤ inp.eps)) := by
  intro gtomo m_grid V_grid hV_grid p_grid D_work C_work S_base p_copy p_batch
  have hearly_val := ramCheckEarlyA_val inp hV
  by_cases hA_le : inp.A ≤ 1
  · have hearly_t : (ramCheckEarlyA inp).val = true := by rw [hearly_val, decide_eq_true hA_le]
    have hS_ge4 : 4 ≤ S_base := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hpl : 1 ≤ paperLog (1 / inp.delta) := paperLog_ge_one _
      have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
      dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H + S_Q + w_in), Nat.cast_nonneg (α := ℝ) B_tied]
    have hw_S : (w_in : ℝ) ≤ S_base := by
      dsimp only [S_base]
      have hpl := (paperLog_pos (1 / inp.delta)).le
      have hβL : 0 ≤ inp.beta * inp.L := mul_nonneg hV.beta_pos.le hV.L_pos.le
      have h1 : (w_in : ℝ) ≤ ((n + a_H + S_Q + w_in : ℕ) : ℝ) := by exact_mod_cast (by omega : w_in ≤ n + a_H + S_Q + w_in)
      linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
    let P0 := RecycledTwoStageProtocol.constZero sk n a_H (fun _ : Fin B_tied => (0 : ℝ)) (ramCheckEarlyA inp).cost.totalOps
    have hw0 : ∀ τ : P0.Transcript, (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
      rcases τ with ⟨runs, t⟩; cases t
      have heq : P0.actualWork ⟨runs, PUnit.unit⟩ = (ramCheckEarlyA inp).cost.totalOps := by
        change (0 + _ * 0 + 0) + (0 + _ * 0 + 0) + ((ramCheckEarlyA inp).cost.totalOps + 0 * 0 + 0) = _
        omega
      rw [heq]
      have h1 : ((ramCheckEarlyA inp).cost.totalOps : ℝ) ≤ 300 * (earlyCheckWidth w_in : ℝ) ^ 2 := by
        exact_mod_cast ramCheckEarlyA_totalOps_le inp
      have hW : (earlyCheckWidth w_in : ℝ) ≤ 7 * S_base := by unfold earlyCheckWidth; push_cast; linarith only [hw_S, hS_ge4]
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hW 2
      have hD_ge10 : 10 ≤ D_work := le_trans (by omega) (le_max_right _ _)
      have hS2 : S_base ^ 2 ≤ S_base ^ D_work := pow_le_pow_right₀ (by linarith only [hS_ge4]) (by omega)
      have hCw : 14700 ≤ C_work := by
        have hC_ge1 : 1 ≤ 1 + gtomo.constC + gtomo.timeConst := by linarith only [gtomo.constC_pos, gtomo.timeConst_pos]
        have h1sq : (1 : ℝ) ≤ (1 + gtomo.constC + gtomo.timeConst) ^ 2 := one_le_pow₀ hC_ge1
        have hsk1 : (1 : ℝ) ≤ 1 + sk.constC := by linarith only [sk.constC_pos]
        have h24D : (1 : ℝ) ≤ (24 : ℝ) ^ D_work := one_le_pow₀ (by norm_num)
        have hprod : (1 : ℝ) ≤ (1 + gtomo.constC + gtomo.timeConst) ^ 2 * (1 + sk.constC) * (24 : ℝ) ^ D_work :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1sq hsk1) h24D
        have hCdef : C_work = 300000000 * ((1 + gtomo.constC + gtomo.timeConst) ^ 2 * (1 + sk.constC) * (24 : ℝ) ^ D_work) := by
          dsimp only [C_work]; ring
        linarith only [hprod, hCdef]
      have hSD0 : 0 ≤ S_base ^ D_work := pow_nonneg (by linarith only [hS_ge4]) D_work
      have hsqR : 300 * (7 * S_base) ^ 2 = 14700 * S_base ^ 2 := by ring
      nlinarith only [h1, hsq, hsqR, hS2, hCw, hSD0]
    refine ⟨P0, by simp [P0, RecycledTwoStageProtocol.constZero, hearly_t],
      P0.runStage1_iff_stage1OracleCalls_pos, P0.runStage1_iff_stage1LiveQubits_pos,
      fun h => Bool.noConfusion h, by simp [P0, RecycledTwoStageProtocol.constZero, RecycledTwoStageProtocol.stage1LiveQubits],
      hw0, fun U_ref hU_ref => ?_⟩
    refine ⟨fun b => contTiedTarget_hasDerivAt H H₀ Q inp.betaMat inp.T U_ref hU_ref b, ?_⟩
    set U_evol := unitaryEvol H₀ inp.T * U_ref
    have hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
    set ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
    have hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam :=
      (grover_residual_aa_identity H hV.lam_pos U_H hBE_H ψ).2.1.2.2.1
    have h1 : probEvent (P0.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
        ((P0.stage1OracleCalls +
            P0.prepOraclesPerCopyOf τ.1 * (P0.stage2CostedOf τ.1).transcriptCopies τ.2 : ℕ) : ℝ) ≤
          (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L *
            max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) *
            (paperLog (M : ℝ)) ^ p_copy * paperLog ((M : ℝ) / inp.delta) ∧
        (P0.batchSize τ : ℝ) ≤
          (576 * gtomo.constC) * inp.beta ^ 2 *
            max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) ^ 2 *
            (paperLog (M : ℝ)) ^ p_batch ∧
        (isFresh = true →
          (P0.peakLiveQubits τ : ℝ) ≤
            (576 * (1 + gtomo.constC)) *
              (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 *
                max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) ^ 2 *
                (paperLog (M : ℝ)) ^ 2)) ∧
        (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
        (∀ b : Fin B_tied, |P0.output τ b - contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps)) = 1 := by
      refine probEvent_eq_one_of_forall _ fun τ => ?_
      rcases τ with ⟨runs, t⟩; cases t
      have hx0 : (0 : ℝ) ≤ max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) :=
        le_trans zero_le_one (le_max_left _ _)
      refine ⟨?_, ?_, fun _ => ?_, hw0 _, fun b => ?_⟩
      · have h0 : ((P0.stage1OracleCalls + P0.prepOraclesPerCopyOf runs * (P0.stage2CostedOf runs).transcriptCopies PUnit.unit : ℕ) : ℝ) = 0 := by
          change ((0 + _ * 0 : ℕ) : ℝ) = 0; simp
        rw [h0]
        have := gtomo.constC_pos; have := hV.beta_pos; have := hV.L_pos
        have := (paperLog_pos (M : ℝ)).le; have := (paperLog_pos ((M : ℝ) / inp.delta)).le; positivity
      · simp only [P0, RecycledTwoStageProtocol.constZero, RecycledTwoStageProtocol.batchSize, Nat.cast_zero]
        have := gtomo.constC_pos; have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity
      · rw [RecycledTwoStageProtocol.constZero_peakLiveQubits]
        have h1 : (a_H : ℝ) ≤ ((S_Q + a_H : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a_H S_Q
        have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 *
            max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * inp.T / inp.eps) ^ 2 *
            (paperLog (M : ℝ)) ^ 2 := by have := hV.beta_pos; have := (paperLog_pos (M : ℝ)).le; positivity
        have h3 : (1 : ℝ) ≤ 576 * (1 + gtomo.constC) := by linarith only [gtomo.constC_pos]
        nlinarith only [h1, h2, h3, Nat.cast_nonneg (α := ℝ) a_H]
      · rw [congrFun (RecycledTwoStageProtocol.constZero_output _ _ _ _ _ _) b, zero_sub, abs_neg]
        have habs := cont_tied_abs_le_of_Delta H H₀ Q hQ inp.betaMat hV.T_pos hV.beta_row ψ b
        have hβTlam : inp.beta * inp.T * inp.lam ≤ inp.eps / 2 := by
          rw [hV.A_eq] at hA_le; unfold GradFiniteInput.L at hA_le
          have hdiv : (2 * inp.beta * inp.T * inp.lam) / inp.eps ≤ 1 := by
            have heq : 2 * inp.beta * (inp.lam * inp.T / inp.eps) = (2 * inp.beta * inp.T * inp.lam) / inp.eps := by ring
            linarith only [hA_le, heq]
          have hmul := (div_le_iff₀ hV.eps_pos).mp hdiv
          linarith only [hmul]
        calc |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b|
            ≤ inp.beta * inp.T * vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := habs
          _ ≤ inp.beta * inp.T * inp.lam := mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg hV.beta_pos.le hV.T_pos.le)
          _ ≤ inp.eps / 2 := hβTlam
          _ ≤ inp.eps := by linarith only [hV.eps_pos]
    rw [h1]; linarith only [hV.delta_pos]
  · push Not at hA_le
    have hearly_f : (ramCheckEarlyA inp).val = false := by rw [hearly_val, decide_eq_false (not_le.mpr hA_le)]
    let P_gen := generalRecycledProto sk isFresh (a_H := a_H) hM hSQ inp hV hA_le Q hQ U_Q hBE_Q
    exact ⟨P_gen, by simp [P_gen, generalRecycledProto, hearly_f],
      P_gen.runStage1_iff_stage1OracleCalls_pos, P_gen.runStage1_iff_stage1LiveQubits_pos,
      fun _ => rfl, le_rfl,
      generalRecycledProto_actualWork sk isFresh hM hSQ inp hV hA_le Q hQ U_Q hBE_Q,
      fun U_ref hU_ref =>
        ⟨fun b => contTiedTarget_hasDerivAt H H₀ Q inp.betaMat inp.T U_ref hU_ref b,
         generalRecycledProto_accuracy sk isFresh hM hSQ inp hV hA_le H H₀ hH₀ U_H hBE_H Q hQ U_Q hBE_Q U_ref hU_ref⟩⟩

/-- **Corollary L.1 — General Fresh-Batch & Retained-Batch Branches with 1-Qubit Recycled
    Calibration, Computable `RAMComp` Controller (NO exact real `sin`), Zero-Table Dyadic Time
    Grid & Continuous `HasDerivAt` Target (`cor_adapt_uccsd_general_recycled_continuous`,
    Items 09 + 10):**
    Under `SolovayKitaevSpec` ONLY, constructs state-independent `RecycledTwoStageProtocol`s
    `P_fresh` and `P_ret` for BOTH general tomography branches simultaneously! -/
theorem cor_adapt_uccsd_general_recycled_continuous (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied w_in : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (inp : GradFiniteInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0) :
    let gtomo := generalTomoCompiledFullOracle sk
    let m_grid := contGridBits inp
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample m_grid c).val) (ramUnifBitWordDist m_grid)
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 300000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (24 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H + S_Q + w_in : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) +
      (1 + inp.beta * inp.L) + paperLog (1 / inp.delta)
    -- Branch 1: Fresh-batch with joint Stage 1 + Stage 2 peak live-qubit bound
    (∃ P_fresh : RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.runStage1 = !(ramCheckEarlyA inp).val ∧
      (P_fresh.runStage1 = true ↔ 0 < P_fresh.stage1OracleCalls) ∧
      (P_fresh.runStage1 = true ↔ 0 < P_fresh.stage1LiveQubits) ∧
      (P_fresh.runStage1 = true → P_fresh.stage1InitialPrepCalls = 2 * (2 * P_fresh.k_med + 1)) ∧
      P_fresh.stage1LiveQubits ≤ 1 + a_H + n ∧
      (∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let U_evol := unitaryEvol H₀ inp.T * U_ref
        let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
        let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * inp.T / inp.eps)
        let contTarget := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
        (∀ b : Fin B_tied,
          let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, inp.betaMat b j • Q j
          let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
          let Uθ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) inp.T * U_ref
          let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
            Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) inp.T) hU_ref
          HasDerivAt (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
            (contTarget b) 0) ∧
        1 - inp.delta ≤ probEvent (P_fresh.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
          ((P_fresh.stage1OracleCalls +
              P_fresh.prepOraclesPerCopyOf τ.1 * (P_fresh.stage2CostedOf τ.1).transcriptCopies τ.2 : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / inp.delta) ∧
          (P_fresh.batchSize τ : ℝ) ≤
            (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.peakLiveQubits τ : ℝ) ≤
            (576 * (1 + gtomo.constC)) *
              (((S_Q + a_H : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - contTarget b| ≤ inp.eps))) ∧
    -- Branch 2: Retained-batch
    (∃ P_ret : RecycledTwoStageProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.runStage1 = !(ramCheckEarlyA inp).val ∧
      (P_ret.runStage1 = true ↔ 0 < P_ret.stage1OracleCalls) ∧
      (P_ret.runStage1 = true ↔ 0 < P_ret.stage1LiveQubits) ∧
      (P_ret.runStage1 = true → P_ret.stage1InitialPrepCalls = 2 * (2 * P_ret.k_med + 1)) ∧
      P_ret.stage1LiveQubits ≤ 1 + a_H + n ∧
      (∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let U_evol := unitaryEvol H₀ inp.T * U_ref
        let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU_ref
        let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet n)
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * inp.T / inp.eps)
        let contTarget := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
        (∀ b : Fin B_tied,
          let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, inp.betaMat b j • Q j
          let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
          let Uθ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K θ) inp.T * U_ref
          let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
            Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) inp.T) hU_ref
          HasDerivAt (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
            (contTarget b) 0) ∧
        1 - inp.delta ≤ probEvent (P_ret.runLaw U_evol hU_evol U_H hBE_H.1 p_grid V_grid hV_grid) (fun τ =>
          ((P_ret.stage1OracleCalls +
              P_ret.prepOraclesPerCopyOf τ.1 * (P_ret.stage2CostedOf τ.1).transcriptCopies τ.2 : ℕ) : ℝ) ≤
            (2500000 * (1 + gtomo.constC)) * inp.beta ^ 3 * inp.L * x *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / inp.delta) ∧
          (P_ret.batchSize τ : ℝ) ≤
            (576 * gtomo.constC) * inp.beta ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - contTarget b| ≤ inp.eps))) := by
  constructor
  · rcases cor_adapt_uccsd_general_recycled_branch sk true hM hSQ inp hV H H₀ hH₀ U_H hBE_H Q hQ U_Q hBE_Q with
      ⟨P_f, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨P_f, h1, h2, h3, h4, h5, h6, fun U_ref hU_ref => ?_⟩
    rcases h7 U_ref hU_ref with ⟨hd, hp⟩
    exact ⟨hd, hp.trans (probEvent_mono _ fun τ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.1 rfl, hτ.2.2.2.1, hτ.2.2.2.2⟩)⟩
  · rcases cor_adapt_uccsd_general_recycled_branch sk false hM hSQ inp hV H H₀ hH₀ U_H hBE_H Q hQ U_Q hBE_Q with
      ⟨P_r, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨P_r, h1, h2, h3, h4, h5, h6, fun U_ref hU_ref => ?_⟩
    rcases h7 U_ref hU_ref with ⟨hd, hp⟩
    exact ⟨hd, hp.trans (probEvent_mono _ fun τ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.2.1, hτ.2.2.2.2⟩)⟩

end ContinuousGeneralHeadline

/-! ## Section 4: Concrete Regression Test R6 & Item 10 Acceptance Checks -/

section RegressionR6

/-- **Regression R6 Part A — Exact Old CDF-Sampler Certificate Overflow & Zero-Table Dyadic Fix:**
    1. Reproduces every exact R6 arithmetic witness (`n=1, a_H=0, S_Q=1, M=2, B_tied=1, |ι|=2,
       β=L=1, δ=1/4`):
       - `base = 10`, `W_cap = 44`,
       - `Cmin = 44 * 10241 * 262146 * 18504 * 20 * 40^5 * 18^5 ≤ (generalTomoCompiledFullOracle solovayKitaevInstance).constC`,
       - `Nmin = 768 * Cmin * 10^8`,
       - `pmin = Nat.clog 2 (16 * (Nmin + 1) * 2 * 4) = 146`,
       - `budget = 16 * Nat.clog 2 2 * (44 + Nat.clog 2 2 + 1) = 736`,
       - `7 * pmin = 1022 > 736` AND `pmin = 146 > 44 = W_cap`!
    2. Proves our zero-table dyadic time sampler `ramDyadicTimeGridSample 1` produces the EXACT
       uniform two-point law (`tvDist = 0`) with `totalOps = 1 ≤ 736`, coin width `1 ≤ 44`,
       `ramReads = 0`, and `ramWrites = 0` — passing with **ZERO enlarged caps**! -/
theorem regression_R6_sampler_arithmetic_and_zero_table_fix :
    let n : ℕ := 1
    let a_H : ℕ := 0
    let S_Q : ℕ := 1
    let M : ℕ := 2
    let B_tied : ℕ := 1
    let D : ℕ := 2
    let base : ℕ := n + a_H + S_Q + M + B_tied + (1 + 1) + Nat.clog 2 4 + Nat.clog 2 D
    let W_cap : ℕ := 4 * (base + 1)
    let Cmin : ℕ := 44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5
    let Nmin : ℕ := 768 * Cmin * base ^ 8
    let pmin : ℕ := Nat.clog 2 (16 * (Nmin + 1) * D * 4)
    let budget : ℕ := 16 * Nat.clog 2 D * (W_cap + Nat.clog 2 D + 1)
    base = 10 ∧ W_cap = 44 ∧ pmin = 146 ∧ budget = 736 ∧
    (Cmin : ℝ) ≤ (generalTomoCompiledFullOracle solovayKitaevInstance).constC ∧
    budget < 7 * pmin ∧ W_cap < pmin ∧
    probMap (fun c => (ramDyadicTimeGridSample 1 c).val) (ramUnifBitWordDist 1) =
      finUniformDist 2 (by norm_num) ∧
    tvDist (probMap (fun c => (ramDyadicTimeGridSample 1 c).val) (ramUnifBitWordDist 1))
           (finUniformDist 2 (by norm_num)) = 0 ∧
    (∀ c : BitWord 1,
      (ramDyadicTimeGridSample 1 c).cost.totalOps = 1 ∧
      (ramDyadicTimeGridSample 1 c).cost.totalOps ≤ budget ∧
      1 ≤ W_cap ∧
      (ramDyadicTimeGridSample 1 c).cost.ramReads = 0 ∧
      (ramDyadicTimeGridSample 1 c).cost.ramWrites = 0) := by
  intro n a_H S_Q M B_tied D base W_cap Cmin Nmin pmin budget
  have hclog4 : Nat.clog 2 4 = 2 := by decide
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have hbase : base = 10 := by dsimp only [base, n, a_H, S_Q, M, B_tied, D]; rw [hclog4, hclog2]
  have hW : W_cap = 44 := by dsimp only [W_cap]; rw [hbase]
  have hbud : budget = 736 := by dsimp only [budget, D]; rw [hclog2, hW]
  have hpmin : pmin = 146 := by
    dsimp only [pmin, Nmin, Cmin, D]; rw [hbase]
    set X := 16 * (768 * (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5) * 10 ^ 8 + 1) * 2 * 4
    refine le_antisymm ?_ ?_
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]; dsimp only [X]; norm_num
    · by_contra hlt; push Not at hlt
      have hle : Nat.clog 2 X ≤ 145 := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at hle
      dsimp only [X] at hle; norm_num at hle
  have hC_le : (Cmin : ℝ) ≤ (generalTomoCompiledFullOracle solovayKitaevInstance).constC := by
    change (Cmin : ℝ) ≤ WUP.GeneralTomography.generalTomoOracleConst
    unfold WUP.GeneralTomography.generalTomoOracleConst
    have h1 : (Cmin : ℝ) = 44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 := by
      dsimp only [Cmin]; push_cast; ring
    rw [h1]; exact le_max_left _ _
  have hspec := ramDyadicTimeGridSample_spec 1
  exact ⟨hbase, hW, hpmin, hbud, hC_le, by rw [hpmin, hbud]; omega, by rw [hpmin, hW]; omega,
    hspec.1, hspec.2.1, fun c => ⟨(hspec.2.2 c).1, by rw [(hspec.2.2 c).1, hbud]; omega,
      by rw [hW]; omega, (hspec.2.2 c).2.1, (hspec.2.2 c).2.2⟩⟩

/-- Helper creating a positive rational `RatWord 17` (`w_in = 16`) from small naturals `p, q < 2^16`. -/
def r6RatWord (p q : ℕ) : RatWord 17 :=
  { num := natToWord 17 p, den := natToWord 17 q }

private lemma r6RatWord_spec {p q : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ 16) (hq0 : 0 < q) (hq : q < 2 ^ 17) :
    0 < intWordToInt (r6RatWord p q).num ∧
    0 < wordToNat (r6RatWord p q).den ∧
    ratWordToReal (r6RatWord p q) = (p : ℝ) / (q : ℝ) := by
  have hpn : wordToNat (natToWord 17 p) = p := wordToNat_natToWord_of_lt (by omega)
  have hpi : intWordToInt (natToWord 17 p) = (p : ℤ) :=
    (intWordToInt_eq_nat_of_lt_half (w := 16) _ (by rw [hpn]; exact hp)).trans (by rw [hpn])
  have hqd : wordToNat (natToWord 17 q) = q := wordToNat_natToWord_of_lt hq
  refine ⟨by change 0 < intWordToInt (natToWord 17 p); rw [hpi]; omega,
    by change 0 < wordToNat (natToWord 17 q); rw [hqd]; omega, ?_⟩
  unfold ratWordToReal r6RatWord; simp only [hpi, hqd]; push_cast; rfl

/-- Concrete R6 finite-word input (`w_in = 16`, `M = 2`, `B_tied = 1`):
    `λ = 1, T = 1, β = 1, ε = 1/2, κ = 1/16, δ = 1/4`, non-dyadic tied row `[1/3, 2/3]`! -/
def r6Input : GradFiniteInput 2 1 16 where
  lam_w      := r6RatWord 1 1
  T_w        := r6RatWord 1 1
  eps_w      := r6RatWord 1 2
  beta_w     := r6RatWord 1 1
  kappa_w    := r6RatWord 1 16
  delta_w    := r6RatWord 1 4
  beta_mat_w := fun _ j => if j = 0 then r6RatWord 1 3 else r6RatWord 2 3

lemma r6Input_valid :
    r6Input.Valid ∧
    r6Input.lam = 1 ∧ r6Input.T = 1 ∧ r6Input.beta = 1 ∧ r6Input.eps = 1 / 2 ∧
    r6Input.kappa = 1 / 16 ∧ r6Input.delta = 1 / 4 ∧
    r6Input.L = 2 ∧ r6Input.tau = 1 / 4 ∧ r6Input.A = 4 ∧
    r6Input.betaMat 0 0 = 1 / 3 ∧ r6Input.betaMat 0 1 = 2 / 3 := by
  have h11 := r6RatWord_spec (p := 1) (q := 1) (by omega) (by norm_num) (by omega) (by norm_num)
  have h12 := r6RatWord_spec (p := 1) (q := 2) (by omega) (by norm_num) (by omega) (by norm_num)
  have h116 := r6RatWord_spec (p := 1) (q := 16) (by omega) (by norm_num) (by omega) (by norm_num)
  have h14 := r6RatWord_spec (p := 1) (q := 4) (by omega) (by norm_num) (by omega) (by norm_num)
  have h13 := r6RatWord_spec (p := 1) (q := 3) (by omega) (by norm_num) (by omega) (by norm_num)
  have h23 := r6RatWord_spec (p := 2) (q := 3) (by omega) (by norm_num) (by omega) (by norm_num)
  have hlam : r6Input.lam = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hT : r6Input.T = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hbeta : r6Input.beta = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have heps : r6Input.eps = 1 / 2 := by change ratWordToReal (r6RatWord 1 2) = 1 / 2; rw [h12.2.2]; norm_num
  have hkap : r6Input.kappa = 1 / 16 := by change ratWordToReal (r6RatWord 1 16) = 1 / 16; rw [h116.2.2]; norm_num
  have hdel : r6Input.delta = 1 / 4 := by change ratWordToReal (r6RatWord 1 4) = 1 / 4; rw [h14.2.2]; norm_num
  have hb0 : r6Input.betaMat 0 0 = 1 / 3 := by
    change ratWordToReal (if (0 : Fin 2) = 0 then r6RatWord 1 3 else r6RatWord 2 3) = 1 / 3
    simp only [↓reduceIte, h13.2.2]; norm_num
  have hb1 : r6Input.betaMat 0 1 = 2 / 3 := by
    change ratWordToReal (if (1 : Fin 2) = 0 then r6RatWord 1 3 else r6RatWord 2 3) = 2 / 3
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h23.2.2]; norm_num
  have hL : r6Input.L = 2 := by unfold GradFiniteInput.L; rw [hlam, hT, heps]; norm_num
  have htau : r6Input.tau = 1 / 4 := by unfold GradFiniteInput.tau; rw [heps, hbeta, hT]; norm_num
  have hA : r6Input.A = 4 := by unfold GradFiniteInput.A; rw [hlam, htau]; norm_num
  have hV : r6Input.Valid :=
    { lam_num_pos := h11.1, lam_den_pos := h11.2.1,
      T_num_pos := h11.1, T_den_pos := h11.2.1,
      eps_num_pos := h12.1, eps_den_pos := h12.2.1,
      beta_num_pos := h11.1, beta_den_pos := h11.2.1,
      kappa_num_pos := h116.1, kappa_den_pos := h116.2.1,
      delta_num_pos := h14.1, delta_den_pos := h14.2.1,
      betaMat_den_pos := fun b j => by fin_cases j <;> simp [r6Input, h13.2.1, h23.2.1],
      beta_ge1 := by rw [hbeta],
      delta_lt_half := by rw [hdel]; norm_num,
      beta_row := fun b => by
        fin_cases b
        change ∑ j : Fin 2, |r6Input.betaMat 0 j| ≤ r6Input.beta
        rw [Fin.sum_univ_two, hb0, hb1, hbeta]; norm_num }
  exact ⟨hV, hlam, hT, hbeta, heps, hkap, hdel, hL, htau, hA, hb0, hb1⟩

/-- Concrete 1-qubit pure state `cos θ |0⟩ + sin θ |1⟩` with `θ = Real.arcsin (1 / 100) / 2`
    having exact nonzero, nearly zero residual `Δ_Z = 1 / 100` under `H = Z`! -/
def r6NearZeroKet : Ket (QubitVec 1) :=
  let θ : ℝ := Real.arcsin (1 / 100) / 2
  ⟨fun q => if q 0 = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ), by
    let e : QubitVec 1 ≃ Qubit := Equiv.funUnique (Fin 1) Qubit
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    change ‖(if (0 : Qubit) = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))‖ ^ 2 +
        ‖(if (1 : Qubit) = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))‖ ^ 2 = 1
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ⟩

/-- **Regression R6 Part B — `√2 - 1` Rational Approximation, Tied Row Containing Non-Dyadic `1/3`,
    Exact Stopping Tie, Two-Point Time Grid & Concrete Nearly Zero Residual (`Item 10 Check`):**
    1. `r6Input` (`λ = T = β = 1, ε = 1/2, κ = 1/16, δ = 1/4`, tied row `[1/3, 2/3]` with `1/3`
       proved non-dyadic) has `A = 4`, `τ = 1/4`, `(ramCheckEarlyA r6Input).val = false`;
    2. At folded phase `1/8` (`m_bits = 3, d_med = natToWord 4 1`):
       - `(ramCheckStage1Stop r6Input 3 d_med).val = false` (`4 * (1/8) = 1/2 > 1/4`),
       - `wordToNat (ramLeastOddAmp 3 d_med).val = 1`, `k = 2 * 1 + 1 = 3`,
       - Exact ratio `calibRatio 3 (1 / 8) = Real.sqrt 2 - 1`,
       - Computable `ramComputeClampedScaleAndY r6Input 3 d_med 3 24` (`S_trig = 24`, `0` RAM ops,
         NO exact real `sin`!) approximates `Real.sqrt 2 - 1` within `1 / 256 = r6Input.tau / 64`
         AND outputs exact `wordToNat yWord = 2`!
    3. Exact stopping tie at folded phase `1/16` (`4 * (1/16) = 1/4`):
       `(ramCheckStage1Stop r6Input 4 (natToWord 5 1)).val = true`;
    4. Non-dyadic tied row `[1/3, 2/3]` with `ramClipAndTiedOutput` at `s_out = 7` has rounding
       error `≤ 1 / 16 = r6Input.eps / 8` for ANY raw estimates;
    5. Two-point time grid (`contGridBits r6Input = 1`, `2^1 = 2` grid points) has Riemann grid
       bias `≤ 1 / 16 = r6Input.eps / 8` for ANY `H, H₀` (`‖H₀‖ ≤ 1/16`), `Q` (`‖Q‖ ≤ 1`), `ψ`;
    6. Concrete nearly zero residual on `r6NearZeroKet` under `H = Z`:
       `Δ_H = 1 / 100 > 0`, `r6Input.A * (arcsin (Δ_H / λ) / π) < 1 / 4`, and early-stop
       output `0` is within `1 / 100 < 1 / 2 = r6Input.eps` of the exact continuous derivative! -/
theorem regression_R6_sqrt2_sub_one_tied_third_two_point_near_zero :
    let d_eighth : BitWord 4 := natToWord 4 1
    let d_sixteenth : BitWord 5 := natToWord 5 1
    let res := (ramComputeClampedScaleAndY r6Input 3 d_eighth 3 24).val
    let W_f := calibScaleWidthPred 16 3 3 24
    -- 1. Non-dyadic `1/3` and `A = 4`, `ramCheckEarlyA = false`
    (∀ (k : ℕ) (z : ℤ), (z : ℝ) / (2 : ℝ) ^ k ≠ 1 / 3) ∧
    r6Input.A = 4 ∧ (ramCheckEarlyA r6Input).val = false ∧
    -- 2. Folded phase `1/8`: `k = 3`, exact `√2 - 1`, computable `ramComputeClampedScaleAndY` within `1/256` & `y = 2`
    (ramCheckStage1Stop r6Input 3 d_eighth).val = false ∧
    wordToNat (ramLeastOddAmp 3 d_eighth).val = 1 ∧
    calibRatio 3 (1 / 8 : ℝ) = Real.sqrt 2 - 1 ∧
    |ratWordToReal res.1 - (Real.sqrt 2 - 1)| ≤ 1 / 256 ∧
    wordToNat res.2 = 2 ∧
    (ramComputeClampedScaleAndY r6Input 3 d_eighth 3 24).cost.ramReads = 0 ∧
    (ramComputeClampedScaleAndY r6Input 3 d_eighth 3 24).cost.ramWrites = 0 ∧
    -- 3. Exact tie at folded phase `1/16`
    (ramCheckStage1Stop r6Input 4 d_sixteenth).val = true ∧
    -- 4. Tied row `[1/3, 2/3]` with `ramClipAndTiedOutput` (`s_out = 7`, error `≤ 1/16 = ε/8`)
    (∀ raw : Fin 2 → ℝ,
      |(intWordToInt ((ramClipAndTiedOutput W_f 7 r6Input res.1 false
          (fun j => encodeRawForClip 7 (raw j))).val 0) : ℝ) / (2 : ℝ) ^ 14 -
        ((1 / 3 : ℝ) * (ratWordToReal res.1 * max (-1) (min 1 (raw 0))) +
         (2 / 3 : ℝ) * (ratWordToReal res.1 * max (-1) (min 1 (raw 1))))| ≤ 1 / 16) ∧
    -- 5. Two-point time grid (`contGridBits r6Input = 1`, `2^1 = 2`) with bias `≤ 1/16 = ε/8`
    contGridBits r6Input = 1 ∧ 2 ^ contGridBits r6Input = 2 ∧
    (∀ (H H₀ : HermitianMat (QubitVec 1) ℂ) (_hH₀ : ‖H₀.mat‖ ≤ r6Input.kappa)
      (Q : Fin 2 → HermitianMat (QubitVec 1) ℂ) (_hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
      (ψ : Ket (QubitVec 1))
      (_hΔ : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ r6Input.lam),
      |contTiedTarget H H₀ Q r6Input.betaMat r6Input.T (MState.pure ψ) 0 -
        contGridTiedTarget H H₀ Q r6Input.betaMat r6Input.T 1 (MState.pure ψ) 0| ≤ 1 / 16) ∧
    -- 6. Concrete nearly zero residual (`Δ_Z = 1/100 > 0`, early stop within `1/100 < ε`)
    (let Δ_nz := vecNorm ((pauliZ1QubitHerm.mat - ((MState.pure r6NearZeroKet).exp_val pauliZ1QubitHerm : ℂ) • 1) *ᵥ
        r6NearZeroKet.vec)
     Δ_nz = 1 / 100 ∧
     r6Input.A * (Real.arcsin (Δ_nz / r6Input.lam) / Real.pi) < 1 / 4 ∧
     ∀ (H₀ : HermitianMat (QubitVec 1) ℂ) (Q : Fin 2 → HermitianMat (QubitVec 1) ℂ) (_hQ : ∀ j, ‖(Q j).mat‖ ≤ 1),
       |(0 : ℝ) - contTiedTarget pauliZ1QubitHerm H₀ Q r6Input.betaMat r6Input.T (MState.pure r6NearZeroKet) 0| ≤ 1 / 100) := by
  intro d_eighth d_sixteenth res W_f
  rcases r6Input_valid with ⟨hV, hlam, hT, hbeta, heps, hkap, hdel, hL, htau, hA, hb0, hb1⟩
  have hA_gt : 1 < r6Input.A := by rw [hA]; norm_num
  -- 1. `1/3` is non-dyadic
  have h13_nondy : ∀ (k : ℕ) (z : ℤ), (z : ℝ) / (2 : ℝ) ^ k ≠ 1 / 3 := fun k z h => by
    have hmul : 3 * (z : ℝ) = (2 : ℝ) ^ k := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k] at h; linarith
    have hZ : (3 : ℤ) * z = (2 : ℤ) ^ k := by exact_mod_cast hmul
    have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨z, hZ.symm⟩
    have hmod : ((2 : ℤ) ^ k) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
    have hne0 : ∀ m : ℕ, ((2 : ℤ) ^ m) % 3 ≠ 0 := fun m => by
      induction m with
      | zero => decide
      | succ m ih =>
          rw [pow_succ, Int.mul_emod]
          have hlt := Int.emod_nonneg ((2 : ℤ) ^ m) (by norm_num : (3 : ℤ) ≠ 0)
          have hgt := Int.emod_lt_of_pos ((2 : ℤ) ^ m) (by norm_num : (0 : ℤ) < 3)
          omega
    exact hne0 k hmod
  -- 2. Early exit false, folded phase `1/8`, `k = 3`, `√2 - 1`, `ramComputeClampedScaleAndY`
  have hearly : (ramCheckEarlyA r6Input).val = false := by
    rw [ramCheckEarlyA_val r6Input hV, hA, decide_eq_false (by norm_num)]
  have hd8_nat : wordToNat d_eighth = 1 := wordToNat_natToWord_of_lt (by norm_num)
  have hd8_R : (wordToNat d_eighth : ℝ) / (2 : ℝ) ^ (3 : ℕ) = 1 / 8 := by rw [hd8_nat]; norm_num
  have hstop8 : (ramCheckStage1Stop r6Input 3 d_eighth).val = false := by
    rw [ramCheckStage1Stop_val r6Input hV 3 d_eighth, hA, hd8_R, decide_eq_false (by norm_num)]
  have hodd8 : wordToNat (ramLeastOddAmp 3 d_eighth).val = 1 := by
    rw [(ramLeastOddAmp_val 3 d_eighth).1, hd8_nat]; decide
  have hratio_exact : calibRatio 3 (1 / 8 : ℝ) = Real.sqrt 2 - 1 := calibRatio_three_eighth_eq_sqrt2_sub_one
  have hall := ramComputeClampedScaleAndY_all_branches r6Input hV hA_gt 3 d_eighth 3 24
  have happrox := ramApproxCalibRatio_spec 3 d_eighth 3 24 (by omega)
    (by rw [hd8_R]; norm_num) (by rw [hd8_R]; norm_num) (by rw [hd8_R]; norm_num)
  dsimp only at happrox
  rw [hd8_R, hratio_exact] at happrox
  set rHat := (ramApproxCalibRatio 3 d_eighth 3 24).val
  have herr_rHat : |(wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ) - (Real.sqrt 2 - 1)| ≤ 1 / 256 := by
    refine happrox.trans ?_; norm_num
  have hsq2_lo : (1.41 : ℝ) < Real.sqrt 2 := by
    have h1 : (1.41 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith only [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 < (1.42 : ℝ) := by
    have h1 : (2 : ℝ) < (1.42 : ℝ) ^ 2 := by norm_num
    nlinarith only [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hr_bounds := abs_le.mp herr_rHat
  have hcl_eq : ratWordToReal res.1 = (wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ) := by
    have h1 := hall.2.2.1
    rw [hlam, htau, one_mul] at h1
    have hlo : (1 / 4 : ℝ) / 4 ≤ (wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ) := by
      linarith only [hr_bounds.1, hsq2_lo]
    have hhi : (wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ) ≤ 2 * 1 := by
      linarith only [hr_bounds.2, hsq2_hi]
    rw [h1, min_eq_right hhi, max_eq_right hlo]
  have hres1_err : |ratWordToReal res.1 - (Real.sqrt 2 - 1)| ≤ 1 / 256 := by rw [hcl_eq]; exact herr_rHat
  have hres2_eq : wordToNat res.2 = 2 := by
    have hceil := hall.2.2.2.2.1
    rw [hceil, htau, hcl_eq]
    have hgt1 : (1 : ℝ) < ((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4) := by
      linarith only [hr_bounds.1, hsq2_lo]
    have hle2 : ((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4) ≤ (2 : ℕ) := by
      push_cast; linarith only [hr_bounds.2, hsq2_hi]
    have h2 : Nat.ceil (((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4)) ≤ 2 := Nat.ceil_le.mpr hle2
    have h1 : 1 < Nat.ceil (((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4)) := by
      by_contra hle; push Not at hle
      have hleR : ((Nat.ceil (((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith only [hleR, hgt1, Nat.le_ceil (((wordToNat rHat : ℝ) / (2 : ℝ) ^ (24 : ℕ)) / (1 / 4))]
    omega
  have hramZ := ramComputeClampedScaleAndY_ramZero r6Input 3 d_eighth 3 24
  -- 3. Exact tie at folded phase `1/16`
  have hstop16 : (ramCheckStage1Stop r6Input 4 d_sixteenth).val = true := by
    have hd16 : wordToNat d_sixteenth = 1 := wordToNat_natToWord_of_lt (by norm_num)
    rw [ramCheckStage1Stop_val r6Input hV 4 d_sixteenth, hA, hd16, decide_eq_true (by norm_num)]
  -- 4. Tied row `[1/3, 2/3]` with `ramClipAndTiedOutput` at `s_out = 7`
  have hclip_tied : ∀ raw : Fin 2 → ℝ,
      |(intWordToInt ((ramClipAndTiedOutput W_f 7 r6Input res.1 false
          (fun j => encodeRawForClip 7 (raw j))).val 0) : ℝ) / (2 : ℝ) ^ 14 -
        ((1 / 3 : ℝ) * (ratWordToReal res.1 * max (-1) (min 1 (raw 0))) +
         (2 / 3 : ℝ) * (ratWordToReal res.1 * max (-1) (min 1 (raw 1))))| ≤ 1 / 16 := fun raw => by
    have hf0 : 0 ≤ ratWordToReal res.1 := le_trans (by rw [htau]; norm_num) hall.2.2.2.1.1
    have h1 := ramClipAndTiedOutput_err_le W_f 7 r6Input hV res.1 hall.1 hf0 hall.2.2.2.1.2 false raw 0
    rw [Fin.sum_univ_two, hb0, hb1, hT, hbeta, hlam] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    exact h1.trans (by norm_num)
  -- 5. Two-point time grid (`contGridBits r6Input = 1`)
  have hmgrid : contGridBits r6Input = 1 := by
    unfold contGridBits; rw [hbeta, hT, hlam, hkap, heps]
    have hval : 16 * (1 : ℝ) * 1 ^ 2 * 1 * (1 / 16) / (1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.ceil_natCast, max_eq_right (by omega : 1 ≤ 2)]
    decide
  have hgrid_bias : ∀ (H H₀ : HermitianMat (QubitVec 1) ℂ) (_hH₀ : ‖H₀.mat‖ ≤ r6Input.kappa)
      (Q : Fin 2 → HermitianMat (QubitVec 1) ℂ) (_hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
      (ψ : Ket (QubitVec 1))
      (_hΔ : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ r6Input.lam),
      |contTiedTarget H H₀ Q r6Input.betaMat r6Input.T (MState.pure ψ) 0 -
        contGridTiedTarget H H₀ Q r6Input.betaMat r6Input.T 1 (MState.pure ψ) 0| ≤ 1 / 16 := by
    intro H H₀ hH₀ Q hQ ψ hΔ
    have h1 := cont_tied_grid_bias_le r6Input hV H H₀ hH₀ Q hQ ψ hΔ 0
    rw [hmgrid, heps] at h1; linarith
  -- 6. Concrete nearly zero residual (`Δ_Z = 1/100`) on `r6NearZeroKet`!
  let θ : ℝ := Real.arcsin (1 / 100) / 2
  have hΔ_nz : vecNorm ((pauliZ1QubitHerm.mat - ((MState.pure r6NearZeroKet).exp_val pauliZ1QubitHerm : ℂ) • 1) *ᵥ
      r6NearZeroKet.vec) = 1 / 100 := by
    let e : QubitVec 1 ≃ Qubit := Equiv.funUnique (Fin 1) Qubit
    have hket0 : r6NearZeroKet.vec (e.symm 0) = (Real.cos θ : ℂ) := by
      change (if (0 : Qubit) = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) = _; simp
    have hket1 : r6NearZeroKet.vec (e.symm 1) = (Real.sin θ : ℂ) := by
      change (if (1 : Qubit) = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) = _; simp
    have hZ_act : ∀ q : QubitVec 1, (pauliZ1QubitHerm.mat *ᵥ r6NearZeroKet.vec) q =
        if q 0 = 0 then (Real.cos θ : ℂ) else -(Real.sin θ : ℂ) := fun q => by
      change ∑ b : QubitVec 1, (∏ i : Fin 1, pauli1Mat Pauli1.Z (q i) (b i)) * r6NearZeroKet.vec b = _
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two, hket0, hket1]
      simp only [Fin.prod_univ_one, e, Equiv.funUnique_symm_apply, pauli1Mat, Qubit.Z, Matrix.of_apply]
      generalize q 0 = a; fin_cases a <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hZ0 : (pauliZ1QubitHerm.mat *ᵥ r6NearZeroKet.vec) (e.symm 0) = (Real.cos θ : ℂ) := by
      rw [hZ_act]; change (if (0 : Qubit) = 0 then (Real.cos θ : ℂ) else -(Real.sin θ : ℂ)) = _; simp
    have hZ1 : (pauliZ1QubitHerm.mat *ᵥ r6NearZeroKet.vec) (e.symm 1) = -(Real.sin θ : ℂ) := by
      rw [hZ_act]; change (if (1 : Qubit) = 0 then (Real.cos θ : ℂ) else -(Real.sin θ : ℂ)) = _; simp
    have hE_eq : (MState.pure r6NearZeroKet).exp_val pauliZ1QubitHerm = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [pure_exp_val_eq_vecInner_re]
      unfold vecInner; rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two, hZ0, hZ1, hket0, hket1]
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsq : vecNormSq ((pauliZ1QubitHerm.mat - ((MState.pure r6NearZeroKet).exp_val pauliZ1QubitHerm : ℂ) • 1) *ᵥ
        r6NearZeroKet.vec) = (1 / 100 : ℝ) ^ 2 := by
      unfold vecNormSq; rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hZ0, hZ1, hket0, hket1, hE_eq]
      have hcs := Real.cos_sq_add_sin_sq θ
      have h0R : Real.cos θ - (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos θ = 2 * Real.sin θ ^ 2 * Real.cos θ := by
        have hfac : Real.cos θ - (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos θ - 2 * Real.sin θ ^ 2 * Real.cos θ =
            (1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * Real.cos θ := by ring
        rw [hcs, sub_self, zero_mul] at hfac; linarith only [hfac]
      have h1R : -Real.sin θ - (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.sin θ = -2 * Real.cos θ ^ 2 * Real.sin θ := by
        have hfac : -Real.sin θ - (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.sin θ - (-2 * Real.cos θ ^ 2 * Real.sin θ) =
            (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) * Real.sin θ := by ring
        rw [hcs, sub_self, zero_mul] at hfac; linarith only [hfac]
      have h0 : (Real.cos θ : ℂ) - ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) * (Real.cos θ : ℂ) =
          ((2 * Real.sin θ ^ 2 * Real.cos θ : ℝ) : ℂ) := by exact_mod_cast h0R
      have h1 : -(Real.sin θ : ℂ) - ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) * (Real.sin θ : ℂ) =
          ((-2 * Real.cos θ ^ 2 * Real.sin θ : ℝ) : ℂ) := by exact_mod_cast h1R
      rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hsin2 : 2 * Real.sin θ * Real.cos θ = 1 / 100 := by
        have h := Real.sin_two_mul θ
        have h2θ : 2 * θ = Real.arcsin (1 / 100) := by dsimp only [θ]; ring
        rw [h2θ, Real.sin_arcsin (by norm_num) (by norm_num)] at h
        exact h.symm
      calc (2 * Real.sin θ ^ 2 * Real.cos θ) ^ 2 + (-2 * Real.cos θ ^ 2 * Real.sin θ) ^ 2
          = (2 * Real.sin θ * Real.cos θ) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = (1 / 100 : ℝ) ^ 2 * 1 := by rw [hsin2]; linarith only [hcs]
        _ = (1 / 100 : ℝ) ^ 2 := by ring
    unfold vecNorm; rw [hsq, Real.sqrt_sq (by norm_num)]
  have hnz_small : r6Input.A * (Real.arcsin ((1 / 100 : ℝ) / r6Input.lam) / Real.pi) < 1 / 4 := by
    rw [hA, hlam, div_one]
    have hsin_ge : (1 / 8 : ℝ) ≤ Real.sin (Real.pi / 16) := by
      have h := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi / 16) (by linarith [Real.pi_pos])
      have hrew : 2 / Real.pi * (Real.pi / 16) = 1 / 8 := by field_simp [Real.pi_pos.ne']; norm_num
      linarith
    have hlt_sin : (1 / 100 : ℝ) < Real.sin (Real.pi / 16) := by linarith
    have harc_lt : Real.arcsin (1 / 100) < Real.pi / 16 := by
      have hmono := Real.arcsin_lt_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 100) hlt_sin (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hmono
    have hdiv : Real.arcsin (1 / 100) / Real.pi < 1 / 16 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith
    linarith
  have hnz_err : ∀ (H₀ : HermitianMat (QubitVec 1) ℂ) (Q : Fin 2 → HermitianMat (QubitVec 1) ℂ) (_hQ : ∀ j, ‖(Q j).mat‖ ≤ 1),
      |(0 : ℝ) - contTiedTarget pauliZ1QubitHerm H₀ Q r6Input.betaMat r6Input.T (MState.pure r6NearZeroKet) 0| ≤ 1 / 100 := by
    intro H₀ Q hQ
    rw [zero_sub, abs_neg]
    have h := cont_tied_abs_le_of_Delta pauliZ1QubitHerm H₀ Q hQ r6Input.betaMat hV.T_pos hV.beta_row r6NearZeroKet 0
    dsimp only at h
    rw [hbeta, hT, one_mul, one_mul] at h
    rw [hT]
    exact h.trans_eq hΔ_nz
  refine ⟨h13_nondy, hA, hearly, hstop8, hodd8, hratio_exact, hres1_err, hres2_eq, hramZ.1, hramZ.2.1,
    hstop16, hclip_tied, hmgrid, by rw [hmgrid]; norm_num, hgrid_bias, hΔ_nz, by rw [hΔ_nz]; exact hnz_small, hnz_err⟩

/-- Concrete R5 finite-word input (`w_in = 16`, `M = 2`, `B_tied = 1`):
    `λ = 1, T = 1/2, β = 1, ε = 1/2, κ = 1/8, δ = 1/4`, tied row `[1/2, 1/2]` (`L = 1, A = 2`). -/
def r5Input : GradFiniteInput 2 1 16 where
  lam_w      := r6RatWord 1 1
  T_w        := r6RatWord 1 2
  eps_w      := r6RatWord 1 2
  beta_w     := r6RatWord 1 1
  kappa_w    := r6RatWord 1 8
  delta_w    := r6RatWord 1 4
  beta_mat_w := fun _ _ => r6RatWord 1 2

/-- **End-to-End R5 Headline Instantiation:**
    Directly instantiates `cor_adapt_uccsd_pairs_recycled_continuous solovayKitaevInstance` on
    R5's exact parameters (`n = 1, a_H = 0, H = U_H = Z, H₀ = 0, λ = β = 1, T = ε = 1/2, δ = 1/4,
    M = 2, B_tied = 1`), extracting the actual protocol `P_rec` and certifying `L = 1`, `A = 2`,
    `runStage1 = true`, `stage1InitialPrepCalls = 2 * (2 * k_med + 1)`, and **joint peak live
    width `≤ 4 = 2 * (1 + 1) + 0`** across BOTH Stage 1 AND Stage 2 (plus the `3/4` continuous
    derivative accuracy + `actualOracleCalls` event on `U_ref = 1`)! -/
theorem regression_R5_headline_instantiation :
    r5Input.L = 1 ∧ r5Input.A = 2 ∧
    let P_list : Fin 2 → PauliString 1 := ![fun _ => Pauli1.X, fun _ => Pauli1.Z]
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample (contGridBits r5Input) c).val)
      (ramUnifBitWordDist (contGridBits r5Input))
    let V_grid := contGridSuffix (0 : HermitianMat (QubitVec 1) ℂ) r5Input.T (contGridBits r5Input)
    let hV_grid := contGridSuffix_unitary (0 : HermitianMat (QubitVec 1) ℂ) r5Input.T (contGridBits r5Input)
    ∃ P_rec : RecycledTwoStageProtocol solovayKitaevInstance 1 0 (Fin 1 → ℝ),
      P_rec.runStage1 = true ∧
      0 < P_rec.stage1OracleCalls ∧
      0 < P_rec.stage1LiveQubits ∧
      P_rec.stage1InitialPrepCalls = 2 * (2 * P_rec.k_med + 1) ∧
      (∀ τ : P_rec.Transcript, P_rec.batchSize τ ≤ 2 ∧ P_rec.peakLiveQubits τ ≤ 4) ∧
      let U_evol := unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) r5Input.T * (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ)
      let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
        Submonoid.mul_mem _ (unitaryEvol_unitary _ _) (Submonoid.one_mem _)
      let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet 1)
      let contTarget := contTiedTarget pauliZ1QubitHerm 0 (fun j => pauliHerm (P_list j))
        r5Input.betaMat r5Input.T (MState.pure ψ)
      (3 / 4 : ℝ) ≤ probEvent (P_rec.runLaw U_evol hU_evol pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1
          p_grid V_grid hV_grid) (fun τ => |P_rec.output τ 0 - contTarget 0| ≤ 1 / 2) := by
  have h11 := r6RatWord_spec (p := 1) (q := 1) (by omega) (by norm_num) (by omega) (by norm_num)
  have h12 := r6RatWord_spec (p := 1) (q := 2) (by omega) (by norm_num) (by omega) (by norm_num)
  have h18 := r6RatWord_spec (p := 1) (q := 8) (by omega) (by norm_num) (by omega) (by norm_num)
  have h14 := r6RatWord_spec (p := 1) (q := 4) (by omega) (by norm_num) (by omega) (by norm_num)
  have hlam : r5Input.lam = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hT : r5Input.T = 1 / 2 := by change ratWordToReal (r6RatWord 1 2) = 1 / 2; rw [h12.2.2]; norm_num
  have heps : r5Input.eps = 1 / 2 := by change ratWordToReal (r6RatWord 1 2) = 1 / 2; rw [h12.2.2]; norm_num
  have hbeta : r5Input.beta = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hkap : r5Input.kappa = 1 / 8 := by change ratWordToReal (r6RatWord 1 8) = 1 / 8; rw [h18.2.2]; norm_num
  have hdel : r5Input.delta = 1 / 4 := by change ratWordToReal (r6RatWord 1 4) = 1 / 4; rw [h14.2.2]; norm_num
  have hL : r5Input.L = 1 := by unfold GradFiniteInput.L; rw [hlam, hT, heps]; norm_num
  have htau : r5Input.tau = 1 / 2 := by unfold GradFiniteInput.tau; rw [heps, hbeta, hT]; norm_num
  have hA : r5Input.A = 2 := by unfold GradFiniteInput.A; rw [hlam, htau]; norm_num
  have hV : r5Input.Valid :=
    { lam_num_pos := h11.1, lam_den_pos := h11.2.1,
      T_num_pos := h12.1, T_den_pos := h12.2.1,
      eps_num_pos := h12.1, eps_den_pos := h12.2.1,
      beta_num_pos := h11.1, beta_den_pos := h11.2.1,
      kappa_num_pos := h18.1, kappa_den_pos := h18.2.1,
      delta_num_pos := h14.1, delta_den_pos := h14.2.1,
      betaMat_den_pos := fun _ _ => h12.2.1,
      beta_ge1 := by rw [hbeta],
      delta_lt_half := by rw [hdel]; norm_num,
      beta_row := fun b => by
        fin_cases b
        change ∑ _ : Fin 2, |ratWordToReal (r6RatWord 1 2)| ≤ r5Input.beta
        rw [Fin.sum_univ_two, h12.2.2, hbeta]; norm_num }
  have hBE : IsBlockEncoding pauliZ1ZeroAncBE (((r5Input.lam⁻¹ : ℝ) : ℂ) • pauliZ1QubitHerm.mat) 1 0 := by
    rw [hlam]; exact pauliZ1ZeroAncBE_isBlockEncoding
  have hH0 : ‖(0 : HermitianMat (QubitVec 1) ℂ).mat‖ ≤ r5Input.kappa := by
    change ‖(0 : Matrix (QubitVec 1) (QubitVec 1) ℂ)‖ ≤ _; rw [norm_zero, hkap]; norm_num
  let P_list : Fin 2 → PauliString 1 := ![fun _ => Pauli1.X, fun _ => Pauli1.Z]
  rcases cor_adapt_uccsd_pairs_recycled_continuous solovayKitaevInstance (n := 1) (M := 2) (a_H := 0)
      le_rfl r5Input hV pauliZ1QubitHerm 0 hH0 pauliZ1ZeroAncBE hBE P_list with
    ⟨P_rec, hrun, hst1_or, hst1_lq, hprep, hall, hper⟩
  have hrun_t : P_rec.runStage1 = true := by
    rw [hrun, ramCheckEarlyA_val r5Input hV, hA, decide_eq_false (by norm_num)]; rfl
  rcases hper 1 (Submonoid.one_mem _) with ⟨_, hprob⟩
  refine ⟨hL, hA, P_rec, hrun_t, hst1_or.mp hrun_t, hst1_lq.mp hrun_t, hprep hrun_t,
    fun τ => ⟨(hall τ).1, (hall τ).2.1⟩, ?_⟩
  rw [hdel] at hprob
  refine (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hprob.trans (probEvent_mono _ fun τ hτ => ?_))
  simpa only [heps] using hτ.2.2 0

/-- Concrete R6 general L.1 finite-word input (`w_in = 16`, `n = 1`, `a_H = a_Q = 0`, `S_Q = 1`,
    `M = 2`, `B_tied = 1`): `β = T = 1`, `λ = ε = 1/2`, `κ = 1/8`, `δ = 1/4`, tied row `[1/3, 2/3]`
    (`L = 1`, `A = 2`, two-point time grid `contGridBits = 1`, zero-table `prepBitOpsPerCopyOf = 1 ≤ 736`)! -/
def r6GenInput : GradFiniteInput 2 1 16 where
  lam_w      := r6RatWord 1 2
  T_w        := r6RatWord 1 1
  eps_w      := r6RatWord 1 2
  beta_w     := r6RatWord 1 1
  kappa_w    := r6RatWord 1 8
  delta_w    := r6RatWord 1 4
  beta_mat_w := fun _ j => if j = 0 then r6RatWord 1 3 else r6RatWord 2 3

/-- **End-to-End R6 General Headline Instantiation (`cor_adapt_uccsd_general_recycled_continuous`):**
    Directly instantiates `cor_adapt_uccsd_general_recycled_continuous solovayKitaevInstance` on
    R6's exact general L.1 instance (`n = 1, a_H = a_Q = 0, S_Q = 1, M = 2, B_tied = 1, β = T = 1,
    λ = ε = 1/2, δ = 1/4, H = Z/2, U_H = Z, Q = (X, Z)`, tied row `[1/3, 2/3]`, two-point zero-table
    dyadic grid `contGridBits r6GenInput = 1`), proving BOTH fresh-batch (`P_fresh`) AND
    retained-batch (`P_ret`) protocols exist with `A = 2`, `runStage1 = true`, `stage1LiveQubits ≤ 2`,
    and the `3/4` continuous `HasDerivAt` accuracy event on `U_ref = 1` with ZERO enlarged caps! -/
theorem regression_R6_headline_instantiation :
    r6GenInput.L = 1 ∧ r6GenInput.A = 2 ∧ contGridBits r6GenInput = 1 ∧
    let H_half : HermitianMat (QubitVec 1) ℂ := (1 / 2 : ℝ) • pauliZ1QubitHerm
    let Q_list : Fin 2 → HermitianMat (QubitVec 1) ℂ :=
      ![pauliHerm (fun _ : Fin 1 => Pauli1.X), pauliHerm (fun _ : Fin 1 => Pauli1.Z)]
    let p_grid := probMap (fun c => (ramDyadicTimeGridSample (contGridBits r6GenInput) c).val)
      (ramUnifBitWordDist (contGridBits r6GenInput))
    let V_grid := contGridSuffix (0 : HermitianMat (QubitVec 1) ℂ) r6GenInput.T (contGridBits r6GenInput)
    let hV_grid := contGridSuffix_unitary (0 : HermitianMat (QubitVec 1) ℂ) r6GenInput.T (contGridBits r6GenInput)
    let U_evol := unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) r6GenInput.T * (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ)
    let hU_evol : U_evol ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary _ _) (Submonoid.one_mem _)
    let ψ := unitaryMulKet U_evol hU_evol (zeroQubitKet 1)
    let contTarget := contTiedTarget H_half 0 Q_list r6GenInput.betaMat r6GenInput.T (MState.pure ψ)
    (∃ P_fresh : RecycledTwoStageProtocol solovayKitaevInstance 1 0 (Fin 1 → ℝ),
      P_fresh.runStage1 = true ∧ P_fresh.stage1LiveQubits ≤ 2 ∧
      (3 / 4 : ℝ) ≤ probEvent (P_fresh.runLaw U_evol hU_evol pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1
          p_grid V_grid hV_grid) (fun τ => |P_fresh.output τ 0 - contTarget 0| ≤ 1 / 2)) ∧
    (∃ P_ret : RecycledTwoStageProtocol solovayKitaevInstance 1 0 (Fin 1 → ℝ),
      P_ret.runStage1 = true ∧ P_ret.stage1LiveQubits ≤ 2 ∧
      (3 / 4 : ℝ) ≤ probEvent (P_ret.runLaw U_evol hU_evol pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1
          p_grid V_grid hV_grid) (fun τ => |P_ret.output τ 0 - contTarget 0| ≤ 1 / 2)) := by
  have h11 := r6RatWord_spec (p := 1) (q := 1) (by omega) (by norm_num) (by omega) (by norm_num)
  have h12 := r6RatWord_spec (p := 1) (q := 2) (by omega) (by norm_num) (by omega) (by norm_num)
  have h18 := r6RatWord_spec (p := 1) (q := 8) (by omega) (by norm_num) (by omega) (by norm_num)
  have h14 := r6RatWord_spec (p := 1) (q := 4) (by omega) (by norm_num) (by omega) (by norm_num)
  have h13 := r6RatWord_spec (p := 1) (q := 3) (by omega) (by norm_num) (by omega) (by norm_num)
  have h23 := r6RatWord_spec (p := 2) (q := 3) (by omega) (by norm_num) (by omega) (by norm_num)
  have hlam : r6GenInput.lam = 1 / 2 := by change ratWordToReal (r6RatWord 1 2) = 1 / 2; rw [h12.2.2]; norm_num
  have hT : r6GenInput.T = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have heps : r6GenInput.eps = 1 / 2 := by change ratWordToReal (r6RatWord 1 2) = 1 / 2; rw [h12.2.2]; norm_num
  have hbeta : r6GenInput.beta = 1 := by change ratWordToReal (r6RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hkap : r6GenInput.kappa = 1 / 8 := by change ratWordToReal (r6RatWord 1 8) = 1 / 8; rw [h18.2.2]; norm_num
  have hdel : r6GenInput.delta = 1 / 4 := by change ratWordToReal (r6RatWord 1 4) = 1 / 4; rw [h14.2.2]; norm_num
  have hb0 : r6GenInput.betaMat 0 0 = 1 / 3 := by
    change ratWordToReal (if (0 : Fin 2) = 0 then r6RatWord 1 3 else r6RatWord 2 3) = 1 / 3
    simp only [↓reduceIte, h13.2.2]; norm_num
  have hb1 : r6GenInput.betaMat 0 1 = 2 / 3 := by
    change ratWordToReal (if (1 : Fin 2) = 0 then r6RatWord 1 3 else r6RatWord 2 3) = 2 / 3
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h23.2.2]; norm_num
  have hL : r6GenInput.L = 1 := by unfold GradFiniteInput.L; rw [hlam, hT, heps]; norm_num
  have htau : r6GenInput.tau = 1 / 4 := by unfold GradFiniteInput.tau; rw [heps, hbeta, hT]; norm_num
  have hA : r6GenInput.A = 2 := by unfold GradFiniteInput.A; rw [hlam, htau]; norm_num
  have hmgrid : contGridBits r6GenInput = 1 := by
    unfold contGridBits; rw [hbeta, hT, hlam, hkap, heps]
    have hval : 16 * (1 : ℝ) * 1 ^ 2 * (1 / 2) * (1 / 8) / (1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.ceil_natCast, max_eq_right (by omega : 1 ≤ 2)]; decide
  have hV : r6GenInput.Valid :=
    { lam_num_pos := h12.1, lam_den_pos := h12.2.1,
      T_num_pos := h11.1, T_den_pos := h11.2.1,
      eps_num_pos := h12.1, eps_den_pos := h12.2.1,
      beta_num_pos := h11.1, beta_den_pos := h11.2.1,
      kappa_num_pos := h18.1, kappa_den_pos := h18.2.1,
      delta_num_pos := h14.1, delta_den_pos := h14.2.1,
      betaMat_den_pos := fun b j => by fin_cases j <;> simp [r6GenInput, h13.2.1, h23.2.1],
      beta_ge1 := by rw [hbeta],
      delta_lt_half := by rw [hdel]; norm_num,
      beta_row := fun b => by
        fin_cases b
        change ∑ j : Fin 2, |r6GenInput.betaMat 0 j| ≤ r6GenInput.beta
        rw [Fin.sum_univ_two, hb0, hb1, hbeta]; norm_num }
  let H_half : HermitianMat (QubitVec 1) ℂ := (1 / 2 : ℝ) • pauliZ1QubitHerm
  have hBE_H : IsBlockEncoding pauliZ1ZeroAncBE (((r6GenInput.lam⁻¹ : ℝ) : ℂ) • H_half.mat) 1 0 := by
    have hmat : (((r6GenInput.lam⁻¹ : ℝ) : ℂ) • H_half.mat) = (((1⁻¹ : ℝ) : ℂ) • pauliZ1QubitHerm.mat) := by
      change (((r6GenInput.lam⁻¹ : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • pauliZ1QubitHerm.mat)) = _
      rw [hlam, smul_smul]; norm_num
    rw [hmat]; exact pauliZ1ZeroAncBE_isBlockEncoding
  let Q_list : Fin 2 → HermitianMat (QubitVec 1) ℂ :=
    ![pauliHerm (fun _ : Fin 1 => Pauli1.X), pauliHerm (fun _ : Fin 1 => Pauli1.Z)]
  have hQ_norm : ∀ j : Fin 2, ‖(Q_list j).mat‖ ≤ 1 := fun j => by
    fin_cases j
    · change ‖pauliMat (fun _ : Fin 1 => Pauli1.X)‖ ≤ 1; exact unitary_opNorm_le_one (pauliMat_unitary _)
    · change ‖pauliMat (fun _ : Fin 1 => Pauli1.Z)‖ ≤ 1; exact unitary_opNorm_le_one (pauliMat_unitary _)
  let U_Q : Fin 2 → Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ :=
    fun j => unitaryZeroAncBlockEnc (Q_list j).mat
  have hBE_Q : ∀ j : Fin 2, IsBlockEncoding (U_Q j) (Q_list j).mat 1 0 := fun j =>
    unitaryZeroAncBlockEnc_isBlockEncoding (Q_list j) (by
      fin_cases j
      · change pauliMat (fun _ : Fin 1 => Pauli1.X) * pauliMat (fun _ : Fin 1 => Pauli1.X) = 1
        exact pauliMat_sq_one _
      · change pauliMat (fun _ : Fin 1 => Pauli1.Z) * pauliMat (fun _ : Fin 1 => Pauli1.Z) = 1
        exact pauliMat_sq_one _)
  have hH0 : ‖(0 : HermitianMat (QubitVec 1) ℂ).mat‖ ≤ r6GenInput.kappa := by
    change ‖(0 : Matrix (QubitVec 1) (QubitVec 1) ℂ)‖ ≤ _; rw [norm_zero, hkap]; norm_num
  rcases cor_adapt_uccsd_general_recycled_continuous solovayKitaevInstance (n := 1) (M := 2) (a_H := 0) (a_Q := 0) (S_Q := 1)
      le_rfl (by omega) r6GenInput hV H_half 0 hH0 pauliZ1ZeroAncBE hBE_H Q_list hQ_norm U_Q hBE_Q with
    ⟨⟨P_f, hrf, _, _, _, hfq, _, hpf⟩, ⟨P_r, hrr, _, _, _, hrq, _, hpr⟩⟩
  have hrf_t : P_f.runStage1 = true := by
    rw [hrf, ramCheckEarlyA_val r6GenInput hV, hA, decide_eq_false (by norm_num)]; rfl
  have hrr_t : P_r.runStage1 = true := by
    rw [hrr, ramCheckEarlyA_val r6GenInput hV, hA, decide_eq_false (by norm_num)]; rfl
  rcases hpf 1 (Submonoid.one_mem _) with ⟨_, hpf_pr⟩
  rcases hpr 1 (Submonoid.one_mem _) with ⟨_, hpr_pr⟩
  rw [hdel] at hpf_pr hpr_pr
  refine ⟨hL, hA, hmgrid,
    ⟨P_f, hrf_t, hfq, (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hpf_pr.trans (probEvent_mono _ fun τ hτ => by
      simpa only [heps] using hτ.2.2.2.2 0))⟩,
    ⟨P_r, hrr_t, hrq, (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hpr_pr.trans (probEvent_mono _ fun τ hτ => by
      simpa only [heps] using hτ.2.2.2 0))⟩⟩

end RegressionR6

end

end WUP.ADAPTGradients
