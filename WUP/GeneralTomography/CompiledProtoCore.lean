/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.CompiledProtoCore:
Genuine Finite-Precision Quantum & Classical Compilation Primitives for Main Theorem 2
(`thm:main-general`) and Theorem H.8 (`thm:probe-space`):
- Section 1: Generalized clean-workspace simulation (`clean_sim_general_anc_of_ge`),
  clean-ancilla POVM (`cleanSimPOVM`) with uniform Born-rule TV bound (`cleanSimPOVM_tvDist_le`),
  global-phase invariance (`unitaryEvol_add_smul_one_measure_eq`), sequential clean-simulation
  composition (`cleanSimSeq_vec_err`), and product-distribution / rounded-uniform TV bounds.
- Section 2: Exact compiled effect & filtered-effect block encodings (`effectBlockEnc`,
  `filteredEffectBlockEnc`), exact shared-QSVT Hamiltonian LCU (`sharedQSVTBlockEnc`),
  exact CountSketch hashed-slot Hamiltonian LCU (`hashedSlotBlockEnc`), and exact retained-batch
  layer-pulse LCU (`keepPulseLayerBlockEnc`).
- Section 3: Concrete finite-precision compiled shot/stage POVMs and uniform TV bounds for
  all three branches (fresh unfiltered with Hoeffding abort, retained batch with finite
  `2^{p_bits}`-grid midpoint seed discretization, and space-optimal CountSketch with Stinespring
  multi-slot clean simulation + `M`-bit rounded extra coins).
-/

import WUP.GeneralTomography
import WUP.Foundations.CompiledProtocol

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 1: Clean-Simulation POVM, Phase Invariance, Sequential Clean Sim & Product TV -/

section CleanSimPOVM

open scoped Matrix.Norms.L2Operator

/-- Polymorphic clean-workspace Hamiltonian simulation (`lem:clean-sim`) accepting ANY step count
    `r ≥ max 1 ⌈2 |t|⌉₊` and Taylor truncation `m ≥ ⌈2 log₂(4 r / ξ)⌉₊`, so multiple pulses can
    share ONE fixed clean workspace type `TaylorAnc m A`. -/
theorem clean_sim_general_anc_of_ge {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (hU : U_A ∈ Matrix.unitaryGroup (A × d) ℂ)
    (H : HermitianMat d ℂ) (hH : zeroBlock U_A = H.mat)
    (t : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {r m : ℕ} (hr1 : 1 ≤ r) (hrt : 2 * |t| ≤ (r : ℝ))
    (hm : 2 * Real.logb 2 (4 * (r : ℝ) / ξ) ≤ (m : ℝ)) :
    let V := cleanSimUnitary U_A t r m
    V ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ ∧
    ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
      (ψ : EuclideanSpace ℂ (d × ref)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H t)) ψ)‖ ≤ ξ := by
  intro V
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_norm : ‖H.mat‖ ≤ 1 := by rw [← hH]; exact zeroBlock_norm_le_one hU
  let x : ℝ := t / (r : ℝ)
  have hx : |x| ≤ 1 / 2 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    linarith
  let W := taylorLCUUnitary (m := m) U_A x
  let Vstep := cleanSimStepUnitary (m := m) U_A x
  have hW_u : W ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := taylorLCUUnitary_unitary hU hx
  have hUx_u : unitaryEvol H x ∈ Matrix.unitaryGroup d ℂ := unitaryEvol_unitary H x
  have hoaa := oblivious_aa_cubic_block hW_u hUx_u
  have hVstep_u : Vstep ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := hoaa.1
  have hV_u : V ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := Submonoid.pow_mem _ hVstep_u r
  have htrunc : ‖zeroBlock W - (1 / 2 : ℂ) • unitaryEvol H x‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    rw [taylorLCUUnitary_zeroBlock U_A hx, hH]
    exact taylor_truncation_error H hA_norm hx m
  have hblock : ‖zeroBlock Vstep - unitaryEvol H x‖ ≤ 8 * (2 : ℝ) ^ (-(m : ℤ)) :=
    (hoaa.2.2.2 m htrunc).1.trans (hoaa.2.2.2 m htrunc).2
  have h16_le : 16 * (2 : ℝ) ^ (-(m : ℤ)) ≤ (ξ / (r : ℝ)) ^ 2 := by
    have hpos : 0 < 4 * (r : ℝ) / ξ := by positivity
    have hpow_le : (4 * (r : ℝ) / ξ) ^ 2 ≤ (2 : ℝ) ^ m := by
      have hbase : (4 * (r : ℝ) / ξ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (4 * (r : ℝ) / ξ)) := by
        rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
      rw [hbase, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    rw [_root_.zpow_neg, zpow_natCast]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [mul_inv_le_iff₀ h2m_pos]
    have hsq : (ξ / (r : ℝ)) ^ 2 * (4 * (r : ℝ) / ξ) ^ 2 = 16 := by
      field_simp [hξ0.ne', hr_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg (ξ / (r : ℝ)))
    linarith
  have hstep_err : ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
      (ψ : EuclideanSpace ℂ (d × ref)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H x)) ψ)‖ ≤
        ξ / (r : ℝ) := by
    intro ref _ _ ψ hψ
    have hsq := clean_step_vec_error hVstep_u hUx_u (ε := 8 * (2 : ℝ) ^ (-(m : ℤ))) hblock ψ hψ
    have h2e : 2 * (8 * (2 : ℝ) ^ (-(m : ℤ))) ≤ (ξ / (r : ℝ)) ^ 2 := by linarith
    have hsq2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H x)) ψ)‖ ^ 2 ≤
        (ξ / (r : ℝ)) ^ 2 := hsq.trans h2e
    have hnn : 0 ≤ ξ / (r : ℝ) := by positivity
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean ψ) -
      embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H x)) ψ))]
  refine ⟨hV_u, fun {ref} _ _ ψ hψ => ?_⟩
  have hiter := clean_iter_vec_error hVstep_u hUx_u (fun φ hφ => hstep_err φ hφ) r ψ hψ
  have hpow_evol : (unitaryEvol H x) ^ r = unitaryEvol H t := by
    have hr_mul : (r : ℝ) * x = t := by dsimp only [x]; field_simp [hr_pos.ne']
    have hpow_gen : ∀ k : ℕ, (unitaryEvol H x) ^ k = unitaryEvol H ((k : ℝ) * x) := by
      intro k
      induction k with
      | zero => simp [unitaryEvol_zero]
      | succ k ih =>
          rw [pow_succ, ih, ← unitaryEvol_add, Nat.cast_succ]
          congr 1; ring
    rw [hpow_gen r, hr_mul]
  rw [hpow_evol] at hiter
  have hmul : (r : ℝ) * (ξ / (r : ℝ)) = ξ := mul_div_cancel₀ ξ hr_pos.ne'
  rw [hmul] at hiter
  exact hiter

/-- Pure-state Born-rule L1 distance bound for ANY POVM `Λ : POVM Y d`:
    `(1 / 2) ∑_y |⟨ψ | Λ_y | ψ⟩ - ⟨χ | Λ_y | χ⟩| ≤ ‖ψ - χ‖` for unit vectors `ψ, χ`. -/
lemma pure_povm_tv_le_vec_diff {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM Y d) (ψ χ : EuclideanSpace ℂ d) (hψ : ‖ψ‖ = 1) (hχ : ‖χ‖ = 1) :
    (1 / 2 : ℝ) * ∑ y : Y,
      |RCLike.re (vecExpVal ψ (Λ.mats y).mat) - RCLike.re (vecExpVal χ (Λ.mats y).mat)| ≤
      ‖ψ - χ‖ := by
  let eigVal : Y → d → ℝ := fun y k => (Λ.mats y).H.eigenvalues k
  let eigVec : Y → d → EuclideanSpace ℂ d := fun y k => (Λ.mats y).H.eigenvectorBasis k
  have heig_nn : ∀ y k, 0 ≤ eigVal y k := fun y k =>
    (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).eigenvalues_nonneg k
  let coeff : Y → d → EuclideanSpace ℂ d → ℂ := fun y k v =>
    ∑ i : d, starRingEnd ℂ ((eigVec y k).ofLp i) * v.ofLp i
  have hbilin : ∀ (y : Y) (u v : EuclideanSpace ℂ d),
      (∑ i : d, starRingEnd ℂ (u.ofLp i) * ((Λ.mats y).mat *ᵥ v.ofLp) i) =
      ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k u) * coeff y k v := by
    intro y u v
    have hspec : (Λ.mats y).mat =
        ((Λ.mats y).H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun k => (eigVal y k : ℂ)) *
          ((Λ.mats y).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      simpa [eigVal, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        (Λ.mats y).H.spectral_theorem
    have hmat_entry : ∀ i j : d,
        (Λ.mats y).mat i j =
        ∑ k : d, (eigVal y k : ℂ) * (eigVec y k).ofLp i * starRingEnd ℂ ((eigVec y k).ofLp j) := by
      intro i j
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Complex.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((Λ.mats y).H.eigenvectorUnitary : Matrix d d ℂ) i k = (eigVec y k).ofLp i := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      have h2 : ((Λ.mats y).H.eigenvectorUnitary : Matrix d d ℂ) j k = (eigVec y k).ofLp j := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [h1, h2]; ring
    simp only [Matrix.mulVec, dotProduct]
    have hL : ∑ i : d, starRingEnd ℂ (u.ofLp i) * ∑ j : d, (Λ.mats y).mat i j * v.ofLp j =
        ∑ k : d, ∑ i : d, ∑ j : d,
          (eigVal y k : ℂ) * (starRingEnd ℂ (u.ofLp i) * (eigVec y k).ofLp i) *
            (starRingEnd ℂ ((eigVec y k).ofLp j) * v.ofLp j) := by
      simp_rw [hmat_entry, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ i : d, ∑ k : d, ∑ j : d,
          (eigVal y k : ℂ) * (starRingEnd ℂ (u.ofLp i) * (eigVec y k).ofLp i) *
            (starRingEnd ℂ ((eigVec y k).ofLp j) * v.ofLp j)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconj : starRingEnd ℂ (coeff y k u) =
        ∑ i : d, starRingEnd ℂ (u.ofLp i) * (eigVec y k).ofLp i := by
      simp only [coeff, map_sum, map_mul, ← Complex.star_def, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj]; dsimp only [coeff]
    rw [Finset.mul_sum (a := (eigVal y k : ℂ)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsum_sq : ∀ v : EuclideanSpace ℂ d,
      ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hC : ((∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ y : Y,
          ((∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : d, starRingEnd ℂ (v.ofLp i) * ((Λ.mats y).mat *ᵥ v.ofLp) i := by
        intro y
        rw [hbilin y v v, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul, mul_assoc]; congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]; rw [Finset.sum_comm]
      have h1 : ∀ i : d,
          ∑ y : Y, starRingEnd ℂ (v.ofLp i) * ((Λ.mats y).mat *ᵥ v.ofLp) i =
          starRingEnd ℂ (v.ofLp i) * v.ofLp i := by
        intro i; rw [← Finset.mul_sum]; congr 1
        have hsum_mat : (∑ y : Y, (Λ.mats y).mat) = 1 := by
          rw [← HermitianMat.mat_finset_sum, Λ.normalized]; rfl
        have hmul : ∑ y : Y, ((Λ.mats y).mat *ᵥ v.ofLp) i = ((∑ y : Y, (Λ.mats y).mat) *ᵥ v.ofLp) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
        rw [hmul, hsum_mat, Matrix.one_mulVec]
      simp_rw [h1]; rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective hC
  let δv : EuclideanSpace ℂ d := ψ - χ
  have hy_bound : ∀ y : Y,
      |RCLike.re (vecExpVal ψ (Λ.mats y).mat) - RCLike.re (vecExpVal χ (Λ.mats y).mat)| ≤
      ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖) := by
    intro y
    have hre_diff :
        |RCLike.re (vecExpVal ψ (Λ.mats y).mat) - RCLike.re (vecExpVal χ (Λ.mats y).mat)| ≤
        ‖vecExpVal ψ (Λ.mats y).mat - vecExpVal χ (Λ.mats y).mat‖ := by
      rw [← map_sub, RCLike.re_eq_complex_re]; exact Complex.abs_re_le_norm _
    have hsplit : vecExpVal ψ (Λ.mats y).mat - vecExpVal χ (Λ.mats y).mat =
        ∑ k : d, (eigVal y k : ℂ) *
          (starRingEnd ℂ (coeff y k δv) * coeff y k ψ +
           starRingEnd ℂ (coeff y k χ) * coeff y k δv) := by
      have h1 : vecExpVal ψ (Λ.mats y).mat =
          ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k ψ) * coeff y k ψ := by
        simpa [vecExpVal, dotProduct, Pi.star_apply, Complex.star_def] using hbilin y ψ ψ
      have h2 : vecExpVal χ (Λ.mats y).mat =
          ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k χ) * coeff y k χ := by
        simpa [vecExpVal, dotProduct, Pi.star_apply, Complex.star_def] using hbilin y χ χ
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : coeff y k δv = coeff y k ψ - coeff y k χ := by
        simp only [coeff, δv, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, map_sub]; ring
    calc |RCLike.re (vecExpVal ψ (Λ.mats y).mat) - RCLike.re (vecExpVal χ (Λ.mats y).mat)|
        ≤ ‖vecExpVal ψ (Λ.mats y).mat - vecExpVal χ (Λ.mats y).mat‖ := hre_diff
      _ ≤ ∑ k : d, ‖(eigVal y k : ℂ) *
            (starRingEnd ℂ (coeff y k δv) * coeff y k ψ +
             starRingEnd ℂ (coeff y k χ) * coeff y k δv)‖ := by rw [hsplit]; exact norm_sum_le _ _
      _ ≤ ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nn y k)]
          have htri := norm_add_le (starRingEnd ℂ (coeff y k δv) * coeff y k ψ)
            (starRingEnd ℂ (coeff y k χ) * coeff y k δv)
          simp only [norm_mul, Complex.norm_conj] at htri
          nlinarith only [htri, heig_nn y k]
  let a : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 δv‖
  let b1 : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 ψ‖
  let b2 : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 χ‖
  have hcs1 : ∑ p : Y × d, a p * b1 p ≤ ‖δv‖ * ‖ψ‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × d)) a b1
    have ha_sq : ∑ p : Y × d, a p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [a, mul_pow, Real.sq_sqrt (heig_nn _ _)]; exact hsum_sq δv
    have hb1_sq : ∑ p : Y × d, b1 p ^ 2 = ‖ψ‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [b1, mul_pow, Real.sq_sqrt (heig_nn _ _)]; exact hsum_sq ψ
    rw [ha_sq, hb1_sq] at hcs
    have hnn1 : 0 ≤ ‖δv‖ * ‖ψ‖ := by positivity
    have hsq : (∑ p : Y × d, a p * b1 p) ^ 2 ≤ (‖δv‖ * ‖ψ‖) ^ 2 := by linarith only [hcs, mul_pow ‖δv‖ ‖ψ‖ 2]
    nlinarith only [hsq, hnn1]
  have hcs2 : ∑ p : Y × d, a p * b2 p ≤ ‖δv‖ * ‖χ‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × d)) a b2
    have ha_sq : ∑ p : Y × d, a p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [a, mul_pow, Real.sq_sqrt (heig_nn _ _)]; exact hsum_sq δv
    have hb2_sq : ∑ p : Y × d, b2 p ^ 2 = ‖χ‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [b2, mul_pow, Real.sq_sqrt (heig_nn _ _)]; exact hsum_sq χ
    rw [ha_sq, hb2_sq] at hcs
    have hnn2 : 0 ≤ ‖δv‖ * ‖χ‖ := by positivity
    have hsq : (∑ p : Y × d, a p * b2 p) ^ 2 ≤ (‖δv‖ * ‖χ‖) ^ 2 := by linarith only [hcs, mul_pow ‖δv‖ ‖χ‖ 2]
    nlinarith only [hsq, hnn2]
  have hsum_ab : ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖) =
      (∑ p : Y × d, a p * b1 p) + (∑ p : Y × d, a p * b2 p) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, b1, b2]
    have hsq : Real.sqrt (eigVal y k) * Real.sqrt (eigVal y k) = eigVal y k :=
      Real.mul_self_sqrt (heig_nn y k)
    calc eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖)
        = (Real.sqrt (eigVal y k) * Real.sqrt (eigVal y k)) *
            ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖) := by rw [hsq]
      _ = Real.sqrt (eigVal y k) * ‖coeff y k δv‖ * (Real.sqrt (eigVal y k) * ‖coeff y k ψ‖) +
          Real.sqrt (eigVal y k) * ‖coeff y k δv‖ * (Real.sqrt (eigVal y k) * ‖coeff y k χ‖) := by ring
  have htot : ∑ y : Y, |RCLike.re (vecExpVal ψ (Λ.mats y).mat) - RCLike.re (vecExpVal χ (Λ.mats y).mat)| ≤
      2 * ‖δv‖ := by
    calc ∑ y : Y, _ ≤ ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ‖ + ‖coeff y k χ‖) :=
          Finset.sum_le_sum fun y _ => hy_bound y
      _ = (∑ p : Y × d, a p * b1 p) + (∑ p : Y × d, a p * b2 p) := hsum_ab
      _ ≤ ‖δv‖ * ‖ψ‖ + ‖δv‖ * ‖χ‖ := add_le_add hcs1 hcs2
      _ = 2 * ‖δv‖ := by rw [hψ, hχ]; ring
  linarith

/-- Lift a POVM `Λ : POVM Y d_sys` to `W × d_sys` as `I_W ⊗ Λ` (discarding ancilla `W`). -/
def liftPOVMLeft {W Y d_sys : Type} [Fintype W] [DecidableEq W] [Fintype Y]
    [Fintype d_sys] [DecidableEq d_sys] (Λ : POVM Y d_sys) : POVM Y (W × d_sys) :=
  let M_of : Y → HermitianMat (W × d_sys) ℂ := fun y =>
    ⟨(1 : Matrix W W ℂ) ⊗ₖ (Λ.mats y).mat, by
      show ((1 : Matrix W W ℂ) ⊗ₖ (Λ.mats y).mat)ᴴ = _
      ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
      by_cases hw : w₁ = w₂
      · subst hw; simp only [↓reduceIte, star_one, one_mul]; exact congrFun₂ (Λ.mats y).H x₁ x₂
      · simp [hw, Ne.symm hw]⟩
  { mats := M_of
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff]
      exact Matrix.PosSemidef.one.kronecker (HermitianMat.zero_le_iff.mp (Λ.nonneg y))
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, M_of y).mat = (1 : HermitianMat (W × d_sys) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
      rw [Matrix.sum_apply]
      change ∑ y : Y, ((1 : Matrix W W ℂ) ⊗ₖ (Λ.mats y).mat) (w₁, x₁) (w₂, x₂) =
        (1 : Matrix (W × d_sys) (W × d_sys) ℂ) (w₁, x₁) (w₂, x₂)
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      have hnorm := congrFun₂ (congrArg HermitianMat.mat Λ.normalized) x₁ x₂
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at hnorm
      by_cases hw : w₁ = w₂
      · simp only [hw, ↓reduceIte, one_mul, true_and]; exact hnorm
      · simp [hw] }

/-- Concrete clean-simulation POVM on `d_sys`: attaches clean ancilla `|0⟩_W`, applies unitary
    `V ∈ U(W × d_sys)`, and measures `Λ` on `d_sys` (discarding `W`). -/
def cleanSimPOVM {W Y d_sys : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [Fintype d_sys] [DecidableEq d_sys]
    (V : Matrix (W × d_sys) (W × d_sys) ℂ) (hV : V ∈ Matrix.unitaryGroup (W × d_sys) ℂ)
    (Λ : POVM Y d_sys) : POVM Y d_sys :=
  let e : d_sys × W ≃ W × d_sys := Equiv.prodComm d_sys W
  let Ve : Matrix (d_sys × W) (d_sys × W) ℂ := Matrix.of fun p q => V (e p) (e q)
  have hVe : Ve ∈ Matrix.unitaryGroup (d_sys × W) ℂ := by
    have hVV := (Matrix.mem_unitaryGroup_iff).mp hV
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ve, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ j : d_sys × W, V (e p) (e j) * star (V (e q) (e j))) =
        ∑ k : W × d_sys, V (e p) k * star (V (e q) k) :=
      Equiv.sum_comp e (fun k => V (e p) k * star (V (e q) k))
    rw [hsum]
    have hpq := congrFun₂ hVV (e p) (e q)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, e.injective.eq_iff] using hpq
  ancillaUnitaryPullbackPOVM Ve hVe (Ket.basis (0 : W)) (pullbackPOVM_equiv e (liftPOVMLeft Λ))

lemma cleanSimPOVM_measure {W Y d_sys : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [Fintype d_sys] [DecidableEq d_sys]
    (V : Matrix (W × d_sys) (W × d_sys) ℂ) (hV : V ∈ Matrix.unitaryGroup (W × d_sys) ℂ)
    (Λ : POVM Y d_sys) (σ : MState d_sys) (y : Y) :
    ((cleanSimPOVM V hV Λ).measure σ y : ℝ) =
      ((liftPOVMLeft (W := W) Λ).measure (mstateConj V hV (MState.pure (Ket.basis (0 : W)) ⊗ᴹ σ)) y : ℝ) := by
  let e : d_sys × W ≃ W × d_sys := Equiv.prodComm d_sys W
  let Ve : Matrix (d_sys × W) (d_sys × W) ℂ := Matrix.of fun p q => V (e p) (e q)
  have hVe : Ve ∈ Matrix.unitaryGroup (d_sys × W) ℂ := by
    have hVV := (Matrix.mem_unitaryGroup_iff).mp hV
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ve, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ j : d_sys × W, V (e p) (e j) * star (V (e q) (e j))) =
        ∑ k : W × d_sys, V (e p) k * star (V (e q) k) :=
      Equiv.sum_comp e (fun k => V (e p) k * star (V (e q) k))
    rw [hsum]
    have hpq := congrFun₂ hVV (e p) (e q)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, e.injective.eq_iff] using hpq
  change ((ancillaUnitaryPullbackPOVM Ve hVe (Ket.basis (0 : W))
    (pullbackPOVM_equiv e (liftPOVMLeft Λ))).measure σ y : ℝ) = _
  rw [ancillaUnitaryPullbackPOVM_measure]
  have hpull : (pullbackPOVM_equiv e (liftPOVMLeft Λ)).measure
      (mstateConj Ve hVe (σ ⊗ᴹ MState.pure (Ket.basis (0 : W)))) =
      (liftPOVMLeft Λ).measure (mstateConj V hV (MState.pure (Ket.basis (0 : W)) ⊗ᴹ σ)) := by
    refine pullbackPOVM_equiv_measure e (liftPOVMLeft Λ) _ _ fun p q => ?_
    change (Ve * (σ ⊗ᴹ MState.pure (Ket.basis (0 : W))).m * Veᴴ) p q =
      (V * (MState.pure (Ket.basis (0 : W)) ⊗ᴹ σ).m * Vᴴ) (e p) (e q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ve, Matrix.of_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    change σ.m a.1 b.1 * ((Ket.basis (0 : W)).vec a.2 * starRingEnd ℂ ((Ket.basis (0 : W)).vec b.2)) =
      ((Ket.basis (0 : W)).vec (e a).1 * starRingEnd ℂ ((Ket.basis (0 : W)).vec (e b).1)) * σ.m (e a).2 (e b).2
    simp only [e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  rw [hpull]

/-- **Uniform Born-rule TV bound for `cleanSimPOVM`:**
    If clean-ancilla unitary `V ∈ U(W × d_sys)` approximates `U_id ∈ U(d_sys)` on clean ancilla
    `|0⟩_W ⊗ ψ` to vector error `≤ ξ` for every unit vector `ψ`, then for EVERY mixed state
    `σ : MState d_sys` and EVERY POVM `Λ : POVM Y d_sys`,
    `tvDist ((cleanSimPOVM V hV Λ).measure σ) (Λ.measure (mstateConj U_id hUid σ)) ≤ ξ`. -/
theorem cleanSimPOVM_tvDist_le {W Y d_sys : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [Fintype d_sys] [DecidableEq d_sys]
    (V : Matrix (W × d_sys) (W × d_sys) ℂ) (hV : V ∈ Matrix.unitaryGroup (W × d_sys) ℂ)
    (U_id : Matrix d_sys d_sys ℂ) (hUid : U_id ∈ Matrix.unitaryGroup d_sys ℂ)
    (Λ : POVM Y d_sys) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (herr : ∀ ψ : EuclideanSpace ℂ d_sys, ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (W × d_sys) := WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V φ_in
      let φ_i : EuclideanSpace ℂ (W × d_sys) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ)
    (σ : MState d_sys) :
    tvDist ((cleanSimPOVM V hV Λ).measure σ) (Λ.measure (mstateConj U_id hUid σ)) ≤ ξ := by
  obtain ⟨p, ket, hp_nn, hp_sum, hdecomp⟩ := mstate_spectral_decomp σ
  let emb : EuclideanSpace ℂ d_sys → EuclideanSpace ℂ (W × d_sys) :=
    fun v => WithLp.toLp 2 (fun q => if q.1 = 0 then v.ofLp q.2 else 0)
  have hemb_norm : ∀ v : EuclideanSpace ℂ d_sys, ‖emb v‖ = ‖v‖ := fun v => by
    have hsq : ‖emb v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, emb, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : W)]
      · simp
      · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
      · simp
    nlinarith [norm_nonneg (emb v), norm_nonneg v]
  have hcomp_exp : ∀ y : Y,
      ((cleanSimPOVM V hV Λ).measure σ y : ℝ) =
      ∑ k : d_sys, p k * RCLike.re (vecExpVal
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb (WithLp.toLp 2 (ket k).vec)))
        ((liftPOVMLeft (W := W) Λ).mats y).mat) := by
    intro y
    rw [cleanSimPOVM_measure]
    change RCLike.re ((((liftPOVMLeft (W := W) Λ).mats y).mat) *
      (V * (MState.pure (Ket.basis (0 : W)) ⊗ᴹ σ).m * Vᴴ)).trace = _
    have hkron_decomp : (MState.pure (Ket.basis (0 : W)) ⊗ᴹ σ).m =
        ∑ k : d_sys, (p k : ℂ) • (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m := by
      ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
      change (MState.pure (Ket.basis (0 : W))).m w₁ w₂ * σ.m x₁ x₂ =
        (∑ k : d_sys, (p k : ℂ) • (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m) (w₁, x₁) (w₂, x₂)
      rw [hdecomp, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (MState.pure (Ket.basis (0 : W))).m w₁ w₂ * ((p k : ℂ) * (MState.pure (ket k)).m x₁ x₂) =
        (p k : ℂ) * ((MState.pure (Ket.basis (0 : W))).m w₁ w₂ * (MState.pure (ket k)).m x₁ x₂)
      ring
    rw [hkron_decomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : ((liftPOVMLeft (W := W) Λ).mats y).mat *
        (V * ((p k : ℂ) • (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m) * Vᴴ) =
        (p k : ℂ) • (((liftPOVMLeft (W := W) Λ).mats y).mat *
          (V * (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m * Vᴴ)) := by simp
    rw [hsm, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    let ψk := Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb (WithLp.toLp 2 (ket k).vec))
    have hpure_conj : V * (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m * Vᴴ =
        Matrix.of fun a b => ψk.ofLp a * starRingEnd ℂ (ψk.ofLp b) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ψk,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Complex.star_def, emb]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul]
      have hkr : (MState.pure (Ket.basis (0 : W)) ⊗ᴹ MState.pure (ket k)).m r q =
          (if r.1 = 0 then (ket k).vec r.2 else 0) * starRingEnd ℂ (if q.1 = 0 then (ket k).vec q.2 else 0) := by
        change ((Ket.basis (0 : W)).vec r.1 * starRingEnd ℂ ((Ket.basis (0 : W)).vec q.1)) *
            ((ket k).vec r.2 * starRingEnd ℂ ((ket k).vec q.2)) = _
        have hkb : ∀ w : W, (Ket.basis (0 : W)).vec w = if w = 0 then (1 : ℂ) else 0 := fun w => by
          simp [Ket.basis, eq_comm]
        rw [hkb r.1, hkb q.1]
        by_cases hr : r.1 = 0 <;> by_cases hq : q.1 = 0 <;> simp [hr, hq]
      rw [hkr]; ring
    rw [hpure_conj, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, vecExpVal, Matrix.mulVec,
      dotProduct, Pi.star_apply, Complex.star_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  have hid_exp : ∀ y : Y,
      ((Λ.measure (mstateConj U_id hUid σ)) y : ℝ) =
      ∑ k : d_sys, p k * RCLike.re (vecExpVal
        (emb (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id (WithLp.toLp 2 (ket k).vec)))
        ((liftPOVMLeft (W := W) Λ).mats y).mat) := by
    intro y
    change RCLike.re ((Λ.mats y).mat * (U_id * σ.m * U_idᴴ)).trace = _
    rw [hdecomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : (Λ.mats y).mat * (U_id * ((p k : ℂ) • (MState.pure (ket k)).m) * U_idᴴ) =
        (p k : ℂ) • ((Λ.mats y).mat * (U_id * (MState.pure (ket k)).m * U_idᴴ)) := by simp
    rw [hsm, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    let χk := Matrix.toEuclideanCLM (𝕜 := ℂ) U_id (WithLp.toLp 2 (ket k).vec)
    have hpure_conj : U_id * (MState.pure (ket k)).m * U_idᴴ =
        Matrix.of fun i j => χk.ofLp i * starRingEnd ℂ (χk.ofLp j) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply,
        Matrix.of_apply, χk, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Complex.star_def]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]
      change U_id i a * ((ket k).vec a * star ((ket k).vec b)) * star (U_id j b) =
        U_id i a * (ket k).vec a * (star (U_id j b) * star ((ket k).vec b))
      ring
    have hL : ((Λ.mats y).mat * (U_id * (MState.pure (ket k)).m * U_idᴴ)).trace =
        vecExpVal χk (Λ.mats y).mat := by
      rw [hpure_conj, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, vecExpVal, Matrix.mulVec,
        dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL]
    congr 1
    simp only [vecExpVal, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, emb,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : W)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [↓reduceIte]; congr 1
      rw [Finset.sum_eq_single (0 : W)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        have hmat : ((liftPOVMLeft (W := W) Λ).mats y).mat (0, i) (0, x) = (Λ.mats y).mat i x := by
          change ((1 : Matrix W W ℂ) ⊗ₖ (Λ.mats y).mat) (0, i) (0, x) = (Λ.mats y).mat i x
          simp [Matrix.kroneckerMap_apply]
        simp only [↓reduceIte, hmat]; rfl
      · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
      · simp
    · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
    · simp
  unfold tvDist
  have hsum_bound :
      (1 / 2 : ℝ) * ∑ y : Y,
        |((cleanSimPOVM V hV Λ).measure σ y : ℝ) - ((Λ.measure (mstateConj U_id hUid σ)) y : ℝ)| ≤
      ∑ k : d_sys, p k * ((1 / 2 : ℝ) * ∑ y : Y,
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb (WithLp.toLp 2 (ket k).vec)))
            ((liftPOVMLeft (W := W) Λ).mats y).mat) -
         RCLike.re (vecExpVal (emb (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id (WithLp.toLp 2 (ket k).vec)))
            ((liftPOVMLeft (W := W) Λ).mats y).mat)|) := by
    have hrew : ∀ y : Y,
        |((cleanSimPOVM V hV Λ).measure σ y : ℝ) - ((Λ.measure (mstateConj U_id hUid σ)) y : ℝ)| ≤
        ∑ k : d_sys, p k *
          |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb (WithLp.toLp 2 (ket k).vec)))
              ((liftPOVMLeft (W := W) Λ).mats y).mat) -
           RCLike.re (vecExpVal (emb (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id (WithLp.toLp 2 (ket k).vec)))
              ((liftPOVMLeft (W := W) Λ).mats y).mat)| := fun y => by
      rw [hcomp_exp y, hid_exp y, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp_nn k)]
    calc (1 / 2 : ℝ) * ∑ y : Y, _
        ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ k : d_sys, p k * _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hrew y) (by norm_num)
      _ = ∑ k : d_sys, p k * ((1 / 2 : ℝ) * ∑ y : Y, _) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]; ring
  refine hsum_bound.trans ?_
  have hper_k : ∀ k : d_sys,
      (1 / 2 : ℝ) * ∑ y : Y,
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb (WithLp.toLp 2 (ket k).vec)))
            ((liftPOVMLeft (W := W) Λ).mats y).mat) -
         RCLike.re (vecExpVal (emb (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id (WithLp.toLp 2 (ket k).vec)))
            ((liftPOVMLeft (W := W) Λ).mats y).mat)| ≤ ξ := by
    intro k
    let vk : EuclideanSpace ℂ d_sys := WithLp.toLp 2 (ket k).vec
    have hvk : ‖vk‖ = 1 := by
      have hsq : ‖vk‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact (ket k).normalized'
      nlinarith [norm_nonneg vk]
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V (emb vk)‖ = 1 := by
      rw [norm_toEuclideanCLM_unitary hV, hemb_norm, hvk]
    have h2 : ‖emb (Matrix.toEuclideanCLM (𝕜 := ℂ) U_id vk)‖ = 1 := by
      rw [hemb_norm, norm_toEuclideanCLM_unitary hUid, hvk]
    exact (pure_povm_tv_le_vec_diff (liftPOVMLeft (W := W) Λ) _ _ h1 h2).trans (herr vk hvk)
  calc ∑ k : d_sys, p k * _ ≤ ∑ k : d_sys, p k * ξ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hp_nn k)
    _ = ξ := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Pure scalar shift `H + c • 1` multiplies `unitaryEvol` by global phase `e^{-i c t}` and
    leaves EVERY Born-rule POVM distribution identically unchanged. -/
lemma unitaryEvol_add_smul_one_eq {d_sys : Type} [Fintype d_sys] [DecidableEq d_sys]
    (H : HermitianMat d_sys ℂ) (c t : ℝ) :
    unitaryEvol (H + c • (1 : HermitianMat d_sys ℂ)) t =
      Complex.exp (-Complex.I * ((c * t : ℝ) : ℂ)) • unitaryEvol H t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d_sys)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d_sys)
  let _ : NormedAlgebra ℝ (Matrix d_sys d_sys ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let g : ℝ → Matrix d_sys d_sys ℂ := fun s => Complex.exp (-Complex.I * ((c * s : ℝ) : ℂ)) • unitaryEvol H s
  have hg0 : g 0 = 1 := by simp [g, unitaryEvol_zero]
  have hgd : ∀ s : ℝ, HasDerivAt g (((-Complex.I) • (H + c • (1 : HermitianMat d_sys ℂ)).mat) * g s) s := by
    intro s
    have hsc : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * ((c * r : ℝ) : ℂ)))
        ((-Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * ((c * s : ℝ) : ℂ))) s := by
      have harg : HasDerivAt (fun r : ℝ => -Complex.I * ((c * r : ℝ) : ℂ)) (-Complex.I * (c : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ => (-Complex.I * (c : ℂ)) * (r : ℂ)) ((-Complex.I * (c : ℂ)) * 1) s :=
          h1.const_mul (-Complex.I * (c : ℂ))
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by push_cast; ring) |>.congr_deriv (by ring)
      simpa [mul_comm] using harg.cexp
    have hprod := hsc.smul (hasDerivAt_unitaryEvol H s)
    refine hprod.congr_deriv ?_
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul, g]
    have hsum : ∑ k : d_sys, (-Complex.I * (H.mat a k + (c : ℂ) * if a = k then 1 else 0)) *
        (Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b) =
        (-Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s a b +
        ∑ k : d_sys, (-Complex.I * H.mat a k) * (Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b) := by
      have hsplit : ∀ k : d_sys, (-Complex.I * (H.mat a k + (c : ℂ) * if a = k then 1 else 0)) *
          (Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b) =
          (if a = k then (-Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b else 0) +
          (-Complex.I * H.mat a k) * (Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b) := fun k => by
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hsum]
    have h2 : ∑ k : d_sys, (-Complex.I * H.mat a k) * (Complex.exp (-Complex.I * ↑(c * s)) * unitaryEvol H s k b) =
        Complex.exp (-Complex.I * ↑(c * s)) * ∑ k : d_sys, (-Complex.I * H.mat a k) * unitaryEvol H s k b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2]; ring
  exact (unitaryEvol_unique_of_hasDerivAt (H + c • (1 : HermitianMat d_sys ℂ)) hg0 hgd t).symm

lemma unitaryEvol_add_smul_one_measure_eq {Y d_sys : Type} [Fintype Y]
    [Fintype d_sys] [DecidableEq d_sys]
    (H : HermitianMat d_sys ℂ) (c t : ℝ) (Λ : POVM Y d_sys) (σ : MState d_sys) :
    Λ.measure (mstateConj (unitaryEvol (H + c • (1 : HermitianMat d_sys ℂ)) t)
      (unitaryEvol_unitary _ t) σ) =
    Λ.measure (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) σ) := by
  have heq : mstateConj (unitaryEvol (H + c • (1 : HermitianMat d_sys ℂ)) t) (unitaryEvol_unitary _ t) σ =
      mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) σ := by
    apply MState.ext_m
    rw [mstateConj_m, mstateConj_m, unitaryEvol_add_smul_one_eq H c t,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hnorm : ‖Complex.exp (-Complex.I * ((c * t : ℝ) : ℂ))‖ = 1 := by
      have hrew : -Complex.I * ((c * t : ℝ) : ℂ) = Complex.I * (((-(c * t) : ℝ) : ℂ)) := by push_cast; ring
      rw [hrew]; exact Complex.norm_exp_I_mul_ofReal (-(c * t))
    have h1 : star (Complex.exp (-Complex.I * ((c * t : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((c * t : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    rw [h1, one_smul]
  rw [heq]

/-- Sequential composition of `k` clean-simulated unitaries on a SHARED clean workspace `W`
    sums their clean-workspace vector errors `≤ ∑_{j < k} ξ_j`. -/
lemma cleanSimSeq_vec_err {W d_sys : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d_sys] [DecidableEq d_sys] :
    ∀ (k : ℕ)
      (V : Fin k → Matrix (W × d_sys) (W × d_sys) ℂ)
      (hV : ∀ j, V j ∈ Matrix.unitaryGroup (W × d_sys) ℂ)
      (U : Fin k → Matrix d_sys d_sys ℂ)
      (hU : ∀ j, U j ∈ Matrix.unitaryGroup d_sys ℂ)
      (ξ : Fin k → ℝ)
      (herr : ∀ (j : Fin k) (ψ : EuclideanSpace ℂ d_sys), ‖ψ‖ = 1 →
        let emb : EuclideanSpace ℂ d_sys → EuclideanSpace ℂ (W × d_sys) :=
          fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V j) (emb ψ) -
          emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) ψ)‖ ≤ ξ j)
      (ψ : EuclideanSpace ℂ d_sys) (_hψ : ‖ψ‖ = 1),
      let emb : EuclideanSpace ℂ d_sys → EuclideanSpace ℂ (W × d_sys) :=
        fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k V) (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k U) ψ)‖ ≤ ∑ j : Fin k, ξ j
  | 0, _, _, _, _, _, _, ψ, _ => by
      dsimp only [matFinProd]
      simp
  | k + 1, V, hV, U, hU, ξ, herr, ψ, hψ => by
      dsimp only
      let emb : EuclideanSpace ℂ d_sys → EuclideanSpace ℂ (W × d_sys) :=
        fun v => WithLp.toLp 2 (fun p => if p.1 = 0 then v.ofLp p.2 else 0)
      have ih := cleanSimSeq_vec_err k (fun j => V j.castSucc) (fun j => hV j.castSucc)
        (fun j => U j.castSucc) (fun j => hU j.castSucc) (fun j => ξ j.castSucc)
        (fun j => herr j.castSucc) ψ hψ
      let φ_prev := Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k (fun j => U j.castSucc)) ψ
      have hUprod : matFinProd k (fun j => U j.castSucc) ∈ Matrix.unitaryGroup d_sys ℂ :=
        matFinProd_unitary _ (fun j => hU j.castSucc)
      have hφ_norm : ‖φ_prev‖ = 1 := by
        dsimp only [φ_prev]; rw [norm_toEuclideanCLM_unitary hUprod, hψ]
      have hlast := herr (Fin.last k) φ_prev hφ_norm
      have hVmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd (k + 1) V) (emb ψ) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k (fun j => V j.castSucc)) (emb ψ)) := by
        dsimp only [matFinProd]; rw [toEuclideanCLM_mul]
      have hUmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd (k + 1) U) ψ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k)) φ_prev := by
        dsimp only [matFinProd, φ_prev]; rw [toEuclideanCLM_mul]
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd (k + 1) V) (emb ψ) -
          emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd (k + 1) U) ψ)‖ ≤ ∑ j : Fin (k + 1), ξ j
      rw [hVmul, hUmul, Fin.sum_univ_castSucc]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k (fun j => V j.castSucc)) (emb ψ)))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k)) (emb φ_prev))
        (emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k)) φ_prev))
      have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k (fun j => V j.castSucc)) (emb ψ)) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k)) (emb φ_prev) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k (fun j => V j.castSucc)) (emb ψ) - emb φ_prev) :=
        (map_sub _ _ _).symm
      rw [hlin, norm_toEuclideanCLM_unitary (hV (Fin.last k))] at htri
      linarith

/-- Product-distribution TV subadditivity over `Fin n`:
    `tvDist (probProdPi p) (probProdPi q) ≤ ∑ i : Fin n, tvDist (p i) (q i)`. -/
lemma tvDist_probProdPi_fin_le :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
      (p q : ∀ i : Fin n, ProbDistribution (α i)),
      tvDist (probProdPi p) (probProdPi q) ≤ ∑ i : Fin n, tvDist (p i) (q i)
  | 0, _, _, p, q => by
      unfold tvDist
      have h0 : ∀ x : (i : Fin 0) → _, |(probProdPi p x : ℝ) - (probProdPi q x : ℝ)| = 0 := fun x => by
        simp [probProdPi_apply]
      simp [h0]
  | n + 1, α, _, p, q => by
      let e : ((i : Fin n) → α i.castSucc) × α (Fin.last n) ≃ ((i : Fin (n + 1)) → α i) :=
        { toFun := fun xy i => Fin.lastCases xy.2 (fun j => xy.1 j) i
          invFun := fun f => (fun j => f j.castSucc, f (Fin.last n))
          left_inv := fun ⟨x, y⟩ => by ext <;> simp
          right_inv := fun f => by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
      have hprod_eq : ∀ (r : ∀ i : Fin (n + 1), ProbDistribution (α i)) (xy),
          (probProdPi r (e xy) : ℝ) =
            (probProdPi (fun j : Fin n => r j.castSucc) xy.1 : ℝ) * (r (Fin.last n) xy.2 : ℝ) := fun r ⟨x, y⟩ => by
        rw [probProdPi_apply, probProdPi_apply, Fin.prod_univ_castSucc]
        simp [e]
      have ih := tvDist_probProdPi_fin_le (fun j : Fin n => p j.castSucc) (fun j : Fin n => q j.castSucc)
      rw [Fin.sum_univ_castSucc]
      unfold tvDist
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [hprod_eq]
      have hpt : ∀ (x : (j : Fin n) → α j.castSucc) (y : α (Fin.last n)),
          |(probProdPi (fun j => p j.castSucc) x : ℝ) * (p (Fin.last n) y : ℝ) -
            (probProdPi (fun j => q j.castSucc) x : ℝ) * (q (Fin.last n) y : ℝ)| ≤
          |(probProdPi (fun j => p j.castSucc) x : ℝ) - (probProdPi (fun j => q j.castSucc) x : ℝ)| *
            (p (Fin.last n) y : ℝ) +
          (probProdPi (fun j => q j.castSucc) x : ℝ) *
            |(p (Fin.last n) y : ℝ) - (q (Fin.last n) y : ℝ)| := fun x y => by
        have hrew : (probProdPi (fun j => p j.castSucc) x : ℝ) * (p (Fin.last n) y : ℝ) -
            (probProdPi (fun j => q j.castSucc) x : ℝ) * (q (Fin.last n) y : ℝ) =
            ((probProdPi (fun j => p j.castSucc) x : ℝ) - (probProdPi (fun j => q j.castSucc) x : ℝ)) *
              (p (Fin.last n) y : ℝ) +
            (probProdPi (fun j => q j.castSucc) x : ℝ) *
              ((p (Fin.last n) y : ℝ) - (q (Fin.last n) y : ℝ)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg _ _), abs_of_nonneg (prob_nonneg _ _)]
      have hsum :
          ∑ x, ∑ y, |(probProdPi (fun j => p j.castSucc) x : ℝ) * (p (Fin.last n) y : ℝ) -
            (probProdPi (fun j => q j.castSucc) x : ℝ) * (q (Fin.last n) y : ℝ)| ≤
          (∑ x, |(probProdPi (fun j => p j.castSucc) x : ℝ) - (probProdPi (fun j => q j.castSucc) x : ℝ)|) +
          (∑ y, |(p (Fin.last n) y : ℝ) - (q (Fin.last n) y : ℝ)|) := by
        calc ∑ x, ∑ y, _
            ≤ ∑ x, ∑ y, (|(probProdPi (fun j => p j.castSucc) x : ℝ) - (probProdPi (fun j => q j.castSucc) x : ℝ)| *
                (p (Fin.last n) y : ℝ) +
              (probProdPi (fun j => q j.castSucc) x : ℝ) *
                |(p (Fin.last n) y : ℝ) - (q (Fin.last n) y : ℝ)|) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
          _ = (∑ x, |(probProdPi (fun j => p j.castSucc) x : ℝ) - (probProdPi (fun j => q j.castSucc) x : ℝ)| *
                ∑ y, (p (Fin.last n) y : ℝ)) +
              (∑ x, (probProdPi (fun j => q j.castSucc) x : ℝ)) *
                ∑ y, |(p (Fin.last n) y : ℝ) - (q (Fin.last n) y : ℝ)| := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [(p (Fin.last n)).normalized, (probProdPi (fun j => q j.castSucc)).normalized]; simp
      unfold tvDist at ih
      linarith

/-- TV subadditivity for `prodClassicalPOVM`: quantum POVM error + classical distribution error. -/
lemma tvDist_prodClassicalPOVM_le {α β d : Type} [Fintype α] [Fintype β] [Fintype d] [DecidableEq d]
    (Λ₁ Λ₂ : POVM α d) (ν₁ ν₂ : ProbDistribution β) (ω : MState d) :
    tvDist ((prodClassicalPOVM Λ₁ ν₁).measure ω) ((prodClassicalPOVM Λ₂ ν₂).measure ω) ≤
      tvDist (Λ₁.measure ω) (Λ₂.measure ω) + tvDist ν₁ ν₂ := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  have hpt : ∀ (a : α) (b : β),
      |((prodClassicalPOVM Λ₁ ν₁).measure ω (a, b) : ℝ) - ((prodClassicalPOVM Λ₂ ν₂).measure ω (a, b) : ℝ)| ≤
      |(Λ₁.measure ω a : ℝ) - (Λ₂.measure ω a : ℝ)| * (ν₁ b : ℝ) +
      (Λ₂.measure ω a : ℝ) * |(ν₁ b : ℝ) - (ν₂ b : ℝ)| := fun a b => by
    rw [prodClassicalPOVM_measure, prodClassicalPOVM_measure]
    have hrew : (Λ₁.measure ω a : ℝ) * (ν₁ b : ℝ) - (Λ₂.measure ω a : ℝ) * (ν₂ b : ℝ) =
        ((Λ₁.measure ω a : ℝ) - (Λ₂.measure ω a : ℝ)) * (ν₁ b : ℝ) +
        (Λ₂.measure ω a : ℝ) * ((ν₁ b : ℝ) - (ν₂ b : ℝ)) := by ring
    rw [hrew]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg ν₁ b), abs_of_nonneg (prob_nonneg (Λ₂.measure ω) a)]
  calc (1 / 2 : ℝ) * ∑ a : α, ∑ b : β, _
      ≤ (1 / 2 : ℝ) * ∑ a : α, ∑ b : β,
          (|(Λ₁.measure ω a : ℝ) - (Λ₂.measure ω a : ℝ)| * (ν₁ b : ℝ) +
           (Λ₂.measure ω a : ℝ) * |(ν₁ b : ℝ) - (ν₂ b : ℝ)|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b)
          (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ a : α, |(Λ₁.measure ω a : ℝ) - (Λ₂.measure ω a : ℝ)| * ∑ b : β, (ν₁ b : ℝ)) +
          (∑ a : α, (Λ₂.measure ω a : ℝ)) * ∑ b : β, |(ν₁ b : ℝ) - (ν₂ b : ℝ)|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * ∑ a : α, |(Λ₁.measure ω a : ℝ) - (Λ₂.measure ω a : ℝ)| +
        (1 / 2 : ℝ) * ∑ b : β, |(ν₁ b : ℝ) - (ν₂ b : ℝ)| := by
        rw [ν₁.normalized, (Λ₂.measure ω).normalized]; ring

/-- Uniform distribution on `Fin m` (`m ≥ 1`). -/
def unifFinDist (m : ℕ) (hm : 0 < m) : ProbDistribution (Fin m) :=
  ProbDistribution.mk' (fun _ => 1 / (m : ℝ)) (fun _ => by positivity) (by
    have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpos.ne'])

/-- Concrete `p`-bit dyadic-rounded uniform distribution on `Fin m`, with TV error `≤ m * 2^(-p)`. -/
def roundUnifFinDist (m : ℕ) (hm : 0 < m) (p : ℕ) : ProbDistribution (Fin m) :=
  roundCumProbDist (unifFinDist m hm) p

lemma roundUnifFinDist_tvDist_le (m : ℕ) (hm : 0 < m) (p : ℕ) :
    tvDist (roundUnifFinDist m hm p) (unifFinDist m hm) ≤ (m : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) :=
  roundCumProbDist_tvDist_le (unifFinDist m hm) p

end CleanSimPOVM

/-! ## Section 2: Exact Compiled Effect, Filtered-Effect, Shared-QSVT, Hashed-Slot & Keep-Pulse Block Encodings -/

section CompiledBlockEncodings

open scoped Matrix.Norms.L2Operator

/-- Slice `indexedEffectUnitary (b := 0) V acc flipOnReject` at a fixed observable index `i : Fin M`
    to obtain an exact zero-block encoding on `EffectAnc W Y 0 × d` of `E_i` (`true`) or `1 - E_i` (`false`). -/
def effectBlockEnc {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (flipOnReject : Bool) (i : Fin M) :
    Matrix (EffectAnc W Y 0 × d) (EffectAnc W Y 0 × d) ℂ :=
  Matrix.of fun p q =>
    indexedEffectUnitary (b := 0) V acc flipOnReject (p.1, (i, p.2)) (q.1, (i, q.2))

private lemma indexedEffectUnitary_blockDiag_i {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (flipOnReject : Bool)
    (a₁ a₂ : EffectAnc W Y b) (i₁ i₂ : Fin M) (x₁ x₂ : d) (hne : i₁ ≠ i₂) :
    indexedEffectUnitary (b := b) V acc flipOnReject (a₁, (i₁, x₁)) (a₂, (i₂, x₂)) = 0 := by
  set F : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.1.2.2 = q.1.2.2 then
        V p.2.1 (p.1.1, p.2.2) (q.1.1, q.2.2) * unifPrepMat b p.1.2.1 q.1.2.1
      else 0
  set Flip : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
        let cond : Prop :=
          if flipOnReject then acc p.2.1 p.1.1.2 ≤ p.1.2.1.val
          else p.1.2.1.val < acc p.2.1 p.1.1.2
        if cond then (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.2 q.1.2.2
        else if p.1.2.2 = q.1.2.2 then 1 else 0
      else 0
  change (Fᴴ * Flip * F) (a₁, (i₁, x₁)) (a₂, (i₂, x₂)) = 0
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a₃ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i₃ _ => Finset.sum_eq_zero fun x₃ _ => ?_
  by_cases hi3 : i₃ = i₂
  · have hL : (Fᴴ * Flip) (a₁, (i₁, x₁)) (a₃, (i₃, x₃)) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a₄ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i₄ _ => Finset.sum_eq_zero fun x₄ _ => ?_
      by_cases hi4 : i₄ = i₁
      · have hne43 : i₄ ≠ i₃ := by rw [hi4, hi3]; exact hne
        have hFl : Flip (a₄, (i₄, x₄)) (a₃, (i₃, x₃)) = 0 := by
          simp only [Flip, Matrix.of_apply, Prod.mk.injEq, hne43, false_and, and_false, ↓reduceIte]
        rw [hFl, mul_zero]
      · have hFh : Fᴴ (a₁, (i₁, x₁)) (a₄, (i₄, x₄)) = 0 := by
          simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply, hi4, false_and, ↓reduceIte, star_zero]
        rw [hFh, zero_mul]
    rw [hL, zero_mul]
  · have hFr : F (a₃, (i₃, x₃)) (a₂, (i₂, x₂)) = 0 := by
      simp only [F, Matrix.of_apply, hi3, false_and, ↓reduceIte]
    rw [hFr, mul_zero]

lemma effectBlockEnc_unitary {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (flipOnReject : Bool) (i : Fin M) :
    effectBlockEnc V acc flipOnReject i ∈ Matrix.unitaryGroup (EffectAnc W Y 0 × d) ℂ := by
  set U := indexedEffectUnitary (b := 0) V acc flipOnReject
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (indexedEffectUnitary_unitary (b := 0) V hV acc flipOnReject)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hL : (∑ a₃ : EffectAnc W Y 0, ∑ x₃ : d,
      effectBlockEnc V acc flipOnReject i (a₁, x₁) (a₃, x₃) *
        (effectBlockEnc V acc flipOnReject i)ᴴ (a₃, x₃) (a₂, x₂)) =
      ∑ a₃ : EffectAnc W Y 0, ∑ x₃ : d,
        U (a₁, (i, x₁)) (a₃, (i, x₃)) * star (U (a₂, (i, x₂)) (a₃, (i, x₃))) :=
    Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun x₃ _ => by
      simp only [Matrix.conjTranspose_apply, effectBlockEnc, Matrix.of_apply, U]
  rw [hL]
  have hij := congrFun₂ hU (a₁, (i, x₁)) (a₂, (i, x₂))
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hij
  have hR : (1 : Matrix (EffectAnc W Y 0 × d) (EffectAnc W Y 0 × d) ℂ) (a₁, x₁) (a₂, x₂) =
      ∑ a₃ : EffectAnc W Y 0, ∑ j : Fin M, ∑ x₃ : d,
        U (a₁, (i, x₁)) (a₃, (j, x₃)) * star (U (a₂, (i, x₂)) (a₃, (j, x₃))) := by
    have h1 : (1 : Matrix (EffectAnc W Y 0 × d) (EffectAnc W Y 0 × d) ℂ) (a₁, x₁) (a₂, x₂) =
        (1 : Matrix (EffectAnc W Y 0 × (Fin M × d)) (EffectAnc W Y 0 × (Fin M × d)) ℂ)
          (a₁, (i, x₁)) (a₂, (i, x₂)) := by
      simp [Matrix.one_apply]
    rw [h1, ← hij]
    refine Finset.sum_congr rfl fun a₃ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x₃ _ => by
      simp [Matrix.conjTranspose_apply]
  rw [hR]
  refine Finset.sum_congr rfl fun a₃ _ => ?_
  symm
  rw [Finset.sum_eq_single i
    (fun j _ hji => Finset.sum_eq_zero fun x₃ _ => by
      rw [show U (a₁, (i, x₁)) (a₃, (j, x₃)) = 0 from
        indexedEffectUnitary_blockDiag_i V acc flipOnReject a₁ a₃ i j x₁ x₃ hji.symm, zero_mul])
    (by simp)]

lemma effectBlockEnc_true_zeroBlock {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) (i : Fin M) :
    zeroBlock (effectBlockEnc V acc true i) = (compiledEffect (b := 0) V hV acc i).mat := by
  have hbe := compiledEffect_blockEncoding (b := 0) V hV acc hacc
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hbe.2)
  ext x y
  have hxy := congrFun₂ h0 (i, x) (i, y)
  simp only [Matrix.smul_apply, Complex.ofReal_one, one_smul, zeroBlock_apply,
    indexedBlockDiag, Matrix.of_apply, ↓reduceIte] at hxy
  exact hxy.symm

lemma effectBlockEnc_false_zeroBlock {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) (i : Fin M) :
    zeroBlock (effectBlockEnc V acc false i) = (1 - compiledEffect (b := 0) V hV acc i).mat := by
  have hbe := compiledComplEffect_blockEncoding (b := 0) V hV acc hacc
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hbe.2)
  ext x y
  have hxy := congrFun₂ h0 (i, x) (i, y)
  simp only [Matrix.smul_apply, Complex.ofReal_one, one_smul, zeroBlock_apply,
    indexedBlockDiag, Matrix.of_apply, ↓reduceIte] at hxy
  exact hxy.symm

/-- Polymorphic exact zero-block encodings of `C = 1 - P`, `Q = C^t`, and `Q E_i Q` on ANY
    finite ancilla type `A` with `[Zero A]` (direct generalization of `filtered_effect_sum_bound`
    Part 3 to `EffectAnc W Y 0`). -/
theorem filteredEffectBlockEnc {M t : ℕ} {A d : Type} [NeZero M]
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M)
    (E : Fin M → HermitianMat d ℂ)
    (U_E U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat)
    (hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let C : HermitianMat d ℂ := 1 - P
    let Q : HermitianMat d ℂ := hermPow C t
    ∃ (U_C : Matrix ((Fin M × A) × d) ((Fin M × A) × d) ℂ)
      (U_Q : Matrix ((ZMod (2 ^ counterBits t) × (Fin M × A)) × d)
                    ((ZMod (2 ^ counterBits t) × (Fin M × A)) × d) ℂ)
      (U_QEQ : Fin M → Matrix ((ZMod (2 ^ counterBits (2 * t + 1)) × (Fin M × A)) × d)
                              ((ZMod (2 ^ counterBits (2 * t + 1)) × (Fin M × A)) × d) ℂ),
      IsBlockEncoding U_C C.mat 1 0 ∧
      IsBlockEncoding U_Q Q.mat 1 0 ∧
      ∀ i, IsBlockEncoding (U_QEQ i) (Q.mat * (E i).mat * Q.mat) 1 0 := by
  intro P C Q
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let U_C : Matrix ((Fin M × A) × d) ((Fin M × A) × d) ℂ :=
    lcuExactBlockEnc hM_pos (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ)) U_Ec
  have hUC_be : IsBlockEncoding U_C C.mat 1 0 := by
    have hlcu := lcuExactBlockEnc_isBlockEncoding hM_pos (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact hM_pos) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one) hUEc
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _i : Fin M, (1 : ℝ) : ℝ) : ℂ) = (M : ℂ) := by simp
    rw [hsum1] at h0
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hzb : zeroBlock U_C = C.mat := by
      have hmul := congrArg (fun X => (M : ℂ)⁻¹ • X) h0
      simp only [smul_smul, inv_mul_cancel₀ hMne, one_smul, Complex.ofReal_one, one_mul, hUEc_zb] at hmul
      rw [← hmul]
      dsimp only [C, P]
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
        HermitianMat.mat_finset_sum]
      have hsub_sum : ∑ i : Fin M, (1 - E i).mat = ∑ i : Fin M, ((1 : Matrix d d ℂ) - (E i).mat) :=
        Finset.sum_congr rfl fun i _ => by rw [HermitianMat.mat_sub, HermitianMat.mat_one]
      rw [hsub_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ M, smul_sub, smul_smul, inv_mul_cancel₀ hMne, one_smul]
      ext a b; simp [Complex.real_smul]
    exact ⟨hlcu.1, by rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩
  have hUC_zb : zeroBlock U_C = C.mat := by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUC_be.2); simpa using h0.symm
  let U_Q := reusableProdUnitary (m := t) (fun _ : Fin t => U_C)
  have hUQ_be : IsBlockEncoding U_Q Q.mat 1 0 := by
    refine ⟨reusableProdUnitary_unitary (fun _ => hUC_be.1), ?_⟩
    have hzb : zeroBlock U_Q = Q.mat := by
      rw [reusableProdUnitary_zeroBlock, matFinProd_const, hUC_zb]; rfl
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  let padUE : Fin M → Matrix ((Fin M × A) × d) ((Fin M × A) × d) ℂ := fun i =>
    Matrix.of fun p q => if p.1.1 = q.1.1 then U_E i (p.1.2, p.2) (q.1.2, q.2) else 0
  have hpadUE_u : ∀ i, padUE i ∈ Matrix.unitaryGroup ((Fin M × A) × d) ℂ := by
    intro i
    have hUU := (Matrix.mem_unitaryGroup_iff).mp (hUE i)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨k₁, a₁⟩, x₁⟩ ⟨⟨k₂, a₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padUE, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, true_and]
        have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] using hxy
      · intro k _ hk'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hk']
      · simp
    · have hne : ¬ ((k₁ = k₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hk h.1.1
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : k₁ = k
      · have h2 : k₂ ≠ k := fun h => hk (h1.trans h.symm); simp [h1, h2]
      · simp [h1]
  have hpadUE_zb : ∀ i, zeroBlock (padUE i) = (E i).mat := fun i => by
    ext x y
    have hEij := congrFun₂ (hUE_zb i) x y
    simp only [zeroBlock_apply] at hEij
    simp only [zeroBlock_apply, padUE, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, ↓reduceIte, hEij]
  let seqQEQ : Fin M → Fin (2 * t + 1) → Matrix ((Fin M × A) × d) ((Fin M × A) × d) ℂ :=
    fun i idx => if idx.val = t then padUE i else U_C
  let U_QEQ : Fin M → Matrix ((ZMod (2 ^ counterBits (2 * t + 1)) × (Fin M × A)) × d)
                             ((ZMod (2 ^ counterBits (2 * t + 1)) × (Fin M × A)) × d) ℂ :=
    fun i => reusableProdUnitary (m := 2 * t + 1) (seqQEQ i)
  have hUQEQ_be : ∀ i, IsBlockEncoding (U_QEQ i) (Q.mat * (E i).mat * Q.mat) 1 0 := by
    intro i
    refine ⟨reusableProdUnitary_unitary fun idx => by
      dsimp only [seqQEQ]; split_ifs; exact hpadUE_u i; exact hUC_be.1, ?_⟩
    have hzb : zeroBlock (U_QEQ i) = Q.mat * (E i).mat * Q.mat := by
      rw [reusableProdUnitary_zeroBlock]
      have hprod_split : ∀ (m : ℕ) (F : Fin m → Matrix d d ℂ) (k : ℕ) (hk : k < m),
          (∀ j : Fin m, j.val ≠ k → F j = C.mat) →
          F ⟨k, hk⟩ = (E i).mat →
          matFinProd m F = C.mat ^ (m - 1 - k) * (E i).mat * C.mat ^ k := by
        intro m
        induction m with
        | zero => intro _ _ hk; omega
        | succ n ih =>
            intro F k hk hC hE
            dsimp only [matFinProd]
            by_cases hkn : k = n
            · subst hkn
              have hsub0 : k + 1 - 1 - k = 0 := by omega
              rw [hsub0, pow_zero, Matrix.one_mul]
              have hinit : matFinProd k (fun j => F j.castSucc) = C.mat ^ k := by
                have hcongr : (fun j : Fin k => F j.castSucc) = fun _ => C.mat := funext fun j =>
                  hC j.castSucc (Nat.ne_of_lt j.isLt)
                rw [hcongr, matFinProd_const]
              have hlastE : F (Fin.last k) = (E i).mat := hE
              rw [hlastE, hinit]
            · have hk_lt : k < n := by omega
              have hlast : F (Fin.last n) = C.mat := hC (Fin.last n) (by simp; omega)
              have hrec := ih (fun j => F j.castSucc) k hk_lt (fun j hj => hC j.castSucc hj) hE
              rw [hlast, hrec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
              have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
              rw [hexp, pow_succ']
      have hres := hprod_split (2 * t + 1) (fun idx => zeroBlock (seqQEQ i idx)) t (by omega)
        (fun idx hne => by dsimp only [seqQEQ]; simp [hne, hUC_zb])
        (by dsimp only [seqQEQ]; simp [hpadUE_zb i])
      have hsub_eq : 2 * t + 1 - 1 - t = t := by omega
      rw [hres, hsub_eq]; rfl
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  exact ⟨U_C, U_Q, U_QEQ, hUC_be, hUQ_be, hUQEQ_be⟩

/-- Shared-QSVT Hamiltonian `H_shared(u, v) = (u / 2) ∑_i (v_i I + Z_i) ⊗ E_i` on `QubitVec M × d`. -/
def sharedQSVTHam {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (u : ℝ) (v : Fin M → ℝ) (E : Fin M → HermitianMat d ℂ) : HermitianMat (QubitVec M × d) ℂ :=
  let term : Fin M → Matrix (QubitVec M × d) (QubitVec M × d) ℂ := fun i =>
    ((((u / 2) * v i : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (E i).mat p.2 q.2 else 0) +
     ((u / 2 : ℝ) : ℂ) • (Matrix.of fun p q => probeZ M i p.1 q.1 * (E i).mat p.2 q.2))
  ⟨∑ i : Fin M, term i, by
    show (∑ i : Fin M, term i)ᴴ = ∑ i : Fin M, term i
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    · congr 1; ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hz : z₂ = z₁
      · subst hz; simp only [↓reduceIte]; exact congrFun₂ (E i).H x₁ x₂
      · simp [hz, Ne.symm hz]
    · congr 1; ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have hZ := congrFun₂ (pauliHerm (probePauli M i .Z)).H z₁ z₂
      have hE := congrFun₂ (E i).H x₁ x₂
      change star (probeZ M i z₂ z₁) * star ((E i).mat x₂ x₁) = probeZ M i z₁ z₂ * (E i).mat x₁ x₂
      rw [show star (probeZ M i z₂ z₁) = probeZ M i z₁ z₂ from hZ,
        show star ((E i).mat x₂ x₁) = (E i).mat x₁ x₂ from hE]⟩

/-- Exact identity equating `weakMeasH F_k R_rep u` (with `N = 1`, `R_i = E_i / 2`, `D_i = E_i / 4`,
    and `F_k = 0` or `F_k = feedbackFieldOp tests u 1 cHat`) to `sharedQSVTHam u v E + c_glob • 1`
    up to a pure global scalar shift `c_glob`! -/
lemma weakMeasH_of_effects_eq_sharedQSVT {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (E : Fin M → HermitianMat d ℂ) (tests : Fin M → QuantumTest d)
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • E i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • E i)
    (u : ℝ) (isZero : Bool) (cHat : Fin M → ℝ) :
    let F : HermitianMat d ℂ := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    let v : Fin M → ℝ := fun i => if isZero then 0 else 32 * u * (cHat i - 1 / 4)
    let c_glob : ℝ := if isZero then 0 else -16 * u ^ 2 * ∑ i : Fin M, (cHat i) ^ 2
    let R_1 : Fin M → HermitianMat d ℂ := fun i => (tests i).R
    weakMeasH F R_1 u = sharedQSVTHam u v E + c_glob • (1 : HermitianMat (QubitVec M × d) ℂ) := by
  intro F v c_glob R_1
  apply Subtype.ext
  change (weakMeasH F R_1 u).mat = (sharedQSVTHam u v E + c_glob • (1 : HermitianMat (QubitVec M × d) ℂ)).mat
  rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, weakMeasH_eq_sum]
  ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
  have hS_app : (sharedQSVTHam u v E).mat (z₁, x₁) (z₂, x₂) =
      ∑ i : Fin M, ((((u / 2) * v i : ℝ) : ℂ) * (if z₁ = z₂ then (E i).mat x₁ x₂ else 0) +
        ((u / 2 : ℝ) : ℂ) * (probeZ M i z₁ z₂ * (E i).mat x₁ x₂)) := by
    change (∑ i : Fin M, _ : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) (z₁, x₁) (z₂, x₂) = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.add_apply, Matrix.of_apply]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, hS_app]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul, Complex.real_smul]
  have hR_mat : ∀ i : Fin M, (R_1 i).mat x₁ x₂ = ((1 / 2 : ℝ) : ℂ) * (E i).mat x₁ x₂ := fun i => by
    dsimp only [R_1]; rw [hR i, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
  cases isZero
  · simp only [Bool.false_eq_true, ↓reduceIte, F, v, c_glob]
    have hF_mat : (WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat).mat x₁ x₂ =
        ∑ i : Fin M, ((((u / 2) * (32 * u * (cHat i - 1 / 4)) : ℝ) : ℂ) * (E i).mat x₁ x₂ +
          (((-16 * u ^ 2 * (cHat i) ^ 2 : ℝ) : ℂ) * if x₁ = x₂ then 1 else 0)) := by
      unfold WUP.FeedbackInfo.feedbackFieldOp lossOp
      rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply, Matrix.sum_apply,
        Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [HermitianMat.mat_add, HermitianMat.mat_sub, hD i, hR i, HermitianMat.mat_smul,
        HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, div_one]
      push_cast; ring
    rw [hF_mat]
    simp_rw [hR_mat]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte, one_mul, true_and, Finset.sum_add_distrib]
      have hsc : ((-16 * u ^ 2 * ∑ i : Fin M, cHat i ^ 2 : ℝ) : ℂ) * (if x₁ = x₂ then (1 : ℂ) else 0) =
          ∑ i : Fin M, ((-16 * u ^ 2 * cHat i ^ 2 : ℝ) : ℂ) * (if x₁ = x₂ then (1 : ℂ) else 0) := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hsc]
      have hZsum : ∑ i : Fin M, (u : ℂ) * (probeZ M i z₁ z₁ * (((1 / 2 : ℝ) : ℂ) * (E i).mat x₁ x₂)) =
          ∑ i : Fin M, ((u / 2 : ℝ) : ℂ) * (probeZ M i z₁ z₁ * (E i).mat x₁ x₂) :=
        Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hZsum]; ring
    · simp only [hz, ↓reduceIte, zero_mul, zero_add, false_and, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  · simp only [↓reduceIte, F, v, c_glob, HermitianMat.mat_zero, Matrix.zero_apply, mul_zero,
      zero_mul, zero_add, Complex.ofReal_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => by rw [hR_mat i]; push_cast; ring

/-- CountSketch hashed-slot Hamiltonian without scalar shift:
    `H_slot = ∑_i (w_i I + lam * g_i * Z_{b(i)}) ⊗ (Q E_i Q / 2)` on `QubitVec (4 * k) × d`. -/
def hashedSlotShiftedHam {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (QEQ : Fin M → HermitianMat d ℂ) : HermitianMat (QubitVec (4 * k) × d) ℂ :=
  let term : Fin M → Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ := fun i =>
    ((((w i / 2 : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (QEQ i).mat p.2 q.2 else 0)) +
     (((lam * qubitSign (g i) / 2 : ℝ) : ℂ) •
        (Matrix.of fun p q => probeZ (4 * k) (b i) p.1 q.1 * (QEQ i).mat p.2 q.2)))
  ⟨∑ i : Fin M, term i, by
    show (∑ i : Fin M, term i)ᴴ = ∑ i : Fin M, term i
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    · congr 1; ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hz : z₂ = z₁
      · subst hz; simp only [↓reduceIte]; exact congrFun₂ (QEQ i).H x₁ x₂
      · simp [hz, Ne.symm hz]
    · congr 1; ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have hZ := congrFun₂ (pauliHerm (probePauli (4 * k) (b i) .Z)).H z₁ z₂
      have hQ := congrFun₂ (QEQ i).H x₁ x₂
      change star (probeZ (4 * k) (b i) z₂ z₁) * star ((QEQ i).mat x₂ x₁) =
        probeZ (4 * k) (b i) z₁ z₂ * (QEQ i).mat x₁ x₂
      rw [show star (probeZ (4 * k) (b i) z₂ z₁) = probeZ (4 * k) (b i) z₁ z₂ from hZ,
        show star ((QEQ i).mat x₂ x₁) = (QEQ i).mat x₁ x₂ from hQ]⟩

/-- Exact identity equating `hashedSlotHam F R' lam b g` (for `R'_i = QEQ_i / 2`, `D'_i = R'_i / 2`,
    `F = 0` or `F = feedbackFieldOp tests u (1/2) cHat`) to `hashedSlotShiftedHam + c_glob • 1`. -/
lemma hashedSlotHam_of_filteredEffects_eq {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (QEQ : Fin M → HermitianMat d ℂ) (tests : Fin M → QuantumTest d)
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • QEQ i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • QEQ i)
    (u lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M) (isZero : Bool) (cHat : Fin M → ℝ) :
    let F : HermitianMat d ℂ := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u (1 / 2) cHat
    let w : Fin M → ℝ := fun i => if isZero then 0 else 64 * u ^ 2 * (cHat i - 1 / 4)
    let c_glob : ℝ := if isZero then 0 else -32 * u ^ 2 * ∑ i : Fin M, (cHat i) ^ 2
    let R' : Fin M → HermitianMat d ℂ := fun i => (tests i).R
    hashedSlotHam F R' lam b g =
      hashedSlotShiftedHam w lam b g QEQ + c_glob • (1 : HermitianMat (QubitVec (4 * k) × d) ℂ) := by
  intro F w c_glob R'
  apply Subtype.ext
  change (hashedSlotHam F R' lam b g).mat =
    (hashedSlotShiftedHam w lam b g QEQ + c_glob • (1 : HermitianMat (QubitVec (4 * k) × d) ℂ)).mat
  rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one]
  ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
  have hS_app : (hashedSlotShiftedHam w lam b g QEQ).mat (z₁, x₁) (z₂, x₂) =
      ∑ i : Fin M, ((((w i / 2 : ℝ) : ℂ) * (if z₁ = z₂ then (QEQ i).mat x₁ x₂ else 0)) +
        (((lam * qubitSign (g i) / 2 : ℝ) : ℂ) * (probeZ (4 * k) (b i) z₁ z₂ * (QEQ i).mat x₁ x₂))) := by
    change (∑ i : Fin M, _ : Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ) (z₁, x₁) (z₂, x₂) = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.add_apply, Matrix.of_apply]
  change blockDiag (fun z => (hashedBranchH F R' lam b g z).mat) (z₁, x₁) (z₂, x₂) = _
  rw [Matrix.add_apply, hS_app]
  simp only [blockDiag, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, probeZ_apply, Complex.real_smul]
  have hR_mat : ∀ i : Fin M, (R' i).mat x₁ x₂ = ((1 / 2 : ℝ) : ℂ) * (QEQ i).mat x₁ x₂ := fun i => by
    dsimp only [R']; rw [hR i, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
  by_cases hz : z₁ = z₂
  · subst hz
    rw [hashedBranchH_eq_sum]
    simp only [↓reduceIte, true_and, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
      HermitianMat.mat_smul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    cases isZero
    · simp only [Bool.false_eq_true, ↓reduceIte, F, w, c_glob]
      have hF_mat : (WUP.FeedbackInfo.feedbackFieldOp tests u (1 / 2) cHat).mat x₁ x₂ =
          ∑ i : Fin M, ((((64 * u ^ 2 * (cHat i - 1 / 4)) / 2 : ℝ) : ℂ) * (QEQ i).mat x₁ x₂ +
            (((-32 * u ^ 2 * (cHat i) ^ 2 : ℝ) : ℂ) * if x₁ = x₂ then 1 else 0)) := by
        unfold WUP.FeedbackInfo.feedbackFieldOp lossOp
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply, Matrix.sum_apply,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [HermitianMat.mat_add, HermitianMat.mat_sub, hD i, hR i, HermitianMat.mat_smul,
          HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Complex.real_smul]
        push_cast; ring
      rw [hF_mat, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsc : ((-32 * u ^ 2 * ∑ i : Fin M, cHat i ^ 2 : ℝ) : ℂ) * (if x₁ = x₂ then (1 : ℂ) else 0) =
          ∑ i : Fin M, ((-32 * u ^ 2 * cHat i ^ 2 : ℝ) : ℂ) * (if x₁ = x₂ then (1 : ℂ) else 0) := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hsc]
      have hZsum : ∑ i : Fin M, ((lam * qubitSign (g i) * qubitSign (z₁ (b i)) : ℝ) : ℂ) * (R' i).mat x₁ x₂ =
          ∑ i : Fin M, ((lam * qubitSign (g i) / 2 : ℝ) : ℂ) *
            ((qubitSign (z₁ (b i)) : ℂ) * (QEQ i).mat x₁ x₂) :=
        Finset.sum_congr rfl fun i _ => by rw [hR_mat i]; push_cast; ring
      rw [hZsum]; ring
    · simp only [↓reduceIte, F, w, c_glob, HermitianMat.mat_zero, Matrix.zero_apply, zero_add,
        zero_div, Complex.ofReal_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => by rw [hR_mat i]; push_cast; ring
  · simp [hz]

/-- Exact `2 M`-term LCU block encoding of `hashedSlotShiftedHam w lam b g QEQ` on
    `QubitVec (4 * k) × d` at exact scale `α_slot = (1 / 2) ∑_i (|w_i| + |lam|)` using exact
    zero-block encodings `U_QEQ i` of `QEQ i`. -/
theorem hashedSlotBlockEnc {M k : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] [NeZero M] (hM : 0 < M)
    (w : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (QEQ : Fin M → HermitianMat d ℂ)
    (U_QEQ : Fin M → Matrix (A × d) (A × d) ℂ)
    (hU_QEQ : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat) :
    let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam)
    ∃ U_slot : Matrix ((Fin (2 * M) × A) × (QubitVec (4 * k) × d))
                      ((Fin (2 * M) × A) × (QubitVec (4 * k) × d)) ℂ,
      IsBlockEncoding U_slot (hashedSlotShiftedHam w lam b g QEQ).mat α_slot 0 := by
  intro α_slot
  have h2M : 0 < 2 * M := Nat.mul_pos (by norm_num) hM
  let termW : Fin (2 * M) → ℝ := fun r =>
    if r.val < M then |w ⟨r.val % M, Nat.mod_lt _ hM⟩| / 2 else lam / 2
  let termSgn : Fin (2 * M) → ℂ := fun r =>
    let i : Fin M := ⟨r.val % M, Nat.mod_lt _ hM⟩
    if r.val < M then (if 0 ≤ w i then 1 else -1)
    else (if g i = 0 then 1 else -1)
  let liftI : Fin M → Matrix (A × (QubitVec (4 * k) × d)) (A × (QubitVec (4 * k) × d)) ℂ := fun i =>
    Matrix.of fun p q => if p.2.1 = q.2.1 then U_QEQ i (p.1, p.2.2) (q.1, q.2.2) else 0
  let liftZ : Fin M → Matrix (A × (QubitVec (4 * k) × d)) (A × (QubitVec (4 * k) × d)) ℂ := fun i =>
    Matrix.of fun p q => probeZ (4 * k) (b i) p.2.1 q.2.1 * U_QEQ i (p.1, p.2.2) (q.1, q.2.2)
  let termU : Fin (2 * M) → Matrix (A × (QubitVec (4 * k) × d)) (A × (QubitVec (4 * k) × d)) ℂ := fun r =>
    let i : Fin M := ⟨r.val % M, Nat.mod_lt _ hM⟩
    if r.val < M then liftI i else liftZ i
  have hliftI_u : ∀ i, liftI i ∈ Matrix.unitaryGroup (A × (QubitVec (4 * k) × d)) ℂ := by
    intro i
    have hUU := (Matrix.mem_unitaryGroup_iff).mp (hU_QEQ i)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftI, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b₁ = b₂
    · subst hb
      have hinner : ∀ a : A, ∑ z : QubitVec (4 * k), ∑ x : d,
          (if b₁ = z then U_QEQ i (a₁, x₁) (a, x) else 0) *
            star (if b₁ = z then U_QEQ i (a₂, x₂) (a, x) else 0) =
          ∑ x : d, U_QEQ i (a₁, x₁) (a, x) * star (U_QEQ i (a₂, x₂) (a, x)) := fun a => by
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz]
        · simp
      simp_rw [hinner]
      have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hxy
      rw [hxy]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : x₁ = x₂ <;> simp [h1, h2]
    · have hne : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ x₁ = x₂) := fun h => hb h.2.1
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : b₁ = z
      · have h2 : b₂ ≠ z := fun h => hb (h1.trans h.symm); simp [h1, h2]
      · simp [h1]
  have hliftZ_u : ∀ i, liftZ i ∈ Matrix.unitaryGroup (A × (QubitVec (4 * k) × d)) ℂ := by
    intro i
    have hUU := (Matrix.mem_unitaryGroup_iff).mp (hU_QEQ i)
    have hZZ := (Matrix.mem_unitaryGroup_iff).mp (pauliMat_unitary (probePauli (4 * k) (b i) .Z))
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftZ, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, star_mul']
    have hfactor :
        (∑ a : A, ∑ z : QubitVec (4 * k), ∑ x : d,
          probeZ (4 * k) (b i) b₁ z * U_QEQ i (a₁, x₁) (a, x) *
            (star (probeZ (4 * k) (b i) b₂ z) * star (U_QEQ i (a₂, x₂) (a, x)))) =
        (∑ z : QubitVec (4 * k), probeZ (4 * k) (b i) b₁ z * star (probeZ (4 * k) (b i) b₂ z)) *
        (∑ a : A, ∑ x : d, U_QEQ i (a₁, x₁) (a, x) * star (U_QEQ i (a₂, x₂) (a, x))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor]
    have hZb := congrFun₂ hZZ b₁ b₂
    have hUxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hZb hUxy
    change (∑ z : QubitVec (4 * k), probeZ (4 * k) (b i) b₁ z * star (probeZ (4 * k) (b i) b₂ z)) =
      if b₁ = b₂ then 1 else 0 at hZb
    rw [hZb, hUxy]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> by_cases h3 : x₁ = x₂ <;> simp [h1, h2, h3]
  let e2M : Fin 2 × Fin M ≃ Fin (2 * M) :=
    { toFun := fun p => ⟨p.1.val * M + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun r => (⟨r.val / M, Nat.div_lt_of_lt_mul (by have hr := r.isLt; linarith)⟩, ⟨r.val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨a, i⟩ => by
        ext
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun r => by ext; dsimp only; rw [mul_comm (r.val / M) M]; exact Nat.div_add_mod r.val M }
  have hW_sum : ∑ r : Fin (2 * M), termW r = α_slot := by
    rw [← Equiv.sum_comp e2M, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hlt0 : ∀ i : Fin M, (e2M (0, i)).val < M := fun i => by change 0 * M + i.val < M; simp [i.isLt]
    have hge1 : ∀ i : Fin M, ¬ (e2M (1, i)).val < M := fun i => by change ¬ (1 * M + i.val < M); omega
    have hmod0 : ∀ i : Fin M, (⟨(e2M (0, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun i => by
      ext; change (0 * M + i.val) % M = i.val; simp [Nat.mod_eq_of_lt i.isLt]
    simp only [termW, hlt0, hge1, hmod0, ↓reduceIte, ← Finset.sum_add_distrib]
    dsimp only [α_slot]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hα_pos : 0 < α_slot := by
    dsimp only [α_slot]
    have hge : (M : ℝ) * lam ≤ ∑ i : Fin M, (|w i| + lam) := by
      calc (M : ℝ) * lam = ∑ _i : Fin M, lam := by simp
        _ ≤ ∑ i : Fin M, (|w i| + lam) := Finset.sum_le_sum fun i _ => by linarith [abs_nonneg (w i)]
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    nlinarith
  have hlcu := lcuExactBlockEnc_isBlockEncoding h2M (w := termW)
    (fun r => by dsimp only [termW]; split_ifs <;> positivity)
    (by rw [hW_sum]; exact hα_pos)
    (sgn := termSgn) (fun r => by dsimp only [termSgn]; split_ifs <;> simp)
    (U := termU) (fun r => by dsimp only [termU]; split_ifs; exact hliftI_u _; exact hliftZ_u _)
  rw [hW_sum] at hlcu
  have hmatch : ∑ r : Fin (2 * M), ((termW r : ℂ) * termSgn r) • zeroBlock (termU r) =
      (hashedSlotShiftedHam w lam b g QEQ).mat := by
    rw [← Equiv.sum_comp e2M, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    have hlt0 : ∀ i : Fin M, (e2M (0, i)).val < M := fun i => by change 0 * M + i.val < M; simp [i.isLt]
    have hge1 : ∀ i : Fin M, ¬ (e2M (1, i)).val < M := fun i => by change ¬ (1 * M + i.val < M); omega
    have hmod : ∀ (a : Fin 2) (i : Fin M), (⟨(e2M (a, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun a i => by
      ext; change (a.val * M + i.val) % M = i.val
      rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zeroBlock_apply,
      termW, termSgn, termU, hlt0, hge1, hmod, ↓reduceIte, liftI, liftZ, Matrix.of_apply]
    have hQij := congrFun₂ (hU_zb i) x₁ x₂
    simp only [zeroBlock_apply] at hQij
    rw [hQij]
    have hw_sgn : ((|w i| / 2 : ℝ) : ℂ) * (if 0 ≤ w i then (1 : ℂ) else -1) = ((w i / 2 : ℝ) : ℂ) := by
      split_ifs with hw
      · rw [abs_of_nonneg hw, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hw)]; push_cast; ring
    have hg_sgn : ((lam / 2 : ℝ) : ℂ) * (if g i = 0 then (1 : ℂ) else -1) =
        ((lam * qubitSign (g i) / 2 : ℝ) : ℂ) := by
      unfold qubitSign; split_ifs <;> push_cast <;> ring
    rw [hw_sgn, hg_sgn]
  rw [hmatch] at hlcu
  exact ⟨lcuExactBlockEnc h2M termW termSgn termU, hlcu⟩

/-- Polymorphic data-register ancilla for retained-batch pulse block encoding (with arbitrary `[Zero A]`
    ancilla for the compiled effect block encoding `U_S i`). -/
abbrev KeepLayerDataAnc (B : ℕ) (A : Type) :=
  Fin B × (ZMod (2 ^ counterBits 2) × A)

/-- Polymorphic term ancilla for retained-batch pulse block encoding on `KeepSpace B M T N d_reg`. -/
abbrev KeepLayerTermAnc (B : ℕ) (A : Type) :=
  (Fin 2 × Qubit) × KeepLayerDataAnc B A

/-- Polymorphic full LCU ancilla for retained-batch pulse block encoding on `KeepSpace B M T N d_reg`. -/
abbrev KeepLayerAnc (M B : ℕ) (A : Type) :=
  Qubit × (Fin (3 * M) × KeepLayerTermAnc B A)

instance instDecidableEqKeepLayerDataAnc (B : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (KeepLayerDataAnc B A) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance)

instance instDecidableEqKeepLayerTermAnc (B : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (KeepLayerTermAnc B A) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqKeepLayerDataAnc B A)

instance instDecidableEqKeepLayerAnc (M B : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (KeepLayerAnc M B A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (instDecidableEqKeepLayerTermAnc B A))

/-- Exact power-of-two-scaled block encoding of the retained-batch layer Hamiltonian
    `WUP.WeakMeasurement.keepPulseH B S (N := N) j β_j` DIRECTLY on `KeepSpace B M T N d_reg`,
    built from ANY exact zero-block encodings `U_S i : Matrix (A × d_reg) (A × d_reg) ℂ` of `S i`! -/
theorem keepPulseLayerBlockEnc {M T N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    (j : Fin T) {β_j b_star : ℝ} (hβ_pos : 0 < β_j) (hβ_le : β_j ≤ b_star) :
    let α_raw : ℝ := (M : ℝ) * (4 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + β_j ^ 2)
    let α_pad : ℕ := 2 ^ Nat.clog 2 ⌈α_raw⌉₊
    ∃ U_pad : Matrix (KeepLayerAnc M B A × KeepSpace B M T N d_reg)
                     (KeepLayerAnc M B A × KeepSpace B M T N d_reg) ℂ,
      IsBlockEncoding U_pad (WUP.WeakMeasurement.keepPulseH B S (N := N) j β_j).mat (α_pad : ℝ) 0 ∧
      (α_pad : ℝ) ≤ 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 := by
  intro α_raw α_pad
  have h3M : 0 < 3 * M := Nat.mul_pos (by norm_num) hM
  have hα_pos : 0 < α_raw := by
    dsimp only [α_raw]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsq : 0 < β_j ^ 2 := sq_pos_of_pos hβ_pos
    have hterm : 0 ≤ 4 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) := by positivity
    nlinarith
  have hα_le_pad : α_raw ≤ (α_pad : ℝ) :=
    (Nat.le_ceil α_raw).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  -- Lift `U_S i` onto register `k : Fin B`, build exact zero-block encodings of `batchAvgA` and `batchAvgD`
  let liftReg : Fin B → Matrix (A × d_reg) (A × d_reg) ℂ →
      Matrix (A × (Fin B → d_reg)) (A × (Fin B → d_reg)) ℂ := fun k U =>
    Matrix.of fun p q =>
      if ∀ l : Fin B, l ≠ k → p.2 l = q.2 l then U (p.1, p.2 k) (q.1, q.2 k) else 0
  have hliftReg_u : ∀ (k : Fin B) (U : Matrix (A × d_reg) (A × d_reg) ℂ),
      U ∈ Matrix.unitaryGroup (A × d_reg) ℂ →
      liftReg k U ∈ Matrix.unitaryGroup (A × (Fin B → d_reg)) ℂ := by
    intro k U hU
    have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftReg, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : ∀ l : Fin B, l ≠ k → x₁ l = x₂ l
    · have hinner : ∀ a : A,
          (∑ z : Fin B → d_reg,
            (if ∀ l, l ≠ k → x₁ l = z l then U (a₁, x₁ k) (a, z k) else 0) *
            star (if ∀ l, l ≠ k → x₂ l = z l then U (a₂, x₂ k) (a, z k) else 0)) =
          ∑ y : d_reg, U (a₁, x₁ k) (a, y) * star (U (a₂, x₂ k) (a, y)) := by
        intro a
        let f : d_reg → Fin B → d_reg := fun y => Function.update x₁ k y
        have hsupp : ∀ z : Fin B → d_reg, (∀ l, l ≠ k → x₁ l = z l) → z = f (z k) := fun z hz => by
          funext l; by_cases hl : l = k
          · subst hl; simp [f]
          · simp [f, hl, hz l hl]
        calc ∑ z : Fin B → d_reg, _
            = ∑ z ∈ Finset.univ.image f,
                (if ∀ l, l ≠ k → x₁ l = z l then U (a₁, x₁ k) (a, z k) else 0) *
                star (if ∀ l, l ≠ k → x₂ l = z l then U (a₂, x₂ k) (a, z k) else 0) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hzn => ?_
              by_cases hz : ∀ l, l ≠ k → x₁ l = z l
              · exact absurd (Finset.mem_image.mpr ⟨z k, Finset.mem_univ _, (hsupp z hz).symm⟩) hzn
              · simp [hz]
          _ = ∑ y : d_reg,
                (if ∀ l, l ≠ k → x₁ l = f y l then U (a₁, x₁ k) (a, f y k) else 0) *
                star (if ∀ l, l ≠ k → x₂ l = f y l then U (a₂, x₂ k) (a, f y k) else 0) := by
              refine Finset.sum_image fun y₁ _ y₂ _ h => ?_
              have := congrFun h k; simpa [f] using this
          _ = ∑ y : d_reg, U (a₁, x₁ k) (a, y) * star (U (a₂, x₂ k) (a, y)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have h1 : ∀ l, l ≠ k → x₁ l = f y l := fun l hl => by simp [f, hl]
              have h2 : ∀ l, l ≠ k → x₂ l = f y l := fun l hl => by simp [f, hl, (hrest l hl).symm]
              rw [ite_eq_left h1, ite_eq_left h2]
              simp [f]
      simp_rw [hinner]
      have hxy := congrFun₂ hUU (a₁, x₁ k) (a₂, x₂ k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hxy
      rw [hxy]
      have heq_x : x₁ = x₂ ↔ x₁ k = x₂ k := ⟨fun h => congrFun h k, fun hk =>
        funext fun l => if hlk : l = k then hlk ▸ hk else hrest l hlk⟩
      by_cases ha : a₁ = a₂ <;> by_cases hx : x₁ k = x₂ k <;> simp [ha, hx, heq_x]
    · have hne : x₁ ≠ x₂ := fun h => hrest (fun l _ => congrFun h l)
      simp only [hne, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ l, l ≠ k → x₁ l = z l
      · have h2 : ¬ ∀ l, l ≠ k → x₂ l = z l := fun h2 => hrest fun l hl => (h1 l hl).trans (h2 l hl).symm
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  let padCnt : Matrix (A × (Fin B → d_reg)) (A × (Fin B → d_reg)) ℂ →
      Matrix ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg))
             ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg)) ℂ := fun U =>
    Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0
  have hpadCnt_u : ∀ U : Matrix (A × (Fin B → d_reg)) (A × (Fin B → d_reg)) ℂ,
      U ∈ Matrix.unitaryGroup (A × (Fin B → d_reg)) ℂ →
      padCnt U ∈ Matrix.unitaryGroup ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg)) ℂ := by
    intro U hU
    have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨c₁, a₁⟩, x₁⟩ ⟨⟨c₂, a₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padCnt, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc; rw [Finset.sum_eq_single c₁]
      · simp only [↓reduceIte, true_and]
        have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] using hxy
      · intro c _ hc'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc']
      · simp
    · have hne : ¬ ((c₁ = c₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hc h.1.1
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : c₁ = c
      · have h2 : c₂ ≠ c := fun h => hc (h1.trans h.symm); simp [h1, h2]
      · simp [h1]
  let U_A_reg : Fin M → Matrix (KeepLayerDataAnc B A × (Fin B → d_reg))
                               (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ)) (fun k => padCnt (liftReg k (U_S i)))
  let U_D_reg : Fin M → Matrix (KeepLayerDataAnc B A × (Fin B → d_reg))
                               (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ))
      (fun k => reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftReg k (U_S i)))
  have hUA_u : ∀ i, U_A_reg i ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc_unitary hB (fun _ => zero_le_one) (by simp; exact Nat.cast_pos.mpr hB)
      (fun _ => norm_one) (fun k => hpadCnt_u _ (hliftReg_u k _ (hU_S i)))
  have hUD_u : ∀ i, U_D_reg i ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc_unitary hB (fun _ => zero_le_one) (by simp; exact Nat.cast_pos.mpr hB)
      (fun _ => norm_one) (fun k => reusableProdUnitary_unitary (fun _ => hliftReg_u k _ (hU_S i)))
  have hlift_zb : ∀ (k : Fin B) (i : Fin M), zeroBlock (liftReg k (U_S i)) = (regHerm k (S i)).mat := by
    intro k i; ext x y
    have hUxy := congrFun₂ (hU_zb i) (x k) (y k)
    simp only [zeroBlock_apply] at hUxy
    simp only [zeroBlock_apply, liftReg, regHerm, Matrix.of_apply, hUxy]
    rfl
  have hUA_zb : ∀ i, zeroBlock (U_A_reg i) = (batchAvgA B S i).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => hpadCnt_u _ (hliftReg_u k _ (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_pad : ∀ k : Fin B, zeroBlock (padCnt (liftReg k (U_S i))) = (regHerm k (S i)).mat := fun k => by
      rw [← hlift_zb k i]; ext x y
      simp only [zeroBlock_apply, padCnt, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, ↓reduceIte]
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_pad] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun M => ((B : ℝ)⁻¹ : ℂ) • M) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    rw [← hmul]; unfold batchAvgA; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    ext a b; simp [Complex.real_smul]
  have hUD_zb : ∀ i, zeroBlock (U_D_reg i) = (batchAvgD B S i).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => reusableProdUnitary_unitary (m := 2) (fun _ => hliftReg_u k _ (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_prod : ∀ k : Fin B,
        zeroBlock (reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftReg k (U_S i))) =
        (regHerm k (S i ^ 2)).mat := fun k => by
      rw [reusableProdUnitary_zeroBlock]
      simp only [matFinProd, Matrix.mul_one, hlift_zb k i, regHerm_mat, HermitianMat.mat_pow, sq]
      exact regOp_mul_same k (S i).mat (S i).mat
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_prod] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun M => ((B : ℝ)⁻¹ : ℂ) • M) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    rw [← hmul]; unfold batchAvgD; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    ext a b; simp [Complex.real_smul]
  -- Lift counter-slot unitary `U_cnt` at layer `t_lay : Fin T`, coord `i : Fin M`, plus data unitary `U_dat`
  let liftLayerCntDat : Fin T → Fin M →
      Matrix ((Fin 2 × Qubit) × Fin (N + 1)) ((Fin 2 × Qubit) × Fin (N + 1)) ℂ →
      Matrix (KeepLayerDataAnc B A × (Fin B → d_reg)) (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      Matrix (KeepLayerTermAnc B A × KeepSpace B M T N d_reg)
             (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := fun t_lay i U_cnt U_dat =>
    Matrix.of fun p q =>
      if ∀ (ti : Fin T × Fin M), ti ≠ (t_lay, i) → p.2.2 ti = q.2.2 ti then
        U_cnt (p.1.1, p.2.2 (t_lay, i)) (q.1.1, q.2.2 (t_lay, i)) * U_dat (p.1.2, p.2.1) (q.1.2, q.2.1)
      else 0
  have hliftLayer_u : ∀ (t_lay : Fin T) (i : Fin M) (U_cnt U_dat),
      U_cnt ∈ Matrix.unitaryGroup ((Fin 2 × Qubit) × Fin (N + 1)) ℂ →
      U_dat ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      liftLayerCntDat t_lay i U_cnt U_dat ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := by
    intro t_lay i U_cnt U_dat hUc hUd
    have hUc1 := (Matrix.mem_unitaryGroup_iff).mp hUc
    have hUd1 := (Matrix.mem_unitaryGroup_iff).mp hUd
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨ac₁, ad₁⟩, x₁, c₁⟩ ⟨⟨ac₂, ad₂⟩, x₂, c₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × KeepSpace B M T N d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _)]
    have hsplit_s : ∀ (ac : Fin 2 × Qubit) (ad : KeepLayerDataAnc B A),
        (∑ s : (Fin B → d_reg) × KeepCnt T M N,
          liftLayerCntDat t_lay i U_cnt U_dat ((ac₁, ad₁), (x₁, c₁)) ((ac, ad), s) *
          (liftLayerCntDat t_lay i U_cnt U_dat)ᴴ ((ac, ad), s) ((ac₂, ad₂), (x₂, c₂))) =
        ∑ x : Fin B → d_reg, ∑ c : KeepCnt T M N,
          (if ∀ (ti : Fin T × Fin M), ti ≠ (t_lay, i) → c₁ ti = c ti then
            U_cnt (ac₁, c₁ (t_lay, i)) (ac, c (t_lay, i)) * U_dat (ad₁, x₁) (ad, x) else 0) *
          star (if ∀ (ti : Fin T × Fin M), ti ≠ (t_lay, i) → c₂ ti = c ti then
            U_cnt (ac₂, c₂ (t_lay, i)) (ac, c (t_lay, i)) * U_dat (ad₂, x₂) (ad, x) else 0) := fun ac ad => by
      rw [Fintype.sum_prod_type]; rfl
    simp_rw [hsplit_s]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : ∀ (ti : Fin T × Fin M), ti ≠ (t_lay, i) → c₁ ti = c₂ ti
    · let upd : Fin (N + 1) → (Fin T × Fin M → Fin (N + 1)) :=
        fun m ti => if ti = (t_lay, i) then m else c₁ ti
      have hupd_eq : ∀ c : Fin T × Fin M → Fin (N + 1),
          (∀ ti, ti ≠ (t_lay, i) → c₁ ti = c ti) → c = upd (c (t_lay, i)) := fun c hc => by
        funext ti; dsimp only [upd]
        by_cases hti : ti = (t_lay, i)
        · subst hti; simp
        · simp [hti, hc ti hti]
      have hsum_c : ∀ ac ad x,
          (∑ c : Fin T × Fin M → Fin (N + 1),
            (if ∀ ti, ti ≠ (t_lay, i) → c₁ ti = c ti then
              U_cnt (ac₁, c₁ (t_lay, i)) (ac, c (t_lay, i)) * U_dat (ad₁, x₁) (ad, x) else 0) *
            star (if ∀ ti, ti ≠ (t_lay, i) → c₂ ti = c ti then
              U_cnt (ac₂, c₂ (t_lay, i)) (ac, c (t_lay, i)) * U_dat (ad₂, x₂) (ad, x) else 0)) =
          (∑ m : Fin (N + 1), U_cnt (ac₁, c₁ (t_lay, i)) (ac, m) * star (U_cnt (ac₂, c₂ (t_lay, i)) (ac, m))) *
            (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := fun ac ad x => by
        calc ∑ c : Fin T × Fin M → Fin (N + 1), _
            = ∑ c ∈ Finset.univ.image upd, _ := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcn => ?_
              by_cases hc : ∀ ti, ti ≠ (t_lay, i) → c₁ ti = c ti
              · exact absurd (Finset.mem_image.mpr ⟨c (t_lay, i), Finset.mem_univ _, (hupd_eq c hc).symm⟩) hcn
              · simp only [hc, ↓reduceIte, zero_mul]
          _ = ∑ m : Fin (N + 1),
                (U_cnt (ac₁, c₁ (t_lay, i)) (ac, m) * U_dat (ad₁, x₁) (ad, x)) *
                star (U_cnt (ac₂, c₂ (t_lay, i)) (ac, m) * U_dat (ad₂, x₂) (ad, x)) := by
              rw [Finset.sum_image (fun m₁ _ m₂ _ h => by have := congrFun h (t_lay, i); simpa [upd] using this)]
              refine Finset.sum_congr rfl fun m _ => ?_
              have h1 : ∀ ti, ti ≠ (t_lay, i) → c₁ ti = upd m ti := fun ti hti => by simp [upd, hti]
              have h2 : ∀ ti, ti ≠ (t_lay, i) → c₂ ti = upd m ti := fun ti hti => by
                simp [upd, hti, (hrest ti hti).symm]
              rw [ite_eq_left h1, ite_eq_left h2]
              simp [upd]
          _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul']; ring
      simp_rw [hsum_c]
      have hfactor :
          (∑ ac : Fin 2 × Qubit, ∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg,
            (∑ m : Fin (N + 1), U_cnt (ac₁, c₁ (t_lay, i)) (ac, m) * star (U_cnt (ac₂, c₂ (t_lay, i)) (ac, m))) *
              (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x)))) =
          (∑ ac : Fin 2 × Qubit, ∑ m : Fin (N + 1),
              U_cnt (ac₁, c₁ (t_lay, i)) (ac, m) * star (U_cnt (ac₂, c₂ (t_lay, i)) (ac, m))) *
          (∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg,
              U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ac _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ad _ => ?_
        rw [Finset.mul_sum]
      rw [hfactor]
      have h1 := congrFun₂ hUc1 (ac₁, c₁ (t_lay, i)) (ac₂, c₂ (t_lay, i))
      have h2 := congrFun₂ hUd1 (ad₁, x₁) (ad₂, x₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1 h2
      simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Prod.mk.injEq] at h1 h2
      rw [h1, h2]
      have hc_eq : c₁ = c₂ ↔ c₁ (t_lay, i) = c₂ (t_lay, i) := ⟨fun h => congrFun h (t_lay, i), fun hm =>
        funext fun ti => if hti : ti = (t_lay, i) then hti ▸ hm else hrest ti hti⟩
      by_cases ha1 : ac₁ = ac₂ <;> by_cases ha2 : ad₁ = ad₂ <;> by_cases hx : x₁ = x₂ <;>
        by_cases hc : c₁ (t_lay, i) = c₂ (t_lay, i) <;> simp [ha1, ha2, hx, hc, hc_eq]
    · have hne : c₁ ≠ c₂ := fun h => hrest (fun ti _ => congrFun h ti)
      simp only [hne, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : ∀ ti, ti ≠ (t_lay, i) → c₁ ti = c ti
      · have h2 : ¬ ∀ ti, ti ≠ (t_lay, i) → c₂ ti = c ti :=
          fun h2 => hrest fun ti hti => (h1 ti hti).trans (h2 ti hti).symm
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  -- Pure-data term unitary (acting only on `Fin B → d_reg`)
  let liftPureDat : Matrix (KeepLayerDataAnc B A × (Fin B → d_reg)) (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      Matrix (KeepLayerTermAnc B A × KeepSpace B M T N d_reg)
             (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := fun U_dat =>
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.2.2 = q.2.2 then U_dat (p.1.2, p.2.1) (q.1.2, q.2.1) else 0
  have hliftPure_u : ∀ U_dat,
      U_dat ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      liftPureDat U_dat ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := by
    intro U_dat hUd
    have hUd1 := (Matrix.mem_unitaryGroup_iff).mp hUd
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨ac₁, ad₁⟩, x₁, c₁⟩ ⟨⟨ac₂, ad₂⟩, x₂, c₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × KeepSpace B M T N d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _)]
    have hsplit_s : ∀ (ac : Fin 2 × Qubit) (ad : KeepLayerDataAnc B A),
        (∑ s : (Fin B → d_reg) × KeepCnt T M N,
          liftPureDat U_dat ((ac₁, ad₁), (x₁, c₁)) ((ac, ad), s) *
          (liftPureDat U_dat)ᴴ ((ac, ad), s) ((ac₂, ad₂), (x₂, c₂))) =
        ∑ x : Fin B → d_reg, ∑ c : KeepCnt T M N,
          (if ac₁ = ac ∧ c₁ = c then U_dat (ad₁, x₁) (ad, x) else 0) *
          star (if ac₂ = ac ∧ c₂ = c then U_dat (ad₂, x₂) (ad, x) else 0) := fun ac ad => by
      rw [Fintype.sum_prod_type]; rfl
    simp_rw [hsplit_s]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hacc : ac₁ = ac₂ ∧ c₁ = c₂
    · rcases hacc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single ac₁]
      · have hinner : ∀ ad x, ∑ c : KeepCnt T M N,
            (if ac₁ = ac₁ ∧ c₁ = c then U_dat (ad₁, x₁) (ad, x) else 0) *
            star (if ac₁ = ac₁ ∧ c₁ = c then U_dat (ad₂, x₂) (ad, x) else 0) =
            U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x)) := fun ad x => by
          rw [Finset.sum_eq_single c₁]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        refine (Finset.sum_congr rfl fun ad _ => Finset.sum_congr rfl fun x _ => hinner ad x).trans ?_
        have h2 := congrFun₂ hUd1 (ad₁, x₁) (ad₂, x₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h2
        simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply, Prod.mk.injEq] at h2
        rw [h2]; by_cases ha : ad₁ = ad₂ <;> by_cases hx : x₁ = x₂ <;> simp [ha, hx]
      · intro ac _ hac
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hac]
      · simp
    · have hne : ¬ ((ac₁ = ac₂ ∧ ad₁ = ad₂) ∧ x₁ = x₂ ∧ c₁ = c₂) := fun h => hacc ⟨h.1.1, h.2.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun ac _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : ac₁ = ac ∧ c₁ = c
      · have h2 : ¬ (ac₂ = ac ∧ c₂ = c) := fun h => hacc ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  -- Assemble the `3 * M` LCU terms (when `j.val = 0`, the `Y_{j-1}` terms have weight `0` and identity unitary,
  -- or keep weight `2 β_j √(4096 N)` with zero-block-0 unitary `X_anc ⊗ I` so `α_raw` matches identically!)
  let zeroEncU : Matrix (KeepLayerTermAnc B A × KeepSpace B M T N d_reg)
                        (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ :=
    Matrix.of fun p q =>
      if p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then
        (Qubit.X : Matrix Qubit Qubit ℂ) p.1.1.2 q.1.1.2
      else 0
  have hzeroEncU_u : zeroEncU ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨⟨f₁, q₁⟩, ad₁⟩, s₁⟩ ⟨⟨⟨f₂, q₂⟩, ad₂⟩, s₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × KeepSpace B M T N d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _),
      Fintype.sum_prod_type (f := fun ac : Fin 2 × Qubit => _)]
    simp only [Matrix.conjTranspose_apply, zeroEncU, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : f₁ = f₂ ∧ ad₁ = ad₂ ∧ s₁ = s₂
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single f₁]
      · have hinner : ∀ q : Qubit,
            ∑ ad : KeepLayerDataAnc B A, ∑ s : KeepSpace B M T N d_reg,
              (if f₁ = f₁ ∧ ad₁ = ad ∧ s₁ = s then (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q else 0) *
              star (if f₁ = f₁ ∧ ad₁ = ad ∧ s₁ = s then (Qubit.X : Matrix Qubit Qubit ℂ) q₂ q else 0) =
            (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q * star ((Qubit.X : Matrix Qubit Qubit ℂ) q₂ q) := fun q => by
          rw [Finset.sum_eq_single ad₁]
          · rw [Finset.sum_eq_single s₁]
            · simp
            · intro s _ hs; simp [Ne.symm hs]
            · simp
          · intro ad _ had; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm had]
          · simp
        refine (Finset.sum_congr rfl fun q _ => hinner q).trans ?_
        fin_cases q₁ <;> fin_cases q₂ <;> simp [Fin.sum_univ_two, Qubit.X]
      · intro f _ hf
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hf]
      · simp
    · have hne : ¬ (((f₁ = f₂ ∧ q₁ = q₂) ∧ ad₁ = ad₂) ∧ s₁ = s₂) := fun h => hrest ⟨h.1.1.1, h.1.2, h.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun ad _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : f₁ = f ∧ ad₁ = ad ∧ s₁ = s
      · have h2 : ¬ (f₂ = f ∧ ad₂ = ad ∧ s₂ = s) :=
          fun h => hrest ⟨h1.1.trans h.1.symm, h1.2.1.trans h.2.1.symm, h1.2.2.trans h.2.2.symm⟩
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hzeroEncU_zb : zeroBlock zeroEncU = 0 := by
    ext p q
    simp only [zeroBlock_apply, zeroEncU, Matrix.of_apply, Matrix.zero_apply,
      Prod.fst_zero, Prod.snd_zero, Qubit.X]
    split_ifs <;> simp
  let termW : Fin (3 * M) → ℝ := fun r =>
    if r.val / M = 0 then 2 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ))
    else if r.val / M = 1 then 2 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ))
    else β_j ^ 2
  let termSgn : Fin (3 * M) → ℂ := fun r =>
    if r.val / M = 0 then 1 else if r.val / M = 1 then 1 else -1
  let termU : Fin (3 * M) →
      Matrix (KeepLayerTermAnc B A × KeepSpace B M T N d_reg)
             (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := fun r =>
    let i : Fin M := ⟨r.val % M, Nat.mod_lt _ hM⟩
    if r.val / M = 0 then liftLayerCntDat j i (keepCounterZUnitary N) (U_A_reg i)
    else if r.val / M = 1 then
      if hj : 0 < j.val then liftLayerCntDat ⟨j.val - 1, by omega⟩ i (keepCounterYUnitary N) (U_A_reg i)
      else zeroEncU
    else liftPureDat (U_D_reg i)
  have htu : ∀ r, termU r ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × KeepSpace B M T N d_reg) ℂ := fun r => by
    dsimp only [termU]; split_ifs
    · exact hliftLayer_u _ _ _ _ (keepCounterZUnitary_isBlockEncoding (r := 4096) hN).1 (hUA_u _)
    · exact hliftLayer_u _ _ _ _ (keepCounterYUnitary_isBlockEncoding (r := 4096) hN).1 (hUA_u _)
    · exact hzeroEncU_u
    · exact hliftPure_u _ (hUD_u _)
  let e3M : Fin 3 × Fin M ≃ Fin (3 * M) :=
    { toFun := fun p => ⟨p.1.val * M + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun r => (⟨r.val / M, Nat.div_lt_of_lt_mul (by have hr := r.isLt; linarith)⟩, ⟨r.val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨a, i⟩ => by
        ext
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun r => by ext; dsimp only; rw [mul_comm (r.val / M) M]; exact Nat.div_add_mod r.val M }
  have hq0 : ∀ i : Fin M, (e3M (0, i)).val / M = 0 := fun i => by
    change (0 * M + i.val) / M = 0; rw [zero_mul, zero_add, Nat.div_eq_of_lt i.isLt]
  have hq1 : ∀ i : Fin M, (e3M (1, i)).val / M = 1 := fun i => by
    change (1 * M + i.val) / M = 1; rw [one_mul, add_comm, Nat.add_div_right _ hM, Nat.div_eq_of_lt i.isLt]
  have hq2 : ∀ i : Fin M, (e3M (2, i)).val / M = 2 := fun i => by
    change (2 * M + i.val) / M = 2; rw [mul_comm 2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : ∀ (a : Fin 3) (i : Fin M), (⟨(e3M (a, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun a i => by
    ext; change (a.val * M + i.val) % M = i.val; rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have htw_sum : ∑ r : Fin (3 * M), termW r = α_raw := by
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [termW, hq0, hq1, hq2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [α_raw]; ring
  have hlcu := lcuExactBlockEnc_isBlockEncoding h3M (w := termW)
    (fun r => by dsimp only [termW]; split_ifs <;> positivity)
    (by rw [htw_sum]; exact hα_pos)
    (sgn := termSgn) (fun r => by dsimp only [termSgn]; split_ifs <;> simp) htu
  rw [htw_sum] at hlcu
  -- Match zero block of LCU with `keepPulseH B S (N := N) j β_j`
  have hZ_eq : (keepCounterZ 4096 N).mat = counterZ N 4096 := by
    ext a b; simp [keepCounterZ, keepCounterAnn, counterZ, counterAnn]
  have hY_eq : (keepCounterY 4096 N).mat = counterY N 4096 := by
    ext a b; simp [keepCounterY, keepCounterAnn, counterY, counterAnn]
  have hZ_zb : ((2 * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterZUnitary N) =
      counterZ N 4096 := by
    rw [← hZ_eq]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (keepCounterZUnitary_isBlockEncoding (r := 4096) hN).2)).symm
  have hY_zb : ((2 * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterYUnitary N) =
      counterY N 4096 := by
    rw [← hY_eq]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (keepCounterYUnitary_isBlockEncoding (r := 4096) hN).2)).symm
  have hH_match : ∑ r : Fin (3 * M), ((termW r : ℂ) * termSgn r) • zeroBlock (termU r) =
      (WUP.WeakMeasurement.keepPulseH B S (N := N) j β_j).mat := by
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three, WUP.WeakMeasurement.keepPulseH_mat]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      zeroBlock_apply, termW, termSgn, termU, hq0, hq1, hq2, hmod, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      liftLayerCntDat, liftPureDat, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, true_and]
    have hAij := congrFun₂ (hUA_zb i) x₁ x₂
    have hDij := congrFun₂ (hUD_zb i) x₁ x₂
    have hZij := congrFun₂ hZ_zb (c₁ (j, i)) (c₂ (j, i))
    simp only [zeroBlock_apply, Matrix.smul_apply, smul_eq_mul] at hAij hDij hZij
    rw [hAij, hDij]
    have hmul_lift : ∀ (t_lay : Fin T) (Cmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
        (counterLift (B := B) (d_reg := d_reg) t_lay i Cmat *
          liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat) (x₁, c₁) (x₂, c₂) =
        if ∀ ti : Fin T × Fin M, ti ≠ (t_lay, i) → c₁ ti = c₂ ti then
          Cmat (c₁ (t_lay, i)) (c₂ (t_lay, i)) * (batchAvgA B S i).mat x₁ x₂
        else 0 := fun t_lay Cmat => by
      rw [counterLift, liftCnt, liftData, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.kroneckerMap_apply, siteOp_apply]
      split_ifs <;> ring
    rw [Matrix.add_mul, Matrix.add_apply, hmul_lift j (counterZ N 4096)]
    have ht0 : ((2 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) * 1 *
        (if ∀ ti : Fin T × Fin M, ti ≠ (j, i) → c₁ ti = c₂ ti then
          keepCounterZUnitary N (0, c₁ (j, i)) (0, c₂ (j, i)) * (batchAvgA B S i).mat x₁ x₂ else 0) =
        (β_j : ℂ) * (if ∀ ti : Fin T × Fin M, ti ≠ (j, i) → c₁ ti = c₂ ti then
          counterZ N 4096 (c₁ (j, i)) (c₂ (j, i)) * (batchAvgA B S i).mat x₁ x₂ else 0) := by
      split_ifs
      · rw [← hZij]; push_cast; ring
      · simp
    have ht1 : ((2 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) * 1 *
        ((if hj : 0 < j.val then
          liftLayerCntDat ⟨j.val - 1, by omega⟩ i (keepCounterYUnitary N) (U_A_reg i)
        else zeroEncU) (0, (x₁, c₁)) (0, (x₂, c₂))) =
        (β_j : ℂ) * (((if hj : 0 < j.val then counterLift (B := B) (d_reg := d_reg) ⟨j.val - 1, by omega⟩ i (counterY N 4096)
          else (0 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ)) *
          liftData (M := M) (T := T) (N := N) (batchAvgA B S i).mat) (x₁, c₁) (x₂, c₂)) := by
      by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [hmul_lift ⟨j.val - 1, by omega⟩ (counterY N 4096)]
        have hYij := congrFun₂ hY_zb (c₁ (⟨j.val - 1, by omega⟩, i)) (c₂ (⟨j.val - 1, by omega⟩, i))
        simp only [zeroBlock_apply, Matrix.smul_apply, smul_eq_mul] at hYij
        simp only [liftLayerCntDat, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, hAij]
        split_ifs
        · rw [← hYij]; push_cast; ring
        · simp
      · simp only [hj, ↓reduceDIte, Matrix.zero_mul, Matrix.zero_apply, mul_zero]
        have hz0 := congrFun₂ hzeroEncU_zb (x₁, c₁) (x₂, c₂)
        simp only [zeroBlock_apply, Matrix.zero_apply] at hz0
        rw [hz0, mul_zero]
    have ht2 : ((β_j ^ 2 : ℝ) : ℂ) * (-1) * (if c₁ = c₂ then (batchAvgD B S i).mat x₁ x₂ else 0) =
        -(((β_j ^ 2 : ℝ) : ℂ) * (liftData (M := M) (T := T) (N := N) (batchAvgD B S i).mat) (x₁, c₁) (x₂, c₂)) := by
      simp only [liftData, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [ht0, ht1, ht2]; ring
  rw [hH_match] at hlcu
  let U_pad := padBlockEnc (lcuExactBlockEnc h3M termW termSgn termU) α_raw (α_pad : ℝ)
  have hpad_be : IsBlockEncoding U_pad (WUP.WeakMeasurement.keepPulseH B S (N := N) j β_j).mat (α_pad : ℝ) 0 :=
    IsBlockEncoding.pad_scale hlcu hα_pos hα_le_pad
  have hα_pad_ub : (α_pad : ℝ) ≤ 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 := by
    have hpow_le : α_pad ≤ 2 * ⌈α_raw⌉₊ := by
      dsimp only [α_pad]
      by_cases h1 : ⌈α_raw⌉₊ ≤ 1
      · have h0 : Nat.clog 2 ⌈α_raw⌉₊ = 0 :=
          Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by simpa using h1))
        rw [h0, pow_zero]; have hpos_ceil : 1 ≤ ⌈α_raw⌉₊ := Nat.ceil_pos.mpr hα_pos; omega
      · have hcl_pos : 1 ≤ Nat.clog 2 ⌈α_raw⌉₊ := by
          have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega : 2 ^ 0 < ⌈α_raw⌉₊); omega
        have hprev : 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) < ⌈α_raw⌉₊ :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hmul : 2 ^ Nat.clog 2 ⌈α_raw⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hcl_pos, pow_succ, mul_comm]
        omega
    have hceil_lt : (⌈α_raw⌉₊ : ℝ) < α_raw + 1 := Nat.ceil_lt_add_one hα_pos.le
    have hα_le_star : α_raw ≤ (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) := by
      dsimp only [α_raw]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
      have hsq : β_j ^ 2 ≤ b_star ^ 2 := by nlinarith
      have hrt : 4 * β_j * Real.sqrt ((4096 : ℝ) * (N : ℝ)) ≤ 4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) := by
        have hrt_nn := Real.sqrt_nonneg ((4096 : ℝ) * (N : ℝ)); nlinarith
      linarith
    have hpow_R : (α_pad : ℝ) ≤ 2 * (⌈α_raw⌉₊ : ℝ) := by exact_mod_cast hpow_le
    linarith
  exact ⟨U_pad, hpad_be, hα_pad_ub⟩

end CompiledBlockEncodings

/-! ## Section 3: Peeling & Feedback `CostedBatchProtocol` Combinators + Aborted-Prefix TV -/

section CostedPeelingCombinators

open WUP.Foundations.CostedBatchProtocol

/-- `batchBind` (`WUP.Foundations.CompiledProtocol`) equals `protoBind` (`WUP.GeneralTomography.Peeling`). -/
lemma batchBind_eq_protoBind {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B),
      batchBind P f = protoBind P f
  | .halt _, _ => rfl
  | .step _ _ _ _ _ next, f => by
      change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => batchBind (next y) f) =
        AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoBind (next y) f)
      congr 1; funext y; exact batchBind_eq_protoBind (next y) f

/-- `batchMap` (`WUP.Foundations.CompiledProtocol`) equals `protoMapOut` (`WUP.GeneralTomography.Peeling`). -/
lemma batchMap_eq_protoMapOut {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) :
    ∀ (P : AdaptiveBatchProtocol d α B), batchMap g P = protoMapOut g P
  | .halt _ => rfl
  | .step _ _ _ _ _ next => by
      change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => batchMap g (next y)) =
        AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoMapOut g (next y))
      congr 1; funext y; exact batchMap_eq_protoMapOut g (next y)

/-- TV distance bound for `probMap Prod.snd (probBind p K)` under both marginal and kernel perturbations. -/
lemma tvDist_probBind_snd_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p₁ p₂ : ProbDistribution α} {K₁ K₂ : α → ProbDistribution β} {ε_K : ℝ}
    (hK : ∀ a, tvDist (K₁ a) (K₂ a) ≤ ε_K) :
    tvDist (probMap Prod.snd (probBind p₁ K₁)) (probMap Prod.snd (probBind p₂ K₂)) ≤
      tvDist p₁ p₂ + ε_K := by
  classical
  have hpush := tvDist_pushforward_le Prod.snd (probBind p₁ K₁) (probBind p₂ K₂)
  refine hpush.trans ?_
  let e : (Σ _a : α, β) ≃ α × β := Equiv.sigmaEquivProd α β
  let P₁ : ProbDistribution (Σ _a : α, β) := probMap e.symm (probBind p₁ K₁)
  let P₂ : ProbDistribution (Σ _a : α, β) := probMap e.symm (probBind p₂ K₂)
  have hP₁ : ∀ a b, (P₁ ⟨a, b⟩ : ℝ) = (p₁ a : ℝ) * (K₁ a b : ℝ) := fun a b => by
    dsimp only [P₁]; rw [probMap_apply]
    have hfilt : Finset.univ.filter (fun p : α × β => e.symm p = ⟨a, b⟩) = {(a, b)} := by
      ext ⟨a', b'⟩; simp [e]
    rw [hfilt, Finset.sum_singleton, probBind_apply]
  have hP₂ : ∀ a b, (P₂ ⟨a, b⟩ : ℝ) = (p₂ a : ℝ) * (K₂ a b : ℝ) := fun a b => by
    dsimp only [P₂]; rw [probMap_apply]
    have hfilt : Finset.univ.filter (fun p : α × β => e.symm p = ⟨a, b⟩) = {(a, b)} := by
      ext ⟨a', b'⟩; simp [e]
    rw [hfilt, Finset.sum_singleton, probBind_apply]
  have heq : tvDist (probBind p₁ K₁) (probBind p₂ K₂) = tvDist P₁ P₂ := by
    unfold tvDist; congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases s with ⟨a, b⟩
    rw [hP₁ a b, hP₂ a b]; simp [e, probBind_apply]
  rw [heq]
  exact tvDist_probBindSigma_le_add hP₁ hP₂ le_rfl hK

/-- Lift a `CostedBatchProtocol` on `K`-copy block states `(Fin K → d)` to a `CostedBatchProtocol`
    on single-copy states `d` with batch bound `B_tot ≥ B_blk * K`, preserving all gate, oracle,
    bit-op, and live-qubit costs identically and scaling `transcriptCopies` by `K`. -/
def costedLiftBlock {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    CostedBatchProtocol (Fin K → d) Out B_blk → CostedBatchProtocol d Out B_tot
  | .halt o b q => .halt o b q
  | .step k hk m hm Λ g o b q next =>
      let e : (Fin (k * K) → d) ≃ (Fin k → Fin K → d) :=
        { toFun := fun x a b' => x (finProdFinEquiv (a, b'))
          invFun := fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
          left_inv := fun x => funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
          right_inv := fun f => funext fun a => funext fun b' => by simp [finProdFinEquiv.symm_apply_apply] }
      .step (k * K) ((Nat.mul_le_mul_right K hk).trans hB) m hm
        (pullbackPOVM_equiv e Λ) g o b q (fun y => costedLiftBlock K hB (next y))

lemma costedLiftBlock_toProtocol {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk),
      (costedLiftBlock K hB P).toProtocol = protoLiftBlock K hB P.toProtocol
  | .halt _ _ _ => rfl
  | .step _ _ _ _ _ _ _ _ _ next => by
      change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => (costedLiftBlock K hB (next y)).toProtocol) =
        AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoLiftBlock K hB (next y).toProtocol)
      congr 1; funext y; exact costedLiftBlock_toProtocol K hB (next y)

lemma costedLiftBlock_protocolLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk) (ρ : MState d) :
    (costedLiftBlock K hB P).protocolLaw ρ = P.protocolLaw (ρ ⊗ᴹ^ K) := by
  change AdaptiveBatchProtocol.protocolLaw (costedLiftBlock K hB P).toProtocol ρ =
    AdaptiveBatchProtocol.protocolLaw P.toProtocol (ρ ⊗ᴹ^ K)
  rw [costedLiftBlock_toProtocol, protocolLaw_protoLiftBlock]

lemma costedLiftBlock_tvLe {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk)
    (K_id : MState (Fin K → d) → ProbDistribution Out) {ξ : ℝ}
    (htv : ∀ ω : MState (Fin K → d), tvDist (P.protocolLaw ω) (K_id ω) ≤ ξ)
    (ρ : MState d) :
    tvDist ((costedLiftBlock K hB P).protocolLaw ρ) (K_id (ρ ⊗ᴹ^ K)) ≤ ξ := by
  rw [costedLiftBlock_protocolLaw]; exact htv (ρ ⊗ᴹ^ K)

lemma costedLiftBlock_copies_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℝ},
      (∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ C) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, (transcriptCopies τ : ℝ) ≤ C * (K : ℝ)
  | .halt _ _ _, C, hC, ⟨⟩ => by
      have h0 : (0 : ℝ) ≤ C := by
        have h := hC PUnit.unit
        change ((0 : ℕ) : ℝ) ≤ C at h; rwa [Nat.cast_zero] at h
      have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      change ((0 : ℕ) : ℝ) ≤ C * (K : ℝ)
      rw [Nat.cast_zero]; exact mul_nonneg h0 hK
  | .step k _ _ _ _ _ _ _ _ next, C, hC, ⟨y, t⟩ => by
      have hrec := costedLiftBlock_copies_real_le K hB (next y) (C := C - (k : ℝ))
        (fun t' => by
          have h := hC ⟨y, t'⟩
          change ((k + transcriptCopies t' : ℕ) : ℝ) ≤ C at h
          rw [Nat.cast_add] at h; linarith) t
      change ((k * K + transcriptCopies t : ℕ) : ℝ) ≤ C * (K : ℝ)
      rw [Nat.cast_add, Nat.cast_mul]
      linarith

lemma costedLiftBlock_gates_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℕ},
      (∀ τ : P.Transcript, transcriptGates τ ≤ C) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, transcriptGates τ ≤ C
  | .halt _ _ _, _, hC, ⟨⟩ => hC PUnit.unit
  | .step _ _ _ _ _ g _ _ _ next, C, hC, ⟨y, t⟩ => by
      have hne : ∀ (Q : CostedBatchProtocol (Fin K → d) Out B_blk), Nonempty Q.Transcript := by
        intro Q; induction Q with
        | halt _ _ _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ _ _ _ _ ih =>
            obtain ⟨t₀⟩ := ih ⟨0, hm⟩; exact ⟨⟨⟨0, hm⟩, t₀⟩⟩
      obtain ⟨t₀⟩ := hne (next y)
      have hg : g ≤ C := by have h0 := hC ⟨y, t₀⟩; change g + transcriptGates t₀ ≤ C at h0; omega
      have hrec := costedLiftBlock_gates_le K hB (next y) (C := C - g)
        (fun t' => by have h := hC ⟨y, t'⟩; change g + transcriptGates t' ≤ C at h; omega) t
      change g + transcriptGates t ≤ C; omega

lemma costedLiftBlock_oracles_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℕ},
      (∀ τ : P.Transcript, transcriptOracleCalls τ ≤ C) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, transcriptOracleCalls τ ≤ C
  | .halt _ _ _, _, hC, ⟨⟩ => hC PUnit.unit
  | .step _ _ _ _ _ _ o _ _ next, C, hC, ⟨y, t⟩ => by
      have hne : ∀ (Q : CostedBatchProtocol (Fin K → d) Out B_blk), Nonempty Q.Transcript := by
        intro Q; induction Q with
        | halt _ _ _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ _ _ _ _ ih => obtain ⟨t₀⟩ := ih ⟨0, hm⟩; exact ⟨⟨⟨0, hm⟩, t₀⟩⟩
      obtain ⟨t₀⟩ := hne (next y)
      have ho : o ≤ C := by have h0 := hC ⟨y, t₀⟩; change o + transcriptOracleCalls t₀ ≤ C at h0; omega
      have hrec := costedLiftBlock_oracles_le K hB (next y) (C := C - o)
        (fun t' => by have h := hC ⟨y, t'⟩; change o + transcriptOracleCalls t' ≤ C at h; omega) t
      change o + transcriptOracleCalls t ≤ C; omega

lemma costedLiftBlock_bitOps_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℕ},
      (∀ τ : P.Transcript, transcriptBitOps τ ≤ C) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, transcriptBitOps τ ≤ C
  | .halt _ _ _, _, hC, ⟨⟩ => hC PUnit.unit
  | .step _ _ _ _ _ _ _ b _ next, C, hC, ⟨y, t⟩ => by
      have hne : ∀ (Q : CostedBatchProtocol (Fin K → d) Out B_blk), Nonempty Q.Transcript := by
        intro Q; induction Q with
        | halt _ _ _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ _ _ _ _ ih => obtain ⟨t₀⟩ := ih ⟨0, hm⟩; exact ⟨⟨⟨0, hm⟩, t₀⟩⟩
      obtain ⟨t₀⟩ := hne (next y)
      have hb : b ≤ C := by have h0 := hC ⟨y, t₀⟩; change b + transcriptBitOps t₀ ≤ C at h0; omega
      have hrec := costedLiftBlock_bitOps_le K hB (next y) (C := C - b)
        (fun t' => by have h := hC ⟨y, t'⟩; change b + transcriptBitOps t' ≤ C at h; omega) t
      change b + transcriptBitOps t ≤ C; omega

lemma costedLiftBlock_work_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℕ},
      (∀ τ : P.Transcript, transcriptWork τ ≤ C) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, transcriptWork τ ≤ C
  | .halt _ _ _, _, hC, ⟨⟩ => hC PUnit.unit
  | .step _ _ _ _ _ g o b _ next, C, hC, ⟨y, t⟩ => by
      have hne : ∀ (Q : CostedBatchProtocol (Fin K → d) Out B_blk), Nonempty Q.Transcript := by
        intro Q; induction Q with
        | halt _ _ _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ _ _ _ _ ih => obtain ⟨t₀⟩ := ih ⟨0, hm⟩; exact ⟨⟨⟨0, hm⟩, t₀⟩⟩
      obtain ⟨t₀⟩ := hne (next y)
      have hgob : g + o + b ≤ C := by
        have h0 := hC ⟨y, t₀⟩; rw [transcriptWork_step] at h0; omega
      have hrec := costedLiftBlock_work_le K hB (next y) (C := C - (g + o + b))
        (fun t' => by have h := hC ⟨y, t'⟩; rw [transcriptWork_step] at h; omega) t
      change (g + transcriptGates t) + (o + transcriptOracleCalls t) + (b + transcriptBitOps t) ≤ C
      unfold transcriptWork at hrec; omega

lemma costedLiftBlock_peakQubits_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot) :
    ∀ (P : CostedBatchProtocol (Fin K → d) Out B_blk) {Q : ℕ},
      (∀ τ : P.Transcript, transcriptPeakQubits τ ≤ Q) →
      ∀ τ : (costedLiftBlock K hB P).Transcript, transcriptPeakQubits τ ≤ Q
  | .halt _ _ _, _, hQ, ⟨⟩ => hQ PUnit.unit
  | .step _ _ _ _ _ _ _ _ q next, Q, hQ, ⟨y, t⟩ => by
      have hne : ∀ (R : CostedBatchProtocol (Fin K → d) Out B_blk), Nonempty R.Transcript := by
        intro R; induction R with
        | halt _ _ _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ _ _ _ _ ih => obtain ⟨t₀⟩ := ih ⟨0, hm⟩; exact ⟨⟨⟨0, hm⟩, t₀⟩⟩
      obtain ⟨t₀⟩ := hne (next y)
      have hq : q ≤ Q := le_trans (le_max_left _ _) (hQ ⟨y, t₀⟩)
      have hrec := costedLiftBlock_peakQubits_le K hB (next y) (Q := Q)
        (fun t' => le_trans (le_max_right _ _) (hQ ⟨y, t'⟩)) t
      exact max_le hq hrec

/-- Sequential `L`-stage Markov iteration of a `CostedBatchProtocol` updating state `s : S`. -/
def costedIterStage {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    (L : ℕ) → (Fin L → S → CostedBatchProtocol d S B) → CostedBatchProtocol d S B
  | 0, _ => .halt init 0 0
  | L + 1, stage =>
      costedBind (costedIterStage init L (fun k => stage k.castSucc))
        (fun s => stage (Fin.last L) s)

lemma costedIterStage_toProtocol {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B),
      (costedIterStage init L stage).toProtocol =
        protoIterStage init L (fun k s => (stage k s).toProtocol)
  | 0, _ => rfl
  | L + 1, stage => by
      change (costedBind (costedIterStage init L (fun k => stage k.castSucc))
        (fun s => stage (Fin.last L) s)).toProtocol = _
      rw [toProtocol_costedBind, batchBind_eq_protoBind,
        costedIterStage_toProtocol init L (fun k => stage k.castSucc)]
      rfl

lemma costedIterStage_protocolLaw {d S : Type} [Fintype d] [DecidableEq d]
    [Fintype S] [DecidableEq S] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (ρ : MState d) :
    (costedIterStage init L stage).protocolLaw ρ =
      markovChainLaw init L (fun k s => (stage k s).protocolLaw ρ) := by
  change AdaptiveBatchProtocol.protocolLaw (costedIterStage init L stage).toProtocol ρ = _
  rw [costedIterStage_toProtocol]
  exact outputLaw_protoIterStage init L (fun k s => (stage k s).toProtocol) (AdaptiveBatchProtocol.iidSupply ρ)

lemma costedIterStage_tvLe {d S : Type} [Fintype d] [DecidableEq d]
    [Fintype S] [DecidableEq S] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B)
      (K_id : Fin L → S → MState d → ProbDistribution S)
      (ξ : Fin L → ℝ),
      (∀ k s ρ, tvDist ((stage k s).protocolLaw ρ) (K_id k s ρ) ≤ ξ k) →
      ∀ ρ : MState d,
        tvDist ((costedIterStage init L stage).protocolLaw ρ)
          (markovChainLaw init L (fun k s => K_id k s ρ)) ≤ ∑ k : Fin L, ξ k
  | 0, _, _, _, _, ρ => by
      rw [costedIterStage_protocolLaw, Finset.sum_eq_zero (fun k => k.elim0)]
      change tvDist (ProbDistribution.constant init) (ProbDistribution.constant init) ≤ 0
      simp [tvDist]
  | L + 1, stage, K_id, ξ, htv, ρ => by
      rw [costedIterStage_protocolLaw, Fin.sum_univ_castSucc]
      change tvDist
        (probMap Prod.snd (probBind
          (markovChainLaw init L (fun k s => (stage k.castSucc s).protocolLaw ρ))
          (fun s => (stage (Fin.last L) s).protocolLaw ρ)))
        (probMap Prod.snd (probBind
          (markovChainLaw init L (fun k s => K_id k.castSucc s ρ))
          (fun s => K_id (Fin.last L) s ρ))) ≤ _
      have ih := costedIterStage_tvLe init L (fun k => stage k.castSucc)
        (fun k => K_id k.castSucc) (fun k => ξ k.castSucc) (fun k => htv k.castSucc) ρ
      rw [costedIterStage_protocolLaw] at ih
      exact (tvDist_probBind_snd_le (fun s => htv (Fin.last L) s ρ)).trans (add_le_add ih le_rfl)

lemma costedIterStage_copies_real_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℝ),
      (∀ k s τ, (transcriptCopies (P := stage k s) τ : ℝ) ≤ C k) →
      ∀ τ : (costedIterStage init L stage).Transcript,
        (transcriptCopies τ : ℝ) ≤ ∑ k : Fin L, C k
  | 0, _, _, _, ⟨⟩ => by change ((0 : ℕ) : ℝ) ≤ _; simp
  | L + 1, stage, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      have hbind := costedBind_transcriptCopies (costedIterStage init L (fun k => stage k.castSucc))
        (fun s => stage (Fin.last L) s) τ
      change ((transcriptCopies (P := costedBind _ _) τ : ℕ) : ℝ) ≤ _
      rw [hbind, Nat.cast_add]
      exact add_le_add
        (costedIterStage_copies_real_le init L (fun k => stage k.castSucc) (fun k => C k.castSucc)
          (fun k => hC k.castSucc) _)
        (hC (Fin.last L) _ _)

lemma costedIterStage_gates_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℕ),
      (∀ k s τ, (stage k s).transcriptGates τ ≤ C k) →
      ∀ τ : (costedIterStage init L stage).Transcript, transcriptGates τ ≤ ∑ k : Fin L, C k
  | 0, _, _, _, ⟨⟩ => le_rfl
  | L + 1, stage, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptGates_le _ _
        (costedIterStage_gates_le init L (fun k => stage k.castSucc) (fun k => C k.castSucc) (fun k => hC k.castSucc))
        (fun s => hC (Fin.last L) s) τ

lemma costedIterStage_oracles_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℕ),
      (∀ k s τ, (stage k s).transcriptOracleCalls τ ≤ C k) →
      ∀ τ : (costedIterStage init L stage).Transcript, transcriptOracleCalls τ ≤ ∑ k : Fin L, C k
  | 0, _, _, _, ⟨⟩ => le_rfl
  | L + 1, stage, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptOracleCalls_le _ _
        (costedIterStage_oracles_le init L (fun k => stage k.castSucc) (fun k => C k.castSucc) (fun k => hC k.castSucc))
        (fun s => hC (Fin.last L) s) τ

lemma costedIterStage_bitOps_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℕ),
      (∀ k s τ, (stage k s).transcriptBitOps τ ≤ C k) →
      ∀ τ : (costedIterStage init L stage).Transcript, transcriptBitOps τ ≤ ∑ k : Fin L, C k
  | 0, _, _, _, ⟨⟩ => le_rfl
  | L + 1, stage, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptBitOps_le _ _
        (costedIterStage_bitOps_le init L (fun k => stage k.castSucc) (fun k => C k.castSucc) (fun k => hC k.castSucc))
        (fun s => hC (Fin.last L) s) τ

lemma costedIterStage_work_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℕ),
      (∀ k s τ, (stage k s).transcriptWork τ ≤ C k) →
      ∀ τ : (costedIterStage init L stage).Transcript, transcriptWork τ ≤ ∑ k : Fin L, C k
  | 0, _, _, _, ⟨⟩ => le_rfl
  | L + 1, stage, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptWork_le _ _
        (costedIterStage_work_le init L (fun k => stage k.castSucc) (fun k => C k.castSucc) (fun k => hC k.castSucc))
        (fun s => hC (Fin.last L) s) τ

lemma costedIterStage_peakQubits_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S) :
    ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (Q : ℕ),
      (∀ k s τ, (stage k s).transcriptPeakQubits τ ≤ Q) →
      ∀ τ : (costedIterStage init L stage).Transcript, transcriptPeakQubits τ ≤ Q
  | 0, _, _, _, ⟨⟩ => Nat.zero_le _
  | L + 1, stage, Q, hQ, τ => by
      exact (costedBind_transcriptPeakQubits_le _ _
        (costedIterStage_peakQubits_le init L (fun k => stage k.castSucc) Q (fun k => hQ k.castSucc))
        (fun s => hQ (Fin.last L) s) τ).trans (max_le le_rfl le_rfl)

/-- Sequential `J`-level peeling iteration of a `CostedBatchProtocol` accumulating `Fin J → Out`. -/
def costedIterLevels {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (J : ℕ) → ((j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B) →
    CostedBatchProtocol d (Fin J → Out) B
  | 0, _ => .halt Fin.elim0 0 0
  | J + 1, lvl =>
      costedBind (costedIterLevels J (fun j => lvl j.castSucc)) fun hist =>
        costedMap (Fin.snoc (α := fun _ => Out) hist) 0 0 (lvl (Fin.last J) hist)

lemma costedIterLevels_toProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B),
      (costedIterLevels J lvl).toProtocol =
        protoIterLevels J (fun j hist => (lvl j hist).toProtocol)
  | 0, _ => rfl
  | J + 1, lvl => by
      change (costedBind (costedIterLevels J (fun j => lvl j.castSucc)) _).toProtocol = _
      rw [toProtocol_costedBind, batchBind_eq_protoBind,
        costedIterLevels_toProtocol J (fun j => lvl j.castSucc)]
      change protoBind _ (fun hist => (costedMap _ 0 0 (lvl (Fin.last J) hist)).toProtocol) = _
      congr 1; funext hist
      rw [toProtocol_costedMap, batchMap_eq_protoMapOut]

lemma costedIterLevels_protocolLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B) (ρ : MState d) :
    (costedIterLevels J lvl).protocolLaw ρ =
      pathLaw J (fun j hist => (lvl j hist).protocolLaw ρ) := by
  change AdaptiveBatchProtocol.protocolLaw (costedIterLevels J lvl).toProtocol ρ = _
  rw [costedIterLevels_toProtocol]
  exact outputLaw_protoIterLevels J (fun j hist => (lvl j hist).toProtocol) (AdaptiveBatchProtocol.iidSupply ρ)

lemma tvDist_pathLaw_le {Out : Type} [Fintype Out] [DecidableEq Out] :
    ∀ (J : ℕ)
      (K₁ K₂ : (j : Fin J) → (Fin j.val → Out) → ProbDistribution Out)
      (ξ : Fin J → ℝ),
      (∀ j hist, tvDist (K₁ j hist) (K₂ j hist) ≤ ξ j) →
      tvDist (pathLaw J K₁) (pathLaw J K₂) ≤ ∑ j : Fin J, ξ j
  | 0, _, _, _, _ => by
      rw [Finset.sum_eq_zero (fun j => j.elim0)]
      change tvDist (ProbDistribution.constant Fin.elim0) (ProbDistribution.constant Fin.elim0) ≤ 0
      simp [tvDist]
  | J + 1, K₁, K₂, ξ, htv => by
      rw [Fin.sum_univ_castSucc]
      have hsucc : ∀ (K : (j : Fin (J + 1)) → (Fin j.val → Out) → ProbDistribution Out),
          pathLaw (J + 1) K =
            probMap Prod.snd (probBind (pathLaw J (fun j => K j.castSucc))
              (fun hist => probMap (Fin.snoc (α := fun _ => Out) hist) (K (Fin.last J) hist))) := fun K => by
        ext x
        have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
            (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := fun μ a => by
          unfold probExpect; rw [Finset.sum_eq_single a]; · simp
          · intro z _ hz; simp [hz]
          · simp
        rw [hpt, hpt, probExpect_pathLaw_succ, probExpect_map, probExpect_bind]
        refine Finset.sum_congr rfl fun hist _ => ?_
        congr 1; dsimp only; rw [probExpect_map]
      rw [hsucc K₁, hsucc K₂]
      have ih := tvDist_pathLaw_le J (fun j => K₁ j.castSucc) (fun j => K₂ j.castSucc)
        (fun j => ξ j.castSucc) (fun j => htv j.castSucc)
      refine (tvDist_probBind_snd_le (fun hist =>
        (tvDist_pushforward_le (Fin.snoc (α := fun _ => Out) hist) _ _).trans
          (htv (Fin.last J) hist))).trans (add_le_add ih le_rfl)

lemma costedIterLevels_tvLe {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    (K_id : (j : Fin J) → (Fin j.val → Out) → MState d → ProbDistribution Out)
    (ξ : Fin J → ℝ)
    (htv : ∀ j hist ρ, tvDist ((lvl j hist).protocolLaw ρ) (K_id j hist ρ) ≤ ξ j)
    (ρ : MState d) :
    tvDist ((costedIterLevels J lvl).protocolLaw ρ)
      (pathLaw J (fun j hist => K_id j hist ρ)) ≤ ∑ j : Fin J, ξ j := by
  rw [costedIterLevels_protocolLaw]
  exact tvDist_pathLaw_le J _ _ ξ (fun j hist => htv j hist ρ)

lemma costedMap_transcriptCopies_real_le {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B) {C : ℝ}
    (h : ∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    (transcriptCopies τ : ℝ) ≤ C := by
  have h1 : (transcriptCopies τ : ℕ) =
      transcriptCopies (costedBindTranscriptEquiv P (fun a => .halt (g a) extraBitOps liveQubits) τ).1 := by
    have hb := costedBind_transcriptCopies P (fun a => .halt (g a) extraBitOps liveQubits) τ
    change transcriptCopies τ = _ + 0 at hb; omega
  rw [h1]; exact h _

lemma costedSeq_transcriptCopies_real_le {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℝ),
      (∀ i τ, (transcriptCopies (P := Ps i) τ : ℝ) ≤ Cs i) →
      ∀ τ : (costedSeq N Ps).Transcript, (transcriptCopies τ : ℝ) ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => by change ((0 : ℕ) : ℝ) ≤ _; simp
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      have hbind := costedBind_transcriptCopies (costedSeq N (fun i => Ps i.castSucc))
        (fun pref => costedMap (fun last => Fin.snoc (α := fun _ => α) pref last) 0 0 (Ps (Fin.last N))) τ
      change ((transcriptCopies (P := costedBind _ _) τ : ℕ) : ℝ) ≤ _
      rw [hbind, Nat.cast_add]
      exact add_le_add
        (costedSeq_transcriptCopies_real_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc) _)
        (costedMap_transcriptCopies_real_le _ 0 0 (Ps (Fin.last N)) (hC (Fin.last N)) _)

lemma costedRepeat_transcriptCopies_real_le {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) {C : ℝ}
    (h : ∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    (transcriptCopies τ : ℝ) ≤ (N : ℝ) * C := by
  simpa [costedRepeat, Finset.sum_const, nsmul_eq_mul] using
    costedSeq_transcriptCopies_real_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedIterLevels_copies_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
      (C : Fin J → ℝ),
      (∀ j hist τ, (transcriptCopies (P := lvl j hist) τ : ℝ) ≤ C j) →
      ∀ τ : (costedIterLevels J lvl).Transcript,
        (transcriptCopies τ : ℝ) ≤ ∑ j : Fin J, C j
  | 0, _, _, _, ⟨⟩ => by change ((0 : ℕ) : ℝ) ≤ _; simp
  | J + 1, lvl, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      have hbind := costedBind_transcriptCopies (costedIterLevels J (fun j => lvl j.castSucc))
        (fun hist => costedMap (Fin.snoc (α := fun _ => Out) hist) 0 0 (lvl (Fin.last J) hist)) τ
      change ((transcriptCopies (P := costedBind _ _) τ : ℕ) : ℝ) ≤ _
      rw [hbind, Nat.cast_add]
      exact add_le_add
        (costedIterLevels_copies_real_le J (fun j => lvl j.castSucc) (fun j => C j.castSucc)
          (fun j => hC j.castSucc) _)
        (costedMap_transcriptCopies_real_le _ 0 0 (lvl (Fin.last J) _) (hC (Fin.last J) _) _)

lemma costedIterLevels_gates_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
      (C : Fin J → ℕ),
      (∀ j hist τ, (lvl j hist).transcriptGates τ ≤ C j) →
      ∀ τ : (costedIterLevels J lvl).Transcript, transcriptGates τ ≤ ∑ j : Fin J, C j
  | 0, _, _, _, ⟨⟩ => le_rfl
  | J + 1, lvl, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptGates_le _ _
        (costedIterLevels_gates_le J (fun j => lvl j.castSucc) (fun j => C j.castSucc) (fun j => hC j.castSucc))
        (fun hist τ' => costedMap_transcriptGates_le _ 0 0 _ (hC (Fin.last J) hist) τ') τ

lemma costedIterLevels_oracles_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
      (C : Fin J → ℕ),
      (∀ j hist τ, (lvl j hist).transcriptOracleCalls τ ≤ C j) →
      ∀ τ : (costedIterLevels J lvl).Transcript, transcriptOracleCalls τ ≤ ∑ j : Fin J, C j
  | 0, _, _, _, ⟨⟩ => le_rfl
  | J + 1, lvl, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptOracleCalls_le _ _
        (costedIterLevels_oracles_le J (fun j => lvl j.castSucc) (fun j => C j.castSucc) (fun j => hC j.castSucc))
        (fun hist τ' => costedMap_transcriptOracleCalls_le _ 0 0 _ (hC (Fin.last J) hist) τ') τ

lemma costedIterLevels_bitOps_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
      (C : Fin J → ℕ),
      (∀ j hist τ, (lvl j hist).transcriptBitOps τ ≤ C j) →
      ∀ τ : (costedIterLevels J lvl).Transcript, transcriptBitOps τ ≤ ∑ j : Fin J, C j
  | 0, _, _, _, ⟨⟩ => le_rfl
  | J + 1, lvl, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptBitOps_le _ _
        (costedIterLevels_bitOps_le J (fun j => lvl j.castSucc) (fun j => C j.castSucc) (fun j => hC j.castSucc))
        (fun hist τ' => (costedMap_transcriptBitOps_le _ 0 0 _ (hC (Fin.last J) hist) τ').trans (by omega)) τ

lemma costedIterLevels_work_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
      (C : Fin J → ℕ),
      (∀ j hist τ, (lvl j hist).transcriptWork τ ≤ C j) →
      ∀ τ : (costedIterLevels J lvl).Transcript, transcriptWork τ ≤ ∑ j : Fin J, C j
  | 0, _, _, _, ⟨⟩ => le_rfl
  | J + 1, lvl, C, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptWork_le _ _
        (costedIterLevels_work_le J (fun j => lvl j.castSucc) (fun j => C j.castSucc) (fun j => hC j.castSucc))
        (fun hist τ' => (costedMap_transcriptWork_le _ 0 0 _ (hC (Fin.last J) hist) τ').trans (by omega)) τ

lemma costedIterLevels_peakQubits_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B) (Q : ℕ),
      (∀ j hist τ, (lvl j hist).transcriptPeakQubits τ ≤ Q) →
      ∀ τ : (costedIterLevels J lvl).Transcript, transcriptPeakQubits τ ≤ Q
  | 0, _, _, _, ⟨⟩ => Nat.zero_le _
  | J + 1, lvl, Q, hQ, τ => by
      have h := costedBind_transcriptPeakQubits_le _ _
        (costedIterLevels_peakQubits_le J (fun j => lvl j.castSucc) Q (fun j => hQ j.castSucc))
        (fun hist τ' => (costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ (Fin.last J) hist) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

/-- Coordinatewise median amplification of `2 k_med + 1` i.i.d. repetitions of a single-pass
    compiled peeling protocol `P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B`. -/
def costedMedianAmp {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B)
    (postBitOps : ℕ) : CostedBatchProtocol d (Fin M → ℝ) B :=
  costedMap (fun runs i => realMedian (fun r => peelingMidAt J (runs r) i)) postBitOps 0
    (costedRepeat (2 * k_med + 1) P_one)

lemma costedMedianAmp_probEvent_transcriptLaw {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    (ρ : MState d) (E : (Fin M → ℝ) → Prop) [DecidablePred E] :
    probEvent ((costedMedianAmp k_med P_one postBitOps).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (transcriptOut τ)) =
    probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => P_one.protocolLaw ρ))
      (fun runs => E (fun i => realMedian (fun r => peelingMidAt J (runs r) i))) := by
  have h1 : (costedMedianAmp k_med P_one postBitOps).toProtocol =
      batchMap (fun runs i => realMedian (fun r => peelingMidAt J (runs r) i))
        (batchRepeat (2 * k_med + 1) P_one.toProtocol) := by
    unfold costedMedianAmp
    rw [toProtocol_costedMap, toProtocol_costedRepeat]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw (costedMedianAmp k_med P_one postBitOps).toProtocol
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) = _
  rw [h1, batchMap_probEvent_out, probEvent_eq_expect, probEvent_eq_expect]
  rw [probExpect_transcript_eq_output (P := batchRepeat (2 * k_med + 1) P_one.toProtocol)
    (f := fun runs => if E (fun i => realMedian (fun r => peelingMidAt J (runs r) i)) then (1 : ℝ) else 0)]
  unfold batchRepeat
  rw [batchSeq_outputLaw]
  rfl

lemma costedMedianAmp_copies_real_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℝ} (hC : ∀ τ : P_one.Transcript, (transcriptCopies τ : ℝ) ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    (transcriptCopies τ : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C :=
  costedMap_transcriptCopies_real_le _ postBitOps 0 (costedRepeat (2 * k_med + 1) P_one)
    (costedRepeat_transcriptCopies_real_le (2 * k_med + 1) P_one hC) τ

lemma costedMedianAmp_gates_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℕ} (hC : ∀ τ : P_one.Transcript, transcriptGates τ ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    transcriptGates τ ≤ (2 * k_med + 1) * C :=
  costedMap_transcriptGates_le _ postBitOps 0 _ (costedRepeat_transcriptGates_le (2 * k_med + 1) P_one hC) τ

lemma costedMedianAmp_oracles_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℕ} (hC : ∀ τ : P_one.Transcript, transcriptOracleCalls τ ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    transcriptOracleCalls τ ≤ (2 * k_med + 1) * C :=
  costedMap_transcriptOracleCalls_le _ postBitOps 0 _ (costedRepeat_transcriptOracleCalls_le (2 * k_med + 1) P_one hC) τ

lemma costedMedianAmp_bitOps_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℕ} (hC : ∀ τ : P_one.Transcript, transcriptBitOps τ ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    transcriptBitOps τ ≤ (2 * k_med + 1) * C + postBitOps :=
  costedMap_transcriptBitOps_le _ postBitOps 0 _ (costedRepeat_transcriptBitOps_le (2 * k_med + 1) P_one hC) τ

lemma costedMedianAmp_work_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℕ} (hC : ∀ τ : P_one.Transcript, transcriptWork τ ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    transcriptWork τ ≤ (2 * k_med + 1) * C + postBitOps :=
  costedMap_transcriptWork_le _ postBitOps 0 _ (costedRepeat_transcriptWork_le (2 * k_med + 1) P_one hC) τ

lemma costedMedianAmp_peakQubits_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {Q : ℕ} (hQ : ∀ τ : P_one.Transcript, transcriptPeakQubits τ ≤ Q)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    transcriptPeakQubits τ ≤ Q :=
  (costedMap_transcriptPeakQubits_le _ postBitOps 0 _
    (costedRepeat_transcriptPeakQubits_le (2 * k_med + 1) P_one hQ) τ).trans (max_le le_rfl (Nat.zero_le _))

/-! ### Aborted-Prefix Scheffé TV Bound & Generic Compiled `StateIndepFeedbackSpec` -/

lemma tvDist_eq_sum_max_sub {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q = ∑ x : α, max ((q x : ℝ) - (p x : ℝ)) 0 := by
  classical
  rw [tvDist_comm, tvDist_eq_pos_part q p, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (p x : ℝ) ≤ (q x : ℝ)
  · simp [h]
  · push Not at h; simp [h.not_ge, max_eq_right (sub_nonpos.mpr h.le)]

/-- **Aborted-Prefix Scheffé Hybrid TV Bound:**
    If dependent prefix kernels `K_comp t h` and `K_id t h` agree within TV `≤ ε t` on all
    prefixes `h` satisfying a prefix-monotone good predicate `Good t h` (i.e., `Good (t + 1) (h, y) → Good t h`),
    then regardless of how `K_comp` behaves after `Good` fails (e.g., immediately aborting with 0 copies/gates!),
    the full `T`-step dependent-path TV distance obeys
    `tvDist (depPathLaw K_comp T) (depPathLaw K_id T) ≤ probEvent (depPathLaw K_id T) (¬ Good T) + ∑_{t < T} ε t`. -/
theorem tvDist_depPathLaw_abort_le {α : ℕ → Type} [∀ t, Fintype (α t)]
    (K_comp K_id : (t : ℕ) → WUP.FeedbackInfo.DepPrefix α t → ProbDistribution (α t))
    (Good : (t : ℕ) → WUP.FeedbackInfo.DepPrefix α t → Prop) [∀ t, DecidablePred (Good t)]
    (hGood_mono : ∀ t h y, Good (t + 1) (h, y) → Good t h)
    (ε : ℕ → ℝ) (hε_nn : ∀ t, 0 ≤ ε t) (T : ℕ)
    (hstep : ∀ t < T, ∀ h, Good t h → tvDist (K_comp t h) (K_id t h) ≤ ε t) :
    tvDist (WUP.FeedbackInfo.depPathLaw K_comp T) (WUP.FeedbackInfo.depPathLaw K_id T) ≤
      probEvent (WUP.FeedbackInfo.depPathLaw K_id T) (fun h => ¬ Good T h) +
        ∑ t ∈ Finset.range T, ε t := by
  have hgood_ind : ∀ t ≤ T,
      ∑ h ∈ Finset.univ.filter (Good t),
        max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
             (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 ≤
      ∑ k ∈ Finset.range t, ε k := by
    intro t; induction t with
    | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty]
        refine Finset.sum_nonpos fun h _ => ?_
        have heq : (WUP.FeedbackInfo.depPathLaw K_id 0 h : ℝ) = (WUP.FeedbackInfo.depPathLaw K_comp 0 h : ℝ) := rfl
        rw [heq, sub_self, max_self]
    | succ t ih =>
        intro htT
        have htlt : t < T := Nat.lt_of_succ_le htT
        rw [Finset.sum_range_succ]
        have hsub : ∑ p ∈ Finset.univ.filter (Good (t + 1)),
              max ((WUP.FeedbackInfo.depPathLaw K_id (t + 1) p : ℝ) -
                   (WUP.FeedbackInfo.depPathLaw K_comp (t + 1) p : ℝ)) 0 ≤
            ∑ h ∈ Finset.univ.filter (Good t), ∑ y : α t,
              max ((WUP.FeedbackInfo.depPathLaw K_id (t + 1) (h, y) : ℝ) -
                   (WUP.FeedbackInfo.depPathLaw K_comp (t + 1) (h, y) : ℝ)) 0 := by
          rw [← Finset.sum_product']
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨h, y⟩ hp => ?_) (fun _ _ _ => le_max_right _ _)
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h,
            hGood_mono t h y (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ y⟩
        refine hsub.trans ?_
        have hinner : ∀ h ∈ Finset.univ.filter (Good t),
            ∑ y : α t, max ((WUP.FeedbackInfo.depPathLaw K_id (t + 1) (h, y) : ℝ) -
                            (WUP.FeedbackInfo.depPathLaw K_comp (t + 1) (h, y) : ℝ)) 0 ≤
            max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                 (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 +
              (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * ε t := by
          intro h hh
          have hGh : Good t h := (Finset.mem_filter.mp hh).2
          have hcomp_nn : 0 ≤ (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) := prob_nonneg _ h
          have hpt : ∀ y : α t,
              max ((WUP.FeedbackInfo.depPathLaw K_id (t + 1) (h, y) : ℝ) -
                   (WUP.FeedbackInfo.depPathLaw K_comp (t + 1) (h, y) : ℝ)) 0 ≤
              max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                   (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 * (K_id t h y : ℝ) +
              (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) *
                max ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) 0 := fun y => by
            change max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) * (K_id t h y : ℝ) -
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * (K_comp t h y : ℝ)) 0 ≤ _
            have hK_nn : 0 ≤ (K_id t h y : ℝ) := prob_nonneg _ y
            have h1 : (WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) - (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) ≤
                max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) - (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 :=
              le_max_left _ _
            have h2 : (K_id t h y : ℝ) - (K_comp t h y : ℝ) ≤ max ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) 0 :=
              le_max_left _ _
            have hrhs_nn : 0 ≤ max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                  (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 * (K_id t h y : ℝ) +
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) *
                  max ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) 0 :=
              add_nonneg (mul_nonneg (le_max_right _ _) hK_nn) (mul_nonneg hcomp_nn (le_max_right _ _))
            refine max_le ?_ hrhs_nn
            have hsplit : (WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) * (K_id t h y : ℝ) -
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * (K_comp t h y : ℝ) =
                ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) - (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) * (K_id t h y : ℝ) +
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) := by ring
            rw [hsplit]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 hK_nn) (mul_le_mul_of_nonneg_left h2 hcomp_nn)
          calc ∑ y : α t, _
              ≤ ∑ y : α t, (max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                    (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 * (K_id t h y : ℝ) +
                  (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) *
                    max ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) 0) :=
                Finset.sum_le_sum fun y _ => hpt y
            _ = max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                    (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 * (∑ y : α t, (K_id t h y : ℝ)) +
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) *
                  (∑ y : α t, max ((K_id t h y : ℝ) - (K_comp t h y : ℝ)) 0) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                    (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 +
                (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * tvDist (K_comp t h) (K_id t h) := by
                rw [(K_id t h).normalized, mul_one, ← tvDist_eq_sum_max_sub]
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hstep t htlt h hGh) hcomp_nn)
        calc ∑ h ∈ Finset.univ.filter (Good t), ∑ y : α t, _
            ≤ ∑ h ∈ Finset.univ.filter (Good t),
                (max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                      (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0 +
                  (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ) * ε t) :=
              Finset.sum_le_sum hinner
          _ = (∑ h ∈ Finset.univ.filter (Good t),
                max ((WUP.FeedbackInfo.depPathLaw K_id t h : ℝ) -
                     (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) 0) +
              (∑ h ∈ Finset.univ.filter (Good t), (WUP.FeedbackInfo.depPathLaw K_comp t h : ℝ)) * ε t := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ (∑ k ∈ Finset.range t, ε k) + 1 * ε t :=
              add_le_add (ih htlt.le) (mul_le_mul_of_nonneg_right (probEvent_le_one _ (Good t)) (hε_nn t))
          _ = (∑ k ∈ Finset.range t, ε k) + ε t := by rw [one_mul]
  rw [tvDist_eq_sum_max_sub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (Good T), add_comm]
  refine add_le_add ?_ (hgood_ind T le_rfl)
  unfold probEvent
  refine Finset.sum_le_sum fun h _ => ?_
  have hcomp_nn : 0 ≤ (WUP.FeedbackInfo.depPathLaw K_comp T h : ℝ) := prob_nonneg _ h
  have hid_nn : 0 ≤ (WUP.FeedbackInfo.depPathLaw K_id T h : ℝ) := prob_nonneg _ h
  exact max_le (by linarith) hid_nn

/-- Generic finite-precision prefix compiler for ANY `StateIndepFeedbackSpec`, parameterized by a
    prefix-monotone abort flag `aborted` (halting a step with 0 copies/gates once triggered) and
    compiled 1-copy shot protocols `compShot`. -/
def compiledFeedbackPrefixCosted {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1) :
    (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
    CostedBatchProtocol d (WUP.FeedbackInfo.DepPrefix S.StepOut t) 1
  | 0, _ => .halt PUnit.unit 0 0
  | t + 1, ht =>
      costedBind (compiledFeedbackPrefixCosted S aborted defaultShot compShot t (Nat.le_of_succ_le ht)) fun h =>
        if aborted t (Nat.le_of_succ_le ht) h then
          .halt (h, fun _ => defaultShot ⟨t, ht⟩) 0 0
        else
          costedMap (fun out => (h, out)) 0 0
            (costedRepeat (S.B_nat t) (compShot ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h)))

/-- Full compiled `CostedBatchProtocol` for ANY `StateIndepFeedbackSpec`, matching `S.estProto u_star`. -/
def compiledFeedbackEstCosted {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (postBitOps : ℕ) : CostedBatchProtocol d (Fin M → ℝ) 1 :=
  costedMap (S.hHat u_star) postBitOps 0
    (compiledFeedbackPrefixCosted S aborted defaultShot compShot (g * WUP.InfoGain.rotStep r γ + 1) le_rfl)

lemma compiledFeedbackPrefixCosted_protocolLaw {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (ω : MState d) :
    let K_comp : (t : ℕ) → WUP.FeedbackInfo.DepPrefix S.StepOut t → ProbDistribution (S.StepOut t) := fun t h =>
      if ht : t < g * WUP.InfoGain.rotStep r γ + 1 then
        if aborted t (Nat.le_of_lt ht) h then
          ProbDistribution.constant (fun _ => defaultShot ⟨t, ht⟩)
        else
          probProdPi (fun _ : Fin (S.B_nat t) => (compShot ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_lt ht) h)).protocolLaw ω)
      else
        ProbDistribution.constant (fun _ q => (false, ⟨0, S.hM_shot t q⟩))
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1),
      (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).protocolLaw ω =
        WUP.FeedbackInfo.depPathLaw K_comp t := by
  intro K_comp t
  induction t with
  | zero =>
      intro _
      ext ⟨⟩
      change (probMap (fun _ : PUnit => PUnit.unit) (ProbDistribution.constant PUnit.unit) PUnit.unit : ℝ) =
        (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ)
      rw [probMap_apply]; simp [ProbDistribution.constant]
  | succ t ih =>
      intro ht
      have h1 : (compiledFeedbackPrefixCosted S aborted defaultShot compShot (t + 1) ht).protocolLaw ω =
          probBind ((compiledFeedbackPrefixCosted S aborted defaultShot compShot t (Nat.le_of_succ_le ht)).protocolLaw ω)
            (fun h => K_comp t h) := by
        let P := compiledFeedbackPrefixCosted S aborted defaultShot compShot t (Nat.le_of_succ_le ht)
        let Q : WUP.FeedbackInfo.DepPrefix S.StepOut t → CostedBatchProtocol d (S.StepOut t) 1 := fun h =>
          if aborted t (Nat.le_of_succ_le ht) h then
            .halt (fun _ => defaultShot ⟨t, ht⟩) 0 0
          else
            costedRepeat (S.B_nat t) (compShot ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h))
        have hstep_eq : (compiledFeedbackPrefixCosted S aborted defaultShot compShot (t + 1) ht).toProtocol =
            protoBind P.toProtocol (fun h => protoMapOut (fun out => (h, out)) (Q h).toProtocol) := by
          change (costedBind P _).toProtocol = _
          rw [toProtocol_costedBind, batchBind_eq_protoBind]
          congr 1; funext h
          by_cases hab : aborted t (Nat.le_of_succ_le ht) h = true
          · simp only [Q, hab, ↓reduceIte]; rfl
          · simp only [Q, hab, Bool.false_eq_true, ↓reduceIte]
            exact (toProtocol_costedMap (fun out : S.StepOut t => (h, out)) 0 0 _).trans
              (batchMap_eq_protoMapOut _ _)
        let _ : DecidableEq (WUP.FeedbackInfo.DepPrefix S.StepOut t × S.StepOut t) :=
          WUP.FeedbackInfo.instDecidableEqDepPrefix S.StepOut (t + 1)
        have hpair : AdaptiveBatchProtocol.outputLaw
              (protoBind P.toProtocol (fun h => protoMapOut (fun out => (h, out)) (Q h).toProtocol))
              (AdaptiveBatchProtocol.iidSupply ω) =
            probBind (P.protocolLaw ω) (fun h => (Q h).protocolLaw ω) := by
          ext ⟨h, out⟩
          have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
              (μ a : ℝ) = probExpect μ (fun z => if z = a then (1 : ℝ) else 0) := fun μ a => by
            unfold probExpect; rw [Finset.sum_eq_single a]; · simp
            · intro z _ hz; simp [hz]
            · simp
          rw [outputLaw_protoBind, hpt, probExpect_map, probExpect_bind, probBind_apply]
          unfold probExpect
          rw [Finset.sum_eq_single h]
          · dsimp only; congr 1
            change probExpect (AdaptiveBatchProtocol.outputLaw (protoMapOut (fun out' => (h, out')) (Q h).toProtocol)
                (AdaptiveBatchProtocol.iidSupply ω)) (fun x => if x = (h, out) then (1 : ℝ) else 0) = _
            rw [outputLaw_protoMapOut, probExpect_map, hpt]
            unfold probExpect
            refine Finset.sum_congr rfl fun out' _ => by
              simp only [Prod.mk.injEq, true_and]; rfl
          · intro h' _ hh'
            dsimp only
            change (P.protocolLaw ω h' : ℝ) *
              probExpect (AdaptiveBatchProtocol.outputLaw (protoMapOut (fun out' => (h', out')) (Q h').toProtocol)
                (AdaptiveBatchProtocol.iidSupply ω)) (fun x => if x = (h, out) then (1 : ℝ) else 0) = 0
            rw [outputLaw_protoMapOut, probExpect_map]
            have hz : probExpect ((Q h').toProtocol.outputLaw (AdaptiveBatchProtocol.iidSupply ω))
                (fun out' => if (h', out') = (h, out) then (1 : ℝ) else 0) = 0 := by
              unfold probExpect; refine Finset.sum_eq_zero fun out' _ => by simp [hh']
            rw [hz, mul_zero]
          · simp
        have hQ_eq : ∀ h, (Q h).protocolLaw ω = K_comp t h := fun h => by
          have hlt : t < g * WUP.InfoGain.rotStep r γ + 1 := ht
          dsimp only [K_comp, Q]
          simp only [hlt, ↓reduceDIte]
          by_cases hab : aborted t (Nat.le_of_succ_le ht) h = true
          · simp only [hab, ↓reduceIte]
            ext out'
            change (probMap (fun _ : PUnit => (fun _ => defaultShot ⟨t, ht⟩))
              (ProbDistribution.constant PUnit.unit) out' : ℝ) = _
            rw [probMap_apply]; by_cases ho : (fun _ => defaultShot ⟨t, ht⟩) = out'
            · subst ho; simp [ProbDistribution.constant]
            · simp [ho, ProbDistribution.constant]
          · simp only [hab, Bool.false_eq_true, ↓reduceIte]
            change AdaptiveBatchProtocol.outputLaw (costedRepeat (S.B_nat t) _).toProtocol
                (AdaptiveBatchProtocol.iidSupply ω) = _
            rw [toProtocol_costedRepeat]
            exact batchSeq_outputLaw (S.B_nat t) _ (AdaptiveBatchProtocol.iidSupply ω)
        have hstep_law :
            AdaptiveBatchProtocol.outputLaw
              (compiledFeedbackPrefixCosted S aborted defaultShot compShot (t + 1) ht).toProtocol
              (AdaptiveBatchProtocol.iidSupply ω) =
            probBind (P.protocolLaw ω) (fun h => K_comp t h) := by
          have hstep_eq' :
              (compiledFeedbackPrefixCosted S aborted defaultShot compShot (t + 1) ht).toProtocol =
                protoBind P.toProtocol (fun h => protoMapOut (fun out => (h, out)) (Q h).toProtocol) :=
            hstep_eq
          have hL :
              AdaptiveBatchProtocol.outputLaw
                (compiledFeedbackPrefixCosted S aborted defaultShot compShot (t + 1) ht).toProtocol
                (AdaptiveBatchProtocol.iidSupply ω) =
              AdaptiveBatchProtocol.outputLaw
                (protoBind P.toProtocol (fun h => protoMapOut (fun out => (h, out)) (Q h).toProtocol))
                (AdaptiveBatchProtocol.iidSupply ω) :=
            congrArg (fun P' : AdaptiveBatchProtocol d (WUP.FeedbackInfo.DepPrefix S.StepOut t × S.StepOut t) 1 =>
              AdaptiveBatchProtocol.outputLaw P' (AdaptiveBatchProtocol.iidSupply ω)) hstep_eq'
          refine hL.trans (hpair.trans ?_)
          congr 1; funext h; exact hQ_eq h
        exact hstep_law
      rw [h1, ih (Nat.le_of_succ_le ht)]; rfl

open Classical in
theorem compiledFeedbackPrefixCosted_tvLe {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (hab_mono : ∀ (t : ℕ) (ht : t + 1 ≤ g * WUP.InfoGain.rotStep r γ + 1) h y,
      aborted t (Nat.le_of_succ_le ht) h = true → aborted (t + 1) ht (h, y) = true)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (ξ_shot : Fin (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
    (hξ_nn : ∀ k, 0 ≤ ξ_shot k)
    (hshot_tv : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut k.val) (ω : MState d),
      aborted k.val (Nat.le_of_lt k.isLt) h = false →
      tvDist ((compShot k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω)
        ((S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω) ≤ ξ_shot k)
    (ω : MState d) :
    let T := g * WUP.InfoGain.rotStep r γ
    tvDist ((compiledFeedbackPrefixCosted S aborted defaultShot compShot (T + 1) le_rfl).protocolLaw ω)
      (S.recordProto.protocolLaw ω) ≤
      probEvent (S.toFeedbackProtocol ω).stepLaw (fun rec => aborted (T + 1) le_rfl rec = true) +
        ∑ k : Fin (T + 1), (S.B_nat k.val : ℝ) * ξ_shot k := by
  intro T
  rw [compiledFeedbackPrefixCosted_protocolLaw S aborted defaultShot compShot ω (T + 1) le_rfl,
    S.protocolLaw_recordProto ω]
  let Good : (t : ℕ) → WUP.FeedbackInfo.DepPrefix S.StepOut t → Prop := fun t h =>
    if ht : t ≤ T + 1 then aborted t ht h = false else False
  let ε_nat : ℕ → ℝ := fun t => if ht : t < T + 1 then (S.B_nat t : ℝ) * ξ_shot ⟨t, ht⟩ else 0
  have hmain := tvDist_depPathLaw_abort_le
    (K_comp := fun t h =>
      if ht : t < T + 1 then
        if aborted t (Nat.le_of_lt ht) h then
          ProbDistribution.constant (fun _ => defaultShot ⟨t, ht⟩)
        else
          probProdPi (fun _ : Fin (S.B_nat t) => (compShot ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_lt ht) h)).protocolLaw ω)
      else ProbDistribution.constant (fun _ q => (false, ⟨0, S.hM_shot t q⟩)))
    (K_id := (S.toFeedbackProtocol ω).stepKernel)
    Good
    (fun t h y hG => by
      dsimp only [Good] at hG ⊢
      by_cases ht1 : t + 1 ≤ T + 1
      · simp only [ht1, ↓reduceDIte] at hG
        have ht0 : t ≤ T + 1 := Nat.le_of_succ_le ht1
        simp only [ht0, ↓reduceDIte]
        cases hab : aborted t ht0 h
        · rfl
        · exfalso; have := hab_mono t ht1 h y hab; rw [this] at hG; exact Bool.noConfusion hG
      · simp only [ht1, ↓reduceDIte] at hG)
    ε_nat
    (fun t => by
      dsimp only [ε_nat]
      by_cases ht : t < T + 1
      · simp only [ht, ↓reduceDIte]; exact mul_nonneg (Nat.cast_nonneg _) (hξ_nn ⟨t, ht⟩)
      · simp only [ht, ↓reduceDIte]; exact le_rfl)
    (T + 1)
    (fun t ht h hG => by
      have hle : t ≤ T + 1 := Nat.le_of_lt ht
      dsimp only [Good] at hG
      simp only [hle, ↓reduceDIte] at hG
      simp only [ht, ↓reduceDIte, hG, Bool.false_eq_true, ↓reduceIte, ε_nat]
      have hid_k : (S.toFeedbackProtocol ω).stepKernel t h =
          probProdPi (fun _ : Fin (S.B_nat t) =>
            (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix hle h)).protocolLaw ω) := by
        unfold WUP.FeedbackInfo.FeedbackProtocol.stepKernel
        have ht' : t < g * WUP.InfoGain.rotStep r γ + 1 := ht
        simp only [ht', ↓reduceDIte]
        congr 1; funext _
        exact (S.protocolLaw_oneShotProto ⟨t, ht'⟩ (S.yPastOfPrefix hle h) ω).symm
      rw [hid_k]
      exact (tvDist_probProdPi_fin_le _ _).trans
        ((Finset.sum_le_sum fun _ _ => hshot_tv ⟨t, ht⟩ h ω hG).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])))
  refine hmain.trans_eq ?_
  congr 1
  · rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    refine Finset.sum_congr rfl fun rec _ => ?_
    congr 1
    dsimp only [Good]
    simp only [le_rfl, ↓reduceDIte]
    cases aborted (T + 1) le_rfl rec <;> simp
  · rw [← Fin.sum_univ_eq_sum_range ε_nat]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ε_nat]; rw [dite_eq_left k.isLt]

open Classical in
theorem compiledFeedbackEstCosted_map_tvLe {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (hab_mono : ∀ (t : ℕ) (ht : t + 1 ≤ g * WUP.InfoGain.rotStep r γ + 1) h y,
      aborted t (Nat.le_of_succ_le ht) h = true → aborted (t + 1) ht (h, y) = true)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (postBitOps : ℕ) (f : (Fin M → ℝ) → Out) (fBitOps : ℕ)
    (ξ_shot : Fin (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
    (hξ_nn : ∀ k, 0 ≤ ξ_shot k)
    (hshot_tv : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
      (h : WUP.FeedbackInfo.DepPrefix S.StepOut k.val) (ω : MState d),
      aborted k.val (Nat.le_of_lt k.isLt) h = false →
      tvDist ((compShot k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω)
        ((S.oneShotProto k (S.yPastOfPrefix (Nat.le_of_lt k.isLt) h)).protocolLaw ω) ≤ ξ_shot k)
    (ω : MState d) :
    let T := g * WUP.InfoGain.rotStep r γ
    tvDist ((costedMap f fBitOps 0 (compiledFeedbackEstCosted S u_star aborted defaultShot compShot postBitOps)).protocolLaw ω)
      ((protoMapOut f (S.estProto u_star)).protocolLaw ω) ≤
      probEvent (S.toFeedbackProtocol ω).stepLaw (fun rec => aborted (T + 1) le_rfl rec = true) +
        ∑ k : Fin (T + 1), (S.B_nat k.val : ℝ) * ξ_shot k := by
  classical
  intro T
  have hcomp_eq : (costedMap f fBitOps 0 (compiledFeedbackEstCosted S u_star aborted defaultShot compShot postBitOps)).protocolLaw ω =
      probMap (f ∘ S.hHat u_star)
        ((compiledFeedbackPrefixCosted S aborted defaultShot compShot (T + 1) le_rfl).protocolLaw ω) := by
    have h1 : (costedMap f fBitOps 0 (compiledFeedbackEstCosted S u_star aborted defaultShot compShot postBitOps)).toProtocol =
        protoMapOut (f ∘ S.hHat u_star)
          (compiledFeedbackPrefixCosted S aborted defaultShot compShot (T + 1) le_rfl).toProtocol := by
      unfold compiledFeedbackEstCosted
      rw [toProtocol_costedMap, toProtocol_costedMap, batchMap_eq_protoMapOut, batchMap_eq_protoMapOut]
      have hcomp_map : ∀ {α β γ' : Type} (g₁ : α → β) (g₂ : β → γ') (P : AdaptiveBatchProtocol d α 1),
          protoMapOut g₂ (protoMapOut g₁ P) = protoMapOut (g₂ ∘ g₁) P := by
        intro α β γ' g₁ g₂ P; induction P with
        | halt _ => rfl
        | step _ _ _ _ _ _ ih =>
            change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoMapOut g₂ (protoMapOut g₁ _)) = _
            congr 1; funext y; exact ih y
      exact hcomp_map (S.hHat u_star) f _
    change AdaptiveBatchProtocol.outputLaw _ (AdaptiveBatchProtocol.iidSupply ω) = _
    rw [h1, outputLaw_protoMapOut]; rfl
  have hid_eq : (protoMapOut f (S.estProto u_star)).protocolLaw ω =
      probMap (f ∘ S.hHat u_star) (S.recordProto.protocolLaw ω) := by
    have hcomp_map : ∀ {α β γ' : Type} (g₁ : α → β) (g₂ : β → γ') (P : AdaptiveBatchProtocol d α 1),
        protoMapOut g₂ (protoMapOut g₁ P) = protoMapOut (g₂ ∘ g₁) P := by
      intro α β γ' g₁ g₂ P; induction P with
      | halt _ => rfl
      | step _ _ _ _ _ _ ih =>
          change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => protoMapOut g₂ (protoMapOut g₁ _)) = _
          congr 1; funext y; exact ih y
    unfold StateIndepFeedbackSpec.estProto AdaptiveBatchProtocol.protocolLaw
    rw [hcomp_map, outputLaw_protoMapOut]
  rw [hcomp_eq, hid_eq]
  exact (tvDist_pushforward_le (f ∘ S.hHat u_star) _ _).trans
    (compiledFeedbackPrefixCosted_tvLe S aborted hab_mono defaultShot compShot ξ_shot hξ_nn hshot_tv ω)

lemma compiledFeedbackPrefixCosted_copies_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (h1 : ∀ k yp τ, (compShot k yp).transcriptCopies τ ≤ 1) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptCopies τ ≤ ∑ k ∈ Finset.range t, S.B_nat k
  | 0, _, ⟨⟩ => le_rfl
  | t + 1, ht, τ => by
      rw [Finset.sum_range_succ]
      refine costedBind_transcriptCopies_le _ _
        (compiledFeedbackPrefixCosted_copies_le S aborted defaultShot compShot h1 t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact (costedMap_transcriptCopies_le _ 0 0 _
          (costedRepeat_transcriptCopies_le (S.B_nat t) _ (h1 ⟨t, ht⟩ _)) τ').trans (by simp)
      · intro ⟨⟩; exact Nat.zero_le _

lemma compiledFeedbackEstCosted_copies_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (postBitOps : ℕ) (h1 : ∀ k yp τ, (compShot k yp).transcriptCopies τ ≤ 1)
    (τ : (compiledFeedbackEstCosted S u_star aborted defaultShot compShot postBitOps).Transcript) :
    transcriptCopies τ ≤ (g + 1) * WUP.InfoGain.rotStep r γ * B := by
  have hle := costedMap_transcriptCopies_le (S.hHat u_star) postBitOps 0 _
    (compiledFeedbackPrefixCosted_copies_le S aborted defaultShot compShot h1 _ le_rfl) τ
  refine hle.trans_eq ?_
  rw [Finset.sum_range_succ']
  have h0 : S.B_nat 0 = WUP.InfoGain.rotStep r γ * B := by simp [StateIndepFeedbackSpec.B_nat]
  have hpos : ∀ k, S.B_nat (k + 1) = B := fun k => by simp [StateIndepFeedbackSpec.B_nat]
  simp_rw [h0, hpos, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

lemma compiledFeedbackPrefixCosted_gates_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (G_shot : ℕ → ℕ)
    (hG : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) yp τ, (compShot k yp).transcriptGates τ ≤ G_shot k.val) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptGates τ ≤ ∑ k ∈ Finset.range t, S.B_nat k * G_shot k
  | 0, _, ⟨⟩ => le_rfl
  | t + 1, ht, τ => by
      rw [Finset.sum_range_succ]
      refine costedBind_transcriptGates_le _ _
        (compiledFeedbackPrefixCosted_gates_le S aborted defaultShot compShot G_shot hG t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact costedMap_transcriptGates_le _ 0 0 _
          (costedRepeat_transcriptGates_le (S.B_nat t) _ (hG ⟨t, ht⟩ _)) τ'
      · intro ⟨⟩; exact Nat.zero_le _

lemma compiledFeedbackPrefixCosted_oracles_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (O_shot : ℕ → ℕ)
    (hO : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) yp τ, (compShot k yp).transcriptOracleCalls τ ≤ O_shot k.val) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptOracleCalls τ ≤ ∑ k ∈ Finset.range t, S.B_nat k * O_shot k
  | 0, _, ⟨⟩ => le_rfl
  | t + 1, ht, τ => by
      rw [Finset.sum_range_succ]
      refine costedBind_transcriptOracleCalls_le _ _
        (compiledFeedbackPrefixCosted_oracles_le S aborted defaultShot compShot O_shot hO t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact costedMap_transcriptOracleCalls_le _ 0 0 _
          (costedRepeat_transcriptOracleCalls_le (S.B_nat t) _ (hO ⟨t, ht⟩ _)) τ'
      · intro ⟨⟩; exact Nat.zero_le _

lemma compiledFeedbackPrefixCosted_bitOps_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (B_shot : ℕ → ℕ)
    (hB : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) yp τ, (compShot k yp).transcriptBitOps τ ≤ B_shot k.val) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptBitOps τ ≤ ∑ k ∈ Finset.range t, S.B_nat k * B_shot k
  | 0, _, ⟨⟩ => le_rfl
  | t + 1, ht, τ => by
      rw [Finset.sum_range_succ]
      refine costedBind_transcriptBitOps_le _ _
        (compiledFeedbackPrefixCosted_bitOps_le S aborted defaultShot compShot B_shot hB t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact (costedMap_transcriptBitOps_le _ 0 0 _
          (costedRepeat_transcriptBitOps_le (S.B_nat t) _ (hB ⟨t, ht⟩ _)) τ').trans (Nat.add_zero _).le
      · intro ⟨⟩; exact Nat.zero_le _

lemma compiledFeedbackPrefixCosted_work_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (W_shot : ℕ → ℕ)
    (hW : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) yp τ, (compShot k yp).transcriptWork τ ≤ W_shot k.val) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptWork τ ≤ ∑ k ∈ Finset.range t, S.B_nat k * W_shot k
  | 0, _, ⟨⟩ => le_rfl
  | t + 1, ht, τ => by
      rw [Finset.sum_range_succ]
      refine costedBind_transcriptWork_le _ _
        (compiledFeedbackPrefixCosted_work_le S aborted defaultShot compShot W_shot hW t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact (costedMap_transcriptWork_le _ 0 0 _
          (costedRepeat_transcriptWork_le (S.B_nat t) _ (hW ⟨t, ht⟩ _)) τ').trans (Nat.add_zero _).le
      · intro ⟨⟩; exact Nat.zero_le _

lemma compiledFeedbackPrefixCosted_peakQubits_le {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
    (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (Q : ℕ)
    (hQ : ∀ (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) yp τ, (compShot k yp).transcriptPeakQubits τ ≤ Q) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      transcriptPeakQubits τ ≤ Q
  | 0, _, ⟨⟩ => Nat.zero_le _
  | t + 1, ht, τ => by
      refine (costedBind_transcriptPeakQubits_le _ _
        (compiledFeedbackPrefixCosted_peakQubits_le S aborted defaultShot compShot Q hQ t (Nat.le_of_succ_le ht))
        (fun h => ?_) τ).trans (max_le le_rfl le_rfl)
      cases hab : aborted t (Nat.le_of_succ_le ht) h
      · intro τ'
        exact (costedMap_transcriptPeakQubits_le _ 0 0 _
          (costedRepeat_transcriptPeakQubits_le (S.B_nat t) _ (hQ ⟨t, ht⟩ _)) τ').trans
          (max_le le_rfl (Nat.zero_le _))
      · intro ⟨⟩; exact Nat.zero_le _

end CostedPeelingCombinators

end

end WUP.GeneralTomography
