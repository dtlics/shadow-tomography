/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.GatesCore:
Appendix G.0-G.1 (Adaptive record TV telescoping, Lemma G.1 gate synthesis, first-order Trotter)
and Appendix B.3 (Keep-pulse block encoding & clean simulation, dyadic stopping density,
linear-space run-length counter compression via lem_occupation).

Imported and re-exported by WUP.GeneralTomography.Core.
-/

import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.BlockEncoding

set_option linter.unusedVariables false
set_option maxHeartbeats 200000

open scoped BigOperators Matrix
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 1: Appendix G.0–G.1 (`app_pauli_gates.tex`)
    Adaptive record TV telescoping (`app:subsec-classical`), Gate synthesis (`lem:app-synthesis`),
    and First-order Trotter product-formula error bound (`D^2 / (2 R)`). -/

section AdaptiveRecordAndTrotter

/-- Total variation distance is invariant under reindexing by an equivalence. -/
lemma tvDist_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : ProbDistribution α) :
    tvDist (ProbDistribution.congr e p) (ProbDistribution.congr e q) = tvDist p q := by
  unfold tvDist
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun y => ?_
  rfl

/-- Data-processing inequality for total variation distance under any deterministic decision map:
    identical records yield identical decisions even at ties (`app_pauli_gates.tex` L8–9). -/
lemma tvDist_probMap_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : ProbDistribution α) :
    tvDist (probMap f p) (probMap f q) ≤ tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hfiber : ∀ y : β,
      |((probMap f p) y : ℝ) - ((probMap f q) y : ℝ)| ≤
        ∑ x ∈ Finset.univ.filter (fun x => f x = y), |(p x : ℝ) - (q x : ℝ)| := by
    intro y
    rw [probMap_apply, probMap_apply, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ y : β, |((probMap f p) y : ℝ) - ((probMap f q) y : ℝ)|
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |(p x : ℝ) - (q x : ℝ)| :=
        Finset.sum_le_sum fun y _ => hfiber y
    _ = ∑ x : α, |(p x : ℝ) - (q x : ℝ)| := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]

/-- Total variation distance contracts under pushing both inputs through the same transition kernel. -/
lemma tvDist_probBind_left {α β : Type*} [Fintype α] [Fintype β]
    (p q : ProbDistribution α) (K : α → ProbDistribution β) :
    tvDist (probBind p K) (probBind q K) ≤ tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : α,
      ∑ y : β, |((probBind p K) (x, y) : ℝ) - ((probBind q K) (x, y) : ℝ)| =
      |(p x : ℝ) - (q x : ℝ)| := by
    intro x
    have hpt : ∀ y : β,
        |((probBind p K) (x, y) : ℝ) - ((probBind q K) (x, y) : ℝ)| =
        |(p x : ℝ) - (q x : ℝ)| * (K x y : ℝ) := fun y => by
      rw [probBind_apply, probBind_apply, ← sub_mul, abs_mul,
        abs_of_nonneg (prob_nonneg (K x) y)]
    simp_rw [hpt, ← Finset.mul_sum, (K x).normalized, mul_one]
  simp_rw [hrow]
  exact le_rfl

/-- Exact total variation distance between two adaptive kernels evaluated on the SAME input law. -/
lemma tvDist_probBind_right {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K L : α → ProbDistribution β) :
    tvDist (probBind p K) (probBind p L) ≤
      probExpect p (fun x => tvDist (K x) (L x)) := by
  unfold tvDist probExpect
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine le_of_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpt : ∀ y : β,
      |((probBind p K) (x, y) : ℝ) - ((probBind p L) (x, y) : ℝ)| =
      (p x : ℝ) * |(K x y : ℝ) - (L x y : ℝ)| := fun y => by
    rw [probBind_apply, probBind_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (prob_nonneg p x)]
  simp_rw [hpt, ← Finset.mul_sum]
  ring

/-- Last-to-first single-step replacement bound on `probBind`: replace `K_real` with `K_ideal`
    on ideal inputs `q`, then replace the prefix distribution `p` with `q`. -/
lemma tvDist_probBind_last_to_first {α β : Type*} [Fintype α] [Fintype β]
    (p q : ProbDistribution α) (K_real K_ideal : α → ProbDistribution β) :
    tvDist (probBind p K_real) (probBind q K_ideal) ≤
      tvDist p q + probExpect q (fun x => tvDist (K_real x) (K_ideal x)) := by
  calc tvDist (probBind p K_real) (probBind q K_ideal)
      ≤ tvDist (probBind p K_real) (probBind q K_real) +
        tvDist (probBind q K_real) (probBind q K_ideal) := tvDist_triangle _ _ _
    _ ≤ tvDist p q + probExpect q (fun x => tvDist (K_real x) (K_ideal x)) :=
        add_le_add (tvDist_probBind_left p q K_real) (tvDist_probBind_right q K_real K_ideal)

/-- **Last-to-first adaptive replacement telescoping on `pathLaw` (`app:subsec-classical`,
    `app_pauli_gates.tex` L5–9):**
    For any `m`-step adaptive process, replacing each step from last to first while keeping
    all prior inputs on their ideal distribution bounds the full-record total variation by the
    sum of expected single-step TV errors evaluated on ideal prefixes. -/
theorem pathLaw_tvDist_telescope {α : Type*} [Fintype α] :
    ∀ (m : ℕ)
      (K_real K_ideal : (k : Fin m) → (Fin k.val → α) → ProbDistribution α),
      tvDist (pathLaw m K_real) (pathLaw m K_ideal) ≤
        ∑ k : Fin m,
          probExpect (pathLaw k.val (fun j => K_ideal ⟨j.val, lt_trans j.isLt k.isLt⟩))
            (fun h => tvDist (K_real k h) (K_ideal k h))
  | 0, _, _ => by
      simp [pathLaw, tvDist]
  | m + 1, K_real, K_ideal => by
      let prevReal : (k : Fin m) → (Fin k.val → α) → ProbDistribution α := fun k => K_real k.castSucc
      let prevIdeal : (k : Fin m) → (Fin k.val → α) → ProbDistribution α := fun k => K_ideal k.castSucc
      have ih := pathLaw_tvDist_telescope m prevReal prevIdeal
      have hstep :
          tvDist (pathLaw (m + 1) K_real) (pathLaw (m + 1) K_ideal) ≤
            tvDist (pathLaw m prevReal) (pathLaw m prevIdeal) +
            probExpect (pathLaw m prevIdeal)
              (fun h => tvDist (K_real (Fin.last m) h) (K_ideal (Fin.last m) h)) := by
        dsimp only [pathLaw]
        rw [tvDist_congr]
        exact tvDist_probBind_last_to_first _ _ _ _
      rw [Fin.sum_univ_castSucc]
      have hlast :
          probExpect (pathLaw m prevIdeal)
              (fun h => tvDist (K_real (Fin.last m) h) (K_ideal (Fin.last m) h)) =
          probExpect (pathLaw (Fin.last m).val
              (fun j => K_ideal ⟨j.val, lt_trans j.isLt (Fin.last m).isLt⟩))
              (fun h => tvDist (K_real (Fin.last m) h) (K_ideal (Fin.last m) h)) := rfl
      have hprev :
          ∑ k : Fin m,
            probExpect (pathLaw k.val (fun j => prevIdeal ⟨j.val, lt_trans j.isLt k.isLt⟩))
              (fun h => tvDist (prevReal k h) (prevIdeal k h)) =
          ∑ k : Fin m,
            probExpect (pathLaw k.castSucc.val (fun j => K_ideal ⟨j.val, lt_trans j.isLt k.castSucc.isLt⟩))
              (fun h => tvDist (K_real k.castSucc h) (K_ideal k.castSucc h)) := rfl
      linarith

/-- For a pure state `ψ : EuclideanSpace ℂ d` and Hermitian matrix `A`, `⟨ψ | A | ψ⟩` is real
    and equals `RCLike.re (vecExpVal ψ A.mat)`. -/
private lemma pure_povm_inner_diff_le {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (M : POVM Y d) (ψ χ : EuclideanSpace ℂ d) (hψ : ‖ψ‖ = 1) (hχ : ‖χ‖ = 1) (φ : ℝ) :
    (1 / 2 : ℝ) * ∑ y : Y,
      |RCLike.re (vecExpVal ψ (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)| ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • ψ - χ‖ := by
  let eφ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have heφ_norm : ‖eφ‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have heφ_conj : starRingEnd ℂ eφ * eφ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, heφ_norm]; norm_num
  let ψ' : EuclideanSpace ℂ d := eφ • ψ
  have hψ'_norm : ‖ψ'‖ = 1 := by rw [norm_smul, heφ_norm, hψ, mul_one]
  -- Global phase cancels in `vecExpVal ψ' A = vecExpVal ψ A`
  have hphase : ∀ A : Matrix d d ℂ, vecExpVal ψ' A = vecExpVal ψ A := by
    intro A
    simp only [vecExpVal, ψ', PiLp.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
      Complex.star_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j : d, (starRingEnd ℂ eφ * starRingEnd ℂ (ψ.ofLp i)) * (A i j * (eφ * ψ.ofLp j))
        = ∑ j : d, (starRingEnd ℂ eφ * eφ) * (starRingEnd ℂ (ψ.ofLp i) * (A i j * ψ.ofLp j)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : d, starRingEnd ℂ (ψ.ofLp i) * (A i j * ψ.ofLp j) := by
          simp_rw [heφ_conj, one_mul]
  -- Spectral expansion of `⟨u | E_y | v⟩` for each PSD effect `E_y = M.mats y`
  let eigVal : Y → d → ℝ := fun y k => (M.mats y).H.eigenvalues k
  let eigVec : Y → d → EuclideanSpace ℂ d := fun y k => (M.mats y).H.eigenvectorBasis k
  have heig_nn : ∀ y k, 0 ≤ eigVal y k := fun y k =>
    (HermitianMat.zero_le_iff.mp (M.nonneg y)).eigenvalues_nonneg k
  -- Helper: `∑_i star (u_i) * (E_y *ᵥ v)_i = ∑_k λ_{y,k} * star ⟨eigVec y k, u⟩ * ⟨eigVec y k, v⟩`
  let coeff : Y → d → EuclideanSpace ℂ d → ℂ := fun y k v =>
    ∑ i : d, starRingEnd ℂ ((eigVec y k).ofLp i) * v.ofLp i
  have hbilin : ∀ (y : Y) (u v : EuclideanSpace ℂ d),
      (∑ i : d, starRingEnd ℂ (u.ofLp i) * ((M.mats y).mat *ᵥ v.ofLp) i) =
      ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k u) * coeff y k v := by
    intro y u v
    have hspec : (M.mats y).mat =
        ((M.mats y).H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun k => (eigVal y k : ℂ)) *
          ((M.mats y).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      simpa [eigVal, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        (M.mats y).H.spectral_theorem
    have hmat_entry : ∀ i j : d,
        (M.mats y).mat i j =
        ∑ k : d, (eigVal y k : ℂ) * (eigVec y k).ofLp i * starRingEnd ℂ ((eigVec y k).ofLp j) := by
      intro i j
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Complex.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((M.mats y).H.eigenvectorUnitary : Matrix d d ℂ) i k = (eigVec y k).ofLp i := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      have h2 : ((M.mats y).H.eigenvectorUnitary : Matrix d d ℂ) j k = (eigVec y k).ofLp j := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [h1, h2]; ring
    simp only [Matrix.mulVec, dotProduct]
    have hL : ∑ i : d, starRingEnd ℂ (u.ofLp i) * ∑ j : d, (M.mats y).mat i j * v.ofLp j =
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
    rw [hconj]
    dsimp only [coeff]
    rw [Finset.mul_sum (a := (eigVal y k : ℂ)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  -- Sum of squared weighted overlaps over `(y, k)` equals `‖v‖^2`
  have hsum_sq : ∀ v : EuclideanSpace ℂ d,
      ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hC : ((∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 : ℝ) : ℂ) =
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ y : Y,
          ((∑ k : d, eigVal y k * ‖coeff y k v‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : d, starRingEnd ℂ (v.ofLp i) * ((M.mats y).mat *ᵥ v.ofLp) i := by
        intro y
        rw [hbilin y v v, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul, mul_assoc]
        congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have h1 : ∀ i : d,
          ∑ y : Y, starRingEnd ℂ (v.ofLp i) * ((M.mats y).mat *ᵥ v.ofLp) i =
          starRingEnd ℂ (v.ofLp i) * v.ofLp i := by
        intro i
        rw [← Finset.mul_sum]
        congr 1
        have hsum_mat : (∑ y : Y, (M.mats y).mat) = 1 := by
          rw [← HermitianMat.mat_finset_sum, M.normalized]; rfl
        have hmul : ∑ y : Y, ((M.mats y).mat *ᵥ v.ofLp) i = ((∑ y : Y, (M.mats y).mat) *ᵥ v.ofLp) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hmul, hsum_mat, Matrix.one_mulVec]
      simp_rw [h1]
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective hC
  -- Bound each `y` term via spectral expansion and Cauchy-Schwarz
  let δv : EuclideanSpace ℂ d := ψ' - χ
  have hy_bound : ∀ y : Y,
      |RCLike.re (vecExpVal ψ (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)| ≤
      ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖) := by
    intro y
    rw [← hphase (M.mats y).mat]
    have hre_diff :
        |RCLike.re (vecExpVal ψ' (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)| ≤
        ‖vecExpVal ψ' (M.mats y).mat - vecExpVal χ (M.mats y).mat‖ := by
      rw [← map_sub, RCLike.re_eq_complex_re]
      exact Complex.abs_re_le_norm _
    have hsplit : vecExpVal ψ' (M.mats y).mat - vecExpVal χ (M.mats y).mat =
        ∑ k : d, (eigVal y k : ℂ) *
          (starRingEnd ℂ (coeff y k δv) * coeff y k ψ' +
           starRingEnd ℂ (coeff y k χ) * coeff y k δv) := by
      have h1 : vecExpVal ψ' (M.mats y).mat =
          ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k ψ') * coeff y k ψ' := by
        simpa [vecExpVal, dotProduct, Pi.star_apply, Complex.star_def] using hbilin y ψ' ψ'
      have h2 : vecExpVal χ (M.mats y).mat =
          ∑ k : d, (eigVal y k : ℂ) * starRingEnd ℂ (coeff y k χ) * coeff y k χ := by
        simpa [vecExpVal, dotProduct, Pi.star_apply, Complex.star_def] using hbilin y χ χ
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : coeff y k δv = coeff y k ψ' - coeff y k χ := by
        simp only [coeff, δv, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, map_sub]; ring
    calc |RCLike.re (vecExpVal ψ' (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)|
        ≤ ‖vecExpVal ψ' (M.mats y).mat - vecExpVal χ (M.mats y).mat‖ := hre_diff
      _ ≤ ∑ k : d, ‖(eigVal y k : ℂ) *
            (starRingEnd ℂ (coeff y k δv) * coeff y k ψ' +
             starRingEnd ℂ (coeff y k χ) * coeff y k δv)‖ := by
          rw [hsplit]; exact norm_sum_le _ _
      _ ≤ ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nn y k)]
          have htri := norm_add_le (starRingEnd ℂ (coeff y k δv) * coeff y k ψ')
            (starRingEnd ℂ (coeff y k χ) * coeff y k δv)
          simp only [norm_mul, Complex.norm_conj] at htri
          have hnn := heig_nn y k
          nlinarith only [htri, hnn]
  -- Apply Cauchy-Schwarz over `(y, k)`
  let a : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 δv‖
  let b1 : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 ψ'‖
  let b2 : Y × d → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 χ‖
  have hcs1 : ∑ p : Y × d, a p * b1 p ≤ ‖δv‖ * ‖ψ'‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × d)) a b1
    have ha_sq : ∑ p : Y × d, a p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [a, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq δv
    have hb1_sq : ∑ p : Y × d, b1 p ^ 2 = ‖ψ'‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [b1, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq ψ'
    rw [ha_sq, hb1_sq] at hcs
    have hnn1 : 0 ≤ ‖δv‖ * ‖ψ'‖ := by positivity
    have hsq : (∑ p : Y × d, a p * b1 p) ^ 2 ≤ (‖δv‖ * ‖ψ'‖) ^ 2 := by linarith only [hcs, mul_pow ‖δv‖ ‖ψ'‖ 2]
    nlinarith only [hsq, hnn1]
  have hcs2 : ∑ p : Y × d, a p * b2 p ≤ ‖δv‖ * ‖χ‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × d)) a b2
    have ha_sq : ∑ p : Y × d, a p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [a, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq δv
    have hb2_sq : ∑ p : Y × d, b2 p ^ 2 = ‖χ‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [b2, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq χ
    rw [ha_sq, hb2_sq] at hcs
    have hnn2 : 0 ≤ ‖δv‖ * ‖χ‖ := by positivity
    have hsq : (∑ p : Y × d, a p * b2 p) ^ 2 ≤ (‖δv‖ * ‖χ‖) ^ 2 := by linarith only [hcs, mul_pow ‖δv‖ ‖χ‖ 2]
    nlinarith only [hsq, hnn2]
  have hsum_ab : ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖) =
      (∑ p : Y × d, a p * b1 p) + (∑ p : Y × d, a p * b2 p) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, b1, b2]
    have hsq : Real.sqrt (eigVal y k) * Real.sqrt (eigVal y k) = eigVal y k :=
      Real.mul_self_sqrt (heig_nn y k)
    calc eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖)
        = (Real.sqrt (eigVal y k) * Real.sqrt (eigVal y k)) *
            ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖) := by rw [hsq]
      _ = Real.sqrt (eigVal y k) * ‖coeff y k δv‖ * (Real.sqrt (eigVal y k) * ‖coeff y k ψ'‖) +
          Real.sqrt (eigVal y k) * ‖coeff y k δv‖ * (Real.sqrt (eigVal y k) * ‖coeff y k χ‖) := by ring
  have htot : ∑ y : Y, |RCLike.re (vecExpVal ψ (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)| ≤
      2 * ‖δv‖ := by
    calc ∑ y : Y, |RCLike.re (vecExpVal ψ (M.mats y).mat) - RCLike.re (vecExpVal χ (M.mats y).mat)|
        ≤ ∑ y : Y, ∑ k : d, eigVal y k * ‖coeff y k δv‖ * (‖coeff y k ψ'‖ + ‖coeff y k χ‖) :=
          Finset.sum_le_sum fun y _ => hy_bound y
      _ = (∑ p : Y × d, a p * b1 p) + (∑ p : Y × d, a p * b2 p) := hsum_ab
      _ ≤ ‖δv‖ * ‖ψ'‖ + ‖δv‖ * ‖χ‖ := add_le_add hcs1 hcs2
      _ = 2 * ‖δv‖ := by rw [hψ'_norm, hχ]; ring
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **POVM total variation bound from unitary approximation up to global phase (`app_pauli_gates.tex` L6–8):**
    For any two unitaries `U, V ∈ 𝐔[d]`, any global phase `φ : ℝ`, any mixed state `ρ : MState d`,
    and any measurement `M : POVM Y d`,
    `tvDist (M.measure (U ρ U†)) (M.measure (V ρ V†)) ≤ ‖e^{i φ} U - V‖`. -/
theorem povm_tvDist_le_opNorm_up_to_phase {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (M : POVM Y d) {U V : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ)
    (φ : ℝ) (ρ : MState d) :
    tvDist (M.measure (mstateConj U hU ρ)) (M.measure (mstateConj V hV ρ)) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ := by
  obtain ⟨p, ket, hp_nn, hp_sum, hdecomp⟩ := mstate_spectral_decomp ρ
  have hmeas_decomp : ∀ (W : Matrix d d ℂ) (hW : W ∈ Matrix.unitaryGroup d ℂ) (y : Y),
      ((M.measure (mstateConj W hW ρ)) y : ℝ) =
      ∑ k : d, p k * RCLike.re (vecExpVal
        (Matrix.toEuclideanCLM (𝕜 := ℂ) W (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) := by
    intro W hW y
    change RCLike.re ((M.mats y).mat * (W * ρ.m * Wᴴ)).trace = _
    rw [hdecomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : (M.mats y).mat * (W * ((p k : ℂ) • (MState.pure (ket k)).m) * Wᴴ) =
        (p k : ℂ) • ((M.mats y).mat * (W * (MState.pure (ket k)).m * Wᴴ)) := by
      simp
    rw [hsm, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    let ψk : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) W (WithLp.toLp 2 (ket k).vec)
    have htr_eq : ((M.mats y).mat * (W * (MState.pure (ket k)).m * Wᴴ)).trace =
        vecExpVal ψk (M.mats y).mat := by
      have hpure_conj : W * (MState.pure (ket k)).m * Wᴴ =
          Matrix.of fun i j => ψk.ofLp i * starRingEnd ℂ (ψk.ofLp j) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply,
          Matrix.of_apply, ψk, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          Complex.star_def]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul]
        change W i a * ((ket k).vec a * starRingEnd ℂ ((ket k).vec b)) * starRingEnd ℂ (W j b) =
          W i a * (ket k).vec a * (starRingEnd ℂ (W j b) * starRingEnd ℂ ((ket k).vec b))
        ring
      rw [hpure_conj, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, vecExpVal, Matrix.mulVec,
        dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [htr_eq]
  unfold tvDist
  have hsum_bound :
      (1 / 2 : ℝ) * ∑ y : Y,
        |((M.measure (mstateConj U hU ρ)) y : ℝ) - ((M.measure (mstateConj V hV ρ)) y : ℝ)| ≤
      ∑ k : d, p k *
        ((1 / 2 : ℝ) * ∑ y : Y,
          |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
           RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)|) := by
    have hrew : ∀ y : Y,
        |((M.measure (mstateConj U hU ρ)) y : ℝ) - ((M.measure (mstateConj V hV ρ)) y : ℝ)| ≤
        ∑ k : d, p k *
          |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
           RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)| := by
      intro y
      rw [hmeas_decomp U hU y, hmeas_decomp V hV y, ← Finset.sum_sub_distrib]
      calc |∑ k : d, (p k * RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
            p k * RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat))|
          ≤ ∑ k : d, |p k * RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
              p k * RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : d, p k *
              |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
               RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hp_nn k)]
    calc (1 / 2 : ℝ) * ∑ y : Y, |((M.measure (mstateConj U hU ρ)) y : ℝ) - ((M.measure (mstateConj V hV ρ)) y : ℝ)|
        ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ k : d, p k *
            |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
             RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hrew y) (by norm_num)
      _ = ∑ k : d, p k * ((1 / 2 : ℝ) * ∑ y : Y,
            |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
             RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)|) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]; ring
  refine hsum_bound.trans ?_
  have hper_k : ∀ k : d,
      (1 / 2 : ℝ) * ∑ y : Y,
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
         RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)| ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ := by
    intro k
    let vk : EuclideanSpace ℂ d := WithLp.toLp 2 (ket k).vec
    have hvk_norm : ‖vk‖ = 1 := by
      have hsq : ‖vk‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (ket k).normalized'
      nlinarith [norm_nonneg vk]
    have hUvk : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U vk‖ = 1 := by
      rw [norm_toEuclideanCLM_unitary hU, hvk_norm]
    have hVvk : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V vk‖ = 1 := by
      rw [norm_toEuclideanCLM_unitary hV, hvk_norm]
    refine (pure_povm_inner_diff_le M _ _ hUvk hVvk φ).trans ?_
    have hlin : Complex.exp (Complex.I * (φ : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) U vk -
        Matrix.toEuclideanCLM (𝕜 := ℂ) V vk =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U - V) vk := by
      ext i
      simp [Matrix.ofLp_toEuclideanCLM]
    rw [hlin]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U - V) vk‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U - V)‖ * ‖vk‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ := by
          rw [hvk_norm, mul_one]; rfl
  calc ∑ k : d, p k * ((1 / 2 : ℝ) * ∑ y : Y,
        |RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) U (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat) -
         RCLike.re (vecExpVal (Matrix.toEuclideanCLM (𝕜 := ℂ) V (WithLp.toLp 2 (ket k).vec)) (M.mats y).mat)|)
      ≤ ∑ k : d, p k * ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hp_nn k)
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ := by
        rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Cumulative distribution function `F(k) = ∑_{j < k} q(j)` on `Fin (D + 1)`. -/
def cumProb {D : ℕ} (q : ProbDistribution (Fin D)) (k : Fin (D + 1)) : ℝ :=
  ∑ j : Fin D, if j.val < k.val then (q j : ℝ) else 0

lemma cumProb_zero {D : ℕ} (q : ProbDistribution (Fin D)) : cumProb q 0 = 0 := by
  simp [cumProb]

lemma cumProb_last {D : ℕ} (q : ProbDistribution (Fin D)) : cumProb q (Fin.last D) = 1 := by
  unfold cumProb
  have h : ∀ j : Fin D, (if j.val < (Fin.last D).val then (q j : ℝ) else 0) = (q j : ℝ) := fun j => by
    simp [j.isLt]
  simp_rw [h]
  exact q.normalized

lemma cumProb_succ_sub {D : ℕ} (q : ProbDistribution (Fin D)) (k : Fin D) :
    cumProb q k.succ - cumProb q k.castSucc = (q k : ℝ) := by
  unfold cumProb
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    by_cases hlt : j.val < k.val
    · have hlt' : j.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hgt : ¬ j.val < k.val + 1 := by omega
      simp [hlt, hgt]
  · simp

lemma cumProb_mono {D : ℕ} (q : ProbDistribution (Fin D)) {k₁ k₂ : Fin (D + 1)} (hle : k₁ ≤ k₂) :
    cumProb q k₁ ≤ cumProb q k₂ := by
  unfold cumProb
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (lt_of_lt_of_le h1 hle)
  · exact prob_nonneg q j
  · exact le_rfl

/-- Distribution induced by any monotone cumulative table `F_hat` with `F_hat 0 = 0` and
    `F_hat (Fin.last D) = 1`. -/
def distOfCumTable {D : ℕ} (F_hat : Fin (D + 1) → ℝ)
    (h0 : F_hat 0 = 0) (h1 : F_hat (Fin.last D) = 1)
    (hmono : ∀ k : Fin D, F_hat k.castSucc ≤ F_hat k.succ) :
    ProbDistribution (Fin D) :=
  ProbDistribution.mk'
    (fun k : Fin D => F_hat k.succ - F_hat k.castSucc)
    (fun k => sub_nonneg.mpr (hmono k))
    (by
      have htel : ∀ n : ℕ, (hn : n ≤ D) →
          ∑ k : Fin n, (F_hat ⟨k.val + 1, by omega⟩ - F_hat ⟨k.val, by omega⟩) =
          F_hat ⟨n, by omega⟩ - F_hat 0 := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (Nat.le_of_succ_le hm)]
            ring
      have hD := htel D le_rfl
      have hrew : ∑ k : Fin D, (F_hat k.succ - F_hat k.castSucc) =
          ∑ k : Fin D, (F_hat ⟨k.val + 1, by omega⟩ - F_hat ⟨k.val, by omega⟩) :=
        Finset.sum_congr rfl fun _ _ => rfl
      rw [hrew, hD]
      have hlast : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = Fin.last D := rfl
      rw [hlast, h1, h0, sub_zero])

/-- **Cumulative-probability rounding bound (`app_pauli_gates.tex` L9–10):**
    Rounding cumulative probabilities of `D` outcomes to `p` bits (`|F_hat k - F k| ≤ 2^(-p)`)
    changes the distribution by at most `D * 2^(-p)` in total variation. -/
theorem cumProb_rounding_tvDist {D p : ℕ} (q : ProbDistribution (Fin D))
    (F_hat : Fin (D + 1) → ℝ)
    (h0 : F_hat 0 = 0) (h1 : F_hat (Fin.last D) = 1)
    (hmono : ∀ k : Fin D, F_hat k.castSucc ≤ F_hat k.succ)
    (happrox : ∀ k : Fin (D + 1), |F_hat k - cumProb q k| ≤ (2 : ℝ) ^ (-(p : ℝ))) :
    tvDist (distOfCumTable F_hat h0 h1 hmono) q ≤ (D : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  unfold tvDist
  have hpt : ∀ k : Fin D,
      |((distOfCumTable F_hat h0 h1 hmono) k : ℝ) - (q k : ℝ)| ≤ 2 * (2 : ℝ) ^ (-(p : ℝ)) := by
    intro k
    have hq_eq : (q k : ℝ) = cumProb q k.succ - cumProb q k.castSucc := (cumProb_succ_sub q k).symm
    change |F_hat k.succ - F_hat k.castSucc - (q k : ℝ)| ≤ _
    rw [hq_eq]
    have hrew : F_hat k.succ - F_hat k.castSucc - (cumProb q k.succ - cumProb q k.castSucc) =
        (F_hat k.succ - cumProb q k.succ) - (F_hat k.castSucc - cumProb q k.castSucc) := by ring
    rw [hrew]
    calc |(F_hat k.succ - cumProb q k.succ) - (F_hat k.castSucc - cumProb q k.castSucc)|
        ≤ |F_hat k.succ - cumProb q k.succ| + |F_hat k.castSucc - cumProb q k.castSucc| :=
          abs_sub _ _
      _ ≤ (2 : ℝ) ^ (-(p : ℝ)) + (2 : ℝ) ^ (-(p : ℝ)) :=
          add_le_add (happrox k.succ) (happrox k.castSucc)
      _ = 2 * (2 : ℝ) ^ (-(p : ℝ)) := by ring
  calc (1 / 2 : ℝ) * ∑ k : Fin D, |((distOfCumTable F_hat h0 h1 hmono) k : ℝ) - (q k : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ _k : Fin D, (2 * (2 : ℝ) ^ (-(p : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) (by norm_num)
    _ = (D : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- `p`-bit dyadic-rounded cumulative-probability table for a `D`-outcome distribution. -/
def roundCumProbTable {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) : Fin (D + 1) → ℝ :=
  fun k => if k = Fin.last D then 1 else ((⌊cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) / (2 : ℝ) ^ p)

/-- Concrete `p`-bit dyadic-rounded cumulative-probability sampler for any `D`-outcome distribution. -/
def roundCumProbDist {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) : ProbDistribution (Fin D) :=
  distOfCumTable (roundCumProbTable q p)
    (by
      have hD_pos : 0 < D := by
        by_contra h
        have hD0 : D = 0 := by omega
        subst hD0
        have hnorm := q.normalized
        simp at hnorm
      have h0ne : (0 : Fin (D + 1)) ≠ Fin.last D := by
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval; omega
      simp [roundCumProbTable, h0ne, cumProb_zero])
    (by simp [roundCumProbTable])
    (by
      intro k
      dsimp only [roundCumProbTable]
      have hne : k.castSucc ≠ Fin.last D := Fin.castSucc_lt_last k |>.ne
      simp only [hne, ↓reduceIte]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      by_cases hlast : k.succ = Fin.last D
      · simp only [hlast, ↓reduceIte]
        rw [div_le_one h2p]
        have hle1 : cumProb q k.castSucc ≤ 1 := by
          rw [← cumProb_last q]; exact cumProb_mono q (Fin.le_last _)
        calc (⌊cumProb q k.castSucc * (2 : ℝ) ^ p⌋ : ℝ)
            ≤ cumProb q k.castSucc * (2 : ℝ) ^ p := Int.floor_le _
          _ ≤ 1 * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_right hle1 h2p.le
          _ = (2 : ℝ) ^ p := one_mul _
      · simp only [hlast, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ h2p.le
        exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right
          (cumProb_mono q (Nat.le_succ k.val)) h2p.le))

lemma roundCumProbDist_tvDist_le {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) :
    tvDist (roundCumProbDist q p) q ≤ (D : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  unfold roundCumProbDist
  refine cumProb_rounding_tvDist q (roundCumProbTable q p) _ _ _ ?_
  intro k
  dsimp only [roundCumProbTable]
  by_cases hlast : k = Fin.last D
  · subst hlast; simp [cumProb_last]
  · simp only [hlast, ↓reduceIte]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hfl1 : (⌊cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) ≤ cumProb q k * (2 : ℝ) ^ p := Int.floor_le _
    have hfl2 : cumProb q k * (2 : ℝ) ^ p - 1 < (⌊cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hpow : (2 : ℝ) ^ (-(p : ℝ)) = 1 / (2 : ℝ) ^ p := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
    rw [hpow, abs_le]
    constructor
    · have h1 : (cumProb q k * (2 : ℝ) ^ p - 1) / (2 : ℝ) ^ p ≤
          (⌊cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_right hfl2.le h2p.le
      have hrew : (cumProb q k * (2 : ℝ) ^ p - 1) / (2 : ℝ) ^ p =
          cumProb q k - 1 / (2 : ℝ) ^ p := by
        rw [sub_div, mul_div_cancel_right₀ _ h2p.ne']
      linarith
    · have : (⌊cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) / (2 : ℝ) ^ p ≤ cumProb q k :=
        (div_le_iff₀ h2p).mpr hfl1
      linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ p by positivity]

open scoped Matrix.Norms.L2Operator in
/-- **Stopping-time rounding TV bound by Duhamel (`app_pauli_gates.tex` L11–12):**
    Rounding a stopping fraction `t` to `t_hat` within `2^(-p)` under Hamiltonian `H` changes
    the Born-rule outcome distribution of any POVM on any mixed state by at most `‖H‖ * 2^(-p)`. -/
theorem stopping_rounding_tvDist_le {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {t t_hat : ℝ} {p : ℕ}
    (hround : |t_hat - t| ≤ (2 : ℝ) ^ (-(p : ℝ)))
    (M : POVM Y d) (ρ : MState d) :
    tvDist (M.measure (mstateConj (unitaryEvol H t_hat) (unitaryEvol_unitary H t_hat) ρ))
           (M.measure (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ)) ≤
      ‖H.mat‖ * (2 : ℝ) ^ (-(p : ℝ)) := by
  have hop : ‖unitaryEvol H t_hat - unitaryEvol H t‖ ≤ ‖H.mat‖ * (2 : ℝ) ^ (-(p : ℝ)) := by
    have heq1 : unitaryEvol H t_hat = unitaryEvol (t_hat • H) 1 := by
      unfold unitaryEvol; congr 1
      ext a b
      simp only [Matrix.smul_apply, HermitianMat.mat_smul, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_one, mul_one]
      ring
    have heq2 : unitaryEvol H t = unitaryEvol (t • H) 1 := by
      unfold unitaryEvol; congr 1
      ext a b
      simp only [Matrix.smul_apply, HermitianMat.mat_smul, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_one, mul_one]
      ring
    rw [heq1, heq2]
    have hd := duhamel_unitary_bound (t_hat • H) (t • H) 1
    have hsub_mat : (t_hat • H).mat - (t • H).mat = (t_hat - t) • H.mat := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, HermitianMat.mat_smul, Complex.real_smul,
        Complex.ofReal_sub]
      ring
    rw [hsub_mat, abs_one, one_mul, norm_smul, Real.norm_eq_abs] at hd
    calc ‖unitaryEvol (t_hat • H) 1 - unitaryEvol (t • H) 1‖
        ≤ |t_hat - t| * ‖H.mat‖ := hd
      _ ≤ (2 : ℝ) ^ (-(p : ℝ)) * ‖H.mat‖ := mul_le_mul_of_nonneg_right hround (norm_nonneg _)
      _ = ‖H.mat‖ * (2 : ℝ) ^ (-(p : ℝ)) := mul_comm _ _
  have htv := povm_tvDist_le_opNorm_up_to_phase M (unitaryEvol_unitary H t_hat)
    (unitaryEvol_unitary H t) 0 ρ
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at htv
  exact htv.trans hop

/-- **Master adaptive record TV telescoping (`app:subsec-classical`, `app_pauli_gates.tex` L3–13):**
    For an `m`-step adaptive process where step `k` has total per-step replacement error on ideal
    prefixes bounded by `ε_vec k + D_k * 2^(-p) + H_norm k * 2^(-p)` (combining unitary/vector
    approximation up to global phase, `p`-bit cumulative probability rounding over `D_k` outcomes,
    and `p`-bit stopping-fraction rounding under generator norm `H_norm k`), the full record TV
    distance — and hence the TV distance of ANY downstream deterministic decision `decide`
    (identical on identical records even at ties) — is bounded by the sum of all step budgets. -/
theorem adaptive_record_tv_telescope {α Out : Type*} [Fintype α] [Fintype Out] [DecidableEq Out]
    (m p : ℕ)
    (K_real K_ideal : (k : Fin m) → (Fin k.val → α) → ProbDistribution α)
    (ε_vec H_norm : Fin m → ℝ) (D_out : Fin m → ℕ)
    (hstep : ∀ (k : Fin m) (h : Fin k.val → α),
      tvDist (K_real k h) (K_ideal k h) ≤
        ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)))
    (decide : (Fin m → α) → Out) :
    tvDist (pathLaw m K_real) (pathLaw m K_ideal) ≤
      ∑ k : Fin m, (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) ∧
    tvDist (probMap decide (pathLaw m K_real)) (probMap decide (pathLaw m K_ideal)) ≤
      ∑ k : Fin m, (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) := by
  have hrec : tvDist (pathLaw m K_real) (pathLaw m K_ideal) ≤
      ∑ k : Fin m, (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) := by
    refine (pathLaw_tvDist_telescope m K_real K_ideal).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    calc probExpect (pathLaw k.val (fun j => K_ideal ⟨j.val, lt_trans j.isLt k.isLt⟩))
            (fun h => tvDist (K_real k h) (K_ideal k h))
        ≤ probExpect (pathLaw k.val (fun j => K_ideal ⟨j.val, lt_trans j.isLt k.isLt⟩))
            (fun _ => ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) :=
          probExpect_mono _ fun h => hstep k h
      _ = ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)) :=
          probExpect_const _ _
  exact ⟨hrec, (tvDist_probMap_le decide _ _).trans hrec⟩

/-! ### Lemma G.1 (`lem:app-synthesis`, `app_pauli_gates.tex` L14–24) -/

/-- Inverse-closure check from `app_pauli_gates.tex` L20: `T† = T^7`. -/
lemma tDagGate1Mat_eq_tGate1Mat_pow_seven :
    tDagGate1Mat = tGate1Mat ^ 7 := by
  have hpow : ∀ n : ℕ, tGate1Mat ^ n =
      Matrix.diagonal ![1, Complex.exp (Complex.I * Real.pi / 4) ^ n] := by
    intro n
    induction n with
    | zero =>
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
    | succ k ih =>
        rw [pow_succ, ih, tGate1Mat, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp [pow_succ]
  rw [hpow 7, tDagGate1Mat]
  congr 1; ext i; fin_cases i
  · simp
  · change Complex.exp (-Complex.I * ↑Real.pi / 4) = Complex.exp (Complex.I * ↑Real.pi / 4) ^ 7
    rw [← Complex.exp_nat_mul]
    have hdiff : ((7 : ℕ) : ℂ) * (Complex.I * ↑Real.pi / 4) =
        -Complex.I * ↑Real.pi / 4 + 2 * ↑Real.pi * Complex.I := by push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Add `c` control qubits to a `q`-qubit unitary `U`: applies `U` on the target qubits iff all
    `c` control qubits are `1`, and acts as identity otherwise (`app_pauli_gates.tex` L22). -/
def controlledUnitary (c : ℕ) {q : ℕ} (U : Matrix (QubitVec q) (QubitVec q) ℂ) :
    Matrix (QubitVec (c + q)) (QubitVec (c + q)) ℂ :=
  Matrix.of fun x y =>
    if ∀ j : Fin c, x (Fin.castAdd q j) = y (Fin.castAdd q j) then
      if ∀ j : Fin c, x (Fin.castAdd q j) = 1 then
        U (fun i => x (Fin.natAdd c i)) (fun i => y (Fin.natAdd c i))
      else
        if ∀ i : Fin q, x (Fin.natAdd c i) = y (Fin.natAdd c i) then 1 else 0
    else 0

/-- Adding `c` controls to a unitary matrix preserves unitarity. -/
lemma controlledUnitary_mem_unitary (c : ℕ) {q : ℕ}
    {U : Matrix (QubitVec q) (QubitVec q) ℂ} (hU : U ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    controlledUnitary c U ∈ Matrix.unitaryGroup (QubitVec (c + q)) ℂ := by
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledUnitary, Matrix.of_apply,
    Matrix.one_apply]
  let splitEquivCQ : QubitVec (c + q) ≃ QubitVec c × QubitVec q :=
    { toFun := fun z => (fun j => z (Fin.castAdd q j), fun i => z (Fin.natAdd c i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => by
        funext idx
        refine Fin.addCases ?_ ?_ idx <;> intro j <;> simp [Fin.append]
      right_inv := fun ⟨a, b⟩ => by
        ext j <;> simp [Fin.append] }
  refine (Fintype.sum_equiv splitEquivCQ _ (fun p =>
      (if ∀ j : Fin c, x (Fin.castAdd q j) = p.1 j then
        if ∀ j : Fin c, x (Fin.castAdd q j) = 1 then
          U (fun i => x (Fin.natAdd c i)) p.2
        else if ∀ i : Fin q, x (Fin.natAdd c i) = p.2 i then 1 else 0
      else 0) *
      star (if ∀ j : Fin c, y (Fin.castAdd q j) = p.1 j then
        if ∀ j : Fin c, y (Fin.castAdd q j) = 1 then
          U (fun i => y (Fin.natAdd c i)) p.2
        else if ∀ i : Fin q, y (Fin.natAdd c i) = p.2 i then 1 else 0
      else 0)) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  by_cases hctrl : ∀ j : Fin c, x (Fin.castAdd q j) = y (Fin.castAdd q j)
  · rw [Finset.sum_eq_single (fun j : Fin c => x (Fin.castAdd q j))]
    · have hy_eq : ∀ j : Fin c, y (Fin.castAdd q j) = x (Fin.castAdd q j) := fun j => (hctrl j).symm
      simp only [hy_eq, implies_true, ↓reduceIte]
      by_cases hall1 : ∀ j : Fin c, x (Fin.castAdd q j) = 1
      · simp only [hall1, implies_true, ↓reduceIte]
        have hxy := congrFun₂ hUU (fun i => x (Fin.natAdd c i)) (fun i => y (Fin.natAdd c i))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
        rw [hxy]
        have hiff : (fun i : Fin q => x (Fin.natAdd c i)) = (fun i : Fin q => y (Fin.natAdd c i)) ↔ x = y := by
          constructor
          · intro ht; funext idx
            refine Fin.addCases ?_ ?_ idx
            · intro j; exact hctrl j
            · intro i; exact congrFun ht i
          · intro hxy; subst hxy; rfl
        by_cases h : x = y <;> simp [hiff, h]
      · simp only [hall1, ↓reduceIte]
        rw [Finset.sum_eq_single (fun i : Fin q => x (Fin.natAdd c i))]
        · simp only [implies_true, ↓reduceIte, one_mul]
          have hiff : (∀ i : Fin q, y (Fin.natAdd c i) = x (Fin.natAdd c i)) ↔ x = y := by
            constructor
            · intro ht; funext idx
              refine Fin.addCases ?_ ?_ idx
              · intro j; exact hctrl j
              · intro i; exact (ht i).symm
            · intro hxy; subst hxy; intro _; rfl
          by_cases h : x = y <;> simp [hiff, h]
        · intro b _ hb
          have hne : ¬ ∀ i : Fin q, x (Fin.natAdd c i) = b i := fun h => hb (funext fun i => (h i).symm)
          simp [hne]
        · simp
    · intro a _ ha
      have hne : ¬ ∀ j : Fin c, x (Fin.castAdd q j) = a j := fun h => ha (funext fun j => (h j).symm)
      refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · simp
  · have hxy_ne : x ≠ y := fun h => hctrl (by subst h; intro _; rfl)
    simp only [hxy_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : ∀ j : Fin c, x (Fin.castAdd q j) = a j
    · have h2 : ¬ ∀ j : Fin c, y (Fin.castAdd q j) = a j := fun h =>
        hctrl fun j => (h1 j).trans (h j).symm
      simp [h1, h2]
    · simp [h1]

/-- Entrywise accuracy `δ` on `U` is preserved identically when adding `c` controls. -/
lemma controlledUnitary_entry_approx (c : ℕ) {q : ℕ}
    {U U_hat : Matrix (QubitVec q) (QubitVec q) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ x y, ‖U_hat x y - U x y‖ ≤ δ) :
    ∀ x y : QubitVec (c + q), ‖controlledUnitary c U_hat x y - controlledUnitary c U x y‖ ≤ δ := by
  intro x y
  unfold controlledUnitary
  simp only [Matrix.of_apply]
  split_ifs
  · exact happrox _ _
  · simp [hδ]
  · simp [hδ]
  · simp [hδ]

open scoped Matrix.Norms.L2Operator in
/-- **Lemma G.1 (`lem:app-synthesis`, `app_pauli_gates.tex` L14–24):**
    On a fixed number of qubits `q' = c + q` (with `c` controls added before synthesis),
    `O(p)` entry bits suffice for Clifford+T synthesis (`{H, CNOT, T, T† = T^7}`) of
    `controlledUnitary c U` to spectral error `≤ 2^(-p)` up to global phase, using `poly(p)`
    Clifford+T gates and deterministic bit operations and **0 extra qubits** (parameterized by
    `SolovayKitaevSpec` for `[vMW12, Thm. 4.3]`), hence distorting ANY POVM outcome distribution
    on ANY mixed state by at most `2^(-p)` in total variation. -/
theorem lem_app_synthesis (sk : SolovayKitaevSpec) (c q p : ℕ) (hp : 1 ≤ p)
    (U U_hat : Matrix (QubitVec q) (QubitVec q) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (happrox : ∀ x y, ‖U_hat x y - U x y‖ ≤ (2 : ℝ) ^ (-(sk.entryBits (c + q) p : ℝ))) :
    ∃ (w : List (CliffordTGate (c + q))) (φ : ℝ),
      -- (1) Spectral approximation `≤ 2^(-p)` up to global phase on the SAME `c + q` qubits (0 ancillas)
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - controlledUnitary c U‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) ∧
      -- (2) `poly(p)` Clifford+T gates, `O(p)` entry bits, `poly(p)` deterministic bit ops
      w.length ≤ sk.gateCount (c + q) p ∧
      (sk.gateCount (c + q) p : ℝ) ≤ sk.constC * ((2 ^ (c + q) : ℝ) ^ sk.polyDeg) * (p : ℝ) ^ sk.polyDeg ∧
      (sk.entryBits (c + q) p : ℝ) ≤ sk.constC * ((2 ^ (c + q) : ℝ) ^ sk.polyDeg) * (p : ℝ) ∧
      (sk.bitOps (c + q) p : ℝ) ≤ sk.constC * ((2 ^ (c + q) : ℝ) ^ sk.polyDeg) * (p : ℝ) ^ sk.polyDeg ∧
      -- (3) Operational consequence: POVM total variation distortion `≤ 2^(-p)` on EVERY mixed state
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (QubitVec (c + q))) (ρ : MState (QubitVec (c + q))),
        tvDist (M.measure (mstateConj (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) ρ))
               (M.measure (mstateConj (controlledUnitary c U) (controlledUnitary_mem_unitary c hU) ρ)) ≤
          (2 : ℝ) ^ (-(p : ℝ)) := by
  have hUc := controlledUnitary_mem_unitary c hU
  have hca := controlledUnitary_entry_approx c (by positivity) happrox
  obtain ⟨w, φ, hlen, herr⟩ := sk.synth_approx (c + q) p (controlledUnitary c U)
    (controlledUnitary c U_hat) hUc hp hca
  refine ⟨w, φ, herr, hlen, sk.gateCount_poly (c + q) p hp, sk.entryBits_linear (c + q) p hp,
    sk.bitOps_poly (c + q) p hp, ?_⟩
  intro Y _ M ρ
  exact (povm_tvDist_le_opNorm_up_to_phase M (evalCliffordTWord_mem_unitary w) hUc φ ρ).trans herr

/-! ### First-Order Trotter Product-Formula Bound (`app_pauli_gates.tex` L55–60) -/

open scoped Matrix.Norms.L2Operator in
/-- Commutator growth under unitary evolution (`app_pauli_gates.tex` L58):
    `‖[B, e^{-i x A}]‖ ≤ |x| * ‖[A, B]‖`. -/
theorem comm_unitaryEvol_norm_le {d : Type} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) (x : ℝ) :
    ‖B.mat * unitaryEvol A x - unitaryEvol A x * B.mat‖ ≤
      |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have hfactor : B.mat * unitaryEvol A x - unitaryEvol A x * B.mat =
      unitaryEvol A x * (heis A x B.mat - B.mat) := by
    unfold heis
    have hUU : unitaryEvol A x * (unitaryEvol A x)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary A x)
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t => heis A t B.mat)
      (Complex.I • heis A s (A.mat * B.mat - B.mat * A.mat)) s := by
    intro s
    have hd := heis_deriv A s B.mat
    refine hd.congr_deriv ?_
    unfold heis
    have hcomm_l : (unitaryEvol A s)ᴴ * A.mat = A.mat * (unitaryEvol A s)ᴴ := by
      rw [unitaryEvol_conjTranspose]
      exact unitaryEvol_comm_H A (-s)
    have hcomm_r : unitaryEvol A s * A.mat = A.mat * unitaryEvol A s :=
      unitaryEvol_comm_H A s
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (unitaryEvol A s)ᴴ A.mat, hcomm_l, Matrix.mul_assoc,
      hcomm_r]
  have hnorm_deriv : ∀ s : ℝ,
      ‖Complex.I • heis A s (A.mat * B.mat - B.mat * A.mat)‖ ≤ ‖A.mat * B.mat - B.mat * A.mat‖ := by
    intro s
    rw [norm_smul, Complex.norm_I, one_mul]
    unfold heis
    calc ‖(unitaryEvol A s)ᴴ * (A.mat * B.mat - B.mat * A.mat) * unitaryEvol A s‖
        ≤ ‖(unitaryEvol A s)ᴴ‖ * ‖A.mat * B.mat - B.mat * A.mat‖ * ‖unitaryEvol A s‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A.mat * B.mat - B.mat * A.mat‖ * 1 := by
          have h1 : ‖(unitaryEvol A s)ᴴ‖ ≤ 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]; exact unitaryEvol_norm_le_one A s
          have h2 : ‖unitaryEvol A s‖ ≤ 1 := unitaryEvol_norm_le_one A s
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)
      _ = ‖A.mat * B.mat - B.mat * A.mat‖ := by ring
  have hheis_diff : ‖heis A x B.mat - B.mat‖ ≤ |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => heis A s B.mat)
      (f' := fun s => Complex.I • heis A s (A.mat * B.mat - B.mat * A.mat))
      (s := Set.univ) (C := ‖A.mat * B.mat - B.mat * A.mat‖)
      (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hnorm_deriv s)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
    rw [heis_zero, sub_zero, Real.norm_eq_abs, mul_comm] at hmv
    exact hmv
  rw [hfactor]
  calc ‖unitaryEvol A x * (heis A x B.mat - B.mat)‖
      ≤ ‖unitaryEvol A x‖ * ‖heis A x B.mat - B.mat‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (|x| * ‖A.mat * B.mat - B.mat * A.mat‖) :=
        mul_le_mul (unitaryEvol_norm_le_one A x) hheis_diff (norm_nonneg _) zero_le_one
    _ = |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := one_mul _

open scoped Matrix.Norms.L2Operator in
/-- Two-term first-order Trotter splitting error (`app_pauli_gates.tex` L57–59):
    `‖e^{-i t (A + B)} - e^{-i t A} e^{-i t B}‖ ≤ (t^2 / 2) * ‖[A, B]‖`. -/
theorem trotter_two_split_bound {d : Type} [Fintype d] [DecidableEq d]
    (A B : HermitianMat d ℂ) (t : ℝ) :
    ‖unitaryEvol (A + B) t - unitaryEvol A t * unitaryEvol B t‖ ≤
      t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖ := by
  let F : ℝ → Matrix d d ℂ := fun x =>
    (unitaryEvol (A + B) x)ᴴ * unitaryEvol A x * unitaryEvol B x
  let F' : ℝ → Matrix d d ℂ := fun x =>
    Complex.I • ((unitaryEvol (A + B) x)ᴴ *
      (B.mat * unitaryEvol A x - unitaryEvol A x * B.mat) * unitaryEvol B x)
  have hF'_norm : ∀ x : ℝ, ‖F' x‖ ≤ |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := by
    intro x
    dsimp only [F']
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ‖(unitaryEvol (A + B) x)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact unitaryEvol_norm_le_one (A + B) x
    have h2 : ‖B.mat * unitaryEvol A x - unitaryEvol A x * B.mat‖ ≤
        |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := comm_unitaryEvol_norm_le A B x
    have h3 : ‖unitaryEvol B x‖ ≤ 1 := unitaryEvol_norm_le_one B x
    calc ‖(unitaryEvol (A + B) x)ᴴ * (B.mat * unitaryEvol A x - unitaryEvol A x * B.mat) * unitaryEvol B x‖
        ≤ ‖(unitaryEvol (A + B) x)ᴴ‖ * ‖B.mat * unitaryEvol A x - unitaryEvol A x * B.mat‖ *
            ‖unitaryEvol B x‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * (|x| * ‖A.mat * B.mat - B.mat * A.mat‖) * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by positivity)
      _ = |x| * ‖A.mat * B.mat - B.mat * A.mat‖ := by ring
  have hF0 : F 0 = 1 := by simp [F, unitaryEvol_zero]
  have hvec_bound : ∀ v : EuclideanSpace ℂ d,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (F t - 1) v‖ ≤
        (t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖) * ‖v‖ := by
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
      intro x
      have h1 := hasDerivAt_unitaryEvol_conjTranspose (A + B) x
      have h2 := hasDerivAt_unitaryEvol A x
      have h3 := hasDerivAt_unitaryEvol B x
      have h12 : HasDerivAt (fun s => (unitaryEvol (A + B) s)ᴴ * unitaryEvol A s) _ x := h1.mul h2
      have h123 : HasDerivAt F _ x := h12.mul h3
      refine h123.congr_deriv ?_
      simp only [F', HermitianMat.mat_add, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
        smul_add, smul_sub, Matrix.mul_assoc]
      abel
    have hF'_cont : Continuous F' := by
      have c1 : Continuous (fun x => (unitaryEvol (A + B) x)ᴴ) :=
        continuous_matrix fun i j =>
          Complex.continuous_conj.comp ((continuous_apply_apply j i).comp (continuous_unitaryEvol (A + B)))
      have c2 : Continuous (fun x => unitaryEvol A x) := continuous_unitaryEvol A
      have c3 : Continuous (fun x => unitaryEvol B x) := continuous_unitaryEvol B
      exact (continuous_const (y := Complex.I)).smul
        ((c1.mul (((continuous_const (y := B.mat)).mul c2).sub (c2.mul (continuous_const (y := B.mat))))).mul c3)
    intro v
    set u : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) (F t - 1) v
    let evalUV : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun M => @inner ℂ _ _ u (Matrix.toEuclideanCLM (𝕜 := ℂ) M v)
          map_add' := fun M₁ M₂ => by
            have hadd : Matrix.toEuclideanCLM (𝕜 := ℂ) (M₁ + M₂) v =
                Matrix.toEuclideanCLM (𝕜 := ℂ) M₁ v + Matrix.toEuclideanCLM (𝕜 := ℂ) M₂ v := by
              ext i; simp [Matrix.ofLp_toEuclideanCLM]
            rw [hadd, inner_add_right]
          map_smul' := fun r M => by
            have hsm : Matrix.toEuclideanCLM (𝕜 := ℂ) (r • M) v =
                (r : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) M v := by
              ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
                Complex.real_smul, Finset.mul_sum, mul_assoc]
            rw [hsm, inner_smul_right]; simp [Complex.real_smul] }
        (‖u‖ * ‖v‖) (fun M => by
          calc ‖@inner ℂ _ _ u (Matrix.toEuclideanCLM (𝕜 := ℂ) M v)‖
              ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
            _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) v) (norm_nonneg _)
            _ = ‖u‖ * ‖v‖ * ‖M‖ := by ring)
    have heval_le : ∀ M : Matrix d d ℂ, ‖evalUV M‖ ≤ ‖u‖ * ‖v‖ * ‖M‖ := fun M => by
      have h1 := evalUV.le_opNorm M
      have h2 : ‖evalUV‖ ≤ ‖u‖ * ‖v‖ :=
        LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg M))
    have hφ_deriv : ∀ x : ℝ, HasDerivAt (fun s => evalUV (F s)) (evalUV (F' x)) x := fun x =>
      evalUV.hasFDerivAt.comp_hasDerivAt x (hF_deriv x)
    have hφ'_cont : Continuous (fun x => evalUV (F' x)) := evalUV.continuous.comp hF'_cont
    have hφ'_norm : ∀ x : ℝ, ‖evalUV (F' x)‖ ≤ ‖u‖ * ‖v‖ * (|x| * ‖A.mat * B.mat - B.mat * A.mat‖) := fun x =>
      (heval_le (F' x)).trans (mul_le_mul_of_nonneg_left (hF'_norm x) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    have hftc : ∫ x in (0 : ℝ)..t, evalUV (F' x) = evalUV (F t - 1) := by
      rw [map_sub, ← hF0]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ_deriv x)
        (hφ'_cont.intervalIntegrable 0 t)
    have hnorm_uv : ‖evalUV (F t - 1)‖ ≤
        ‖u‖ * ‖v‖ * (t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖) := by
      rw [← hftc]
      rcases le_total 0 t with ht | ht
      · calc ‖∫ x in (0 : ℝ)..t, evalUV (F' x)‖
            ≤ ∫ x in (0 : ℝ)..t, ‖evalUV (F' x)‖ := intervalIntegral.norm_integral_le_integral_norm ht
          _ ≤ ∫ x in (0 : ℝ)..t, x * (‖u‖ * ‖v‖ * ‖A.mat * B.mat - B.mat * A.mat‖) :=
              intervalIntegral.integral_mono_on ht (hφ'_cont.norm.intervalIntegrable 0 t)
                ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
                (fun x hx => by
                  have h := hφ'_norm x; rw [abs_of_nonneg hx.1] at h; linarith)
          _ = (∫ x in (0 : ℝ)..t, x) * (‖u‖ * ‖v‖ * ‖A.mat * B.mat - B.mat * A.mat‖) :=
              intervalIntegral.integral_mul_const _ _
          _ = ‖u‖ * ‖v‖ * (t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖) := by simp; ring
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ x in t..(0 : ℝ), evalUV (F' x)‖
            ≤ ∫ x in t..(0 : ℝ), ‖evalUV (F' x)‖ := intervalIntegral.norm_integral_le_integral_norm ht
          _ ≤ ∫ x in t..(0 : ℝ), (-x) * (‖u‖ * ‖v‖ * ‖A.mat * B.mat - B.mat * A.mat‖) :=
              intervalIntegral.integral_mono_on ht (hφ'_cont.norm.intervalIntegrable t 0)
                ((continuous_neg.mul continuous_const).intervalIntegrable t 0)
                (fun x hx => by
                  have h := hφ'_norm x; rw [abs_of_nonpos hx.2] at h; linarith)
          _ = (∫ x in t..(0 : ℝ), -x) * (‖u‖ * ‖v‖ * ‖A.mat * B.mat - B.mat * A.mat‖) :=
              intervalIntegral.integral_mul_const _ _
          _ = ‖u‖ * ‖v‖ * (t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖) := by
              rw [intervalIntegral.integral_neg]; simp; ring
    have heval_sq : ‖evalUV (F t - 1)‖ = ‖u‖ ^ 2 := by
      change ‖@inner ℂ _ _ u u‖ = ‖u‖ ^ 2
      simp [inner_self_eq_norm_sq_to_K]
    rw [heval_sq] at hnorm_uv
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      nlinarith only [hnorm_uv, hu_pos]
  have hFt_bound : ‖F t - 1‖ ≤ t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num)) (norm_nonneg _)) hvec_bound
  have hrel : unitaryEvol (A + B) t - unitaryEvol A t * unitaryEvol B t =
      -(unitaryEvol (A + B) t * (F t - 1)) := by
    dsimp only [F]
    have hUU : unitaryEvol (A + B) t * (unitaryEvol (A + B) t)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (A + B) t)
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul, neg_sub]
  rw [hrel, norm_neg]
  calc ‖unitaryEvol (A + B) t * (F t - 1)‖
      ≤ ‖unitaryEvol (A + B) t‖ * ‖F t - 1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖) :=
        mul_le_mul (unitaryEvol_norm_le_one (A + B) t) hFt_bound (norm_nonneg _) zero_le_one
    _ = t ^ 2 / 2 * ‖A.mat * B.mat - B.mat * A.mat‖ := one_mul _

open scoped Matrix.Norms.L2Operator in
/-- Telescoping bound `‖U^R - V^R‖ ≤ R * ‖U - V‖` for unitary matrices. -/
lemma unitary_pow_sub_norm_le {d : Type} [Fintype d] [DecidableEq d]
    {U V : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ) (R : ℕ) :
    ‖U ^ R - V ^ R‖ ≤ (R : ℝ) * ‖U - V‖ := by
  induction R with
  | zero => simp
  | succ k ih =>
      have hsplit : U ^ (k + 1) - V ^ (k + 1) = (U - V) * U ^ k + V * (U ^ k - V ^ k) := by
        rw [pow_succ', pow_succ', Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsplit]
      have hUk : ‖U ^ k‖ ≤ 1 := unitary_l2_opNorm_le_one (Submonoid.pow_mem _ hU k)
      have hVn : ‖V‖ ≤ 1 := unitary_l2_opNorm_le_one hV
      calc ‖(U - V) * U ^ k + V * (U ^ k - V ^ k)‖
          ≤ ‖(U - V) * U ^ k‖ + ‖V * (U ^ k - V ^ k)‖ := norm_add_le _ _
        _ ≤ ‖U - V‖ * ‖U ^ k‖ + ‖V‖ * ‖U ^ k - V ^ k‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ ‖U - V‖ * 1 + 1 * ((k : ℝ) * ‖U - V‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hUk (norm_nonneg _))
              (mul_le_mul hVn ih (norm_nonneg _) zero_le_one)
        _ = ((k + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

open scoped Matrix.Norms.L2Operator in
/-- Single-slice first-order Trotter splitting bound for `s` Hermitian summands:
    `‖e^{-i t ∑_j H_j} - ∏_j e^{-i t H_j}‖ ≤ (t^2 / 2) ∑_{j < k} ‖[H_j, H_k]‖ ≤ (t^2 / 2) (∑_j ‖H_j‖)^2`. -/
theorem trotter_fin_split_bound {d : Type} [Fintype d] [DecidableEq d] :
    ∀ (s : ℕ) (H : Fin s → HermitianMat d ℂ) (t : ℝ),
      ‖unitaryEvol (∑ j : Fin s, H j) t - matFinProd s (fun j => unitaryEvol (H j) t)‖ ≤
        t ^ 2 / 2 *
          ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
            ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖
  | 0, _, t => by
      have h0 : unitaryEvol (0 : HermitianMat d ℂ) t = 1 := by
        unfold unitaryEvol; simp [HermitianMat.mat_zero]
      simp [matFinProd, h0]
  | s + 1, H, t => by
      let H_init : Fin s → HermitianMat d ℂ := fun j => H j.castSucc
      let A : HermitianMat d ℂ := H (Fin.last s)
      let B : HermitianMat d ℂ := ∑ j : Fin s, H_init j
      have hsum_eq : ∑ j : Fin (s + 1), H j = A + B := by
        rw [Fin.sum_univ_castSucc, add_comm]
      rw [hsum_eq]
      dsimp only [matFinProd]
      have htri :
          ‖unitaryEvol (A + B) t - unitaryEvol A t * matFinProd s (fun j => unitaryEvol (H_init j) t)‖ ≤
          ‖unitaryEvol (A + B) t - unitaryEvol A t * unitaryEvol B t‖ +
          ‖unitaryEvol A t * (unitaryEvol B t - matFinProd s (fun j => unitaryEvol (H_init j) t))‖ := by
        have hrew : unitaryEvol (A + B) t - unitaryEvol A t * matFinProd s (fun j => unitaryEvol (H_init j) t) =
            (unitaryEvol (A + B) t - unitaryEvol A t * unitaryEvol B t) +
            unitaryEvol A t * (unitaryEvol B t - matFinProd s (fun j => unitaryEvol (H_init j) t)) := by
          rw [Matrix.mul_sub]; abel
        rw [hrew]; exact norm_add_le _ _
      have h1 := trotter_two_split_bound A B t
      have hcomm_AB : ‖A.mat * B.mat - B.mat * A.mat‖ ≤
          ∑ j : Fin s, ‖(H_init j).mat * A.mat - A.mat * (H_init j).mat‖ := by
        have heq : A.mat * B.mat - B.mat * A.mat =
            -(∑ j : Fin s, ((H_init j).mat * A.mat - A.mat * (H_init j).mat)) := by
          dsimp only [B]
          rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by abel
        rw [heq, norm_neg]
        exact norm_sum_le _ _
      have h2 : ‖unitaryEvol A t * (unitaryEvol B t - matFinProd s (fun j => unitaryEvol (H_init j) t))‖ ≤
          t ^ 2 / 2 *
            ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
              ‖(H_init j).mat * (H_init k).mat - (H_init k).mat * (H_init j).mat‖ := by
        calc ‖unitaryEvol A t * (unitaryEvol B t - matFinProd s (fun j => unitaryEvol (H_init j) t))‖
            ≤ ‖unitaryEvol A t‖ * ‖unitaryEvol B t - matFinProd s (fun j => unitaryEvol (H_init j) t)‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * (t ^ 2 / 2 *
                ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
                  ‖(H_init j).mat * (H_init k).mat - (H_init k).mat * (H_init j).mat‖) :=
              mul_le_mul (unitaryEvol_norm_le_one A t) (trotter_fin_split_bound s H_init t)
                (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      -- Match the pair sum over `Fin (s + 1)` with `j < k`
      have hpair_eq :
          (∑ j : Fin (s + 1), ∑ k ∈ Finset.univ.filter (fun k : Fin (s + 1) => j.val < k.val),
            ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖) =
          (∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
            ‖(H_init j).mat * (H_init k).mat - (H_init k).mat * (H_init j).mat‖) +
          (∑ j : Fin s, ‖(H_init j).mat * A.mat - A.mat * (H_init j).mat‖) := by
        rw [Fin.sum_univ_castSucc]
        have hlast_empty : (Finset.univ.filter (fun k : Fin (s + 1) => (Fin.last s).val < k.val)) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt, Fin.val_last]
          exact Nat.le_of_lt_succ k.isLt
        rw [hlast_empty, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsplit_j : ∀ f : Fin (s + 1) → ℝ,
            (∑ k ∈ Finset.univ.filter (fun k : Fin (s + 1) => j.castSucc.val < k.val), f k) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), f k.castSucc) + f (Fin.last s) := by
          intro f
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc]
          have hlt_last : j.val < (Fin.last s).val := j.isLt
          simp only [hlt_last, ↓reduceIte]
          rw [← Finset.sum_filter]
        exact hsplit_j (fun k => ‖(H j.castSucc).mat * (H k).mat - (H k).mat * (H j.castSucc).mat‖)
      rw [hpair_eq, mul_add]
      have h1' : ‖unitaryEvol (A + B) t - unitaryEvol A t * unitaryEvol B t‖ ≤
          t ^ 2 / 2 * ∑ j : Fin s, ‖(H_init j).mat * A.mat - A.mat * (H_init j).mat‖ :=
        h1.trans (mul_le_mul_of_nonneg_left hcomm_AB (by positivity))
      linarith

/-- Pure real helper: `2 ∑_{j < k} a_j a_k ≤ (∑_j a_j)^2` for nonnegative reals `a_j`. -/
private lemma two_mul_sum_lt_le_sq {s : ℕ} (a : Fin s → ℝ) (ha : ∀ j, 0 ≤ a j) :
    2 * (∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k) ≤
      (∑ j : Fin s, a j) ^ 2 := by
  have hsq : (∑ j : Fin s, a j) ^ 2 = ∑ j : Fin s, ∑ k : Fin s, a j * a k := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  have hsym : ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k =
      ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < j.val), a j * a k := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hpart : ∀ j : Fin s,
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < j.val), a j * a k) ≤
      ∑ k : Fin s, a j * a k := by
    intro j
    rw [← Finset.sum_union]
    · exact Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (ha j) (ha k)
    · rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  calc 2 * (∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k)
      = (∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k) +
        (∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < j.val), a j * a k) := by
        rw [← hsym]; ring
    _ = ∑ j : Fin s,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val), a j * a k) +
           (∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < j.val), a j * a k)) := by
        rw [Finset.sum_add_distrib]
    _ ≤ ∑ j : Fin s, ∑ k : Fin s, a j * a k := Finset.sum_le_sum fun j _ => hpart j
    _ = (∑ j : Fin s, a j) ^ 2 := hsq.symm

open scoped Matrix.Norms.L2Operator in
private lemma commutator_sum_le_sq_sum {d : Type} [Fintype d] [DecidableEq d]
    {s : ℕ} (H : Fin s → HermitianMat d ℂ) :
    ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
      ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖ ≤
    (∑ j : Fin s, ‖(H j).mat‖) ^ 2 := by
  have hpair_le : ∀ j k : Fin s,
      ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖ ≤ 2 * (‖(H j).mat‖ * ‖(H k).mat‖) := by
    intro j k
    calc ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖
        ≤ ‖(H j).mat * (H k).mat‖ + ‖(H k).mat * (H j).mat‖ := norm_sub_le _ _
      _ ≤ ‖(H j).mat‖ * ‖(H k).mat‖ + ‖(H k).mat‖ * ‖(H j).mat‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = 2 * (‖(H j).mat‖ * ‖(H k).mat‖) := by ring
  calc ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
        ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖
      ≤ ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
          (2 * (‖(H j).mat‖ * ‖(H k).mat‖)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpair_le j k
    _ = 2 * ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
          ‖(H j).mat‖ * ‖(H k).mat‖ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (∑ j : Fin s, ‖(H j).mat‖) ^ 2 :=
        two_mul_sum_lt_le_sq (fun j => ‖(H j).mat‖) (fun j => norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **First-order Trotter product-formula error bound (`app_pauli_gates.tex` L55–60):**
    For any `s` Hermitian generators `H_j`, total time `t`, and `R ≥ 1` Trotter slices:
    `‖e^{-i t ∑_j H_j} - (∏_j e^{-i (t/R) H_j})^R‖`
    `≤ (t^2 / (2 R)) ∑_{j < k} ‖[H_j, H_k]‖`
    `≤ (t^2 / (2 R)) (∑_j ‖H_j‖)^2`.
    In particular, at `t = 1` with `D = ∑_j ‖H_j‖`, the spectral error is at most `D^2 / (2 R)`. -/
theorem first_order_trotter_bound {d : Type} [Fintype d] [DecidableEq d]
    {s R : ℕ} (hR : 1 ≤ R) (H : Fin s → HermitianMat d ℂ) (t : ℝ) :
    let H_tot : HermitianMat d ℂ := ∑ j : Fin s, H j
    let S_slice : Matrix d d ℂ := matFinProd s (fun j => unitaryEvol (H j) (t / (R : ℝ)))
    ‖unitaryEvol H_tot t - S_slice ^ R‖ ≤
      t ^ 2 / (2 * (R : ℝ)) *
        ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
          ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖ ∧
    ‖unitaryEvol H_tot t - S_slice ^ R‖ ≤
      t ^ 2 / (2 * (R : ℝ)) * (∑ j : Fin s, ‖(H j).mat‖) ^ 2 := by
  intro H_tot S_slice
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_pow : unitaryEvol H_tot t = (unitaryEvol H_tot (t / (R : ℝ))) ^ R := by
    have hpow : ∀ k : ℕ, (unitaryEvol H_tot (t / (R : ℝ))) ^ k =
        unitaryEvol H_tot ((k : ℝ) * (t / (R : ℝ))) := by
      intro k
      induction k with
      | zero => simp [unitaryEvol_zero]
      | succ k ih =>
          rw [pow_succ, ih, ← unitaryEvol_add]
          congr 1; push_cast; ring
    rw [hpow R, mul_div_cancel₀ t hR_pos.ne']
  have hS_u : S_slice ∈ Matrix.unitaryGroup d ℂ :=
    matFinProd_unitary (fun j => unitaryEvol (H j) (t / (R : ℝ)))
      (fun j => unitaryEvol_unitary (H j) (t / (R : ℝ)))
  have hcomm_bd :
      ‖unitaryEvol H_tot t - S_slice ^ R‖ ≤
        t ^ 2 / (2 * (R : ℝ)) *
          ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
            ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖ := by
    rw [hU_pow]
    calc ‖unitaryEvol H_tot (t / (R : ℝ)) ^ R - S_slice ^ R‖
        ≤ (R : ℝ) * ‖unitaryEvol H_tot (t / (R : ℝ)) - S_slice‖ :=
          unitary_pow_sub_norm_le (unitaryEvol_unitary H_tot _) hS_u R
      _ ≤ (R : ℝ) * ((t / (R : ℝ)) ^ 2 / 2 *
            ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
              ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖) :=
          mul_le_mul_of_nonneg_left (trotter_fin_split_bound s H (t / (R : ℝ))) hR_pos.le
      _ = t ^ 2 / (2 * (R : ℝ)) *
            ∑ j : Fin s, ∑ k ∈ Finset.univ.filter (fun k : Fin s => j.val < k.val),
              ‖(H j).mat * (H k).mat - (H k).mat * (H j).mat‖ := by
          have hsc : (R : ℝ) * ((t / (R : ℝ)) ^ 2 / 2) = t ^ 2 / (2 * (R : ℝ)) := by
            field_simp [hR_pos.ne']
          rw [← mul_assoc, hsc]
  exact ⟨hcomm_bd, hcomm_bd.trans (mul_le_mul_of_nonneg_left (commutator_sum_le_sq_sum H) (by positivity))⟩

open scoped Matrix.Norms.L2Operator in
/-- Pauli-pulse specialization of `first_order_trotter_bound` (`app_pauli_gates.tex` L55–60):
    for `s` Pauli words `P_j` with coefficients `c_j`, total absolute coefficient `D = ∑_j |c_j|`,
    and `R ≥ 1` slices, the first-order product formula approximates `e^{-i ∑_j c_j P_j}` to
    spectral error `≤ D^2 / (2 R)`. -/
theorem first_order_trotter_pauli_bound {n s R : ℕ} (hR : 1 ≤ R)
    (P : Fin s → PauliString n) (c : Fin s → ℝ) :
    let H : Fin s → HermitianMat (QubitVec n) ℂ := fun j => c j • pauliHerm (P j)
    let D : ℝ := ∑ j : Fin s, |c j|
    ‖unitaryEvol (∑ j : Fin s, H j) 1 -
      (matFinProd s (fun j => unitaryEvol (H j) (1 / (R : ℝ)))) ^ R‖ ≤ D ^ 2 / (2 * (R : ℝ)) := by
  intro H D
  have hb := (first_order_trotter_bound hR H 1).2
  have hnorm_sum : ∑ j : Fin s, ‖(H j).mat‖ ≤ D := by
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [H]
    rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]
    have hp : ‖(pauliHerm (P j)).mat‖ ≤ 1 := unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
    calc |c j| * ‖(pauliHerm (P j)).mat‖ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = |c j| := mul_one _
  calc ‖unitaryEvol (∑ j : Fin s, H j) 1 - (matFinProd s (fun j => unitaryEvol (H j) (1 / (R : ℝ)))) ^ R‖
      ≤ 1 ^ 2 / (2 * (R : ℝ)) * (∑ j : Fin s, ‖(H j).mat‖) ^ 2 := hb
    _ ≤ 1 ^ 2 / (2 * (R : ℝ)) * D ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm_sum 2)
          (by positivity)
    _ = D ^ 2 / (2 * (R : ℝ)) := by ring

end AdaptiveRecordAndTrotter

/-! ## Section 2: Appendix B.3 (`par:counter-cost`, `app_keep.tex` L221–261)
    Keep-pulse block encoding & clean simulation via `lem_reusable_product` & `lem_clean_sim`,
    dyadic stopping-time density (`≤ 1 / (2 x)`), and linear-space run-length counter compression
    via `lem_occupation`. -/

section CounterCost

private lemma ite_true_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-! ### Reusable LCU Block Encoding & Power-of-Two Normalization Padding -/

/-- Single-qubit 2×2 real orthogonal rotation matrix with `(0, 0)` entry `c ∈ [0, 1]`. -/
def padRotMat (c : ℝ) : Matrix Qubit Qubit ℂ :=
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

lemma padRotMat_unitary {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    padRotMat c ∈ Matrix.unitaryGroup Qubit ℂ := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hcs : c ^ 2 + (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1c]; ring
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [padRotMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Fin.sum_univ_two, Complex.star_def]
  · have : ((c : ℂ) * (c : ℂ) + -(Real.sqrt (1 - c ^ 2) : ℂ) * -(Real.sqrt (1 - c ^ 2) : ℂ)) =
        ((c ^ 2 + (Real.sqrt (1 - c ^ 2)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    simpa [this, hcs]
  · simp; ring
  · simp; ring
  · have : ((Real.sqrt (1 - c ^ 2) : ℂ) * (Real.sqrt (1 - c ^ 2) : ℂ) + (c : ℂ) * (c : ℂ)) =
        ((c ^ 2 + (Real.sqrt (1 - c ^ 2)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    simp [this, hcs]

/-- Pad any block-encoding unitary `U` on `A × d` from scale `α` up to `α_pad ≥ α` (`α > 0`)
    using 1 extra clean qubit (`padRotMat (α / α_pad) ⊗ U`). -/
def padBlockEnc {A d : Type} [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (α α_pad : ℝ) :
    Matrix ((Qubit × A) × d) ((Qubit × A) × d) ℂ :=
  Matrix.of fun p q => padRotMat (α / α_pad) p.1.1 q.1.1 * U (p.1.2, p.2) (q.1.2, q.2)

lemma padBlockEnc_unitary {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U : Matrix (A × d) (A × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ)
    {α α_pad : ℝ} (hα : 0 < α) (hle : α ≤ α_pad) :
    padBlockEnc U α α_pad ∈ Matrix.unitaryGroup ((Qubit × A) × d) ℂ := by
  have hc0 : 0 ≤ α / α_pad := div_nonneg hα.le (le_trans hα.le hle)
  have hc1 : α / α_pad ≤ 1 := (div_le_one (lt_of_lt_of_le hα hle)).mpr hle
  have hR := (Matrix.mem_unitaryGroup_iff).mp (padRotMat_unitary hc0 hc1)
  have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨q₁, a₁⟩, x₁⟩ ⟨⟨q₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padBlockEnc, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, star_mul']
  have hfactor :
      (∑ q : Qubit, ∑ a : A, ∑ z : d,
        padRotMat (α / α_pad) q₁ q * U (a₁, x₁) (a, z) *
        (star (padRotMat (α / α_pad) q₂ q) * star (U (a₂, x₂) (a, z)))) =
      (∑ q : Qubit, padRotMat (α / α_pad) q₁ q * star (padRotMat (α / α_pad) q₂ q)) *
      (∑ a : A, ∑ z : d, U (a₁, x₁) (a, z) * star (U (a₂, x₂) (a, z))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hfactor]
  have hRq := congrFun₂ hR q₁ q₂
  have hUax := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hRq hUax
  rw [hRq, hUax]
  by_cases h1 : q₁ = q₂ <;> by_cases h2 : a₁ = a₂ <;> by_cases h3 : x₁ = x₂ <;> simp [h1, h2, h3]

open scoped Matrix.Norms.L2Operator in
/-- Padding a block encoding from scale `α > 0` to any `α_pad ≥ α` preserves exactness (`η = 0`)
    and scales general error by `α_pad / α`. -/
theorem IsBlockEncoding.pad_scale {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U : Matrix (A × d) (A × d) ℂ} {M : Matrix d d ℂ} {α η α_pad : ℝ}
    (h : IsBlockEncoding U M α η) (hα : 0 < α) (hle : α ≤ α_pad) :
    IsBlockEncoding (padBlockEnc U α α_pad) M α_pad η := by
  refine ⟨padBlockEnc_unitary h.1 hα hle, ?_⟩
  have hzb : (α_pad : ℂ) • zeroBlock (padBlockEnc U α α_pad) = (α : ℂ) • zeroBlock U := by
    have hα_pad_ne : (α_pad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hα hle).ne'
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, padBlockEnc, Matrix.of_apply,
      Prod.fst_zero, Prod.snd_zero, padRotMat, Matrix.cons_val_zero]
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ hα_pad_ne]
  rw [hzb]
  exact h.2

/-- Exact LCU unitary combining `K ≥ 1` unitaries `U k` on shared ancilla `A` with nonnegative
    weights `w k` summing to `W_sum > 0` and unit-modulus phases `sgn k`, using `householderPrep`. -/
def lcuExactBlockEnc {K : ℕ} (hK : 0 < K) [NeZero K]
    {A d : Type} [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (w : Fin K → ℝ) (sgn : Fin K → ℂ)
    (U : Fin K → Matrix (A × d) (A × d) ℂ) :
    Matrix ((Fin K × A) × d) ((Fin K × A) × d) ℂ :=
  let W_sum : ℝ := ∑ k : Fin K, w k
  let e : Fin K ≃ Fin ((K - 1) + 1) := finCongr (Nat.sub_add_cancel hK).symm
  let v : Fin ((K - 1) + 1) → ℝ := fun j => Real.sqrt (w (e.symm j) / W_sum)
  let P : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => householderPrep v (e i) (e j)
  let liftP : Matrix ((Fin K × A) × d) ((Fin K × A) × d) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  let sel : Matrix ((Fin K × A) × d) ((Fin K × A) × d) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 then sgn p.1.1 * U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0
  liftPᴴ * sel * liftP

lemma lcuExactBlockEnc_unitary {K : ℕ} (hK : 0 < K) [NeZero K]
    {A d : Type} [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k : Fin K, w k)
    {sgn : Fin K → ℂ} (hsgn : ∀ k, ‖sgn k‖ = 1)
    {U : Fin K → Matrix (A × d) (A × d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (A × d) ℂ) :
    lcuExactBlockEnc hK w sgn U ∈ Matrix.unitaryGroup ((Fin K × A) × d) ℂ := by
  let W_sum : ℝ := ∑ k : Fin K, w k
  let e : Fin K ≃ Fin ((K - 1) + 1) := finCongr (Nat.sub_add_cancel hK).symm
  let v : Fin ((K - 1) + 1) → ℝ := fun j => Real.sqrt (w (e.symm j) / W_sum)
  have hv_norm : ∑ j : Fin ((K - 1) + 1), (v j) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun k : Fin K => (Real.sqrt (w k / W_sum)) ^ 2)]
    have hsq : ∀ k : Fin K, (Real.sqrt (w k / W_sum)) ^ 2 = w k / W_sum := fun k =>
      Real.sq_sqrt (div_nonneg (hw k) hW.le)
    simp_rw [hsq, ← Finset.sum_div]
    exact div_self hW.ne'
  let P : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => householderPrep v (e i) (e j)
  have hP_u : P ∈ Matrix.unitaryGroup (Fin K) ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp (householderPrep_unitary v hv_norm)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => householderPrep v (e i) k * star (householderPrep v (e j) k))]
    have hij := congrFun₂ h1 (e i) (e j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, e.injective.eq_iff] using hij
  let liftP : Matrix ((Fin K × A) × d) ((Fin K × A) × d) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  have hliftP_u : liftP ∈ Matrix.unitaryGroup ((Fin K × A) × d) ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp hP_u
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨k₁, a₁⟩, x₁⟩ ⟨⟨k₂, a₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftP, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hax : a₁ = a₂ ∧ x₁ = x₂
    · rcases hax with ⟨rfl, rfl⟩
      simp only [and_true]
      have hinner : ∀ k : Fin K,
          ∑ a : A, ∑ z : d,
            (if a₁ = a ∧ x₁ = z then P k₁ k else 0) *
            star (if a₁ = a ∧ x₁ = z then P k₂ k else 0) = P k₁ k * star (P k₂ k) := by
        intro k
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single x₁]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro a _ ha; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm ha]
        · simp
      trans ∑ k : Fin K, P k₁ k * star (P k₂ k)
      · exact Finset.sum_congr rfl fun k _ => hinner k
      · have hk := congrFun₂ h1 k₁ k₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply] using hk
    · have hnot : ¬ ((k₁ = k₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hax ⟨h.1.2, h.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : a₁ = a ∧ x₁ = z
      · have h2 : ¬ (a₂ = a ∧ x₂ = z) := fun h => hax ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hliftP'_u : liftPᴴ ∈ Matrix.unitaryGroup ((Fin K × A) × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change liftPᴴ * (liftPᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hliftP_u
  let sel : Matrix ((Fin K × A) × d) ((Fin K × A) × d) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 then sgn p.1.1 * U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0
  have hsel_u : sel ∈ Matrix.unitaryGroup ((Fin K × A) × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨k₁, a₁⟩, x₁⟩ ⟨⟨k₂, a₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sel, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, true_and, star_mul']
        have hs1 : sgn k₁ * star (sgn k₁) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsgn k₁]; norm_num
        have hpull :
            ∑ a : A, ∑ z : d,
              sgn k₁ * U k₁ (a₁, x₁) (a, z) * (star (sgn k₁) * star (U k₁ (a₂, x₂) (a, z))) =
            (sgn k₁ * star (sgn k₁)) * ∑ a : A, ∑ z : d, U k₁ (a₁, x₁) (a, z) * star (U k₁ (a₂, x₂) (a, z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hpull, hs1, one_mul]
        have hUU := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (hU k₁)) (a₁, x₁) (a₂, x₂)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] using hUU
      · intro k _ hk'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hk']
      · simp
    · have hnot : ¬ ((k₁ = k₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hk h.1.1
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : k₁ = k
      · have h2 : k₂ ≠ k := fun h => hk (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hliftP'_u hsel_u) hliftP_u

open scoped Matrix.Norms.L2Operator in
/-- Exact zero block of `lcuExactBlockEnc`: encodes `∑ k, (w k * sgn k) • zeroBlock (U k)` at
    scale `∑ k, w k` with error `0`. -/
theorem lcuExactBlockEnc_isBlockEncoding {K : ℕ} (hK : 0 < K) [NeZero K]
    {A d : Type} [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k : Fin K, w k)
    {sgn : Fin K → ℂ} (hsgn : ∀ k, ‖sgn k‖ = 1)
    {U : Fin K → Matrix (A × d) (A × d) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (A × d) ℂ) :
    IsBlockEncoding (lcuExactBlockEnc hK w sgn U)
      (∑ k : Fin K, ((w k : ℂ) * sgn k) • zeroBlock (U k)) (∑ k : Fin K, w k) 0 := by
  refine ⟨lcuExactBlockEnc_unitary hK hw hW hsgn hU, ?_⟩
  suffices hzb : ((∑ k : Fin K, w k : ℝ) : ℂ) • zeroBlock (lcuExactBlockEnc hK w sgn U) =
      ∑ k : Fin K, ((w k : ℂ) * sgn k) • zeroBlock (U k) by
    rw [hzb, sub_self, norm_zero]
  let W_sum : ℝ := ∑ k : Fin K, w k
  let e : Fin K ≃ Fin ((K - 1) + 1) := finCongr (Nat.sub_add_cancel hK).symm
  let v : Fin ((K - 1) + 1) → ℝ := fun j => Real.sqrt (w (e.symm j) / W_sum)
  have hv_norm : ∑ j : Fin ((K - 1) + 1), (v j) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun k : Fin K => (Real.sqrt (w k / W_sum)) ^ 2)]
    have hsq : ∀ k : Fin K, (Real.sqrt (w k / W_sum)) ^ 2 = w k / W_sum := fun k =>
      Real.sq_sqrt (div_nonneg (hw k) hW.le)
    simp_rw [hsq, ← Finset.sum_div]
    exact div_self hW.ne'
  have he0 : e 0 = 0 := Fin.ext rfl
  let P : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => householderPrep v (e i) (e j)
  have hP_col0 : ∀ k : Fin K, P k 0 = ((Real.sqrt (w k / W_sum) : ℝ) : ℂ) := by
    intro k
    change householderPrep v (e k) (e 0) = _
    rw [he0, householderPrep_col0 v hv_norm (e k)]
    simp [v]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, zeroBlock_apply]
  change (W_sum : ℂ) * ((Matrix.of fun (p q : (Fin K × A) × d) =>
        if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0)ᴴ *
      (Matrix.of fun (p q : (Fin K × A) × d) =>
        if p.1.1 = q.1.1 then sgn p.1.1 * U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0) *
      (Matrix.of fun (p q : (Fin K × A) × d) =>
        if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0)) ((0, 0), x) ((0, 0), y) = _
  rw [Matrix.mul_assoc]
  have hinner : ∀ (k : Fin K) (a : A) (z : d),
      ((Matrix.of fun (p q : (Fin K × A) × d) =>
          if p.1.1 = q.1.1 then sgn p.1.1 * U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0) *
        (Matrix.of fun (p q : (Fin K × A) × d) =>
          if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0)) ((k, a), z) ((0, 0), y) =
      sgn k * U k (a, z) (0, y) * P k 0 := by
    intro k a z
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (0 : A)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro z' _ hz'; simp [hz']
        · simp
      · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => ?_; simp [ha']
      · simp
    · intro k' _ hk'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hk']
    · simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (0 : A)]
  · rw [Finset.sum_eq_single x]
    · simp only [and_self, ↓reduceIte]
      have h := hinner k 0 x
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type] at h
      rw [h, hP_col0 k, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (w k / W_sum) : ℝ) : ℂ) * ((Real.sqrt (w k / W_sum) : ℝ) : ℂ) =
          (w k : ℂ) / (W_sum : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hw k) hW.le), Complex.ofReal_div]
      have hW_ne : (W_sum : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
      calc (W_sum : ℂ) * (((Real.sqrt (w k / W_sum) : ℝ) : ℂ) * (sgn k * U k (0, x) (0, y) * ((Real.sqrt (w k / W_sum) : ℝ) : ℂ)))
          = (W_sum : ℂ) * (((Real.sqrt (w k / W_sum) : ℝ) : ℂ) * ((Real.sqrt (w k / W_sum) : ℝ) : ℂ)) *
              (sgn k * U k (0, x) (0, y)) := by ring
        _ = (W_sum : ℂ) * ((w k : ℂ) / (W_sum : ℂ)) * (sgn k * U k (0, x) (0, y)) := by rw [hsq]
        _ = (w k : ℂ) * sgn k * U k (0, x) (0, y) := by rw [mul_div_cancel₀ _ hW_ne]; ring
    · intro z _ hz; simp [hz]
    · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun _ _ => ?_; simp [ha]
  · simp

/-! ### Concrete Counter Operators & Keep-Pulse Block Encoding (`app_keep.tex` L221–231) -/

/-- Truncated harmonic counter annihilation operator `a |m⟩ = √(r m) |m - 1⟩` (`a |0⟩ = 0`)
    on levels `0, ..., N` (`app_keep.tex` L22). -/
def keepCounterAnn (r N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun m m' =>
    if m.val + 1 = m'.val then ((Real.sqrt ((r : ℝ) * (m'.val : ℝ)) : ℝ) : ℂ) else 0

/-- Counter `Z = a + a†` operator (`app_keep.tex` L23). -/
def keepCounterZ (r N : ℕ) : HermitianMat (Fin (N + 1)) ℂ :=
  ⟨keepCounterAnn r N + (keepCounterAnn r N)ᴴ, by
    show (keepCounterAnn r N + (keepCounterAnn r N)ᴴ)ᴴ = keepCounterAnn r N + (keepCounterAnn r N)ᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    exact add_comm _ _⟩

/-- Counter `Y = i (a - a†)` operator (`app_keep.tex` L23). -/
def keepCounterY (r N : ℕ) : HermitianMat (Fin (N + 1)) ℂ :=
  ⟨Complex.I • (keepCounterAnn r N - (keepCounterAnn r N)ᴴ), by
    show (Complex.I • (keepCounterAnn r N - (keepCounterAnn r N)ᴴ))ᴴ =
      Complex.I • (keepCounterAnn r N - (keepCounterAnn r N)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]⟩

/-- Concrete decrement unitary on `Qubit × Fin (N + 1)` implementing `a / √(r N)`:
    decrements `m' ↦ (m' - 1) mod (N + 1)` while rotating the ancilla qubit with amplitude
    `√(m' / N)` on `|0⟩ → |0⟩` for `m' > 0` and amplitude `0` at `m' = 0` (`app_keep.tex` L222–223). -/
def keepCounterDecUnitary (N : ℕ) : Matrix (Qubit × Fin (N + 1)) (Qubit × Fin (N + 1)) ℂ :=
  Matrix.of fun p q =>
    if (p.2.val + 1) % (N + 1) = q.2.val then
      padRotMat (if q.2.val = 0 then 0 else Real.sqrt ((q.2.val : ℝ) / (N : ℝ))) p.1 q.1
    else 0

lemma keepCounterDecUnitary_unitary {N : ℕ} (hN : 0 < N) :
    keepCounterDecUnitary N ∈ Matrix.unitaryGroup (Qubit × Fin (N + 1)) ℂ := by
  have hdec_bij : ∀ m : Fin (N + 1), ∃! m' : Fin (N + 1), (m.val + 1) % (N + 1) = m'.val := by
    intro m
    refine ⟨⟨(m.val + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩, rfl, ?_⟩
    intro m' hm'; exact Fin.ext hm'.symm
  have hdec_inj : ∀ m₁ m₂ : Fin (N + 1), (m₁.val + 1) % (N + 1) = (m₂.val + 1) % (N + 1) → m₁ = m₂ := by
    intro m₁ m₂ h
    apply Fin.ext
    by_cases h1 : m₁.val + 1 < N + 1 <;> by_cases h2 : m₂.val + 1 < N + 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have hm2 : m₂.val = N := by omega
      rw [Nat.mod_eq_of_lt h1, hm2, Nat.mod_self] at h; omega
    · have hm1 : m₁.val = N := by omega
      rw [Nat.mod_eq_of_lt h2, hm1, Nat.mod_self] at h; omega
    · omega
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepCounterDecUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  let target : Fin (N + 1) := ⟨(m₁.val + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [and_true]
    rw [Finset.sum_comm, Finset.sum_eq_single target]
    · simp only [target, ↓reduceIte]
      set c : ℝ := if target.val = 0 then 0 else Real.sqrt ((target.val : ℝ) / (N : ℝ))
      have hc0 : 0 ≤ c := by dsimp only [c]; split_ifs <;> positivity
      have hc1 : c ≤ 1 := by
        dsimp only [c]; split_ifs
        · exact zero_le_one
        · rw [Real.sqrt_le_one, div_le_one (Nat.cast_pos.mpr hN)]
          exact_mod_cast Nat.le_of_lt_succ target.isLt
      have hR := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (padRotMat_unitary hc0 hc1)) q₁ q₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, c] using hR
    · intro m' _ hm'
      have hne : (m₁.val + 1) % (N + 1) ≠ m'.val := fun h => hm' (Fin.ext h.symm)
      refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · simp
  · simp only [hm, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun m' _ => ?_
    by_cases h1 : (m₁.val + 1) % (N + 1) = m'.val
    · have h2 : (m₂.val + 1) % (N + 1) ≠ m'.val := fun h => hm (hdec_inj m₁ m₂ (h1.trans h.symm))
      simp [h1, h2]
    · simp [h1]

open scoped Matrix.Norms.L2Operator in
/-- Exact block encoding of `keepCounterAnn r N` at scale `√(r N)` with 1 ancilla qubit (`app_keep.tex` L222–223). -/
theorem keepCounterDecUnitary_isBlockEncoding {r N : ℕ} (hN : 0 < N) :
    IsBlockEncoding (keepCounterDecUnitary N) (keepCounterAnn r N)
      (Real.sqrt ((r : ℝ) * (N : ℝ))) 0 := by
  refine ⟨keepCounterDecUnitary_unitary hN, ?_⟩
  suffices hzb : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterDecUnitary N) =
      keepCounterAnn r N by
    rw [hzb, sub_self, norm_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext m m'
  simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, keepCounterDecUnitary, keepCounterAnn,
    Matrix.of_apply, padRotMat, Matrix.cons_val_zero]
  by_cases hlt : m.val + 1 = m'.val
  · have hmod : (m.val + 1) % (N + 1) = m'.val := by
      rw [hlt, Nat.mod_eq_of_lt m'.isLt]
    have hm'0 : m'.val ≠ 0 := by omega
    rw [ite_true_eq hmod, ite_true_eq hlt, ite_false_eq hm'0]
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp [hNpos.ne']
  · by_cases hmod : (m.val + 1) % (N + 1) = m'.val
    · have hm'0 : m'.val = 0 := by
        by_cases h : m.val + 1 < N + 1
        · rw [Nat.mod_eq_of_lt h] at hmod; exact (hlt hmod).elim
        · have hmN : m.val = N := by omega
          rw [hmN, Nat.mod_self] at hmod; omega
      rw [ite_true_eq hmod, ite_true_eq hm'0, ite_false_eq hlt]; simp
    · rw [ite_false_eq hmod, ite_false_eq hlt]; simp

/-- Exact block encoding of `keepCounterZ r N = a + a†` at scale `2 √(r N)`. -/
def keepCounterZUnitary (N : ℕ) :
    Matrix ((Fin 2 × Qubit) × Fin (N + 1)) ((Fin 2 × Qubit) × Fin (N + 1)) ℂ :=
  lcuExactBlockEnc (K := 2) (by norm_num) (fun _ => 1) (fun _ => 1)
    (fun k => if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ)

/-- Exact block encoding of `keepCounterY r N = i (a - a†)` at scale `2 √(r N)`. -/
def keepCounterYUnitary (N : ℕ) :
    Matrix ((Fin 2 × Qubit) × Fin (N + 1)) ((Fin 2 × Qubit) × Fin (N + 1)) ℂ :=
  lcuExactBlockEnc (K := 2) (by norm_num) (fun _ => 1)
    (fun k => if k.val = 0 then Complex.I else -Complex.I)
    (fun k => if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ)

open scoped Matrix.Norms.L2Operator in
theorem keepCounterZUnitary_isBlockEncoding {r N : ℕ} (hN : 0 < N) :
    IsBlockEncoding (keepCounterZUnitary N) (keepCounterZ r N).mat
      (2 * Real.sqrt ((r : ℝ) * (N : ℝ))) 0 := by
  have hdec := keepCounterDecUnitary_isBlockEncoding (r := r) hN
  have hU2 : ∀ k : Fin 2, (if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ) ∈
      Matrix.unitaryGroup (Qubit × Fin (N + 1)) ℂ := fun k => by
    fin_cases k
    · exact hdec.1
    · exact hdec.conjTranspose.1
  have hlcu := lcuExactBlockEnc_isBlockEncoding (K := 2) (by norm_num)
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by norm_num)
    (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one) hU2
  have hscaled := hlcu.smul_nonneg (Real.sqrt_nonneg ((r : ℝ) * (N : ℝ)))
  have hsc : Real.sqrt ((r : ℝ) * (N : ℝ)) * ∑ _k : Fin 2, (1 : ℝ) =
      2 * Real.sqrt ((r : ℝ) * (N : ℝ)) := by simp; ring
  have hmat : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin 2, (((1 : ℝ) : ℂ) * 1) • zeroBlock (if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ) =
      (keepCounterZ r N).mat := by
    have hzb : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterDecUnitary N) =
        keepCounterAnn r N := by
      have h0 := norm_le_zero_iff.mp hdec.2
      exact (sub_eq_zero.mp h0).symm
    have hzb' : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterDecUnitary N)ᴴ =
        (keepCounterAnn r N)ᴴ := by
      rw [zeroBlock_conjTranspose, ← hzb, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Complex.ofReal_one, mul_one,
      one_smul, smul_add, hzb, hzb']
    rfl
  rw [hmat, hsc, mul_zero] at hscaled
  exact hscaled

open scoped Matrix.Norms.L2Operator in
theorem keepCounterYUnitary_isBlockEncoding {r N : ℕ} (hN : 0 < N) :
    IsBlockEncoding (keepCounterYUnitary N) (keepCounterY r N).mat
      (2 * Real.sqrt ((r : ℝ) * (N : ℝ))) 0 := by
  have hdec := keepCounterDecUnitary_isBlockEncoding (r := r) hN
  have hU2 : ∀ k : Fin 2, (if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ) ∈
      Matrix.unitaryGroup (Qubit × Fin (N + 1)) ℂ := fun k => by
    fin_cases k
    · exact hdec.1
    · exact hdec.conjTranspose.1
  have hlcu := lcuExactBlockEnc_isBlockEncoding (K := 2) (by norm_num)
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by norm_num)
    (sgn := fun k : Fin 2 => if k.val = 0 then Complex.I else -Complex.I)
    (fun k => by fin_cases k <;> simp) hU2
  have hscaled := hlcu.smul_nonneg (Real.sqrt_nonneg ((r : ℝ) * (N : ℝ)))
  have hsc : Real.sqrt ((r : ℝ) * (N : ℝ)) * ∑ _k : Fin 2, (1 : ℝ) =
      2 * Real.sqrt ((r : ℝ) * (N : ℝ)) := by simp; ring
  have hmat : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin 2, (((1 : ℝ) : ℂ) * (if k.val = 0 then Complex.I else -Complex.I)) •
        zeroBlock (if k.val = 0 then keepCounterDecUnitary N else (keepCounterDecUnitary N)ᴴ) =
      (keepCounterY r N).mat := by
    have hzb : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterDecUnitary N) =
        keepCounterAnn r N := by
      have h0 := norm_le_zero_iff.mp hdec.2
      exact (sub_eq_zero.mp h0).symm
    have hzb' : ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterDecUnitary N)ᴴ =
        (keepCounterAnn r N)ᴴ := by
      rw [zeroBlock_conjTranspose, ← hzb, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Complex.ofReal_one, one_mul,
      neg_smul, smul_comm ((Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ), ← sub_eq_add_neg, ← smul_sub]
    rw [smul_sub, hzb, hzb']
    rfl
  rw [hmat, hsc, mul_zero] at hscaled
  exact hscaled

/-- Lift a single-copy matrix `M` on `d` to register `k : Fin B` of `Fin B → d`. -/
def liftRegMat {B : ℕ} {d : Type} [DecidableEq d] (k : Fin B) (M : Matrix d d ℂ) :
    Matrix (Fin B → d) (Fin B → d) ℂ :=
  Matrix.of fun x y => if ∀ l : Fin B, l ≠ k → x l = y l then M (x k) (y k) else 0

/-- Lift a block encoding `U` on `A × d` to act on register `k : Fin B` of `Fin B → d`. -/
def liftRegBlockEnc {B : ℕ} {A d : Type} [DecidableEq d]
    (k : Fin B) (U : Matrix (A × d) (A × d) ℂ) :
    Matrix (A × (Fin B → d)) (A × (Fin B → d)) ℂ :=
  Matrix.of fun p q =>
    if ∀ l : Fin B, l ≠ k → p.2 l = q.2 l then U (p.1, p.2 k) (q.1, q.2 k) else 0

lemma liftRegBlockEnc_unitary {B : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d] (k : Fin B)
    {U : Matrix (A × d) (A × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    liftRegBlockEnc k U ∈ Matrix.unitaryGroup (A × (Fin B → d)) ℂ := by
  have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftRegBlockEnc, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hother : ∀ l : Fin B, l ≠ k → x₁ l = x₂ l
  · have hsum_z : ∀ a : A,
        ∑ z : Fin B → d,
          (if ∀ l, l ≠ k → x₁ l = z l then U (a₁, x₁ k) (a, z k) else 0) *
          star (if ∀ l, l ≠ k → x₂ l = z l then U (a₂, x₂ k) (a, z k) else 0) =
        ∑ c : d, U (a₁, x₁ k) (a, c) * star (U (a₂, x₂ k) (a, c)) := by
      intro a
      rw [← Finset.sum_subset (Finset.filter_subset (fun z : Fin B → d => ∀ l, l ≠ k → x₁ l = z l) Finset.univ)]
      · refine Finset.sum_bij (fun z _ => z k) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z₁ hz₁ z₂ hz₂ hzk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          funext l
          by_cases hlk : l = k
          · subst hlk; exact hzk
          · exact (hz₁ l hlk).symm.trans (hz₂ l hlk)
        · intro c _
          refine ⟨Function.update x₁ k c, ?_, Function.update_self k c x₁⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro l hlk; simp [Function.update_of_ne hlk]
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hz2 : ∀ l, l ≠ k → x₂ l = z l := fun l hlk => (hother l hlk).symm.trans (hz l hlk)
          rw [ite_true_eq hz, ite_true_eq hz2]
      · intro z _ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [ite_false_eq hz, zero_mul]
    simp_rw [hsum_z]
    have hUxy := congrFun₂ hUU (a₁, x₁ k) (a₂, x₂ k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hUxy
    rw [hUxy]
    have hiff : (a₁ = a₂ ∧ x₁ k = x₂ k) ↔ (a₁ = a₂ ∧ x₁ = x₂) := by
      constructor
      · rintro ⟨ha, hk⟩; refine ⟨ha, funext fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; exact hk
        · exact hother l hlk
      · rintro ⟨ha, hx⟩; subst hx; exact ⟨ha, rfl⟩
    by_cases h : a₁ = a₂ ∧ x₁ = x₂ <;> simp [hiff, h]
  · have hne : ¬ (a₁ = a₂ ∧ x₁ = x₂) := fun h => hother (by rw [h.2]; intro _ _; rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ l, l ≠ k → x₁ l = z l
    · have h2 : ¬ ∀ l, l ≠ k → x₂ l = z l := fun h =>
        hother fun l hlk => (h1 l hlk).trans (h l hlk).symm
      rw [ite_true_eq h1, ite_false_eq h2, star_zero, mul_zero]
    · rw [ite_false_eq h1, zero_mul]

lemma liftRegBlockEnc_zeroBlock {B : ℕ} {A d : Type} [Zero A] [DecidableEq d]
    (k : Fin B) (U : Matrix (A × d) (A × d) ℂ) :
    zeroBlock (liftRegBlockEnc k U) = liftRegMat k (zeroBlock U) := by
  ext x y; rfl

lemma liftRegMat_mul {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin B) (M₁ M₂ : Matrix d d ℂ) :
    liftRegMat k M₁ * liftRegMat k M₂ = liftRegMat k (M₁ * M₂) := by
  ext x y
  simp only [Matrix.mul_apply, liftRegMat, Matrix.of_apply]
  by_cases hother : ∀ l : Fin B, l ≠ k → x l = y l
  · rw [ite_true_eq hother]
    rw [← Finset.sum_subset (Finset.filter_subset (fun z : Fin B → d => ∀ l, l ≠ k → x l = z l) Finset.univ)]
    · refine Finset.sum_bij (fun z _ => z k) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ hzk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        funext l
        by_cases hlk : l = k
        · subst hlk; exact hzk
        · exact (hz₁ l hlk).symm.trans (hz₂ l hlk)
      · intro c _
        refine ⟨Function.update x k c, ?_, Function.update_self k c x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro l hlk; simp [Function.update_of_ne hlk]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hz2 : ∀ l, l ≠ k → z l = y l := fun l hlk => (hz l hlk).symm.trans (hother l hlk)
        rw [ite_true_eq hz, ite_true_eq hz2]
    · intro z _ hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [ite_false_eq hz, zero_mul]
  · rw [ite_false_eq hother]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ l, l ≠ k → x l = z l
    · have h2 : ¬ ∀ l, l ≠ k → z l = y l := fun h => hother fun l hlk => (h1 l hlk).trans (h l hlk)
      rw [ite_true_eq h1, ite_false_eq h2, mul_zero]
    · rw [ite_false_eq h1, zero_mul]

lemma liftRegMat_hermitian {B : ℕ} {d : Type} [DecidableEq d]
    (k : Fin B) {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    (liftRegMat k M).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftRegMat, Matrix.of_apply]
  have hiff : (∀ l : Fin B, l ≠ k → y l = x l) ↔ (∀ l : Fin B, l ≠ k → x l = y l) :=
    ⟨fun h l hlk => (h l hlk).symm, fun h l hlk => (h l hlk).symm⟩
  by_cases h : ∀ l : Fin B, l ≠ k → x l = y l
  · have hyx : ∀ l : Fin B, l ≠ k → y l = x l := hiff.mpr h
    rw [ite_true_eq hyx, ite_true_eq h]
    have hxy := congrFun₂ hM.eq (x k) (y k)
    simpa [Matrix.conjTranspose_apply] using hxy
  · have hyx : ¬ ∀ l : Fin B, l ≠ k → y l = x l := fun h' => h (hiff.mp h')
    rw [ite_false_eq hyx, ite_false_eq h, star_zero]

open scoped Matrix.Norms.L2Operator in
/-- Polymorphic clean-workspace Hamiltonian simulation (`lem:clean-sim`) for an arbitrary finite
    ancilla type `A` with `Zero A`, directly combining `taylorLCUUnitary`, `oblivious_aa_cubic_block`,
    `clean_step_vec_error`, and `clean_iter_vec_error` from `WUP.BlockEncoding`. -/
theorem clean_sim_general_anc {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (hU : U_A ∈ Matrix.unitaryGroup (A × d) ℂ)
    (H : HermitianMat d ℂ) (hH : zeroBlock U_A = H.mat)
    (t : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let r : ℕ := max 1 ⌈2 * |t|⌉₊
    let m : ℕ := ⌈2 * Real.logb 2 (4 * (r : ℝ) / ξ)⌉₊
    let V := cleanSimUnitary U_A t r m
    V ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ ∧
    ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
      (ψ : EuclideanSpace ℂ (d × ref)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H t)) ψ)‖ ≤ ξ := by
  intro r m V
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_norm : ‖H.mat‖ ≤ 1 := by rw [← hH]; exact zeroBlock_norm_le_one hU
  let x : ℝ := t / (r : ℝ)
  have hx : |x| ≤ 1 / 2 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hceil : 2 * |t| ≤ (r : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right 1 ⌈2 * |t|⌉₊))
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
  have hblock : ‖zeroBlock Vstep - unitaryEvol H x‖ ≤ 8 * (2 : ℝ) ^ (-(m : ℤ)) := by
    have h5 := (hoaa.2.2.2 m htrunc).1
    have h58 := (hoaa.2.2.2 m htrunc).2
    exact h5.trans h58
  have h16_le : 16 * (2 : ℝ) ^ (-(m : ℤ)) ≤ (ξ / (r : ℝ)) ^ 2 := by
    have hm_ge : 2 * Real.logb 2 (4 * (r : ℝ) / ξ) ≤ (m : ℝ) := Nat.le_ceil _
    have hpos : 0 < 4 * (r : ℝ) / ξ := by positivity
    have hpow_le : (4 * (r : ℝ) / ξ) ^ 2 ≤ (2 : ℝ) ^ m := by
      have hbase : (4 * (r : ℝ) / ξ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (4 * (r : ℝ) / ξ)) := by
        rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
      rw [hbase, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
    rw [_root_.zpow_neg, zpow_natCast]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [mul_inv_le_iff₀ h2m_pos]
    have hsq : (ξ / (r : ℝ)) ^ 2 * (4 * (r : ℝ) / ξ) ^ 2 = 16 := by
      field_simp [hξ0.ne', hr_pos.ne']; ring
    calc (16 : ℝ) = (ξ / (r : ℝ)) ^ 2 * (4 * (r : ℝ) / ξ) ^ 2 := hsq.symm
      _ ≤ (ξ / (r : ℝ)) ^ 2 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
  have hUx_pow : (unitaryEvol H x) ^ r = unitaryEvol H t := by
    have hpow : ∀ k : ℕ, (unitaryEvol H x) ^ k = unitaryEvol H ((k : ℝ) * x) := by
      intro k
      induction k with
      | zero => simp [unitaryEvol_zero]
      | succ k ih => rw [pow_succ, ih, ← unitaryEvol_add]; congr 1; push_cast; ring
    rw [hpow r]; congr 1; dsimp only [x]; exact mul_div_cancel₀ t hr_pos.ne'
  refine ⟨hV_u, ?_⟩
  intro ref _ _ ψ hψ
  have hstep1 : ∀ (v : EuclideanSpace ℂ (d × ref)), ‖v‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean v) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H x)) v)‖ ≤
      ξ / (r : ℝ) := by
    intro v hv
    have hsq := clean_step_vec_error (ref := ref) hVstep_u hUx_u hblock v hv
    have h2_le : 2 * (8 * (2 : ℝ) ^ (-(m : ℤ))) ≤ (ξ / (r : ℝ)) ^ 2 := by linarith only [h16_le]
    have hsq' := hsq.trans h2_le
    have hnn : 0 ≤ ξ / (r : ℝ) := div_nonneg hξ0.le hr_pos.le
    have hvn := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean v) -
      embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol H x)) v))
    nlinarith only [hsq', hnn, hvn]
  have hiter := clean_iter_vec_error hVstep_u hUx_u hstep1 r ψ hψ
  rw [hUx_pow, mul_div_cancel₀ ξ hr_pos.ne'] at hiter
  exact hiter

/-- Product Hilbert space for one retained-batch keep pulse (`app_keep.tex` L43–48):
    `(newLayer, oldLayer, data)` where each counter layer holds `M` counters in `Fin (N + 1)`
    and `data` holds `B` registers of type `d`. -/
abbrev KeepPulseSpace (M N B : ℕ) (d : Type) : Type :=
  (Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)) × (Fin B → d)

/-- Register average `A_i = B⁻¹ ∑_k S_i^{(k)}` (`app_keep.tex` L13). -/
def keepAvgA {B : ℕ} {d : Type} [DecidableEq d] (S : HermitianMat d ℂ) :
    HermitianMat (Fin B → d) ℂ :=
  ⟨((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k S.mat, by
    show (((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k S.mat)ᴴ =
      ((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k S.mat
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => (liftRegMat_hermitian k S.H).eq⟩

/-- Register squared average `D_i = B⁻¹ ∑_k (S_i^{(k)})^2` (`app_keep.tex` L14). -/
def keepAvgD {B : ℕ} {d : Type} [Fintype d] [DecidableEq d] (S : HermitianMat d ℂ) :
    HermitianMat (Fin B → d) ℂ :=
  ⟨((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k (S.mat * S.mat), by
    show (((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k (S.mat * S.mat))ᴴ =
      ((B : ℝ)⁻¹ : ℂ) • ∑ k : Fin B, liftRegMat k (S.mat * S.mat)
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ =>
      (liftRegMat_hermitian k (by
        show (S.mat * S.mat)ᴴ = S.mat * S.mat
        rw [Matrix.conjTranspose_mul, S.H.eq])).eq⟩

/-- Tensor a counter operator `C` on `i`-th counter of the new layer with `M` on the data registers. -/
def liftNewCounterData {M N B : ℕ} {d : Type} [DecidableEq d]
    (i : Fin M) (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (D_mat : Matrix (Fin B → d) (Fin B → d) ℂ) :
    Matrix (KeepPulseSpace M N B d) (KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q =>
    if (∀ l : Fin M, l ≠ i → p.1 l = q.1 l) ∧ p.2.1 = q.2.1 then
      C (p.1 i) (q.1 i) * D_mat p.2.2 q.2.2
    else 0

/-- Tensor a counter operator `C` on `i`-th counter of the old layer with `M` on the data registers. -/
def liftOldCounterData {M N B : ℕ} {d : Type} [DecidableEq d]
    (i : Fin M) (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (D_mat : Matrix (Fin B → d) (Fin B → d) ℂ) :
    Matrix (KeepPulseSpace M N B d) (KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ (∀ l : Fin M, l ≠ i → p.2.1 l = q.2.1 l) then
      C (p.2.1 i) (q.2.1 i) * D_mat p.2.2 q.2.2
    else 0

/-- Lift an operator `D_mat` purely on the data registers `Fin B → d` into `KeepPulseSpace`. -/
def liftPureData {M N B : ℕ} {d : Type}
    (D_mat : Matrix (Fin B → d) (Fin B → d) ℂ) :
    Matrix (KeepPulseSpace M N B d) (KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then D_mat p.2.2 q.2.2 else 0

/-- Concrete retained-batch pulse Hamiltonian `eq:keep-pulse` (`app_keep.tex` L47):
    `H_j = β_j ∑_i (Z_{ji} + Y_{j-1, i}) A_i - β_j^2 ∑_i D_i`. -/
def keepPulseH {M N B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (r : ℕ) (β_j : ℝ) (S : Fin M → HermitianMat d ℂ) :
    HermitianMat (KeepPulseSpace M N B d) ℂ :=
  let mat : Matrix (KeepPulseSpace M N B d) (KeepPulseSpace M N B d) ℂ :=
    ∑ i : Fin M,
      ((β_j : ℂ) • liftNewCounterData i (keepCounterZ r N).mat (keepAvgA (B := B) (S i)).mat +
       (β_j : ℂ) • liftOldCounterData i (keepCounterY r N).mat (keepAvgA (B := B) (S i)).mat -
       ((β_j ^ 2 : ℝ) : ℂ) • liftPureData (M := M) (N := N) (keepAvgD (B := B) (S i)).mat)
  ⟨mat, by
    have hNew : ∀ i : Fin M, (liftNewCounterData (M := M) (N := N) (B := B) i
        (keepCounterZ r N).mat (keepAvgA (B := B) (S i)).mat).IsHermitian := by
      intro i; ext p q
      simp only [Matrix.conjTranspose_apply, liftNewCounterData, Matrix.of_apply]
      have hiff : ((∀ l, l ≠ i → q.1 l = p.1 l) ∧ q.2.1 = p.2.1) ↔
          ((∀ l, l ≠ i → p.1 l = q.1 l) ∧ p.2.1 = q.2.1) :=
        ⟨fun ⟨h1, h2⟩ => ⟨fun l h => (h1 l h).symm, h2.symm⟩,
         fun ⟨h1, h2⟩ => ⟨fun l h => (h1 l h).symm, h2.symm⟩⟩
      by_cases h : (∀ l, l ≠ i → p.1 l = q.1 l) ∧ p.2.1 = q.2.1
      · have h' := hiff.mpr h
        rw [ite_true_eq h', ite_true_eq h, star_mul']
        have hZ := congrFun₂ (keepCounterZ r N).H.eq (p.1 i) (q.1 i)
        have hA := congrFun₂ (keepAvgA (B := B) (S i)).H.eq p.2.2 q.2.2
        simp only [Matrix.conjTranspose_apply] at hZ hA
        rw [hZ, hA, mul_comm]
      · have h' : ¬ ((∀ l, l ≠ i → q.1 l = p.1 l) ∧ q.2.1 = p.2.1) := fun hc => h (hiff.mp hc)
        rw [ite_false_eq h', ite_false_eq h, star_zero]
    have hOld : ∀ i : Fin M, (liftOldCounterData (M := M) (N := N) (B := B) i
        (keepCounterY r N).mat (keepAvgA (B := B) (S i)).mat).IsHermitian := by
      intro i; ext p q
      simp only [Matrix.conjTranspose_apply, liftOldCounterData, Matrix.of_apply]
      have hiff : (q.1 = p.1 ∧ ∀ l, l ≠ i → q.2.1 l = p.2.1 l) ↔
          (p.1 = q.1 ∧ ∀ l, l ≠ i → p.2.1 l = q.2.1 l) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun l h => (h2 l h).symm⟩,
         fun ⟨h1, h2⟩ => ⟨h1.symm, fun l h => (h2 l h).symm⟩⟩
      by_cases h : p.1 = q.1 ∧ ∀ l, l ≠ i → p.2.1 l = q.2.1 l
      · have h' := hiff.mpr h
        rw [ite_true_eq h', ite_true_eq h, star_mul']
        have hY := congrFun₂ (keepCounterY r N).H.eq (p.2.1 i) (q.2.1 i)
        have hA := congrFun₂ (keepAvgA (B := B) (S i)).H.eq p.2.2 q.2.2
        simp only [Matrix.conjTranspose_apply] at hY hA
        rw [hY, hA, mul_comm]
      · have h' : ¬ (q.1 = p.1 ∧ ∀ l, l ≠ i → q.2.1 l = p.2.1 l) := fun hc => h (hiff.mp hc)
        rw [ite_false_eq h', ite_false_eq h, star_zero]
    have hDat : ∀ i : Fin M, (liftPureData (M := M) (N := N)
        (keepAvgD (B := B) (S i)).mat).IsHermitian := by
      intro i; ext p q
      simp only [Matrix.conjTranspose_apply, liftPureData, Matrix.of_apply]
      have hiff : (q.1 = p.1 ∧ q.2.1 = p.2.1) ↔ (p.1 = q.1 ∧ p.2.1 = q.2.1) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
      · have h' := hiff.mpr h
        rw [ite_true_eq h', ite_true_eq h]
        have hD := congrFun₂ (keepAvgD (B := B) (S i)).H.eq p.2.2 q.2.2
        simpa [Matrix.conjTranspose_apply] using hD
      · have h' : ¬ (q.1 = p.1 ∧ q.2.1 = p.2.1) := fun hc => h (hiff.mp hc)
        rw [ite_false_eq h', ite_false_eq h, star_zero]
    show matᴴ = mat
    dsimp only [mat]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, (hNew i).eq, (hOld i).eq, (hDat i).eq]⟩

/-- Unitary lifting a counter block-encoding unitary `U_C` (on `A_C × Fin (N + 1)`) and a data
    block-encoding unitary `U_D` (on `A_D × (Fin B → d)`) onto counter `i` of the new layer + data. -/
def keepNewTermUnitary {M N B : ℕ} {A_C A_D d : Type} [DecidableEq d]
    (i : Fin M)
    (U_C : Matrix (A_C × Fin (N + 1)) (A_C × Fin (N + 1)) ℂ)
    (U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ) :
    Matrix ((A_C × A_D) × KeepPulseSpace M N B d) ((A_C × A_D) × KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q =>
    if (∀ l : Fin M, l ≠ i → p.2.1 l = q.2.1 l) ∧ p.2.2.1 = q.2.2.1 then
      U_C (p.1.1, p.2.1 i) (q.1.1, q.2.1 i) * U_D (p.1.2, p.2.2.2) (q.1.2, q.2.2.2)
    else 0

/-- Unitary lifting `U_C` onto counter `i` of the old layer + `U_D` on data. -/
def keepOldTermUnitary {M N B : ℕ} {A_C A_D d : Type} [DecidableEq d]
    (i : Fin M)
    (U_C : Matrix (A_C × Fin (N + 1)) (A_C × Fin (N + 1)) ℂ)
    (U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ) :
    Matrix ((A_C × A_D) × KeepPulseSpace M N B d) ((A_C × A_D) × KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q =>
    if p.2.1 = q.2.1 ∧ (∀ l : Fin M, l ≠ i → p.2.2.1 l = q.2.2.1 l) then
      U_C (p.1.1, p.2.2.1 i) (q.1.1, q.2.2.1 i) * U_D (p.1.2, p.2.2.2) (q.1.2, q.2.2.2)
    else 0

/-- Unitary lifting `U_D` purely on data (identity on `A_C` and both counter layers). -/
def keepDataTermUnitary {M N B : ℕ} {A_C A_D d : Type} [DecidableEq A_C]
    (U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ) :
    Matrix ((A_C × A_D) × KeepPulseSpace M N B d) ((A_C × A_D) × KeepPulseSpace M N B d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 then
      U_D (p.1.2, p.2.2.2) (q.1.2, q.2.2.2)
    else 0

private lemma keepNewTermUnitary_unitary {M N B : ℕ} {A_C A_D d : Type}
    [Fintype A_C] [DecidableEq A_C] [Fintype A_D] [DecidableEq A_D] [Fintype d] [DecidableEq d]
    (i : Fin M)
    {U_C : Matrix (A_C × Fin (N + 1)) (A_C × Fin (N + 1)) ℂ}
    (hC : U_C ∈ Matrix.unitaryGroup (A_C × Fin (N + 1)) ℂ)
    {U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ}
    (hD : U_D ∈ Matrix.unitaryGroup (A_D × (Fin B → d)) ℂ) :
    keepNewTermUnitary i U_C U_D ∈ Matrix.unitaryGroup ((A_C × A_D) × KeepPulseSpace M N B d) ℂ := by
  have hCC := (Matrix.mem_unitaryGroup_iff).mp hC
  have hDD := (Matrix.mem_unitaryGroup_iff).mp hD
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨ac₁, ad₁⟩, l₁, o₁, x₁⟩ ⟨⟨ac₂, ad₂⟩, l₂, o₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepNewTermUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hother : (∀ l : Fin M, l ≠ i → l₁ l = l₂ l) ∧ o₁ = o₂
  · rcases hother with ⟨hl, rfl⟩
    have hsum_o : ∀ (ac : A_C) (ad : A_D) (l : Fin M → Fin (N + 1)),
        ∑ o : Fin M → Fin (N + 1), ∑ x : Fin B → d,
          (if (∀ j, j ≠ i → l₁ j = l j) ∧ o₁ = o then U_C (ac₁, l₁ i) (ac, l i) * U_D (ad₁, x₁) (ad, x) else 0) *
          star (if (∀ j, j ≠ i → l₂ j = l j) ∧ o₁ = o then U_C (ac₂, l₂ i) (ac, l i) * U_D (ad₂, x₂) (ad, x) else 0) =
        ∑ x : Fin B → d,
          (if ∀ j, j ≠ i → l₁ j = l j then U_C (ac₁, l₁ i) (ac, l i) * U_D (ad₁, x₁) (ad, x) else 0) *
          star (if ∀ j, j ≠ i → l₂ j = l j then U_C (ac₂, l₂ i) (ac, l i) * U_D (ad₂, x₂) (ad, x) else 0) := by
      intro ac ad l
      rw [Finset.sum_eq_single o₁]
      · simp
      · intro o _ ho; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm ho]
      · simp
    simp_rw [hsum_o]
    have hsum_l : ∀ ac ad,
        ∑ l : Fin M → Fin (N + 1), ∑ x : Fin B → d,
          (if ∀ j, j ≠ i → l₁ j = l j then U_C (ac₁, l₁ i) (ac, l i) * U_D (ad₁, x₁) (ad, x) else 0) *
          star (if ∀ j, j ≠ i → l₂ j = l j then U_C (ac₂, l₂ i) (ac, l i) * U_D (ad₂, x₂) (ad, x) else 0) =
        (∑ m : Fin (N + 1), U_C (ac₁, l₁ i) (ac, m) * star (U_C (ac₂, l₂ i) (ac, m))) *
        (∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x))) := by
      intro ac ad
      rw [← Finset.sum_subset (Finset.filter_subset (fun l : Fin M → Fin (N + 1) => ∀ j, j ≠ i → l₁ j = l j) Finset.univ)]
      · rw [Finset.sum_mul]
        refine Finset.sum_bij (fun l _ => l i) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          funext j
          by_cases hji : j = i
          · subst hji; exact hi
          · exact (ha₁ j hji).symm.trans (ha₂ j hji)
        · intro m _
          refine ⟨Function.update l₁ i m, ?_, Function.update_self i m l₁⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hji; simp [Function.update_of_ne hji]
        · intro l hl'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
          have hl2 : ∀ j, j ≠ i → l₂ j = l j := fun j hji => (hl j hji).symm.trans (hl' j hji)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ite_true_eq hl', ite_true_eq hl2, star_mul']; ring
      · intro l _ hl'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
        refine Finset.sum_eq_zero fun _ _ => ?_; rw [ite_false_eq hl', zero_mul]
    simp_rw [hsum_l]
    have hfactor :
        (∑ ac : A_C, ∑ ad : A_D,
          (∑ m : Fin (N + 1), U_C (ac₁, l₁ i) (ac, m) * star (U_C (ac₂, l₂ i) (ac, m))) *
          (∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x)))) =
        (∑ ac : A_C, ∑ m : Fin (N + 1), U_C (ac₁, l₁ i) (ac, m) * star (U_C (ac₂, l₂ i) (ac, m))) *
        (∑ ad : A_D, ∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ac _ => (Finset.mul_sum _ _ _).symm
    rw [hfactor]
    have hCxy := congrFun₂ hCC (ac₁, l₁ i) (ac₂, l₂ i)
    have hDxy := congrFun₂ hDD (ad₁, x₁) (ad₂, x₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hCxy hDxy
    rw [hCxy, hDxy]
    have hiff : (l₁ i = l₂ i) ↔ (l₁ = l₂) := by
      constructor
      · intro hi; funext j
        by_cases hji : j = i
        · subst hji; exact hi
        · exact hl j hji
      · intro h; subst h; rfl
    by_cases h1 : ac₁ = ac₂ <;> by_cases h2 : ad₁ = ad₂ <;> by_cases h3 : l₁ = l₂ <;>
      by_cases h4 : x₁ = x₂ <;> simp [hiff, h1, h2, h3, h4]
  · have hne : ¬ ((ac₁ = ac₂ ∧ ad₁ = ad₂) ∧ l₁ = l₂ ∧ o₁ = o₂ ∧ x₁ = x₂) :=
      fun h => hother ⟨by rw [h.2.1]; intro _ _; rfl, h.2.2.1⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : (∀ j, j ≠ i → l₁ j = l j) ∧ o₁ = o
    · have h2 : ¬ ((∀ j, j ≠ i → l₂ j = l j) ∧ o₂ = o) := fun h =>
        hother ⟨fun j hji => (h1.1 j hji).trans (h.1 j hji).symm, h1.2.trans h.2.symm⟩
      simp [h1, h2]
    · simp [h1]

private lemma keepOldTermUnitary_unitary {M N B : ℕ} {A_C A_D d : Type}
    [Fintype A_C] [DecidableEq A_C] [Fintype A_D] [DecidableEq A_D] [Fintype d] [DecidableEq d]
    (i : Fin M)
    {U_C : Matrix (A_C × Fin (N + 1)) (A_C × Fin (N + 1)) ℂ}
    (hC : U_C ∈ Matrix.unitaryGroup (A_C × Fin (N + 1)) ℂ)
    {U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ}
    (hD : U_D ∈ Matrix.unitaryGroup (A_D × (Fin B → d)) ℂ) :
    keepOldTermUnitary i U_C U_D ∈ Matrix.unitaryGroup ((A_C × A_D) × KeepPulseSpace M N B d) ℂ := by
  have hCC := (Matrix.mem_unitaryGroup_iff).mp hC
  have hDD := (Matrix.mem_unitaryGroup_iff).mp hD
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨ac₁, ad₁⟩, l₁, o₁, x₁⟩ ⟨⟨ac₂, ad₂⟩, l₂, o₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepOldTermUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hother : l₁ = l₂ ∧ (∀ j : Fin M, j ≠ i → o₁ j = o₂ j)
  · rcases hother with ⟨rfl, ho⟩
    have hsum_l : ∀ ac ad,
        ∑ l : Fin M → Fin (N + 1), ∑ o : Fin M → Fin (N + 1), ∑ x : Fin B → d,
          (if l₁ = l ∧ ∀ j, j ≠ i → o₁ j = o j then U_C (ac₁, o₁ i) (ac, o i) * U_D (ad₁, x₁) (ad, x) else 0) *
          star (if l₁ = l ∧ ∀ j, j ≠ i → o₂ j = o j then U_C (ac₂, o₂ i) (ac, o i) * U_D (ad₂, x₂) (ad, x) else 0) =
        (∑ m : Fin (N + 1), U_C (ac₁, o₁ i) (ac, m) * star (U_C (ac₂, o₂ i) (ac, m))) *
        (∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x))) := by
      intro ac ad
      rw [Finset.sum_eq_single l₁]
      · simp only [true_and]
        rw [← Finset.sum_subset (Finset.filter_subset (fun o : Fin M → Fin (N + 1) => ∀ j, j ≠ i → o₁ j = o j) Finset.univ)]
        · rw [Finset.sum_mul]
          refine Finset.sum_bij (fun o _ => o i) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            funext j
            by_cases hji : j = i
            · subst hji; exact hi
            · exact (ha₁ j hji).symm.trans (ha₂ j hji)
          · intro m _
            refine ⟨Function.update o₁ i m, ?_, Function.update_self i m o₁⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hji; simp [Function.update_of_ne hji]
          · intro o ho'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho'
            have ho2 : ∀ j, j ≠ i → o₂ j = o j := fun j hji => (ho j hji).symm.trans (ho' j hji)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ite_true_eq ho', ite_true_eq ho2, star_mul']; ring
        · intro o _ ho'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho'
          refine Finset.sum_eq_zero fun _ _ => ?_; rw [ite_false_eq ho', zero_mul]
      · intro l _ hl; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hl]
      · simp
    simp_rw [hsum_l]
    have hfactor :
        (∑ ac : A_C, ∑ ad : A_D,
          (∑ m : Fin (N + 1), U_C (ac₁, o₁ i) (ac, m) * star (U_C (ac₂, o₂ i) (ac, m))) *
          (∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x)))) =
        (∑ ac : A_C, ∑ m : Fin (N + 1), U_C (ac₁, o₁ i) (ac, m) * star (U_C (ac₂, o₂ i) (ac, m))) *
        (∑ ad : A_D, ∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ac _ => (Finset.mul_sum _ _ _).symm
    rw [hfactor]
    have hCxy := congrFun₂ hCC (ac₁, o₁ i) (ac₂, o₂ i)
    have hDxy := congrFun₂ hDD (ad₁, x₁) (ad₂, x₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hCxy hDxy
    rw [hCxy, hDxy]
    have hiff : (o₁ i = o₂ i) ↔ (o₁ = o₂) := by
      constructor
      · intro hi; funext j
        by_cases hji : j = i
        · subst hji; exact hi
        · exact ho j hji
      · intro h; subst h; rfl
    by_cases h1 : ac₁ = ac₂ <;> by_cases h2 : ad₁ = ad₂ <;> by_cases h3 : o₁ = o₂ <;>
      by_cases h4 : x₁ = x₂ <;> simp [hiff, h1, h2, h3, h4]
  · have hne : ¬ ((ac₁ = ac₂ ∧ ad₁ = ad₂) ∧ l₁ = l₂ ∧ o₁ = o₂ ∧ x₁ = x₂) :=
      fun h => hother ⟨h.2.1, by rw [h.2.2.1]; intro _ _; rfl⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : l₁ = l ∧ ∀ j, j ≠ i → o₁ j = o j
    · have h2 : ¬ (l₂ = l ∧ ∀ j, j ≠ i → o₂ j = o j) := fun h =>
        hother ⟨h1.1.trans h.1.symm, fun j hji => (h1.2 j hji).trans (h.2 j hji).symm⟩
      simp [h1, h2]
    · simp [h1]

private lemma keepDataTermUnitary_unitary {M N B : ℕ} {A_C A_D d : Type}
    [Fintype A_C] [DecidableEq A_C] [Fintype A_D] [DecidableEq A_D] [Fintype d] [DecidableEq d]
    {U_D : Matrix (A_D × (Fin B → d)) (A_D × (Fin B → d)) ℂ}
    (hD : U_D ∈ Matrix.unitaryGroup (A_D × (Fin B → d)) ℂ) :
    keepDataTermUnitary (M := M) (N := N) (A_C := A_C) U_D ∈
      Matrix.unitaryGroup ((A_C × A_D) × KeepPulseSpace M N B d) ℂ := by
  have hDD := (Matrix.mem_unitaryGroup_iff).mp hD
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨ac₁, ad₁⟩, l₁, o₁, x₁⟩ ⟨⟨ac₂, ad₂⟩, l₂, o₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepDataTermUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hother : ac₁ = ac₂ ∧ l₁ = l₂ ∧ o₁ = o₂
  · rcases hother with ⟨rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single ac₁]
    · have hinner : ∀ ad : A_D,
          ∑ l : Fin M → Fin (N + 1), ∑ o : Fin M → Fin (N + 1), ∑ x : Fin B → d,
            (if ac₁ = ac₁ ∧ l₁ = l ∧ o₁ = o then U_D (ad₁, x₁) (ad, x) else 0) *
            star (if ac₁ = ac₁ ∧ l₁ = l ∧ o₁ = o then U_D (ad₂, x₂) (ad, x) else 0) =
          ∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x)) := by
        intro ad
        rw [Finset.sum_eq_single l₁]
        · rw [Finset.sum_eq_single o₁]
          · simp
          · intro o _ ho; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm ho]
          · simp
        · intro l _ hl; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hl]
        · simp
      have hsum_ad :
          (∑ ad : A_D, ∑ l : Fin M → Fin (N + 1), ∑ o : Fin M → Fin (N + 1), ∑ x : Fin B → d,
            (if ac₁ = ac₁ ∧ l₁ = l ∧ o₁ = o then U_D (ad₁, x₁) (ad, x) else 0) *
            star (if ac₁ = ac₁ ∧ l₁ = l ∧ o₁ = o then U_D (ad₂, x₂) (ad, x) else 0)) =
          ∑ ad : A_D, ∑ x : Fin B → d, U_D (ad₁, x₁) (ad, x) * star (U_D (ad₂, x₂) (ad, x)) :=
        Finset.sum_congr rfl fun ad _ => hinner ad
      rw [hsum_ad]
      have hDxy := congrFun₂ hDD (ad₁, x₁) (ad₂, x₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hDxy
      rw [hDxy]
      by_cases h1 : ad₁ = ad₂ <;> by_cases h2 : x₁ = x₂ <;> simp [h1, h2]
    · intro ac _ hac; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hac]
    · simp
  · have hne : ¬ ((ac₁ = ac₂ ∧ ad₁ = ad₂) ∧ l₁ = l₂ ∧ o₁ = o₂ ∧ x₁ = x₂) :=
      fun h => hother ⟨h.1.1, h.2.1, h.2.2.1⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun ac _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : ac₁ = ac ∧ l₁ = l ∧ o₁ = o
    · have h2 : ¬ (ac₂ = ac ∧ l₂ = l ∧ o₂ = o) := fun h =>
        hother ⟨h1.1.trans h.1.symm, h1.2.1.trans h.2.1.symm, h1.2.2.trans h.2.2.symm⟩
      simp [h1, h2]
    · simp [h1]

/-- Pad a block encoding `U` on `A × d` with an idle ancilla register `ZMod (2 ^ counterBits 2)`
    so `A_i` and `D_i` share the exact same ancilla type. -/
def padCounterAnc {A d : Type} [DecidableEq (ZMod (2 ^ counterBits 2))]
    (U : Matrix (A × d) (A × d) ℂ) :
    Matrix ((ZMod (2 ^ counterBits 2) × A) × d) ((ZMod (2 ^ counterBits 2) × A) × d) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0

private lemma padCounterAnc_unitary {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d]
    {U : Matrix (A × d) (A × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    padCounterAnc U ∈ Matrix.unitaryGroup ((ZMod (2 ^ counterBits 2) × A) × d) ℂ := by
  have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨c₁, a₁⟩, x₁⟩ ⟨⟨c₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padCounterAnc, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Finset.sum_eq_single c₁]
    · simp only [↓reduceIte, true_and]
      have hUxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] using hUxy
    · intro c _ hc'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hc']
    · simp
  · have hne : ¬ ((c₁ = c₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hc h.1.1
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : c₁ = c
    · have h2 : c₂ ≠ c := fun h => hc (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Data-side ancilla register for `A_i` / `D_i` block encodings (`B` copies + 2-product counter + `a_S`). -/
abbrev KeepPulseDataAnc (B a_S : ℕ) : Type :=
  Fin B × (ZMod (2 ^ counterBits 2) × QubitVec a_S)

instance instDecidableEqKeepPulseDataAnc (B a_S : ℕ) :
    DecidableEq (KeepPulseDataAnc B a_S) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance)

/-- Inner term ancilla register combining counter LCU ancillas and data ancillas. -/
abbrev KeepPulseTermAnc (B a_S : ℕ) : Type :=
  (Fin 2 × Qubit) × KeepPulseDataAnc B a_S

instance instDecidableEqKeepPulseTermAnc (B a_S : ℕ) :
    DecidableEq (KeepPulseTermAnc B a_S) :=
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance inferInstance) inferInstance

/-- Transparent ancilla register type for the keep-pulse LCU + padded block encoding. -/
abbrev KeepPulseAnc (M B a_S : ℕ) : Type :=
  Qubit × (Fin (3 * M) × KeepPulseTermAnc B a_S)

instance instDecidableEqKeepPulseAnc (M B a_S : ℕ) :
    DecidableEq (KeepPulseAnc M B a_S) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance)

instance instDecidableEqKeepPulseSpace (M N B : ℕ) (d : Type) [DecidableEq d] :
    DecidableEq (KeepPulseSpace M N B d) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance)

local instance instDecidableEqTaylorAncLocal (m : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (TaylorAnc m A) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

open scoped Matrix.Norms.L2Operator in
/-- **Appendix B.3 Keep-Pulse Block Encoding & Clean Simulation (`par:counter-cost`,
    `app_keep.tex` L221–231):**
    Given exact zero-block encodings `U_S i` (`QubitVec a_S`) of Hermitian contractions `S_i` on `d`,
    constructing `D_i` via `lem_reusable_product` (`m = 2`), encoding `Z_{ji}, Y_{j-1,i}` via
    `keepCounterZUnitary`/`keepCounterYUnitary`, combining all `3 M` terms of `eq:keep-pulse` via
    `lcuExactBlockEnc`, and padding to a power-of-two normalization `α_pad` via `padBlockEnc`:
    1. Yields an EXACT (`error = 0`) unitary block encoding `U_pad` of `keepPulseH r β_j S` at
       power-of-two scale `α_pad = 2 ^ Nat.clog 2 ⌈M * (4 * β_j * √(r N) + β_j^2)⌉₊`, satisfying
       `α_pad ≤ 2 * M * (4 * b_* * √(r N) + b_*^2) + 2 = O(M (b_* √(r N) + b_*^2))`.
    2. Applying `cleanSimUnitary` (`lem:clean-sim`) at scaled time `t_j * α_pad` simulates
       `unitaryEvol (keepPulseH r β_j S) t_j` to clean-workspace vector error `≤ ξ` (even with an
       arbitrary entangled reference system `ref`).
    3. The two counter layers + block-encoding workspace use
       `2 * M * Nat.clog 2 (N + 1) + Nat.clog 2 B + a_S + Nat.clog 2 (3 * M) + 6` qubits before
       Taylor-LCU ancillas (`O(M log(N + 1) + log B + a_S + log M)`). -/
theorem keep_pulse_block_encoding_cost {M N B r a_S : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hr : 0 < r)
    {β_j b_star : ℝ} (hβ_pos : 0 < β_j) (hβ_le : β_j ≤ b_star)
    (S : Fin M → HermitianMat d ℂ)
    (U_S : Fin M → Matrix (QubitVec a_S × d) (QubitVec a_S × d) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (QubitVec a_S × d) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    (t_j : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let α_raw : ℝ := (M : ℝ) * (4 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ)) + β_j ^ 2)
    let α_pad : ℕ := 2 ^ Nat.clog 2 ⌈α_raw⌉₊
    ∃ (U_pad : Matrix (KeepPulseAnc M B a_S × KeepPulseSpace M N B d)
                      (KeepPulseAnc M B a_S × KeepPulseSpace M N B d) ℂ),
      -- (1) Exact block encoding of `keepPulseH` at power-of-two scale `α_pad`
      IsBlockEncoding U_pad (keepPulseH (N := N) (B := B) r β_j S).mat (α_pad : ℝ) 0 ∧
      (α_pad : ℝ) ≤ 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((r : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 ∧
      -- (2) Clean-workspace simulation of `e^{-i t_j H_j}` to vector error `≤ ξ` with reference
      (let t_sc : ℝ := t_j * (α_pad : ℝ)
       let r_sim : ℕ := max 1 ⌈2 * |t_sc|⌉₊
       let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ)⌉₊
       let V := cleanSimUnitary U_pad t_sc r_sim m_sim
       V ∈ Matrix.unitaryGroup (TaylorAnc m_sim (KeepPulseAnc M B a_S) × KeepPulseSpace M N B d) ℂ ∧
       ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
         (ψ : EuclideanSpace ℂ (KeepPulseSpace M N B d × ref)), ‖ψ‖ = 1 →
         ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ) -
           embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
             (liftRef (ref := ref) (unitaryEvol (keepPulseH (N := N) (B := B) r β_j S) t_j)) ψ)‖ ≤ ξ) := by
  intro α_raw α_pad
  have h3M : 0 < 3 * M := Nat.mul_pos (by norm_num) hM
  have hα_pos : 0 < α_raw := by
    dsimp only [α_raw]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsq : 0 < β_j ^ 2 := sq_pos_of_pos hβ_pos
    have hterm : 0 ≤ 4 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ)) := by positivity
    nlinarith
  have hα_le_pad : α_raw ≤ (α_pad : ℝ) := by
    have h1 : ⌈α_raw⌉₊ ≤ α_pad := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil α_raw).trans (by exact_mod_cast h1)
  have hα_pad_pos : (0 : ℝ) < (α_pad : ℝ) := lt_of_lt_of_le hα_pos hα_le_pad
  -- Build exact zero-block encodings of `A_i` and `D_i` (via `reusableProdUnitary` for `m = 2`)
  let U_A_reg : Fin M → Matrix (KeepPulseDataAnc B a_S × (Fin B → d)) (KeepPulseDataAnc B a_S × (Fin B → d)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ))
      (fun k => padCounterAnc (liftRegBlockEnc k (U_S i)))
  let U_D_reg : Fin M → Matrix (KeepPulseDataAnc B a_S × (Fin B → d)) (KeepPulseDataAnc B a_S × (Fin B → d)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ))
      (fun k => reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftRegBlockEnc k (U_S i)))
  have hUA_u : ∀ i, U_A_reg i ∈ Matrix.unitaryGroup (KeepPulseDataAnc B a_S × (Fin B → d)) ℂ := fun i =>
    lcuExactBlockEnc_unitary hB (fun _ => zero_le_one) (by simp; exact Nat.cast_pos.mpr hB)
      (fun _ => norm_one) (fun k => padCounterAnc_unitary (liftRegBlockEnc_unitary k (hU_S i)))
  have hUD_u : ∀ i, U_D_reg i ∈ Matrix.unitaryGroup (KeepPulseDataAnc B a_S × (Fin B → d)) ℂ := fun i =>
    lcuExactBlockEnc_unitary hB (fun _ => zero_le_one) (by simp; exact Nat.cast_pos.mpr hB)
      (fun _ => norm_one) (fun k => reusableProdUnitary_unitary (fun _ => liftRegBlockEnc_unitary k (hU_S i)))
  have hUA_zb : ∀ i, zeroBlock (U_A_reg i) = (keepAvgA (B := B) (S i)).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => padCounterAnc_unitary (liftRegBlockEnc_unitary k (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_pad : ∀ k : Fin B, zeroBlock (padCounterAnc (liftRegBlockEnc k (U_S i))) = liftRegMat k (S i).mat := by
      intro k; ext x y
      have hUxy := congrFun₂ (hU_zb i) (x k) (y k)
      simp only [zeroBlock_apply] at hUxy
      simp only [zeroBlock_apply, padCounterAnc, liftRegBlockEnc, liftRegMat, Matrix.of_apply,
        Prod.fst_zero, Prod.snd_zero, ↓reduceIte, hUxy]
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_pad] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun M => ((B : ℝ)⁻¹ : ℂ) • M) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    exact hmul.symm
  have hUD_zb : ∀ i, zeroBlock (U_D_reg i) = (keepAvgD (B := B) (S i)).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => reusableProdUnitary_unitary (m := 2) (fun _ => liftRegBlockEnc_unitary k (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_prod : ∀ k : Fin B,
        zeroBlock (reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftRegBlockEnc k (U_S i))) =
        liftRegMat k ((S i).mat * (S i).mat) := by
      intro k
      rw [reusableProdUnitary_zeroBlock]
      simp only [matFinProd, Matrix.mul_one, liftRegBlockEnc_zeroBlock, hU_zb i, liftRegMat_mul]
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_prod] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun M => ((B : ℝ)⁻¹ : ℂ) • M) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    exact hmul.symm
  -- Assemble the `3 M` terms of `keepPulseH` indexed by `t : Fin (3 * M)` (`t.val / M ∈ {0, 1, 2}`, `t.val % M : Fin M`)
  let termW : Fin (3 * M) → ℝ := fun t =>
    if t.val / M = 0 then 2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ))
    else if t.val / M = 1 then 2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ))
    else β_j ^ 2
  let termSgn : Fin (3 * M) → ℂ := fun t =>
    if t.val / M = 0 then 1 else if t.val / M = 1 then 1 else -1
  let termU : Fin (3 * M) →
      Matrix (KeepPulseTermAnc B a_S × KeepPulseSpace M N B d)
             (KeepPulseTermAnc B a_S × KeepPulseSpace M N B d) ℂ := fun t =>
    let i : Fin M := ⟨t.val % M, Nat.mod_lt _ hM⟩
    if t.val / M = 0 then keepNewTermUnitary i (keepCounterZUnitary N) (U_A_reg i)
    else if t.val / M = 1 then keepOldTermUnitary i (keepCounterYUnitary N) (U_A_reg i)
    else keepDataTermUnitary (U_D_reg i)
  have htw_nn : ∀ t, 0 ≤ termW t := fun t => by dsimp only [termW]; split_ifs <;> positivity
  have htsgn : ∀ t, ‖termSgn t‖ = 1 := fun t => by dsimp only [termSgn]; split_ifs <;> simp
  have htu : ∀ t, termU t ∈ Matrix.unitaryGroup (KeepPulseTermAnc B a_S × KeepPulseSpace M N B d) ℂ := by
    intro t; dsimp only [termU]; split_ifs
    · exact keepNewTermUnitary_unitary _ (keepCounterZUnitary_isBlockEncoding (r := r) hN).1 (hUA_u _)
    · exact keepOldTermUnitary_unitary _ (keepCounterYUnitary_isBlockEncoding (r := r) hN).1 (hUA_u _)
    · exact keepDataTermUnitary_unitary (hUD_u _)
  -- Bijection `Fin 3 × Fin M ≃ Fin (3 * M)` for summing the `3 M` terms
  let e3M : Fin 3 × Fin M ≃ Fin (3 * M) :=
    { toFun := fun p => ⟨p.1.val * M + p.2.val, by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun t => (⟨t.val / M, Nat.div_lt_of_lt_mul (by have ht := t.isLt; linarith)⟩, ⟨t.val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨a, i⟩ => by
        ext
        · dsimp only
          rw [mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
        · dsimp only
          rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun t => by
        ext; dsimp only; rw [mul_comm (t.val / M) M]; exact Nat.div_add_mod t.val M }
  have htw_sum : ∑ t : Fin (3 * M), termW t = α_raw := by
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hq0 : ∀ i : Fin M, (e3M (0, i)).val / M = 0 := fun i => by
      change (0 * M + i.val) / M = 0
      rw [zero_mul, zero_add, Nat.div_eq_of_lt i.isLt]
    have hq1 : ∀ i : Fin M, (e3M (1, i)).val / M = 1 := fun i => by
      change (1 * M + i.val) / M = 1
      rw [one_mul, add_comm, Nat.add_div_right _ hM, Nat.div_eq_of_lt i.isLt]
    have hq2 : ∀ i : Fin M, (e3M (2, i)).val / M = 2 := fun i => by
      change (2 * M + i.val) / M = 2
      rw [mul_comm 2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
    have hs0 : ∑ i : Fin M, termW (e3M (0, i)) = (M : ℝ) * (2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ))) := by
      simp only [termW, hq0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs1 : ∑ i : Fin M, termW (e3M (1, i)) = (M : ℝ) * (2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ))) := by
      simp only [termW, hq1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : ∑ i : Fin M, termW (e3M (2, i)) = (M : ℝ) * β_j ^ 2 := by
      simp only [termW, hq2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs0, hs1, hs2]; dsimp only [α_raw]; ring
  have hlcu := lcuExactBlockEnc_isBlockEncoding h3M htw_nn (by rw [htw_sum]; exact hα_pos) htsgn htu
  rw [htw_sum] at hlcu
  -- Match the LCU target matrix with `keepPulseH`
  have hH_match : ∑ t : Fin (3 * M), ((termW t : ℂ) * termSgn t) • zeroBlock (termU t) =
      (keepPulseH (N := N) (B := B) r β_j S).mat := by
    have hZ_zb : ((2 * Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterZUnitary N) =
        (keepCounterZ r N).mat :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp (keepCounterZUnitary_isBlockEncoding (r := r) hN).2)).symm
    have hY_zb : ((2 * Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (keepCounterYUnitary N) =
        (keepCounterY r N).mat :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp (keepCounterYUnitary_isBlockEncoding (r := r) hN).2)).symm
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hq0 : ∀ i : Fin M, (e3M (0, i)).val / M = 0 := fun i => by
      change (0 * M + i.val) / M = 0
      rw [zero_mul, zero_add, Nat.div_eq_of_lt i.isLt]
    have hq1 : ∀ i : Fin M, (e3M (1, i)).val / M = 1 := fun i => by
      change (1 * M + i.val) / M = 1
      rw [one_mul, add_comm, Nat.add_div_right _ hM, Nat.div_eq_of_lt i.isLt]
    have hq2 : ∀ i : Fin M, (e3M (2, i)).val / M = 2 := fun i => by
      change (2 * M + i.val) / M = 2
      rw [mul_comm 2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
    have hmod : ∀ (a : Fin 3) (i : Fin M), (⟨(e3M (a, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := by
      intro a i; ext
      change (a.val * M + i.val) % M = i.val
      rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    change ∑ i : Fin M, _ = ∑ i : Fin M, _
    refine Finset.sum_congr rfl fun i _ => ?_
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      zeroBlock_apply, termW, termSgn, termU, hq0, hq1, hq2, hmod, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      keepNewTermUnitary, keepOldTermUnitary, keepDataTermUnitary, liftNewCounterData,
      liftOldCounterData, liftPureData, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, true_and]
    have hZij := congrFun₂ hZ_zb (p.1 i) (q.1 i)
    have hYij := congrFun₂ hY_zb (p.2.1 i) (q.2.1 i)
    have hAij := congrFun₂ (hUA_zb i) p.2.2 q.2.2
    have hDij := congrFun₂ (hUD_zb i) p.2.2 q.2.2
    simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply] at hZij hYij hAij hDij
    rw [hAij, hDij]
    have ht0 : ((2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) * 1 *
        (if (∀ l, l ≠ i → p.1 l = q.1 l) ∧ p.2.1 = q.2.1 then
          keepCounterZUnitary N (0, p.1 i) (0, q.1 i) * (keepAvgA (B := B) (S i)).mat p.2.2 q.2.2 else 0) =
        (β_j : ℂ) * (if (∀ l, l ≠ i → p.1 l = q.1 l) ∧ p.2.1 = q.2.1 then
          (keepCounterZ r N).mat (p.1 i) (q.1 i) * (keepAvgA (B := B) (S i)).mat p.2.2 q.2.2 else 0) := by
      split_ifs
      · rw [← hZij]; push_cast; ring
      · simp
    have ht1 : ((2 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ)) : ℝ) : ℂ) * 1 *
        (if p.1 = q.1 ∧ ∀ l, l ≠ i → p.2.1 l = q.2.1 l then
          keepCounterYUnitary N (0, p.2.1 i) (0, q.2.1 i) * (keepAvgA (B := B) (S i)).mat p.2.2 q.2.2 else 0) =
        (β_j : ℂ) * (if p.1 = q.1 ∧ ∀ l, l ≠ i → p.2.1 l = q.2.1 l then
          (keepCounterY r N).mat (p.2.1 i) (q.2.1 i) * (keepAvgA (B := B) (S i)).mat p.2.2 q.2.2 else 0) := by
      split_ifs
      · rw [← hYij]; push_cast; ring
      · simp
    have ht2 : ((β_j ^ 2 : ℝ) : ℂ) * (-1) *
        (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
          (keepAvgD (B := B) (S i)).mat p.2.2 q.2.2 else 0) =
        -(((β_j ^ 2 : ℝ) : ℂ) * (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
          (keepAvgD (B := B) (S i)).mat p.2.2 q.2.2 else 0)) := by
      split_ifs <;> ring
    rw [ht0, ht1, ht2, sub_eq_add_neg]
  rw [hH_match] at hlcu
  -- Pad to power-of-two scale `α_pad` via `padBlockEnc`
  let U_pad := padBlockEnc (lcuExactBlockEnc h3M termW termSgn termU) α_raw (α_pad : ℝ)
  have hpad_be : IsBlockEncoding U_pad (keepPulseH (N := N) (B := B) r β_j S).mat (α_pad : ℝ) 0 :=
    IsBlockEncoding.pad_scale hlcu hα_pos hα_le_pad
  -- Upper bound on `α_pad`
  have hα_pad_ub : (α_pad : ℝ) ≤ 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((r : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 := by
    have hpow_le : α_pad ≤ 2 * ⌈α_raw⌉₊ := by
      dsimp only [α_pad]
      by_cases h1 : ⌈α_raw⌉₊ ≤ 1
      · have h0 : Nat.clog 2 ⌈α_raw⌉₊ = 0 := by
          exact Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by simpa using h1))
        rw [h0, pow_zero]
        have hpos_ceil : 1 ≤ ⌈α_raw⌉₊ := Nat.ceil_pos.mpr hα_pos
        omega
      · have hge2 : 2 ≤ ⌈α_raw⌉₊ := by omega
        have hcl_pos : 1 ≤ Nat.clog 2 ⌈α_raw⌉₊ := by
          have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega : 2 ^ 0 < ⌈α_raw⌉₊)
          omega
        have hprev : 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) < ⌈α_raw⌉₊ :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hmul : 2 ^ Nat.clog 2 ⌈α_raw⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hcl_pos, pow_succ, mul_comm]
        omega
    have hceil_lt : (⌈α_raw⌉₊ : ℝ) < α_raw + 1 := Nat.ceil_lt_add_one hα_pos.le
    have hα_le_star : α_raw ≤ (M : ℝ) * (4 * b_star * Real.sqrt ((r : ℝ) * (N : ℝ)) + b_star ^ 2) := by
      dsimp only [α_raw]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
      have hsq : β_j ^ 2 ≤ b_star ^ 2 := by nlinarith
      have hrt : 4 * β_j * Real.sqrt ((r : ℝ) * (N : ℝ)) ≤ 4 * b_star * Real.sqrt ((r : ℝ) * (N : ℝ)) := by
        have hrt_nn := Real.sqrt_nonneg ((r : ℝ) * (N : ℝ))
        nlinarith
      linarith
    have hpow_R : (α_pad : ℝ) ≤ 2 * (⌈α_raw⌉₊ : ℝ) := by exact_mod_cast hpow_le
    linarith
  -- Invoke `clean_sim_general_anc` on `U_pad` for `H_scaled = α_pad⁻¹ • keepPulseH` at time `t_j * α_pad`
  let H_sc : HermitianMat (KeepPulseSpace M N B d) ℂ := ((α_pad : ℝ)⁻¹) • keepPulseH (N := N) (B := B) r β_j S
  have hzb_sc : zeroBlock U_pad = H_sc.mat := by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hpad_be.2)
    have hmul := congrArg (fun M => (((α_pad : ℝ)⁻¹ : ℝ) : ℂ) • M) h0
    simp only [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pad_pos.ne'),
      one_smul] at hmul
    rw [← hmul]
    ext a b
    simp [H_sc, Complex.real_smul]
  have hevol_eq : unitaryEvol H_sc (t_j * (α_pad : ℝ)) =
      unitaryEvol (keepPulseH (N := N) (B := B) r β_j S) t_j := by
    unfold unitaryEvol
    congr 1
    ext a b
    simp only [Matrix.smul_apply, H_sc, HermitianMat.mat_smul, smul_eq_mul, Complex.real_smul]
    push_cast
    have hαne : (α_pad : ℂ) ≠ 0 := by exact_mod_cast hα_pad_pos.ne'
    field_simp [hαne]
  have hsim := clean_sim_general_anc U_pad hpad_be.1 H_sc hzb_sc (t_j * (α_pad : ℝ)) hξ0 hξ1
  refine ⟨U_pad, hpad_be, hα_pad_ub, hsim.1, ?_⟩
  intro ref _ _ ψ hψ
  rw [← hevol_eq]
  exact hsim.2 ψ hψ

/-! ### Dyadic Stopping-Time Rounding & Conditional Density (`app_keep.tex` L232–244) -/

/-- Stopping schedule `β_{j+1}(U) = 16^{-T} * r^{j+1} * ∏_{l ≤ j} U_l^2` (`app_keep.tex` L43, L49, L233). -/
def keepBeta (T : ℕ) (r : ℝ) (j : Fin T) (U : Fin T → ℝ) : ℝ :=
  (16 : ℝ) ^ (-(T : ℤ)) * r ^ (j.val + 1) *
    ∏ l ∈ Finset.univ.filter (fun l : Fin T => l.val ≤ j.val), (U l) ^ 2

/-- **Appendix B.3 Dyadic Stopping-Time Density & Rounding (`app_keep.tex` L232–244):**
    For `r = 4096` and `U_l ∈ [0, 1]`:
    1. Every partial derivative `∂β_{j+1}/∂U_m` exists and lies in `[0, 2 * 256^T]`.
    2. Given past product `c > 0`, `X = c * U^2` (`U ~ Unif(0, 1)`) has exact CDF `F(x) = √(x / c)`
       with density `F'(x) = 1 / (2 √(c x)) ≤ 1 / (2 x)` for all `0 < x < c`.
    3. For any threshold `b_* > 0` and `0 < ε < b_* / 2`, the probability (interval length in `[0, 1]`)
       that `|c * U^2 - b_*| ≤ ε` is at most `2 ε / b_*` (hence `≤ 2 T ε / b_*` over `T` steps).
    4. Rounding each `U_l` to a `p`-bit dyadic cell midpoint (`|U_hat_l - U_l| ≤ 2^{-(p+1)}`) perturbs
       every `β_{j+1}` by at most `T * 256^T * 2^{-p}`, preserving exact threshold crossings whenever
       all `β_{j+1}` stay outside `[b_* - T * 256^T * 2^{-p}, b_* + T * 256^T * 2^{-p}]`. -/
theorem dyadic_stopping_rounding_density {T : ℕ} (hT : 1 ≤ T) :
    -- (1) Partial derivative bound `≤ 2 * 256^T` for `r = 4096`
    (∀ (j m : Fin T) (U : Fin T → ℝ),
      (∀ l, 0 ≤ U l ∧ U l ≤ 1) →
      ∃ dval : ℝ,
        HasDerivAt (fun x => keepBeta T 4096 j (Function.update U m x)) dval (U m) ∧
        0 ≤ dval ∧ dval ≤ 2 * (256 : ℝ) ^ T) ∧
    -- (2) Conditional density of `c * U^2` at `0 < x < c` is `1 / (2 √(c x)) ≤ 1 / (2 x)`
    (∀ (c x : ℝ), 0 < x → x < c →
      HasDerivAt (fun y => Real.sqrt (y / c)) (1 / (2 * Real.sqrt (c * x))) x ∧
      1 / (2 * Real.sqrt (c * x)) ≤ 1 / (2 * x)) ∧
    -- (3) Near-threshold interval length in `[0, 1]` is `≤ 2 ε / b_*` (and `≤ 2 T ε / b_*` over `T` steps)
    (∀ (c b_star ε : ℝ), 0 < c → 0 < b_star → 0 < ε → ε < b_star / 2 →
      min 1 (Real.sqrt ((b_star + ε) / c)) - min 1 (Real.sqrt ((b_star - ε) / c)) ≤
        2 * ε / b_star) ∧
    -- (4) Dyadic midpoint perturbation `≤ T * 256^T * 2^(-p)` + exact schedule matching
    (∀ (p : ℕ) (U U_hat : Fin T → ℝ),
      (∀ l, 0 ≤ U l ∧ U l ≤ 1) →
      (∀ l, 0 ≤ U_hat l ∧ U_hat l ≤ 1) →
      (∀ l, |U_hat l - U l| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ))) →
      (∀ j : Fin T,
        |keepBeta T 4096 j U_hat - keepBeta T 4096 j U| ≤
          (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ))) ∧
      (∀ b_star : ℝ,
        (∀ j : Fin T, (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ)) < |keepBeta T 4096 j U - b_star|) →
        ∀ j : Fin T, (b_star ≤ keepBeta T 4096 j U_hat ↔ b_star ≤ keepBeta T 4096 j U))) := by
  have hcoeff_le : ∀ j : Fin T, (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) ≤ (256 : ℝ) ^ T := by
    intro j
    have hj_le : j.val + 1 ≤ T := j.isLt
    have h4096 : (4096 : ℝ) ^ (j.val + 1) ≤ (4096 : ℝ) ^ T :=
      pow_le_pow_right₀ (by norm_num) hj_le
    have hpow : (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ T = (256 : ℝ) ^ T := by
      rw [_root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul, ← div_pow]
      norm_num
    calc (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1)
        ≤ (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ T :=
          mul_le_mul_of_nonneg_left h4096 (by positivity)
      _ = (256 : ℝ) ^ T := hpow
  -- Part (1): Partial derivative
  have hpart1 : ∀ (j m : Fin T) (U : Fin T → ℝ), (∀ l, 0 ≤ U l ∧ U l ≤ 1) →
      ∃ dval : ℝ,
        HasDerivAt (fun x => keepBeta T 4096 j (Function.update U m x)) dval (U m) ∧
        0 ≤ dval ∧ dval ≤ 2 * (256 : ℝ) ^ T := by
    intro j m U hU
    let S := Finset.univ.filter (fun l : Fin T => l.val ≤ j.val)
    by_cases hm : m ∈ S
    · let rest : ℝ := ∏ l ∈ S.erase m, (U l) ^ 2
      have hrest_nn : 0 ≤ rest := Finset.prod_nonneg fun l _ => sq_nonneg (U l)
      have hrest_le1 : rest ≤ 1 := by
        have hprod_le : ∀ t : Finset (Fin T), ∏ l ∈ t, (U l) ^ 2 ≤ 1 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t' ha ih =>
              rw [Finset.prod_insert ha]
              have ha0 : 0 ≤ (U a) ^ 2 := sq_nonneg (U a)
              have ha1 : (U a) ^ 2 ≤ 1 := by have := hU a; nlinarith
              have ht0 : 0 ≤ ∏ l ∈ t', (U l) ^ 2 := Finset.prod_nonneg fun l _ => sq_nonneg (U l)
              nlinarith
        exact hprod_le (S.erase m)
      have hfn : (fun x => keepBeta T 4096 j (Function.update U m x)) =
          fun x => ((16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) * rest) * x ^ 2 := by
        funext x
        unfold keepBeta
        have hprod : ∏ l ∈ S, (Function.update U m x l) ^ 2 = x ^ 2 * rest := by
          rw [← Finset.mul_prod_erase S _ hm, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        change (16 : ℝ) ^ (-(T : ℤ)) * 4096 ^ (j.val + 1) * (∏ l ∈ S, (Function.update U m x l) ^ 2) = _
        rw [hprod]; ring
      rw [hfn]
      refine ⟨((16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) * rest) * (2 * U m), ?_, ?_, ?_⟩
      · have hd := (hasDerivAt_pow 2 (U m)).const_mul ((16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) * rest)
        simpa using hd
      · have := (hU m).1; positivity
      · have hc := hcoeff_le j
        have hm1 := (hU m).2
        have hm0 := (hU m).1
        have hc0 : (0 : ℝ) ≤ (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) := by positivity
        have h1 : (16 : ℝ) ^ (-(T : ℤ)) * (4096 : ℝ) ^ (j.val + 1) * rest ≤ (256 : ℝ) ^ T := by
          nlinarith only [hc, hrest_nn, hrest_le1, hc0]
        have h256 : 0 ≤ (256 : ℝ) ^ T := by positivity
        nlinarith only [h1, hm0, hm1, hc0, hrest_nn, h256]
    · have hfn : (fun x => keepBeta T 4096 j (Function.update U m x)) = fun _ => keepBeta T 4096 j U := by
        funext x
        unfold keepBeta
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne : l ≠ m := fun h => hm (h ▸ hl)
        rw [Function.update_of_ne hne]
      rw [hfn]
      exact ⟨0, hasDerivAt_const _ _, le_rfl, by positivity⟩
  -- Part (2): Conditional density of `c * U^2`
  have hpart2 : ∀ (c x : ℝ), 0 < x → x < c →
      HasDerivAt (fun y => Real.sqrt (y / c)) (1 / (2 * Real.sqrt (c * x))) x ∧
      1 / (2 * Real.sqrt (c * x)) ≤ 1 / (2 * x) := by
    intro c x hx hxc
    have hc : 0 < c := lt_trans hx hxc
    have hxc_pos : 0 < x / c := div_pos hx hc
    have hdiv : HasDerivAt (fun y => y / c) (1 / c) x := by
      simpa using (hasDerivAt_id x).div_const c
    have hsqrt : HasDerivAt (fun y => Real.sqrt (y / c))
        (1 / c / (2 * Real.sqrt (x / c))) x :=
      hdiv.sqrt hxc_pos.ne'
    have hderiv_eq : 1 / c / (2 * Real.sqrt (x / c)) = 1 / (2 * Real.sqrt (c * x)) := by
      rw [Real.sqrt_div hx.le, Real.sqrt_mul hc.le]
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hcsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      field_simp [hc.ne', hsc.ne', hsx.ne']
      linarith [hcsq]
    refine ⟨hderiv_eq ▸ hsqrt, ?_⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hle : x ≤ Real.sqrt (c * x) := by
      conv_lhs => rw [← Real.sqrt_sq hx.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- Part (3): Near-threshold interval length
  have hpart3 : ∀ (c b_star ε : ℝ), 0 < c → 0 < b_star → 0 < ε → ε < b_star / 2 →
      min 1 (Real.sqrt ((b_star + ε) / c)) - min 1 (Real.sqrt ((b_star - ε) / c)) ≤
        2 * ε / b_star := by
    intro c b_star ε hc hb hε hε_half
    have hbm_pos : 0 < b_star - ε := by linarith
    have hbp_pos : 0 < b_star + ε := by linarith
    by_cases hcle : c ≤ b_star - ε
    · have h1 : 1 ≤ Real.sqrt ((b_star - ε) / c) := by
        rw [Real.le_sqrt zero_le_one (by positivity), one_pow, one_le_div hc]; exact hcle
      have h2 : 1 ≤ Real.sqrt ((b_star + ε) / c) := by
        rw [Real.le_sqrt zero_le_one (by positivity), one_pow, one_le_div hc]; linarith
      rw [min_eq_left h2, min_eq_left h1, sub_self]
      positivity
    · push Not at hcle
      have h1_lt : Real.sqrt ((b_star - ε) / c) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one hc]; exact hcle.le
      rw [min_eq_right h1_lt]
      have hmin_le : min 1 (Real.sqrt ((b_star + ε) / c)) ≤ Real.sqrt ((b_star + ε) / c) := min_le_right _ _
      have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hsbm_pos : 0 < Real.sqrt (b_star - ε) := Real.sqrt_pos.mpr hbm_pos
      have hsbp_pos : 0 < Real.sqrt (b_star + ε) := Real.sqrt_pos.mpr hbp_pos
      have hdiff_eq : Real.sqrt ((b_star + ε) / c) - Real.sqrt ((b_star - ε) / c) =
          2 * ε / (Real.sqrt c * (Real.sqrt (b_star + ε) + Real.sqrt (b_star - ε))) := by
        rw [Real.sqrt_div hbp_pos.le, Real.sqrt_div hbm_pos.le]
        have hsq1 : Real.sqrt (b_star + ε) ^ 2 = b_star + ε := Real.sq_sqrt hbp_pos.le
        have hsq2 : Real.sqrt (b_star - ε) ^ 2 = b_star - ε := Real.sq_sqrt hbm_pos.le
        field_simp [hsc_pos.ne', (add_pos hsbp_pos hsbm_pos).ne']
        nlinarith [hsq1, hsq2]
      have hden_ge : b_star ≤ Real.sqrt c * (Real.sqrt (b_star + ε) + Real.sqrt (b_star - ε)) := by
        have h1 : Real.sqrt (b_star - ε) ≤ Real.sqrt c := Real.sqrt_le_sqrt hcle.le
        have h2 : Real.sqrt (b_star - ε) ≤ Real.sqrt (b_star + ε) := Real.sqrt_le_sqrt (by linarith)
        have h3 : 2 * Real.sqrt (b_star - ε) ≤ Real.sqrt (b_star + ε) + Real.sqrt (b_star - ε) := by linarith
        have h4 : 2 * (b_star - ε) = Real.sqrt (b_star - ε) * (2 * Real.sqrt (b_star - ε)) := by
          have := Real.mul_self_sqrt hbm_pos.le; linarith
        have h5 : Real.sqrt (b_star - ε) * (2 * Real.sqrt (b_star - ε)) ≤
            Real.sqrt c * (Real.sqrt (b_star + ε) + Real.sqrt (b_star - ε)) :=
          mul_le_mul h1 h3 (by positivity) hsc_pos.le
        linarith
      calc min 1 (Real.sqrt ((b_star + ε) / c)) - Real.sqrt ((b_star - ε) / c)
          ≤ Real.sqrt ((b_star + ε) / c) - Real.sqrt ((b_star - ε) / c) := by linarith
        _ = 2 * ε / (Real.sqrt c * (Real.sqrt (b_star + ε) + Real.sqrt (b_star - ε))) := hdiff_eq
        _ ≤ 2 * ε / b_star := div_le_div_of_nonneg_left (by positivity) hb hden_ge
  -- Part (4): Dyadic midpoint perturbation via coordinate-by-coordinate telescoping
  have hpart4 : ∀ (p : ℕ) (U U_hat : Fin T → ℝ),
      (∀ l, 0 ≤ U l ∧ U l ≤ 1) →
      (∀ l, 0 ≤ U_hat l ∧ U_hat l ≤ 1) →
      (∀ l, |U_hat l - U l| ≤ (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ))) →
      (∀ j : Fin T,
        |keepBeta T 4096 j U_hat - keepBeta T 4096 j U| ≤
          (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ))) ∧
      (∀ b_star : ℝ,
        (∀ j : Fin T, (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ)) < |keepBeta T 4096 j U - b_star|) →
        ∀ j : Fin T, (b_star ≤ keepBeta T 4096 j U_hat ↔ b_star ≤ keepBeta T 4096 j U)) := by
    intro p U U_hat hU hUh hdiff
    have hpert : ∀ j : Fin T,
        |keepBeta T 4096 j U_hat - keepBeta T 4096 j U| ≤
          (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ)) := by
      intro j
      -- Hybrid sequence `V k` replacing the first `k` coordinates of `U` with `U_hat`
      let V : ℕ → Fin T → ℝ := fun k l => if l.val < k then U_hat l else U l
      have hV_bounds : ∀ k l, 0 ≤ V k l ∧ V k l ≤ 1 := fun k l => by
        dsimp only [V]; split_ifs; exact hUh l; exact hU l
      have hV0 : V 0 = U := funext fun l => by simp [V]
      have hVT : V T = U_hat := funext fun l => by simp [V, l.isLt]
      have hstep : ∀ k : Fin T,
          |keepBeta T 4096 j (V (k.val + 1)) - keepBeta T 4096 j (V k.val)| ≤
          2 * (256 : ℝ) ^ T * (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ)) := by
        intro k
        have hupd : V (k.val + 1) = Function.update (V k.val) k (U_hat k) := by
          funext l
          by_cases hlk : l = k
          · subst hlk; simp [V]
          · rw [Function.update_of_ne hlk]
            have hne : l.val ≠ k.val := fun h => hlk (Fin.ext h)
            dsimp only [V]
            by_cases hlt : l.val < k.val
            · have hlt' : l.val < k.val + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt']
            · have hgt : ¬ l.val < k.val + 1 := by omega
              simp [hlt, hgt]
        have hVk_k : V k.val k = U k := by simp [V]
        rw [hupd]
        let f : ℝ → ℝ := fun x => keepBeta T 4096 j (Function.update (V k.val) k x)
        have hmv : |f (U_hat k) - f (U k)| ≤ (2 * (256 : ℝ) ^ T) * |U_hat k - U k| := by
          have hderiv_on : ∀ x ∈ Set.Icc (min (U k) (U_hat k)) (max (U k) (U_hat k)),
              ∃ dval : ℝ, HasDerivAt f dval x ∧ |dval| ≤ 2 * (256 : ℝ) ^ T := by
            intro x hx
            have hx01 : 0 ≤ x ∧ x ≤ 1 := by
              constructor
              · exact le_trans (le_min (hU k).1 (hUh k).1) hx.1
              · exact le_trans hx.2 (max_le (hU k).2 (hUh k).2)
            have hW_b : ∀ l, 0 ≤ Function.update (V k.val) k x l ∧ Function.update (V k.val) k x l ≤ 1 := by
              intro l
              by_cases hlk : l = k
              · subst hlk; simpa using hx01
              · rw [Function.update_of_ne hlk]; exact hV_bounds k.val l
            obtain ⟨dval, hd, hd0, hdle⟩ := hpart1 j k (Function.update (V k.val) k x) hW_b
            have hf_eq : (fun y => keepBeta T 4096 j (Function.update (Function.update (V k.val) k x) k y)) = f := by
              funext y; simp [f, Function.update_idem]
            rw [hf_eq, Function.update_self] at hd
            exact ⟨dval, hd, by rw [abs_of_nonneg hd0]; exact hdle⟩
          have hmv' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := f) (f' := fun x => deriv f x)
            (s := Set.Icc (min (U k) (U_hat k)) (max (U k) (U_hat k)))
            (C := 2 * (256 : ℝ) ^ T)
            (fun x hx => by
              obtain ⟨dval, hd, _⟩ := hderiv_on x hx
              rw [hd.deriv]; exact hd.hasDerivWithinAt)
            (fun x hx => by
              obtain ⟨dval, hd, hbd⟩ := hderiv_on x hx
              rw [hd.deriv, Real.norm_eq_abs]; exact hbd)
            (convex_Icc _ _)
            ⟨min_le_left _ _, le_max_left _ _⟩
            ⟨min_le_right _ _, le_max_right _ _⟩
          simpa [Real.norm_eq_abs] using hmv'
        have hUk_eq : f (U k) = keepBeta T 4096 j (V k.val) := by
          dsimp only [f]; rw [← hVk_k, Function.update_eq_self]
        rw [← hUk_eq]
        exact hmv.trans (mul_le_mul_of_nonneg_left (hdiff k) (by positivity))
      have htel : keepBeta T 4096 j U_hat - keepBeta T 4096 j U =
          ∑ k : Fin T, (keepBeta T 4096 j (V (k.val + 1)) - keepBeta T 4096 j (V k.val)) := by
        rw [← hVT, ← hV0]
        have hsum : ∀ n : ℕ, (hn : n ≤ T) →
            ∑ k : Fin n, (keepBeta T 4096 j (V (k.val + 1)) - keepBeta T 4096 j (V k.val)) =
            keepBeta T 4096 j (V n) - keepBeta T 4096 j (V 0) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ m ih =>
              intro hm
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih (Nat.le_of_succ_le hm)]
              ring
        exact (hsum T le_rfl).symm
      have h2pow : 2 * (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(p : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one]
        ring
      calc |keepBeta T 4096 j U_hat - keepBeta T 4096 j U|
          = |∑ k : Fin T, (keepBeta T 4096 j (V (k.val + 1)) - keepBeta T 4096 j (V k.val))| := by rw [htel]
        _ ≤ ∑ k : Fin T, |keepBeta T 4096 j (V (k.val + 1)) - keepBeta T 4096 j (V k.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin T, (2 * (256 : ℝ) ^ T * (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = (T : ℝ) * (256 : ℝ) ^ T * (2 * (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ]; ring
        _ = (T : ℝ) * (256 : ℝ) ^ T * (2 : ℝ) ^ (-(p : ℝ)) := by rw [h2pow]
    refine ⟨hpert, ?_⟩
    intro b_star hgap j
    have hpj := abs_le.mp (hpert j)
    have hgj := hgap j
    constructor <;> intro h
    · by_contra hlt; push Not at hlt
      have habs : |keepBeta T 4096 j U - b_star| = b_star - keepBeta T 4096 j U := by
        rw [abs_of_neg (by linarith)]; ring
      linarith
    · have habs : |keepBeta T 4096 j U - b_star| = keepBeta T 4096 j U - b_star :=
        abs_of_nonneg (by linarith)
      linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Linear-Space Run-Length Counter Compression (`app_keep.tex` L245–261) -/

/-- Orthogonal projector onto basis states with `level x < P`: `Q = I - projGe level P`. -/
def projLt {d : Type} [DecidableEq d] (level : d → ℕ) (P : ℕ) : Matrix d d ℂ :=
  Matrix.diagonal fun x => if level x < P then 1 else 0

lemma projLt_add_projGe {d : Type} [DecidableEq d] (level : d → ℕ) (P : ℕ) :
    projLt level P + projGe level P = 1 := by
  ext x y
  simp only [Matrix.add_apply, projLt, projGe, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases h : level x < P
    · have hge : ¬ P ≤ level x := by omega
      simp [h, hge]
    · have hge : P ≤ level x := by omega
      simp [h, hge]
  · simp [hxy]

lemma projLt_hermitian {d : Type} [DecidableEq d] (level : d → ℕ) (P : ℕ) :
    (projLt level P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, projLt, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

lemma projLt_mul_self {d : Type} [Fintype d] [DecidableEq d] (level : d → ℕ) (P : ℕ) :
    projLt level P * projLt level P = projLt level P := by
  ext x y
  simp only [projLt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h]

open scoped Matrix.Norms.L2Operator in
/-- Projected-evolution Duhamel vector error bound (`app_keep.tex` L248–252):
    For any Hermitian `H`, diagonal level projector `Q = projLt level P`, initial vector `ψ₀`
    supported in `Q` (`Q ψ₀ = ψ₀`), and time `t ≥ 0`, evolving under `Q H Q` instead of `H`
    incurs vector error at most `‖(I - Q) e^{-i t H} ψ₀‖ + ∫_0^t ‖Q H (I - Q) e^{-i s H} ψ₀‖ ds`. -/
theorem projected_evol_vec_err {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (P : ℕ) (ψ₀ : EuclideanSpace ℂ d)
    (hψ₀ : ∀ x : d, P ≤ level x → ψ₀.ofLp x = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Q := projLt level P
    let HQ : HermitianMat d ℂ := ⟨Q * H.mat * Q, by
      show (Q * H.mat * Q)ᴴ = Q * H.mat * Q
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (projLt_hermitian level P).eq,
        H.H.eq, Matrix.mul_assoc]⟩
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ ≤
      occNorm level P (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) +
      ∫ s in (0 : ℝ)..t,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ := by
  intro Q HQ
  have hQ_sq : Q * Q = Q := projLt_mul_self level P
  have hQ_sum : Q + projGe level P = 1 := projLt_add_projGe level P
  have hQ_ψ₀ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q ψ₀ = ψ₀ := by
    ext x
    simp only [Matrix.ofLp_toEuclideanCLM, Q, projLt, Matrix.mulVec_diagonal]
    by_cases hx : level x < P
    · simp [hx]
    · have hge : P ≤ level x := by omega
      simp [hx, hψ₀ x hge]
  -- `M_fn(s) = e^{i s HQ} Q e^{-i s H}` has derivative `-i e^{i s HQ} Q H (I - Q) e^{-i s H}`
  let M_fn : ℝ → Matrix d d ℂ := fun s => (unitaryEvol HQ s)ᴴ * Q * unitaryEvol H s
  let M'_fn : ℝ → Matrix d d ℂ := fun s =>
    (-Complex.I) • ((unitaryEvol HQ s)ᴴ * (Q * H.mat * projGe level P) * unitaryEvol H s)
  let φ : ℝ → EuclideanSpace ℂ d := fun s => Matrix.toEuclideanCLM (𝕜 := ℂ) (M_fn s) ψ₀
  let φ' : ℝ → EuclideanSpace ℂ d := fun s => Matrix.toEuclideanCLM (𝕜 := ℂ) (M'_fn s) ψ₀
  have hφ0 : φ 0 = ψ₀ := by
    dsimp only [φ, M_fn]
    rw [unitaryEvol_zero, unitaryEvol_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact hQ_ψ₀
  have hφ'_norm : ∀ s : ℝ,
      ‖φ' s‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ := by
    intro s
    have hUHQ'_u : (unitaryEvol HQ s)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change (unitaryEvol HQ s)ᴴ * ((unitaryEvol HQ s)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary HQ s)
    have heq : φ' s = (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ s)ᴴ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)) := by
      rw [← toEuclideanCLM_mul, ← toEuclideanCLM_mul]
      ext x; simp [φ', M'_fn, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc]
    rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_toEuclideanCLM_unitary hUHQ'_u]
  -- Bound `‖φ t - ψ₀‖ ≤ ∫_0^t ‖φ' s‖ ds` via fast `ℂ`-valued scalar integral `⟪u, M_fn(s) ψ₀⟫`
  have hφ_diff_bound :
      ‖φ t - ψ₀‖ ≤ ∫ s in (0 : ℝ)..t, ‖φ' s‖ := by
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
    have hM_deriv : ∀ s : ℝ, HasDerivAt M_fn (M'_fn s) s := by
      intro s
      have h1 := hasDerivAt_unitaryEvol_conjTranspose HQ s
      have h2 := hasDerivAt_unitaryEvol H s
      have h1Q := h1.mul_const Q
      have h12 : HasDerivAt M_fn _ s := h1Q.mul h2
      refine h12.congr_deriv ?_
      dsimp only [M'_fn]
      have hHQ_mat : HQ.mat = Q * H.mat * Q := rfl
      have hP_eq : projGe level P = 1 - Q := eq_sub_of_add_eq' hQ_sum
      rw [hHQ_mat, hP_eq, Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ_sq]
      abel
    have cM' : Continuous M'_fn := by
      have c1 : Continuous (fun s => (unitaryEvol HQ s)ᴴ) :=
        continuous_matrix fun i j =>
          Complex.continuous_conj.comp ((continuous_apply_apply j i).comp (continuous_unitaryEvol HQ))
      have c2 : Continuous (fun s => unitaryEvol H s) := continuous_unitaryEvol H
      exact (continuous_const (y := (-Complex.I))).smul
        ((c1.mul (continuous_const (y := Q * H.mat * projGe level P))).mul c2)
    have hφ'_cont_norm : Continuous (fun s => ‖φ' s‖) := by
      refine Continuous.norm ?_
      refine (EuclideanSpace.equiv d ℂ).symm.continuous.comp (continuous_pi fun x => ?_)
      change Continuous fun s => (M'_fn s *ᵥ ψ₀.ofLp) x
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun y _ => ((continuous_apply_apply x y).comp cM').mul continuous_const
    set u : EuclideanSpace ℂ d := φ t - ψ₀
    let evalU : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun M => @inner ℂ _ _ u (Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ₀)
          map_add' := fun M₁ M₂ => by
            have hadd : Matrix.toEuclideanCLM (𝕜 := ℂ) (M₁ + M₂) ψ₀ =
                Matrix.toEuclideanCLM (𝕜 := ℂ) M₁ ψ₀ + Matrix.toEuclideanCLM (𝕜 := ℂ) M₂ ψ₀ := by
              ext i; simp [Matrix.ofLp_toEuclideanCLM]
            rw [hadd, inner_add_right]
          map_smul' := fun r M => by
            have hsm : Matrix.toEuclideanCLM (𝕜 := ℂ) (r • M) ψ₀ =
                (r : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ₀ := by
              ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
                Complex.real_smul, Finset.mul_sum, mul_assoc]
            rw [hsm, inner_smul_right]; simp [Complex.real_smul] }
        (‖u‖ * ‖ψ₀‖) (fun M => by
          calc ‖@inner ℂ _ _ u (Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ₀)‖
              ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ₀‖ := norm_inner_le_norm _ _
            _ ≤ ‖u‖ * (‖M‖ * ‖ψ₀‖) := mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ψ₀) (norm_nonneg _)
            _ = ‖u‖ * ‖ψ₀‖ * ‖M‖ := by ring)
    have hsc_deriv : ∀ s : ℝ, HasDerivAt (fun x => evalU (M_fn x)) (evalU (M'_fn s)) s := fun s =>
      evalU.hasFDerivAt.comp_hasDerivAt s (hM_deriv s)
    have hsc_cont : Continuous (fun s => evalU (M'_fn s)) := evalU.continuous.comp cM'
    have hftc : ∫ s in (0 : ℝ)..t, evalU (M'_fn s) = @inner ℂ _ _ u u := by
      have h0 : evalU (M_fn 0) = @inner ℂ _ _ u ψ₀ := by
        change @inner ℂ _ _ u (φ 0) = _; rw [hφ0]
      have ht_eq : evalU (M_fn t) - evalU (M_fn 0) = @inner ℂ _ _ u u := by
        rw [h0]; change @inner ℂ _ _ u (φ t) - @inner ℂ _ _ u ψ₀ = _; rw [← inner_sub_right]
      rw [← ht_eq]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hsc_deriv s)
        (hsc_cont.intervalIntegrable 0 t)
    have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ * ∫ s in (0 : ℝ)..t, ‖φ' s‖ := by
      have hlhs : ‖@inner ℂ _ _ u u‖ = ‖u‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [← hlhs, ← hftc]
      calc ‖∫ s in (0 : ℝ)..t, evalU (M'_fn s)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖evalU (M'_fn s)‖ := intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, ‖u‖ * ‖φ' s‖ :=
            intervalIntegral.integral_mono_on ht (hsc_cont.norm.intervalIntegrable 0 t)
              ((continuous_const.mul hφ'_cont_norm).intervalIntegrable 0 t)
              (fun s _ => norm_inner_le_norm u (φ' s))
        _ = ‖u‖ * ∫ s in (0 : ℝ)..t, ‖φ' s‖ := intervalIntegral.integral_const_mul _ _
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      exact intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg (φ' s))
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      nlinarith only [hsq_le, hu_pos]
  -- Norm of `Q e^{-i t H} ψ₀ - e^{-i t HQ} ψ₀` equals `‖φ t - ψ₀‖`
  have hdiff_Q :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ = ‖φ t - ψ₀‖ := by
    have hUHQ_u := unitaryEvol_unitary HQ t
    have hUU : (unitaryEvol HQ t)ᴴ * unitaryEvol HQ t = 1 := (Matrix.mem_unitaryGroup_iff').mp hUHQ_u
    have hUHQ'_u : (unitaryEvol HQ t)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change (unitaryEvol HQ t)ᴴ * ((unitaryEvol HQ t)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]; exact hUU
    rw [← norm_toEuclideanCLM_unitary hUHQ'_u]
    congr 1
    rw [map_sub, ← toEuclideanCLM_mul, ← toEuclideanCLM_mul, ← toEuclideanCLM_mul, hUU]
    ext x; simp [φ, M_fn, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc]
  have hQ_bound :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ ≤
      ∫ s in (0 : ℝ)..t,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ := by
    rw [hdiff_Q]
    calc ‖φ t - ψ₀‖ ≤ ∫ s in (0 : ℝ)..t, ‖φ' s‖ := hφ_diff_bound
      _ = ∫ s in (0 : ℝ)..t, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ := by
          simp_rw [hφ'_norm]
  -- Add omitted final tail `‖(I - Q) e^{-i t H} ψ₀‖ = occNorm level P (e^{-i t H} ψ₀)`
  have hsplit : Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level P) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀) := by
    have hsum_v : Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level P) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ := by
      ext x
      have h1 := congrFun (congrArg (· *ᵥ (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀).ofLp) hQ_sum) x
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1
      exact h1
    conv_lhs => rw [← hsum_v]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hQ_bound)

/-- Elementary Stirling lower bound `(P / e)^P ≤ P!` from the Taylor series of `exp P`. -/
lemma div_exp_pow_le_factorial (P : ℕ) :
    ((P : ℝ) / Real.exp 1) ^ P ≤ (Nat.factorial P : ℝ) := by
  have h1 : (P : ℝ) ^ P / (Nat.factorial P : ℝ) ≤ Real.exp (P : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg P) (P + 1)
    have hmem : P ∈ Finset.range (P + 1) := Finset.mem_range.mpr (Nat.lt_succ_self P)
    have hle : (P : ℝ) ^ P / (Nat.factorial P : ℝ) ≤
        ∑ i ∈ Finset.range (P + 1), (P : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (P : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hexpP : Real.exp (P : ℝ) = (Real.exp 1) ^ P := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexpP] at h1
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hfac : (0 : ℝ) < (Nat.factorial P : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos P)
  have h2 := (div_le_iff₀ hfac).mp h1
  linarith

/-- Occupation tail bound `(2 a)^P / √(P!) ≤ 2^(-P)` whenever `64 a^2 ≤ P` (`app_keep.tex` L74–75). -/
lemma occupation_tail_le_two_neg_pow {a : ℝ} (ha : 0 ≤ a) {P : ℕ}
    (hP : 64 * a ^ 2 ≤ (P : ℝ)) :
    (2 * a) ^ P / Real.sqrt (Nat.factorial P) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
    have hfac_pos : (0 : ℝ) < (Nat.factorial P : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos P)
    have hst : ((P : ℝ) / Real.exp 1) ^ P ≤ (Nat.factorial P : ℝ) := div_exp_pow_le_factorial P
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h4a : 16 * a ^ 2 * Real.exp 1 ≤ (P : ℝ) := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    have hsq_le : ((2 * a) ^ P) ^ 2 * ((2 : ℝ) ^ P) ^ 2 ≤ (Nat.factorial P : ℝ) := by
      have hLHS : ((2 * a) ^ P) ^ 2 * ((2 : ℝ) ^ P) ^ 2 = (16 * a ^ 2) ^ P := by
        rw [← pow_mul, ← pow_mul, mul_comm P 2, pow_mul, pow_mul, ← mul_pow]
        congr 1; ring
      have h16 : (16 * a ^ 2) ^ P ≤ ((P : ℝ) / Real.exp 1) ^ P := by
        refine pow_le_pow_left₀ (by positivity) ?_ P
        rw [le_div_iff₀ (Real.exp_pos 1)]; exact h4a
      rw [hLHS]; exact h16.trans hst
    have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
    rw [_root_.zpow_neg, zpow_natCast, div_le_iff₀ (Real.sqrt_pos.mpr hfac_pos),
      mul_comm ((2 : ℝ) ^ P)⁻¹, ← div_eq_mul_inv, le_div_iff₀ h2P_pos]
    have hnn : 0 ≤ (2 * a) ^ P * (2 : ℝ) ^ P := by positivity
    have hsq_rhs : (Real.sqrt (Nat.factorial P)) ^ 2 = (Nat.factorial P : ℝ) :=
      Real.sq_sqrt hfac_pos.le
    have hsq_lhs : ((2 * a) ^ P * (2 : ℝ) ^ P) ^ 2 ≤ (Real.sqrt (Nat.factorial P)) ^ 2 := by
      rw [mul_pow, hsq_rhs]; exact hsq_le
    nlinarith only [hsq_lhs, hnn, Real.sqrt_nonneg (Nat.factorial P)]

/-- Concrete unary run-length encoding of `M` counters with total `< P` into `M + P` bits:
    `1^{m_0} 0 1^{m_1} 0 ... 1^{m_{M-1}} 0 0^{P - 1 - ∑ m_i}` (`app_keep.tex` L253). -/
def encodeRuns {M P : ℕ} (c : Fin M → ℕ) : List Bool :=
  let body : List Bool := (List.finRange M).flatMap (fun i => List.replicate (c i) true ++ [false])
  body ++ List.replicate (M + P - body.length) false

lemma encodeRuns_length {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P) :
    (encodeRuns (P := P) c).length = M + P := by
  unfold encodeRuns
  have hbody_len : ((List.finRange M).flatMap (fun i => List.replicate (c i) true ++ [false])).length =
      (∑ i : Fin M, c i) + M := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange M).map (fun i => (List.replicate (c i) true ++ [false]).length)).sum =
        ∑ i : Fin M, (c i + 1) := by
      have h1 : (List.finRange M).map (fun i => (List.replicate (c i) true ++ [false]).length) =
          (List.finRange M).map (fun i => c i + 1) := by
        refine List.map_congr_left fun i _ => by simp
      rw [h1]
      rw [← Fin.sum_univ_def]
    rw [hmap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  simp only [List.length_append, List.length_replicate, hbody_len]
  omega

/-- Decode the first `M` unary runs `1^{m_i} 0` from a `List Bool`. -/
def decodeRunsList : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k + 1, bs =>
      let m := (bs.takeWhile (· = true)).length
      let rest := (bs.dropWhile (· = true)).drop 1
      m :: decodeRunsList k rest

private lemma decodeRunsList_append_zero (k : ℕ) (cs : List ℕ) (pad : List Bool) (hk : cs.length = k) :
    decodeRunsList k (cs.flatMap (fun m => List.replicate m true ++ [false]) ++ pad) = cs := by
  induction k generalizing cs with
  | zero =>
      cases cs with
      | nil => rfl
      | cons _ _ => simp at hk
  | succ k ih =>
      cases cs with
      | nil => simp at hk
      | cons m ms =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
          simp only [List.flatMap_cons, List.append_assoc, decodeRunsList]
          have htake : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad))).takeWhile (· = true) =
              List.replicate m true := by
            induction m with
            | zero => simp
            | succ n ihn => simp [List.replicate_succ]
          have hdrop : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad))).dropWhile (· = true) =
              false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad) := by
            induction m with
            | zero => simp
            | succ n ihn => simp [List.replicate_succ]
          simp only [List.cons_append, List.nil_append] at htake hdrop ⊢
          rw [htake, hdrop, List.length_replicate, List.drop_succ_cons, List.drop_zero, ih ms hk]

/-- Exact injectivity of the `(M + P)`-bit run-length encoding `encodeRuns` on all counter vectors
    with total `< P` (`app_keep.tex` L253–257). -/
lemma encodeRuns_injective {M P : ℕ} {c₁ c₂ : Fin M → ℕ}
    (h1 : ∑ i : Fin M, c₁ i < P) (h2 : ∑ i : Fin M, c₂ i < P)
    (heq : encodeRuns (P := P) c₁ = encodeRuns (P := P) c₂) :
    c₁ = c₂ := by
  have hdec : ∀ c : Fin M → ℕ,
      decodeRunsList M (encodeRuns (P := P) c) = (List.finRange M).map c := by
    intro c
    unfold encodeRuns
    have hmap_eq : (List.finRange M).flatMap (fun i => List.replicate (c i) true ++ [false]) =
        ((List.finRange M).map c).flatMap (fun m => List.replicate m true ++ [false]) := by
      rw [List.flatMap_map]
    rw [hmap_eq]
    exact decodeRunsList_append_zero M ((List.finRange M).map c) _ (by simp)
  have hlist : (List.finRange M).map c₁ = (List.finRange M).map c₂ := by
    rw [← hdec c₁, ← hdec c₂, heq]
  funext i
  have hi1 : i.val < ((List.finRange M).map c₁).length := by simp [i.isLt]
  have hi2 : i.val < ((List.finRange M).map c₂).length := by simp [i.isLt]
  have hget := congrArg (fun l => l[i.val]?) hlist
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
  exact hget

open scoped Matrix.Norms.L2Operator in
/-- **Appendix B.3 Linear-Space Run-Length Counter Compression (`app_keep.tex` L245–261):**
    1. Compressing a tridiagonal keep-pulse Hamiltonian `H` (starting at level `0` with transition
       norm `≤ a √m`, `a = b_* √(r M)`) to total count `< P` (`P ≥ 64 r b_*^2 M`) via `Q = projLt level P`:
       - By `lem_occupation` (`WUP.WeakMeasurement.lem_occupation`), for every `0 ≤ s ≤ 2`,
         `occNorm level P (e^{-i s H} ψ₀) ≤ 2^(-P)`.
       - By `projected_evol_vec_err`, evolving under `Q H Q` over `t ∈ [0, 1]` with boundary
         source norm `‖Q H (I - Q)‖ ≤ 2 b_* √(r P M)` incurs vector error at most
         `(1 + 2 b_* √(r P M)) * 2^(-P)` (and `≤ T * (1 + 2 b_* √(r P M)) * 2^(-P)` across `T` pulses).
    2. Every counter vector `(m_0, ..., m_{M-1})` with `∑ m_i < P` encodes injectively into `M + P`
       bits via `encodeRuns` (`1^{m_i} 0` padded with zeros), and decrementing run `i` (`m_i > 0`)
       reversibly maps `m_i ↦ m_i - 1` while keeping total `< P` (recovering `m_i = m'_i + 1`
       for uncomputation). -/
theorem run_length_counter_compression {M P T : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (ψ₀ : EuclideanSpace ℂ d)
    (hψ_norm : ‖ψ₀‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → ψ₀.ofLp x = 0)
    (hH_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0)
    {r : ℕ} {b_star : ℝ} (hb : 0 ≤ b_star)
    (hH_block : ∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ b_star * Real.sqrt ((r : ℝ) * (M : ℝ)) * Real.sqrt m)
    (hH_bdry : ‖projLt level P * H.mat * projGe level P‖ ≤ 2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)))
    (hP_ge : 64 * (r : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P : ℝ))
    (hP_pos : 0 < P) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let Q := projLt level P
    let HQ : HermitianMat d ℂ := ⟨Q * H.mat * Q, by
      show (Q * H.mat * Q)ᴴ = Q * H.mat * Q
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (projLt_hermitian level P).eq,
        H.H.eq, Matrix.mul_assoc]⟩
    -- (1) Single-pulse & `T`-pulse projected-evolution vector error via `lem_occupation` + Duhamel
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      occNorm level P (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀) ≤ (2 : ℝ) ^ (-(P : ℤ))) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ ≤
      (1 + 2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) ∧
    (T : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ ≤
      (T : ℝ) * (1 + 2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) ∧
    -- (2) Concrete `(M + P)`-bit injective run-length encoding + reversible decrement on run `i`
    (∀ (c : Fin M → ℕ), ∑ i : Fin M, c i < P →
      (encodeRuns (P := P) c).length = M + P ∧
      ∀ (i : Fin M), 0 < c i →
        let c' := Function.update c i (c i - 1)
        ∑ j : Fin M, c' j < P ∧
        (encodeRuns (P := P) c').length = M + P ∧
        Function.update c' i (c' i + 1) = c) := by
  intro Q HQ
  set a : ℝ := b_star * Real.sqrt ((r : ℝ) * (M : ℝ))
  have ha_nn : 0 ≤ a := by positivity
  have h64a : 64 * a ^ 2 ≤ (P : ℝ) := by
    have hsq : a ^ 2 = b_star ^ 2 * ((r : ℝ) * (M : ℝ)) := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq]; linarith
  have hocc_le : ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      occNorm level P (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
    intro s hs0 hs2
    have ho := lem_occupation H level ψ₀ hψ_norm hψ_zero hH_tridiag ha_nn hH_block P hs0
    have has : (a * s) ^ P ≤ (2 * a) ^ P :=
      pow_le_pow_left₀ (mul_nonneg ha_nn hs0) (by nlinarith) P
    calc occNorm level P (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)
        ≤ (a * s) ^ P / Real.sqrt (Nat.factorial P) := ho
      _ ≤ (2 * a) ^ P / Real.sqrt (Nat.factorial P) :=
          div_le_div_of_nonneg_right has (Real.sqrt_nonneg _)
      _ ≤ (2 : ℝ) ^ (-(P : ℤ)) := occupation_tail_le_two_neg_pow ha_nn h64a
  have hψ_P : ∀ x : d, P ≤ level x → ψ₀.ofLp x = 0 := fun x hx => hψ_zero x (by omega)
  have hproj := projected_evol_vec_err H level P ψ₀ hψ_P ht0
  have hbdry_pt : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ ≤
      2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := by
    intro s hs0 hst
    have hprojGe_sq : projGe level P * projGe level P = projGe level P := by
      ext x y; simp only [projGe, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases h : x = y
      · subst h; split_ifs <;> simp
      · simp [h]
    have hrew : Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level P)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)) := by
      rw [← toEuclideanCLM_mul (Q * H.mat * projGe level P) (projGe level P),
        Matrix.mul_assoc (Q * H.mat), hprojGe_sq]
    rw [hrew]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level P)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀))‖
        ≤ ‖Q * H.mat * projGe level P‖ *
            occNorm level P (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀) :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) :=
          mul_le_mul hH_bdry (hocc_le s hs0 (by linarith)) (norm_nonneg _) (by positivity)
  have hint_cont : Continuous (fun s : ℝ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖) := by
    refine Continuous.norm ?_
    refine (EuclideanSpace.equiv d ℂ).symm.continuous.comp (continuous_pi fun x => ?_)
    change Continuous fun s => ((Q * H.mat * projGe level P) *ᵥ (unitaryEvol H s *ᵥ ψ₀.ofLp)) x
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
    exact continuous_finsetSum _ fun z _ => ((continuous_apply_apply y z).comp (continuous_unitaryEvol H)).mul continuous_const
  have hint_le : ∫ s in (0 : ℝ)..t,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖ ≤
      2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := by
    calc ∫ s in (0 : ℝ)..t,
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * projGe level P)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ₀)‖
        ≤ ∫ _s in (0 : ℝ)..t,
            (2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ))) :=
          intervalIntegral.integral_mono_on ht0 (hint_cont.intervalIntegrable 0 t)
            intervalIntegrable_const (fun s hs => hbdry_pt s hs.1 hs.2)
      _ = t * (2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ))) := by
          simp [intervalIntegral.integral_const]; ring
      _ ≤ 1 * (2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ))) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = 2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(P : ℤ)) := one_mul _
  have hvec_err :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ₀ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol HQ t) ψ₀‖ ≤
      (1 + 2 * b_star * Real.sqrt ((r : ℝ) * (P : ℝ) * (M : ℝ))) * (2 : ℝ) ^ (-(P : ℤ)) := by
    have htail := hocc_le t ht0 (by linarith)
    linarith
  refine ⟨hocc_le, hvec_err, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hvec_err (Nat.cast_nonneg T)
    linarith
  · intro c hc
    refine ⟨encodeRuns_length c hc, fun i hi => ?_⟩
    let c' := Function.update c i (c i - 1)
    have hsum' : ∑ j : Fin M, c' j < P := by
      have hle : ∑ j : Fin M, c' j ≤ ∑ j : Fin M, c j := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [c']
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
      exact lt_of_le_of_lt hle hc
    refine ⟨hsum', encodeRuns_length c' hsum', ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [Function.update_of_ne hji]

end CounterCost

end

end WUP.GeneralTomography
