/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.Core:
Re-exports WUP.GeneralTomography.GatesCore (App. G.0-G.1 & App. B.3) and proves:
- Appendix H.4 Space Core (Filtered effect sum bound & lem_reusable_product block encoding,
  pilot survival-time order-statistic Beta inverse & binomial tail, eq:flip-count-pilot,
  Blueprint §4.5 X >= 2^12 M^3 cold-start coupling),
- Appendix H.3 Compile Helpers (Hoeffding abort threshold bound & LCU simulation scale for
  lem_shared_qsvt_compile).
-/

import WUP.GeneralTomography.GatesCore

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix ComplexOrder
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 3: Appendix H.4 Space Core (`app_space.tex` L1–82)
    Filtered effect sum bound & `lem_reusable_product` block encoding of `Q = C^(T-1)` and `Q E_i Q`,
    pilot order-statistic Beta inverse (`E[1/U] = 1024`) & binomial tail (`≤ 1 / (512 q)`),
    `eq:flip-count-pilot`, and Blueprint §4.5 `X ≥ 2^12 M^3` cold-start coupling. -/

section ProbeSpaceCore

/-- Bridge between real scalar multiplication on complex matrices and complex scalar multiplication. -/
private lemma real_smul_mat_eq {d : Type} (r : ℝ) (M : Matrix d d ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- Explicit trace formula for `MState.exp_val` using `ω.m`. -/
private lemma exp_val_eq_re_trace {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) (H : HermitianMat d ℂ) :
    ω.exp_val H = RCLike.re (ω.m * H.mat).trace := by
  change RCLike.re (ω.M.mat * H.mat).trace = RCLike.re (ω.m * H.mat).trace
  rw [MState.mat_M]

/-- Expectation of `0` under any mixed state is `0`. -/
private lemma exp_val_zero_eq {d : Type} [Fintype d] [DecidableEq d] (ω : MState d) :
    ω.exp_val 0 = 0 := by
  rw [exp_val_eq_re_trace, HermitianMat.mat_zero, Matrix.mul_zero, Matrix.trace_zero, map_zero]

/-- Expectation of a positive semidefinite Hermitian matrix under any mixed state is nonnegative. -/
private lemma exp_val_nonneg_of_zero_le {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) {H : HermitianMat d ℂ} (hH : 0 ≤ H) : 0 ≤ ω.exp_val H := by
  have h := ω.exp_val_le_exp_val hH
  rwa [exp_val_zero_eq] at h

/-- Linearity of `MState.exp_val` over finite sums. -/
private lemma exp_val_sum_finset {d : Type} [Fintype d] [DecidableEq d] {ι : Type*}
    (ω : MState d) (s : Finset ι) (f : ι → HermitianMat d ℂ) :
    ω.exp_val (∑ i ∈ s, f i) = ∑ i ∈ s, ω.exp_val (f i) := by
  rw [exp_val_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => (exp_val_eq_re_trace ω (f i)).symm

/-- Inner-product identity `⟨v, A† B v⟩ = ∑_x conj((A v)_x) * (B v)_x`. -/
private lemma vecExpVal_conjTranspose_mul {d : Type} [Fintype d] [DecidableEq d]
    (v : EuclideanSpace ℂ d) (A B : Matrix d d ℂ) :
    vecExpVal v (Aᴴ * B) =
      ∑ x : d, starRingEnd ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp x := by
  simp only [vecExpVal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Pi.star_apply, Complex.star_def]
  have hL : (∑ a : d, starRingEnd ℂ (v.ofLp a) * ∑ c : d, (Aᴴ * B) a c * v.ofLp c) =
      ∑ x : d, ∑ a : d, ∑ c : d,
        starRingEnd ℂ (A x a) * starRingEnd ℂ (v.ofLp a) * (B x c * v.ofLp c) := by
    have h1 : ∀ a : d, starRingEnd ℂ (v.ofLp a) * ∑ c : d, (Aᴴ * B) a c * v.ofLp c =
        ∑ x : d, ∑ c : d, starRingEnd ℂ (A x a) * starRingEnd ℂ (v.ofLp a) * (B x c * v.ofLp c) := by
      intro a
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
  have hR : (∑ x : d, starRingEnd ℂ (∑ a : d, A x a * v.ofLp a) * ∑ c : d, B x c * v.ofLp c) =
      ∑ x : d, ∑ a : d, ∑ c : d,
        starRingEnd ℂ (A x a) * starRingEnd ℂ (v.ofLp a) * (B x c * v.ofLp c) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Finset.mul_sum]
  exact hL.trans hR.symm

/-- Elementary scalar filter inequality (`app_space.tex` L25):
    `x * (1 - x)^(2 (T - 1)) ≤ 1 / T` for all `x ∈ [0, 1]` and `T ≥ 1`. -/
lemma scalar_filter_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    x * (1 - x) ^ (2 * (T - 1)) ≤ 1 / (T : ℝ) := by
  by_cases hT1 : T = 1
  · subst hT1; simpa using hx1
  · have hT2 : 2 ≤ T := by omega
    set k : ℕ := 2 * (T - 1)
    have hk_ge_T : T ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hx_zero : x = 0
    · subst hx_zero; simp [hT_pos.le]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
      have h1mx : 1 - x ≤ (1 + x)⁻¹ := by
        have hpos1 : 0 < 1 + x := by linarith
        rw [← one_div, le_div_iff₀ hpos1]
        nlinarith
      have hpow : (1 - x) ^ k ≤ ((1 + x) ^ k)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by linarith) h1mx k
      have hbern : 1 + (k : ℝ) * x ≤ (1 + x) ^ k :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) k
      have h1kx_pos : 0 < 1 + (k : ℝ) * x := by positivity
      have hinv_le : ((1 + x) ^ k)⁻¹ ≤ (1 + (k : ℝ) * x)⁻¹ :=
        inv_anti₀ h1kx_pos hbern
      have hxk : x * (1 + (k : ℝ) * x)⁻¹ ≤ 1 / (k : ℝ) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ h1kx_pos hk_pos, one_mul]
        linarith
      have hkT : 1 / (k : ℝ) ≤ 1 / (T : ℝ) :=
        one_div_le_one_div_of_le hT_pos (by exact_mod_cast hk_ge_T)
      calc x * (1 - x) ^ k
          ≤ x * ((1 + x) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hpow hx0
        _ ≤ x * (1 + (k : ℝ) * x)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hx0
        _ ≤ 1 / (k : ℝ) := hxk
        _ ≤ 1 / (T : ℝ) := hkT

/-- Spectral functional calculus inequality on a Hermitian matrix `P`:
    for any real functions `f ≤ g` on the eigenvalues of `P`,
    `U diag(g λ) U† - U diag(f λ) U†` is positive semidefinite. -/
private lemma spectral_diag_le {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (f g : ℝ → ℝ)
    (hfg : ∀ e : d, f (P.H.eigenvalues e) ≤ g (P.H.eigenvalues e)) :
    ((P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => (g (P.H.eigenvalues e) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ -
     (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => (f (P.H.eigenvalues e) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ).PosSemidef := by
  set U : Matrix d d ℂ := (P.H.eigenvectorUnitary : Matrix d d ℂ)
  have hsub : U * Matrix.diagonal (fun e => (g (P.H.eigenvalues e) : ℂ)) * Uᴴ -
      U * Matrix.diagonal (fun e => (f (P.H.eigenvalues e) : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun e => ((g (P.H.eigenvalues e) - f (P.H.eigenvalues e) : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; ext e; simp
  rw [hsub]
  have hdiag : (Matrix.diagonal (fun e => ((g (P.H.eigenvalues e) - f (P.H.eigenvalues e) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro e
    exact_mod_cast sub_nonneg.mpr (hfg e)
  exact hdiag.mul_mul_conjTranspose_same U

/-- Spectral decomposition of a polynomial `P^a * (1 - P)^b` of a Hermitian matrix `P`. -/
private lemma spectral_poly_mat {d : Type} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (a b : ℕ) :
    P.mat ^ a * (1 - P.mat) ^ b =
      (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => ((P.H.eigenvalues e ^ a * (1 - P.H.eigenvalues e) ^ b : ℝ) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
  set U : Matrix d d ℂ := (P.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp P.H.eigenvectorUnitary.2
  have hP_spec : P.mat = U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      P.H.spectral_theorem
  have h1mP_spec : 1 - P.mat = U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix d d ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    calc (1 : Matrix d d ℂ) - P.mat
        = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ -
          U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) * Uᴴ := by rw [← h1, ← hP_spec]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℂ)) -
            Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ))) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_sub]; congr 2; ext e; simp
  have hmul_conj : ∀ (v w : d → ℂ),
      (U * Matrix.diagonal v * Uᴴ) * (U * Matrix.diagonal w * Uᴴ) =
        U * Matrix.diagonal (fun e => v e * w e) * Uᴴ := by
    intro v w
    calc (U * Matrix.diagonal v * Uᴴ) * (U * Matrix.diagonal w * Uᴴ)
        = U * Matrix.diagonal v * (Uᴴ * U) * Matrix.diagonal w * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal v * Matrix.diagonal w) * Uᴴ := by
          rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun e => v e * w e) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
  have hpow_conj : ∀ (v : d → ℂ) (k : ℕ),
      (U * Matrix.diagonal v * Uᴴ) ^ k = U * Matrix.diagonal (fun e => v e ^ k) * Uᴴ := by
    intro v k
    induction k with
    | zero => simp [Matrix.diagonal_one, hUU]
    | succ m ih =>
        rw [pow_succ, ih, hmul_conj]
        rfl
  calc P.mat ^ a * (1 - P.mat) ^ b
      = (U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) * Uᴴ) ^ a *
        (U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ)) * Uᴴ) ^ b := by
          rw [← hP_spec, ← h1mP_spec]
    _ = (U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ) ^ a) * Uᴴ) *
        (U * Matrix.diagonal (fun e => ((1 - P.H.eigenvalues e : ℝ) : ℂ) ^ b) * Uᴴ) := by
          rw [hpow_conj, hpow_conj]
    _ = U * Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ) ^ a * ((1 - P.H.eigenvalues e : ℝ) : ℂ) ^ b) * Uᴴ :=
          hmul_conj _ _
    _ = U * Matrix.diagonal (fun e => ((P.H.eigenvalues e ^ a * (1 - P.H.eigenvalues e) ^ b : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext e; push_cast; rfl

/-- Filtered effect `Q E Q / 2` as a `HermitianMat`. -/
def filteredEffect {d : Type} [Fintype d] [DecidableEq d]
    (Q E : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Q.mat * E.mat * Q.mat), by
    show (((1 / 2 : ℝ) : ℂ) • (Q.mat * E.mat * Q.mat))ᴴ = ((1 / 2 : ℝ) : ℂ) • (Q.mat * E.mat * Q.mat)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Q.H.eq, E.H.eq, Matrix.mul_assoc]⟩

/-- Hermitian power `C ^ k` as a `HermitianMat`. -/
def hermPow {d : Type} [Fintype d] [DecidableEq d] (C : HermitianMat d ℂ) (k : ℕ) :
    HermitianMat d ℂ :=
  ⟨C.mat ^ k, by
    induction k with
    | zero => exact Matrix.isHermitian_one
    | succ m ih =>
        have ih' : (C.mat ^ m)ᴴ = C.mat ^ m := ih
        show (C.mat ^ (m + 1))ᴴ = C.mat ^ (m + 1)
        calc (C.mat ^ (m + 1))ᴴ = (C.mat ^ m * C.mat)ᴴ := by rw [pow_succ]
          _ = C.matᴴ * (C.mat ^ m)ᴴ := Matrix.conjTranspose_mul _ _
          _ = C.mat * C.mat ^ m := by rw [C.H.eq, ih']
          _ = C.mat ^ (m + 1) := (pow_succ' _ _).symm⟩

/-- Hermitian conjugation `Q A Q` bundled as a `HermitianMat`. -/
def conjHerm {d : Type} [Fintype d] [DecidableEq d]
    (Q A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨Q.mat * A.mat * Q.mat, by
    show (Q.mat * A.mat * Q.mat)ᴴ = Q.mat * A.mat * Q.mat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q.H.eq, A.H.eq, Matrix.mul_assoc]⟩

/-- Conjugate `A` by `Q` (`Q A Q`) preserves Loewner order `A ≤ B`. -/
lemma conj_herm_le {d : Type} [Fintype d] [DecidableEq d]
    (Q A B : HermitianMat d ℂ) (hAB : A ≤ B) :
    conjHerm Q A ≤ conjHerm Q B := by
  rw [HermitianMat.le_iff] at hAB ⊢
  have hsub : (conjHerm Q B - conjHerm Q A).mat = Q.mat * (B - A).mat * Q.matᴴ := by
    rw [Q.H.eq]
    change Q.mat * B.mat * Q.mat - Q.mat * A.mat * Q.mat = Q.mat * (B.mat - A.mat) * Q.mat
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact hAB.mul_mul_conjTranspose_same Q.mat

open scoped Matrix.Norms.L2Operator in
/-- **Appendix H.4 Filtered Effect Sum Bound & Block Encoding (`app_space.tex` L20–26, L72–73):**
    For `M ≥ 1` effects `0 ≤ E_i ≤ I`, `P = M⁻¹ ∑_i E_i`, `C = I - P`, `Q = C^{T-1}` (`T ≥ 1`),
    `R'_i = Q E_i Q / 2`, and `D'_i = R'_i / 2`:
    1. `0 ≤ R'_i ≤ (1/2) I` and `(R'_i)^2 ≤ D'_i`.
    2. `∑_i D'_i ≤ (M / (4 T)) I` (exact `W = M / T` bound via `x (1 - x)^(2(T-1)) ≤ 1/T`).
    3. Given exact zero-block encodings `U_E i` of `E_i` and `U_Ec i` of `I - E_i` on `QubitVec a`,
       averaging `U_Ec i` gives an exact zero-block encoding `U_C` of `C`, and `lem_reusable_product`
       gives exact zero-block encodings of `Q = C^{T-1}` (in `T - 1` calls) and `Q E_i Q`
       (in `2 T - 1` calls) with `O(a + log(M) + log(2 T))` auxiliary qubits. -/
theorem filtered_effect_sum_bound {M T a : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    [NeZero M]
    (hM : 1 ≤ M) (hT : 1 ≤ T)
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (U_E U_Ec : Fin M → Matrix (QubitVec a × d) (QubitVec a × d) ℂ)
    (hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (QubitVec a × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (QubitVec a × d) ℂ)
    (hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat)
    (hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let C : HermitianMat d ℂ := 1 - P
    let Q : HermitianMat d ℂ := hermPow C (T - 1)
    let R' : Fin M → HermitianMat d ℂ := fun i => filteredEffect Q (E i)
    let D' : Fin M → HermitianMat d ℂ := fun i => (1 / 2 : ℝ) • R' i
    -- (1) Bounds `0 ≤ R'_i ≤ I/2` and `(R'_i)^2 ≤ D'_i`
    (∀ i, 0 ≤ R' i ∧ R' i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ∧ (R' i) ^ 2 ≤ D' i) ∧
    -- (2) Filtered sum bound `∑_i D'_i ≤ (M / (4 T)) I`
    (∑ i : Fin M, D' i ≤ ((M : ℝ) / (4 * (T : ℝ))) • (1 : HermitianMat d ℂ)) ∧
    -- (3) Exact block encodings of `C`, `Q = C^(T-1)`, and `Q E_i Q` via `reusableProdUnitary`
    (∃ (U_C : Matrix ((Fin M × QubitVec a) × d) ((Fin M × QubitVec a) × d) ℂ)
       (U_Q : Matrix ((ZMod (2 ^ counterBits (T - 1)) × (Fin M × QubitVec a)) × d)
                     ((ZMod (2 ^ counterBits (T - 1)) × (Fin M × QubitVec a)) × d) ℂ)
       (U_QEQ : Fin M → Matrix ((ZMod (2 ^ counterBits (2 * T - 1)) × (Fin M × QubitVec a)) × d)
                               ((ZMod (2 ^ counterBits (2 * T - 1)) × (Fin M × QubitVec a)) × d) ℂ),
       IsBlockEncoding U_C C.mat 1 0 ∧
       IsBlockEncoding U_Q Q.mat 1 0 ∧
       ∀ i, IsBlockEncoding (U_QEQ i) (Q.mat * (E i).mat * Q.mat) 1 0) := by
  intro P C Q R' D'
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hP0 : 0 ≤ P := by
    dsimp only [P]
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr hMR_pos.le)
  have hP1 : P ≤ 1 := by
    dsimp only [P]
    rw [HermitianMat.le_iff]
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
        HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix d d ℂ) = (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix d d ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMR_pos.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMR_pos.le)
  have hP_eig : ∀ e : d, 0 ≤ P.H.eigenvalues e ∧ P.H.eigenvalues e ≤ 1 := fun e =>
    ⟨(HermitianMat.zero_le_iff.mp hP0).eigenvalues_nonneg e,
     HermitianMat.le_smul_one_imp_eigenvalues_le P 1 (by simpa using hP1) e⟩
  -- `Q^2 ≤ 1` from spectral decomposition of `P`
  have hQ_sq_le1 : hermPow C (2 * (T - 1)) ≤ 1 := by
    have hle := spectral_diag_le P (fun x => (1 - x) ^ (2 * (T - 1))) (fun _ => 1) fun e => by
      have ⟨h0, h1⟩ := hP_eig e
      exact pow_le_one₀ (by linarith) (by linarith)
    have hL : (hermPow C (2 * (T - 1))).mat =
        (P.H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (2 * (T - 1)) : ℝ) : ℂ)) *
          (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have h := spectral_poly_mat P 0 (2 * (T - 1))
      simpa [hermPow, C] using h
    have hR : (1 : HermitianMat d ℂ).mat =
        (P.H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) *
          (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have hUU : (P.H.eigenvectorUnitary : Matrix d d ℂ) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
      simp [Matrix.diagonal_one, hUU]
    rw [HermitianMat.le_iff]
    change ((1 : HermitianMat d ℂ).mat - (hermPow C (2 * (T - 1))).mat).PosSemidef
    rw [hL, hR]
    exact hle
  -- Part (1): `0 ≤ R'_i ≤ (1/2) I` and `(R'_i)^2 ≤ D'_i`
  have hpart1 : ∀ i, 0 ≤ R' i ∧ R' i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ∧ (R' i) ^ 2 ≤ D' i := by
    intro i
    have hR0 : 0 ≤ R' i := by
      rw [HermitianMat.zero_le_iff]
      change (((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat)).PosSemidef
      have h1 : (Q.mat * (E i).mat * Q.matᴴ).PosSemidef :=
        (HermitianMat.zero_le_iff.mp (hE0 i)).mul_mul_conjTranspose_same Q.mat
      rw [Q.H.eq] at h1
      rw [← real_smul_mat_eq]
      exact h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hR_le_half : R' i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
      have hconj := conj_herm_le Q (E i) 1 (hE1 i)
      have hQ2 : conjHerm Q 1 = hermPow C (2 * (T - 1)) := by
        apply HermitianMat.ext
        change Q.mat * (1 : Matrix d d ℂ) * Q.mat = C.mat ^ (2 * (T - 1))
        rw [Matrix.mul_one]
        change C.mat ^ (T - 1) * C.mat ^ (T - 1) = C.mat ^ (2 * (T - 1))
        rw [← pow_add, two_mul]
      have hQEQ_le1 : conjHerm Q (E i) ≤ 1 := by
        calc conjHerm Q (E i) ≤ conjHerm Q 1 := hconj
          _ = hermPow C (2 * (T - 1)) := hQ2
          _ ≤ 1 := hQ_sq_le1
      rw [HermitianMat.le_iff] at hQEQ_le1 ⊢
      have hsub : ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - R' i).mat =
          (1 / 2 : ℝ) • (1 - Q.mat * (E i).mat * Q.mat) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
        change (1 / 2 : ℝ) • (1 : Matrix d d ℂ) - ((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat) = _
        rw [← real_smul_mat_eq, smul_sub]
      rw [hsub]
      exact hQEQ_le1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsq_le : (R' i) ^ 2 ≤ D' i := by
      have hReig : ∀ e : d, 0 ≤ (R' i).H.eigenvalues e ∧ (R' i).H.eigenvalues e ≤ 1 / 2 := fun e =>
        ⟨(HermitianMat.zero_le_iff.mp hR0).eigenvalues_nonneg e,
         HermitianMat.le_smul_one_imp_eigenvalues_le (R' i) (1 / 2) hR_le_half e⟩
      have hle := spectral_diag_le (R' i) (fun x => x ^ 2) (fun x => (1 / 2) * x) fun e => by
        have ⟨h0, h1⟩ := hReig e; nlinarith
      have hL : ((R' i) ^ 2).mat =
          ((R' i).H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => (((R' i).H.eigenvalues e ^ 2 : ℝ) : ℂ)) *
            ((R' i).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        have h := spectral_poly_mat (R' i) 2 0
        simpa [HermitianMat.mat_pow] using h
      have hR_mat : (D' i).mat =
          ((R' i).H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => (((1 / 2 : ℝ) * (R' i).H.eigenvalues e : ℝ) : ℂ)) *
            ((R' i).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        have h := spectral_poly_mat (R' i) 1 0
        simp only [pow_one, pow_zero, mul_one] at h
        dsimp only [D']
        rw [HermitianMat.mat_smul, real_smul_mat_eq]
        calc ((1 / 2 : ℝ) : ℂ) • (R' i).mat
            = ((1 / 2 : ℝ) : ℂ) • (((R' i).H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => ((R' i).H.eigenvalues e : ℂ)) *
                ((R' i).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ) := congrArg (((1 / 2 : ℝ) : ℂ) • ·) h
          _ = ((R' i).H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => (((1 / 2 : ℝ) * (R' i).H.eigenvalues e : ℝ) : ℂ)) *
                ((R' i).H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
              congr 2; congr 1; ext e; simp
      rw [HermitianMat.le_iff]
      change ((D' i).mat - ((R' i) ^ 2).mat).PosSemidef
      rw [hL, hR_mat]; exact hle
    exact ⟨hR0, hR_le_half, hsq_le⟩
  -- Part (2): `∑_i D'_i = (M / 4) • (P * (1 - P)^(2(T-1))) ≤ (M / (4 T)) I`
  have hpart2 : ∑ i : Fin M, D' i ≤ ((M : ℝ) / (4 * (T : ℝ))) • (1 : HermitianMat d ℂ) := by
    have hsum_mat : (∑ i : Fin M, D' i).mat =
        (((M : ℝ) / 4 : ℝ) : ℂ) • (P.mat * (1 - P.mat) ^ (2 * (T - 1))) := by
      rw [HermitianMat.mat_finset_sum]
      have hE_sum : ∑ i : Fin M, (E i).mat = ((M : ℝ) : ℂ) • P.mat := by
        dsimp only [P]
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, real_smul_mat_eq, smul_smul,
          Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMR_pos.ne'), one_smul]
      have hcomm : Q.mat * P.mat = P.mat * Q.mat := by
        have h1 : (1 - P.mat) * P.mat = P.mat * (1 - P.mat) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        have hpow : ∀ k : ℕ, (1 - P.mat) ^ k * P.mat = P.mat * (1 - P.mat) ^ k := by
          intro k; induction k with
          | zero => simp
          | succ n ih => rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
        exact hpow (T - 1)
      have hD_term : ∀ i : Fin M, (D' i).mat = ((1 / 4 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat) := fun i => by
        dsimp only [D']
        rw [HermitianMat.mat_smul, real_smul_mat_eq]
        change ((1 / 2 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat)) = _
        rw [smul_smul]; congr 1; push_cast; ring
      simp_rw [hD_term, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hE_sum,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcomm, Matrix.mul_assoc]
      have hQ2 : Q.mat * Q.mat = (1 - P.mat) ^ (2 * (T - 1)) := by
        change (1 - P.mat) ^ (T - 1) * (1 - P.mat) ^ (T - 1) = _
        rw [← pow_add, two_mul]
      rw [hQ2]; congr 1; push_cast; ring
    have hle := spectral_diag_le P (fun x => x * (1 - x) ^ (2 * (T - 1))) (fun _ => 1 / (T : ℝ)) fun e =>
      scalar_filter_bound (hP_eig e).1 (hP_eig e).2 hT
    have hspec_L := spectral_poly_mat P 1 (2 * (T - 1))
    simp only [pow_one] at hspec_L
    have hspec_R : ((1 / (T : ℝ) : ℝ) : ℂ) • (1 : Matrix d d ℂ) =
        (P.H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun _ => ((1 / (T : ℝ) : ℝ) : ℂ)) *
          (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have hUU : (P.H.eigenvectorUnitary : Matrix d d ℂ) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
      symm
      have hdiag_sm : (fun _ : d => ((1 / (T : ℝ) : ℝ) : ℂ)) =
          ((1 / (T : ℝ) : ℝ) : ℂ) • (fun _ : d => (1 : ℂ)) := by ext; simp
      rw [hdiag_sm, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_one,
        Matrix.mul_one, hUU]
    rw [HermitianMat.le_iff]
    have hdiff : (((M : ℝ) / (4 * (T : ℝ))) • (1 : HermitianMat d ℂ) - ∑ i : Fin M, D' i).mat =
        (((M : ℝ) / 4 : ℝ) : ℂ) •
          (((1 / (T : ℝ) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - P.mat * (1 - P.mat) ^ (2 * (T - 1))) := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, real_smul_mat_eq,
        hsum_mat, smul_sub, smul_smul]
      congr 2; push_cast; ring
    rw [hdiff, hspec_L, hspec_R]
    rw [← real_smul_mat_eq]
    exact hle.smul (by positivity : (0 : ℝ) ≤ (M : ℝ) / 4)
  -- Part (3): Exact block encodings of `C`, `Q = C^(T-1)`, and `Q E_i Q` via `reusableProdUnitary`
  let U_C : Matrix ((Fin M × QubitVec a) × d) ((Fin M × QubitVec a) × d) ℂ :=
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
      simp only [smul_smul, inv_mul_cancel₀ hMne, one_smul, Complex.ofReal_one,
        one_mul, hUEc_zb] at hmul
      rw [← hmul]
      dsimp only [C, P]
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
        HermitianMat.mat_finset_sum, real_smul_mat_eq, Complex.ofReal_inv, Complex.ofReal_natCast]
      have hsub_sum : ∑ i : Fin M, (1 - E i).mat =
          ∑ i : Fin M, ((1 : Matrix d d ℂ) - (E i).mat) :=
        Finset.sum_congr rfl fun i _ => by rw [HermitianMat.mat_sub, HermitianMat.mat_one]
      rw [hsub_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ M, smul_sub, smul_smul, inv_mul_cancel₀ hMne, one_smul]
    exact ⟨hlcu.1, by rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩
  let U_Q := reusableProdUnitary (m := T - 1) (fun _ : Fin (T - 1) => U_C)
  have hUQ_be : IsBlockEncoding U_Q Q.mat 1 0 := by
    refine ⟨reusableProdUnitary_unitary (fun _ => hUC_be.1), ?_⟩
    have hUC_zb : zeroBlock U_C = C.mat := by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUC_be.2)
      simpa using h0.symm
    have hzb : zeroBlock U_Q = Q.mat := by
      rw [reusableProdUnitary_zeroBlock, matFinProd_const, hUC_zb]; rfl
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  -- Pad `U_E i` to `Fin M × QubitVec a` so it shares the exact same ancilla as `U_C`
  let padUE : Fin M → Matrix ((Fin M × QubitVec a) × d) ((Fin M × QubitVec a) × d) ℂ := fun i =>
    Matrix.of fun p q => if p.1.1 = q.1.1 then U_E i (p.1.2, p.2) (q.1.2, q.2) else 0
  have hpadUE_u : ∀ i, padUE i ∈ Matrix.unitaryGroup ((Fin M × QubitVec a) × d) ℂ := by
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
      · intro k _ hk'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hk']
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
  let seqQEQ : Fin M → Fin (2 * T - 1) → Matrix ((Fin M × QubitVec a) × d) ((Fin M × QubitVec a) × d) ℂ :=
    fun i idx => if idx.val = T - 1 then padUE i else U_C
  let U_QEQ : Fin M → Matrix ((ZMod (2 ^ counterBits (2 * T - 1)) × (Fin M × QubitVec a)) × d)
                             ((ZMod (2 ^ counterBits (2 * T - 1)) × (Fin M × QubitVec a)) × d) ℂ :=
    fun i => reusableProdUnitary (m := 2 * T - 1) (seqQEQ i)
  have hUQEQ_be : ∀ i, IsBlockEncoding (U_QEQ i) (Q.mat * (E i).mat * Q.mat) 1 0 := by
    intro i
    refine ⟨reusableProdUnitary_unitary fun idx => by
      dsimp only [seqQEQ]; split_ifs; exact hpadUE_u i; exact hUC_be.1, ?_⟩
    have hUC_zb : zeroBlock U_C = C.mat := by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUC_be.2)
      simpa using h0.symm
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
              have hlast : F (Fin.last k) = (E i).mat := hE
              have hinit : matFinProd k (fun j => F j.castSucc) = C.mat ^ k := by
                have hcongr : (fun j : Fin k => F j.castSucc) = fun _ => C.mat := funext fun j =>
                  hC j.castSucc (Nat.ne_of_lt j.isLt)
                rw [hcongr, matFinProd_const]
              rw [hlast, hinit]
            · have hk_lt : k < n := by omega
              have hlast : F (Fin.last n) = C.mat := hC (Fin.last n) (by simp; omega)
              have hrec := ih (fun j => F j.castSucc) k hk_lt
                (fun j hj => hC j.castSucc hj) hE
              rw [hlast, hrec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
              have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
              rw [hexp, pow_succ']
      have hT_lt : T - 1 < 2 * T - 1 := by omega
      have hres := hprod_split (2 * T - 1) (fun idx => zeroBlock (seqQEQ i idx)) (T - 1) hT_lt
        (fun idx hne => by dsimp only [seqQEQ]; simp [hne, hUC_zb])
        (by dsimp only [seqQEQ]; simp [hpadUE_zb i])
      have hsub_eq : 2 * T - 1 - 1 - (T - 1) = T - 1 := by omega
      rw [hres, hsub_eq]; rfl
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  exact ⟨hpart1, hpart2, ⟨U_C, U_Q, U_QEQ, hUC_be, hUQ_be, hUQEQ_be⟩⟩

/-! ### Pilot Order-Statistic Beta Inverse & Binomial Lower Tail (`app_space.tex` L30–46) -/

/-- Exact Beta integral `∫_0^1 u^a (1 - u)^b du = a! b! / (a + b + 1)!` by induction on `b`. -/
lemma beta_nat_integral : ∀ (a b : ℕ),
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) / (Nat.factorial (a + b + 1) : ℝ)
  | a, 0 => by
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow,
        one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
      have hfac : (Nat.factorial (a + 1) : ℝ) = ((a : ℝ) + 1) * (Nat.factorial a : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hfac]
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      have haf : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      field_simp [ha1, haf]
  | a, b + 1 => by
      -- Integration by parts with `u(x) = x^(a+1)/(a+1)`, `v(x) = (1 - x)^(b+1)`
      let u : ℝ → ℝ := fun x => x ^ (a + 1) / ((a : ℝ) + 1)
      let u' : ℝ → ℝ := fun x => x ^ a
      let v : ℝ → ℝ := fun x => (1 - x) ^ (b + 1)
      let v' : ℝ → ℝ := fun x => -((b : ℝ) + 1) * (1 - x) ^ b
      have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
        intro x _
        have h := (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
        refine h.congr_deriv ?_
        have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
        simp only [u', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [ha1]
      have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        have h2 := h1.pow (b + 1)
        refine h2.congr_deriv ?_
        simp only [v', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        ring
      have hcont_u' : Continuous u' := continuous_pow a
      have hcont_v' : Continuous v' := continuous_const.mul ((continuous_const.sub continuous_id).pow b)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (hcont_u'.intervalIntegrable 0 1) (hcont_v'.intervalIntegrable 0 1)
      -- Rearrange `∫ u' * v = (u 1 * v 1 - u 0 * v 0) - ∫ u * v'`
      have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
        simp [u, v, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
      have hstep : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
          (((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
        have hrew : (fun x : ℝ => u x * v' x) =
            fun x => (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * (x ^ (a + 1) * (1 - x) ^ b) := by
          funext x; dsimp only [u, v']; ring
        have hmul : ∫ x in (0 : ℝ)..1, u x * v' x =
            (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
          rw [hrew, intervalIntegral.integral_const_mul]
        have hgoal : ∫ x in (0 : ℝ)..1, u' x * v x =
            u 1 * v 1 - u 0 * v 0 - ∫ x in (0 : ℝ)..1, u x * v' x := by linarith
        change ∫ x in (0 : ℝ)..1, u' x * v x = _
        rw [hgoal, hbdry, hmul]; ring
      rw [hstep, beta_nat_integral (a + 1) b]
      have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
      push_cast
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha1]

/-- Beta density of the `k`-th order statistic (`1 ≤ k ≤ H`) of `H` i.i.d. `Unif(0, 1)` draws:
    `f_{k, H}(u) = H * C(H - 1, k - 1) * u^(k - 1) * (1 - u)^(H - k)`. -/
def orderStatBetaDensity (H k : ℕ) (u : ℝ) : ℝ :=
  (H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (H - k)

/-- **Appendix H.4 Pilot Order-Statistic Beta Inverse & Binomial Lower Tail (`app_space.tex` L30–46):**
    For `q = 2^k_q` (`k_q ≥ 1`), `H = 4096 * (1 + k_q)` pilot batches, and `k = 1 + H / 1024`:
    1. `orderStatBetaDensity H k` is a genuine probability density on `[0, 1]` (`≥ 0`, integral `= 1`),
       and its exact inverse expectation is `∫_0^1 u⁻¹ * f_{k, H}(u) du = 1024`.
    2. For `H` i.i.d. `Ber(1/256)` trials (`probProdPi`), the binomial lower tail satisfies
       `Pr[Bin(H, 1/256) ≤ H / 1024] ≤ 1 / (512 * q)` (proved via `chernoff_lower_tail`).
    3. For any state `ω : MState d` and `C = I - P` (`0 ≤ P ≤ I`, `A = M * Tr(ω P)`),
       survival failure by time `j` satisfies `p_j = 1 - Tr(ω C^{2j}) ≤ 2 j A / M`.
    4. Under inverse-CDF coupling (`1 ≤ T ≤ X`, `T < X → U ≤ p_T`), `W = M / T` satisfies
       `M / X ≤ W ≤ M / X + 2 A / U`, whose expectation over `U ~ Beta(k, H - k + 1)` is
       `M / X + 2048 A`. -/
theorem pilot_order_statistic_beta_inv {k_q : ℕ} (hkq : 1 ≤ k_q) :
    let q : ℕ := 2 ^ k_q
    let H : ℕ := 4096 * (1 + k_q)
    let k : ℕ := 1 + H / 1024
    let ber : ProbDistribution Bool := ProbDistribution.mk'
      (fun b => if b then (1 / 256 : ℝ) else 255 / 256)
      (fun b => by cases b <;> norm_num)
      (by simp; norm_num)
    -- (1) Exact Beta density normalization and `E[1 / U] = 1024`
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ orderStatBetaDensity H k u) ∧
    (∫ u in (0 : ℝ)..1, orderStatBetaDensity H k u = 1) ∧
    (∫ u in (0 : ℝ)..1, u⁻¹ * orderStatBetaDensity H k u = 1024) ∧
    -- (2) Binomial lower tail `Pr[Bin(H, 1/256) ≤ H / 1024] ≤ 1 / (512 q)`
    probEvent (probProdPi (fun _ : Fin H => ber))
      (fun x => ∑ t : Fin H, (if x t then (1 : ℝ) else 0) ≤ ((H / 1024 : ℕ) : ℝ)) ≤
      1 / (512 * (q : ℝ)) ∧
    -- (3) Survival failure bound `p_j = 1 - Tr(ω C^{2j}) ≤ 2 j A / M` and `W` upper bound
    (∀ {d : Type} [Fintype d] [DecidableEq d] {M : ℕ} (hM : 1 ≤ M)
      (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : MState d) (j : ℕ),
      let C : HermitianMat d ℂ := 1 - P
      let A : ℝ := (M : ℝ) * ω.exp_val P
      1 - ω.exp_val (hermPow C (2 * j)) ≤ 2 * (j : ℝ) * A / (M : ℝ)) ∧
    (∀ {M X T : ℕ} {A U : ℝ} (hM : 1 ≤ M) (hX : 1 ≤ X) (hT1 : 1 ≤ T) (hTX : T ≤ X)
      (hA : 0 ≤ A) (hU : 0 < U)
      (hcdf : T < X → U ≤ 2 * (T : ℝ) * A / (M : ℝ)),
      (M : ℝ) / (X : ℝ) ≤ (M : ℝ) / (T : ℝ) ∧
      (M : ℝ) / (T : ℝ) ≤ (M : ℝ) / (X : ℝ) + 2 * A / U) := by
  intro q H k ber
  have hH_ge : 8192 ≤ H := by dsimp only [H]; omega
  have hk_val : k = 1 + 4 * (1 + k_q) := by dsimp only [k, H]; omega
  have hk_ge2 : 2 ≤ k := by omega
  have hk_le_H : k ≤ H := by dsimp only [H]; omega
  have hchoose_fac : (Nat.choose (H - 1) (k - 1) : ℝ) *
      ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (H - k) : ℝ)) = (Nat.factorial (H - 1) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ H - 1)
    have hsub : H - 1 - (k - 1) = H - k := by omega
    rw [hsub] at hnat
    have hcast : ((Nat.choose (H - 1) (k - 1) * Nat.factorial (k - 1) * Nat.factorial (H - k) : ℕ) : ℝ) =
        (Nat.factorial (H - 1) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  -- (1a) Nonnegativity
  have hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ orderStatBetaDensity H k u := by
    intro u hu
    unfold orderStatBetaDensity
    have h1mu : 0 ≤ 1 - u := by linarith [hu.2]
    have hu0 : 0 ≤ u := hu.1
    positivity
  -- (1b) Normalization `∫_0^1 f_{k, H}(u) du = 1`
  have hnorm : ∫ u in (0 : ℝ)..1, orderStatBetaDensity H k u = 1 := by
    have hrew : (fun u : ℝ => orderStatBetaDensity H k u) =
        fun u => ((H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ)) * (u ^ (k - 1) * (1 - u) ^ (H - k)) := by
      funext u; unfold orderStatBetaDensity; ring
    rw [hrew, intervalIntegral.integral_const_mul, beta_nat_integral (k - 1) (H - k)]
    have hidx : k - 1 + (H - k) + 1 = H := by omega
    rw [hidx]
    have hfac_pred : ∀ n : ℕ, 1 ≤ n → (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      rintro (_ | n) hn
      · omega
      · simp [Nat.factorial_succ]
    have hHfac : (Nat.factorial H : ℝ) = (H : ℝ) * (Nat.factorial (H - 1) : ℝ) :=
      hfac_pred H (by omega)
    have hfac_ne : (Nat.factorial H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)
    rw [← mul_div_assoc, div_eq_one_iff_eq hfac_ne, hHfac]
    calc (H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ) * ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (H - k) : ℝ))
        = (H : ℝ) * ((Nat.choose (H - 1) (k - 1) : ℝ) * ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (H - k) : ℝ))) := by ring
      _ = (H : ℝ) * (Nat.factorial (H - 1) : ℝ) := by rw [hchoose_fac]
  -- (1c) Exact inverse expectation `∫_0^1 u⁻¹ * f_{k, H}(u) du = 1024`
  have hinv : ∫ u in (0 : ℝ)..1, u⁻¹ * orderStatBetaDensity H k u = 1024 := by
    have heq_int : ∫ u in (0 : ℝ)..1, u⁻¹ * orderStatBetaDensity H k u =
        ∫ u in (0 : ℝ)..1, ((H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ)) * (u ^ (k - 2) * (1 - u) ^ (H - k)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hmem : ∀ᵐ (u : ℝ) ∂MeasureTheory.volume, u ≠ 0 := by
        simp [MeasureTheory.ae_iff]
      filter_upwards [hmem] with u hu _
      have hpow : u ^ (k - 1) = u * u ^ (k - 2) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hk1, pow_succ']
      unfold orderStatBetaDensity; rw [hpow]; field_simp [hu]
    rw [heq_int, intervalIntegral.integral_const_mul, beta_nat_integral (k - 2) (H - k)]
    have hidx : k - 2 + (H - k) + 1 = H - 1 := by omega
    rw [hidx]
    have hk_fac : (Nat.factorial (k - 1) : ℝ) = ((k - 1 : ℕ) : ℝ) * (Nat.factorial (k - 2) : ℝ) := by
      have hnat : ∀ n : ℕ, 1 ≤ n → (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
        rintro (_ | n) hn
        · omega
        · simp [Nat.factorial_succ]
      have h2 := hnat (k - 1) (by omega)
      have hsub : k - 1 - 1 = k - 2 := by omega
      rwa [hsub] at h2
    have hH1_ne : (Nat.factorial (H - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose2 : (Nat.choose (H - 1) (k - 1) : ℝ) * ((Nat.factorial (k - 2) : ℝ) * (Nat.factorial (H - k) : ℝ)) =
        (Nat.factorial (H - 1) : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hk1_ne]
      calc (Nat.choose (H - 1) (k - 1) : ℝ) * ((Nat.factorial (k - 2) : ℝ) * (Nat.factorial (H - k) : ℝ)) *
            ((k - 1 : ℕ) : ℝ)
          = (Nat.choose (H - 1) (k - 1) : ℝ) * ((((k - 1 : ℕ) : ℝ) * (Nat.factorial (k - 2) : ℝ)) * (Nat.factorial (H - k) : ℝ)) := by ring
        _ = (Nat.choose (H - 1) (k - 1) : ℝ) * ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (H - k) : ℝ)) := by rw [← hk_fac]
        _ = (Nat.factorial (H - 1) : ℝ) := hchoose_fac
    have hratio : (H : ℝ) / ((k - 1 : ℕ) : ℝ) = 1024 := by
      have hk1_eq : k - 1 = 4 * (1 + k_q) := by omega
      rw [hk1_eq]; dsimp only [H]; push_cast
      have hne : (4 * (1 + (k_q : ℝ))) ≠ 0 := by positivity
      field_simp [hne]; ring
    calc (H : ℝ) * (Nat.choose (H - 1) (k - 1) : ℝ) *
          ((Nat.factorial (k - 2) : ℝ) * (Nat.factorial (H - k) : ℝ) / (Nat.factorial (H - 1) : ℝ))
        = (H : ℝ) * ((Nat.choose (H - 1) (k - 1) : ℝ) *
            ((Nat.factorial (k - 2) : ℝ) * (Nat.factorial (H - k) : ℝ))) / (Nat.factorial (H - 1) : ℝ) := by ring
      _ = (H : ℝ) * ((Nat.factorial (H - 1) : ℝ) / ((k - 1 : ℕ) : ℝ)) / (Nat.factorial (H - 1) : ℝ) := by rw [hchoose2]
      _ = (H : ℝ) / ((k - 1 : ℕ) : ℝ) := by field_simp [hH1_ne, hk1_ne]
      _ = 1024 := hratio
  -- (2) Binomial lower tail via `chernoff_lower_tail`
  have hbin_tail :
      probEvent (probProdPi (fun _ : Fin H => ber))
        (fun x => ∑ t : Fin H, (if x t then (1 : ℝ) else 0) ≤ ((H / 1024 : ℕ) : ℝ)) ≤
        1 / (512 * (q : ℝ)) := by
    have hch := chernoff_lower_tail (fun _ : Fin H => ber) (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b => by cases b <;> simp) (δ := 3 / 4) (by norm_num)
    have hμ : ∑ _t : Fin H, probExpect ber (fun b => if b then (1 : ℝ) else 0) =
        16 * ((1 + k_q : ℕ) : ℝ) := by
      have hexp : probExpect ber (fun b => if b then (1 : ℝ) else 0) = 1 / 256 := by
        unfold probExpect; rw [Fintype.sum_bool]
        change (1 / 256 : ℝ) * 1 + (255 / 256 : ℝ) * 0 = 1 / 256
        norm_num
      simp only [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [H]; push_cast; ring
    have hthresh : ((H / 1024 : ℕ) : ℝ) = (1 - 3 / 4) * (16 * ((1 + k_q : ℕ) : ℝ)) := by
      have hdiv : H / 1024 = 4 * (1 + k_q) := by dsimp only [H]; omega
      rw [hdiv]; push_cast; ring
    dsimp only at hch
    rw [hμ, ← hthresh] at hch
    refine hch.trans ?_
    have hq_exp : 1 / (512 * (q : ℝ)) = Real.exp (-((9 + k_q : ℕ) : ℝ) * Real.log 2) := by
      dsimp only [q]
      have h512 : 512 * ((2 ^ k_q : ℕ) : ℝ) = (2 : ℝ) ^ (9 + k_q) := by
        have h9 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
        rw [Nat.cast_pow, Nat.cast_ofNat, h9, ← pow_add]
      rw [h512, neg_mul, Real.exp_neg, ← one_div]
      congr 1
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hq_exp]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : Real.log 2 ≤ 7 / 10 := le_trans Real.log_two_lt_d9.le (by norm_num)
    have hkqR : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
    push_cast
    have hmul_log : (9 + (k_q : ℝ)) * Real.log 2 ≤ (9 + (k_q : ℝ)) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    linarith
  -- (3) Survival probability bound `1 - Tr(ω C^{2j}) ≤ 2 j A / M`
  have hsurv : ∀ {d : Type} [Fintype d] [DecidableEq d] {M : ℕ} (hM : 1 ≤ M)
      (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : MState d) (j : ℕ),
      1 - ω.exp_val (hermPow (1 - P) (2 * j)) ≤ 2 * (j : ℝ) * ((M : ℝ) * ω.exp_val P) / (M : ℝ) := by
    intro d _ _ M hM P hP0 hP1 ω j
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_eig : ∀ e : d, 0 ≤ P.H.eigenvalues e ∧ P.H.eigenvalues e ≤ 1 := fun e =>
      ⟨(HermitianMat.zero_le_iff.mp hP0).eigenvalues_nonneg e,
       HermitianMat.le_smul_one_imp_eigenvalues_le P 1 (by simpa using hP1) e⟩
    have hbern : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x ≤ 1 → 1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
      intro x n hx0 hx1
      have h := one_add_mul_le_pow (a := -x) (by linarith) n
      have hrew : 1 + (n : ℝ) * (-x) = 1 - (n : ℝ) * x := by ring
      have h1mx : 1 + -x = 1 - x := by ring
      rw [hrew, h1mx] at h; linarith
    have hle_op : 1 - hermPow (1 - P) (2 * j) ≤ ((2 * j : ℕ) : ℝ) • P := by
      have hle := spectral_diag_le P (fun x => 1 - (1 - x) ^ (2 * j)) (fun x => ((2 * j : ℕ) : ℝ) * x)
        fun e => hbern (P.H.eigenvalues e) (2 * j) (hP_eig e).1 (hP_eig e).2
      have hL : (1 - hermPow (1 - P) (2 * j)).mat =
          (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (2 * j) : ℝ) : ℂ)) *
            (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        have hUU : (P.H.eigenvectorUnitary : Matrix d d ℂ) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
        have hpow := spectral_poly_mat P 0 (2 * j)
        simp only [pow_zero, one_mul] at hpow
        change (1 : Matrix d d ℂ) - (1 - P.mat) ^ (2 * j) = _
        have h1 : (1 : Matrix d d ℂ) = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun _ => (1 : ℂ)) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
        calc (1 : Matrix d d ℂ) - (1 - P.mat) ^ (2 * j)
            = (P.H.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (fun _ => (1 : ℂ)) *
                (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ -
              (P.H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (2 * j) : ℝ) : ℂ)) *
                (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by rw [← h1, ← hpow]
          _ = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (2 * j) : ℝ) : ℂ)) *
                (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
              congr 2; ext e; simp
      have hR : (((2 * j : ℕ) : ℝ) • P).mat =
          (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => ((((2 * j : ℕ) : ℝ) * P.H.eigenvalues e : ℝ) : ℂ)) *
            (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        have hP := spectral_poly_mat P 1 0
        simp only [pow_one, pow_zero, mul_one] at hP
        rw [HermitianMat.mat_smul, real_smul_mat_eq]
        calc (((2 * j : ℕ) : ℝ) : ℂ) • P.mat
            = (((2 * j : ℕ) : ℝ) : ℂ) • ((P.H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => (P.H.eigenvalues e : ℂ)) *
                (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ) := congrArg ((((2 * j : ℕ) : ℝ) : ℂ) • ·) hP
          _ = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
                Matrix.diagonal (fun e => ((((2 * j : ℕ) : ℝ) * P.H.eigenvalues e : ℝ) : ℂ)) *
                (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
              congr 2; congr 1; ext e; simp
      rw [HermitianMat.le_iff]
      change ((((2 * j : ℕ) : ℝ) • P).mat - (1 - hermPow (1 - P) (2 * j)).mat).PosSemidef
      rw [hL, hR]; exact hle
    have hexp_le := ω.exp_val_le_exp_val hle_op
    rw [ω.exp_val_sub, ω.exp_val_one, ω.exp_val_smul] at hexp_le
    push_cast at hexp_le
    have hcancel : 2 * (j : ℝ) * ((M : ℝ) * ω.exp_val P) / (M : ℝ) = 2 * (j : ℝ) * ω.exp_val P := by
      field_simp [hMpos.ne']
    linarith
  -- (4) Deterministic inverse-CDF coupling bound `M / X ≤ M / T ≤ M / X + 2 A / U`
  have hW_bound : ∀ {M X T : ℕ} {A U : ℝ} (hM : 1 ≤ M) (hX : 1 ≤ X) (hT1 : 1 ≤ T) (hTX : T ≤ X)
      (hA : 0 ≤ A) (hU : 0 < U) (hcdf : T < X → U ≤ 2 * (T : ℝ) * A / (M : ℝ)),
      (M : ℝ) / (X : ℝ) ≤ (M : ℝ) / (T : ℝ) ∧ (M : ℝ) / (T : ℝ) ≤ (M : ℝ) / (X : ℝ) + 2 * A / U := by
    intro M X T A U hM hX hT1 hTX hA hU hcdf
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · exact div_le_div_of_nonneg_left hMpos.le hTpos (by exact_mod_cast hTX)
    · by_cases hlt : T < X
      · have hU_le := hcdf hlt
        have hMT_le : (M : ℝ) / (T : ℝ) ≤ 2 * A / U := by
          rw [div_le_div_iff₀ hTpos hU]
          have h1 := (le_div_iff₀ hMpos).mp hU_le
          linarith
        linarith [show (0 : ℝ) ≤ (M : ℝ) / (X : ℝ) by positivity]
      · have hEq : T = X := by omega
        subst hEq
        linarith [show (0 : ℝ) ≤ 2 * A / U by positivity]
  exact ⟨hnn, hnorm, hinv, hbin_tail, hsurv, hW_bound⟩

/-! ### Filtered Alarm Flip Count (`eq:flip-count-pilot`) & Blueprint §4.5 Cold-Start Coupling -/

open scoped Matrix.Norms.L2Operator in
/-- **Appendix H.4 Filtered Alarm Flip Count (`eq:flip-count-pilot`, `app_space.tex` L43–50, L66–68):**
    For `M ≥ 1` effects `0 ≤ E_i ≤ I`, `P = M⁻¹ ∑_i E_i`, `C = I - P`, `Q = C^{T-1}`,
    `b_i = Tr(ω E_i) / 2`, `b'_i = Tr(ω Q E_i Q) / 2`, `A = M Tr(ω P)`, and `p_{T-1} = 1 - Tr(ω C^{2(T-1)})`:
    1. Always `∑_i (b_i + b'_i) ≤ A` (even when the pilot fails), because `Q` commutes with `P`.
    2. For every `i`, `|b'_i - b_i| ≤ √(p_{T-1})`.
    3. Consequently, whenever `p_{T-1} ≤ U`:
       - If `U ≤ 1 / 256`, then `#{i : |b'_i - b_i| > 1/16} = 0`.
       - Always, `#{i : |b'_i - b_i| > 1/16} ≤ 16 A`.
    4. Averaging over any pilot law `μ` with `Pr_μ[U > 1/256] ≤ 1 / (512 q)` gives
       `E_μ[#{i : |b'_i - b_i| > 1/16}] ≤ A / (32 q)` (`eq:flip-count-pilot`).
    5. Combining with `E[W] ≤ M / X + 2048 A` and `q ≥ 2` yields the exact contraction bound
       `2^(-14) * E[W] / q + A / (32 q) + M / X ≤ A / (2 q) + 2 M / X` (`app_space.tex` L67–68). -/
theorem filtered_alarm_flip_count {M T : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hT : 1 ≤ T)
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (ω : MState d) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let C : HermitianMat d ℂ := 1 - P
    let Q : HermitianMat d ℂ := hermPow C (T - 1)
    let A : ℝ := (M : ℝ) * ω.exp_val P
    let b : Fin M → ℝ := fun i => ω.exp_val (E i) / 2
    let b' : Fin M → ℝ := fun i => ω.exp_val (filteredEffect Q (E i))
    let p_prev : ℝ := 1 - ω.exp_val (hermPow C (2 * (T - 1)))
    -- (1) Total mass bound `∑_i (b_i + b'_i) ≤ A`
    (∑ i : Fin M, (b i + b' i) ≤ A) ∧
    -- (2) Purification / Cauchy-Schwarz perturbation `|b'_i - b_i| ≤ √(p_{T-1})`
    (0 ≤ p_prev ∧ ∀ i, |b' i - b i| ≤ Real.sqrt p_prev) ∧
    -- (3) Deterministic flip count bounds under `p_{T-1} ≤ U`
    (∀ U : ℝ, p_prev ≤ U →
      (U ≤ 1 / 256 → (Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card = 0) ∧
      ((Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card : ℝ) ≤ 16 * A) ∧
    -- (4) Expected flip count `eq:flip-count-pilot`: `E[#{i : |b'_i - b_i| > 1/16}] ≤ A / (32 q)`
    (∀ {Ω : Type} [Fintype Ω] (μ : ProbDistribution Ω) (U : Ω → ℝ) (cnt : Ω → ℝ) {q : ℝ},
      0 < q →
      (∀ x, (U x ≤ 1 / 256 → cnt x ≤ 0) ∧ cnt x ≤ 16 * A) →
      probEvent μ (fun x => 1 / 256 < U x) ≤ 1 / (512 * q) →
      probExpect μ cnt ≤ A / (32 * q)) ∧
    -- (5) Contraction arithmetic (`app_space.tex` L67–68)
    (∀ {EW X q : ℝ}, 2 ≤ q → 0 < X → EW ≤ (M : ℝ) / X + 2048 * A →
      (2 : ℝ) ^ (-(14 : ℤ)) * EW / q + A / (32 * q) + (M : ℝ) / X ≤ A / (2 * q) + 2 * (M : ℝ) / X) := by
  intro P C Q A b b' p_prev
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP0 : 0 ≤ P := by
    dsimp only [P]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr hMpos.le)
  have hP1 : P ≤ 1 := by
    dsimp only [P]; rw [HermitianMat.le_iff]
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
        HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix d d ℂ) = (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix d d ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMpos.le)
  have hP_eig : ∀ e : d, 0 ≤ P.H.eigenvalues e ∧ P.H.eigenvalues e ≤ 1 := fun e =>
    ⟨(HermitianMat.zero_le_iff.mp hP0).eigenvalues_nonneg e,
     HermitianMat.le_smul_one_imp_eigenvalues_le P 1 (by simpa using hP1) e⟩
  have hA_nn : 0 ≤ A := mul_nonneg hMpos.le (exp_val_nonneg_of_zero_le ω hP0)
  have hE_exp_nn : ∀ i, 0 ≤ ω.exp_val (E i) := fun i => exp_val_nonneg_of_zero_le ω (hE0 i)
  have hR'_nn : ∀ i, 0 ≤ b' i := fun i => by
    dsimp only [b']
    refine exp_val_nonneg_of_zero_le ω ?_
    rw [HermitianMat.zero_le_iff]
    change (((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat)).PosSemidef
    have h1 := (HermitianMat.zero_le_iff.mp (hE0 i)).mul_mul_conjTranspose_same Q.mat
    rw [Q.H.eq] at h1
    rw [← real_smul_mat_eq]
    exact h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  -- (1) `∑ (b_i + b'_i) ≤ A`
  have hsum_b : ∑ i : Fin M, b i = A / 2 := by
    dsimp only [b, A, P]
    rw [← Finset.sum_div, MState.exp_val_smul, exp_val_sum_finset, ← mul_assoc,
      mul_inv_cancel₀ hMpos.ne', one_mul]
  have hsum_b' : ∑ i : Fin M, b' i ≤ A / 2 := by
    let PQ2 : HermitianMat d ℂ := ⟨P.mat * (1 - P.mat) ^ (2 * (T - 1)), by
      have h := spectral_poly_mat P 1 (2 * (T - 1)); simp only [pow_one] at h
      show (P.mat * (1 - P.mat) ^ (2 * (T - 1)))ᴴ = _
      rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext x y; simp [Matrix.diagonal_apply]⟩
    have hPQ2_le_P : PQ2 ≤ P := by
      have hle := spectral_diag_le P (fun x => x * (1 - x) ^ (2 * (T - 1))) (fun x => x) fun e => by
        have ⟨h0, h1⟩ := hP_eig e
        have hpow : (1 - P.H.eigenvalues e) ^ (2 * (T - 1)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
      have hL := spectral_poly_mat P 1 (2 * (T - 1))
      have hR := spectral_poly_mat P 1 0
      simp only [pow_one, pow_zero, mul_one] at hL hR
      rw [HermitianMat.le_iff]
      change (P.mat - P.mat * (1 - P.mat) ^ (2 * (T - 1))).PosSemidef
      have heq := congrArg₂ (· - ·) hR hL
      rw [heq]; exact hle
    have hcomm : Q.mat * P.mat = P.mat * Q.mat := by
      have h1 : (1 - P.mat) * P.mat = P.mat * (1 - P.mat) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have hpow : ∀ k : ℕ, (1 - P.mat) ^ k * P.mat = P.mat * (1 - P.mat) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ n ih => rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
      exact hpow (T - 1)
    have hsum_mat : ∑ i : Fin M, (filteredEffect Q (E i)).mat =
        (((M : ℝ) / 2 : ℝ) : ℂ) • (P.mat * (1 - P.mat) ^ (2 * (T - 1))) := by
      have hE_sum : ∑ i : Fin M, (E i).mat = ((M : ℝ) : ℂ) • P.mat := by
        dsimp only [P]
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, real_smul_mat_eq, smul_smul,
          Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne'), one_smul]
      change ∑ i : Fin M, ((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat) = _
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hE_sum, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, hcomm, Matrix.mul_assoc]
      have hQ2 : Q.mat * Q.mat = (1 - P.mat) ^ (2 * (T - 1)) := by
        change (1 - P.mat) ^ (T - 1) * (1 - P.mat) ^ (T - 1) = _; rw [← pow_add, two_mul]
      rw [hQ2]; congr 1; push_cast; ring
    have htr_le : RCLike.re (ω.m * (P.mat * (1 - P.mat) ^ (2 * (T - 1)))).trace ≤ ω.exp_val P := by
      have hle := ω.exp_val_le_exp_val hPQ2_le_P
      rw [exp_val_eq_re_trace ω PQ2] at hle
      exact hle
    have hsum_eq : ∑ i : Fin M, b' i =
        ((M : ℝ) / 2) * RCLike.re (ω.m * (P.mat * (1 - P.mat) ^ (2 * (T - 1)))).trace := by
      dsimp only [b']
      simp_rw [exp_val_eq_re_trace]
      rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum_mat, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hsum_eq]; dsimp only [A]
    have := mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ (M : ℝ) / 2)
    linarith
  have hpart1 : ∑ i : Fin M, (b i + b' i) ≤ A := by
    rw [Finset.sum_add_distrib, hsum_b]; linarith
  -- (2) `0 ≤ p_prev` and `|b'_i - b_i| ≤ √(p_prev)` via spectral decomposition of `ω`
  have hQ_eig : ∀ e : d, 0 ≤ (1 - P.H.eigenvalues e) ^ (T - 1) ∧ (1 - P.H.eigenvalues e) ^ (T - 1) ≤ 1 := fun e =>
    ⟨pow_nonneg (by linarith [(hP_eig e).2]) _, pow_le_one₀ (by linarith [(hP_eig e).2]) (by linarith [(hP_eig e).1])⟩
  let oneSubQ_sq : HermitianMat d ℂ := ⟨(1 - Q.mat) * (1 - Q.mat), by
    show ((1 - Q.mat) * (1 - Q.mat))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.H.eq]⟩
  have h1mQ_sq : oneSubQ_sq ≤ 1 - hermPow C (2 * (T - 1)) := by
    have hle := spectral_diag_le P (fun x => (1 - (1 - x) ^ (T - 1)) ^ 2)
      (fun x => 1 - (1 - x) ^ (2 * (T - 1))) fun e => by
        set q := (1 - P.H.eigenvalues e) ^ (T - 1)
        have hq0 := (hQ_eig e).1
        have hq1 := (hQ_eig e).2
        have hq2 : (1 - P.H.eigenvalues e) ^ (2 * (T - 1)) = q ^ 2 := by
          dsimp only [q]; rw [← pow_mul, mul_comm 2]
        rw [hq2]; nlinarith
    have hUU : (P.H.eigenvectorUnitary : Matrix d d ℂ) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
    have hU'U : (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ * (P.H.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp P.H.eigenvectorUnitary.2
    have hQ_spec : Q.mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have h := spectral_poly_mat P 0 (T - 1); simpa [Q, hermPow, C] using h
    have h1mQ_spec : 1 - Q.mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have h1 : (1 : Matrix d d ℂ) = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun _ => (1 : ℂ)) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      calc (1 : Matrix d d ℂ) - Q.mat
          = (P.H.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (fun _ => (1 : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ -
            (P.H.eigenvectorUnitary : Matrix d d ℂ) *
              Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by rw [← h1, ← hQ_spec]
        _ = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
              Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
            congr 2; ext e; simp
    have hL : oneSubQ_sq.mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => (((1 - (1 - P.H.eigenvalues e) ^ (T - 1)) ^ 2 : ℝ) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      change (1 - Q.mat) * (1 - Q.mat) = _
      set U : Matrix d d ℂ := (P.H.eigenvectorUnitary : Matrix d d ℂ)
      set D : Matrix d d ℂ := Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ))
      calc (1 - Q.mat) * (1 - Q.mat)
          = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [h1mQ_spec]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun e => (((1 - (1 - P.H.eigenvalues e) ^ (T - 1)) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; ext e; push_cast; rw [sq]
    have hR : (1 - hermPow C (2 * (T - 1))).mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (2 * (T - 1)) : ℝ) : ℂ)) *
        (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have hpow := spectral_poly_mat P 0 (2 * (T - 1)); simp only [pow_zero, one_mul] at hpow
      change (1 : Matrix d d ℂ) - (1 - P.mat) ^ (2 * (T - 1)) = _
      have h1 : (1 : Matrix d d ℂ) = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
          Matrix.diagonal (fun _ => (1 : ℂ)) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      calc (1 : Matrix d d ℂ) - (1 - P.mat) ^ (2 * (T - 1))
          = (P.H.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (fun _ => (1 : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ -
            (P.H.eigenvectorUnitary : Matrix d d ℂ) *
              Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (2 * (T - 1)) : ℝ) : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by rw [← h1, ← hpow]
        _ = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
              Matrix.diagonal (fun e => ((1 - (1 - P.H.eigenvalues e) ^ (2 * (T - 1)) : ℝ) : ℂ)) *
              (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
            congr 2; ext e; simp
    rw [HermitianMat.le_iff]
    change ((1 - hermPow C (2 * (T - 1))).mat - oneSubQ_sq.mat).PosSemidef
    rw [hL, hR]; exact hle
  have h1mQ_nn : 0 ≤ oneSubQ_sq := by
    rw [HermitianMat.zero_le_iff]
    have h : (1 - Q.mat) * (1 - Q.mat) = (1 - Q.mat)ᴴ * (1 - Q.mat) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.H.eq]
    change ((1 - Q.mat) * (1 - Q.mat)).PosSemidef
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hp_prev_nn : 0 ≤ p_prev := by
    have hS_nn : 0 ≤ ω.exp_val oneSubQ_sq := exp_val_nonneg_of_zero_le ω h1mQ_nn
    have hle := ω.exp_val_le_exp_val h1mQ_sq
    rw [ω.exp_val_sub, ω.exp_val_one] at hle
    dsimp only [p_prev]
    linarith
  have hpart2 : ∀ i, |b' i - b i| ≤ Real.sqrt p_prev := by
    intro i
    have hE_norm : ‖(E i).mat‖ ≤ 1 := hermitian_l2_opNorm_le_of_bounds (E i) zero_le_one
      (by
        rw [HermitianMat.le_iff]; change ((E i).mat - (-1 : ℝ) • (1 : Matrix d d ℂ)).PosSemidef
        simp only [neg_smul, one_smul, sub_neg_eq_add]
        exact (HermitianMat.zero_le_iff.mp (hE0 i)).add Matrix.PosSemidef.one)
      (by simpa using hE1 i)
    have hQ_norm : ‖Q.mat‖ ≤ 1 := by
      have hQ0 : 0 ≤ Q := by
        have hle := spectral_diag_le P (fun _ => 0) (fun x => (1 - x) ^ (T - 1)) fun e => (hQ_eig e).1
        have hL : (0 : HermitianMat d ℂ).mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          simp
        have hR : Q.mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
            (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          have h := spectral_poly_mat P 0 (T - 1); simpa [Q, hermPow, C] using h
        rw [HermitianMat.le_iff]
        change (Q.mat - (0 : HermitianMat d ℂ).mat).PosSemidef
        rw [hL, hR]; exact hle
      have hQ1 : Q ≤ 1 := by
        have hle := spectral_diag_le P (fun x => (1 - x) ^ (T - 1)) (fun _ => 1) fun e => (hQ_eig e).2
        have hL : Q.mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun e => (((1 - P.H.eigenvalues e) ^ (T - 1) : ℝ) : ℂ)) *
            (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          have h := spectral_poly_mat P 0 (T - 1); simpa [Q, hermPow, C] using h
        have hR : (1 : HermitianMat d ℂ).mat = (P.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          have hUU : (P.H.eigenvectorUnitary : Matrix d d ℂ) * (P.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp P.H.eigenvectorUnitary.2
          simp [Matrix.diagonal_one, hUU]
        rw [HermitianMat.le_iff]
        change ((1 : HermitianMat d ℂ).mat - Q.mat).PosSemidef
        rw [hL, hR]; exact hle
      exact hermitian_l2_opNorm_le_of_bounds Q zero_le_one
        (by rw [HermitianMat.le_iff]; change (Q.mat - (-1 : ℝ) • (1 : Matrix d d ℂ)).PosSemidef
            simp only [neg_smul, one_smul, sub_neg_eq_add]
            exact (HermitianMat.zero_le_iff.mp hQ0).add Matrix.PosSemidef.one)
        (by simpa using hQ1)
    -- Spectral decomposition of `ω`
    obtain ⟨lam, ket, hlam_nn, hlam_sum, hdecomp⟩ := mstate_spectral_decomp ω
    let vk : d → EuclideanSpace ℂ d := fun k => WithLp.toLp 2 (ket k).vec
    have hvk_norm : ∀ k, ‖vk k‖ = 1 := fun k => by
      have hsq : ‖vk k‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact (ket k).normalized'
      nlinarith [norm_nonneg (vk k)]
    have htr_pure : ∀ (k : d) (M : Matrix d d ℂ),
        ((MState.pure (ket k)).m * M).trace = vecExpVal (vk k) M := fun k M => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
        vecExpVal, vk, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by
        change (ket k).vec x * starRingEnd ℂ ((ket k).vec j) * M j x =
          starRingEnd ℂ ((ket k).vec j) * (M j x * (ket k).vec x)
        ring
    have hdiff_pure : ∀ k : d,
        ‖vecExpVal (vk k) (Q.mat * (E i).mat * Q.mat - (E i).mat)‖ ≤
        2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
      intro k
      have hsplit : Q.mat * (E i).mat * Q.mat - (E i).mat =
          -((1 - Q.mat) * (E i).mat) - Q.mat * (E i).mat * (1 - Q.mat) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      have hinner_le : ∀ (u w : EuclideanSpace ℂ d),
          ‖∑ x : d, starRingEnd ℂ (u.ofLp x) * w.ofLp x‖ ≤ ‖u‖ * ‖w‖ := fun u w => by
        have h := norm_inner_le_norm (𝕜 := ℂ) u w
        simpa [PiLp.inner_apply, mul_comm] using h
      have hterm1 : ‖vecExpVal (vk k) ((1 - Q.mat) * (E i).mat)‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
        have heq : vecExpVal (vk k) ((1 - Q.mat) * (E i).mat) =
            ∑ x : d, starRingEnd ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)).ofLp x) *
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (E i).mat (vk k)).ofLp x := by
          have h1 := vecExpVal_conjTranspose_mul (vk k) (1 - Q.mat) (E i).mat
          rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.H.eq] at h1
        rw [heq]
        calc ‖∑ x : d, starRingEnd ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)).ofLp x) *
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (E i).mat (vk k)).ofLp x‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (E i).mat (vk k)‖ := hinner_le _ _
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ * (‖(E i).mat‖ * ‖vk k‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ * (1 * 1) := by
              rw [hvk_norm k]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE_norm zero_le_one) (norm_nonneg _)
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by ring
      have hterm2 : ‖vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat))‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
        have heq : vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat)) =
            ∑ x : d, starRingEnd ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) ((E i).mat * Q.mat) (vk k)).ofLp x) *
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)).ofLp x := by
          have h1 := vecExpVal_conjTranspose_mul (vk k) ((E i).mat * Q.mat) (1 - Q.mat)
          rwa [Matrix.conjTranspose_mul, Q.H.eq, (E i).H.eq] at h1
        rw [heq]
        have hEQ_norm : ‖(E i).mat * Q.mat‖ ≤ 1 := by
          calc ‖(E i).mat * Q.mat‖ ≤ ‖(E i).mat‖ * ‖Q.mat‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ 1 * 1 := mul_le_mul hE_norm hQ_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖∑ x : d, starRingEnd ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) ((E i).mat * Q.mat) (vk k)).ofLp x) *
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)).ofLp x‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((E i).mat * Q.mat) (vk k)‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := hinner_le _ _
          _ ≤ (‖(E i).mat * Q.mat‖ * ‖vk k‖) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
              rw [hvk_norm k]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEQ_norm zero_le_one) (norm_nonneg _)
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by ring
      have hvec_split : vecExpVal (vk k) (Q.mat * (E i).mat * Q.mat - (E i).mat) =
          -(vecExpVal (vk k) ((1 - Q.mat) * (E i).mat)) -
          vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat)) := by
        rw [hsplit]
        simp only [vecExpVal, dotProduct, Pi.star_apply, Matrix.sub_mulVec, Matrix.neg_mulVec,
          Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hvec_split]
      calc ‖-(vecExpVal (vk k) ((1 - Q.mat) * (E i).mat)) -
              vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat))‖
          ≤ ‖-(vecExpVal (vk k) ((1 - Q.mat) * (E i).mat))‖ +
            ‖vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat))‖ := norm_sub_le _ _
        _ = ‖vecExpVal (vk k) ((1 - Q.mat) * (E i).mat)‖ +
            ‖vecExpVal (vk k) (Q.mat * (E i).mat * (1 - Q.mat))‖ := by rw [norm_neg]
        _ ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by linarith
    -- Average over the eigenvalues `lam k` and apply Cauchy-Schwarz
    have hdiff_exp : |b' i - b i| ≤
        ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
      have hrew : b' i - b i = (1 / 2 : ℝ) * RCLike.re (ω.m * (Q.mat * (E i).mat * Q.mat - (E i).mat)).trace := by
        dsimp only [b', b]
        rw [exp_val_eq_re_trace, exp_val_eq_re_trace]
        change RCLike.re (ω.m * (((1 / 2 : ℝ) : ℂ) • (Q.mat * (E i).mat * Q.mat))).trace -
          RCLike.re (ω.m * (E i).mat).trace / 2 = _
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub, map_sub]
        simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        ring
      rw [hrew, hdecomp, Matrix.sum_mul, Matrix.trace_sum, map_sum, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |∑ k : d, RCLike.re (((lam k : ℂ) • (MState.pure (ket k)).m *
              (Q.mat * (E i).mat * Q.mat - (E i).mat)).trace)|
          ≤ (1 / 2 : ℝ) * ∑ k : d, |RCLike.re (((lam k : ℂ) • (MState.pure (ket k)).m *
              (Q.mat * (E i).mat * Q.mat - (E i).mat)).trace)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ k : d, lam k * (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              abs_mul, abs_of_nonneg (hlam_nn k), htr_pure k]
            exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hdiff_pure k)) (hlam_nn k)
        _ = ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    -- `∑ lam k * ‖(1 - Q) vk k‖^2 = Tr(ω (1 - Q)^2) ≤ p_prev`
    have hsum_sq : ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ ^ 2 ≤ p_prev := by
      have hterm_eq : ∀ k : d,
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ ^ 2 : ℝ) : ℂ) =
          vecExpVal (vk k) ((1 - Q.mat) * (1 - Q.mat)) := by
        intro k
        have h1 := vecExpVal_conjTranspose_mul (vk k) (1 - Q.mat) (1 - Q.mat)
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.H.eq] at h1
        rw [h1, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have htr_eq : ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ ^ 2 =
          ω.exp_val oneSubQ_sq := by
        rw [exp_val_eq_re_trace]
        change _ = RCLike.re (ω.m * ((1 - Q.mat) * (1 - Q.mat))).trace
        rw [hdecomp, Matrix.sum_mul, Matrix.trace_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr_pure k,
          ← hterm_eq k, Complex.ofReal_re]
      rw [htr_eq]
      have hle := ω.exp_val_le_exp_val h1mQ_sq
      rw [ω.exp_val_sub, ω.exp_val_one] at hle
      exact hle
    -- Cauchy-Schwarz: `(∑ lam k * a_k)^2 ≤ (∑ lam k) * (∑ lam k * a_k^2) ≤ p_prev`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d)
      (fun k => Real.sqrt (lam k))
      (fun k => Real.sqrt (lam k) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖)
    have hL_cs : ∑ k : d, Real.sqrt (lam k) *
        (Real.sqrt (lam k) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖) =
        ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hlam_nn k)]
    have hR1 : ∑ k : d, (Real.sqrt (lam k)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hlam_nn _)]; exact hlam_sum
    have hR2 : ∑ k : d, (Real.sqrt (lam k) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖) ^ 2 =
        ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlam_nn k)]
    rw [hL_cs, hR1, one_mul, hR2] at hcs
    have hsq_le : |b' i - b i| ^ 2 ≤ (Real.sqrt p_prev) ^ 2 := by
      rw [Real.sq_sqrt hp_prev_nn]
      calc |b' i - b i| ^ 2
          ≤ (∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff_exp 2
        _ ≤ ∑ k : d, lam k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q.mat) (vk k)‖ ^ 2 := hcs
        _ ≤ p_prev := hsum_sq
    nlinarith only [hsq_le, abs_nonneg (b' i - b i), Real.sqrt_nonneg p_prev]
  -- (3) Deterministic flip count bounds
  have hpart3 : ∀ U : ℝ, p_prev ≤ U →
      (U ≤ 1 / 256 → (Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card = 0) ∧
      ((Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card : ℝ) ≤ 16 * A := by
    intro U hpU
    constructor
    · intro hU_le
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      push Not
      have h1 := hpart2 i
      have h2 : Real.sqrt p_prev ≤ 1 / 16 := by
        have hsqrt256 : Real.sqrt (1 / 256 : ℝ) = 1 / 16 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        rw [← hsqrt256]
        exact Real.sqrt_le_sqrt (hpU.trans hU_le)
      linarith
    · have hsum_filt : ((Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card : ℝ) * (1 / 16) ≤ A := by
        calc ((Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|)).card : ℝ) * (1 / 16)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|), (1 / 16 : ℝ) := by
                simp [Finset.sum_const]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 / 16 < |b' i - b i|), (b i + b' i) := by
                refine Finset.sum_le_sum fun i hi => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hb0 : 0 ≤ b i := div_nonneg (hE_exp_nn i) (by norm_num)
                have hb'0 : 0 ≤ b' i := hR'_nn i
                have habs : |b' i - b i| ≤ b i + b' i := by
                  rw [abs_le]; constructor <;> linarith
                linarith
          _ ≤ ∑ i : Fin M, (b i + b' i) :=
                Finset.sum_le_univ_sum_of_nonneg fun i =>
                  add_nonneg (div_nonneg (hE_exp_nn i) (by norm_num)) (hR'_nn i)
          _ ≤ A := hpart1
      linarith
  -- (4) Expected flip count `eq:flip-count-pilot` and (5) Contraction arithmetic
  refine ⟨hpart1, ⟨hp_prev_nn, hpart2⟩, hpart3, ?_, ?_⟩
  · intro Ω _ μ U cnt q hq hcnt htail
    have hpt : ∀ x : Ω, cnt x ≤ if 1 / 256 < U x then 16 * A else 0 := fun x => by
      split_ifs with h
      · exact (hcnt x).2
      · exact (hcnt x).1 (le_of_not_gt h)
    calc probExpect μ cnt
        ≤ probExpect μ (fun x => if 1 / 256 < U x then 16 * A else 0) := probExpect_mono μ hpt
      _ = 16 * A * probEvent μ (fun x => 1 / 256 < U x) := by
          rw [probEvent_eq_expect, ← probExpect_smul]
          unfold probExpect
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only
          split_ifs <;> ring
      _ ≤ 16 * A * (1 / (512 * q)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = A / (32 * q) := by field_simp [hq.ne']; ring
  · intro EW X q hq hX hEW
    have hq_pos : 0 < q := by linarith
    have h214 : (2 : ℝ) ^ (-(14 : ℤ)) = 1 / 16384 := by norm_num
    rw [h214]
    have h1 : (1 / 16384 : ℝ) * EW / q ≤ (1 / 16384 : ℝ) * ((M : ℝ) / X + 2048 * A) / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEW (by norm_num)) hq_pos.le
    have h2 : (1 / 16384 : ℝ) * ((M : ℝ) / X) / q ≤ (M : ℝ) / X := by
      have hMX_nn : 0 ≤ (M : ℝ) / X := by positivity
      rw [div_le_iff₀ hq_pos]
      nlinarith
    have h3 : (1 / 16384 : ℝ) * (2048 * A) / q + A / (32 * q) = 5 * A / (32 * q) := by
      field_simp [hq_pos.ne']; ring
    have h4 : 5 * A / (32 * q) ≤ A / (2 * q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsplit : (1 / 16384 : ℝ) * ((M : ℝ) / X + 2048 * A) / q =
        (1 / 16384 : ℝ) * ((M : ℝ) / X) / q + (1 / 16384 : ℝ) * (2048 * A) / q := by ring
    have h2MX : 2 * (M : ℝ) / X = (M : ℝ) / X + (M : ℝ) / X := by ring
    linarith

/-- **Blueprint §4.5 Explicit Cold-Start Parameter Coupling (`app_space.tex` L58):**
    Linking `thm:probe-space` to the `prop:single-pass-peeling` choice `X ≥ 2^12 * M^3`:
    with `g = Nat.clog 2 (X ^ 2)` (so `4^g ≥ X^4`), `u_0 = 2^(-g) * u_*`, `W ≤ M`, and
    `ζ = 2^(-48) / (192 e)` (the exact `A_* = 1` threshold of `sec_pauli_sharp.tex` L16),
    either `(M ≥ 2 ∧ u_* ≤ 1)` OR `(M ≥ 1 ∧ u_*^2 ≤ 2^(-10))` guarantees `W * u_0^2 ≤ ζ`
    (hence `W * u_0^2 / 1 ≤ 32 ζ k` selects `L = 1` with zero field at step 0). -/
theorem probe_space_cold_start_param {M X k : ℕ} {W u_star : ℝ}
    (hM : 1 ≤ M) (hX : 2 ^ 12 * M ^ 3 ≤ X) (hk : 1 ≤ k)
    (hW : W ≤ (M : ℝ)) (hu_nn : 0 ≤ u_star)
    (hbranch : (2 ≤ M ∧ u_star ≤ 1) ∨ u_star ^ 2 ≤ (2 : ℝ) ^ (-(10 : ℤ))) :
    let g : ℕ := Nat.clog 2 (X ^ 2)
    let u₀ : ℝ := (2 : ℝ) ^ (-(g : ℤ)) * u_star
    let ζ : ℝ := (2 : ℝ) ^ (-(48 : ℤ)) / (192 * Real.exp 1)
    W * u₀ ^ 2 ≤ ζ ∧ W * u₀ ^ 2 / 1 ≤ 32 * ζ * (k : ℝ) := by
  intro g u₀ ζ
  have hX_pos : 1 ≤ X := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    nlinarith
  have h2g : X ^ 2 ≤ 2 ^ g := Nat.le_pow_clog (by norm_num) (X ^ 2)
  have h4g : (X : ℝ) ^ 4 ≤ (4 : ℝ) ^ g := by
    have hnat : (X ^ 2) ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left h2g 2
    have hR : ((X ^ 2) ^ 2 : ℝ) ≤ ((2 ^ g) ^ 2 : ℝ) := by exact_mod_cast hnat
    have hL : ((X ^ 2) ^ 2 : ℝ) = (X : ℝ) ^ 4 := by ring
    have hR' : ((2 ^ g) ^ 2 : ℝ) = (4 : ℝ) ^ g := by rw [← pow_mul, mul_comm g 2, pow_mul]; norm_num
    linarith
  have h4g_pos : (0 : ℝ) < (4 : ℝ) ^ g := by positivity
  have hu0_sq : u₀ ^ 2 = u_star ^ 2 / (4 : ℝ) ^ g := by
    dsimp only [u₀]
    rw [mul_pow, _root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm g 2, pow_mul]
    norm_num; rw [div_eq_mul_inv, mul_comm]
  have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hζ_ge : (2 : ℝ) ^ (-(58 : ℤ)) ≤ ζ := by
    dsimp only [ζ]
    have hden : 192 * Real.exp 1 ≤ 1024 := by linarith
    have h1 : (2 : ℝ) ^ (-(48 : ℤ)) / 1024 ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (192 * Real.exp 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h2 : (2 : ℝ) ^ (-(58 : ℤ)) = (2 : ℝ) ^ (-(48 : ℤ)) / 1024 := by norm_num
    linarith
  have hX4_ge : (2 : ℝ) ^ 48 * (M : ℝ) ^ 12 ≤ (X : ℝ) ^ 4 := by
    have hXR : (2 : ℝ) ^ 12 * (M : ℝ) ^ 3 ≤ (X : ℝ) := by exact_mod_cast hX
    have h4 := pow_le_pow_left₀ (by positivity) hXR 4
    have hrew : ((2 : ℝ) ^ 12 * (M : ℝ) ^ 3) ^ 4 = (2 : ℝ) ^ 48 * (M : ℝ) ^ 12 := by ring
    linarith
  have hM_div_4g : (M : ℝ) / (4 : ℝ) ^ g ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (M : ℝ) ^ 11 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ h4g_pos (by positivity)]
    have h1 : (2 : ℝ) ^ (-(48 : ℤ)) * (4 : ℝ) ^ g ≥ (M : ℝ) ^ 12 := by
      have h248 : (2 : ℝ) ^ (-(48 : ℤ)) * ((2 : ℝ) ^ 48 * (M : ℝ) ^ 12) = (M : ℝ) ^ 12 := by
        rw [← mul_assoc]; norm_num
      have hmul := mul_le_mul_of_nonneg_left (hX4_ge.trans h4g) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(48 : ℤ)))
      linarith
    have hM12 : (M : ℝ) * (M : ℝ) ^ 11 = (M : ℝ) ^ 12 := by ring
    linarith
  have hWu0 : W * u₀ ^ 2 ≤ ζ := by
    rw [hu0_sq]
    have h1 : W * (u_star ^ 2 / (4 : ℝ) ^ g) ≤ ((M : ℝ) / (4 : ℝ) ^ g) * u_star ^ 2 := by
      have hdiv : W * (u_star ^ 2 / (4 : ℝ) ^ g) = (W / (4 : ℝ) ^ g) * u_star ^ 2 := by ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW h4g_pos.le) (sq_nonneg _)
    refine h1.trans (le_trans ?_ hζ_ge)
    rcases hbranch with ⟨hM2, hu1⟩ | hu10
    · have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hM11 : (2 : ℝ) ^ 11 ≤ (M : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hM2R 11
      have hsq1 : u_star ^ 2 ≤ 1 := by nlinarith
      calc ((M : ℝ) / (4 : ℝ) ^ g) * u_star ^ 2
          ≤ ((M : ℝ) / (4 : ℝ) ^ g) * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = (M : ℝ) / (4 : ℝ) ^ g := mul_one _
        _ ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (M : ℝ) ^ 11 := hM_div_4g
        _ ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (2 : ℝ) ^ 11 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM11
        _ ≤ (2 : ℝ) ^ (-(58 : ℤ)) := by norm_num
    · have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM11 : (1 : ℝ) ≤ (M : ℝ) ^ 11 := one_le_pow₀ hM1R
      have hM48 : (M : ℝ) / (4 : ℝ) ^ g ≤ (2 : ℝ) ^ (-(48 : ℤ)) := by
        calc (M : ℝ) / (4 : ℝ) ^ g ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (M : ℝ) ^ 11 := hM_div_4g
          _ ≤ (2 : ℝ) ^ (-(48 : ℤ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hM11
          _ = (2 : ℝ) ^ (-(48 : ℤ)) := div_one _
      calc ((M : ℝ) / (4 : ℝ) ^ g) * u_star ^ 2
          ≤ (2 : ℝ) ^ (-(48 : ℤ)) * (2 : ℝ) ^ (-(10 : ℤ)) :=
            mul_le_mul hM48 hu10 (sq_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-(58 : ℤ)) := by norm_num
  refine ⟨hWu0, ?_⟩
  rw [div_one]
  have hζ_nn : 0 ≤ ζ := by dsimp only [ζ]; positivity
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith only [hWu0, hζ_nn, hkR]

end ProbeSpaceCore

/-! ## Section 4: Appendix H.3 Compile Helpers (`app_general_circuits.tex` L10–62, L120–141)
    Hoeffding abort threshold bound on `(2 u_j y_{ji})^2 > C log(M N) / s`, pre-abort field and
    LCU simulation scale bounds, and concrete LCU block encoding of `H = (u/2) ∑_i (v_i I + Z_i) E_i`. -/

section SharedQSVTCompileHelpers

/-- **Appendix H.3 Hoeffding Abort Threshold & Pre-Abort Scale Bound (`app_general_circuits.tex` L126–135):**
    For `M ≥ 1`, `N ≥ 1`, `s ≥ 1`, mean bound `c_μ ≥ 0`, and `C ≥ max (4 * c_μ^2) 256`:
    1. **Single-step conditional Hoeffding bound:** For any `s` independent draws `Z_r ∈ [-2, 2]`
       (`probProdPi p`) whose average `Y_bar = s⁻¹ ∑ Z_r` has `|E[Y_bar]| ≤ c_μ / √s`,
       `Pr[(Y_bar)^2 > C * paperLog (M * N) / s] ≤ 1 / (40 * M^3 * N)`.
    2. **Union bound across all `N` shots and `M` observables:** If each `(j, i) ∈ Fin N × Fin M`
       triggers abort with probability `≤ 1 / (40 * M^3 * N)`, the probability of aborting on ANY
       shot/observable is at most `1 / (40 * M^2)`.
    3. **Pre-abort field & LCU scale bound:** When every prior reading obeys
       `(2 u_k y_{ki})^2 ≤ C * paperLog (M * N) / s`, with `∑_k |a_{jk}| ≤ c_a * s`,
       `u_j ≤ 2 u_k` (`u_k > 0`) on the support of `a_{jk}`, and `u_j * √s ≤ c_u`:
       - `|v_i| ≤ 32 * c_a * √(C * s * paperLog (M * N)) + 8 * u_j` (`O(√(s log(MN)))`),
       - `t = (u_j / 2) * ∑_i (|v_i| + 1) ≤ (M / 2) * (32 * c_a * c_u * √(C * paperLog (M * N)) + 8 * u_j^2 + u_j)` (`O(M √(log(MN)))`). -/
theorem hoeffding_abort_threshold_bound {M N s : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hs : 1 ≤ s)
    {c_μ C : ℝ} (hcμ : 0 ≤ c_μ) (hC1 : 4 * c_μ ^ 2 ≤ C) (hC2 : 256 ≤ C) :
    let L_MN : ℝ := paperLog ((M * N : ℕ) : ℝ)
    -- (1) Conditional Hoeffding tail on `(2 u_j y_{ji})^2 > C * paperLog(M N) / s`
    (∀ {α : Fin s → Type} [∀ r, Fintype (α r)]
      (p : ∀ r, ProbDistribution (α r)) (Z : ∀ r, α r → ℝ)
      (hZ : ∀ r x, -2 ≤ Z r x ∧ Z r x ≤ 2)
      (hmean : |(s : ℝ)⁻¹ * ∑ r : Fin s, probExpect (p r) (Z r)| ≤ c_μ / Real.sqrt (s : ℝ)),
      probEvent (probProdPi p)
        (fun x => C * L_MN / (s : ℝ) < ((s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r)) ^ 2) ≤
        1 / (40 * (M : ℝ) ^ 3 * (N : ℝ))) ∧
    -- (2) Union bound over `Fin N × Fin M` gives total abort probability `≤ 1 / (40 M^2)`
    (∀ {Ω : Type} [Fintype Ω] (μ : ProbDistribution Ω) (Abort : Fin N → Fin M → Ω → Prop)
      [∀ j i, DecidablePred (Abort j i)],
      (∀ j i, probEvent μ (Abort j i) ≤ 1 / (40 * (M : ℝ) ^ 3 * (N : ℝ))) →
      probEvent μ (fun ω => ∃ j : Fin N, ∃ i : Fin M, Abort j i ω) ≤ 1 / (40 * (M : ℝ) ^ 2)) ∧
    -- (3) Pre-abort field `v_i = 32 u_j (c_hat_i - 1/4)` and LCU scale `t = (u_j / 2) ∑ (|v_i| + 1)`
    (∀ {K_hist : ℕ} (a : Fin K_hist → ℝ) (u_k : Fin K_hist → ℝ) (y : Fin K_hist → Fin M → ℝ)
      {u_j c_a c_u : ℝ} (huj : 0 ≤ u_j) (hca : 0 ≤ c_a) (hcu : 0 ≤ c_u)
      (ha_sum : ∑ k : Fin K_hist, |a k| ≤ c_a * (s : ℝ))
      (hu_ratio : ∀ k : Fin K_hist, a k ≠ 0 → 0 < u_k k ∧ u_j ≤ 2 * u_k k)
      (hno_abort : ∀ k i, (2 * u_k k * y k i) ^ 2 ≤ C * L_MN / (s : ℝ))
      (hu_sqrt : u_j * Real.sqrt (s : ℝ) ≤ c_u),
      let v : Fin M → ℝ := fun i => 32 * u_j * ((∑ k : Fin K_hist, a k * y k i) - 1 / 4)
      let t_scale : ℝ := (u_j / 2) * ∑ i : Fin M, (|v i| + 1)
      (∀ i, |v i| ≤ 32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN) + 8 * u_j) ∧
      t_scale ≤ ((M : ℝ) / 2) * (32 * c_a * c_u * Real.sqrt (C * L_MN) + 8 * u_j ^ 2 + u_j)) := by
  intro L_MN
  have hL_ge1 : 1 ≤ L_MN := paperLog_ge_one _
  have hC_pos : 0 < C := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  -- Part (1): Conditional Hoeffding tail
  · intro α _ p Z hZ hmean
    set τ : ℝ := Real.sqrt (C * L_MN / (s : ℝ))
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ_sq : τ ^ 2 = C * L_MN / (s : ℝ) := Real.sq_sqrt (by positivity)
    have h2μ_le_τ : 2 * |(s : ℝ)⁻¹ * ∑ r : Fin s, probExpect (p r) (Z r)| ≤ τ := by
      have h1 : 2 * (c_μ / Real.sqrt (s : ℝ)) ≤ τ := by
        have hsq : (2 * (c_μ / Real.sqrt (s : ℝ))) ^ 2 ≤ τ ^ 2 := by
          rw [hτ_sq, mul_pow, div_pow, Real.sq_sqrt hs_pos.le]
          have : (2 : ℝ) ^ 2 * c_μ ^ 2 ≤ C * L_MN := by nlinarith only [hC1, hL_ge1, hC_pos]
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right this hs_pos.le
        have hnn : 0 ≤ 2 * (c_μ / Real.sqrt (s : ℝ)) := by positivity
        nlinarith only [hsq, hnn, hτ_pos]
      linarith
    have hV : ∑ _r : Fin s, ((2 : ℝ) - (-2 : ℝ)) ^ 2 = 16 * (s : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ]; ring
    have hV_pos : 0 < ∑ _r : Fin s, ((2 : ℝ) - (-2 : ℝ)) ^ 2 := by rw [hV]; positivity
    have hhoeff := hoeffding_finset_two_sided p Z (fun _ => -2) (fun _ => 2) hZ
      (t := (s : ℝ) * (τ / 2)) (by positivity) hV_pos
    have hsub : probEvent (probProdPi p)
          (fun x => C * L_MN / (s : ℝ) < ((s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r)) ^ 2) ≤
        probEvent (probProdPi p)
          (fun x => (s : ℝ) * (τ / 2) ≤ |∑ r : Fin s, (Z r (x r) - probExpect (p r) (Z r))|) := by
      refine probEvent_mono _ fun x hx => ?_
      have hgt : τ < |(s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r)| := by
        rw [← hτ_sq] at hx
        have habs_sq : |(s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r)| ^ 2 =
            ((s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r)) ^ 2 := sq_abs _
        rw [← habs_sq] at hx
        nlinarith only [hx, hτ_pos, abs_nonneg ((s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r))]
      have hdev : τ / 2 ≤ |(s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r) -
          (s : ℝ)⁻¹ * ∑ r : Fin s, probExpect (p r) (Z r)| := by
        have htri := abs_sub_abs_le_abs_sub
          ((s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r))
          ((s : ℝ)⁻¹ * ∑ r : Fin s, probExpect (p r) (Z r))
        linarith
      have hscale : |(s : ℝ)⁻¹ * ∑ r : Fin s, Z r (x r) -
          (s : ℝ)⁻¹ * ∑ r : Fin s, probExpect (p r) (Z r)| =
          (s : ℝ)⁻¹ * |∑ r : Fin s, (Z r (x r) - probExpect (p r) (Z r))| := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      rw [hscale] at hdev
      have hmul := mul_le_mul_of_nonneg_left hdev hs_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
    refine hsub.trans (hhoeff.trans ?_)
    rw [hV]
    have hexp_arg : -2 * ((s : ℝ) * (τ / 2)) ^ 2 / (16 * (s : ℝ)) = -(C / 32) * L_MN := by
      rw [mul_pow, div_pow, hτ_sq]
      field_simp [hs_pos.ne']; ring
    rw [hexp_arg]
    -- Show `2 * exp(-(C/32) L_MN) ≤ 1 / (40 M^3 N)` since `C / 32 ≥ 8` and `80 M^3 N ≤ exp(8 L_MN)`
    have hMN_le : ((M * N : ℕ) : ℝ) ≤ Real.exp (Real.log 2 * L_MN) := by
      have hlog : Real.logb 2 ((M * N : ℕ) : ℝ) ≤ L_MN := logb_two_le_paperLog _
      have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by positivity
      calc ((M * N : ℕ) : ℝ)
          = (2 : ℝ) ^ (Real.logb 2 ((M * N : ℕ) : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        _ ≤ (2 : ℝ) ^ L_MN := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
        _ = Real.exp (Real.log 2 * L_MN) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h80_le : (80 : ℝ) ≤ Real.exp 5 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      have h5 : (27 / 10 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5 ⊢; linarith
    have hprod_le : 80 * (M : ℝ) ^ 3 * (N : ℝ) ≤ Real.exp (8 * L_MN) := by
      have hM3N : (M : ℝ) ^ 3 * (N : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ 3 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
        have hM3 : 0 ≤ (M : ℝ) ^ 3 := by positivity
        push_cast; rw [mul_pow]; nlinarith
      have h3 : ((M * N : ℕ) : ℝ) ^ 3 ≤ Real.exp (3 * Real.log 2 * L_MN) := by
        calc ((M * N : ℕ) : ℝ) ^ 3
            ≤ (Real.exp (Real.log 2 * L_MN)) ^ 3 := pow_le_pow_left₀ (by positivity) hMN_le 3
          _ = Real.exp (3 * Real.log 2 * L_MN) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hlog2 : Real.log 2 ≤ 7 / 10 := le_trans Real.log_two_lt_d9.le (by norm_num)
      have hexp_sum : 5 + 3 * Real.log 2 * L_MN ≤ 8 * L_MN := by nlinarith only [hL_ge1, hlog2]
      calc 80 * (M : ℝ) ^ 3 * (N : ℝ)
          ≤ 80 * ((M * N : ℕ) : ℝ) ^ 3 := by linarith
        _ ≤ Real.exp 5 * Real.exp (3 * Real.log 2 * L_MN) :=
            mul_le_mul h80_le h3 (by positivity) (by positivity)
        _ = Real.exp (5 + 3 * Real.log 2 * L_MN) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (8 * L_MN) := Real.exp_le_exp.mpr hexp_sum
    have hC8 : 8 * L_MN ≤ C / 32 * L_MN := by nlinarith only [hC2, hL_ge1]
    have h80_leC : 80 * (M : ℝ) ^ 3 * (N : ℝ) ≤ Real.exp (C / 32 * L_MN) :=
      hprod_le.trans (Real.exp_le_exp.mpr hC8)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 40 * (M : ℝ) ^ 3 * (N : ℝ))]
    have hrew : 2 * Real.exp (-(C / 32) * L_MN) * (40 * (M : ℝ) ^ 3 * (N : ℝ)) =
        (80 * (M : ℝ) ^ 3 * (N : ℝ)) * Real.exp (-(C / 32 * L_MN)) := by
      have : -(C / 32) * L_MN = -(C / 32 * L_MN) := by ring
      rw [this]; ring
    rw [hrew, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h80_leC
  -- Part (2): Union bound over `Fin N × Fin M` and Part (3): Pre-abort bounds
  · intro Ω _ μ Abort _ hAbort
    have heq : probEvent μ (fun ω => ∃ j : Fin N, ∃ i : Fin M, Abort j i ω) =
        probEvent μ (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin N × Fin M)), Abort p.1 p.2 ω) := by
      unfold probEvent
      congr 1; ext ω; simp
    rw [heq]
    calc probEvent μ (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin N × Fin M)), Abort p.1 p.2 ω)
        ≤ ∑ p : Fin N × Fin M, probEvent μ (Abort p.1 p.2) := probEvent_biUnion_le μ _ _
      _ ≤ ∑ _p : Fin N × Fin M, (1 / (40 * (M : ℝ) ^ 3 * (N : ℝ))) :=
          Finset.sum_le_sum fun p _ => hAbort p.1 p.2
      _ = ((N * M : ℕ) : ℝ) * (1 / (40 * (M : ℝ) ^ 3 * (N : ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (40 * (M : ℝ) ^ 2) := by
          push_cast; field_simp [hM_pos.ne', hN_pos.ne']
  · intro K_hist a u_k y u_j c_a c_u huj hca hcu ha_sum hu_ratio hno_abort hu_sqrt v t_scale
    have hv_bd : ∀ i : Fin M, |v i| ≤ 32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN) + 8 * u_j := by
      intro i
      have hterm : ∀ k : Fin K_hist,
          |u_j * (a k * y k i)| ≤ |a k| * Real.sqrt (C * L_MN / (s : ℝ)) := by
        intro k
        by_cases hak : a k = 0
        · simp [hak]
        · have ⟨huk_pos, hrat⟩ := hu_ratio k hak
          have h2uy : |2 * u_k k * y k i| ≤ Real.sqrt (C * L_MN / (s : ℝ)) := by
            have hsq : |2 * u_k k * y k i| ^ 2 ≤ (Real.sqrt (C * L_MN / (s : ℝ))) ^ 2 := by
              rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hno_abort k i
            nlinarith only [hsq, abs_nonneg (2 * u_k k * y k i), Real.sqrt_nonneg (C * L_MN / (s : ℝ))]
          have hrew : u_j * (a k * y k i) = a k * (u_j / (2 * u_k k)) * (2 * u_k k * y k i) := by
            field_simp [huk_pos.ne']
          rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg huj (by positivity))]
          have hdiv1 : u_j / (2 * u_k k) ≤ 1 := (div_le_one (by positivity)).mpr hrat
          calc |a k| * (u_j / (2 * u_k k)) * |2 * u_k k * y k i|
              ≤ |a k| * 1 * Real.sqrt (C * L_MN / (s : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 (abs_nonneg _)) h2uy (abs_nonneg _) (by positivity)
            _ = |a k| * Real.sqrt (C * L_MN / (s : ℝ)) := by rw [mul_one]
      have hsum_bd : |u_j * ∑ k : Fin K_hist, a k * y k i| ≤
          c_a * Real.sqrt (C * (s : ℝ) * L_MN) := by
        rw [Finset.mul_sum]
        calc |∑ k : Fin K_hist, u_j * (a k * y k i)|
            ≤ ∑ k : Fin K_hist, |u_j * (a k * y k i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin K_hist, |a k| * Real.sqrt (C * L_MN / (s : ℝ)) :=
              Finset.sum_le_sum fun k _ => hterm k
          _ = (∑ k : Fin K_hist, |a k|) * Real.sqrt (C * L_MN / (s : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (c_a * (s : ℝ)) * Real.sqrt (C * L_MN / (s : ℝ)) :=
              mul_le_mul_of_nonneg_right ha_sum (Real.sqrt_nonneg _)
          _ = c_a * Real.sqrt (C * (s : ℝ) * L_MN) := by
              rw [Real.sqrt_div (by positivity), mul_assoc]
              congr 1
              have hrt_mul : Real.sqrt (C * (s : ℝ) * L_MN) = Real.sqrt (C * L_MN) * Real.sqrt (s : ℝ) := by
                rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
              rw [hrt_mul]
              have hsr_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
              field_simp [hsr_ne]
              exact (Real.sq_sqrt hs_pos.le).symm
      have hv_rew : v i = 32 * (u_j * ∑ k : Fin K_hist, a k * y k i) - 8 * u_j := by
        dsimp only [v]; ring
      rw [hv_rew]
      calc |32 * (u_j * ∑ k : Fin K_hist, a k * y k i) - 8 * u_j|
          ≤ |32 * (u_j * ∑ k : Fin K_hist, a k * y k i)| + |8 * u_j| := abs_sub _ _
        _ = 32 * |u_j * ∑ k : Fin K_hist, a k * y k i| + 8 * u_j := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * u_j)]
        _ ≤ 32 * (c_a * Real.sqrt (C * (s : ℝ) * L_MN)) + 8 * u_j := by linarith
        _ = 32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN) + 8 * u_j := by ring
    refine ⟨hv_bd, ?_⟩
    have hrt_split : Real.sqrt (C * (s : ℝ) * L_MN) = Real.sqrt (s : ℝ) * Real.sqrt (C * L_MN) := by
      rw [← Real.sqrt_mul hs_pos.le]; congr 1; ring
    have hu_term : u_j * (32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN)) ≤
        32 * c_a * c_u * Real.sqrt (C * L_MN) := by
      rw [hrt_split]
      have hrew : u_j * (32 * c_a * (Real.sqrt (s : ℝ) * Real.sqrt (C * L_MN))) =
          32 * c_a * (u_j * Real.sqrt (s : ℝ)) * Real.sqrt (C * L_MN) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu_sqrt (by positivity)) (Real.sqrt_nonneg _)
    calc t_scale
        ≤ (u_j / 2) * ∑ _i : Fin M, (32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN) + 8 * u_j + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by linarith [hv_bd i]) (by positivity)
      _ = ((M : ℝ) / 2) * (u_j * (32 * c_a * Real.sqrt (C * (s : ℝ) * L_MN)) + 8 * u_j ^ 2 + u_j) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((M : ℝ) / 2) * (32 * c_a * c_u * Real.sqrt (C * L_MN) + 8 * u_j ^ 2 + u_j) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- **Appendix H.3 Shared-QSVT Pulse Block Encoding (`app_general_circuits.tex` L121–124):**
    Given exact zero-block encodings `U_E i` of effects `E_i` on `d`, builds the concrete LCU
    block encoding of `H = (u / 2) ∑_i ((v_i I + Z_i) ⊗ E_i)` on `QubitVec M × d` at exact scale
    `t = (u / 2) ∑_i (|v_i| + 1)` with error `0`. -/
theorem lcu_shared_qsvt_blockEncoding {M : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d] [NeZero M]
    (hM : 0 < M) {u : ℝ} (hu : 0 < u) (v : Fin M → ℝ)
    (E : Fin M → HermitianMat d ℂ)
    (U_E : Fin M → Matrix (A × d) (A × d) ℂ)
    (hU_E : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_E i) = (E i).mat) :
    let t_scale : ℝ := (u / 2) * ∑ i : Fin M, (|v i| + 1)
    let H_mat : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
      ∑ i : Fin M,
        ((((u / 2) * v i : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (E i).mat p.2 q.2 else 0) +
         ((u / 2 : ℝ) : ℂ) • (Matrix.of fun p q => probeZ M i p.1 q.1 * (E i).mat p.2 q.2))
    ∃ U_H : Matrix ((Fin (2 * M) × A) × (QubitVec M × d)) ((Fin (2 * M) × A) × (QubitVec M × d)) ℂ,
      IsBlockEncoding U_H H_mat t_scale 0 := by
  intro t_scale H_mat
  have h2M : 0 < 2 * M := Nat.mul_pos (by norm_num) hM
  -- Term `k : Fin (2 * M)`: `k.val < M` encodes `(u/2 * v_i) (I ⊗ E_i)`, `k.val ≥ M` encodes `(u/2) (Z_i ⊗ E_i)`
  let termW : Fin (2 * M) → ℝ := fun k =>
    if k.val < M then (u / 2) * |v ⟨k.val % M, Nat.mod_lt _ hM⟩| else u / 2
  let termSgn : Fin (2 * M) → ℂ := fun k =>
    if k.val < M then (if 0 ≤ v ⟨k.val % M, Nat.mod_lt _ hM⟩ then 1 else -1) else 1
  let liftI : Fin M → Matrix (A × (QubitVec M × d)) (A × (QubitVec M × d)) ℂ := fun i =>
    Matrix.of fun p q => if p.2.1 = q.2.1 then U_E i (p.1, p.2.2) (q.1, q.2.2) else 0
  let liftZ : Fin M → Matrix (A × (QubitVec M × d)) (A × (QubitVec M × d)) ℂ := fun i =>
    Matrix.of fun p q => probeZ M i p.2.1 q.2.1 * U_E i (p.1, p.2.2) (q.1, q.2.2)
  let termU : Fin (2 * M) → Matrix (A × (QubitVec M × d)) (A × (QubitVec M × d)) ℂ := fun k =>
    let i : Fin M := ⟨k.val % M, Nat.mod_lt _ hM⟩
    if k.val < M then liftI i else liftZ i
  have hliftI_u : ∀ i, liftI i ∈ Matrix.unitaryGroup (A × (QubitVec M × d)) ℂ := by
    intro i
    have hUU := (Matrix.mem_unitaryGroup_iff).mp (hU_E i)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftI, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hb : b₁ = b₂
    · subst hb
      have hinner : ∀ a : A,
          ∑ b : QubitVec M, ∑ z : d,
            (if b₁ = b then U_E i (a₁, x₁) (a, z) else 0) *
            star (if b₁ = b then U_E i (a₂, x₂) (a, z) else 0) =
          ∑ z : d, U_E i (a₁, x₁) (a, z) * star (U_E i (a₂, x₂) (a, z)) := by
        intro a; rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb'; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hb']
        · simp
      have hsum_a :
          (∑ a : A, ∑ b : QubitVec M, ∑ z : d,
            (if b₁ = b then U_E i (a₁, x₁) (a, z) else 0) *
            star (if b₁ = b then U_E i (a₂, x₂) (a, z) else 0)) =
          ∑ a : A, ∑ z : d, U_E i (a₁, x₁) (a, z) * star (U_E i (a₂, x₂) (a, z)) :=
        Finset.sum_congr rfl fun a _ => hinner a
      rw [hsum_a]
      have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hxy
      rw [hxy]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : x₁ = x₂ <;> simp [h1, h2]
    · have hne : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ x₁ = x₂) := fun h => hb h.2.1
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : b₁ = b
      · have h2 : b₂ ≠ b := fun h => hb (h1.trans h.symm); simp [h1, h2]
      · simp [h1]
  have hliftZ_u : ∀ i, liftZ i ∈ Matrix.unitaryGroup (A × (QubitVec M × d)) ℂ := by
    intro i
    have hUU := (Matrix.mem_unitaryGroup_iff).mp (hU_E i)
    have hZZ := (Matrix.mem_unitaryGroup_iff).mp (pauliMat_unitary (probePauli M i .Z))
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftZ, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, star_mul']
    have hfactor :
        (∑ a : A, ∑ b : QubitVec M, ∑ z : d,
          probeZ M i b₁ b * U_E i (a₁, x₁) (a, z) *
          (star (probeZ M i b₂ b) * star (U_E i (a₂, x₂) (a, z)))) =
        (∑ b : QubitVec M, probeZ M i b₁ b * star (probeZ M i b₂ b)) *
        (∑ a : A, ∑ z : d, U_E i (a₁, x₁) (a, z) * star (U_E i (a₂, x₂) (a, z))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hfactor]
    have hZb := congrFun₂ hZZ b₁ b₂
    have hUxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hZb hUxy
    change (∑ b : QubitVec M, probeZ M i b₁ b * star (probeZ M i b₂ b)) = if b₁ = b₂ then 1 else 0 at hZb
    rw [hZb, hUxy]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> by_cases h3 : x₁ = x₂ <;> simp [h1, h2, h3]
  -- Bijection `Fin 2 × Fin M ≃ Fin (2 * M)`
  let e2M : Fin 2 × Fin M ≃ Fin (2 * M) :=
    { toFun := fun p => ⟨p.1.val * M + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun k => (⟨k.val / M, Nat.div_lt_of_lt_mul (by have hk := k.isLt; linarith)⟩, ⟨k.val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨a, i⟩ => by
        ext
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun k => by ext; dsimp only; rw [mul_comm (k.val / M) M]; exact Nat.div_add_mod k.val M }
  have hW_sum : ∑ k : Fin (2 * M), termW k = t_scale := by
    rw [← Equiv.sum_comp e2M, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hlt0 : ∀ i : Fin M, (e2M (0, i)).val < M := fun i => by
      change 0 * M + i.val < M; simp [i.isLt]
    have hge1 : ∀ i : Fin M, ¬ (e2M (1, i)).val < M := fun i => by
      change ¬ (1 * M + i.val < M); omega
    have hmod0 : ∀ i : Fin M, (⟨(e2M (0, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun i => by
      ext; change (0 * M + i.val) % M = i.val; simp [Nat.mod_eq_of_lt i.isLt]
    simp only [termW, hlt0, hge1, hmod0, ↓reduceIte, ← Finset.sum_add_distrib]
    dsimp only [t_scale]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have ht_pos : 0 < t_scale := by
    dsimp only [t_scale]
    have hsum_pos : 0 < ∑ i : Fin M, (|v i| + 1) := by
      have hge : (M : ℝ) ≤ ∑ i : Fin M, (|v i| + 1) := by
        calc (M : ℝ) = ∑ _i : Fin M, (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin M, (|v i| + 1) := Finset.sum_le_sum fun i _ => by linarith [abs_nonneg (v i)]
      have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      linarith
    positivity
  have hlcu := lcuExactBlockEnc_isBlockEncoding h2M (w := termW)
    (fun k => by dsimp only [termW]; split_ifs <;> positivity)
    (by rw [hW_sum]; exact ht_pos)
    (sgn := termSgn) (fun k => by dsimp only [termSgn]; split_ifs <;> simp)
    (U := termU) (fun k => by dsimp only [termU]; split_ifs; exact hliftI_u _; exact hliftZ_u _)
  rw [hW_sum] at hlcu
  have hmatch : ∑ k : Fin (2 * M), ((termW k : ℂ) * termSgn k) • zeroBlock (termU k) = H_mat := by
    rw [← Equiv.sum_comp e2M, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    have hlt0 : ∀ i : Fin M, (e2M (0, i)).val < M := fun i => by
      change 0 * M + i.val < M; simp [i.isLt]
    have hge1 : ∀ i : Fin M, ¬ (e2M (1, i)).val < M := fun i => by
      change ¬ (1 * M + i.val < M); omega
    have hmod : ∀ (a : Fin 2) (i : Fin M), (⟨(e2M (a, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun a i => by
      ext; change (a.val * M + i.val) % M = i.val
      rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    dsimp only [H_mat]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zeroBlock_apply,
      termW, termSgn, termU, hlt0, hge1, hmod, ↓reduceIte, liftI, liftZ, Matrix.of_apply]
    have hEij := congrFun₂ (hU_zb i) x₁ x₂
    simp only [zeroBlock_apply] at hEij
    rw [hEij]
    have hv_sgn : (((u / 2) * |v i| : ℝ) : ℂ) * (if 0 ≤ v i then (1 : ℂ) else -1) =
        (((u / 2) * v i : ℝ) : ℂ) := by
      split_ifs with hv
      · rw [abs_of_nonneg hv, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hv)]; push_cast; ring
    rw [hv_sgn, mul_one]
  rw [hmatch] at hlcu
  exact ⟨lcuExactBlockEnc h2M termW termSgn termU, hlcu⟩

end SharedQSVTCompileHelpers

end

end WUP.GeneralTomography
