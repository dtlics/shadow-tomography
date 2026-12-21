import WUP.FermionicPool.LowerCore

/-!
# Fermionic Pool Perturbations, Real Transfer & Symmetric Moments (`WUP.FermionicPool.LowerMoments`)

Section 2 of Appendix K.5 (`app_pool_lower.tex`) of *What Uncertainty Protects*:
- **Section 2.1:** Weighted perturbation operators `R_w = I + ∑ w_j G_j` (`eq:deletion-rho`),
  exact spectrum bounds, pool-gradient operator norm bound `‖[H_Z0, F_g - F_g†]‖ ≤ 2 |λ_H|`,
  and exact pool derivatives (`≥ 6 ε` on active mode-0 doubles, `0` on all other pool gates).
- **Section 2.2:** Reusable moment-to-symmetric TV transfer `sym_transfer_of_moment_traceNorm`
  and real-eigenbasis transfer `lem_sym_transfer_real` (guaranteeing `IsRealKet`).
- **Section 2.3:** Exact symmetric-subspace likelihood ratio `sym_likelihood_ratio` (`eq:one-j`),
  symmetric Hilbert-Schmidt moment `sym_hs_moment` (`eq:sym-hs`), linear uncertainty bound
  `linear_sum_sq_le`, and discrete `(k+1)`-point DFT circle average `circle_avg_higher_order`
  (`eq:linear-rest`).
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 2.0: Local Hermitian, Spectral, and Hilbert-Schmidt Helpers -/

section SpectralHelpers

lemma hermitian_spectral_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) :
    A.mat = A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * A.H.eigenvectorUnitary.valᴴ := by
  have h := A.H.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using h

lemma matrix_one_l2_opNorm_le_one {α : Type*} [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
  have h1 : (1 : Matrix α α ℂ) = Matrix.diagonal (fun _ : α => (1 : ℂ)) := by
    ext a b; simp [Matrix.one_apply, Matrix.diagonal]
  rw [h1, Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) |>.mpr (fun _ => by simp)

private lemma unitary_l2_opNorm_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : ‖U.val‖ ≤ 1 := by
  have hU : U.valᴴ * U.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hsq : ‖U.val‖ ^ 2 = ‖U.valᴴ * U.val‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  rw [hU] at hsq
  have hle : ‖U.val‖ ^ 2 ≤ 1 := hsq.le.trans matrix_one_l2_opNorm_le_one
  nlinarith [norm_nonneg U.val]

private lemma hermitian_eigenvalues_abs_le_of_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) {a b : ℝ} (hlo : a • (1 : HermitianMat α ℂ) ≤ A)
    (hhi : A ≤ b • (1 : HermitianMat α ℂ)) (i : α) :
    a ≤ A.H.eigenvalues i ∧ A.H.eigenvalues i ≤ b := by
  have hmul := A.H.mulVec_eigenvectorBasis i
  have hunit : star (A.H.eigenvectorBasis i).ofLp ⬝ᵥ (A.H.eigenvectorBasis i).ofLp = 1 := by
    have h1 := orthonormal_iff_ite.mp A.H.eigenvectorBasis.orthonormal i i
    rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  constructor
  · have h := (HermitianMat.le_iff_mulVec_le.mp hlo) (A.H.eigenvectorBasis i).ofLp
    rw [hmul, dotProduct_smul, hunit, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hunit,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.real_le_real] at h
    exact h
  · have h := (HermitianMat.le_iff_mulVec_le.mp hhi) (A.H.eigenvectorBasis i).ofLp
    rw [hmul, dotProduct_smul, hunit, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hunit,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.real_le_real] at h
    exact h

private lemma hermitian_opNorm_le_of_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hlo : (-c) • (1 : HermitianMat α ℂ) ≤ A) (hhi : A ≤ c • (1 : HermitianMat α ℂ)) :
    ‖A.mat‖ ≤ c := by
  let U := A.H.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ))
  have hspec : A.mat = U.val * D * U.valᴴ := hermitian_spectral_eq A
  have hU : ‖U.val‖ ≤ 1 := unitary_l2_opNorm_le_one U
  have hUH : ‖U.valᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hU
  have hD : ‖D‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
    have hbd := hermitian_eigenvalues_abs_le_of_bounds A hlo hhi i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hbd
  rw [hspec]
  calc ‖U.val * D * U.valᴴ‖
      ≤ ‖U.val * D‖ * ‖U.valᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U.val‖ * ‖D‖) * ‖U.valᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * c) * 1 :=
        mul_le_mul (mul_le_mul hU hD (norm_nonneg _) zero_le_one) hUH (norm_nonneg _) (by positivity)
    _ = c := by ring

lemma hermitian_bounds_of_opNorm_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) {c : ℝ} (hnorm : ‖A.mat‖ ≤ c) :
    (-c) • (1 : HermitianMat α ℂ) ≤ A ∧ A ≤ c • (1 : HermitianMat α ℂ) := by
  have heig : ∀ i : α, |A.H.eigenvalues i| ≤ c := by
    intro i
    have : Nonempty α := ⟨i⟩
    have hmem : A.H.eigenvalues i ∈ spectrum ℝ A.mat := by
      rw [A.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hle : ‖A.H.eigenvalues i‖ ≤ ‖A.mat‖ := spectrum.norm_le_norm_of_mem hmem
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hnorm
  constructor
  · have hsub : A - (-c) • (1 : HermitianMat α ℂ) = A.cfc (fun x => x - (-c)) := by
      symm; rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_id', HermitianMat.cfc_const]
    rw [← sub_nonneg, hsub, HermitianMat.cfc_nonneg_iff]
    intro i; linarith [(abs_le.mp (heig i)).1]
  · have hsub : c • (1 : HermitianMat α ℂ) - A = A.cfc (fun x => c - x) := by
      symm; rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id']
    rw [← sub_nonneg, hsub, HermitianMat.cfc_nonneg_iff]
    intro i; linarith [(abs_le.mp (heig i)).2]

lemma hermitian_posDef_of_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) {c : ℝ} (hc : 0 < c) (hlo : c • (1 : HermitianMat α ℂ) ≤ A) :
    A.mat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨A.H, fun v hv => ?_⟩
  have hle := (HermitianMat.le_iff_mulVec_le.mp hlo) v
  have hv_pos : (0 : ℝ) < (star v ⬝ᵥ v).re := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hsum : (star v ⬝ᵥ v).re = ∑ j : α, ‖v j‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum]
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  have hc_pos : (0 : ℂ) < star v ⬝ᵥ ((c • (1 : HermitianMat α ℂ)).mat *ᵥ v) := by
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Complex.real_smul]
    have him : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [Complex.lt_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨mul_pos hc hv_pos, trivial⟩
  exact lt_of_lt_of_le hc_pos hle

private lemma hermitian_invSqrt_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    (R : HermitianMat α ℂ) {c : ℝ} (hc : 0 < c) (hlo : c • (1 : HermitianMat α ℂ) ≤ R) :
    ‖R⁻¹.sqrt.mat‖ ≤ Real.sqrt c⁻¹ := by
  have hpd : R.mat.PosDef := hermitian_posDef_of_lower_bound R hc hlo
  have hinv_cfc : R⁻¹ = R.cfc (fun x => x⁻¹) := by
    have := HermitianMat.inv_cfc_eq_cfc_inv (A := R) id (fun i => (hpd.eigenvalues_pos i).ne')
    simpa using this
  have hsqrt_cfc : R⁻¹.sqrt = R.cfc (fun x => Real.sqrt x⁻¹) := by
    rw [HermitianMat.sqrt, hinv_cfc, ← HermitianMat.cfc_comp]; rfl
  have heig_ge : ∀ i : α, c ≤ R.H.eigenvalues i := fun i => by
    have hmul := R.H.mulVec_eigenvectorBasis i
    have hunit : star (R.H.eigenvectorBasis i).ofLp ⬝ᵥ (R.H.eigenvectorBasis i).ofLp = 1 := by
      have h1 := orthonormal_iff_ite.mp R.H.eigenvectorBasis.orthonormal i i
      rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have h := (HermitianMat.le_iff_mulVec_le.mp hlo) (R.H.eigenvectorBasis i).ofLp
    rw [hmul, dotProduct_smul, hunit, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hunit,
      Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.real_le_real] at h
    exact h
  refine hermitian_opNorm_le_of_bounds R⁻¹.sqrt (Real.sqrt_nonneg _) ?_ ?_
  · have hnn : 0 ≤ R⁻¹.sqrt := HermitianMat.sqrt_nonneg _
    have hneg : (-Real.sqrt c⁻¹) • (1 : HermitianMat α ℂ) ≤ 0 := by
      rw [← sub_nonneg, zero_sub, neg_smul, neg_neg]
      exact smul_nonneg (Real.sqrt_nonneg _) zero_le_one
    exact hneg.trans hnn
  · rw [hsqrt_cfc, ← sub_nonneg]
    have hsub : Real.sqrt c⁻¹ • (1 : HermitianMat α ℂ) - R.cfc (fun x => Real.sqrt x⁻¹) =
        R.cfc (fun x => Real.sqrt c⁻¹ - Real.sqrt x⁻¹) := by
      symm; rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const]
    rw [hsub, HermitianMat.cfc_nonneg_iff]
    intro i
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt ((inv_le_inv₀ (hpd.eigenvalues_pos i) hc).mpr (heig_ge i)))

/-- Uniqueness of the PSD square root: if `0 ≤ B` and `B^2 = A`, then `A.sqrt = B`. -/
lemma hermitian_sqrt_eq_of_nonneg_of_sq_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A B : HermitianMat α ℂ) (hB : 0 ≤ B) (hsq : B.mat * B.mat = A.mat) :
    A.sqrt = B := by
  have hA : A = B.cfc (fun x => x ^ 2) := by
    ext a b
    rw [HermitianMat.mat_cfc, cfc_pow_id (R := ℝ) B.mat 2, pow_two]
    exact congrFun₂ hsq.symm a b
  rw [hA, HermitianMat.sqrt, ← HermitianMat.cfc_comp]
  have hcongr : B.cfc (Real.sqrt ∘ fun x => x ^ 2) = B.cfc id := by
    refine B.cfc_congr fun x hx => ?_
    rw [B.H.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Real.sqrt_sq ((HermitianMat.zero_le_iff.mp hB).eigenvalues_nonneg i)
  rw [hcongr, HermitianMat.cfc_id]

/-- Variance nonnegativity: `(Tr(σ A))^2 ≤ Tr(σ A^2)` for every state `σ` and Hermitian `A`. -/
lemma mstate_exp_val_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (σ : MState α) (A : HermitianMat α ℂ) :
    (σ.exp_val A) ^ 2 ≤ σ.exp_val (A ^ 2) := by
  set μ : ℝ := σ.exp_val A
  have hnn : 0 ≤ σ.exp_val ((A - μ • (1 : HermitianMat α ℂ)) ^ 2) := by
    refine MState.exp_val_nonneg σ ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    nth_rw 1 [← (A - μ • 1).H]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hmat : (A - μ • (1 : HermitianMat α ℂ)) ^ 2 =
      A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : HermitianMat α ℂ) := by
    apply HermitianMat.ext; ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hmat] at hnn
  have hexp : σ.exp_val (A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : HermitianMat α ℂ)) =
      σ.exp_val (A ^ 2) - μ ^ 2 := by
    change ⟪σ.M, A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : HermitianMat α ℂ)⟫_ℝ = _
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      HermitianMat.inner_one, MState.tr]
    change σ.exp_val (A ^ 2) - (2 * μ) * μ + μ ^ 2 * 1 = _
    ring
  rw [hexp] at hnn
  linarith

/-- Nonnegativity of the `ω`-weighted Hilbert-Schmidt seminorm: `0 ≤ Re Tr(ω Mᴴ M)`. -/
lemma mstate_trace_conjTranspose_mul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (ω : MState α) (M : Matrix α α ℂ) :
    0 ≤ (ω.m * (Mᴴ * M)).trace.re := by
  let H : HermitianMat α ℂ := ⟨Mᴴ * M, by
    change (Mᴴ * M)ᴴ = Mᴴ * M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  have hH : 0 ≤ H := by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  have hnn := MState.exp_val_nonneg ω hH
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hnn
  exact hnn

/-- Weighted Hilbert-Schmidt Cauchy-Schwarz for any finite real linear combination of matrices:
    `Re Tr(ω (∑ c_a X_a)ᴴ (∑ c_a X_a)) ≤ (∑ c_a^2) * ∑ Re Tr(ω X_aᴴ X_a)`. -/
lemma hs_cauchy_schwarz_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (ω : MState α) (S : Finset ι) (c : ι → ℝ) (X : ι → Matrix α α ℂ) :
    (ω.m * ((∑ a ∈ S, (c a : ℂ) • X a)ᴴ * (∑ a ∈ S, (c a : ℂ) • X a))).trace.re ≤
      (∑ a ∈ S, (c a) ^ 2) * ∑ a ∈ S, (ω.m * ((X a)ᴴ * X a)).trace.re := by
  have hnonneg : 0 ≤ ∑ a ∈ S, ∑ b ∈ S,
      (ω.m * (((c b : ℂ) • X a - (c a : ℂ) • X b)ᴴ *
        ((c b : ℂ) • X a - (c a : ℂ) • X b))).trace.re :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mstate_trace_conjTranspose_mul_nonneg ω _
  have hterm : ∀ a b : ι,
      (ω.m * (((c b : ℂ) • X a - (c a : ℂ) • X b)ᴴ *
        ((c b : ℂ) • X a - (c a : ℂ) • X b))).trace.re =
      (c b) ^ 2 * (ω.m * ((X a)ᴴ * X a)).trace.re +
      (c a) ^ 2 * (ω.m * ((X b)ᴴ * X b)).trace.re -
      c b * c a * (ω.m * ((X a)ᴴ * X b)).trace.re -
      c a * c b * (ω.m * ((X b)ᴴ * X a)).trace.re := by
    intro a b
    have hconj : ((c b : ℂ) • X a - (c a : ℂ) • X b)ᴴ =
        (c b : ℂ) • (X a)ᴴ - (c a : ℂ) • (X b)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [hconj]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul]
    ring
  simp_rw [hterm] at hnonneg
  have hexp_lhs :
      (ω.m * ((∑ a ∈ S, (c a : ℂ) • X a)ᴴ * (∑ a ∈ S, (c a : ℂ) • X a))).trace.re =
      ∑ a ∈ S, ∑ b ∈ S, c a * c b * (ω.m * ((X a)ᴴ * X b)).trace.re := by
    rw [Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [mul_comm (c b) (c a)]
  have hsum_ident :
      ∑ a ∈ S, ∑ b ∈ S,
        ((c b) ^ 2 * (ω.m * ((X a)ᴴ * X a)).trace.re +
         (c a) ^ 2 * (ω.m * ((X b)ᴴ * X b)).trace.re -
         c b * c a * (ω.m * ((X a)ᴴ * X b)).trace.re -
         c a * c b * (ω.m * ((X b)ᴴ * X a)).trace.re) =
      2 * ((∑ a ∈ S, (c a) ^ 2) * ∑ a ∈ S, (ω.m * ((X a)ᴴ * X a)).trace.re) -
      2 * (∑ a ∈ S, ∑ b ∈ S, c a * c b * (ω.m * ((X a)ᴴ * X b)).trace.re) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a ∈ S, ∑ b ∈ S, (c b) ^ 2 * (ω.m * ((X a)ᴴ * X a)).trace.re =
        (∑ b ∈ S, (c b) ^ 2) * ∑ a ∈ S, (ω.m * ((X a)ᴴ * X a)).trace.re := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
    have h2 : ∑ a ∈ S, ∑ b ∈ S, (c a) ^ 2 * (ω.m * ((X b)ᴴ * X b)).trace.re =
        (∑ a ∈ S, (c a) ^ 2) * ∑ b ∈ S, (ω.m * ((X b)ᴴ * X b)).trace.re := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ a ∈ S, ∑ b ∈ S, c b * c a * (ω.m * ((X a)ᴴ * X b)).trace.re =
        ∑ a ∈ S, ∑ b ∈ S, c a * c b * (ω.m * ((X a)ᴴ * X b)).trace.re := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h4 : ∑ a ∈ S, ∑ b ∈ S, c a * c b * (ω.m * ((X b)ᴴ * X a)).trace.re =
        ∑ a ∈ S, ∑ b ∈ S, c a * c b * (ω.m * ((X a)ᴴ * X b)).trace.re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, h3, h4]; ring
  rw [hsum_ident] at hnonneg
  linarith

end SpectralHelpers

/-! ## Section 2.1: Perturbation Operators & States (`eq:deletion-rho`, `app_pool_lower.tex` L54–70) -/

section Perturbations

/-- Weighted perturbation operator `R_w = I + ∑_{s : StarDouble n} w s • G_s` on `HalfFilled n`
    (`eq:deletion-rho`). Covers `R_S` (`w_s = u · 1_{s ∈ S}`), `R_{S ∪ {j}}`, and
    the selection challenger `R_{{a}} + 2 u G_j`. -/
def perturbOp (n : ℕ) (w : StarDouble n → ℝ) : HermitianMat (HalfFilled n) ℂ :=
  1 + ∑ s : StarDouble n, w s • starG n s

/-- Weight function for `R_S = I + u ∑_{s ∈ S} G_s`. -/
def setWeight {n : ℕ} (S : Finset (StarDouble n)) (u : ℝ) : StarDouble n → ℝ :=
  fun s => if s ∈ S then u else 0

/-- Weight function adding `t • G_j` to an existing weight `w`. -/
def addWeight {n : ℕ} (w : StarDouble n → ℝ) (j : StarDouble n) (t : ℝ) : StarDouble n → ℝ :=
  fun s => w s + if s = j then t else 0

/-- Weight function for a singleton `R_{{j}} = I + t G_j`. -/
def singleWeight {n : ℕ} (j : StarDouble n) (t : ℝ) : StarDouble n → ℝ :=
  fun s => if s = j then t else 0

lemma perturbOp_isReal (n : ℕ) (w : StarDouble n → ℝ) :
    IsRealMatrix (perturbOp n w).mat := by
  intro x y
  simp only [perturbOp, HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_finset_sum,
    Matrix.add_apply, Matrix.sum_apply, Complex.add_im, Complex.im_sum]
  have h1 : ((1 : Matrix (HalfFilled n) (HalfFilled n) ℂ) x y).im = 0 := by
    by_cases h : x = y <;> simp [Matrix.one_apply, h]
  have h2 : ∑ s : StarDouble n, ((w s • starG n s).mat x y).im = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, starG_isReal s x y, mul_zero, zero_mul, add_zero]
  rw [h1, h2, add_zero]

lemma perturbOp_trace (n : ℕ) (w : StarDouble n → ℝ) :
    (perturbOp n w).trace = (Fintype.card (HalfFilled n) : ℝ) := by
  have hsum_tr : (∑ s : StarDouble n, w s • starG n s).trace = 0 := by
    have htr_sum : ∀ (T : Finset (StarDouble n)),
        (∑ s ∈ T, w s • starG n s).trace = ∑ s ∈ T, w s * (starG n s).trace := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add,
            HermitianMat.trace_smul, ih]
    rw [htr_sum]
    refine Finset.sum_eq_zero fun s _ => by rw [starG_trace_zero s, mul_zero]
  rw [perturbOp, HermitianMat.trace_add, hsum_tr, add_zero]
  simp [HermitianMat.trace_eq_re_trace, Matrix.trace]

lemma perturbOp_bounds (n : ℕ) (w : StarDouble n → ℝ) :
    let W := ∑ s : StarDouble n, |w s|
    (1 - W) • (1 : HermitianMat (HalfFilled n) ℂ) ≤ perturbOp n w ∧
    perturbOp n w ≤ (1 + W) • (1 : HermitianMat (HalfFilled n) ℂ) := by
  intro W
  let Δ : HermitianMat (HalfFilled n) ℂ := ∑ s : StarDouble n, w s • starG n s
  have hΔ_norm : ‖Δ.mat‖ ≤ W := by
    dsimp only [Δ, W]
    rw [HermitianMat.mat_finset_sum]
    calc ‖∑ s : StarDouble n, (w s • starG n s).mat‖
        ≤ ∑ s : StarDouble n, ‖(w s • starG n s).mat‖ := norm_sum_le _ _
      _ ≤ ∑ s : StarDouble n, |w s| := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_left (starG_norm_le_one s) (abs_nonneg (w s))
          simpa using this
  have hbd := hermitian_bounds_of_opNorm_le Δ hΔ_norm
  constructor
  · have h1 : (1 - W) • (1 : HermitianMat (HalfFilled n) ℂ) = 1 + (-W) • 1 := by
      rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    rw [h1, perturbOp]
    exact add_le_add_right hbd.1 1
  · have h2 : (1 + W) • (1 : HermitianMat (HalfFilled n) ℂ) = 1 + W • 1 := by
      rw [add_smul, one_smul]
    rw [h2, perturbOp]
    exact add_le_add_right hbd.2 1

lemma perturbOp_posDef (n : ℕ) (w : StarDouble n → ℝ)
    (hW : ∑ s : StarDouble n, |w s| < 1) :
    (perturbOp n w).mat.PosDef :=
  hermitian_posDef_of_lower_bound (perturbOp n w) (sub_pos.mpr hW) (perturbOp_bounds n w).1

/-- Normalized mixed state `ρ_w = R_w / D` on `HalfFilled n` (`eq:deletion-rho`). -/
def perturbState (n : ℕ) (w : StarDouble n → ℝ)
    (hW : ∑ s : StarDouble n, |w s| < 1) (hD : 0 < Fintype.card (HalfFilled n)) :
    MState (HalfFilled n) where
  M := ((Fintype.card (HalfFilled n) : ℝ)⁻¹) • perturbOp n w
  nonneg := by
    have hD_pos : (0 : ℝ) < Fintype.card (HalfFilled n) := Nat.cast_pos.mpr hD
    have hR_nn : 0 ≤ perturbOp n w :=
      HermitianMat.zero_le_iff.mpr (perturbOp_posDef n w hW).posSemidef
    exact smul_nonneg (inv_nonneg.mpr hD_pos.le) hR_nn
  tr := by
    have hD_pos : (0 : ℝ) < Fintype.card (HalfFilled n) := Nat.cast_pos.mpr hD
    rw [HermitianMat.trace_smul, perturbOp_trace, inv_mul_cancel₀ hD_pos.ne']

lemma perturbState_isReal (n : ℕ) (w : StarDouble n → ℝ)
    (hW : ∑ s : StarDouble n, |w s| < 1) (hD : 0 < Fintype.card (HalfFilled n)) :
    IsRealMatrix (perturbState n w hW hD).m := by
  intro x y
  simp only [perturbState, MState.m, HermitianMat.mat_smul, Matrix.smul_apply,
    Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    perturbOp_isReal n w x y, mul_zero, zero_mul, add_zero]

lemma perturbState_opNorm_le (n : ℕ) (w : StarDouble n → ℝ)
    (hW : ∑ s : StarDouble n, |w s| < 1) (hD : 0 < Fintype.card (HalfFilled n)) :
    ‖(perturbState n w hW hD).m‖ ≤
      (1 + ∑ s : StarDouble n, |w s|) / (Fintype.card (HalfFilled n) : ℝ) := by
  have hD_pos : (0 : ℝ) < Fintype.card (HalfFilled n) := Nat.cast_pos.mpr hD
  set W := ∑ s : StarDouble n, |w s|
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hhi : (perturbState n w hW hD).M ≤ ((1 + W) / (Fintype.card (HalfFilled n) : ℝ)) • 1 := by
    change ((Fintype.card (HalfFilled n) : ℝ)⁻¹) • perturbOp n w ≤ _
    rw [div_eq_inv_mul, mul_smul]
    exact smul_le_smul_of_nonneg_left (perturbOp_bounds n w).2 (inv_nonneg.mpr hD_pos.le)
  have hlo : (-((1 + W) / (Fintype.card (HalfFilled n) : ℝ))) • 1 ≤ (perturbState n w hW hD).M := by
    have hneg : (-((1 + W) / (Fintype.card (HalfFilled n) : ℝ))) •
        (1 : HermitianMat (HalfFilled n) ℂ) ≤ 0 := by
      rw [← sub_nonneg, zero_sub, neg_smul, neg_neg]
      exact smul_nonneg (by positivity) zero_le_one
    exact hneg.trans (perturbState n w hW hD).nonneg
  exact hermitian_opNorm_le_of_bounds (perturbState n w hW hD).M (by positivity) hlo hhi

lemma card_halfFilled_pos (n : ℕ) : 0 < Fintype.card (HalfFilled n) := by
  rw [card_halfFilled]
  exact Nat.choose_pos (Nat.div_le_self n 2)

/-- Every pool gradient observable `[H_Z0, F_g - F_g†]` has operator norm at most `2 * |λ_H|`,
    and the same bound holds for its restriction to `HalfFilled n`. -/
lemma poolGradOp_norm_le {n : ℕ} (hn : 0 < n) (lamH : ℝ) (g : PoolGate n) :
    ‖(poolGradOp n lamH g).mat‖ ≤ 2 * |lamH| ∧
    ‖(sectorRestrictHerm n (poolGradOp n lamH g)).mat‖ ≤ 2 * |lamH| := by
  have hF_norm : ∀ F : Matrix (QubitVec n) (QubitVec n) ℂ,
      (∀ x y, F x y = 0 ∨ ‖F x y‖ = 1) →
      (∀ x y₁ y₂, F x y₁ ≠ 0 → F x y₂ ≠ 0 → y₁ = y₂) →
      (∀ x₁ x₂ y, F x₁ y ≠ 0 → F x₂ y ≠ 0 → x₁ = x₂) →
      (∀ x y, F x y ≠ 0 → ∀ z, F y z = 0) →
      ‖F + Fᴴ‖ ≤ 1 := by
    intro F hent hrow hcol hdisj
    have hsq : (F + Fᴴ)ᴴ * (F + Fᴴ) =
        Matrix.diagonal (fun y : QubitVec n =>
          ((if ∃ x, F x y ≠ 0 then (1 : ℝ) else 0) +
           (if ∃ z, F y z ≠ 0 then (1 : ℝ) else 0) : ℂ)) := by
      have hH : (F + Fᴴ)ᴴ = F + Fᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      rw [hH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      ext x y
      simp only [Matrix.add_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      have hFF : ∑ z, F x z * F z y = 0 := Finset.sum_eq_zero fun z _ => by
        by_cases hxz : F x z = 0
        · simp [hxz]
        · simp [hdisj x z hxz y]
      have hFhFh : ∑ z, star (F z x) * star (F y z) = 0 := Finset.sum_eq_zero fun z _ => by
        by_cases hyz : F y z = 0
        · simp [hyz]
        · have hzx : F z x = 0 := hdisj y z hyz x
          simp [hzx]
      have hFhF : ∑ z, star (F z x) * F z y =
          if x = y then (if ∃ w, F w y ≠ 0 then (1 : ℂ) else 0) else 0 := by
        by_cases hxy : x = y
        · subst hxy; rw [ite_eq_left rfl]
          by_cases hex : ∃ w, F w x ≠ 0
          · rw [ite_eq_left hex]
            rcases hex with ⟨w₀, hw₀⟩
            rw [Finset.sum_eq_single w₀]
            · rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
              rcases hent w₀ x with h0 | h1
              · exact False.elim (hw₀ h0)
              · rw [h1]; norm_num
            · intro w _ hw
              have : F w x = 0 := by
                by_contra hne; exact hw (hcol w w₀ x hne hw₀)
              simp [this]
            · simp
          · rw [ite_eq_right hex]
            push Not at hex
            exact Finset.sum_eq_zero fun w _ => by simp [hex w]
        · rw [ite_eq_right hxy]
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hwx : F w x = 0
          · simp [hwx]
          · by_cases hwy : F w y = 0
            · simp [hwy]
            · exact False.elim (hxy (hrow w x y hwx hwy))
      have hFFh : ∑ z, F x z * star (F y z) =
          if x = y then (if ∃ z, F y z ≠ 0 then (1 : ℂ) else 0) else 0 := by
        by_cases hxy : x = y
        · subst hxy; rw [ite_eq_left rfl]
          by_cases hex : ∃ z, F x z ≠ 0
          · rw [ite_eq_left hex]
            rcases hex with ⟨z₀, hz₀⟩
            rw [Finset.sum_eq_single z₀]
            · rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
              rcases hent x z₀ with h0 | h1
              · exact False.elim (hz₀ h0)
              · rw [h1]; norm_num
            · intro z _ hz
              have : F x z = 0 := by
                by_contra hne; exact hz (hrow x z z₀ hne hz₀)
              simp [this]
            · simp
          · rw [ite_eq_right hex]
            push Not at hex
            exact Finset.sum_eq_zero fun z _ => by simp [hex z]
        · rw [ite_eq_right hxy]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hxz : F x z = 0
          · simp [hxz]
          · by_cases hyz : F y z = 0
            · simp [hyz]
            · exact False.elim (hxy (hcol x y z hxz hyz))
      rw [hFF, hFhFh, hFhF, hFFh]
      by_cases hxy : x = y
      · subst hxy
        by_cases h1 : ∃ w, F w x ≠ 0 <;> by_cases h2 : ∃ z, F x z ≠ 0 <;> simp [h1, h2]
      · simp [hxy]
    have hnorm_sq : ‖F + Fᴴ‖ ^ 2 ≤ 1 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsq, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun y => ?_
      -- Cannot have BOTH `∃ x, F x y ≠ 0` and `∃ z, F y z ≠ 0` by `hdisj`!
      by_cases h1 : ∃ x, F x y ≠ 0
      · rcases h1 with ⟨x, hx⟩
        have h2 : ¬ ∃ z, F y z ≠ 0 := by rintro ⟨z, hz⟩; exact hz (hdisj x y hx z)
        simp [h2, show ∃ x, F x y ≠ 0 from ⟨x, hx⟩]
      · by_cases h2 : ∃ z, F y z ≠ 0
        · simp [h1, h2]
        · simp [h1, h2]
    nlinarith [norm_nonneg (F + Fᴴ)]
  have hfull : ‖(poolGradOp n lamH g).mat‖ ≤ 2 * |lamH| := by
    rw [poolGradOp_eq hn lamH g]
    cases g with
    | single i p hi hp =>
      dsimp only
      split_ifs with hi0
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : ‖poolF n (PoolGate.single i p hi hp) + (poolF n (PoolGate.single i p hi hp))ᴴ‖ ≤ 1 := by
          have hip : i ≠ p := fun h => by have := congrArg Fin.val h; omega
          have happ : ∀ x y : QubitVec n,
              poolF n (PoolGate.single i p hi hp) x y =
                if x p = 1 ∧ y p = 0 ∧ x i = 0 ∧ y i = 1 ∧
                   (∀ m : Fin n, m ≠ i → m ≠ p → x m = y m)
                then ((jwParityReal p x * jwParityReal i (fun m => if m = p then 0 else x m) : ℝ) : ℂ)
                else 0 := by
            intro x y
            change (fermiCre n p * fermiAnn n i) x y = _
            rw [Matrix.mul_apply]
            let u0 : QubitVec n := fun m => if m = p then 0 else x m
            rw [Finset.sum_eq_single u0]
            · rw [fermiCre_apply, fermiAnn_apply]
              have hu0_p : u0 p = 0 := by simp [u0]
              have hu0_i : u0 i = x i := by simp [u0, hip]
              have hu0_rest : ∀ m : Fin n, m ≠ p → x m = u0 m := fun m hm => by simp [u0, hm]
              by_cases hcond : x p = 1 ∧ y p = 0 ∧ x i = 0 ∧ y i = 1 ∧
                  (∀ m : Fin n, m ≠ i → m ≠ p → x m = y m)
              · rcases hcond with ⟨hxp, hyp, hxi, hyi, hrest⟩
                have hc1 : x p = 1 ∧ u0 p = 0 ∧ ∀ m, m ≠ p → x m = u0 m := ⟨hxp, hu0_p, hu0_rest⟩
                have hc2 : u0 i = 0 ∧ y i = 1 ∧ ∀ m, m ≠ i → u0 m = y m := by
                  refine ⟨by rw [hu0_i]; exact hxi, hyi, fun m hmi => ?_⟩
                  by_cases hmp : m = p
                  · subst hmp; rw [hu0_p, hyp]
                  · simp [u0, hmp, hrest m hmi hmp]
                rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hxp, hyp, hxi, hyi, hrest⟩]
                push_cast; rfl
              · rw [ite_eq_right hcond]
                by_cases hc1 : x p = 1 ∧ u0 p = 0 ∧ ∀ m, m ≠ p → x m = u0 m
                · by_cases hc2 : u0 i = 0 ∧ y i = 1 ∧ ∀ m, m ≠ i → u0 m = y m
                  · exfalso; apply hcond
                    refine ⟨hc1.1, ?_, ?_, hc2.2.1, fun m hmi hmp => ?_⟩
                    · have := hc2.2.2 p hip.symm; rw [hu0_p] at this; exact this.symm
                    · rw [← hu0_i]; exact hc2.1
                    · rw [hc1.2.2 m hmp, hc2.2.2 m hmi]
                  · rw [ite_eq_right hc2, mul_zero]
                · rw [ite_eq_right hc1, zero_mul]
            · intro u _ hu
              rw [fermiCre_apply]
              have hnot : ¬ (x p = 1 ∧ u p = 0 ∧ ∀ m, m ≠ p → x m = u m) := by
                rintro ⟨_, hup, hrest⟩
                apply hu; funext m
                by_cases hm : m = p
                · subst hm; simp [u0, hup]
                · simp [u0, hm, (hrest m hm).symm]
              rw [ite_eq_right hnot, zero_mul]
            · simp
          refine hF_norm _ ?_ ?_ ?_ ?_
          · intro x y; rw [happ x y]; split_ifs
            · right; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have h1 : |jwParityReal p x| = 1 := by
                have := jwParityReal_sq p x; nlinarith [sq_abs (jwParityReal p x), abs_nonneg (jwParityReal p x)]
              have h2 : |jwParityReal i (fun m => if m = p then 0 else x m)| = 1 := by
                have := jwParityReal_sq i (fun m => if m = p then 0 else x m)
                nlinarith [sq_abs (jwParityReal i (fun m => if m = p then 0 else x m)),
                  abs_nonneg (jwParityReal i (fun m => if m = p then 0 else x m))]
              rw [h1, h2, mul_one]
            · left; rfl
          · intro x y₁ y₂ h1 h2; rw [happ] at h1 h2
            split_ifs at h1 with c1; swap; · exact False.elim (h1 rfl)
            split_ifs at h2 with c2; swap; · exact False.elim (h2 rfl)
            funext m
            by_cases hmp : m = p
            · subst hmp; rw [c1.2.1, c2.2.1]
            · by_cases hmi : m = i
              · subst hmi; rw [c1.2.2.2.1, c2.2.2.2.1]
              · rw [← c1.2.2.2.2 m hmi hmp, c2.2.2.2.2 m hmi hmp]
          · intro x₁ x₂ y h1 h2; rw [happ] at h1 h2
            split_ifs at h1 with c1; swap; · exact False.elim (h1 rfl)
            split_ifs at h2 with c2; swap; · exact False.elim (h2 rfl)
            funext m
            by_cases hmp : m = p
            · subst hmp; rw [c1.1, c2.1]
            · by_cases hmi : m = i
              · subst hmi; rw [c1.2.2.1, c2.2.2.1]
              · rw [c1.2.2.2.2 m hmi hmp, ← c2.2.2.2.2 m hmi hmp]
          · intro x y hxy z; rw [happ] at hxy ⊢
            split_ifs at hxy with c1; swap; · exact False.elim (hxy rfl)
            split_ifs with c2
            · exfalso; rw [c1.2.1] at c2; exact absurd c2.1 (by decide)
            · rfl
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |lamH|)
        simpa using this
      · simp
    | double i j p q hij hj hp hpq =>
      dsimp only
      split_ifs with hi0
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        let s : StarDouble n := ⟨j, p, q, by omega, hj, hp, hpq⟩
        have hg_eq : PoolGate.double i j p q hij hj hp hpq = s.toPoolGate := by
          unfold StarDouble.toPoolGate; congr 1; exact Fin.ext hi0
        rw [hg_eq]
        have h1 : ‖poolF n s.toPoolGate + (poolF n s.toPoolGate)ᴴ‖ ≤ 1 := by
          refine hF_norm _ ?_ ?_ ?_ ?_
          · intro x y; rw [poolF_starDouble_apply]; split_ifs
            · right; rw [Complex.norm_real, Real.norm_eq_abs]
              have := doubleEdgeSign_sq s x
              nlinarith [sq_abs (doubleEdgeSign s x), abs_nonneg (doubleEdgeSign s x)]
            · left; rfl
          · intro x y₁ y₂ h1 h2; rw [poolF_starDouble_apply] at h1 h2
            split_ifs at h1 with c1; swap; · exact False.elim (h1 rfl)
            split_ifs at h2 with c2; swap; · exact False.elim (h2 rfl)
            rw [c1.2, c2.2]
          · intro x₁ x₂ y h1 h2; rw [poolF_starDouble_apply] at h1 h2
            split_ifs at h1 with c1; swap; · exact False.elim (h1 rfl)
            split_ifs at h2 with c2; swap; · exact False.elim (h2 rfl)
            calc x₁ = flip4 s (flip4 s x₁) := (flip4_invol s x₁).symm
              _ = flip4 s y := by rw [c1.2]
              _ = flip4 s (flip4 s x₂) := by rw [c2.2]
              _ = x₂ := flip4_invol s x₂
          · intro x y hxy z; rw [poolF_starDouble_apply] at hxy ⊢
            split_ifs at hxy with c1; swap; · exact False.elim (hxy rfl)
            split_ifs with c2
            · exfalso
              have hsrc : isEdgeSrc s y := c1.2 ▸ (isEdgeSrc_flip4 s x).mpr c1.1
              have h0 : y ⟨0, s.zero_lt⟩ = 1 := hsrc.1
              have h0' : y ⟨0, s.zero_lt⟩ = 0 := c2.1.1
              rw [h0] at h0'; exact absurd h0' (by decide)
            · rfl
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |lamH|)
        simpa using this
      · simp
  refine ⟨hfull, ?_⟩
  -- Compression `Vᴴ A V` by isometry `V = sectorEmbed n` has `‖Vᴴ A V‖ ≤ ‖A‖`!
  have hV_norm : ‖sectorEmbed n‖ ≤ 1 := by
    have hsq : ‖sectorEmbed n‖ ^ 2 = ‖(sectorEmbed n)ᴴ * sectorEmbed n‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    rw [sectorEmbed_isometry] at hsq
    have hle : ‖sectorEmbed n‖ ^ 2 ≤ 1 := hsq.le.trans matrix_one_l2_opNorm_le_one
    nlinarith [norm_nonneg (sectorEmbed n)]
  have hVH_norm : ‖(sectorEmbed n)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hV_norm
  have hmat : (sectorRestrictHerm n (poolGradOp n lamH g)).mat =
      (sectorEmbed n)ᴴ * (poolGradOp n lamH g).mat * sectorEmbed n := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single y.val]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x.val]
      · change (poolGradOp n lamH g).mat x.1 y.1 = _
        simp [sectorEmbed, Matrix.conjTranspose_apply]
      · intro j _ hj; simp [sectorEmbed, Matrix.conjTranspose_apply, hj]
      · simp
    · intro z _ hz; simp [sectorEmbed, hz]
    · simp
  rw [hmat]
  calc ‖(sectorEmbed n)ᴴ * (poolGradOp n lamH g).mat * sectorEmbed n‖
      ≤ ‖(sectorEmbed n)ᴴ * (poolGradOp n lamH g).mat‖ * ‖sectorEmbed n‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(sectorEmbed n)ᴴ‖ * ‖(poolGradOp n lamH g).mat‖) * ‖sectorEmbed n‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * (2 * |lamH|)) * 1 :=
        mul_le_mul (mul_le_mul hVH_norm hfull (norm_nonneg _) zero_le_one) hV_norm
          (norm_nonneg _) (by positivity)
    _ = 2 * |lamH| := by ring

/-- Exact pool derivative of `perturbState n w` on every mode-0 double `s : StarDouble n`:
    `poolDeriv = 2 λ_H α w_s` where `α = 2 C(n-4, n/2-2) / D` (`app_pool_lower.tex` L59). -/
theorem perturbState_poolDeriv_starDouble {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (lamH : ℝ) (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (s : StarDouble n) :
    poolDeriv n lamH s.toPoolGate (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n))) =
      2 * lamH * ((2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Fintype.card (HalfFilled n) : ℝ)) * w s := by
  have hD_pos : (0 : ℝ) < Fintype.card (HalfFilled n) := Nat.cast_pos.mpr (card_halfFilled_pos n)
  unfold poolDeriv
  rw [exp_val_embedHalfFilledState]
  have hres : sectorRestrictHerm n (poolGradOp n lamH s.toPoolGate) = (2 * lamH) • starG n s := by
    ext x y
    change (poolGradOp n lamH s.toPoolGate).mat x.1 y.1 = _
    rw [poolGradOp_eq (by omega) lamH s.toPoolGate]
    unfold StarDouble.toPoolGate
    simp only [↓reduceIte, HermitianMat.mat_smul, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
    rfl
  rw [hres]
  change ((perturbState n w hW (card_halfFilled_pos n)).m * ((2 * lamH) • starG n s).mat).trace.re = _
  simp only [perturbState, MState.m, perturbOp, HermitianMat.mat_smul, HermitianMat.mat_add,
    HermitianMat.mat_one, HermitianMat.mat_finset_sum]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum,
    Complex.add_re, Complex.re_sum]
  have htr0 : (starG n s).mat.trace.re = 0 := starG_trace_zero s
  have htr_sum : ∑ t : StarDouble n, (w t • (starG n t).mat * (starG n s).mat).trace.re =
      w s * (2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) := by
    rw [Finset.sum_eq_single s]
    · rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, starG_trace_mul heven hn s s, ite_eq_left rfl]
    · intro t _ hts
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, starG_trace_mul heven hn t s, ite_eq_right hts, mul_zero]
    · simp
  rw [htr0, htr_sum, zero_add]
  ring

/-- Every pool gate NOT in `StarDouble n` has ZERO derivative on `perturbState n w`
    (`app_pool_lower.tex` L37–38, L60). -/
theorem perturbState_poolDeriv_other {n : ℕ} (hn : 4 ≤ n)
    (lamH : ℝ) (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (g : PoolGate n) (hnot : ∀ s : StarDouble n, g ≠ s.toPoolGate) :
    poolDeriv n lamH g (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n))) = 0 := by
  unfold poolDeriv
  rw [exp_val_embedHalfFilledState]
  cases g with
  | single i p hi hp =>
    by_cases hi0 : i.val = 0
    · obtain ⟨iv, hiv⟩ := i
      simp only at hi0
      subst hi0
      change ((perturbState n w hW (card_halfFilled_pos n)).m *
          (sectorRestrictHerm n (poolGradOp n lamH (PoolGate.single ⟨0, hiv⟩ p hi hp))).mat).trace.re = 0
      have hres : (sectorRestrictHerm n (poolGradOp n lamH (PoolGate.single ⟨0, hiv⟩ p hi hp))).mat =
          ((2 * lamH : ℝ) : ℂ) •
            sectorRestrict n (poolF n (PoolGate.single ⟨0, hiv⟩ p hi hp) +
              (poolF n (PoolGate.single ⟨0, hiv⟩ p hi hp))ᴴ) := by
        ext x y
        change (poolGradOp n lamH _).mat x.1 y.1 = _
        rw [poolGradOp_eq (by omega)]
        simp [sectorRestrict, Matrix.smul_apply]
      rw [hres]
      simp only [perturbState, MState.m, perturbOp, HermitianMat.mat_smul, HermitianMat.mat_add,
        HermitianMat.mat_one, HermitianMat.mat_finset_sum]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [Matrix.add_mul, Matrix.one_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum,
        Complex.add_re, Complex.re_sum]
      have hdiag0 : (sectorRestrict n (poolF n (PoolGate.single ⟨0, hiv⟩ p hi hp) +
          (poolF n (PoolGate.single ⟨0, by omega⟩ p hi hp))ᴴ)).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, sectorRestrict, Matrix.add_apply,
          Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hF0 : poolF n (PoolGate.single ⟨0, by omega⟩ p hi hp) x.1 x.1 = 0 := by
          change (fermiCre n p * fermiAnn n ⟨0, by omega⟩) x.1 x.1 = 0
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [fermiCre_apply, fermiAnn_apply]
          split_ifs with h1 h2
          · exfalso
            have h0ne : (⟨0, by omega⟩ : Fin n) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have := h1.2.2 ⟨0, by omega⟩ h0ne
            rw [h2.1, h2.2.1] at this; exact absurd this (by decide)
          · ring
          · ring
          · ring
        rw [hF0, star_zero, add_zero]
      have hsum0 : ∑ s : StarDouble n,
          (w s • (starG n s).mat * sectorRestrict n (poolF n (PoolGate.single ⟨0, by omega⟩ p hi hp) +
            (poolF n (PoolGate.single ⟨0, by omega⟩ p hi hp))ᴴ)).trace.re = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
          Complex.re_ofReal_mul, Matrix.trace_mul_comm]
        have horth := starG_orth_single s p hp
        rw [horth, Complex.zero_re, mul_zero]
      rw [hdiag0, Complex.zero_re, hsum0, add_zero, mul_zero, mul_zero]
    · have hzero : (sectorRestrictHerm n (poolGradOp n lamH (PoolGate.single i p hi hp))).mat = 0 := by
        ext x y
        change (poolGradOp n lamH _).mat x.1 y.1 = 0
        rw [poolGradOp_eq (by omega)]
        simp [hi0]
      change ((perturbState n w hW (card_halfFilled_pos n)).m * _).trace.re = 0
      rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  | double i j p q hij hj hp hpq =>
    have hi0 : i.val ≠ 0 := by
      intro h0
      let s : StarDouble n := ⟨j, p, q, by omega, hj, hp, hpq⟩
      apply hnot s
      unfold StarDouble.toPoolGate
      congr 1; exact Fin.ext h0
    have hzero : (sectorRestrictHerm n (poolGradOp n lamH (PoolGate.double i j p q hij hj hp hpq))).mat = 0 := by
      ext x y
      change (poolGradOp n lamH _).mat x.1 y.1 = 0
      rw [poolGradOp_eq (by omega)]
      simp [hi0]
    change ((perturbState n w hW (card_halfFilled_pos n)).m * _).trace.re = 0
    rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Active derivative lower bound (`app_pool_lower.tex` L59): when `0 ≤ w s` and `u ≤ w s`,
    with `lamH > 0`, `ε > 0`, `L = lamH / ε`, and `u ≥ 24 / L`, the derivative is `> 6 ε`! -/
lemma perturbState_poolDeriv_active_gt {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {lamH ε u : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hu : 24 / (lamH / ε) ≤ u)
    (w : StarDouble n → ℝ) (hW : ∑ s : StarDouble n, |w s| < 1)
    (s : StarDouble n) (hws : u ≤ w s) :
    6 * ε < poolDeriv n lamH s.toPoolGate
      (embedHalfFilledState (perturbState n w hW (card_halfFilled_pos n))) := by
  rw [perturbState_poolDeriv_starDouble heven hn lamH w hW s, card_halfFilled]
  have hα : (1 / 8 : ℝ) < (2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ) := by
    have h := (half_filling_overlap_gt_eighth heven hn).2
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hws_pos : 0 < w s := lt_of_lt_of_le hu_pos hws
  have h1 : 2 * lamH * (1 / 8 : ℝ) * u <
      2 * lamH * ((2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ)) * w s := by
    have ha : 2 * lamH * (1 / 8 : ℝ) <
        2 * lamH * ((2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ)) :=
      mul_lt_mul_of_pos_left hα (by positivity)
    calc 2 * lamH * (1 / 8 : ℝ) * u
        < 2 * lamH * ((2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ)) * u :=
          mul_lt_mul_of_pos_right ha hu_pos
      _ ≤ 2 * lamH * ((2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ)) * w s :=
          mul_le_mul_of_nonneg_left hws (by positivity)
  have h2 : 6 * ε ≤ 2 * lamH * (1 / 8 : ℝ) * u := by
    have hu' : 24 * ε ≤ lamH * u := by
      have hL : 0 < lamH / ε := div_pos hlam hε
      have := (div_le_iff₀ hL).mp hu
      have heq : u * (lamH / ε) = (lamH * u) / ε := by ring
      rw [heq, le_div_iff₀ hε] at this
      linarith
    linarith
  linarith

end Perturbations

/-! ## Section 2.2: Reusable Moment-to-Symmetric Transfer & Real-Eigenbasis Transfer -/

section RealSymTransfer

/-- `m`-copy moment density matrix `V_m = E_{ω ~ μ}[(|ψ_ω⟩⟨ψ_ω|)^{⊗ m}]` of any finite
    pure-state ensemble. -/
def ensembleMoment {d Ω : Type*} [Fintype d] [DecidableEq d] [Fintype Ω]
    (m : ℕ) (μ : ProbDistribution Ω) (ψ : Ω → Ket d) : MState (Fin m → d) where
  M := ∑ ω : Ω, (μ ω : ℝ) • (MState.pure (ψ ω) ⊗ᴹ^ m).M
  nonneg := Finset.sum_nonneg fun ω _ =>
    smul_nonneg (prob_nonneg μ ω) (MState.pure (ψ ω) ⊗ᴹ^ m).nonneg
  tr := by
    classical
    have hsum : (∑ ω : Ω, (μ ω : ℝ) • (MState.pure (ψ ω) ⊗ᴹ^ m).M).trace =
        ∑ ω : Ω, (μ ω : ℝ) * ((MState.pure (ψ ω) ⊗ᴹ^ m).M).trace := by
      have aux : ∀ (T : Finset Ω), (∑ ω ∈ T, (μ ω : ℝ) • (MState.pure (ψ ω) ⊗ᴹ^ m).M).trace =
          ∑ ω ∈ T, (μ ω : ℝ) * ((MState.pure (ψ ω) ⊗ᴹ^ m).M).trace := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add,
              HermitianMat.trace_smul, ih]
      exact aux Finset.univ
    rw [hsum]
    simp_rw [MState.tr, mul_one]
    exact μ.normalized

/-- Averaged transcript distribution of an adaptive batch protocol `P` run on a random pure state
    `|ψ_ω⟩` (`ω ~ μ`). -/
def ensembleTranscriptLaw {d Out Ω : Type} [Fintype d] [DecidableEq d] [Fintype Ω] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (μ : ProbDistribution Ω) (ψ : Ω → Ket d) :
    ProbDistribution (AdaptiveBatchProtocol.Transcript P) :=
  ProbDistribution.mk'
    (fun τ => probExpect μ (fun ω =>
      (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ)))
    (fun τ => probExpect_nonneg _ fun ω => prob_nonneg _ τ)
    (by
      simp only [probExpect]
      rw [Finset.sum_comm]
      have hinner : ∀ ω : Ω,
          ∑ τ : AdaptiveBatchProtocol.Transcript P,
            (μ ω : ℝ) * (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) = (μ ω : ℝ) := by
        intro ω
        rw [← Finset.mul_sum,
          (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))).normalized, mul_one]
      simp_rw [hinner]
      exact μ.normalized)

lemma ensembleMoment_m_eq {d Ω : Type*} [Fintype d] [DecidableEq d] [Fintype Ω]
    (m : ℕ) (μ : ProbDistribution Ω) (ψ : Ω → Ket d) :
    (ensembleMoment m μ ψ).m =
      ∑ ω : Ω, ((μ ω : ℝ) : ℂ) • (MState.pure (ψ ω) ⊗ᴹ^ m).m := by
  simp only [ensembleMoment, MState.m, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
  rfl

lemma ensembleMoment_apply {d Ω : Type*} [Fintype d] [DecidableEq d] [Fintype Ω]
    (m : ℕ) (μ : ProbDistribution Ω) (ψ : Ω → Ket d) (row col : Fin m → d) :
    (ensembleMoment m μ ψ).m row col =
      ∑ ω : Ω, ((μ ω : ℝ) : ℂ) * ∏ a : Fin m, (ψ ω).vec (row a) * star ((ψ ω).vec (col a)) := by
  rw [ensembleMoment_m_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1

/-- **Shared Moment-to-Symmetric TV Transfer** (used by BOTH `lem_sym_transfer_real` in App. K.5
    and `pool_short_prep_circuits` in App. K.6!):
    For ANY finite pure-state ensemble `(μ, ψ)` and ANY adaptive protocol `P` consuming at most
    `m` copies on every transcript,
    `tvDist (ensembleTranscriptLaw P μ ψ) (transcriptLaw P (symSupply ρ)) ≤ (1/2) (‖V_m - W_m(ρ)‖_1 + (Z_m(ρ) - 1))`. -/
theorem sym_transfer_of_moment_traceNorm {d Out Ω : Type} [Fintype d] [DecidableEq d] [Fintype Ω]
    {B m : ℕ} (ρ : MState d) (μ : ProbDistribution Ω) (ψ : Ω → Ket d)
    (P : AdaptiveBatchProtocol d Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m) :
    tvDist (ensembleTranscriptLaw P μ ψ)
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)) ≤
      (1 / 2 : ℝ) * (((ensembleMoment m μ ψ).m - (symWeight m ρ).mat).traceNorm +
        (symPartition m ρ - 1)) := by
  let E := transcriptEffect P m hle
  have hE_nn : ∀ τ, 0 ≤ E τ := transcriptEffect_nonneg P m hle
  have hE_sum : ∑ τ : AdaptiveBatchProtocol.Transcript P, E τ = 1 :=
    transcriptEffect_sum_eq_one P m hle
  have hpure_eq : ∀ τ : AdaptiveBatchProtocol.Transcript P,
      (ensembleTranscriptLaw P μ ψ τ : ℝ) = ⟪(ensembleMoment m μ ψ).M, E τ⟫_ℝ := by
    intro τ
    change probExpect μ (fun ω =>
      (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ)) = _
    simp_rw [transcriptEffect_prob_iid P m hle _ τ]
    dsimp only [probExpect, ensembleMoment, E]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [real_inner_smul_left]
  have hpt : ∀ τ : AdaptiveBatchProtocol.Transcript P,
      |(ensembleTranscriptLaw P μ ψ τ : ℝ) -
        (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)| ≤
      |⟪(ensembleMoment m μ ψ).M - symWeight m ρ, E τ⟫_ℝ| +
      (⟪symWeight m ρ, E τ⟫_ℝ - (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)) := by
    intro τ
    have hdom := sym_domination P m hle ρ τ
    rw [hpure_eq τ, inner_sub_left]
    have htri := abs_sub_le (⟪(ensembleMoment m μ ψ).M, E τ⟫_ℝ) (⟪symWeight m ρ, E τ⟫_ℝ)
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hdom)] at htri
    exact htri
  unfold tvDist
  calc (1 / 2 : ℝ) * ∑ τ : AdaptiveBatchProtocol.Transcript P,
          |(ensembleTranscriptLaw P μ ψ τ : ℝ) -
            (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ τ : AdaptiveBatchProtocol.Transcript P,
          (|⟪(ensembleMoment m μ ψ).M - symWeight m ρ, E τ⟫_ℝ| +
            (⟪symWeight m ρ, E τ⟫_ℝ -
              (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hpt τ) (by norm_num)
    _ = (1 / 2 : ℝ) *
          ((∑ τ : AdaptiveBatchProtocol.Transcript P,
              |⟪(ensembleMoment m μ ψ).M - symWeight m ρ, E τ⟫_ℝ|) +
            (symPartition m ρ - 1)) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← inner_sum, hE_sum,
          HermitianMat.inner_one,
          (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)).normalized]
        rfl
    _ ≤ (1 / 2 : ℝ) *
          (((ensembleMoment m μ ψ).m - (symWeight m ρ).mat).traceNorm +
            (symPartition m ρ - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (povm_sum_abs_inner_le_traceNorm ((ensembleMoment m μ ψ).M - symWeight m ρ) E hE_nn hE_sum) le_rfl

/-- Real part matrix of a real Hermitian state `ρ`. -/
def realPartMat {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : Matrix d d ℝ :=
  fun x y => (ρ.m x y).re

lemma realPartMat_isHermitian {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (realPartMat ρ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, realPartMat]
  have h := congrFun₂ ρ.Hermitian.eq x y
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
  have hre := congrArg Complex.re h
  simpa using hre

/-- Real orthogonal eigenvector unitary lifted to `ℂ` for a real mixed state `ρ`. -/
def realEigenUnitary {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    Matrix.unitaryGroup d ℂ :=
  let Q : Matrix.unitaryGroup d ℝ := (realPartMat_isHermitian ρ).eigenvectorUnitary
  ⟨Q.val.map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hQ : Q.val * Q.valᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp Q.2
      rwa [Matrix.star_eq_conjTranspose] at h
    ext x y
    rw [Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hxy := congrFun₂ hQ x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] at hxy
    rw [hxy]
    by_cases h : x = y <;> simp [Matrix.one_apply, h]⟩

/-- Real eigenvalues of a real mixed state `ρ`. -/
def realEigenvalues {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : d → ℝ :=
  (realPartMat_isHermitian ρ).eigenvalues

lemma realEigenUnitary_isReal {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    IsRealMatrix (realEigenUnitary ρ).val := by
  intro x y
  exact Complex.ofReal_im _

lemma real_spectral_eq {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) :
    ρ.m = (realEigenUnitary ρ).val *
      Matrix.diagonal (fun i => (realEigenvalues ρ i : ℂ)) * (realEigenUnitary ρ).valᴴ := by
  have hR : (realPartMat ρ).IsHermitian := realPartMat_isHermitian ρ
  have hspR : realPartMat ρ =
      hR.eigenvectorUnitary.val * Matrix.diagonal hR.eigenvalues * hR.eigenvectorUnitary.valᴴ := by
    have h := hR.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using h
  ext x y
  have hre : ρ.m x y = ((realPartMat ρ x y : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hreal x y]
  rw [hre, hspR]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial,
    realEigenUnitary, realEigenvalues, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma realEigenvalues_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) (i : d) :
    0 ≤ realEigenvalues ρ i := by
  let U := realEigenUnitary ρ
  have hU : U.valᴴ * U.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hdiag : (U.valᴴ * ρ.m * U.val) i i = (realEigenvalues ρ i : ℂ) := by
    rw [real_spectral_eq ρ hreal]
    let D : Matrix d d ℂ := Matrix.diagonal (fun j => (realEigenvalues ρ j : ℂ))
    have hsimp : U.valᴴ * (U.val * D * U.valᴴ) * U.val = D := by
      calc U.valᴴ * (U.val * D * U.valᴴ) * U.val
          = (U.valᴴ * U.val) * D * (U.valᴴ * U.val) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    change (U.valᴴ * (U.val * D * U.valᴴ) * U.val) i i = _
    rw [hsimp]
    dsimp only [D]
    rw [Matrix.diagonal_apply_eq]
  have hpsd : (U.valᴴ * ρ.m * U.val).PosSemidef := by
    have h := ρ.psd.mul_mul_conjTranspose_same U.valᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  have hnn := hpsd.diag_nonneg (i := i)
  rw [hdiag] at hnn
  exact (Complex.le_def.mp hnn).1

lemma realEigenvalues_sum_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) :
    ∑ i : d, realEigenvalues ρ i = 1 := by
  let U := realEigenUnitary ρ
  have hU' : U.valᴴ * U.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have htr : ρ.m.trace = ∑ i : d, (realEigenvalues ρ i : ℂ) := by
    rw [real_spectral_eq ρ hreal]
    let D : Matrix d d ℂ := Matrix.diagonal (fun i => (realEigenvalues ρ i : ℂ))
    change (U.val * D * U.valᴴ).trace = _
    calc (U.val * D * U.valᴴ).trace
        = (U.valᴴ * (U.val * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((U.valᴴ * U.val) * D).trace := by rw [Matrix.mul_assoc]
      _ = D.trace := by rw [hU', Matrix.one_mul]
      _ = ∑ i : d, (realEigenvalues ρ i : ℂ) := Matrix.trace_diagonal _
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  have h1 : ρ.m.trace.re = 1 := ρ.tr
  linarith

lemma realEigenvalues_le_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) (i : d) :
    realEigenvalues ρ i ≤ ‖ρ.m‖ := by
  let U := realEigenUnitary ρ
  have hU : U.valᴴ * U.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  let D : Matrix d d ℂ := Matrix.diagonal (fun j => (realEigenvalues ρ j : ℂ))
  have hD : D = U.valᴴ * ρ.m * U.val := by
    rw [real_spectral_eq ρ hreal]
    calc D = (U.valᴴ * U.val) * D * (U.valᴴ * U.val) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = U.valᴴ * (U.val * D * U.valᴴ) * U.val := by simp only [Matrix.mul_assoc]
  have hD_le : ‖D‖ ≤ ‖ρ.m‖ := by
    rw [hD]
    have hUn : ‖U.val‖ ≤ 1 := unitary_l2_opNorm_le_one U
    have hUHn : ‖U.valᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
    calc ‖U.valᴴ * ρ.m * U.val‖
        ≤ ‖U.valᴴ * ρ.m‖ * ‖U.val‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U.valᴴ‖ * ‖ρ.m‖) * ‖U.val‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖ρ.m‖) * 1 :=
          mul_le_mul (mul_le_mul hUHn le_rfl (norm_nonneg _) zero_le_one) hUn (norm_nonneg _) (by positivity)
      _ = ‖ρ.m‖ := by ring
  have hnn : 0 ≤ realEigenvalues ρ i := realEigenvalues_nonneg ρ hreal i
  have hi_le : ‖(realEigenvalues ρ i : ℂ)‖ ≤ ‖D‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact norm_le_pi_norm (fun j => (realEigenvalues ρ j : ℂ)) i
  have hnorm_eq : ‖(realEigenvalues ρ i : ℂ)‖ = realEigenvalues ρ i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

/-- Real-eigenbasis random-phase pure state `|ψ_s⟩ = ∑_i s_i √p_i |u_i⟩` where `{|u_i⟩}` is a
    real orthonormal eigenbasis of `ρ` (`app_pool_lower.tex` L73). Always satisfies `IsRealKet`! -/
def realRandPhaseKet {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) (s : d → Bool) : Ket d where
  vec := (realEigenUnitary ρ).val.mulVec
    (fun i => ((boolSign (s i) * Real.sqrt (realEigenvalues ρ i) : ℝ) : ℂ))
  normalized' := by
    let U := realEigenUnitary ρ
    let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (realEigenvalues ρ i) : ℝ) : ℂ)
    have hU : U.valᴴ * U.val = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hnorm : ∑ i : d, ‖(U.val.mulVec v) i‖ ^ 2 = ∑ i : d, ‖v i‖ ^ 2 := by
      have hinner : ∀ w : d → ℂ, (∑ i : d, ‖w i‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := by
        intro w
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hinner (U.val.mulVec v), hinner v]
      congr 1
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    rw [hnorm]
    have hv : ∀ i : d, ‖v i‖ ^ 2 = realEigenvalues ρ i := fun i => by
      dsimp only [v]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, boolSign_sq, one_mul,
        Real.sq_sqrt (realEigenvalues_nonneg ρ hreal i)]
    simp_rw [hv]
    exact realEigenvalues_sum_eq_one ρ hreal

lemma realRandPhaseKet_isReal {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) (s : d → Bool) :
    IsRealKet (realRandPhaseKet ρ hreal s) := by
  intro x
  change ((realEigenUnitary ρ).val.mulVec
    (fun i => ((boolSign (s i) * Real.sqrt (realEigenvalues ρ i) : ℝ) : ℂ)) x).im = 0
  simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.mul_im, realEigenUnitary_isReal ρ x i, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- Mean and variance of `⟨ψ_s | A | ψ_s⟩` for `realRandPhaseKet` (`lem:sym-transfer` real part). -/
private lemma realRandPhaseKet_exp_val_mean_var {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (hreal : IsRealMatrix ρ.m) (A : HermitianMat d ℂ) (hA : ‖A.mat‖ ≤ 1) :
    probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A) = ρ.exp_val A ∧
    probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2) ≤
      2 * ‖ρ.m‖ := by
  set h := ‖ρ.m‖
  let U := realEigenUnitary ρ
  let ev := realEigenvalues ρ
  have hev_nn : ∀ i, 0 ≤ ev i := realEigenvalues_nonneg ρ hreal
  have hev_le : ∀ i, ev i ≤ h := realEigenvalues_le_opNorm ρ hreal
  have hev_sum : ∑ i : d, ev i = 1 := realEigenvalues_sum_eq_one ρ hreal
  have hspec : ρ.m = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ :=
    real_spectral_eq ρ hreal
  let Bmat := U.valᴴ * A.mat * U.val
  have hB_H : Bmat.IsHermitian := by
    change Bmatᴴ = Bmat
    dsimp only [Bmat]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      A.H.eq, Matrix.mul_assoc]
  have hexp_s : ∀ s : d → Bool,
      (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A =
        ∑ i : d, ∑ j : d, boolSign (s i) * boolSign (s j) *
          Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re := by
    intro s
    let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (ev i) : ℝ) : ℂ)
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    have hpure_mat : (MState.pure (realRandPhaseKet ρ hreal s)).m =
        Matrix.of (fun a b => (U.val.mulVec v) a * star ((U.val.mulVec v) b)) := by
      ext a b; rfl
    have htr : ((MState.pure (realRandPhaseKet ρ hreal s)).m * A.mat).trace =
        star v ⬝ᵥ Bmat.mulVec v := by
      rw [hpure_mat]
      set w := U.val.mulVec v
      have h1 : (Matrix.of (fun a b => w a * star (w b)) * A.mat).trace =
          star w ⬝ᵥ A.mat.mulVec w := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
          Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      dsimp only [w, Bmat]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    change ((MState.pure (realRandPhaseKet ρ hreal s)).m * A.mat).trace.re = _
    rw [htr]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]
    rw [RCLike.star_def, Complex.conj_ofReal]
    have hprod : ((boolSign (s i) * Real.sqrt (ev i) : ℝ) : ℂ) *
        (Bmat i j * ((boolSign (s j) * Real.sqrt (ev j) : ℝ) : ℂ)) =
        ((boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) : ℝ) : ℂ) * Bmat i j := by
      push_cast; ring
    rw [hprod, Complex.re_ofReal_mul]
  have hρ_exp : ρ.exp_val A = ∑ i : d, ev i * (Bmat i i).re := by
    change (ρ.m * A.mat).trace.re = _
    have htr : (ρ.m * A.mat).trace = (Matrix.diagonal (fun i => (ev i : ℂ)) * Bmat).trace := by
      rw [hspec]
      calc (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ * A.mat).trace
          = (Matrix.diagonal (fun i => (ev i : ℂ)) * (U.valᴴ * A.mat * U.val)).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = _ := rfl
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hmean : probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A) = ρ.exp_val A := by
    simp_rw [hexp_s]
    have hstep : ∀ i : d,
        ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
          (∑ j : d, boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re) =
        ev i * (Bmat i i).re := by
      intro i
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have h1 : ∀ s : d → Bool,
            (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
              (boolSign (s i) * boolSign (s i) * Real.sqrt (ev i) * Real.sqrt (ev i) * (Bmat i i).re) =
            (ProbDistribution.uniform (α := d → Bool) s : ℝ) * (ev i * (Bmat i i).re) := fun s => by
          have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_nn i)
          have hb1 : boolSign (s i) * boolSign (s i) = 1 := boolSign_mul_self (s i)
          congr 1
          rw [hb1, one_mul, hsq]
        simp_rw [h1, ← Finset.sum_mul, (ProbDistribution.uniform (α := d → Bool)).normalized, one_mul]
      · intro j _ hji
        have h0 : probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => boolSign (s i) * boolSign (s j)) = 0 := by
          have he := expect_boolSign_prod_eq_ite (d := d) (k := 2) (fun t => if t = 0 then i else j)
          have hprod : (fun s : d → Bool => ∏ t : Fin 2, boolSign (s (if t = 0 then i else j))) =
              fun s => boolSign (s i) * boolSign (s j) := by
            funext s; simp [Fin.prod_univ_two]
          rw [hprod] at he; rw [he]
          have hnot : ¬ ∀ a : d, Even (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then i else j) = a)).card := by
            intro hall
            have hi_ev := hall i
            have hf : Finset.univ.filter (fun t : Fin 2 => (if t = 0 then i else j) = i) = {0} := by
              ext t; fin_cases t <;> simp [hji]
            rw [hf, Finset.card_singleton] at hi_ev
            exact Nat.not_even_one hi_ev
          rw [ite_eq_right hnot]
        have hfac : ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
              (boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re) =
            (probExpect (ProbDistribution.uniform (α := d → Bool))
              (fun s => boolSign (s i) * boolSign (s j))) *
              (Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re) := by
          simp only [probExpect, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hfac, h0, zero_mul]
      · simp
    unfold probExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, hρ_exp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hstep i]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  have hdiff : ∀ s : d → Bool,
      (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A =
        ∑ i : d, ∑ j : d, if i = j then 0 else
          boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re := by
    intro s
    rw [hexp_s s, hρ_exp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : d, boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re =
        ev i * (Bmat i i).re +
          ∑ j : d, if i = j then 0 else
            boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_nn i)
        have hb1 : boolSign (s i) * boolSign (s i) = 1 := boolSign_mul_self (s i)
        rw [hb1, one_mul, hsq]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
    linarith
  have hvar_eq : probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2) =
      2 * ∑ i : d, ∑ j : d, if i = j then 0 else ev i * ev j * ((Bmat i j).re) ^ 2 := by
    simp_rw [hdiff, sq]
    have h4 : ∀ i₁ j₁ i₂ j₂ : d, i₁ ≠ j₁ → i₂ ≠ j₂ →
        probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => boolSign (s i₁) * boolSign (s j₁) * boolSign (s i₂) * boolSign (s j₂)) =
        if (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) then 1 else 0 := by
      intro i₁ j₁ i₂ j₂ h1 h2
      let idx : Fin 4 → d := ![i₁, j₁, i₂, j₂]
      have hprod : (fun s : d → Bool => ∏ t : Fin 4, boolSign (s (idx t))) =
          fun s => boolSign (s i₁) * boolSign (s j₁) * boolSign (s i₂) * boolSign (s j₂) := by
        funext s; simp [idx, Fin.prod_univ_four]
      rw [← hprod, expect_boolSign_prod_eq_ite]
      have hiff : (∀ a : d, Even (Finset.univ.filter (fun t : Fin 4 => idx t = a)).card) ↔
          ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)) := by
        constructor
        · intro hall
          have hc1 : (Finset.univ.filter (fun t : Fin 4 => idx t = i₁)).card =
              1 + (if i₂ = i₁ then 1 else 0) + (if j₂ = i₁ then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_four]
            by_cases hi2' : i₂ = i₁ <;> by_cases hj2' : j₂ = i₁ <;> simp [idx, h1.symm, hi2', hj2']
          have he1 := hall i₁
          rw [hc1] at he1
          by_cases hi2 : i₂ = i₁
          · have hj2 : j₂ ≠ i₁ := fun h => h2 (hi2.trans h.symm)
            have hc2 : (Finset.univ.filter (fun t : Fin 4 => idx t = j₁)).card =
                1 + (if j₂ = j₁ then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_four]
              simp [idx, h1, hi2]
            have he2 := hall j₁
            rw [hc2] at he2
            have hj2j1 : j₂ = j₁ := by
              by_contra hne; rw [ite_eq_right hne, add_zero] at he2; exact Nat.not_even_one he2
            exact Or.inl ⟨hi2.symm, hj2j1.symm⟩
          · have hj2 : j₂ = i₁ := by
              by_contra hne; rw [ite_eq_right hi2, ite_eq_right hne] at he1; exact Nat.not_even_one he1
            have hc2 : (Finset.univ.filter (fun t : Fin 4 => idx t = j₁)).card =
                1 + (if i₂ = j₁ then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_four]
              simp [idx, h1, hj2]
            have he2 := hall j₁
            rw [hc2] at he2
            have hi2j1 : i₂ = j₁ := by
              by_contra hne; rw [ite_eq_right hne, add_zero] at he2; exact Nat.not_even_one he2
            exact Or.inr ⟨hj2.symm, hi2j1.symm⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a
          · rw [Finset.card_filter, Fin.sum_univ_four]; simp only [idx, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            by_cases ha1 : i₁ = a
            · have ha2 : j₁ ≠ a := fun h => h1 (ha1.trans h.symm)
              simp [ha1, ha2]
            · by_cases ha2 : j₁ = a <;> simp [ha1, ha2]
          · rw [Finset.card_filter, Fin.sum_univ_four]; simp only [idx, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            by_cases ha1 : i₁ = a
            · have ha2 : j₁ ≠ a := fun h => h1 (ha1.trans h.symm)
              simp [ha1, ha2]
            · by_cases ha2 : j₁ = a <;> simp [ha1, ha2]
      by_cases hc : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]
    have hB_sym : ∀ i j : d, (Bmat j i).re = (Bmat i j).re := fun i j => by
      have h := congrFun₂ hB_H.eq i j
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
      have hre := congrArg Complex.re h
      simpa using hre
    let F : d → d → (d → Bool) → ℝ := fun i j s =>
      if i = j then 0 else boolSign (s i) * boolSign (s j) * Real.sqrt (ev i) * Real.sqrt (ev j) * (Bmat i j).re
    change probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (∑ i : d, ∑ j : d, F i j s) * (∑ i' : d, ∑ j' : d, F i' j' s)) = _
    have hexp4 : probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (∑ i : d, ∑ j : d, F i j s) * (∑ i' : d, ∑ j' : d, F i' j' s)) =
        ∑ i₁ : d, ∑ j₁ : d, ∑ i₂ : d, ∑ j₂ : d,
          probExpect (ProbDistribution.uniform (α := d → Bool)) (fun s => F i₁ j₁ s * F i₂ j₂ s) := by
      let g : (d → Bool) → d → d → d → d → ℝ := fun s i₁ j₁ i₂ j₂ =>
        (ProbDistribution.uniform (α := d → Bool) s : ℝ) * (F i₁ j₁ s * F i₂ j₂ s)
      have h1 : ∀ s : d → Bool,
          (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
            ((∑ i : d, ∑ j : d, F i j s) * (∑ i' : d, ∑ j' : d, F i' j' s)) =
          ∑ i₁ : d, ∑ j₁ : d, ∑ i₂ : d, ∑ j₂ : d, g s i₁ j₁ i₂ j₂ := fun s => by
        dsimp only [g]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      change ∑ s : d → Bool, _ = _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_comm]
      rfl
    rw [hexp4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    by_cases hij1 : i₁ = j₁
    · rw [ite_eq_left hij1, mul_zero]
      refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j₂ _ => ?_
      simp [F, hij1, probExpect]
    · rw [ite_eq_right hij1]
      have hinner : ∀ i₂ j₂ : d,
          probExpect (ProbDistribution.uniform (α := d → Bool)) (fun s => F i₁ j₁ s * F i₂ j₂ s) =
          if (i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = j₁ ∧ j₂ = i₁) then
            ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 else 0 := by
        intro i₂ j₂
        by_cases hij2 : i₂ = j₂
        · have hnot : ¬ ((i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = j₁ ∧ j₂ = i₁)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hij1 (h1.symm.trans (hij2.trans h2))
            · exact hij1 (h2.symm.trans (hij2.symm.trans h1))
          rw [ite_eq_right hnot]
          simp [F, hij2, probExpect]
        · have hfac : probExpect (ProbDistribution.uniform (α := d → Bool)) (fun s => F i₁ j₁ s * F i₂ j₂ s) =
              probExpect (ProbDistribution.uniform (α := d → Bool))
                (fun s => boolSign (s i₁) * boolSign (s j₁) * boolSign (s i₂) * boolSign (s j₂)) *
              (Real.sqrt (ev i₁) * Real.sqrt (ev j₁) * (Bmat i₁ j₁).re *
               (Real.sqrt (ev i₂) * Real.sqrt (ev j₂) * (Bmat i₂ j₂).re)) := by
            simp only [F, hij1, hij2, ↓reduceIte, probExpect, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hfac, h4 i₁ j₁ i₂ j₂ hij1 hij2]
          by_cases hc : (i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = j₁ ∧ j₂ = i₁)
          · have hc' : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
              rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm⟩
            rw [ite_eq_left hc', ite_eq_left hc, one_mul]
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              have hs1 := Real.mul_self_sqrt (hev_nn i₁)
              have hs2 := Real.mul_self_sqrt (hev_nn j₁)
              calc Real.sqrt (ev i₁) * Real.sqrt (ev j₁) * (Bmat i₁ j₁).re *
                    (Real.sqrt (ev i₁) * Real.sqrt (ev j₁) * (Bmat i₁ j₁).re)
                  = (Real.sqrt (ev i₁) * Real.sqrt (ev i₁)) *
                    (Real.sqrt (ev j₁) * Real.sqrt (ev j₁)) * ((Bmat i₁ j₁).re) ^ 2 := by ring
                _ = ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 := by rw [hs1, hs2]
            · rw [h1, h2, hB_sym i₁ j₁]
              have hs1 := Real.mul_self_sqrt (hev_nn i₁)
              have hs2 := Real.mul_self_sqrt (hev_nn j₁)
              calc Real.sqrt (ev i₁) * Real.sqrt (ev j₁) * (Bmat i₁ j₁).re *
                    (Real.sqrt (ev j₁) * Real.sqrt (ev i₁) * (Bmat i₁ j₁).re)
                  = (Real.sqrt (ev i₁) * Real.sqrt (ev i₁)) *
                    (Real.sqrt (ev j₁) * Real.sqrt (ev j₁)) * ((Bmat i₁ j₁).re) ^ 2 := by ring
                _ = ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 := by rw [hs1, hs2]
          · have hc' : ¬ ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hc (Or.inl ⟨h1.symm, h2.symm⟩)
              · exact hc (Or.inr ⟨h2.symm, h1.symm⟩)
            rw [ite_eq_right hc', ite_eq_right hc, zero_mul]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have hi1 : ∑ j₂ : d, (if (i₁ = i₁ ∧ j₂ = j₁) ∨ (i₁ = j₁ ∧ j₂ = i₁) then
          ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 else 0) =
          ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 := by
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₂ _ hj2; simp [hj2, hij1]
        · simp
      rw [hi1]
      have hmem : j₁ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm hij1, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hj1 : ∑ j₂ : d, (if (j₁ = i₁ ∧ j₂ = j₁) ∨ (j₁ = j₁ ∧ j₂ = i₁) then
          ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 else 0) =
          ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro j₂ _ hj2; simp [hj2, Ne.symm hij1]
        · simp
      have hrest : ∑ i₂ ∈ (Finset.univ.erase i₁).erase j₁, ∑ j₂ : d,
          (if (i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = j₁ ∧ j₂ = i₁) then
            ev i₁ * ev j₁ * ((Bmat i₁ j₁).re) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i₂ hi₂ => Finset.sum_eq_zero fun j₂ _ => ?_
        have hne1 : i₂ ≠ j₁ := (Finset.mem_erase.mp hi₂).1
        have hne2 : i₂ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1
        simp [hne1, hne2]
      rw [hj1, hrest, add_zero]; ring
  refine ⟨hmean, ?_⟩
  rw [hvar_eq]
  have hB_row : ∀ i : d, ∑ j : d, ((Bmat i j).re) ^ 2 ≤ 1 := by
    intro i
    have hB_norm : ‖Bmat‖ ≤ 1 := by
      dsimp only [Bmat]
      have hUn : ‖U.val‖ ≤ 1 := unitary_l2_opNorm_le_one U
      have hUHn : ‖U.valᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
      calc ‖U.valᴴ * A.mat * U.val‖
          ≤ ‖U.valᴴ * A.mat‖ * ‖U.val‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U.valᴴ‖ * ‖A.mat‖) * ‖U.val‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 :=
            mul_le_mul (mul_le_mul hUHn hA (norm_nonneg _) zero_le_one) hUn (norm_nonneg _) (by positivity)
        _ = 1 := by ring
    have hrow_norm : ∑ j : d, ‖Bmat i j‖ ^ 2 ≤ 1 := by
      have hcol := Matrix.l2_opNorm_conjTranspose_mul_self Bmatᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hcol
      have hBB : ‖Bmat * Bmatᴴ‖ ≤ 1 := by
        rw [hcol]; nlinarith [norm_nonneg Bmat]
      have hdiag_le : ((Bmat * Bmatᴴ) i i).re ≤ 1 := by
        have hH : (Bmat * Bmatᴴ).IsHermitian := by
          change (Bmat * Bmatᴴ)ᴴ = Bmat * Bmatᴴ
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        let M : HermitianMat d ℂ := ⟨Bmat * Bmatᴴ, hH⟩
        have hbd := (hermitian_bounds_of_opNorm_le M hBB).2
        have hei := (HermitianMat.le_iff_mulVec_le.mp hbd) (Pi.single i (1 : ℂ))
        have h1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M.mat.mulVec (Pi.single i (1 : ℂ))) = M.mat i i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have h2 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (((1 : ℝ) • (1 : HermitianMat d ℂ)).mat.mulVec (Pi.single i (1 : ℂ))) = 1 := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [h1, h2] at hei
        exact (Complex.le_def.mp hei).1
      have hdiag_eq : ((Bmat * Bmatᴴ) i i).re = ∑ j : d, ‖Bmat i j‖ ^ 2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    calc ∑ j : d, ((Bmat i j).re) ^ 2
        ≤ ∑ j : d, ‖Bmat i j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          have habs := Complex.abs_re_le_norm (Bmat i j)
          nlinarith [sq_abs (Bmat i j).re, abs_nonneg (Bmat i j).re, norm_nonneg (Bmat i j)]
      _ ≤ 1 := hrow_norm
  calc 2 * ∑ i : d, ∑ j : d, (if i = j then 0 else ev i * ev j * ((Bmat i j).re) ^ 2)
      ≤ 2 * ∑ i : d, ∑ j : d, ev i * h * ((Bmat i j).re) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact mul_nonneg (mul_nonneg (hev_nn i) (norm_nonneg _)) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hev_le j) (hev_nn i)) (sq_nonneg _)
    _ = 2 * ∑ i : d, (ev i * h) * ∑ j : d, ((Bmat i j).re) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i : d, (ev i * h) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hB_row i) (mul_nonneg (hev_nn i) (norm_nonneg _))
    _ = 2 * h := by
        simp_rw [mul_one, ← Finset.sum_mul, hev_sum, one_mul]

/-- Moment trace-norm bound `‖V_m - W_m(ρ)‖_1 ≤ m^2 ‖ρ‖ + (Z_m(ρ) - 1)` for `realRandPhaseKet`. -/
private lemma realRandPhaseKet_moment_traceNorm {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (ρ : MState d) (hreal : IsRealMatrix ρ.m) :
    ((ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
      (realRandPhaseKet ρ hreal)).m - (symWeight m ρ).mat).traceNorm ≤
      (m : ℝ) ^ 2 * ‖ρ.m‖ + (symPartition m ρ - 1) := by
  set h := ‖ρ.m‖
  let U := realEigenUnitary ρ
  let ev := realEigenvalues ρ
  have hev_nn : ∀ i, 0 ≤ ev i := realEigenvalues_nonneg ρ hreal
  have hev_le : ∀ i, ev i ≤ h := realEigenvalues_le_opNorm ρ hreal
  have hev_sum : ∑ i : d, ev i = 1 := realEigenvalues_sum_eq_one ρ hreal
  have hspec : ρ.m = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ :=
    real_spectral_eq ρ hreal
  have hU_mul : U.valᴴ * U.val = 1 := by
    have h1 := (Matrix.mem_unitaryGroup_iff').mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hUUh : U.val * U.valᴴ = 1 := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h1
  let Uk_mat : Matrix (Fin m → d) (Fin m → d) ℂ := Matrix.piProd (fun _ : Fin m => U.val)
  have hUkH : Uk_matᴴ = Matrix.piProd (fun _ : Fin m => U.valᴴ) := by
    ext a b; simp [Uk_mat, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
  have hpiProd_mul : ∀ A B : Matrix d d ℂ,
      Matrix.piProd (fun _ : Fin m => A) * Matrix.piProd (fun _ : Fin m => B) =
        Matrix.piProd (fun _ : Fin m => A * B) := by
    intro A B; ext a b
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t w => A (a t) w * B w (b t))).symm
  have hUk_unit : Uk_matᴴ * Uk_mat = 1 := by
    rw [hUkH, hpiProd_mul, hU_mul]
    ext a b; simp only [Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      obtain ⟨t, ht⟩ : ∃ t, a t ≠ b t := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  have hUk_unit' : Uk_mat * Uk_matᴴ = 1 := by
    rw [hUkH, hpiProd_mul, hUUh]
    ext a b; simp only [Matrix.piProd, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      obtain ⟨t, ht⟩ : ∃ t, a t ≠ b t := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  let V_diag := Uk_matᴴ * (ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
    (realRandPhaseKet ρ hreal)).m * Uk_mat
  let W_diag := Uk_matᴴ * (symWeight m ρ).mat * Uk_mat
  have htn_eq : ((ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
      (realRandPhaseKet ρ hreal)).m - (symWeight m ρ).mat).traceNorm = (V_diag - W_diag).traceNorm := by
    have hUk_iso : @Matrix.Isometry (Fin m → d) (Fin m → d) ℂ _ (Classical.decEq _) _ _ Uk_matᴴ := by
      change Uk_matᴴᴴ * Uk_matᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
      convert hUk_unit'
    have hconj : (Uk_matᴴ * ((ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
        (realRandPhaseKet ρ hreal)).m - (symWeight m ρ).mat) * Uk_matᴴᴴ).traceNorm =
        ((ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
          (realRandPhaseKet ρ hreal)).m - (symWeight m ρ).mat).traceNorm := by
      rw [Matrix.traceNorm_isometry_right hUk_iso, Matrix.traceNorm_isometry_left hUk_iso]
    rw [Matrix.conjTranspose_conjTranspose] at hconj
    simpa [V_diag, W_diag, Matrix.mul_sub, Matrix.sub_mul] using hconj.symm
  rw [htn_eq]
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hV_entry : ∀ x y : Fin m → d,
      V_diag x y =
        (((∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t))) *
          (if ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
              (Finset.univ.filter (fun t : Fin m => y t = a)).card) then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    intro x y
    have hsingle : ∀ s : d → Bool,
        U.valᴴ * (MState.pure (realRandPhaseKet ρ hreal s)).m * U.val =
          Matrix.of (fun i j =>
            ((boolSign (s i) * Real.sqrt (ev i)) * (boolSign (s j) * Real.sqrt (ev j)) : ℂ)) := by
        intro s
        let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (ev i) : ℝ) : ℂ)
        have hUv : U.valᴴ.mulVec (U.val.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
        ext i j
        have hpure : (MState.pure (realRandPhaseKet ρ hreal s)).m =
            Matrix.of (fun a b => (U.val.mulVec v) a * star ((U.val.mulVec v) b)) := by ext a b; rfl
        rw [hpure]
        simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hleft : (∑ a : d, ∑ b : d, U.valᴴ i a * (U.val.mulVec v a * star (U.val.mulVec v b)) * U.val b j) =
            (∑ a : d, U.valᴴ i a * U.val.mulVec v a) * (∑ b : d, star (U.val.mulVec v b) * U.val b j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hleft]
        have h1 : (∑ a : d, U.valᴴ i a * U.val.mulVec v a) = v i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hUv i
        have h2 : (∑ b : d, star (U.val.mulVec v b) * U.val b j) = star (v j) := by
          have hstep := congrArg star (congrFun hUv j)
          rw [Matrix.mulVec, dotProduct] at hstep
          simp only [RCLike.star_def, map_sum, map_mul, Matrix.conjTranspose_apply,
            starRingEnd_self_apply] at hstep
          simpa [RCLike.star_def, mul_comm] using hstep
        rw [h1, h2]
        dsimp only [v]; rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; rfl
    have hV_sum : V_diag = ∑ s : d → Bool,
        ((ProbDistribution.uniform (α := d → Bool) s : ℝ) : ℂ) •
          Matrix.piProd (fun _ : Fin m => U.valᴴ * (MState.pure (realRandPhaseKet ρ hreal s)).m * U.val) := by
      dsimp only [V_diag, ensembleMoment, MState.m]
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      change Uk_matᴴ * Matrix.piProd (fun _ : Fin m => (MState.pure (realRandPhaseKet ρ hreal s)).m) * Uk_mat = _
      rw [hUkH, hpiProd_mul, hpiProd_mul]; rfl
    rw [hV_sum, Matrix.sum_apply]
    simp_rw [hsingle, Matrix.smul_apply, Matrix.piProd, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ s : d → Bool,
        ((ProbDistribution.uniform (α := d → Bool) s : ℝ) : ℂ) *
          (∏ t : Fin m, ((boolSign (s (x t)) * Real.sqrt (ev (x t))) *
            (boolSign (s (y t)) * Real.sqrt (ev (y t))) : ℂ)) =
        (((∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t))) *
          ((ProbDistribution.uniform (α := d → Bool) s : ℝ) *
            (∏ t : Fin (m + m), boolSign (s (Fin.append x y t)))) : ℝ) : ℂ) := by
      intro s
      have hprod_split : (∏ t : Fin (m + m), boolSign (s (Fin.append x y t))) =
          (∏ t : Fin m, boolSign (s (x t))) * (∏ t : Fin m, boolSign (s (y t))) := by
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => by simp [Fin.append_left]
        · refine Finset.prod_congr rfl fun t _ => by rw [Fin.append_right]
      rw [hprod_split]; push_cast
      have hprod_rearr : (∏ t : Fin m, ((boolSign (s (x t)) : ℂ) * (Real.sqrt (ev (x t)) : ℂ) *
          ((boolSign (s (y t)) : ℂ) * (Real.sqrt (ev (y t)) : ℂ)))) =
          (∏ t : Fin m, ((Real.sqrt (ev (x t)) : ℂ) * (Real.sqrt (ev (y t)) : ℂ))) *
            ((∏ t : Fin m, (boolSign (s (x t)) : ℂ)) * (∏ t : Fin m, (boolSign (s (y t)) : ℂ))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => by ring
      rw [hprod_rearr]; ring
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
    congr 1
    change (∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t))) *
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ∏ t : Fin (m + m), boolSign (s (Fin.append x y t))) = _
    rw [expect_boolSign_prod_eq_ite]
    congr 1
    have hcard_eq : ∀ a : d,
        (Finset.univ.filter (fun t : Fin (m + m) => Fin.append x y t = a)).card =
          (Finset.univ.filter (fun t : Fin m => x t = a)).card +
            (Finset.univ.filter (fun t : Fin m => y t = a)).card := fun a => by
      simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    simp_rw [hcard_eq]
  have hW_diag_eq : W_diag = ∑ π : Equiv.Perm (Fin m), permMat (d := d) m π * Matrix.piProd (fun _ : Fin m => D) := by
    dsimp only [W_diag]
    rw [symWeight_mat_eq_sum, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hρk_conj : Uk_matᴴ * (ρ ⊗ᴹ^ m).m * Uk_mat = Matrix.piProd (fun _ : Fin m => D) := by
      change Uk_matᴴ * Matrix.piProd (fun _ : Fin m => ρ.m) * Uk_mat = _
      rw [hUkH, hpiProd_mul, hpiProd_mul]
      congr 1; funext _
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
        Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUkH, ← permMat_comm_piProd m π U.valᴴ, ← hUkH,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uk_matᴴ, hρk_conj]
  have hW_entry : ∀ x y : Fin m → d,
      W_diag x y = ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => x ∘ π = y)).card : ℝ) *
        (∏ t : Fin m, ev (y t)) : ℝ) : ℂ) := by
    intro x y
    rw [hW_diag_eq, Matrix.sum_apply]
    have hterm : ∀ π : Equiv.Perm (Fin m),
        (permMat (d := d) m π * Matrix.piProd (fun _ : Fin m => D)) x y =
          if x ∘ π = y then (∏ t : Fin m, (ev (y t) : ℂ)) else 0 := by
      intro π
      simp only [Matrix.mul_apply, permMat, Matrix.piProd, Matrix.of_apply, D, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz
        obtain ⟨t, ht⟩ : ∃ t, z t ≠ y t := by
          by_contra hall; push Not at hall; exact hz (funext hall)
        have : (∏ t : Fin m, if z t = y t then (ev (z t) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        simp [this]
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; rfl
  let Q : Matrix (Fin m → d) (Fin m → d) ℂ :=
    Matrix.diagonal (fun x => if Function.Injective x then 1 else 0)
  let Qp : Matrix (Fin m → d) (Fin m → d) ℂ :=
    Matrix.diagonal (fun x => if Function.Injective x then 0 else 1)
  have hagree : ∀ x y : Fin m → d, Function.Injective x ∨ Function.Injective y →
      V_diag x y = W_diag x y := by
    have hmain : ∀ x y : Fin m → d, Function.Injective x → V_diag x y = W_diag x y := by
      intro x y hxin
      rw [hV_entry x y, hW_entry x y]
      have hcount_x : ∀ a : d, (Finset.univ.filter (fun t : Fin m => x t = a)).card =
          if a ∈ Set.range x then 1 else 0 := fun a => by
        by_cases ha : a ∈ Set.range x
        · rw [ite_eq_left ha]; rcases ha with ⟨t₀, rfl⟩
          have hf : Finset.univ.filter (fun t : Fin m => x t = x t₀) = {t₀} := by
            ext t; simp [hxin.eq_iff]
          rw [hf, Finset.card_singleton]
        · rw [ite_eq_right ha]
          have hf : Finset.univ.filter (fun t : Fin m => x t = a) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h; exact ha ⟨t, h⟩
          rw [hf, Finset.card_empty]
      by_cases hperm : ∃ π : Equiv.Perm (Fin m), x ∘ π = y
      · rcases hperm with ⟨π₀, hπ₀⟩
        have huniq : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => x ∘ π = y) = {π₀} := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hπ => Equiv.ext fun t => hxin (by simpa [← hπ₀] using congrFun hπ t),
            fun h => h ▸ hπ₀⟩
        have heven : ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
            (Finset.univ.filter (fun t : Fin m => y t = a)).card) := fun a => by
          have hyc : (Finset.univ.filter (fun t : Fin m => y t = a)).card =
              (Finset.univ.filter (fun t : Fin m => x t = a)).card := by
            rw [← hπ₀]
            refine Finset.card_bij (fun t _ => π₀ t) (fun t ht => by simpa using ht)
              (fun _ _ _ _ h => π₀.injective h) (fun t ht => ⟨π₀⁻¹ t, by simpa using ht, by simp⟩)
          rw [hyc]; exact ⟨_, rfl⟩
        rw [ite_eq_left heven, mul_one, huniq, Finset.card_singleton, Nat.cast_one, one_mul]
        congr 1
        have hprod_eq : ∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t)) =
            ∏ t : Fin m, ev (y t) := by
          rw [Finset.prod_mul_distrib]
          have h1 : (∏ t : Fin m, Real.sqrt (ev (x t))) = ∏ t : Fin m, Real.sqrt (ev (y t)) := by
            rw [← hπ₀]; exact (Equiv.prod_comp π₀ (fun t => Real.sqrt (ev (x t)))).symm
          rw [h1, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun t _ => Real.mul_self_sqrt (hev_nn _)
        exact_mod_cast hprod_eq
      · have hfilt_empty : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => x ∘ π = y) = ∅ := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hperm ⟨π, h⟩
        have hnot_even : ¬ ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
            (Finset.univ.filter (fun t : Fin m => y t = a)).card) := by
          intro hall
          have hge1 : ∀ t : Fin m, 1 ≤ (Finset.univ.filter (fun u : Fin m => y u = x t)).card := by
            intro t; have h := hall (x t)
            rw [hcount_x (x t), ite_eq_left ⟨t, rfl⟩] at h
            by_contra hlt; push Not at hlt
            have h0 : (Finset.univ.filter (fun u : Fin m => y u = x t)).card = 0 := by omega
            rw [h0, add_zero] at h; exact Nat.not_even_one h
          have hsum_card : ∑ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card ≤ m := by
            calc ∑ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card
                = (Finset.univ.biUnion (fun t : Fin m =>
                    Finset.univ.filter (fun u : Fin m => y u = x t))).card := by
                  symm; apply Finset.card_biUnion
                  intro t₁ _ t₂ _ hne
                  rw [Function.onFun, Finset.disjoint_left]
                  intro u hu1 hu2
                  exact hne (hxin ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2))
              _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = m := by simp
          have hex_u : ∀ t : Fin m, ∃ u : Fin m, y u = x t := fun t => by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hge1 t))
            exact ⟨u, (Finset.mem_filter.mp hu).2⟩
          choose g hg using hex_u
          have hg_inj : Function.Injective g := fun t₁ t₂ h => hxin (by rw [← hg t₁, ← hg t₂, h])
          let πinv : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
          refine hperm ⟨πinv.symm, funext fun u => ?_⟩
          have hgu := hg (πinv.symm u)
          have hinv : g (πinv.symm u) = u := πinv.apply_symm_apply u
          rw [hinv] at hgu; exact hgu.symm
        rw [ite_eq_right hnot_even, mul_zero, hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    intro x y hxy
    rcases hxy with hx | hy
    · exact hmain x y hx
    · have hVH : V_diag.IsHermitian := by
        change V_diagᴴ = V_diag; dsimp only [V_diag]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (ensembleMoment m _ _).Hermitian.eq, Matrix.mul_assoc]
      have hWH : W_diag.IsHermitian := by
        change W_diagᴴ = W_diag; dsimp only [W_diag]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (symWeight m ρ).H.eq, Matrix.mul_assoc]
      have hv := congrFun₂ hVH.eq x y
      have hw := congrFun₂ hWH.eq x y
      simp only [Matrix.conjTranspose_apply] at hv hw
      rw [← hv, ← hw, hmain y x hy]
  have hdiff_eq : V_diag - W_diag = Qp * V_diag * Qp - Qp * W_diag * Qp := by
    ext x y
    have hdiag_mul : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ,
        (Qp * M * Qp) x y = if Function.Injective x ∨ Function.Injective y then 0 else M x y := by
      intro M; simp only [Matrix.mul_apply, Qp, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y <;> simp [hx, hy]
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · intro z _ hz; simp [hz]
      · simp
    simp only [Matrix.sub_apply, hdiag_mul]
    by_cases hxy : Function.Injective x ∨ Function.Injective y
    · rw [ite_eq_left hxy, ite_eq_left hxy, sub_self, hagree x y hxy, sub_self]
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  have hQpH : Qpᴴ = Qp := by
    ext x y
    by_cases h : x = y
    · subst h; by_cases hi : Function.Injective x <;> simp [Qp, Matrix.conjTranspose_apply, hi]
    · simp [Qp, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hQV_psd : (Qp * V_diag * Qp).PosSemidef := by
    have hV_psd : V_diag.PosSemidef := by
      have h := (ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
        (realRandPhaseKet ρ hreal)).psd.mul_mul_conjTranspose_same Uk_matᴴ
      simpa [V_diag, Matrix.conjTranspose_conjTranspose] using h
    simpa [hQpH] using hV_psd.mul_mul_conjTranspose_same Qp
  have hQW_psd : (Qp * W_diag * Qp).PosSemidef := by
    have hW_psd : W_diag.PosSemidef := by
      have h := (HermitianMat.zero_le_iff.mp (symWeight_nonneg m ρ)).mul_mul_conjTranspose_same Uk_matᴴ
      simpa [W_diag, Matrix.conjTranspose_conjTranspose] using h
    simpa [hQpH] using hW_psd.mul_mul_conjTranspose_same Qp
  have htn_bound : (V_diag - W_diag).traceNorm ≤
      ((Qp * V_diag * Qp).trace).re + ((Qp * W_diag * Qp).trace).re := by
    rw [hdiff_eq, sub_eq_add_neg]
    calc (Qp * V_diag * Qp + -(Qp * W_diag * Qp)).traceNorm
        ≤ (Qp * V_diag * Qp).traceNorm + (-(Qp * W_diag * Qp)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = (Qp * V_diag * Qp).traceNorm + (Qp * W_diag * Qp).traceNorm := by rw [Matrix.traceNorm_neg]
      _ = ((Qp * V_diag * Qp).trace).re + ((Qp * W_diag * Qp).trace).re := by
          have h1 := congrArg Complex.re hQV_psd.traceNorm_eq_trace
          have h2 := congrArg Complex.re hQW_psd.traceNorm_eq_trace
          simpa using congrArg₂ (· + ·) h1 h2
  have htr_QV_eq : ((Qp * V_diag * Qp).trace).re =
      ∑ x : Fin m → d, if Function.Injective x then 0 else ∏ t : Fin m, ev (x t) := by
    have htrC : (Qp * V_diag * Qp).trace =
        ∑ x : Fin m → d, if Function.Injective x then 0 else V_diag x x := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mul_apply, Qp, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : Function.Injective x <;> simp [hx]
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · intro z _ hz; simp [hz]
      · simp
    rw [htrC, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · simp
    · rw [hV_entry x x]
      have hev : ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
          (Finset.univ.filter (fun t : Fin m => x t = a)).card) := fun a => ⟨_, rfl⟩
      rw [ite_eq_left hev, mul_one, Complex.ofReal_re]
      exact Finset.prod_congr rfl fun t _ => Real.mul_self_sqrt (hev_nn _)
  have htr_QW_eq : ((Qp * W_diag * Qp).trace).re =
      (symPartition m ρ - 1) + ((Qp * V_diag * Qp).trace).re := by
    have htr_V_tot : (V_diag.trace).re = 1 := by
      have h1 : V_diag.trace = (ensembleMoment m (ProbDistribution.uniform (α := d → Bool))
          (realRandPhaseKet ρ hreal)).m.trace := by
        dsimp only [V_diag]; rw [Matrix.trace_mul_cycle, hUk_unit', Matrix.one_mul]
      rw [h1, (ensembleMoment m _ _).tr']; simp
    have htr_W_tot : (W_diag.trace).re = symPartition m ρ := by
      have h1 : W_diag.trace = (symWeight m ρ).mat.trace := by
        dsimp only [W_diag]; rw [Matrix.trace_mul_cycle, hUk_unit', Matrix.one_mul]
      rw [h1]; rfl
    have hQ_diag : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ, ∀ x,
        (Q * M * Q) x x = if Function.Injective x then M x x else 0 := by
      intro M x
      simp only [Q, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hx : Function.Injective x <;> simp [hx]
    have hQp_diag : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ, ∀ x,
        (Qp * M * Qp) x x = if Function.Injective x then 0 else M x x := by
      intro M x
      simp only [Qp, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hx : Function.Injective x <;> simp [hx]
    have hsplit_tr : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ,
        M.trace = (Q * M * Q).trace + (Qp * M * Qp).trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hQ_diag M x, hQp_diag M x]
      by_cases hx : Function.Injective x <;> simp [hx]
    have hQ_eq : (Q * V_diag * Q).trace = (Q * W_diag * Q).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hQ_diag V_diag x, hQ_diag W_diag x]
      by_cases hx : Function.Injective x
      · rw [ite_eq_left hx, ite_eq_left hx, hagree x x (Or.inl hx)]
      · rw [ite_eq_right hx, ite_eq_right hx]
    have hV1 := congrArg Complex.re (hsplit_tr V_diag)
    have hW1 := congrArg Complex.re (hsplit_tr W_diag)
    simp only [Complex.add_re, htr_V_tot, htr_W_tot, hQ_eq] at hV1 hW1
    linarith
  have hcoll : (∑ x : Fin m → d, if Function.Injective x then 0 else ∏ t : Fin m, ev (x t)) ≤
      (m : ℝ) ^ 2 * h / 2 := by
    let evDist : ProbDistribution d := ProbDistribution.mk' ev hev_nn hev_sum
    have hprod_dist : ∀ x : Fin m → d, (probProdPi (fun _ : Fin m => evDist) x : ℝ) = ∏ t : Fin m, ev (x t) :=
      fun _ => rfl
    have hpt : ∀ x : Fin m → d,
        (if Function.Injective x then (0 : ℝ) else ∏ t : Fin m, ev (x t)) ≤
          ∑ p : Fin m × Fin m, if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 := by
      intro x
      by_cases hx : Function.Injective x
      · rw [ite_eq_left hx]
        exact Finset.sum_nonneg fun p _ => by
          split_ifs; exact Finset.prod_nonneg fun t _ => hev_nn _; exact le_rfl
      · rw [ite_eq_right hx]
        unfold Function.Injective at hx; push Not at hx
        rcases hx with ⟨t₁, t₂, heq, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simpa [hlt, heq] using Finset.single_le_sum
            (f := fun p : Fin m × Fin m => if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0)
            (fun p _ => by split_ifs; exact Finset.prod_nonneg fun t _ => hev_nn _; exact le_rfl)
            (Finset.mem_univ (t₁, t₂))
        · simpa [hgt, heq.symm] using Finset.single_le_sum
            (f := fun p : Fin m × Fin m => if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0)
            (fun p _ => by split_ifs; exact Finset.prod_nonneg fun t _ => hev_nn _; exact le_rfl)
            (Finset.mem_univ (t₂, t₁))
    have hpair : ∀ t₁ t₂ : Fin m, t₁ < t₂ →
        (∑ x : Fin m → d, if x t₁ = x t₂ then ∏ t : Fin m, ev (x t) else 0) ≤ h := by
      intro t₁ t₂ hlt
      have hne : t₁ ≠ t₂ := ne_of_lt hlt
      have heq_sum : (∑ x : Fin m → d, if x t₁ = x t₂ then ∏ t : Fin m, ev (x t) else 0) =
          ∑ i : d, (ev i) ^ 2 := by
        have h1 : ∀ x : Fin m → d, (if x t₁ = x t₂ then ∏ t : Fin m, ev (x t) else 0) =
            ∑ i : d, if x t₁ = i ∧ x t₂ = i then ∏ t : Fin m, ev (x t) else 0 := fun x => by
          by_cases hx : x t₁ = x t₂
          · rw [ite_eq_left hx, Finset.sum_eq_single (x t₁)]
            · simp [hx]
            · intro i _ hi; simp [Ne.symm hi]
            · simp
          · rw [ite_eq_right hx]
            refine (Finset.sum_eq_zero fun i _ => ?_).symm
            split_ifs with h12
            · exact False.elim (hx (h12.1.trans h12.2.symm))
            · rfl
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        -- Factor `∏_t (if t = t₁ ∨ t = t₂ then (if x t = i then ev i else 0) else ev (x t))`!
        have hfac : ∀ x : Fin m → d,
            (if x t₁ = i ∧ x t₂ = i then ∏ t : Fin m, ev (x t) else 0) =
            ∏ t : Fin m, (if t = t₁ ∨ t = t₂ then (if x t = i then ev (x t) else 0) else ev (x t)) := by
          intro x
          by_cases hc : x t₁ = i ∧ x t₂ = i
          · rw [ite_eq_left hc]
            refine Finset.prod_congr rfl fun t _ => ?_
            by_cases ht : t = t₁ ∨ t = t₂
            · rcases ht with rfl | rfl <;> simp [hc]
            · simp [ht]
          · rw [ite_eq_right hc]
            symm
            by_cases h1i : x t₁ = i
            · have h2i : x t₂ ≠ i := fun h => hc ⟨h1i, h⟩
              exact Finset.prod_eq_zero (Finset.mem_univ t₂) (by simp [h2i])
            · exact Finset.prod_eq_zero (Finset.mem_univ t₁) (by simp [h1i])
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun (t : Fin m) (a : d) =>
          if t = t₁ ∨ t = t₂ then (if a = i then ev a else 0) else ev a)]
        have hcoord : ∀ t : Fin m,
            (∑ a : d, if t = t₁ ∨ t = t₂ then (if a = i then ev a else 0) else ev a) =
            if t = t₁ ∨ t = t₂ then ev i else 1 := fun t => by
          by_cases ht : t = t₁ ∨ t = t₂
          · simp [ht]
          · simp [ht, hev_sum]
        simp_rw [hcoord, ← Finset.prod_filter]
        have hf : Finset.univ.filter (fun t : Fin m => t = t₁ ∨ t = t₂) = {t₁, t₂} := by
          ext t; simp
        rw [hf, Finset.prod_pair hne, sq]
      rw [heq_sum]
      calc ∑ i : d, (ev i) ^ 2 = ∑ i : d, ev i * ev i := by simp_rw [sq]
        _ ≤ ∑ i : d, ev i * h := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hev_le i) (hev_nn i)
        _ = h := by rw [← Finset.sum_mul, hev_sum, one_mul]
    calc (∑ x : Fin m → d, if Function.Injective x then 0 else ∏ t : Fin m, ev (x t))
        ≤ ∑ x : Fin m → d, ∑ p : Fin m × Fin m,
            if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ p : Fin m × Fin m, ∑ x : Fin m → d,
            if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 := Finset.sum_comm
      _ ≤ ∑ p : Fin m × Fin m, if p.1 < p.2 then h else 0 := by
          refine Finset.sum_le_sum fun ⟨t₁, t₂⟩ _ => ?_
          by_cases hlt : t₁ < t₂
          · simp only [hlt, true_and, ↓reduceIte]; exact hpair t₁ t₂ hlt
          · simp [hlt]
      _ = ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card : ℝ) * h := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) ^ 2 / 2) * h := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have hcard2 : 2 * (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card ≤ m * m := by
            have hdisj : Disjoint
                (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
                (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
              rw [Finset.disjoint_left]; intro p h1 h2
              exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hsym : (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card =
                (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card :=
              Finset.card_bij (fun p _ => (p.2, p.1)) (fun _ hp => by simpa using hp)
                (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl) (fun ⟨a, b⟩ hp => ⟨(b, a), by simpa using hp, rfl⟩)
            have hsub : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
                Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card ≤ m * m :=
              (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
            rw [Finset.card_union_of_disjoint hdisj, hsym, ← two_mul] at hsub
            exact hsub
          have hcast : (2 : ℝ) * ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card : ℝ) ≤
              (m : ℝ) * (m : ℝ) := by exact_mod_cast hcard2
          nlinarith
      _ = (m : ℝ) ^ 2 * h / 2 := by ring
  rw [htr_QW_eq, htr_QV_eq] at htn_bound
  linarith

/-- **Lemma I.3 in a real eigenbasis (`lem:sym-transfer`, `app_pool_lower.tex` L72–76):**
    For any real mixed state `ρ` (`IsRealMatrix ρ.m`) with `h = ‖ρ.m‖`:
    1. Every sample `|ψ_s⟩ = realRandPhaseKet ρ hreal s` is a genuine REAL pure state (`IsRealKet`).
    2. Every Hermitian contraction `A` (`‖A.mat‖ ≤ 1`) has exact mean `Tr(ρ A)` and variance `≤ 2 h`.
    3. For ANY adaptive batch protocol `P` consuming at most `m` copies on every transcript, the
       averaged transcript distribution under `|ψ_s⟩^{⊗ m}` is within TV distance
       `(1/2) m^2 h + (exp(m^2 h / 2) - 1)` of `transcriptLaw P (symSupply ρ)`. -/
theorem lem_sym_transfer_real {d Out : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (ρ : MState d) (hreal : IsRealMatrix ρ.m)
    (P : AdaptiveBatchProtocol d Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m) :
    let h := ‖ρ.m‖
    (∀ s : d → Bool, IsRealKet (realRandPhaseKet ρ hreal s)) ∧
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    tvDist (ensembleTranscriptLaw P (ProbDistribution.uniform (α := d → Bool)) (realRandPhaseKet ρ hreal))
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)) ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  refine ⟨realRandPhaseKet_isReal ρ hreal, fun A hA => realRandPhaseKet_exp_val_mean_var ρ hreal A hA, ?_⟩
  have htn := realRandPhaseKet_moment_traceNorm m ρ hreal
  have htr := sym_transfer_of_moment_traceNorm ρ (ProbDistribution.uniform (α := d → Bool))
    (realRandPhaseKet ρ hreal) P hle
  have hZ : symPartition m ρ ≤ Real.exp ((m : ℝ) ^ 2 * h / 2) :=
    (sym_cycle_count_bound m ρ).2.1.trans (sym_cycle_count_bound m ρ).2.2
  linarith

end RealSymTransfer

/-! ## Section 2.3: Exact Symmetric Likelihood (`eq:one-j`), `sym_hs_moment` (`eq:sym-hs`), & Circle Average (`eq:linear-rest`) -/

section SymmetricMoments

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Exact square root of the symmetric state `ω = symState k ρ`:
    `ω^{1/2} = (Z_k(ρ))^{-1/2} √(k!) Π_k (ρ^{1/2})^{⊗ k}` — works without inverting `ω`! -/
lemma symState_sqrt_mat (k : ℕ) (ρ : MState d) :
    (symState k ρ).M.sqrt.mat =
      ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k) : ℝ) •
        ((symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)) := by
  have hZ1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
  have hZ_pos : 0 < symPartition k ρ := by linarith
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let c : ℝ := (Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)
  have hc_nn : 0 ≤ c := by positivity
  let sqrtk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)
  let qrtk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.sqrt.mat)
  have hpiProd_mul : ∀ A B : Matrix d d ℂ,
      Matrix.piProd (fun _ : Fin k => A) * Matrix.piProd (fun _ : Fin k => B) =
        Matrix.piProd (fun _ : Fin k => A * B) := by
    intro A B; ext a b
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t w => A (a t) w * B w (b t))).symm
  have hsqrtk_sq : sqrtk * sqrtk = (ρ ⊗ᴹ^ k).m := by
    dsimp only [sqrtk]; rw [hpiProd_mul, HermitianMat.sqrt_sq ρ.nonneg]; rfl
  have hqrtk_sq : qrtk * qrtk = sqrtk := by
    dsimp only [qrtk, sqrtk]; rw [hpiProd_mul, HermitianMat.sqrt_sq (HermitianMat.sqrt_nonneg _)]
  have hqrtk_H : qrtkᴴ = qrtk := by
    ext a b; simp only [qrtk, Matrix.conjTranspose_apply, Matrix.piProd, Matrix.of_apply,
      RCLike.star_def, map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h := congrFun₂ ρ.M.sqrt.sqrt.H.eq (a t) (b t)
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h
  have hsqrtk_H : sqrtkᴴ = sqrtk := by
    rw [← hqrtk_sq, Matrix.conjTranspose_mul, hqrtk_H]
  have hcomm : (symProj (d := d) k).mat * sqrtk = sqrtk * (symProj (d := d) k).mat :=
    symProj_comm_piProd k ρ.M.sqrt.mat
  have hcomm_q : (symProj (d := d) k).mat * qrtk = qrtk * (symProj (d := d) k).mat :=
    symProj_comm_piProd k ρ.M.sqrt.sqrt.mat
  let Bmat : Matrix (Fin k → d) (Fin k → d) ℂ := c • ((symProj (d := d) k).mat * sqrtk)
  have hB_H : Bmat.IsHermitian := by
    change Bmatᴴ = Bmat
    dsimp only [Bmat]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, hsqrtk_H,
      (symProj (d := d) k).H.eq, hcomm]
  let B : HermitianMat (Fin k → d) ℂ := ⟨Bmat, hB_H⟩
  have hB_nn : 0 ≤ B := by
    rw [HermitianMat.zero_le_iff]
    have hfac : B.mat = c • (((symProj (d := d) k).mat * qrtk) * ((symProj (d := d) k).mat * qrtk)ᴴ) := by
      change c • ((symProj (d := d) k).mat * sqrtk) = _
      congr 1
      calc (symProj (d := d) k).mat * sqrtk
          = ((symProj (d := d) k).mat * (symProj (d := d) k).mat) * (qrtk * qrtk) := by
              rw [symProj_idem, hqrtk_sq]
        _ = (symProj (d := d) k).mat * ((symProj (d := d) k).mat * qrtk) * qrtk := by
              simp only [Matrix.mul_assoc]
        _ = (symProj (d := d) k).mat * (qrtk * (symProj (d := d) k).mat) * qrtk := by
              rw [hcomm_q]
        _ = ((symProj (d := d) k).mat * qrtk) * (qrtk * (symProj (d := d) k).mat) := by
              conv_rhs => rw [← hcomm_q]
              simp only [Matrix.mul_assoc]
        _ = ((symProj (d := d) k).mat * qrtk) * ((symProj (d := d) k).mat * qrtk)ᴴ := by
              rw [Matrix.conjTranspose_mul, hqrtk_H, (symProj (d := d) k).H.eq]
    rw [hfac]
    have hpsd_mul : (((symProj (d := d) k).mat * qrtk) * ((symProj (d := d) k).mat * qrtk)ᴴ).PosSemidef := by
      nth_rw 1 [← Matrix.conjTranspose_conjTranspose ((symProj (d := d) k).mat * qrtk)]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hpsd_mul.smul hc_nn
  have hB_sq : B.mat * B.mat = (symState k ρ).m := by
    change (c • ((symProj (d := d) k).mat * sqrtk)) * (c • ((symProj (d := d) k).mat * sqrtk)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcc : c * c = (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
      dsimp only [c]
      calc (Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k) *
            ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k))
          = ((Real.sqrt (symPartition k ρ)) * (Real.sqrt (symPartition k ρ)))⁻¹ *
            (Real.sqrt (Nat.factorial k) * Real.sqrt (Nat.factorial k)) := by rw [mul_inv]; ring
        _ = (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
            rw [Real.mul_self_sqrt hZ_pos.le, Real.mul_self_sqrt hfac_pos.le]
    have hmat_sq : ((symProj (d := d) k).mat * sqrtk) * ((symProj (d := d) k).mat * sqrtk) =
        (symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m := by
      calc ((symProj (d := d) k).mat * sqrtk) * ((symProj (d := d) k).mat * sqrtk)
          = (symProj (d := d) k).mat * (sqrtk * (symProj (d := d) k).mat) * sqrtk := by
            simp only [Matrix.mul_assoc]
        _ = ((symProj (d := d) k).mat * (symProj (d := d) k).mat) * (sqrtk * sqrtk) := by
            rw [← hcomm]; simp only [Matrix.mul_assoc]
        _ = (symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m := by rw [symProj_idem, hsqrtk_sq]
    rw [hcc, hmat_sq]
    ext a b
    simp only [symState, MState.m, symWeight_mat, HermitianMat.mat_smul, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  have huniq := hermitian_sqrt_eq_of_nonneg_of_sq_eq (symState k ρ).M B hB_nn hB_sq
  exact congrArg HermitianMat.mat huniq

/-- Preconditioned perturbation operator `J = R^{-1/2} G R^{-1/2}` (`app_pool_lower.tex` L112). -/
def relPerturbOp (R G : HermitianMat d ℂ) : HermitianMat d ℂ :=
  G.conj (R⁻¹.sqrt.mat)

lemma relPerturbOp_norm_le (R G : HermitianMat d ℂ) {c : ℝ} (hc : 0 < c)
    (hR : c • (1 : HermitianMat d ℂ) ≤ R) (hG : ‖G.mat‖ ≤ 1) :
    ‖(relPerturbOp R G).mat‖ ≤ c⁻¹ := by
  have h1 : ‖R⁻¹.sqrt.mat‖ ≤ Real.sqrt c⁻¹ := hermitian_invSqrt_norm_le R hc hR
  have hH : ‖R⁻¹.sqrt.matᴴ‖ ≤ Real.sqrt c⁻¹ := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  change ‖R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.matᴴ‖ ≤ c⁻¹
  calc ‖R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.matᴴ‖
      ≤ ‖R⁻¹.sqrt.mat * G.mat‖ * ‖R⁻¹.sqrt.matᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖R⁻¹.sqrt.mat‖ * ‖G.mat‖) * ‖R⁻¹.sqrt.matᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (Real.sqrt c⁻¹ * 1) * Real.sqrt c⁻¹ :=
        mul_le_mul (mul_le_mul h1 hG (norm_nonneg _) (Real.sqrt_nonneg _)) hH
          (norm_nonneg _) (by positivity)
    _ = c⁻¹ := by rw [mul_one, Real.mul_self_sqrt (inv_nonneg.mpr hc.le)]

lemma relPerturbOp_trace_zero {D : ℝ} (hD : 0 < D) (ρ : MState d) (R G : HermitianMat d ℂ)
    (hρR : R.mat = (D : ℂ) • ρ.m) (hR_pd : R.mat.PosDef) (hG_tr : G.trace = 0) :
    ρ.exp_val (relPerturbOp R G) = 0 := by
  change (ρ.m * (R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.matᴴ)).trace.re = 0
  have hρ_eq : ρ.m = ((D⁻¹ : ℝ) : ℂ) • R.mat := by
    rw [hρR, smul_smul]; push_cast; rw [inv_mul_cancel₀ (by exact_mod_cast hD.ne'), one_smul]
  rw [hρ_eq, R⁻¹.sqrt.H.eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hR_eq : R.mat = R.sqrt.mat * R.sqrt.mat := (HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hR_pd.posSemidef)).symm
  have htr : (R.mat * (R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.mat)).trace = G.mat.trace := by
    rw [hR_eq]
    calc (R.sqrt.mat * R.sqrt.mat * (R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.mat)).trace
        = (R.sqrt.mat * (R.sqrt.mat * R⁻¹.sqrt.mat) * G.mat * R⁻¹.sqrt.mat).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R⁻¹.sqrt.mat * R.sqrt.mat * G.mat).trace := by
          rw [sqrt_mul_inv_sqrt hR_pd, Matrix.mul_one, Matrix.trace_mul_cycle]
      _ = G.mat.trace := by rw [inv_sqrt_mul_sqrt hR_pd, Matrix.one_mul]
  rw [htr]
  have hre : G.mat.trace.re = 0 := hG_tr
  rw [hre, mul_zero]

lemma relPerturbOp_conj_eq {D t : ℝ} (hD : 0 < D) (ρ ρ' : MState d) (R G : HermitianMat d ℂ)
    (hρR : R.mat = (D : ℂ) • ρ.m) (hR_pd : R.mat.PosDef)
    (hρ' : ρ'.m = ρ.m + ((t / D : ℝ) : ℂ) • G.mat) :
    ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + (t : ℂ) • (relPerturbOp R G).mat) * ρ.M.sqrt.mat = ρ'.m := by
  have hρ_sqrt : ρ.M.sqrt.mat = (Real.sqrt D⁻¹ : ℝ) • R.sqrt.mat := by
    have hR_nn : 0 ≤ R := HermitianMat.zero_le_iff.mpr hR_pd.posSemidef
    have hB_nn : 0 ≤ (Real.sqrt D⁻¹ : ℝ) • R.sqrt :=
      smul_nonneg (Real.sqrt_nonneg _) (HermitianMat.sqrt_nonneg _)
    have hB_sq : ((Real.sqrt D⁻¹ : ℝ) • R.sqrt).mat * ((Real.sqrt D⁻¹ : ℝ) • R.sqrt).mat = ρ.m := by
      rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt (inv_nonneg.mpr hD.le), HermitianMat.sqrt_sq hR_nn, hρR]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hD.ne', Complex.ofReal_one, one_mul]
    exact congrArg HermitianMat.mat (hermitian_sqrt_eq_of_nonneg_of_sq_eq ρ.M _ hB_nn hB_sq)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, HermitianMat.sqrt_sq ρ.nonneg]
  rw [hρ']
  congr 1
  rw [hρ_sqrt, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (inv_nonneg.mpr hD.le)]
  -- Reassociate and cancel `R^{1/2} R^{-1/2} = 1`!
  have hmid : R.sqrt.mat * (relPerturbOp R G).mat * R.sqrt.mat = G.mat := by
    change R.sqrt.mat * (R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.matᴴ) * R.sqrt.mat = G.mat
    rw [R⁻¹.sqrt.H.eq]
    calc R.sqrt.mat * (R⁻¹.sqrt.mat * G.mat * R⁻¹.sqrt.mat) * R.sqrt.mat
        = (R.sqrt.mat * R⁻¹.sqrt.mat) * G.mat * (R⁻¹.sqrt.mat * R.sqrt.mat) := by simp only [Matrix.mul_assoc]
      _ = G.mat := by rw [sqrt_mul_inv_sqrt hR_pd, inv_sqrt_mul_sqrt hR_pd, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.smul_mul, hmid]
  ext a b
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_inv]
  ring

/-- Complex tensor perturbation `T(w) = (I + w J)^{⊗ k}` (`app_pool_lower.tex` L119, L127). -/
def tensorPerturb (k : ℕ) (J : HermitianMat d ℂ) (w : ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + w • J.mat)

/-- Hermitian real tensor perturbation `T(t) = (I + t J)^{⊗ k}` for real `t`. -/
def tensorPerturbHerm (k : ℕ) (J : HermitianMat d ℂ) (t : ℝ) : HermitianMat (Fin k → d) ℂ :=
  ⟨tensorPerturb k J (t : ℂ), by
    apply Matrix.IsHermitian.piProd; intro _
    change ((1 : Matrix d d ℂ) + (t : ℂ) • J.mat)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, J.H.eq]⟩

/-- Degree-`a` coefficient `C_a = ∑_{|S| = a} ⨂_{b ∈ S} J^{(b)}` of `(I + w J)^{⊗ k}`. -/
def tensorPerturbCoeff (k : ℕ) (J : HermitianMat d ℂ) (a : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
    Matrix.piProd (fun b : Fin k => if b ∈ S then J.mat else (1 : Matrix d d ℂ))

def tensorPerturbCoeffHerm (k : ℕ) (J : HermitianMat d ℂ) (a : ℕ) : HermitianMat (Fin k → d) ℂ :=
  ⟨tensorPerturbCoeff k J a, by
    change (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
      Matrix.piProd (fun b : Fin k => if b ∈ S then J.mat else 1))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact Matrix.IsHermitian.piProd (fun b => by split_ifs; exact J.H; exact Matrix.isHermitian_one)⟩

/-- Single-site operator `J^{(b)}` acting as `J` on copy `b` and `I` on all other copies. -/
def singleSiteHerm (k : ℕ) (b : Fin k) (J : HermitianMat d ℂ) : HermitianMat (Fin k → d) ℂ :=
  ⟨Matrix.piProd (fun c : Fin k => if c = b then J.mat else (1 : Matrix d d ℂ)),
    Matrix.IsHermitian.piProd (fun c => by split_ifs; exact J.H; exact Matrix.isHermitian_one)⟩

/-- Linear part `U_j = t ∑_{b=1}^k J^{(b)}` (`eq:one-j`). -/
def tensorLinearOp (k : ℕ) (J : HermitianMat d ℂ) (t : ℝ) : HermitianMat (Fin k → d) ℂ :=
  t • ∑ b : Fin k, singleSiteHerm k b J

/-- Higher-order part `V_j = ∑_{a=2}^k t^a C_a` (`eq:one-j`). -/
def tensorHigherOp (k : ℕ) (J : HermitianMat d ℂ) (t : ℝ) : HermitianMat (Fin k → d) ℂ :=
  ∑ a ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun a => 2 ≤ a.val),
    (t ^ a.val) • tensorPerturbCoeffHerm k J a.val

omit [Fintype d] in
lemma tensorPerturbCoeff_zero (k : ℕ) (J : HermitianMat d ℂ) :
    tensorPerturbCoeffHerm k J 0 = 1 := by
  ext x y
  change (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard 0,
    Matrix.piProd (fun b : Fin k => if b ∈ S then J.mat else 1)) x y =
    (1 : Matrix (Fin k → d) (Fin k → d) ℂ) x y
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [Matrix.piProd, Matrix.of_apply, Finset.notMem_empty, ↓reduceIte, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨b, hb⟩ : ∃ b, x b ≠ y b := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

omit [Fintype d] in
lemma tensorPerturbCoeff_one (k : ℕ) (J : HermitianMat d ℂ) :
    tensorPerturbCoeffHerm k J 1 = ∑ b : Fin k, singleSiteHerm k b J := by
  ext x y
  rw [HermitianMat.mat_finset_sum]
  change (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard 1,
    Matrix.piProd (fun c : Fin k => if c ∈ S then J.mat else 1)) x y = _
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp only [Matrix.sum_apply, Function.Embedding.coeFn_mk, singleSiteHerm, Finset.mem_singleton]
  rfl

omit [Fintype d] in
lemma tensorPerturb_eq_sum (k : ℕ) (J : HermitianMat d ℂ) (w : ℂ) :
    tensorPerturb k J w =
      ∑ a : Fin (k + 1), (w ^ a.val) • tensorPerturbCoeff k J a.val := by
  ext x y
  simp only [tensorPerturb, Matrix.piProd, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, tensorPerturbCoeff, smul_eq_mul]
  have hexp : ∏ b : Fin k, ((1 : Matrix d d ℂ) (x b) (y b) + w * J.mat (x b) (y b)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        w ^ S.card * ∏ b : Fin k, (if b ∈ S then J.mat else (1 : Matrix d d ℂ)) (x b) (y b) := by
    have hcomm : ∏ b : Fin k, ((1 : Matrix d d ℂ) (x b) (y b) + w * J.mat (x b) (y b)) =
        ∏ b : Fin k, (w * J.mat (x b) (y b) + (1 : Matrix d d ℂ) (x b) (y b)) :=
      Finset.prod_congr rfl fun b _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have h1 : ∏ b ∈ S, (w * J.mat (x b) (y b)) = w ^ S.card * ∏ b ∈ S, J.mat (x b) (y b) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [h1, mul_assoc]
    congr 1
    have hsplit : (∏ b : Fin k, (if b ∈ S then J.mat else (1 : Matrix d d ℂ)) (x b) (y b)) =
        (∏ b ∈ S, (if b ∈ S then J.mat else (1 : Matrix d d ℂ)) (x b) (y b)) *
        (∏ b ∈ Finset.univ \ S, (if b ∈ S then J.mat else (1 : Matrix d d ℂ)) (x b) (y b)) := by
      have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)
      rw [← Finset.prod_union disjoint_sdiff_self_right, hunion]
    rw [hsplit]
    congr 1
    · exact Finset.prod_congr rfl fun b hb => by rw [ite_eq_left hb]
    · exact Finset.prod_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_sdiff.mp hb).2]
  rw [hexp]
  -- Group `S ∈ powerset univ` by `a := ⟨S.card, ...⟩ : Fin (k + 1)`!
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)).powerset)
    (t := (Finset.univ : Finset (Fin (k + 1))))
    (g := fun S : Finset (Fin k) =>
      if h : S.card < k + 1 then ⟨S.card, h⟩ else ⟨0, Nat.zero_lt_succ k⟩)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfib : (Finset.univ : Finset (Fin k)).powerset.filter
      (fun S => (if h : S.card < k + 1 then (⟨S.card, h⟩ : Fin (k + 1)) else ⟨0, Nat.zero_lt_succ k⟩) = a) =
      (Finset.univ : Finset (Fin k)).powersetCard a.val := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    have hlt : S.card < k + 1 := Nat.lt_succ_of_le
      ((Finset.card_le_card (Finset.subset_univ S)).trans_eq (by simp))
    rw [dite_eq_left hlt]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

omit [Fintype d] in
/-- Exact split `T(t) = 1 + U_j + V_j` (`eq:one-j`). -/
lemma tensorPerturbHerm_split (k : ℕ) (J : HermitianMat d ℂ) (t : ℝ) :
    tensorPerturbHerm k J t = 1 + tensorLinearOp k J t + tensorHigherOp k J t := by
  ext x y
  have hmat : (tensorPerturbHerm k J t).mat =
      ∑ a : Fin (k + 1), (((t : ℝ) ^ a.val : ℝ) : ℂ) • (tensorPerturbCoeffHerm k J a.val).mat := by
    change tensorPerturb k J (t : ℂ) = _
    rw [tensorPerturb_eq_sum]
    refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
  rw [HermitianMat.mat_add, HermitianMat.mat_add, hmat]
  cases k with
  | zero =>
    have h0 : (∑ a : Fin 1, (((t : ℝ) ^ a.val : ℝ) : ℂ) • (tensorPerturbCoeffHerm 0 J a.val).mat) =
        (1 : HermitianMat (Fin 0 → d) ℂ).mat := by
      rw [Fin.sum_univ_one]
      simp [tensorPerturbCoeff_zero]
    have hU : (tensorLinearOp 0 J t).mat = 0 := by simp [tensorLinearOp]
    have hV : (tensorHigherOp 0 J t).mat = 0 := by
      simp [tensorHigherOp]
    rw [h0, hU, hV, add_zero, add_zero]
  | succ k' =>
    have hsplit : ∑ a : Fin (k' + 2), (((t : ℝ) ^ a.val : ℝ) : ℂ) • (tensorPerturbCoeffHerm (k' + 1) J a.val).mat =
        (1 : HermitianMat (Fin (k' + 1) → d) ℂ).mat + (tensorLinearOp (k' + 1) J t).mat +
          (tensorHigherOp (k' + 1) J t).mat := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Complex.ofReal_one, one_smul, tensorPerturbCoeff_zero,
        Fin.val_succ, zero_add, pow_one, tensorPerturbCoeff_one]
      have hlin : ((t : ℝ) : ℂ) • (∑ b : Fin (k' + 1), singleSiteHerm (k' + 1) b J).mat =
          (tensorLinearOp (k' + 1) J t).mat := by
        ext a b
        simp only [tensorLinearOp, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hlin, ← add_assoc]
      congr 1
      unfold tensorHigherOp
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_bij (fun (a : Fin k') _ => a.succ.succ)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h))
        (fun b hb => ?_) (fun a _ => ?_)
      · have hge : 2 ≤ b.val := (Finset.mem_filter.mp hb).2
        refine ⟨⟨b.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · ext u v
        simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rfl
    rw [hsplit]

omit [Fintype d] in
lemma tensorHigherOp_one_eq_zero (J : HermitianMat d ℂ) (t : ℝ) :
    tensorHigherOp 1 J t = 0 := by
  unfold tensorHigherOp
  have hf : (Finset.univ : Finset (Fin 2)).filter (fun a => 2 ≤ a.val) = ∅ := by
    ext a; fin_cases a <;> simp
  rw [hf, Finset.sum_empty]

lemma symPartition_one_eq_one (ρ : MState d) : symPartition 1 ρ = 1 := by
  have h1 : symWeight 1 ρ = (ρ ⊗ᴹ^ 1).M := by
    ext x y
    rw [symWeight_mat_eq_sum]
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Equiv.ext fun i => Subsingleton.elim _ _
    rw [hcard, Finset.sum_singleton, permMat_one, Matrix.one_mul]
    rfl
  unfold symPartition
  rw [h1]
  exact (ρ ⊗ᴹ^ 1).tr

/-- Core symmetric-subspace conjugation identity (without inverting `ω`):
    `ω^{1/2} T(w) ω^{1/2} = (k! / Z_k(ρ)) Π_k (ρ^{1/2} (I + w J) ρ^{1/2})^{⊗ k}`. -/
lemma symState_sqrt_conj_tensorPerturb (k : ℕ) (ρ : MState d) (J : HermitianMat d ℂ) (w : ℂ) :
    (symState k ρ).M.sqrt.mat * tensorPerturb k J w * (symState k ρ).M.sqrt.mat =
      ((symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) : ℝ) •
        ((symProj (d := d) k).mat *
          Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + w • J.mat) * ρ.M.sqrt.mat)) := by
  have hZ1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
  have hZ_pos : 0 < symPartition k ρ := by linarith
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let c : ℝ := (Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)
  let sqrtk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)
  have hpiProd_mul : ∀ A B : Matrix d d ℂ,
      Matrix.piProd (fun _ : Fin k => A) * Matrix.piProd (fun _ : Fin k => B) =
        Matrix.piProd (fun _ : Fin k => A * B) := by
    intro A B; ext a b
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t u => A (a t) u * B u (b t))).symm
  rw [symState_sqrt_mat k ρ]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcc : c * c = (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
    dsimp only [c]
    calc (Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k) *
          ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k))
        = ((Real.sqrt (symPartition k ρ)) * (Real.sqrt (symPartition k ρ)))⁻¹ *
          (Real.sqrt (Nat.factorial k) * Real.sqrt (Nat.factorial k)) := by rw [mul_inv]; ring
      _ = (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
          rw [Real.mul_self_sqrt hZ_pos.le, Real.mul_self_sqrt hfac_pos.le]
  rw [show ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)) *
      ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)) =
      (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) from hcc]
  congr 1
  dsimp only [tensorPerturb, sqrtk]
  calc (symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) *
        Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + w • J.mat) *
        ((symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat))
      = (symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) *
          (Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + w • J.mat) * (symProj (d := d) k).mat) *
          Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) := by
        simp only [Matrix.mul_assoc]
    _ = (symProj (d := d) k).mat * (Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) * (symProj (d := d) k).mat) *
          Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + w • J.mat) *
          Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) := by
        rw [← symProj_comm_piProd k ((1 : Matrix d d ℂ) + w • J.mat)]
        simp only [Matrix.mul_assoc]
    _ = ((symProj (d := d) k).mat * (symProj (d := d) k).mat) *
          (Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat) *
            Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + w • J.mat) *
            Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)) := by
        rw [← symProj_comm_piProd k ρ.M.sqrt.mat]
        simp only [Matrix.mul_assoc]
    _ = (symProj (d := d) k).mat *
          Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + w • J.mat) * ρ.M.sqrt.mat) := by
        rw [symProj_idem k]
        congr 1
        rw [hpiProd_mul, hpiProd_mul]

/-- **Exact symmetric-subspace likelihood ratio (`eq:one-j`, `app_pool_lower.tex` L117–124):**
    When `ρ.M.sqrt.mat * (1 + t • J.mat) * ρ.M.sqrt.mat = ρ'.m`, the symmetric states satisfy:
    1. `ω^{1/2} T(t) ω^{1/2} = z • ω'` where `z = Z_k(ρ') / Z_k(ρ) = Tr(ω T(t))`,
    2. For every PSD effect `E` with `p = Tr(ω E) > 0` and outcome state `A = outcomeState ω E hE hp`,
       `Tr(ω' E) / Tr(ω E) = Tr(A T(t)) / z`. -/
theorem sym_likelihood_ratio (k : ℕ) (ρ ρ' : MState d) (J : HermitianMat d ℂ) (t : ℝ)
    (hconj : ρ.M.sqrt.mat * ((1 : Matrix d d ℂ) + (t : ℂ) • J.mat) * ρ.M.sqrt.mat = ρ'.m) :
    let ω := symState k ρ
    let ω' := symState k ρ'
    let z := symPartition k ρ' / symPartition k ρ
    ω.M.sqrt.mat * (tensorPerturbHerm k J t).mat * ω.M.sqrt.mat = z • ω'.m ∧
    ω.exp_val (tensorPerturbHerm k J t) = z ∧
    ∀ (E : HermitianMat (Fin k → d) ℂ) (hE : 0 ≤ E) (hp : 0 < ω.exp_val E),
      ω'.exp_val E / ω.exp_val E =
        (outcomeState ω E hE hp).exp_val (tensorPerturbHerm k J t) / z := by
  intro ω ω' z
  have hZ_pos : 0 < symPartition k ρ := by linarith [(sym_cycle_count_bound k ρ).1]
  have hZ'_pos : 0 < symPartition k ρ' := by linarith [(sym_cycle_count_bound k ρ').1]
  have hz_pos : 0 < z := div_pos hZ'_pos hZ_pos
  have hconj_k : ω.M.sqrt.mat * (tensorPerturbHerm k J t).mat * ω.M.sqrt.mat = z • ω'.m := by
    change (symState k ρ).M.sqrt.mat * tensorPerturb k J (t : ℂ) * (symState k ρ).M.sqrt.mat = _
    rw [symState_sqrt_conj_tensorPerturb k ρ J (t : ℂ)]
    simp_rw [hconj]
    have hpi : Matrix.piProd (fun _ : Fin k => ρ'.m) = (ρ' ⊗ᴹ^ k).m := rfl
    rw [hpi]
    ext a b
    simp only [ω', z, symState, MState.m, symWeight_mat, HermitianMat.mat_smul,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hZ'_ne : (symPartition k ρ' : ℂ) ≠ 0 := by exact_mod_cast hZ'_pos.ne'
    have hZ_ne : (symPartition k ρ : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    push_cast
    field_simp [hZ'_ne, hZ_ne]
  have hexp_z : ω.exp_val (tensorPerturbHerm k J t) = z := by
    change (ω.M.mat * (tensorPerturbHerm k J t).mat).trace.re = z
    rw [← HermitianMat.sqrt_sq ω.nonneg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      hconj_k, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have htr : ω'.m.trace.re = 1 := ω'.tr
    rw [htr, mul_one]
  refine ⟨hconj_k, hexp_z, fun E hE hp => ?_⟩
  have hA : (outcomeState ω E hE hp).exp_val (tensorPerturbHerm k J t) =
      (ω.exp_val E)⁻¹ * (z * ω'.exp_val E) := by
    change ((outcomeState ω E hE hp).m * (tensorPerturbHerm k J t).mat).trace.re = _
    simp only [outcomeState, MState.m, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
      ω.M.sqrt.H.eq, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    congr 1
    calc (ω.M.sqrt.mat * E.mat * ω.M.sqrt.mat * (tensorPerturbHerm k J t).mat).trace.re
        = (E.mat * (ω.M.sqrt.mat * (tensorPerturbHerm k J t).mat * ω.M.sqrt.mat)).trace.re := by
          congr 1
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (E.mat * (z • ω'.m)).trace.re := by rw [hconj_k]
      _ = z * ω'.exp_val E := by
          rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
            Matrix.trace_mul_comm]
          rfl
  rw [hA]
  field_simp [hp.ne', hz_pos.ne']

/-- **Symmetric Hilbert-Schmidt moment (`eq:sym-hs`, `app_pool_lower.tex` L126–133):**
    For any `w : ℂ` (`‖w‖ ≤ 2`) and Hermitian `J` with `Tr(ρ J) = 0` and `‖J.mat‖ ≤ 2`,
    `Re Tr(ω T(w)† T(w)) ≤ (1 + 4 ‖w‖^2)^k * exp(25 k^2 ‖ρ‖ / 2)`. -/
theorem sym_hs_moment (k : ℕ) (ρ : MState d) (J : HermitianMat d ℂ) (w : ℂ)
    (hJ_tr : ρ.exp_val J = 0) (hJ_norm : ‖J.mat‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ((symState k ρ).m * ((tensorPerturb k J w)ᴴ * tensorPerturb k J w)).trace.re ≤
      (1 + 4 * ‖w‖ ^ 2) ^ k * Real.exp (25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
  let M : Matrix d d ℂ := ((1 : Matrix d d ℂ) + w • J.mat) * ρ.M.sqrt.mat
  let C_mat : Matrix d d ℂ := Mᴴ * M
  have hC_H : C_mat.IsHermitian := by
    change (Mᴴ * M)ᴴ = Mᴴ * M; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hC_psd : C_mat.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hC_eq : C_mat = ρ.M.sqrt.mat * (((1 : Matrix d d ℂ) + star w • J.mat) *
      ((1 : Matrix d d ℂ) + w • J.mat)) * ρ.M.sqrt.mat := by
    dsimp only [C_mat, M]
    rw [Matrix.conjTranspose_mul, ρ.M.sqrt.H.eq, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, J.H.eq]
    simp only [Matrix.mul_assoc]
  -- Compute `b = Tr(C_mat) = 1 + ‖w‖^2 Tr(ρ J^2) ∈ [1, 1 + 4 ‖w‖^2]`.
  let b : ℝ := C_mat.trace.re
  have hb_eq : b = 1 + ‖w‖ ^ 2 * ρ.exp_val (J ^ 2) := by
    dsimp only [b]
    rw [hC_eq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, HermitianMat.sqrt_sq ρ.nonneg]
    have hexp : ((1 : Matrix d d ℂ) + star w • J.mat) * ((1 : Matrix d d ℂ) + w • J.mat) =
        1 + (star w + w) • J.mat + ((‖w‖ ^ 2 : ℝ) : ℂ) • (J ^ 2).mat := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, HermitianMat.mat_pow, sq]
      have hww : w * star w = ((‖w‖ * ‖w‖ : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, sq]
      rw [hww, ← add_assoc, add_assoc (1 : Matrix d d ℂ), ← add_smul, add_comm (star w) w]
    rw [Matrix.mul_assoc, hexp, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re]
    have htr1 : ρ.M.mat.trace.re = 1 := ρ.tr
    have hstar_add : star w + w = ((2 * w.re : ℝ) : ℂ) := by
      rw [add_comm, RCLike.star_def, Complex.add_conj]
    have htrJ : ((star w + w) * (ρ.M.mat * J.mat).trace).re = 0 := by
      rw [hstar_add, Complex.re_ofReal_mul]
      change 2 * w.re * ρ.exp_val J = 0
      rw [hJ_tr, mul_zero]
    rw [htr1, htrJ, add_zero, Complex.re_ofReal_mul]; rfl
  have hJ2_nn : 0 ≤ ρ.exp_val (J ^ 2) := by
    refine MState.exp_val_nonneg ρ ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    nth_rw 1 [← J.H]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hJ2_le : ρ.exp_val (J ^ 2) ≤ 4 := by
    have hJ2_norm : ‖(J ^ 2).mat‖ ≤ 4 := by
      rw [HermitianMat.mat_pow, sq]
      calc ‖J.mat * J.mat‖ ≤ ‖J.mat‖ * ‖J.mat‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 2 * 2 := mul_le_mul hJ_norm hJ_norm (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hbd := (hermitian_bounds_of_opNorm_le (J ^ 2) hJ2_norm).2
    have hnn := MState.exp_val_nonneg ρ (sub_nonneg.mpr hbd)
    change 0 ≤ ⟪ρ.M, (4 : ℝ) • (1 : HermitianMat d ℂ) - J ^ 2⟫_ℝ at hnn
    rw [inner_sub_right, real_inner_smul_right, HermitianMat.inner_one, MState.tr] at hnn
    change 0 ≤ 4 * 1 - ρ.exp_val (J ^ 2) at hnn
    linarith
  have hb_ge1 : 1 ≤ b := by rw [hb_eq]; nlinarith [sq_nonneg ‖w‖]
  have hb_le : b ≤ 1 + 4 * ‖w‖ ^ 2 := by rw [hb_eq]; nlinarith [sq_nonneg ‖w‖]
  have hb_pos : 0 < b := by linarith
  -- Normalized state `C_state = b⁻¹ • C_mat`:
  let C_H : HermitianMat d ℂ := ⟨C_mat, hC_H⟩
  let C_state : MState d :=
    { M := b⁻¹ • C_H
      nonneg := smul_nonneg (inv_nonneg.mpr hb_pos.le) (HermitianMat.zero_le_iff.mpr hC_psd)
      tr := by rw [HermitianMat.trace_smul]; exact inv_mul_cancel₀ hb_pos.ne' }
  -- Bound `‖C_state.m‖ ≤ 25 * ‖ρ.m‖`:
  have hC_norm : ‖C_state.m‖ ≤ 25 * ‖ρ.m‖ := by
    have hM_norm : ‖M‖ ≤ 5 * ‖ρ.M.sqrt.mat‖ := by
      dsimp only [M]
      have h1w : ‖(1 : Matrix d d ℂ) + w • J.mat‖ ≤ 5 := by
        calc ‖(1 : Matrix d d ℂ) + w • J.mat‖
            ≤ ‖(1 : Matrix d d ℂ)‖ + ‖w • J.mat‖ := norm_add_le _ _
          _ ≤ 1 + ‖w‖ * ‖J.mat‖ := by rw [norm_smul]; linarith [matrix_one_l2_opNorm_le_one (α := d)]
          _ ≤ 1 + 2 * 2 := by nlinarith [norm_nonneg w, norm_nonneg J.mat]
          _ = 5 := by norm_num
      calc ‖((1 : Matrix d d ℂ) + w • J.mat) * ρ.M.sqrt.mat‖
          ≤ ‖(1 : Matrix d d ℂ) + w • J.mat‖ * ‖ρ.M.sqrt.mat‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 5 * ‖ρ.M.sqrt.mat‖ := mul_le_mul_of_nonneg_right h1w (norm_nonneg _)
    have hsq_norm : ‖ρ.M.sqrt.mat‖ ^ 2 = ‖ρ.m‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, ρ.M.sqrt.H.eq, HermitianMat.sqrt_sq ρ.nonneg]
      rfl
    have hCmat_norm : ‖C_mat‖ ≤ 25 * ‖ρ.m‖ := by
      dsimp only [C_mat]
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      have hsq : ‖M‖ * ‖M‖ ≤ (5 * ‖ρ.M.sqrt.mat‖) * (5 * ‖ρ.M.sqrt.mat‖) :=
        mul_le_mul hM_norm hM_norm (norm_nonneg _) (by positivity)
      nlinarith [hsq_norm]
    change ‖b⁻¹ • C_mat‖ ≤ 25 * ‖ρ.m‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos)]
    have hinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb_ge1
    calc b⁻¹ * ‖C_mat‖ ≤ 1 * ‖C_mat‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = ‖C_mat‖ := one_mul _
      _ ≤ 25 * ‖ρ.m‖ := hCmat_norm
  -- Exact trace identity: `Re Tr(ω T(w)† T(w)) = b^k * Z_k(C_state) / Z_k(ρ)`!
  have htr_exact : ((symState k ρ).m * ((tensorPerturb k J w)ᴴ * tensorPerturb k J w)).trace.re =
      b ^ k * symPartition k C_state / symPartition k ρ := by
    have hZ_pos : 0 < symPartition k ρ := by linarith [(sym_cycle_count_bound k ρ).1]
    have hT_sq : (tensorPerturb k J w)ᴴ * tensorPerturb k J w =
        Matrix.piProd (fun _ : Fin k => ((1 : Matrix d d ℂ) + star w • J.mat) *
          ((1 : Matrix d d ℂ) + w • J.mat)) := by
      have hTH : (tensorPerturb k J w)ᴴ =
          Matrix.piProd (fun _ : Fin k => (1 : Matrix d d ℂ) + star w • J.mat) := by
        ext x y
        simp only [tensorPerturb, Matrix.conjTranspose_apply, Matrix.piProd, Matrix.of_apply,
          RCLike.star_def, map_prod]
        refine Finset.prod_congr rfl fun t _ => ?_
        have h := congrFun₂ (by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
            J.H.eq] :
            ((1 : Matrix d d ℂ) + w • J.mat)ᴴ = 1 + star w • J.mat) (x t) (y t)
        exact h
      rw [hTH]
      ext x y
      simp only [Matrix.mul_apply, tensorPerturb, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun t u =>
        ((1 : Matrix d d ℂ) + star w • J.mat) (x t) u * ((1 : Matrix d d ℂ) + w • J.mat) u (y t))).symm
    have hpiProd_mul : ∀ A B : Matrix d d ℂ,
        Matrix.piProd (fun _ : Fin k => A) * Matrix.piProd (fun _ : Fin k => B) =
          Matrix.piProd (fun _ : Fin k => A * B) := by
      intro A B; ext a b
      simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun t u => A (a t) u * B u (b t))).symm
    have hsqrt_conj : (symState k ρ).M.sqrt.mat * ((tensorPerturb k J w)ᴴ * tensorPerturb k J w) *
        (symState k ρ).M.sqrt.mat =
        ((symPartition k ρ)⁻¹ * b ^ k : ℝ) • (symWeight k C_state).mat := by
      rw [symState_sqrt_mat k ρ, hT_sq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hcc : ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)) *
          ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)) =
          (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
        calc ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k)) *
              ((Real.sqrt (symPartition k ρ))⁻¹ * Real.sqrt (Nat.factorial k))
            = (Real.sqrt (symPartition k ρ) * Real.sqrt (symPartition k ρ))⁻¹ *
              (Real.sqrt (Nat.factorial k) * Real.sqrt (Nat.factorial k)) := by rw [mul_inv]; ring
          _ = (symPartition k ρ)⁻¹ * (Nat.factorial k : ℝ) := by
              rw [Real.mul_self_sqrt hZ_pos.le, Real.mul_self_sqrt hfac_pos.le]
      rw [hcc]
      let sqrtk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)
      have hmid : (symProj (d := d) k).mat * sqrtk *
            Matrix.piProd (fun _ : Fin k => ((1 : Matrix d d ℂ) + star w • J.mat) *
              ((1 : Matrix d d ℂ) + w • J.mat)) * ((symProj (d := d) k).mat * sqrtk) =
          (symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => C_mat) := by
        calc _ = (symProj (d := d) k).mat * sqrtk *
              (Matrix.piProd (fun _ : Fin k => ((1 : Matrix d d ℂ) + star w • J.mat) *
                ((1 : Matrix d d ℂ) + w • J.mat)) * (symProj (d := d) k).mat) * sqrtk := by
              simp only [Matrix.mul_assoc]
          _ = (symProj (d := d) k).mat * (sqrtk * (symProj (d := d) k).mat) *
              Matrix.piProd (fun _ : Fin k => ((1 : Matrix d d ℂ) + star w • J.mat) *
                ((1 : Matrix d d ℂ) + w • J.mat)) * sqrtk := by
              rw [← symProj_comm_piProd k]; simp only [Matrix.mul_assoc]
          _ = ((symProj (d := d) k).mat * (symProj (d := d) k).mat) *
              (sqrtk * Matrix.piProd (fun _ : Fin k => ((1 : Matrix d d ℂ) + star w • J.mat) *
                ((1 : Matrix d d ℂ) + w • J.mat)) * sqrtk) := by
              dsimp only [sqrtk]
              rw [← symProj_comm_piProd k ρ.M.sqrt.mat]; simp only [Matrix.mul_assoc]
          _ = (symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => C_mat) := by
              rw [symProj_idem k, hpiProd_mul, hpiProd_mul]; simp_rw [← hC_eq]
      rw [hmid]
      have hCk : Matrix.piProd (fun _ : Fin k => C_mat) = (b ^ k : ℝ) • (C_state ⊗ᴹ^ k).m := by
        ext x y
        simp only [C_state, C_H, MState.npow, MState.piProd, MState.m, Matrix.piProd, Matrix.of_apply,
          Matrix.smul_apply, Complex.real_smul]
        have hfac : ∀ i : Fin k, (b⁻¹ • C_H).mat (x i) (y i) = ((b⁻¹ : ℝ) : ℂ) * C_mat (x i) (y i) := by
          intro i
          change (b⁻¹ • C_H.mat) (x i) (y i) = _
          simp only [C_H, Matrix.smul_apply, Complex.real_smul]
          rfl
        change (∏ i : Fin k, C_mat (x i) (y i)) = ((b ^ k : ℝ) : ℂ) * ∏ i : Fin k, (b⁻¹ • C_H).mat (x i) (y i)
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
          mul_inv_cancel₀ hb_pos.ne', one_pow, Complex.ofReal_one, one_mul]
      rw [hCk, Matrix.mul_smul, smul_smul, symWeight_mat]
      ext a b'; simp [Matrix.smul_apply, Complex.real_smul]; ring
    change ((symState k ρ).M.mat * ((tensorPerturb k J w)ᴴ * tensorPerturb k J w)).trace.re = _
    rw [← HermitianMat.sqrt_sq (symState k ρ).nonneg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_assoc (symState k ρ).M.sqrt.mat, hsqrt_conj,
      Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    change (symPartition k ρ)⁻¹ * b ^ k * symPartition k C_state = _
    ring
  rw [htr_exact]
  have hZ_ge1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
  have hZC_le : symPartition k C_state ≤ Real.exp ((k : ℝ) ^ 2 * ‖C_state.m‖ / 2) :=
    (sym_cycle_count_bound k C_state).2.1.trans (sym_cycle_count_bound k C_state).2.2
  have hZC_le' : symPartition k C_state ≤ Real.exp (25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) :=
    hZC_le.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ)]))
  have hbk : b ^ k ≤ (1 + 4 * ‖w‖ ^ 2) ^ k :=
    pow_le_pow_left₀ hb_pos.le hb_le k
  have hnum_nn : 0 ≤ b ^ k * symPartition k C_state :=
    mul_nonneg (pow_nonneg hb_pos.le k) (by linarith [(sym_cycle_count_bound k C_state).1])
  calc b ^ k * symPartition k C_state / symPartition k ρ
      ≤ b ^ k * symPartition k C_state := div_le_self hnum_nn hZ_ge1
    _ ≤ (1 + 4 * ‖w‖ ^ 2) ^ k * Real.exp (25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) :=
        mul_le_mul hbk hZC_le' (by linarith [(sym_cycle_count_bound k C_state).1]) (by positivity)

/-- Insert value `u` at coordinate `b` into a partial tuple `z : {i : Fin k // i ≠ b} → d`. -/
def insertAt {k : ℕ} (b : Fin k) (z : {i : Fin k // i ≠ b} → d) (u : d) : Fin k → d :=
  fun i => if h : i = b then u else z ⟨i, h⟩

/-- Equivalence `(Fin k → d) ≃ d × ({i : Fin k // i ≠ b} → d)` splitting off coordinate `b`. -/
def splitCoordEquiv {k : ℕ} (b : Fin k) :
    (Fin k → d) ≃ d × ({i : Fin k // i ≠ b} → d) where
  toFun x := (x b, fun i => x i.1)
  invFun uz := insertAt b uz.2 uz.1
  left_inv x := by funext i; dsimp [insertAt]; split_ifs with h; exact h ▸ rfl; rfl
  right_inv := fun ⟨u, z⟩ => by
    refine Prod.ext (by simp [insertAt]) ?_
    funext ⟨i, hi⟩; simp [insertAt, hi]

/-- Hermitian matrix of the `b`-th single-copy marginal of `A`. -/
private def marginalStateHerm (k : ℕ) (b : Fin k) (A : MState (Fin k → d)) : HermitianMat d ℂ :=
  ⟨Matrix.of fun u v => ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z v), by
    change (Matrix.of fun u v => ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z v))ᴴ = _
    ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h := congrFun₂ A.Hermitian.eq (insertAt b z u) (insertAt b z v)
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h⟩

/-- `b`-th single-copy marginal state of a `k`-copy state `A : MState (Fin k → d)`. -/
def marginalState (k : ℕ) (b : Fin k) (A : MState (Fin k → d)) : MState d where
  M := marginalStateHerm k b A
  nonneg := by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(marginalStateHerm k b A).H, fun c => ?_⟩
    have hquad : star c ⬝ᵥ (Matrix.of (fun u v =>
          ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z v)) *ᵥ c) =
        ∑ z : {i : Fin k // i ≠ b} → d,
          star (fun x : Fin k → d => if (fun i : {i : Fin k // i ≠ b} => x i.1) = z then c (x b) else 0) ⬝ᵥ
            (A.m *ᵥ (fun x : Fin k → d => if (fun i : {i : Fin k // i ≠ b} => x i.1) = z then c (x b) else 0)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      conv_lhs =>
        arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hproj : ∀ (w : d) (z' : {i : Fin k // i ≠ b} → d),
          (fun i : {i : Fin k // i ≠ b} => insertAt b z' w i.1) = z' := fun w z' =>
        funext fun ⟨i, hi⟩ => by simp [insertAt, hi]
      have hcoord : ∀ (w : d) (z' : {i : Fin k // i ≠ b} → d), insertAt b z' w b = w := fun w z' => by
        simp [insertAt]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Equiv.sum_comp (splitCoordEquiv (d := d) b).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single z]
      · simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, hproj, hcoord, ↓reduceIte]
        rw [← Equiv.sum_comp (splitCoordEquiv (d := d) b).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single z]
        · simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, hproj, hcoord, ↓reduceIte]
        · intro z' _ hz'
          simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, hproj, hcoord, ite_eq_right hz',
            mul_zero]
        · simp
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, hproj, ite_eq_right hz', star_zero, zero_mul]
      · simp
    change 0 ≤ star c ⬝ᵥ (Matrix.of (fun u v =>
      ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z v)) *ᵥ c)
    rw [hquad]
    exact Finset.sum_nonneg fun z _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp A.psd).2 _
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (∑ u : d, ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z u)).re = 1
    have hsum : (∑ u : d, ∑ z : {i : Fin k // i ≠ b} → d, A.m (insertAt b z u) (insertAt b z u)) =
        A.m.trace := by
      have h1 : (∑ p : d × ({i : Fin k // i ≠ b} → d), A.m (insertAt b p.2 p.1) (insertAt b p.2 p.1)) =
          ∑ x : Fin k → d, A.m x x :=
        Equiv.sum_comp (splitCoordEquiv (d := d) b).symm (fun x => A.m x x)
      rw [Fintype.sum_prod_type] at h1
      exact h1
    rw [hsum]
    exact A.tr

lemma marginalState_exp_val (k : ℕ) (b : Fin k) (A : MState (Fin k → d)) (J : HermitianMat d ℂ) :
    (marginalState k b A).exp_val J = A.exp_val (singleSiteHerm k b J) := by
  change ((marginalState k b A).m * J.mat).trace.re = (A.m * (singleSiteHerm k b J).mat).trace.re
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marginalState, marginalStateHerm,
    MState.m, HermitianMat.mat_mk, singleSiteHerm, Matrix.piProd, Matrix.of_apply]
  conv_rhs => rw [← Equiv.sum_comp (splitCoordEquiv (d := d) b).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (splitCoordEquiv (d := d) b).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single z]
  · simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
    congr 1
    rw [Finset.prod_eq_single b]
    · simp [insertAt]
    · intro c _ hcb
      simp [hcb, insertAt, Matrix.one_apply]
    · simp
  · intro z' _ hz'
    simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
    obtain ⟨⟨c, hcb⟩, hc⟩ : ∃ i : {i : Fin k // i ≠ b}, z' i ≠ z i := by
      by_contra hall; push Not at hall; exact hz' (funext hall)
    have hprod0 : (∏ i : Fin k, (if i = b then J.mat else 1) (insertAt b z' v i) (insertAt b z u i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      simp [hcb, insertAt, hc]
    rw [hprod0, mul_zero]
  · simp

/-- **Linear-term star uncertainty bound (`eq:linear-rest` part 1, `app_pool_lower.tex` L150–155):**
    For any positive operator `R ≥ c_lo • 1` (`c_lo > 0`) on `HalfFilled n` and ANY `k`-copy
    state `A : MState (Fin k → HalfFilled n)`,
    `∑_{j : StarDouble n} (Tr(A U_j))^2 ≤ (3 / 4) * c_lo⁻¹ ^ 2 * k^2 * t^2 * n`. -/
theorem linear_sum_sq_le {n k : ℕ} (R : HermitianMat (HalfFilled n) ℂ) {c_lo : ℝ} (hc : 0 < c_lo)
    (hR : c_lo • (1 : HermitianMat (HalfFilled n) ℂ) ≤ R) (t : ℝ)
    (A : MState (Fin k → HalfFilled n)) :
    ∑ j : StarDouble n,
        (A.exp_val (tensorLinearOp k (relPerturbOp R (starG n j)) t)) ^ 2 ≤
      (3 / 4 : ℝ) * c_lo⁻¹ ^ 2 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) := by
  have hR_inv_norm : ‖R⁻¹.sqrt.mat‖ ≤ Real.sqrt c_lo⁻¹ := hermitian_invSqrt_norm_le R hc hR
  -- Step 1: For each copy `b : Fin k`, conjugate `marginalState k b A` by `R^{-1/2}` and apply `star_uncertainty_doubles`!
  have hsingle : ∀ b : Fin k,
      ∑ j : StarDouble n, ((marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2 ≤
        (3 / 4 : ℝ) * c_lo⁻¹ ^ 2 * (n : ℝ) := by
    intro b
    let Ab := marginalState k b A
    let B : HermitianMat (HalfFilled n) ℂ := Ab.M.conj R⁻¹.sqrt.mat
    have hB_nn : 0 ≤ B := HermitianMat.conj_nonneg R⁻¹.sqrt.mat Ab.nonneg
    have hB_tr_le : B.trace ≤ c_lo⁻¹ := by
      have hRinv_le : R⁻¹ ≤ c_lo⁻¹ • (1 : HermitianMat (HalfFilled n) ℂ) := by
        have hpd := hermitian_posDef_of_lower_bound R hc hR
        have hsq : R⁻¹.sqrt.mat * R⁻¹.sqrt.mat = R⁻¹.mat :=
          HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hpd.inv.posSemidef)
        have hnorm : ‖R⁻¹.mat‖ ≤ c_lo⁻¹ := by
          rw [← hsq]
          calc ‖R⁻¹.sqrt.mat * R⁻¹.sqrt.mat‖
              ≤ ‖R⁻¹.sqrt.mat‖ * ‖R⁻¹.sqrt.mat‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ Real.sqrt c_lo⁻¹ * Real.sqrt c_lo⁻¹ :=
                mul_le_mul hR_inv_norm hR_inv_norm (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = c_lo⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hc.le)
        exact (hermitian_bounds_of_opNorm_le R⁻¹ hnorm).2
      have htr_eq : B.trace = Ab.exp_val R⁻¹ := by
        rw [HermitianMat.trace_eq_re_trace]
        change (R⁻¹.sqrt.mat * Ab.m * R⁻¹.sqrt.matᴴ).trace.re = (Ab.m * R⁻¹.mat).trace.re
        rw [R⁻¹.sqrt.H.eq, Matrix.trace_mul_cycle]
        have hpd := hermitian_posDef_of_lower_bound R hc hR
        rw [HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hpd.inv.posSemidef),
          Matrix.trace_mul_comm]
      rw [htr_eq]
      have hnn := MState.exp_val_nonneg Ab (sub_nonneg.mpr hRinv_le)
      change 0 ≤ ⟪Ab.M, c_lo⁻¹ • (1 : HermitianMat (HalfFilled n) ℂ) - R⁻¹⟫_ℝ at hnn
      rw [inner_sub_right, real_inner_smul_right, HermitianMat.inner_one, Ab.tr] at hnn
      change 0 ≤ c_lo⁻¹ * 1 - Ab.exp_val R⁻¹ at hnn
      linarith
    have htr_nn : 0 ≤ B.trace := HermitianMat.trace_nonneg hB_nn
    have hexp_eq : ∀ j : StarDouble n, Ab.exp_val (relPerturbOp R (starG n j)) = ⟪B, starG n j⟫_ℝ := by
      intro j
      change (Ab.m * (R⁻¹.sqrt.mat * (starG n j).mat * R⁻¹.sqrt.matᴴ)).trace.re =
        ((R⁻¹.sqrt.mat * Ab.m * R⁻¹.sqrt.matᴴ) * (starG n j).mat).trace.re
      congr 1
      rw [R⁻¹.sqrt.H.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    by_cases htr0 : B.trace = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hne)
        exact (HermitianMat.trace_pos hpos).ne' htr0
      have hsum0 : ∑ j : StarDouble n, (Ab.exp_val (relPerturbOp R (starG n j))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hexp_eq j, hB0, inner_zero_left, zero_pow two_ne_zero]
      rw [hsum0]; positivity
    · have htr_pos : 0 < B.trace := lt_of_le_of_ne htr_nn (Ne.symm htr0)
      let σb : MState (HalfFilled n) :=
        { M := B.trace⁻¹ • B
          nonneg := smul_nonneg (inv_nonneg.mpr htr_pos.le) hB_nn
          tr := by rw [HermitianMat.trace_smul]; exact inv_mul_cancel₀ htr_pos.ne' }
      have hsc : ∀ j : StarDouble n, Ab.exp_val (relPerturbOp R (starG n j)) =
          B.trace * σb.exp_val (starG n j) := fun j => by
        rw [hexp_eq j]
        change ⟪B, starG n j⟫_ℝ = B.trace * ⟪B.trace⁻¹ • B, starG n j⟫_ℝ
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ htr_pos.ne', one_mul]
      change ∑ j : StarDouble n, (Ab.exp_val (relPerturbOp R (starG n j))) ^ 2 ≤ _
      simp_rw [hsc, mul_pow]
      rw [← Finset.mul_sum]
      have hunc := star_uncertainty_doubles σb
      have htr_sq : B.trace ^ 2 ≤ c_lo⁻¹ ^ 2 := by nlinarith
      calc B.trace ^ 2 * ∑ j : StarDouble n, (σb.exp_val (starG n j)) ^ 2
          ≤ c_lo⁻¹ ^ 2 * ((3 / 4 : ℝ) * (n : ℝ)) :=
            mul_le_mul htr_sq hunc (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (3 / 4 : ℝ) * c_lo⁻¹ ^ 2 * (n : ℝ) := by ring
  -- Step 2: Expand `A.exp_val (tensorLinearOp k J_j t) = t * ∑_b (marginalState k b A).exp_val J_j`
  -- and apply Cauchy-Schwarz over `b : Fin k`!
  have hlin : ∀ j : StarDouble n,
      A.exp_val (tensorLinearOp k (relPerturbOp R (starG n j)) t) =
        t * ∑ b : Fin k, (marginalState k b A).exp_val (relPerturbOp R (starG n j)) := by
    intro j
    change ⟪A.M, t • ∑ b : Fin k, singleSiteHerm k b (relPerturbOp R (starG n j))⟫_ℝ = _
    rw [real_inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun b _ => (marginalState_exp_val k b A _).symm
  simp_rw [hlin, mul_pow, ← Finset.mul_sum]
  have hcs_sum : ∑ j : StarDouble n, (∑ b : Fin k, (marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2 ≤
      (k : ℝ) * ∑ b : Fin k, ∑ j : StarDouble n,
        ((marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2 := by
    calc ∑ j : StarDouble n, (∑ b : Fin k, (marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2
        ≤ ∑ j : StarDouble n, (k : ℝ) * ∑ b : Fin k,
            ((marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun _ => (1 : ℝ)) (fun b => (marginalState k b A).exp_val (relPerturbOp R (starG n j)))
          simpa [Finset.sum_const, Finset.card_univ] using hcs
      _ = (k : ℝ) * ∑ b : Fin k, ∑ j : StarDouble n,
            ((marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  calc t ^ 2 * ∑ j : StarDouble n, (∑ b : Fin k, (marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2
      ≤ t ^ 2 * ((k : ℝ) * ∑ b : Fin k, ∑ j : StarDouble n,
          ((marginalState k b A).exp_val (relPerturbOp R (starG n j))) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg t)
    _ ≤ t ^ 2 * ((k : ℝ) * ∑ _b : Fin k, ((3 / 4 : ℝ) * c_lo⁻¹ ^ 2 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hsingle b) (Nat.cast_nonneg k)
    _ = (3 / 4 : ℝ) * c_lo⁻¹ ^ 2 * (k : ℝ) ^ 2 * t ^ 2 * (n : ℝ) := by
        simp [Finset.sum_const]; ring

/-- Discrete `(k + 1)`-point roots-of-unity orthogonality (eliminating continuous circle integrals!). -/
private lemma dft_roots_orth (k : ℕ) (a b : Fin (k + 1)) :
    ∑ m : Fin (k + 1),
      star (Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / ((k + 1 : ℕ) : ℂ)) ^ a.val) *
        (Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / ((k + 1 : ℕ) : ℂ)) ^ b.val) =
    if a = b then ((k + 1 : ℕ) : ℂ) else 0 := by
  let N : ℕ := k + 1
  have hN_pos : 0 < N := Nat.succ_pos k
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let ζ : Fin N → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
  have hstar_ζ : ∀ m : Fin N, star (ζ m) = Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))) := by
    intro m; dsimp only [ζ]
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hterm : ∀ m : Fin N, star (ζ m ^ a.val) * (ζ m ^ b.val) =
      (Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ))) ^ m.val := by
    intro m
    rw [star_pow, hstar_ζ m, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1; ring
  change ∑ m : Fin N, star (ζ m ^ a.val) * (ζ m ^ b.val) = _
  simp_rw [hterm]
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ))
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have hq1 : q = 1 := by simp [q]
    simp [hq1, N]
  · rw [ite_eq_right hab]
    have hq_ne : q ≠ 1 := by
      intro hq1
      rw [Complex.exp_eq_one_iff] at hq1
      rcases hq1 with ⟨r, hr⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ) = (r : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * Real.pi * Complex.I * (((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ))
            = 2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ) := by ring
          _ = (r : ℂ) * (2 * Real.pi * Complex.I) := hr
          _ = 2 * Real.pi * Complex.I * (r : ℂ) := by ring
      have hreal : ((b.val : ℝ) - (a.val : ℝ)) / (N : ℝ) = (r : ℝ) :=
        Complex.ofReal_injective (by simpa using hdiv)
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hmul : (b.val : ℝ) - (a.val : ℝ) = (r : ℝ) * (N : ℝ) := (div_eq_iff hN_posR.ne').mp hreal
      have hint : (b.val : ℤ) - (a.val : ℤ) = r * (N : ℤ) := by exact_mod_cast hmul
      have hneZ : (b.val : ℤ) - (a.val : ℤ) ≠ 0 := by
        intro h0; exact hab (Fin.ext (by omega))
      have habs : |(b.val : ℤ) - (a.val : ℤ)| < (N : ℤ) := by
        have ha := a.isLt; have hb := b.isLt; rw [abs_lt]; constructor <;> omega
      have hr0 : r ≠ 0 := by intro h; rw [h, zero_mul] at hint; exact hneZ hint
      have hr1 : 1 ≤ |r| := Int.one_le_abs hr0
      have hge : (N : ℤ) ≤ |r * (N : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)]
        nlinarith
      rw [← hint] at hge; omega
    have hqN : q ^ N = 1 := by
      dsimp only [q]
      rw [← Complex.exp_nat_mul]
      have heq : (N : ℂ) * (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) / (N : ℂ)) =
          (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]; push_cast; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (q - 1) * ∑ m : Fin N, q ^ m.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => q ^ m) N, mul_comm, geom_sum_mul, hqN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hq_ne)

/-- **Discrete circle-average higher-order moment bound (`eq:linear-rest` part 2, `app_pool_lower.tex` L150–164):**
    For `k ≥ 2`, `k * t^2 ≤ 1`, `Tr(ρ J) = 0`, `‖J.mat‖ ≤ 2`:
    1. `Tr(ω V_j^2) ≤ (1 / 2) * k^2 * t^4 * exp(8 + 25 k^2 ‖ρ‖ / 2)`,
    2. For ANY POVM `Λ`, `E_{y ~ Λ(ω)}[(Tr(A_y V_j))^2] ≤ (1 / 2) * k^2 * t^4 * exp(8 + 25 k^2 ‖ρ‖ / 2)`. -/
theorem circle_avg_higher_order {k : ℕ} (hk : 2 ≤ k) (ρ : MState d) (J : HermitianMat d ℂ) {t : ℝ}
    (hkt : (k : ℝ) * t ^ 2 ≤ 1) (hJ_tr : ρ.exp_val J = 0) (hJ_norm : ‖J.mat‖ ≤ 2) :
    let ω := symState k ρ
    let V := tensorHigherOp k J t
    ω.exp_val (V ^ 2) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) ∧
    ∀ {mOut : ℕ} (Λ : POVM (Fin mOut) (Fin k → d)),
      probExpect (Λ.measure ω) (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V) ^ 2
        else 0) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
  intro ω V
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let r_rad : ℝ := Real.sqrt (2 / (k : ℝ))
  have hr_sq : r_rad ^ 2 = 2 / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hr_le1 : r_rad ≤ 1 := by
    have h2k : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk2R
    calc r_rad = Real.sqrt (2 / (k : ℝ)) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2k
      _ = 1 := Real.sqrt_one
  let ζ : Fin (k + 1) → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / ((k + 1 : ℕ) : ℂ))
  let w_pt : Fin (k + 1) → ℂ := fun m => (r_rad : ℂ) * ζ m
  have hw_norm : ∀ m : Fin (k + 1), ‖w_pt m‖ = r_rad := by
    intro m
    have hζ_norm : ‖ζ m‖ = 1 := by
      dsimp only [ζ]
      rw [show 2 * Real.pi * Complex.I * (m.val : ℂ) / ((k + 1 : ℕ) : ℂ) =
          (((2 * Real.pi * (m.val : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [w_pt]
    rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Step 1: Discrete DFT average isolates the diagonal sum `∑_a (2/k)^a Tr(ω C_a† C_a)`!
  have hdft_avg :
      ∑ a : Fin (k + 1), (2 / (k : ℝ)) ^ a.val *
          (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J a.val)).trace.re =
      (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ m : Fin (k + 1),
          (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace.re := by
    have hN_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hsum_m : ∑ m : Fin (k + 1),
        (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace =
        ((k + 1 : ℕ) : ℂ) * ∑ a : Fin (k + 1), (((2 / (k : ℝ)) ^ a.val : ℝ) : ℂ) *
          (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J a.val)).trace := by
      have hexp_m : ∀ m : Fin (k + 1),
          (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace =
          ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            (star (w_pt m ^ a.val) * w_pt m ^ b.val) *
              (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J b.val)).trace := by
        intro m
        rw [tensorPerturb_eq_sum k J (w_pt m), Matrix.conjTranspose_sum]
        simp_rw [Matrix.conjTranspose_smul]
        rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [mul_comm (w_pt m ^ b.val)]
      simp_rw [hexp_m]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcoeff : ∀ b : Fin (k + 1),
          ∑ m : Fin (k + 1), (star (w_pt m ^ a.val) * w_pt m ^ b.val) *
            (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J b.val)).trace =
          (if a = b then ((k + 1 : ℕ) : ℂ) * (((2 / (k : ℝ)) ^ a.val : ℝ) : ℂ) else 0) *
            (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J b.val)).trace := by
        intro b
        rw [← Finset.sum_mul]
        congr 1
        have hfac : ∀ m : Fin (k + 1), star (w_pt m ^ a.val) * w_pt m ^ b.val =
            ((r_rad : ℂ) ^ a.val * (r_rad : ℂ) ^ b.val) * (star (ζ m ^ a.val) * ζ m ^ b.val) := by
          intro m; dsimp only [w_pt]
          rw [mul_pow, mul_pow, star_mul', star_pow, RCLike.star_def, Complex.conj_ofReal]; ring
        simp_rw [hfac, ← Finset.mul_sum]
        dsimp only [ζ]
        rw [dft_roots_orth k a b]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have hr2 : (r_rad : ℂ) ^ a.val * (r_rad : ℂ) ^ a.val = (((2 / (k : ℝ)) ^ a.val : ℝ) : ℂ) := by
            rw [← mul_pow, ← sq, ← Complex.ofReal_pow, hr_sq, Complex.ofReal_pow]
          rw [hr2]; ring
        · rw [ite_eq_right hab, ite_eq_right hab, mul_zero]
      simp_rw [hcoeff]
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hba; simp [Ne.symm hba]
      · simp
    have hre := congrArg Complex.re hsum_m
    rw [show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl] at hre
    simp only [Complex.re_sum, Complex.re_ofReal_mul] at hre
    rw [hre, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  -- Step 2: Bound each DFT point via `sym_hs_moment`!
  have hdiag_le :
      ∑ a : Fin (k + 1), (2 / (k : ℝ)) ^ a.val *
          (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J a.val)).trace.re ≤
      Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
    rw [hdft_avg]
    have hN_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpt_le : ∀ m : Fin (k + 1),
        (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace.re ≤
        Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
      intro m
      have hm := sym_hs_moment k ρ J (w_pt m) hJ_tr hJ_norm (by rw [hw_norm m]; linarith)
      rw [hw_norm m, hr_sq] at hm
      have hpow : (1 + 4 * (2 / (k : ℝ))) ^ k ≤ Real.exp 8 := by
        have h1 : 1 + 4 * (2 / (k : ℝ)) ≤ Real.exp (8 / (k : ℝ)) := by
          have := Real.add_one_le_exp (8 / (k : ℝ))
          linarith [show 4 * (2 / (k : ℝ)) = 8 / (k : ℝ) by ring]
        calc (1 + 4 * (2 / (k : ℝ))) ^ k ≤ (Real.exp (8 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) h1 k
          _ = Real.exp ((k : ℝ) * (8 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp 8 := by congr 1; field_simp [hk_pos.ne']
      calc (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace.re
          ≤ (1 + 4 * (2 / (k : ℝ))) ^ k * Real.exp (25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := hm
        _ ≤ Real.exp 8 * Real.exp (25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := (Real.exp_add _ _).symm
    calc (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ m : Fin (k + 1),
            (ω.m * ((tensorPerturb k J (w_pt m))ᴴ * tensorPerturb k J (w_pt m))).trace.re
        ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ _m : Fin (k + 1), Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hpt_le m) (inv_nonneg.mpr hN_pos.le)
      _ = Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  -- Step 3: Apply `hs_cauchy_schwarz_sum` to `V = ∑_{a ≥ 2} ((t^a / r_rad^a) • (r_rad^a • C_a))`!
  let S2 : Finset (Fin (k + 1)) := Finset.univ.filter (fun a => 2 ≤ a.val)
  have hr_pos : 0 < r_rad := Real.sqrt_pos.mpr (by positivity)
  have hV_rew : V.mat = ∑ a ∈ S2, (((t ^ a.val / r_rad ^ a.val : ℝ) : ℂ)) •
      (((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val) := by
    dsimp only [V, tensorHigherOp, S2]
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero a.val hr_pos.ne')]
    ext x y
    simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl
  have hV_sq_le : ω.exp_val (V ^ 2) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
    have hV_eq : ω.exp_val (V ^ 2) = (ω.m * (V.matᴴ * V.mat)).trace.re := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
        HermitianMat.mat_pow, sq, V.H.eq]
      rfl
    rw [hV_eq, hV_rew]
    have hcs := hs_cauchy_schwarz_sum ω S2 (fun a => t ^ a.val / r_rad ^ a.val)
      (fun a => ((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val)
    -- Bound `∑_{a ∈ S2} (t^a / r_rad^a)^2 = ∑_{a ∈ S2} (k t^2 / 2)^a ≤ (1/2) k^2 t^4`:
    have hgeom : ∑ a ∈ S2, (t ^ a.val / r_rad ^ a.val) ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 := by
      have hterm : ∀ a ∈ S2, (t ^ a.val / r_rad ^ a.val) ^ 2 ≤
          ((k : ℝ) * t ^ 2 / 2) ^ 2 * ((1 / 2 : ℝ) ^ (a.val - 2)) := by
        intro a ha
        have hge2 : 2 ≤ a.val := (Finset.mem_filter.mp ha).2
        have heq : (t ^ a.val / r_rad ^ a.val) ^ 2 = ((k : ℝ) * t ^ 2 / 2) ^ a.val := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm a.val 2, pow_mul, pow_mul, hr_sq, ← div_pow]
          congr 1; field_simp [hk_pos.ne']
        rw [heq]
        have hsplit : a.val = 2 + (a.val - 2) := (Nat.add_sub_of_le hge2).symm
        conv_lhs => rw [hsplit, pow_add]
        have hhalf : (k : ℝ) * t ^ 2 / 2 ≤ 1 / 2 := by linarith
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hhalf (a.val - 2)) (sq_nonneg _)
      calc ∑ a ∈ S2, (t ^ a.val / r_rad ^ a.val) ^ 2
          ≤ ∑ a ∈ S2, ((k : ℝ) * t ^ 2 / 2) ^ 2 * ((1 / 2 : ℝ) ^ (a.val - 2)) :=
            Finset.sum_le_sum hterm
        _ = ((k : ℝ) * t ^ 2 / 2) ^ 2 * ∑ a ∈ S2, (1 / 2 : ℝ) ^ (a.val - 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((k : ℝ) * t ^ 2 / 2) ^ 2 * 2 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have hbij : ∑ a ∈ S2, (1 / 2 : ℝ) ^ (a.val - 2) =
                ∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) ^ j := by
              refine Finset.sum_bij (fun a _ => a.val - 2) ?_ ?_ ?_ ?_
              · intro a ha; have := a.isLt; have := (Finset.mem_filter.mp ha).2; simp; omega
              · intro a₁ ha₁ a₂ ha₂ h
                have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2
                exact Fin.ext (by omega)
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨⟨j + 2, by omega⟩, by simp [S2], by dsimp; omega⟩
              · intro _ _; rfl
            rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
            have hdiv : ((1 / 2 : ℝ) ^ (k - 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k - 1) := by ring
            linarith
        _ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 := by ring
    -- Bound `∑_{a ∈ S2} Re Tr(ω (r^a C_a)† (r^a C_a)) ≤ ∑_{a : Fin (k+1)} (2/k)^a Re Tr(ω C_a† C_a)`:
    have hhs_le : ∑ a ∈ S2, (ω.m * ((((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val)ᴴ *
          (((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val))).trace.re ≤
        Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := by
      have hterm : ∀ a : Fin (k + 1),
          (ω.m * ((((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val)ᴴ *
            (((r_rad ^ a.val : ℝ) : ℂ) • tensorPerturbCoeff k J a.val))).trace.re =
          (2 / (k : ℝ)) ^ a.val * (ω.m * ((tensorPerturbCoeff k J a.val)ᴴ * tensorPerturbCoeff k J a.val)).trace.re := by
        intro a
        rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        congr 1
        rw [← sq, ← pow_mul, mul_comm a.val 2, pow_mul, hr_sq]
      simp_rw [hterm]
      refine (Finset.sum_le_univ_sum_of_nonneg fun a => ?_).trans hdiag_le
      exact mul_nonneg (by positivity) (mstate_trace_conjTranspose_mul_nonneg ω _)
    refine hcs.trans ?_
    exact mul_le_mul hgeom hhs_le
      (Finset.sum_nonneg fun a _ => mstate_trace_conjTranspose_mul_nonneg ω _) (by positivity)
  refine ⟨hV_sq_le, fun Λ => ?_⟩
  -- Pointwise `(Tr(A_y V))^2 ≤ Tr(A_y V^2)` + `outcomeState_avg_eq_ref`!
  have havg : probExpect (Λ.measure ω) (fun y =>
      if hp : 0 < ω.exp_val (Λ.mats y) then
        (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (V ^ 2)
      else 0) = ω.exp_val (V ^ 2) := by
    have hsum := congrArg (fun M : HermitianMat (Fin k → d) ℂ => ⟪M, V ^ 2⟫_ℝ)
      (outcomeState_avg_eq_ref ω Λ)
    rw [sum_inner] at hsum
    change probExpect (Λ.measure ω) _ = ⟪ω.M, V ^ 2⟫_ℝ
    rw [← hsum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    split_ifs with hp
    · rw [real_inner_smul_left]; rfl
    · rw [inner_zero_left, mul_zero]
  calc probExpect (Λ.measure ω) (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          ((outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val V) ^ 2
        else 0)
      ≤ probExpect (Λ.measure ω) (fun y =>
        if hp : 0 < ω.exp_val (Λ.mats y) then
          (outcomeState ω (Λ.mats y) (Λ.nonneg y) hp).exp_val (V ^ 2)
        else 0) := probExpect_mono _ fun y => by
          split_ifs with hp
          · exact mstate_exp_val_sq_le _ V
          · exact le_rfl
    _ = ω.exp_val (V ^ 2) := havg
    _ ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * t ^ 4 * Real.exp (8 + 25 * (k : ℝ) ^ 2 * ‖ρ.m‖ / 2) := hV_sq_le

end SymmetricMoments

/-! ## Section 3.1: Exponential Jensen Lower Bound (`app_pool_lower.tex` L168–172, L217) -/

end WUP.FermionicPool
