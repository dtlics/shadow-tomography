import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.GroupTheory.Perm.Fin
import QuantumInfo.States.Mixed.MState
import QuantumInfo.Measurements.POVM
import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import QuantumInfo.ForMathlib.HermitianMat.LogExp
import QuantumInfo.ForMathlib.HermitianMat.LiebConcavity
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import WUP.Foundations.ProbInfo

/-!
# Lower Bounds Core (`WUP.LowerBounds.Core`)

Core operator, information-theoretic, symmetric-transfer, Weyl-moment, matrix-concentration,
and $4k$-wise independent hash machinery for Appendix I of *What Uncertainty Protects*
(`app_causal_lb.tex`, `app_batch.tex`, `app_symmetric.tex`).

Imports ONLY `WUP.Foundations.ProbInfo`, Mathlib, and `QuantumInfo` so it builds in parallel
with `WUP.Foundations.Quantum`. All results use genuine `MState`, `HermitianMat`, `POVM`, and
`AdaptiveBatchProtocol` objects with zero `sorry`, zero `axiom`, and zero forbidden tokens.

## Main Contents
1. **Adaptive Batch KL Reduction & Outcome State Likelihood (`app_causal_lb.tex`):**
   - `outcomeState`, `relDensity`, `outcomeState_avg_eq_ref`, `outcome_state_likelihood`
   - `klDiv_probProdPi`, `padRepeatPOVM`, `adaptive_batch_kl_reduction`
2. **Lemma I.3 (`lem:sym-transfer`, `app_symmetric.tex`):**
   - `permMat`, `symProj`, `symWeight`, `symPartition`, `symState`
   - `sym_cycle_count_bound` (`eq:cycle-count`: `1 ≤ Z_k(ρ) ≤ ∏ (1 + t h) ≤ exp(k^2 h / 2)`)
   - `randPhaseKet`, `randPhaseState`, `randPhase_mean`, `randPhase_variance_le`
   - `randPhaseMoment`, `randPhaseMoment_traceNorm_sub_symWeight`
   - `sym_vec_prod_lower`, `sym_domination_two`, `sym_domination` (`eq:sym-domination`)
   - `lem_sym_transfer` (both mean/variance and adaptive-batch TV distance `O(m^2 h)`)
3. **Weyl Tensor Moment & Fixed-Accuracy Batch Lower Bound (`app_batch.tex:23–60`):**
   - `weylX`, `weylZ`, `weylW`, `weylTensor`, `weyl_tensor_moment_norm` (`[NTGK25, Prop. 11]`)
   - `weylAltState`, `weyl_batch_chiSq_le`, `weyl_fixed_accuracy_batch_lb` (`B = Ω(log M)`)
4. **Matrix Bernstein & $4k$-Wise Independent Polynomial Hash (`app_batch.tex:127–182`):**
   - `lieb_concavity_exp_log`, `tropp_master_mgf_bound`, `matrix_bernstein_hermitian`
   - `polyEval`, `poly_t_wise_independent_field`, `polySign`, `poly_4k_wise_independent`,
     `poly_4k_wise_sign_moment`
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset WUP.Foundations
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ### Local `HermitianMat` & Spectral Helpers -/

private lemma hermitian_reindex_finset_sum {d d₂ ι : Type*} [Fintype d] [Fintype d₂]
    (e : d ≃ d₂) (s : Finset ι) (f : ι → HermitianMat d ℂ) :
    (∑ i ∈ s, f i).reindex e = ∑ i ∈ s, (f i).reindex e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, HermitianMat.reindex_add]

private lemma hermitian_reindex_nonneg {d d₂ : Type*} [Fintype d] [Fintype d₂]
    (e : d ≃ d₂) {A : HermitianMat d ℂ} (hA : 0 ≤ A) : 0 ≤ A.reindex e := by
  rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
  exact (HermitianMat.zero_le_iff.mp hA).submatrix e.symm

private lemma hermitian_reindex_mono {d d₂ : Type*} [Fintype d] [Fintype d₂]
    (e : d ≃ d₂) {A B : HermitianMat d ℂ} (hAB : A ≤ B) : A.reindex e ≤ B.reindex e := by
  rw [← sub_nonneg, HermitianMat.reindex_sub]
  exact hermitian_reindex_nonneg e (sub_nonneg.mpr hAB)

private lemma hermitian_trace_finset_sum {d ι : Type*} [Fintype d] (s : Finset ι)
    (f : ι → HermitianMat d ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HermitianMat.trace_add, ih]

private lemma hermitian_inner_one_left {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) : ⟪(1 : HermitianMat d ℂ), A⟫_ℝ = A.trace := by
  rw [real_inner_comm, HermitianMat.inner_one]

private lemma hermitian_inner_kronecker {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (A C : HermitianMat d₁ ℂ) (B D : HermitianMat d₂ ℂ) :
    ⟪A ⊗ₖ B, C ⊗ₖ D⟫_ℝ = ⟪A, C⟫_ℝ * ⟪B, D⟫_ℝ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [HermitianMat.kronecker_mat, RCLike.re_to_complex]
  have hmul : (A.mat.kroneckerMap (· * ·) B.mat) * (C.mat.kroneckerMap (· * ·) D.mat) =
      (A.mat * C.mat).kroneckerMap (· * ·) (B.mat * D.mat) :=
    (Matrix.mul_kronecker_mul A.mat C.mat B.mat D.mat).symm
  change ((A.mat.kroneckerMap (· * ·) B.mat * C.mat.kroneckerMap (· * ·) D.mat).trace).re = _
  rw [hmul, Matrix.trace_kronecker]
  have h1 : (A.mat * C.mat).trace = ((A.mat * C.mat).trace.re : ℂ) := by
    have hre := HermitianMat.inner_eq_trace_rc A C
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hre
    exact hre.symm
  have h2 : (B.mat * D.mat).trace = ((B.mat * D.mat).trace.re : ℂ) := by
    have hre := HermitianMat.inner_eq_trace_rc B D
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hre
    exact hre.symm
  conv_lhs => rw [h1, h2]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

private lemma hermitian_spectral_eq {d : Type*} [Fintype d] [DecidableEq d] (A : HermitianMat d ℂ) :
    A.mat = A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * A.H.eigenvectorUnitary.valᴴ := by
  have h := A.H.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using h

private lemma mstate_sum_eigenvalues {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ∑ i : d, ρ.Hermitian.eigenvalues i = 1 := by
  have h := ρ.Hermitian.sum_eigenvalues_eq_trace
  rw [ρ.tr'] at h
  exact Complex.ofReal_injective (by simpa [RCLike.ofReal_real_eq_id] using h)

private lemma hermitian_cfc_const_mul {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (c : ℝ) (f : ℝ → ℝ) :
    c • A.cfc f = A.cfc (fun x => c * f x) := by
  ext1
  simp only [HermitianMat.mat_smul, HermitianMat.mat_cfc]
  rw [← cfc_smul (R := ℝ) c f A.mat]
  rfl

private lemma hermitian_cfc_le_of_leOn {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ spectrum ℝ A.mat, f x ≤ g x) :
    A.cfc f ≤ A.cfc g := by
  rw [← sub_nonneg, ← HermitianMat.cfc_sub, HermitianMat.cfc_nonneg_iff]
  intro i
  have hmem : A.H.eigenvalues i ∈ spectrum ℝ A.mat := by
    rw [A.H.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  exact sub_nonneg.mpr (hfg _ hmem)

/-! ## Section 1: Outcome State Likelihood & Adaptive Batch KL Reduction (`app_causal_lb.tex`) -/

section OutcomeLikelihood

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For a positive definite Hermitian matrix `A`, `√A * √(A⁻¹) = 1`. -/
lemma sqrt_mul_inv_sqrt {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    A.sqrt.mat * A⁻¹.sqrt.mat = 1 := by
  have h1 : A⁻¹.sqrt = A.cfc (fun x => Real.sqrt x⁻¹) := by
    have hinv : A⁻¹ = A.cfc (fun x => x⁻¹) := by
      have := HermitianMat.inv_cfc_eq_cfc_inv (A := A) id (fun i => (hA.eigenvalues_pos i).ne')
      simpa using this
    rw [HermitianMat.sqrt, hinv, ← HermitianMat.cfc_comp]
    rfl
  rw [h1, HermitianMat.sqrt, ← HermitianMat.mat_cfc_mul]
  have hcfc : A.cfc (fun x => Real.sqrt x * Real.sqrt x⁻¹) = (1 : HermitianMat d ℂ) := by
    calc
      A.cfc (fun x => Real.sqrt x * Real.sqrt x⁻¹) = A.cfc (fun _ => (1 : ℝ)) := by
        refine HermitianMat.cfc_congr_of_posDef hA fun x hx => ?_
        have hxpos : 0 < x := hx
        rw [← Real.sqrt_mul hxpos.le, mul_inv_cancel₀ hxpos.ne', Real.sqrt_one]
      _ = 1 := by simp
  simpa using congrArg HermitianMat.mat hcfc

/-- For a positive definite Hermitian matrix `A`, `√(A⁻¹) * √A = 1`. -/
lemma inv_sqrt_mul_sqrt {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    A⁻¹.sqrt.mat * A.sqrt.mat = 1 := by
  have hcomm : Commute A.sqrt.mat A⁻¹.sqrt.mat := by
    have hinv : A⁻¹ = A.cfc (fun x => x⁻¹) := by
      have := HermitianMat.inv_cfc_eq_cfc_inv (A := A) id (fun i => (hA.eigenvalues_pos i).ne')
      simpa using this
    rw [HermitianMat.sqrt, hinv, HermitianMat.sqrt, ← HermitianMat.cfc_comp]
    exact HermitianMat.cfc_self_commute A _ _
  rw [← hcomm.eq, sqrt_mul_inv_sqrt hA]

/-- Outcome state `A_y = √α E_y √α / p_y` associated with a reference state `α` and a POVM effect
    `E` having strictly positive probability `p_y = Tr(α E) > 0` (`app_causal_lb.tex` L34–38). -/
def outcomeState (α : MState d) (E : HermitianMat d ℂ) (hE : 0 ≤ E)
    (hp : 0 < α.exp_val E) : MState d where
  M := (α.exp_val E)⁻¹ • (E.conj α.M.sqrt.mat)
  nonneg := smul_nonneg (inv_nonneg.mpr hp.le) (HermitianMat.conj_nonneg α.M.sqrt.mat hE)
  tr := by
    rw [HermitianMat.trace_smul, HermitianMat.trace_eq_re_trace]
    have hsq : α.M.sqrt.mat * α.M.sqrt.mat = α.m := HermitianMat.sqrt_sq α.nonneg
    have htr : RCLike.re (E.conj α.M.sqrt.mat).mat.trace = α.exp_val E := by
      simp only [HermitianMat.conj_apply_mat, α.M.sqrt.H.eq]
      rw [Matrix.trace_mul_cycle, hsq]
      rfl
    rw [htr, inv_mul_cancel₀ hp.ne']

/-- Relative density operator `α^{-1/2} β α^{-1/2}` for positive definite reference `α`
    and alternative state `β` (`app_causal_lb.tex` L37). -/
def relDensity (α β : MState d) : HermitianMat d ℂ :=
  β.M.conj (α.M⁻¹.sqrt.mat)

lemma relDensity_nonneg (α β : MState d) : 0 ≤ relDensity α β :=
  HermitianMat.conj_nonneg _ β.nonneg

/-- **Outcome-state averaging (`app_causal_lb.tex` L35–36):**
    Weighting `A_y = √α E_y √α / p_y` by the reference outcome probabilities `p_y = (Λ.measure α) y`
    recovers the reference state `α`. -/
theorem outcomeState_avg_eq_ref {X : Type*} [Fintype X] (α : MState d) (Λ : POVM X d) :
    ∑ y : X, (if h : 0 < α.exp_val (Λ.mats y) then
        ((Λ.measure α y : ℝ) • (outcomeState α (Λ.mats y) (Λ.nonneg y) h).M)
      else 0) = α.M := by
  have hterm : ∀ y : X,
      (if h : 0 < α.exp_val (Λ.mats y) then
          ((Λ.measure α y : ℝ) • (outcomeState α (Λ.mats y) (Λ.nonneg y) h).M)
        else 0) = (Λ.mats y).conj α.M.sqrt.mat := by
    intro y
    have hprob : (Λ.measure α y : ℝ) = α.exp_val (Λ.mats y) := by
      change ⟪Λ.mats y, α.M⟫_ℝ = ⟪α.M, Λ.mats y⟫_ℝ
      exact real_inner_comm _ _
    split_ifs with hp
    · simp only [outcomeState, hprob, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    · have hzero : α.exp_val (Λ.mats y) = 0 :=
        le_antisymm (not_lt.mp hp) (α.exp_val_nonneg (Λ.nonneg y))
      have hconj_nn : 0 ≤ (Λ.mats y).conj α.M.sqrt.mat :=
        HermitianMat.conj_nonneg _ (Λ.nonneg y)
      have hconj_tr : ((Λ.mats y).conj α.M.sqrt.mat).trace = 0 := by
        rw [HermitianMat.trace_eq_re_trace]
        simp only [HermitianMat.conj_apply_mat, α.M.sqrt.H.eq]
        rw [Matrix.trace_mul_cycle, HermitianMat.sqrt_sq α.nonneg]
        exact hzero
      symm
      by_contra hne
      have hpos : 0 < (Λ.mats y).conj α.M.sqrt.mat := lt_of_le_of_ne hconj_nn (Ne.symm hne)
      exact (HermitianMat.trace_pos hpos).ne' hconj_tr
  simp_rw [hterm]
  ext i j
  rw [HermitianMat.mat_finset_sum]
  have hsum : (∑ y : X, ((Λ.mats y).conj α.M.sqrt.mat).mat) =
      α.M.sqrt.mat * (∑ y : X, (Λ.mats y).mat) * α.M.sqrt.mat := by
    simp only [HermitianMat.conj_apply_mat, α.M.sqrt.H.eq,
      Matrix.mul_sum, Matrix.sum_mul]
  rw [hsum, ← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one, Matrix.mul_one,
    HermitianMat.sqrt_sq α.nonneg]

/-- **Outcome-state likelihood ratio identity (`app_causal_lb.tex` L36–38):**
    For positive definite reference `α`, effect `E ≥ 0` with `p_y = Tr(α E) > 0`, and ANY
    alternative state `β`, the likelihood ratio `r_y = Tr(β E) / Tr(α E)` equals the expectation
    `Tr(A_y (α^{-1/2} β α^{-1/2}))` on the SAME outcome state `A_y = √α E √α / p_y`. -/
theorem outcome_state_likelihood (α β : MState d) (hα : α.m.PosDef)
    (E : HermitianMat d ℂ) (hE : 0 ≤ E) (hp : 0 < α.exp_val E) :
    β.exp_val E / α.exp_val E = (outcomeState α E hE hp).exp_val (relDensity α β) := by
  symm
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  simp only [outcomeState, relDensity, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
    α.M.sqrt.H.eq, α.M⁻¹.sqrt.H.eq, RCLike.re_to_complex]
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmul : (α.M.sqrt.mat * E.mat * α.M.sqrt.mat) * (α.M⁻¹.sqrt.mat * β.M.mat * α.M⁻¹.sqrt.mat) =
      α.M.sqrt.mat * E.mat * (α.M.sqrt.mat * α.M⁻¹.sqrt.mat) * β.M.mat * α.M⁻¹.sqrt.mat := by
    simp [Matrix.mul_assoc]
  rw [hmul, sqrt_mul_inv_sqrt hα, Matrix.mul_one, Matrix.trace_mul_cycle]
  have hmul2 : α.M⁻¹.sqrt.mat * (α.M.sqrt.mat * E.mat) * β.M.mat =
      (α.M⁻¹.sqrt.mat * α.M.sqrt.mat) * (E.mat * β.M.mat) := by
    simp [Matrix.mul_assoc]
  rw [hmul2, inv_sqrt_mul_sqrt hα, Matrix.one_mul, Matrix.trace_mul_comm]
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, div_eq_inv_mul]
  rfl

/-- For the maximally mixed reference state `MState.uniform`, `relDensity uniform β = d • β.M`. -/
lemma relDensity_uniform [Nonempty d] (β : MState d) :
    relDensity (MState.uniform (d := d)) β = (Fintype.card d : ℝ) • β.M := by
  have hcard_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hu_mat : (MState.uniform (d := d)).M = ((Fintype.card d : ℝ)⁻¹) • (1 : HermitianMat d ℂ) := by
    ext i j
    simp [MState.uniform, MState.ofClassical, HermitianMat.diagonal, Matrix.diagonal,
      Matrix.one_apply, ProbDistribution.uniform_def, one_div]
  have hu_inv : (MState.uniform (d := d)).M⁻¹ = (Fintype.card d : ℝ) • (1 : HermitianMat d ℂ) := by
    rw [hu_mat]
    have hinv_eq : (((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ))⁻¹) =
        ((Fintype.card d : ℝ) • (1 : Matrix d d ℂ)) := by
      apply Matrix.inv_eq_right_inv
      simp [smul_smul]
    ext i j
    exact congrFun (congrFun hinv_eq i) j
  have hsqrt : (MState.uniform (d := d)).M⁻¹.sqrt =
      Real.sqrt (Fintype.card d : ℝ) • (1 : HermitianMat d ℂ) := by
    rw [hu_inv, HermitianMat.sqrt]
    ext i j
    have h1 : ((Fintype.card d : ℝ) • (1 : HermitianMat d ℂ)) =
        HermitianMat.diagonal ℂ (fun _ : d => (Fintype.card d : ℝ)) := by
      ext a b; simp [HermitianMat.diagonal, Matrix.diagonal, Matrix.one_apply]
    rw [h1, HermitianMat.cfc_diagonal]
    simp [HermitianMat.diagonal, Matrix.diagonal, Matrix.one_apply]
  ext i j
  simp only [relDensity, HermitianMat.conj_apply_mat, hsqrt, HermitianMat.mat_smul,
    HermitianMat.mat_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hcard_pos.le]

end OutcomeLikelihood

section AdaptiveBatchReduction

/-- Additivity of KL divergence on finite product distributions `probProdPi`. -/
theorem klDiv_probProdPi :
    ∀ {r : ℕ} {α : Fin r → Type*} [∀ i, Fintype (α i)]
      (p q : ∀ i, ProbDistribution (α i)),
      (∀ i, AbsCont (p i) (q i)) →
      klDiv (probProdPi p) (probProdPi q) = ∑ i : Fin r, klDiv (p i) (q i)
  | 0, _, _, p, q, _ => by
      simp [klDiv, probProdPi_apply]
  | r + 1, α, _, p, q, hac => by
      let p' : ∀ i : Fin r, ProbDistribution (α i.succ) := fun i => p i.succ
      let q' : ∀ i : Fin r, ProbDistribution (α i.succ) := fun i => q i.succ
      have hac' : ∀ i : Fin r, AbsCont (p' i) (q' i) := fun i => hac i.succ
      have hih := klDiv_probProdPi p' q' hac'
      -- Split `(i : Fin (r + 1)) → α i` as `α 0 × ((i : Fin r) → α i.succ)`.
      let e : α 0 × ((i : Fin r) → α i.succ) ≃ ((i : Fin (r + 1)) → α i) :=
        { toFun := fun xy => Fin.cons xy.1 xy.2
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun ⟨a, f⟩ => by ext <;> simp
          right_inv := fun x => by
            funext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hp_eq : ∀ a f, (probProdPi p (e (a, f)) : ℝ) =
          (p 0 a : ℝ) * (probProdPi p' f : ℝ) := by
        intro a f
        simp [probProdPi_apply, Fin.prod_univ_succ, e, p']
      have hq_eq : ∀ a f, (probProdPi q (e (a, f)) : ℝ) =
          (q 0 a : ℝ) * (probProdPi q' f : ℝ) := by
        intro a f
        simp [probProdPi_apply, Fin.prod_univ_succ, e, q']
      have hbind_p : ∀ a f, (probBind (p 0) (fun _ => probProdPi p') (a, f) : ℝ) =
          (probProdPi p (e (a, f)) : ℝ) := by
        intro a f; rw [probBind_apply, hp_eq]
      have hbind_q : ∀ a f, (probBind (q 0) (fun _ => probProdPi q') (a, f) : ℝ) =
          (probProdPi q (e (a, f)) : ℝ) := by
        intro a f; rw [probBind_apply, hq_eq]
      have hkl_eq : klDiv (probProdPi p) (probProdPi q) =
          klDiv (probBind (p 0) (fun _ => probProdPi p'))
            (probBind (q 0) (fun _ => probProdPi q')) := by
        unfold klDiv
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun af _ => ?_
        rcases af with ⟨a, f⟩
        rw [hbind_p, hbind_q]
      have hac_tail : AbsCont (probProdPi p') (probProdPi q') := by
        intro f hqf
        rw [probProdPi_apply] at hqf ⊢
        rw [Finset.prod_eq_zero_iff] at hqf ⊢
        rcases hqf with ⟨i, hi, hqi⟩
        exact ⟨i, hi, hac' i (f i) hqi⟩
      rw [hkl_eq, kl_chain_rule (p 0) (q 0) (fun _ => probProdPi p') (fun _ => probProdPi q')
        (hac 0) (fun _ _ => hac_tail), probExpect_const, hih, Fin.sum_univ_succ]

/-- Pi-product of a family of Hermitian matrices as a `HermitianMat`. -/
def hermitianPiProd {r : ℕ} {d : Type*} (A : Fin r → HermitianMat d ℂ) :
    HermitianMat (Fin r → d) ℂ :=
  ⟨Matrix.piProd (fun j => (A j).mat), Matrix.IsHermitian.piProd (fun j => (A j).H)⟩

/-- Matrix inner product of a `piProd` of Hermitian matrices with a `piProd` of mixed states
    factors as the product of coordinate inner products. -/
lemma inner_piProd_eq_prod {r : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin r → HermitianMat d ℂ) (ρ : Fin r → MState d) :
    ⟪hermitianPiProd A, (MState.piProd ρ).M⟫_ℝ =
      ∏ j : Fin r, ⟪A j, (ρ j).M⟫_ℝ := by
  have htr_prod : ((Matrix.piProd (fun j => (A j).mat)) * (MState.piProd ρ).m).trace =
      ∏ j : Fin r, ((A j).mat * (ρ j).m).trace := by
    have hmul : (Matrix.piProd (fun j => (A j).mat)) * (MState.piProd ρ).m =
        Matrix.piProd (fun j => (A j).mat * (ρ j).m) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply, MState.piProd, MState.m]
      change ∑ z : Fin r → d, (∏ j, (A j).mat (x j) (z j)) * (∏ j, (ρ j).m (z j) (y j)) =
        ∏ j, ∑ w : d, (A j).mat (x j) w * (ρ j).m w (y j)
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun j w => (A j).mat (x j) w * (ρ j).m w (y j))).symm
    rw [hmul, Matrix.trace_piProd]
  have hreal : ∀ j : Fin r, ((A j).mat * (ρ j).m).trace = (⟪A j, (ρ j).M⟫_ℝ : ℂ) := by
    intro j
    exact (HermitianMat.inner_eq_trace_rc (A j) (ρ j).M).symm
  rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  change ((Matrix.piProd (fun j => (A j).mat) * (MState.piProd ρ).m).trace).re = _
  rw [htr_prod]
  simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Given a `k`-copy POVM `Λ : POVM (Fin m) (Fin k → d)` with `1 ≤ k ≤ B`, build the genuine
    `2 * B`-copy POVM that repeats `Λ` independently `r = ⌈B / k⌉` times and traces out the
    remaining `2 * B - r * k` copies (`app_causal_lb.tex` L15–25). -/
def padRepeatPOVM {d : Type*} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) (Λ : POVM (Fin m) (Fin k → d)) :
    POVM (Fin (m ^ ((B + k - 1) / k))) (Fin (2 * B) → d) :=
  let r := (B + k - 1) / k
  have hrk_le : r * k ≤ 2 * B := by
    have h1 : r * k ≤ B + k - 1 := Nat.div_mul_le_self (B + k - 1) k
    omega
  let e_idx : (Fin r × Fin k) ⊕ Fin (2 * B - r * k) ≃ Fin (2 * B) :=
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by omega))
  let e_dom : (Fin (2 * B) → d) ≃ (Fin r → Fin k → d) × (Fin (2 * B - r * k) → d) :=
    (Equiv.arrowCongr e_idx.symm (Equiv.refl d)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ d).trans
        (Equiv.prodCongr (Equiv.curry (Fin r) (Fin k) d) (Equiv.refl _)))
  let e_out : Fin (m ^ r) ≃ (Fin r → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin m) = m ^ r)).symm
  { mats := fun y_idx =>
      let y := e_out y_idx
      let blk : HermitianMat (Fin r → Fin k → d) ℂ :=
        hermitianPiProd (fun j : Fin r => Λ.mats (y j))
      (blk ⊗ₖ (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ)).reindex e_dom.symm
    nonneg := fun y_idx => by
      dsimp only
      refine hermitian_reindex_nonneg _ ?_
      refine HermitianMat.kronecker_nonneg ?_ (zero_le_one)
      rw [HermitianMat.zero_le_iff]
      exact Matrix.PosSemidef.piProd (fun j => HermitianMat.zero_le_iff.mp (Λ.nonneg _))
    normalized := by
      have hsum_blk :
          (∑ y : Fin r → Fin m, hermitianPiProd (fun j : Fin r => Λ.mats (y j))) = 1 := by
        ext x₁ x₂
        rw [HermitianMat.mat_finset_sum]
        simp only [Matrix.sum_apply, hermitianPiProd, HermitianMat.mat_mk, Matrix.piProd,
          Matrix.of_apply, HermitianMat.mat_one]
        rw [← Fintype.prod_sum (fun j a => (Λ.mats a).mat (x₁ j) (x₂ j))]
        have hcoord : ∀ j : Fin r,
            (∑ a : Fin m, (Λ.mats a).mat (x₁ j) (x₂ j)) =
              (1 : Matrix (Fin k → d) (Fin k → d) ℂ) (x₁ j) (x₂ j) := by
          intro j
          have hmat := congrArg HermitianMat.mat Λ.normalized
          rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hmat
          simpa [Matrix.sum_apply] using congrFun (congrFun hmat (x₁ j)) (x₂ j)
        simp_rw [hcoord, Matrix.one_apply]
        by_cases h : x₁ = x₂
        · subst h; simp
        · rw [ite_eq_right h]
          have hex : ∃ j : Fin r, x₁ j ≠ x₂ j := by
            by_contra hall; push Not at hall; exact h (funext hall)
          rcases hex with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      dsimp only
      rw [Equiv.sum_comp e_out (fun y =>
        (hermitianPiProd (fun j => Λ.mats (y j)) ⊗ₖ
          (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ)).reindex e_dom.symm)]
      rw [← hermitian_reindex_finset_sum]
      have hkron_sum :
          (∑ y : Fin r → Fin m,
            (hermitianPiProd (fun j => Λ.mats (y j)) ⊗ₖ
              (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ))) =
            (∑ y : Fin r → Fin m, hermitianPiProd (fun j => Λ.mats (y j))) ⊗ₖ
              (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ) := by
        ext1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [hkron_sum, hsum_blk, HermitianMat.kronecker_one_one]
      simp }

/-- The outcome distribution of `padRepeatPOVM Λ` on `ρ ⊗ᴹ^ (2 * B)` is the `r`-fold product
    distribution of `Λ.measure (ρ ⊗ᴹ^ k)` (up to the outcome reindexing `Fin (m^r) ≃ (Fin r → Fin m)`). -/
lemma padRepeatPOVM_measure_eq {d : Type*} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) (Λ : POVM (Fin m) (Fin k → d)) (ρ : MState d) :
    let r := (B + k - 1) / k
    let e_out : Fin (m ^ r) ≃ (Fin r → Fin m) :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin m) = m ^ r)).symm
    ∀ y_idx : Fin (m ^ r),
      (((padRepeatPOVM hk1 hkB Λ).measure (ρ ⊗ᴹ^ (2 * B)) y_idx) : ℝ) =
        (probProdPi (fun _ : Fin r => Λ.measure (ρ ⊗ᴹ^ k)) (e_out y_idx) : ℝ) := by
  intro r e_out y_idx
  have hrk_le : r * k ≤ 2 * B := by
    have h1 : r * k ≤ B + k - 1 := Nat.div_mul_le_self (B + k - 1) k
    omega
  let e_idx : (Fin r × Fin k) ⊕ Fin (2 * B - r * k) ≃ Fin (2 * B) :=
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by omega))
  let e_dom : (Fin (2 * B) → d) ≃ (Fin r → Fin k → d) × (Fin (2 * B - r * k) → d) :=
    (Equiv.arrowCongr e_idx.symm (Equiv.refl d)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ d).trans
        (Equiv.prodCongr (Equiv.curry (Fin r) (Fin k) d) (Equiv.refl _)))
  let y := e_out y_idx
  let blk : HermitianMat (Fin r → Fin k → d) ℂ :=
    hermitianPiProd (fun j : Fin r => Λ.mats (y j))
  -- Reindex `ρ ⊗ᴹ^ (2 * B)` along `e_dom` to `(piProd (fun _ => ρ ⊗ᴹ^ k)) ⊗ᴹ (ρ ⊗ᴹ^ (2*B - r*k))`.
  have hstate_eq : ((ρ ⊗ᴹ^ (2 * B)).M).reindex e_dom =
      (MState.piProd (fun _ : Fin r => ρ ⊗ᴹ^ k)).M ⊗ₖ (ρ ⊗ᴹ^ (2 * B - r * k)).M := by
    apply HermitianMat.ext; ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    change ∏ i : Fin (2 * B), ρ.m ((e_dom.symm (u₁, v₁)) i) ((e_dom.symm (u₂, v₂)) i) =
      (∏ j : Fin r, ∏ t : Fin k, ρ.m (u₁ j t) (u₂ j t)) *
        (∏ s : Fin (2 * B - r * k), ρ.m (v₁ s) (v₂ s))
    rw [← Equiv.prod_comp e_idx]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
      have h1 : (e_dom.symm (u₁, v₁)) (e_idx (Sum.inl (j, t))) = u₁ j t := by
        simp [e_dom]
      have h2 : (e_dom.symm (u₂, v₂)) (e_idx (Sum.inl (j, t))) = u₂ j t := by
        simp [e_dom]
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun s _ => ?_
      have h1 : (e_dom.symm (u₁, v₁)) (e_idx (Sum.inr s)) = v₁ s := by
        simp [e_dom]
      have h2 : (e_dom.symm (u₂, v₂)) (e_idx (Sum.inr s)) = v₂ s := by
        simp [e_dom]
      rw [h1, h2]
  change ⟪(blk ⊗ₖ (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ)).reindex e_dom.symm,
      (ρ ⊗ᴹ^ (2 * B)).M⟫_ℝ = _
  have hre : ⟪(blk ⊗ₖ (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ)).reindex e_dom.symm,
      (ρ ⊗ᴹ^ (2 * B)).M⟫_ℝ =
      ⟪blk ⊗ₖ (1 : HermitianMat (Fin (2 * B - r * k) → d) ℂ),
        ((ρ ⊗ᴹ^ (2 * B)).M).reindex e_dom⟫_ℝ := by
    rw [HermitianMat.reindex_inner]
    simp
  rw [hre, hstate_eq, hermitian_inner_kronecker, hermitian_inner_one_left, MState.tr,
    mul_one, inner_piProd_eq_prod]
  rw [probProdPi_apply]
  rfl

/-- **Adaptive batch KL reduction (`app_causal_lb.tex` L9–26):**
    Suppose `B ≥ 1` and for EVERY `2 * B`-copy POVM `Λ`, the average KL divergence from reference
    `ρ` to a hidden alternative `alt i` (`i ~ μ`) is at most `h`. Then for ANY adaptive protocol `P`
    using batches of size `≤ B` (with arbitrary output type `Out`, e.g. `Fin M → ℝ`), the average
    transcript KL divergence is at most `(expectedCopies P ρ / B) * h`. -/
theorem adaptive_batch_kl_reduction {d Out : Type} {ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B)
    (ρ : MState d) (μ : ProbDistribution ι) (alt : ι → MState d)
    (hac : ∀ (i : ι) (k : ℕ) (_hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      probExpect μ (fun i =>
        klDiv (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (alt i ⊗ᴹ^ (2 * B)))) ≤ h) :
    probExpect μ (fun i =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
              (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt i)))) ≤
      (h / (B : ℝ)) * AdaptiveBatchProtocol.expectedCopies P ρ := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      probExpect μ (fun i =>
        klDiv (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k))) ≤ (h / (B : ℝ)) * (k : ℝ) := by
    intro k hk m Λ
    by_cases hk0 : k = 0
    · subst hk0
      have hzero : ∀ i, klDiv (Λ.measure (ρ ⊗ᴹ^ 0)) (Λ.measure (alt i ⊗ᴹ^ 0)) = 0 := by
        intro i
        have heq : ρ ⊗ᴹ^ 0 = alt i ⊗ᴹ^ 0 := Subsingleton.allEq _ _
        rw [heq]
        unfold klDiv
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hp
        · rfl
        · rw [div_self hp, Real.log_one, mul_zero]
      simp [probExpect, hzero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let r := (B + k - 1) / k
      have hr_pos : 0 < r := Nat.div_pos (by omega) hk1
      have hB_le_rk : B ≤ r * k := by
        have hdm : k * r + (B + k - 1) % k = B + k - 1 := Nat.div_add_mod (B + k - 1) k
        have hmod : (B + k - 1) % k < k := Nat.mod_lt _ hk1
        rw [mul_comm]
        omega
      let Λpad := padRepeatPOVM hk1 hk Λ
      have hkl_pad : ∀ i : ι,
          klDiv (Λpad.measure (ρ ⊗ᴹ^ (2 * B))) (Λpad.measure (alt i ⊗ᴹ^ (2 * B))) =
            (r : ℝ) * klDiv (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)) := by
        intro i
        let e_out : Fin (m ^ r) ≃ (Fin r → Fin m) :=
          (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin m) = m ^ r)).symm
        have hrew : klDiv (Λpad.measure (ρ ⊗ᴹ^ (2 * B))) (Λpad.measure (alt i ⊗ᴹ^ (2 * B))) =
            klDiv (probProdPi (fun _ : Fin r => Λ.measure (ρ ⊗ᴹ^ k)))
              (probProdPi (fun _ : Fin r => Λ.measure (alt i ⊗ᴹ^ k))) := by
          unfold klDiv
          rw [← Equiv.sum_comp e_out]
          refine Finset.sum_congr rfl fun y_idx _ => ?_
          rw [padRepeatPOVM_measure_eq hk1 hk Λ ρ y_idx,
            padRepeatPOVM_measure_eq hk1 hk Λ (alt i) y_idx]
        rw [hrew, klDiv_probProdPi _ _ (fun _ => hac i k hk m Λ)]
        simp [Finset.sum_const]
      have havg_pad := h2B (m ^ r) Λpad
      simp_rw [hkl_pad] at havg_pad
      rw [probExpect_smul] at havg_pad
      have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      have hB_le_rkR : (B : ℝ) ≤ (r : ℝ) * (k : ℝ) := by exact_mod_cast hB_le_rk
      have hdiv : probExpect μ (fun i =>
          klDiv (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k))) ≤ h / (r : ℝ) := by
        rwa [le_div_iff₀ hr_posR, mul_comm]
      have hrate : h / (r : ℝ) ≤ (h / (B : ℝ)) * (k : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hr_posR hB_pos]
        nlinarith [hh, hB_le_rkR]
      exact hdiv.trans hrate
  exact AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg μ P
    (AdaptiveBatchProtocol.iidSupply ρ) (fun i => AdaptiveBatchProtocol.iidSupply (alt i))
    (h / (B : ℝ)) hac hstep

/-- Output-law corollary of `adaptive_batch_kl_reduction` when `Out` is finite. -/
theorem adaptive_batch_kl_reduction_output {d Out : Type} {ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] [Fintype ι] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B)
    (ρ : MState d) (μ : ProbDistribution ι) (alt : ι → MState d)
    (hac : ∀ (i : ι) (k : ℕ) (_hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      probExpect μ (fun i =>
        klDiv (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (alt i ⊗ᴹ^ (2 * B)))) ≤ h) :
    probExpect μ (fun i =>
        klDiv (AdaptiveBatchProtocol.protocolLaw P ρ) (AdaptiveBatchProtocol.protocolLaw P (alt i))) ≤
      (h / (B : ℝ)) * AdaptiveBatchProtocol.expectedCopies P ρ := by
  have htr := adaptive_batch_kl_reduction hB P ρ μ alt hac hh h2B
  refine (probExpect_mono μ fun i => ?_).trans htr
  exact AdaptiveBatchProtocol.adaptive_kl_output_le_transcript P
    (AdaptiveBatchProtocol.iidSupply ρ) (AdaptiveBatchProtocol.iidSupply (alt i)) (hac i)

end AdaptiveBatchReduction

/-! ## Section 2: Lemma I.3 — Fresh Symmetric Batches (`app_symmetric.tex`, `lem:sym-transfer`) -/

section SymmetricTransfer

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Register-permutation unitary matrix `P_π` on `Fin k → d`: `(P_π) x y = 1` iff `x ∘ π = y`. -/
def permMat (k : ℕ) (π : Equiv.Perm (Fin k)) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  fun x y => if x ∘ π = y then 1 else 0

omit [Fintype d] in
lemma permMat_one (k : ℕ) : (permMat (d := d) k 1) = 1 := by
  ext x y; simp [permMat, Matrix.one_apply]

lemma permMat_mul (k : ℕ) (π σ : Equiv.Perm (Fin k)) :
    permMat (d := d) k π * permMat (d := d) k σ = permMat (d := d) k (π * σ) := by
  ext x z
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (x ∘ π)]
  · simp only [↓reduceIte, one_mul]
    rfl
  · intro y _ hy
    have : ¬ (x ∘ ⇑π = y) := fun h => hy h.symm
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

omit [Fintype d] in
lemma permMat_conjTranspose (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (permMat (d := d) k π)ᴴ = permMat (d := d) k π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat]
  have hiff : y ∘ ⇑π = x ↔ x ∘ ⇑π⁻¹ = y := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : x ∘ ⇑π⁻¹ = y
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h')), star_zero]

lemma permMat_comm_piProd (k : ℕ) (π : Equiv.Perm (Fin k)) (A : Matrix d d ℂ) :
    permMat (d := d) k π * Matrix.piProd (fun _ : Fin k => A) =
      Matrix.piProd (fun _ : Fin k => A) * permMat (d := d) k π := by
  ext x y
  simp only [Matrix.mul_apply, permMat, Matrix.piProd]
  rw [Finset.sum_eq_single (x ∘ π)]
  · rw [Finset.sum_eq_single (y ∘ ⇑(π⁻¹))]
    · have h1 : (y ∘ ⇑(π⁻¹)) ∘ ⇑π = y := by funext i; simp
      simp only [↓reduceIte, one_mul, h1, mul_one]
      have h2 : (∏ i : Fin k, A (x (π i)) (y i)) = ∏ i : Fin k, A (x i) (y (π⁻¹ i)) := by
        rw [← Equiv.prod_comp π⁻¹]
        refine Finset.prod_congr rfl fun i _ => by simp
      exact h2
    · intro z _ hz
      have hne : z ∘ ⇑π ≠ y := by
        intro h; apply hz; funext i; rw [← h]; simp
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Orthogonal projection `Π_k = (k!)⁻¹ ∑_{π ∈ S_k} P_π` onto the symmetric subspace of
    `k` copies of `d`. -/
def symProj (k : ℕ) : HermitianMat (Fin k → d) ℂ :=
  ⟨((Nat.factorial k : ℝ)⁻¹ : ℂ) • ∑ π : Equiv.Perm (Fin k), permMat (d := d) k π, by
    change (((Nat.factorial k : ℝ)⁻¹ : ℂ) • ∑ π : Equiv.Perm (Fin k), permMat (d := d) k π)ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    simp_rw [permMat_conjTranspose]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun π => permMat (d := d) k π)⟩

omit [Fintype d] in
lemma symProj_mat (k : ℕ) :
    (symProj (d := d) k).mat =
      ((Nat.factorial k : ℝ)⁻¹ : ℂ) • ∑ π : Equiv.Perm (Fin k), permMat (d := d) k π :=
  rfl

lemma symProj_mul_permMat (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (symProj (d := d) k).mat * permMat (d := d) k σ = (symProj (d := d) k).mat := by
  simp only [symProj_mat, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  simp_rw [permMat_mul]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun π => permMat (d := d) k π)

lemma symProj_idem (k : ℕ) :
    (symProj (d := d) k).mat * (symProj (d := d) k).mat = (symProj (d := d) k).mat := by
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (symProj (d := d) k).mat * (symProj (d := d) k).mat
      = ((Nat.factorial k : ℝ)⁻¹ : ℂ) • ∑ σ : Equiv.Perm (Fin k),
          ((symProj (d := d) k).mat * permMat (d := d) k σ) := by
        nth_rw 2 [symProj_mat]
        rw [Matrix.mul_smul, Matrix.mul_sum]
    _ = ((Nat.factorial k : ℝ)⁻¹ : ℂ) • ∑ _σ : Equiv.Perm (Fin k), (symProj (d := d) k).mat := by
        simp_rw [symProj_mul_permMat]
    _ = (symProj (d := d) k).mat := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        rw [show ((Nat.factorial k : ℝ)⁻¹ : ℂ) * (Nat.factorial k : ℂ) = 1 by
          push_cast; exact inv_mul_cancel₀ hfac, one_smul]

lemma symProj_comm_piProd (k : ℕ) (A : Matrix d d ℂ) :
    (symProj (d := d) k).mat * Matrix.piProd (fun _ : Fin k => A) =
      Matrix.piProd (fun _ : Fin k => A) * (symProj (d := d) k).mat := by
  simp only [symProj_mat, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => permMat_comm_piProd k π A

/-- Unnormalized symmetric operator `W_k(ρ) = k! Π_k ρ^{⊗ k} = ∑_{π ∈ S_k} P_π ρ^{⊗ k}`
    (`app_symmetric.tex` L7). -/
def symWeight (k : ℕ) (ρ : MState d) : HermitianMat (Fin k → d) ℂ :=
  ⟨(Nat.factorial k : ℂ) • ((symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m), by
    have hcomm : (symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m = (ρ ⊗ᴹ^ k).m * (symProj (d := d) k).mat :=
      symProj_comm_piProd k ρ.m
    change ((Nat.factorial k : ℂ) • ((symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m))ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def,
      show (starRingEnd ℂ) (Nat.factorial k : ℂ) = (Nat.factorial k : ℂ) by simp,
      Matrix.conjTranspose_mul, (ρ ⊗ᴹ^ k).Hermitian.eq, (symProj (d := d) k).H.eq, hcomm]⟩

lemma symWeight_mat (k : ℕ) (ρ : MState d) :
    (symWeight k ρ).mat = (Nat.factorial k : ℂ) • ((symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m) :=
  rfl

lemma symWeight_mat_eq_sum (k : ℕ) (ρ : MState d) :
    (symWeight k ρ).mat = ∑ π : Equiv.Perm (Fin k), permMat (d := d) k π * (ρ ⊗ᴹ^ k).m := by
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [symWeight_mat, symProj_mat, Matrix.smul_mul, smul_smul]
  rw [show (Nat.factorial k : ℂ) * ((Nat.factorial k : ℝ)⁻¹ : ℂ) = 1 by
    push_cast; exact mul_inv_cancel₀ hfac, one_smul, Finset.sum_mul]

lemma symWeight_nonneg (k : ℕ) (ρ : MState d) : 0 ≤ symWeight k ρ := by
  rw [HermitianMat.zero_le_iff]
  have hcomm : (symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m = (ρ ⊗ᴹ^ k).m * (symProj (d := d) k).mat :=
    symProj_comm_piProd k ρ.m
  have heq : (symWeight k ρ).mat =
      (Nat.factorial k : ℝ) • ((symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m * (symProj (d := d) k).matᴴ) := by
    rw [(symProj (d := d) k).H.eq, Matrix.mul_assoc, ← hcomm,
      ← Matrix.mul_assoc, symProj_idem k]
    simp [symWeight, Algebra.smul_def]
  rw [heq]
  exact ((ρ ⊗ᴹ^ k).psd.mul_mul_conjTranspose_same (symProj (d := d) k).mat).smul
    (Nat.cast_nonneg _)

/-- Normalization constant `Z_k(ρ) = Tr(W_k(ρ))` (`app_symmetric.tex` L8). -/
def symPartition (k : ℕ) (ρ : MState d) : ℝ := (symWeight k ρ).trace

/-- Eigenvalue sum representation of `Z_k(ρ)` via diagonalization of `ρ`. -/
lemma symPartition_eq_perm_eig_sum (k : ℕ) (ρ : MState d) :
    symPartition k ρ =
      ∑ π : Equiv.Perm (Fin k), ∑ x : Fin k → d,
        if x ∘ π = x then ∏ t : Fin k, ρ.Hermitian.eigenvalues (x t) else 0 := by
  let U := ρ.Hermitian.eigenvectorUnitary
  let ev := ρ.Hermitian.eigenvalues
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hspec : ρ.m = U.val * D * U.valᴴ := hermitian_spectral_eq ρ.M
  let Uk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => U.val)
  let Dk : Matrix (Fin k → d) (Fin k → d) ℂ := Matrix.piProd (fun _ : Fin k => D)
  have hUk_unitary : Ukᴴ * Uk = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uk, Matrix.piProd, RCLike.star_def]
    change ∑ z : Fin k → d, ((starRingEnd ℂ) (∏ t, U.val (z t) (x t))) * (∏ t, U.val (z t) (y t)) =
      (1 : Matrix (Fin k → d) (Fin k → d) ℂ) x y
    simp_rw [map_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t a => (starRingEnd ℂ) (U.val a (x t)) * U.val a (y t))]
    have hU : U.valᴴ * U.val = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp U.2; simpa [Matrix.star_eq_conjTranspose] using this
    have hcoord : ∀ t : Fin k, (∑ a : d, (starRingEnd ℂ) (U.val a (x t)) * U.val a (y t)) =
        (1 : Matrix d d ℂ) (x t) (y t) := by
      intro t
      have := congrFun (congrFun hU (x t)) (y t)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using this
    simp_rw [hcoord, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hρk : (ρ ⊗ᴹ^ k).m = Uk * Dk * Ukᴴ := by
    have hm2 : ∀ X Y : Matrix d d ℂ,
        Matrix.piProd (fun _ : Fin k => X * Y) =
          Matrix.piProd (fun _ : Fin k => X) * Matrix.piProd (fun _ : Fin k => Y) := by
      intro X Y; ext a b
      simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact Fintype.prod_sum (fun t w => X (a t) w * Y w (b t))
    have hUkH : Ukᴴ = Matrix.piProd (fun _ : Fin k => U.valᴴ) := by
      ext a b; simp [Uk, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
    rw [hUkH, ← hm2, ← hm2]
    change Matrix.piProd (fun _ : Fin k => ρ.m) = Matrix.piProd (fun _ : Fin k => U.val * D * U.valᴴ)
    rw [hspec]
  have htr_pi : ∀ π : Equiv.Perm (Fin k),
      ((permMat (d := d) k π * (ρ ⊗ᴹ^ k).m).trace).re =
        ∑ x : Fin k → d, if x ∘ π = x then ∏ t : Fin k, ev (x t) else 0 := by
    intro π
    have htrC : (permMat (d := d) k π * (ρ ⊗ᴹ^ k).m).trace =
        (permMat (d := d) k π * Dk).trace := by
      rw [hρk]
      calc
        (permMat (d := d) k π * (Uk * Dk * Ukᴴ)).trace
          = (Ukᴴ * (permMat (d := d) k π * Uk * Dk)).trace := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc,
              Matrix.mul_assoc]
        _ = (Ukᴴ * Uk * (permMat (d := d) k π * Dk)).trace := by
            have hc := permMat_comm_piProd k π U.val
            rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (permMat (d := d) k π * Dk).trace := by rw [hUk_unitary, Matrix.one_mul]
    rw [htrC]
    have hdiag : (permMat (d := d) k π * Dk).trace =
        ∑ x : Fin k → d, if x ∘ π = x then (∏ t : Fin k, (ev (x t) : ℂ)) else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMat, Dk, Matrix.piProd, D,
        Matrix.diagonal]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        obtain ⟨t, ht⟩ : ∃ t, y t ≠ x t := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        have : (∏ t : Fin k, if y t = x t then (ev (y t) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [← Complex.ofReal_prod, Complex.ofReal_re]
    · simp
  unfold symPartition
  rw [HermitianMat.trace_eq_re_trace, symWeight_mat_eq_sum, Matrix.trace_sum, RCLike.re_to_complex,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun π _ => htr_pi π

/-- Operator norm bound on eigenvalues of a mixed state: `0 ≤ ev i ≤ ‖ρ.m‖`. -/
lemma mstate_eigenvalues_le_opNorm (ρ : MState d) (i : d) :
    ρ.Hermitian.eigenvalues i ≤ ‖ρ.m‖ := by
  have : Nonempty d := ⟨i⟩
  have hmem : ρ.Hermitian.eigenvalues i ∈ spectrum ℝ ρ.m := by
    rw [ρ.Hermitian.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
  have hnn : 0 ≤ ρ.Hermitian.eigenvalues i := ρ.psd.eigenvalues_nonneg i
  simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using spectrum.norm_le_norm_of_mem hmem

/-- **Cycle-count partition bound (`eq:cycle-count`, `app_symmetric.tex` L11–17):**
    For any mixed state `ρ` with `h = ‖ρ.m‖` and any `k : ℕ`:
    `1 ≤ Z_k(ρ) ≤ ∏_{t=0}^{k-1} (1 + t h) ≤ exp(k^2 h / 2)`. -/
theorem sym_cycle_count_bound (k : ℕ) (ρ : MState d) :
    let h := ‖ρ.m‖
    1 ≤ symPartition k ρ ∧
    symPartition k ρ ≤ ∏ t : Fin k, (1 + (t : ℝ) * h) ∧
    (∏ t : Fin k, (1 + (t : ℝ) * h)) ≤ Real.exp ((k : ℝ) ^ 2 * h / 2) := by
  intro h
  let ev := ρ.Hermitian.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := ρ.psd.eigenvalues_nonneg
  have hev_le : ∀ i, ev i ≤ h := mstate_eigenvalues_le_opNorm ρ
  have hev_sum : ∑ i : d, ev i = 1 := mstate_sum_eigenvalues ρ
  -- Recursive helper on `S(n) = ∑_{π ∈ S_n} ∑_{x : x ∘ π = x} ∏ ev (x t)`.
  let S : ℕ → ℝ := fun n =>
    ∑ π : Equiv.Perm (Fin n), ∑ x : Fin n → d,
      if x ∘ π = x then ∏ t : Fin n, ev (x t) else 0
  have hZ_eq : symPartition k ρ = S k := symPartition_eq_perm_eig_sum k ρ
  have hS_lower : ∀ n : ℕ, 1 ≤ S n := by
    intro n
    have h1 : (∑ x : Fin n → d, if x ∘ (1 : Equiv.Perm (Fin n)) = x then
        ∏ t : Fin n, ev (x t) else 0) ≤ S n :=
      Finset.single_le_sum (f := fun π : Equiv.Perm (Fin n) => ∑ x : Fin n → d,
        if x ∘ π = x then ∏ t : Fin n, ev (x t) else 0)
        (fun π _ => Finset.sum_nonneg fun x _ => by
          split_ifs
          · exact Finset.prod_nonneg fun t _ => hev_nn _
          · exact le_rfl)
        (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    have h1_val : (∑ x : Fin n → d, if x ∘ (1 : Equiv.Perm (Fin n)) = x then
        ∏ t : Fin n, ev (x t) else 0) = 1 := by
      have hid : ∀ x : Fin n → d, x ∘ (1 : Equiv.Perm (Fin n)) = x := fun _ => rfl
      simp only [hid, ↓reduceIte]
      rw [← Fintype.prod_sum (fun (_ : Fin n) i => ev i)]
      simp [hev_sum]
    linarith
  have hS_step : ∀ n : ℕ, S (n + 1) ≤ (1 + (n : ℝ) * h) * S n := by
    intro n
    -- Decompose `π ∈ Perm (Fin (n + 1))` as `(p, e) ∈ Fin (n + 1) × Perm (Fin n)`.
    have hdecomp : S (n + 1) =
        ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), ∑ x : Fin (n + 1) → d,
          if x ∘ (Equiv.Perm.decomposeFin.symm (p, e)) = x then
            ∏ t : Fin (n + 1), ev (x t) else 0 := by
      dsimp only [S]
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    rw [hdecomp, Fin.sum_univ_succ]
    -- Case `p = 0`: `x 0` is free and `x ∘ Fin.succ` is fixed by `e`.
    have hp0 : (∑ e : Equiv.Perm (Fin n), ∑ x : Fin (n + 1) → d,
        if x ∘ (Equiv.Perm.decomposeFin.symm (0, e)) = x then
          ∏ t : Fin (n + 1), ev (x t) else 0) = S n := by
      refine Finset.sum_congr rfl fun e _ => ?_
      let e_fun : d × (Fin n → d) ≃ (Fin (n + 1) → d) :=
        { toFun := fun ay => Fin.cons ay.1 ay.2
          invFun := fun x => (x 0, fun j => x j.succ)
          left_inv := fun ⟨a, y⟩ => by ext <;> simp
          right_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e_fun, Fintype.sum_prod_type]
      have hcond : ∀ (a : d) (y : Fin n → d),
          (e_fun (a, y)) ∘ (Equiv.Perm.decomposeFin.symm (0, e)) = e_fun (a, y) ↔ y ∘ e = y := by
        intro a y
        constructor
        · intro hx; funext j
          have := congrFun hx j.succ
          simpa [e_fun, Equiv.Perm.decomposeFin_symm_apply_succ] using this
        · intro hy; funext i
          refine Fin.cases ?_ ?_ i
          · simp [e_fun, Equiv.Perm.decomposeFin_symm_apply_zero]
          · intro j
            simpa [e_fun, Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun hy j
      have hsum_ay : (∑ a : d, ∑ y : Fin n → d,
          if (e_fun (a, y)) ∘ (Equiv.Perm.decomposeFin.symm (0, e)) = e_fun (a, y) then
            ∏ t : Fin (n + 1), ev (e_fun (a, y) t) else 0) =
          (∑ a : d, ev a) * (∑ y : Fin n → d, if y ∘ e = y then ∏ t : Fin n, ev (y t) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∘ e = y
        · rw [ite_eq_left ((hcond a y).mpr hy), ite_eq_left hy]
          simp [e_fun, Fin.prod_univ_succ]
        · rw [ite_eq_right (mt (hcond a y).mp hy), ite_eq_right hy, mul_zero]
      rw [hsum_ay, hev_sum, one_mul]
    -- Case `p = q.succ`: `x 0` is forced to equal `x q.succ` and `y ∘ e = y`.
    have hpq : ∀ q : Fin n,
        (∑ e : Equiv.Perm (Fin n), ∑ x : Fin (n + 1) → d,
          if x ∘ (Equiv.Perm.decomposeFin.symm (q.succ, e)) = x then
            ∏ t : Fin (n + 1), ev (x t) else 0) ≤ h * S n := by
      intro q
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      let e_fun : d × (Fin n → d) ≃ (Fin (n + 1) → d) :=
        { toFun := fun ay => Fin.cons ay.1 ay.2
          invFun := fun x => (x 0, fun j => x j.succ)
          left_inv := fun ⟨a, y⟩ => by ext <;> simp
          right_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e_fun, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hcond : ∀ a : d,
          (e_fun (a, y)) ∘ (Equiv.Perm.decomposeFin.symm (q.succ, e)) = e_fun (a, y) ↔
            (a = y q ∧ y ∘ e = y) := by
        intro a
        constructor
        · intro hx
          have h0 : y q = a := by
            have := congrFun hx 0
            simpa [e_fun, Equiv.Perm.decomposeFin_symm_apply_zero] using this
          refine ⟨h0.symm, ?_⟩
          funext j
          have hj := congrFun hx j.succ
          simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] at hj
          by_cases hej : e j = q
          · rw [hej, Equiv.swap_apply_right] at hj
            simp only [e_fun, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ] at hj
            simp only [Function.comp_apply, hej, h0, hj]
          · have hne1 : (e j).succ ≠ 0 := Fin.succ_ne_zero _
            have hne2 : (e j).succ ≠ q.succ := fun h' => hej (Fin.succ_injective _ h')
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hj
            simpa [e_fun] using hj
        · rintro ⟨rfl, hy⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [e_fun, Equiv.Perm.decomposeFin_symm_apply_zero]
          · intro j
            simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
            by_cases hej : e j = q
            · rw [hej, Equiv.swap_apply_right]
              have := congrFun hy j
              rw [Function.comp_apply, hej] at this
              simpa [e_fun] using this
            · have hne1 : (e j).succ ≠ 0 := Fin.succ_ne_zero _
              have hne2 : (e j).succ ≠ q.succ := fun h' => hej (Fin.succ_injective _ h')
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simpa [e_fun] using congrFun hy j
      simp_rw [hcond]
      by_cases hy : y ∘ e = y
      · simp only [hy, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single (y q)]
        · simp only [↓reduceIte, e_fun, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          exact mul_le_mul_of_nonneg_right (hev_le (y q)) (Finset.prod_nonneg fun t _ => hev_nn _)
        · intro a _ ha; simp [ha]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp [hy]
    rw [hp0]
    have hsum_q : (∑ q : Fin n, ∑ e : Equiv.Perm (Fin n), ∑ x : Fin (n + 1) → d,
        if x ∘ (Equiv.Perm.decomposeFin.symm (q.succ, e)) = x then
          ∏ t : Fin (n + 1), ev (x t) else 0) ≤ ∑ _q : Fin n, (h * S n) :=
      Finset.sum_le_sum fun q _ => hpq q
    calc
      S n + (∑ q : Fin n, ∑ e : Equiv.Perm (Fin n), ∑ x : Fin (n + 1) → d,
          if x ∘ (Equiv.Perm.decomposeFin.symm (q.succ, e)) = x then
            ∏ t : Fin (n + 1), ev (x t) else 0)
        ≤ S n + ∑ _q : Fin n, (h * S n) := by linarith
      _ = (1 + (n : ℝ) * h) * S n := by simp [Finset.sum_const]; ring
  have hS_upper : ∀ n : ℕ, S n ≤ ∏ t : Fin n, (1 + (t : ℝ) * h) := by
    intro n
    induction n with
    | zero =>
        simp only [S]
        have hS0 : (∑ π : Equiv.Perm (Fin 0), ∑ x : Fin 0 → d,
            if x ∘ π = x then ∏ t : Fin 0, ev (x t) else 0) = 1 := by
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
          · rw [Finset.sum_eq_single Fin.elim0]
            · simp
            · intro x _ hx; exact False.elim (hx (funext fun i => i.elim0))
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · intro π _ hπ; exact False.elim (hπ (Equiv.ext fun i => i.elim0))
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        exact hS0.le
    | succ n ih =>
        rw [Fin.prod_univ_castSucc]
        have hnn : 0 ≤ 1 + (n : ℝ) * h := by positivity
        calc
          S (n + 1) ≤ (1 + (n : ℝ) * h) * S n := hS_step n
          _ ≤ (1 + (n : ℝ) * h) * ∏ t : Fin n, (1 + (t : ℝ) * h) :=
              mul_le_mul_of_nonneg_left ih hnn
          _ = (∏ t : Fin n, (1 + (t : ℝ) * h)) * (1 + (n : ℝ) * h) := mul_comm _ _
  have hprod_exp : (∏ t : Fin k, (1 + (t : ℝ) * h)) ≤ Real.exp ((k : ℝ) ^ 2 * h / 2) := by
    have hterm : ∀ t : Fin k, 1 + (t : ℝ) * h ≤ Real.exp ((t : ℝ) * h) := fun t => by
      linarith [Real.add_one_le_exp ((t : ℝ) * h)]
    have hnn : ∀ t : Fin k, 0 ≤ 1 + (t : ℝ) * h := fun t => by positivity
    have hle1 : (∏ t : Fin k, (1 + (t : ℝ) * h)) ≤ ∏ t : Fin k, Real.exp ((t : ℝ) * h) := by
      have aux : ∀ (s : Finset (Fin k)),
          ∏ t ∈ s, (1 + (t : ℝ) * h) ≤ ∏ t ∈ s, Real.exp ((t : ℝ) * h) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a) ihs (Finset.prod_nonneg fun t _ => hnn t) (Real.exp_pos _).le
      exact aux Finset.univ
    rw [← Real.exp_sum] at hle1
    refine hle1.trans (Real.exp_le_exp.mpr ?_)
    rw [← Finset.sum_mul]
    have hsum_le : (∑ t : Fin k, (t : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
      have hnat_all : ∀ n : ℕ, 2 * (∑ t : Fin n, t.val) ≤ n * n := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            calc
              2 * ((∑ t : Fin m, t.val) + m) = 2 * (∑ t : Fin m, t.val) + 2 * m := by ring
              _ ≤ m * m + 2 * m := Nat.add_le_add_right ihm (2 * m)
              _ ≤ (m + 1) * (m + 1) := by nlinarith
      have hcast : (2 : ℝ) * (∑ t : Fin k, (t : ℝ)) ≤ (k : ℝ) * (k : ℝ) := by
        exact_mod_cast hnat_all k
      nlinarith
    have hnn_h : 0 ≤ h := norm_nonneg _
    nlinarith
  exact ⟨hZ_eq ▸ hS_lower k, hZ_eq ▸ hS_upper k, hprod_exp⟩

/-- Normalized symmetric state `ω_k(ρ) = W_k(ρ) / Z_k(ρ)` (`app_symmetric.tex` L8). -/
def symState (k : ℕ) (ρ : MState d) : MState (Fin k → d) where
  M := (symPartition k ρ)⁻¹ • symWeight k ρ
  nonneg := by
    have hZ1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
    exact smul_nonneg (inv_nonneg.mpr (by linarith)) (symWeight_nonneg k ρ)
  tr := by
    have hZ1 : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ (by linarith)

/-- Fresh symmetric batch supply `symSupply ρ` supplying `ω_k(ρ)` to each `k`-copy batch. -/
def symSupply {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {B : ℕ} :
    AdaptiveBatchProtocol.BatchSupply d B :=
  fun k _ => symState k ρ

/-- Sign value `±1` for a Boolean coin `b : Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by cases b <;> norm_num [boolSign]

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> norm_num [boolSign]

/-- Random-phase pure state `|ψ_s⟩ = ∑_i s_i √p_i |i⟩` in the eigenbasis of `ρ`
    (`app_symmetric.tex` L22–24). -/
def randPhaseKet (ρ : MState d) (s : d → Bool) : Ket d where
  vec := ρ.Hermitian.eigenvectorUnitary.val.mulVec
    (fun i => ((boolSign (s i) * Real.sqrt (ρ.Hermitian.eigenvalues i) : ℝ) : ℂ))
  normalized' := by
    let U := ρ.Hermitian.eigenvectorUnitary
    let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (ρ.Hermitian.eigenvalues i) : ℝ) : ℂ)
    have hnorm : ∑ i : d, ‖(U.val.mulVec v) i‖ ^ 2 = ∑ i : d, ‖v i‖ ^ 2 := by
      have hU : U.valᴴ * U.val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp U.2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hinner : ∀ w : d → ℂ, (∑ i : d, ‖w i‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := by
        intro w
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hinner (U.val.mulVec v), hinner v]
      congr 1
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
    rw [hnorm]
    have hv : ∀ i : d, ‖v i‖ ^ 2 = ρ.Hermitian.eigenvalues i := by
      intro i
      dsimp only [v]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, boolSign_sq, one_mul,
        Real.sq_sqrt (ρ.psd.eigenvalues_nonneg i)]
    simp_rw [hv]
    exact mstate_sum_eigenvalues ρ

/-- Density matrix `|ψ_s⟩⟨ψ_s|` of the random-phase pure state. -/
def randPhaseState (ρ : MState d) (s : d → Bool) : MState d :=
  MState.pure (randPhaseKet ρ s)

/-- Helper: expectation of a product of `s_i` over uniform `s : d → Bool` vanishes whenever
    some coordinate has odd multiplicity. -/
lemma expect_boolSign_prod_eq_ite {k : ℕ} (idx : Fin k → d) :
    probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => ∏ t : Fin k, boolSign (s (idx t))) =
      if ∀ a : d, Even (Finset.univ.filter (fun t : Fin k => idx t = a)).card then 1 else 0 := by
  by_cases heven : ∀ a : d, Even (Finset.univ.filter (fun t : Fin k => idx t = a)).card
  · rw [ite_eq_left heven]
    have hconst : ∀ s : d → Bool, (∏ t : Fin k, boolSign (s (idx t))) = 1 := by
      intro s
      have hgrp : ∏ t : Fin k, boolSign (s (idx t)) =
          ∏ a : d, (boolSign (s a)) ^ (Finset.univ.filter (fun t : Fin k => idx t = a)).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2]
      rw [hgrp]
      refine Finset.prod_eq_one fun a _ => ?_
      rcases heven a with ⟨m, hm⟩
      rw [hm, ← two_mul, pow_mul, boolSign_sq, one_pow]
    simp_rw [hconst]
    exact probExpect_const _ 1
  · rw [ite_eq_right heven]
    push Not at heven
    rcases heven with ⟨a₀, ha₀_odd⟩
    rw [Nat.not_even_iff_odd] at ha₀_odd
    -- Flipping bit `a₀` is an involution on `d → Bool` that negates the product.
    let flip : (d → Bool) ≃ (d → Bool) :=
      { toFun := fun s a => if a = a₀ then !(s a) else s a
        invFun := fun s a => if a = a₀ then !(s a) else s a
        left_inv := fun s => by funext a; dsimp only; split_ifs <;> simp
        right_inv := fun s => by funext a; dsimp only; split_ifs <;> simp }
    have hneg : ∀ s : d → Bool,
        (∏ t : Fin k, boolSign ((flip s) (idx t))) = -(∏ t : Fin k, boolSign (s (idx t))) := by
      intro s
      have hsplit : ∀ t : Fin k,
          boolSign ((flip s) (idx t)) =
            (if idx t = a₀ then (-1 : ℝ) else 1) * boolSign (s (idx t)) := by
        intro t
        dsimp only [flip, Equiv.coe_fn_mk]
        by_cases ht : idx t = a₀
        · rw [ite_eq_left ht, ite_eq_left ht]; cases s (idx t) <;> norm_num [boolSign]
        · rw [ite_eq_right ht, ite_eq_right ht, one_mul]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hfac : (∏ t : Fin k, if idx t = a₀ then (-1 : ℝ) else 1) = -1 := by
        rw [← Finset.prod_filter]
        simp only [Finset.prod_const]
        exact Odd.neg_one_pow ha₀_odd
      rw [hfac, neg_one_mul]
    have hsum_eq : probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ∏ t : Fin k, boolSign (s (idx t))) =
        -probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => ∏ t : Fin k, boolSign (s (idx t))) := by
      simp only [probExpect, ProbDistribution.uniform_def]
      conv_lhs => rw [← Equiv.sum_comp flip]
      simp_rw [hneg, mul_neg, Finset.sum_neg_distrib]
    linarith

lemma randPhaseState_exp_val_eq (ρ : MState d) (s : d → Bool) (A : HermitianMat d ℂ) :
    let B := (ρ.Hermitian.eigenvectorUnitary.valᴴ * A.mat * ρ.Hermitian.eigenvectorUnitary.val)
    (randPhaseState ρ s).exp_val A =
      ∑ i : d, ∑ j : d,
        boolSign (s i) * boolSign (s j) *
          Real.sqrt (ρ.Hermitian.eigenvalues i) * Real.sqrt (ρ.Hermitian.eigenvalues j) *
          (B i j).re := by
  intro B
  let U := ρ.Hermitian.eigenvectorUnitary
  let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (ρ.Hermitian.eigenvalues i) : ℝ) : ℂ)
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  have hpure_mat : (randPhaseState ρ s).m =
      Matrix.of (fun a b => (U.val.mulVec v) a * star ((U.val.mulVec v) b)) := by
    ext a b; rfl
  have htr : ((randPhaseState ρ s).m * A.mat).trace = star (U.val.mulVec v) ⬝ᵥ A.mat.mulVec (U.val.mulVec v) := by
    rw [hpure_mat]
    set w := U.val.mulVec v
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hquad : star (U.val.mulVec v) ⬝ᵥ A.mat.mulVec (U.val.mulVec v) = star v ⬝ᵥ B.mulVec v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [MState.mat_M, htr, hquad]
  have hdot : (star v ⬝ᵥ B.mulVec v).re =
      ∑ i : d, ∑ j : d,
        boolSign (s i) * boolSign (s j) *
          Real.sqrt (ρ.Hermitian.eigenvalues i) * Real.sqrt (ρ.Hermitian.eigenvalues j) *
          (B i j).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hv_real : ∀ t, star (v t) = v t := fun t => by simp [v]
    rw [hv_real]
    dsimp only [v]
    have hc : ((boolSign (s i) * Real.sqrt (ρ.Hermitian.eigenvalues i) : ℝ) : ℂ) *
        (B i j * ((boolSign (s j) * Real.sqrt (ρ.Hermitian.eigenvalues j) : ℝ) : ℂ)) =
        ((boolSign (s i) * boolSign (s j) *
          Real.sqrt (ρ.Hermitian.eigenvalues i) * Real.sqrt (ρ.Hermitian.eigenvalues j) : ℝ) : ℂ) *
          B i j := by
      push_cast; ring
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hdot

/-- **Lemma I.3 (Mean, `app_symmetric.tex` L24–25):**
    For any Hermitian observable `A`, `E_s[⟨A⟩_{ψ_s}] = Tr(ρ A)`. -/
theorem randPhase_mean (ρ : MState d) (A : HermitianMat d ℂ) :
    probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (randPhaseState ρ s).exp_val A) = ρ.exp_val A := by
  let U := ρ.Hermitian.eigenvectorUnitary
  let ev := ρ.Hermitian.eigenvalues
  let B := U.valᴴ * A.mat * U.val
  have hrew : (fun s => (randPhaseState ρ s).exp_val A) =
      fun s => ∑ i : d, ∑ j : d,
        (Real.sqrt (ev i) * Real.sqrt (ev j) * (B i j).re) *
          (∏ t : Fin 2, boolSign (s (![i, j] t))) := by
    funext s
    rw [randPhaseState_exp_val_eq ρ s A]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.prod_univ_two]; ring
  rw [hrew]
  -- Swap `probExpect` inside the finite double sum.
  have hswap : ∀ (f : d → (d → Bool) → ℝ),
      probExpect (ProbDistribution.uniform (α := d → Bool)) (fun s => ∑ a : d, f a s) =
        ∑ a : d, probExpect (ProbDistribution.uniform (α := d → Bool)) (f a) := by
    intro f
    simp only [probExpect, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ i : d,
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ∑ j : d,
          (Real.sqrt (ev i) * Real.sqrt (ev j) * (B i j).re) *
            (∏ t : Fin 2, boolSign (s (![i, j] t)))) =
        ev i * (B i i).re := by
    intro i
    rw [hswap]
    rw [Finset.sum_eq_single i]
    · rw [probExpect_smul, expect_boolSign_prod_eq_ite]
      have hev2 : ∀ a : d, Even (Finset.univ.filter (fun t : Fin 2 => ![i, i] t = a)).card := by
        intro a
        by_cases ha : i = a
        · subst ha
          have : (Finset.univ.filter (fun t : Fin 2 => ![i, i] t = i)) = Finset.univ := by
            ext t; fin_cases t <;> simp
          rw [this, Finset.card_univ, Fintype.card_fin]; exact ⟨1, rfl⟩
        · have : (Finset.univ.filter (fun t : Fin 2 => ![i, i] t = a)) = ∅ := by
            ext t; fin_cases t <;> simp [ha]
          rw [this, Finset.card_empty]; exact ⟨0, rfl⟩
      rw [ite_eq_left hev2, mul_one, Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg i)]
    · intro j _ hji
      rw [probExpect_smul, expect_boolSign_prod_eq_ite]
      have hnot : ¬ ∀ a : d, Even (Finset.univ.filter (fun t : Fin 2 => ![i, j] t = a)).card := by
        intro hall
        have h1 : (Finset.univ.filter (fun t : Fin 2 => ![i, j] t = i)) = {0} := by
          ext t; fin_cases t <;> simp [hji]
        have := hall i
        rw [h1, Finset.card_singleton] at this
        exact Nat.not_even_one this
      rw [ite_eq_right hnot, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hinner]
  -- Match `∑ i, ev i * (B i i).re = Tr(ρ A)`.
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  have hspec : ρ.m = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ :=
    hermitian_spectral_eq ρ.M
  rw [MState.mat_M, hspec]
  have htr : (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ * A.mat).trace =
      (Matrix.diagonal (fun i => (ev i : ℂ)) * B).trace := by
    dsimp only [B]
    rw [Matrix.mul_assoc U.val, Matrix.mul_assoc U.val, Matrix.trace_mul_comm U.val]
    simp [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Lemma I.3 (Variance, `app_symmetric.tex` L25–26, L34–36):**
    For any Hermitian contraction `A` (`‖A.mat‖ ≤ 1`),
    `Var_s(⟨A⟩_{ψ_s}) ≤ 2 * ‖ρ.m‖`. -/
theorem randPhase_variance_le (ρ : MState d) (A : HermitianMat d ℂ) (hA : ‖A.mat‖ ≤ 1) :
    probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * ‖ρ.m‖ := by
  let U := ρ.Hermitian.eigenvectorUnitary
  let ev := ρ.Hermitian.eigenvalues
  let B := U.valᴴ * A.mat * U.val
  have hBH : B.IsHermitian := by
    change Bᴴ = B
    simp [B, Matrix.conjTranspose_mul, A.H.eq, Matrix.mul_assoc]
  have hB_re_symm : ∀ i j, (B j i).re = (B i j).re := by
    intro i j
    have := congrFun (congrFun hBH.eq j) i
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at this
    rw [← this, Complex.conj_re]
  have hmean_eq : ρ.exp_val A = ∑ i : d, ev i * (B i i).re := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    have hspec : ρ.m = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ :=
      hermitian_spectral_eq ρ.M
    rw [MState.mat_M, hspec]
    have htr : (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ * A.mat).trace =
        (Matrix.diagonal (fun i => (ev i : ℂ)) * B).trace := by
      dsimp only [B]
      rw [Matrix.mul_assoc U.val, Matrix.mul_assoc U.val, Matrix.trace_mul_comm U.val]
      simp [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Centered deviation equals off-diagonal sum.
  let c : d → d → ℝ := fun i j =>
    if i = j then 0 else Real.sqrt (ev i) * Real.sqrt (ev j) * (B i j).re
  have hdev : ∀ s : d → Bool,
      (randPhaseState ρ s).exp_val A - ρ.exp_val A =
        ∑ p : d × d, c p.1 p.2 * (boolSign (s p.1) * boolSign (s p.2)) := by
    intro s
    rw [randPhaseState_exp_val_eq ρ s A, hmean_eq, Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : (∑ j : d, boolSign (s i) * boolSign (s j) *
        Real.sqrt (ev i) * Real.sqrt (ev j) * (B i j).re) =
        ev i * (B i i).re + ∑ j : d, c i j * (boolSign (s i) * boolSign (s j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hterm_i : boolSign (s i) * boolSign (s i) *
          Real.sqrt (ev i) * Real.sqrt (ev i) * (B i i).re = ev i * (B i i).re := by
        rw [boolSign_mul_self, one_mul, Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg i)]
      rw [hterm_i]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hc0 : c i i = 0 := ite_eq_left rfl
      rw [hc0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp only [c, ite_eq_right hij]; ring
    linarith
  have hswap : ∀ (f : d × d → (d → Bool) → ℝ),
      probExpect (ProbDistribution.uniform (α := d → Bool)) (fun s => ∑ a : d × d, f a s) =
        ∑ a : d × d, probExpect (ProbDistribution.uniform (α := d → Bool)) (f a) := by
    intro f; simp only [probExpect, Finset.mul_sum]; exact Finset.sum_comm
  -- Expand the square and take expectation over uniform `s`.
  have hvar_eq : probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2) =
      2 * ∑ p : d × d, (c p.1 p.2) ^ 2 := by
    have hsq : ∀ s : d → Bool, ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2 =
        ∑ p : d × d, ∑ q : d × d,
          (c p.1 p.2 * c q.1 q.2) * (∏ t : Fin 4, boolSign (s (![p.1, p.2, q.1, q.2] t))) := by
      intro s
      rw [hdev s, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Fin.prod_univ_four]; ring
    simp_rw [hsq]
    rw [hswap]
    have hterm : ∀ p : d × d,
        probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => ∑ q : d × d,
            (c p.1 p.2 * c q.1 q.2) * (∏ t : Fin 4, boolSign (s (![p.1, p.2, q.1, q.2] t)))) =
          2 * (c p.1 p.2) ^ 2 := by
      intro ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        simp only [c, ↓reduceIte, zero_mul, Finset.sum_const_zero, probExpect, mul_zero,
          zero_pow two_ne_zero]
      · rw [hswap]
        have hq : ∀ q : d × d,
            probExpect (ProbDistribution.uniform (α := d → Bool))
              (fun s => (c i j * c q.1 q.2) *
                (∏ t : Fin 4, boolSign (s (![i, j, q.1, q.2] t)))) =
              if q = (i, j) ∨ q = (j, i) then (c i j) ^ 2 else 0 := by
          intro ⟨k, l⟩
          rw [probExpect_smul, expect_boolSign_prod_eq_ite]
          by_cases hkl : k = l
          · subst hkl
            have hne1 : ¬ ((k, k) = (i, j) ∨ (k, k) = (j, i)) := by
              rintro (h | h) <;> exact hij (by cases h; rfl)
            rw [ite_eq_right hne1]; simp [c]
          · by_cases hmatch : (k, l) = (i, j) ∨ (k, l) = (j, i)
            · rw [ite_eq_left hmatch]
              have hev4 : ∀ a : d,
                  Even (Finset.univ.filter (fun t : Fin 4 => ![i, j, k, l] t = a)).card := by
                intro a
                rcases hmatch with hm | hm <;> cases hm
                · by_cases hai : i = a
                  · subst hai
                    have : Finset.univ.filter (fun t : Fin 4 => ![i, j, i, j] t = i) = {0, 2} := by
                      ext t; fin_cases t <;> simp [Ne.symm hij]
                    rw [this]; decide
                  · by_cases haj : j = a
                    · subst haj
                      have : Finset.univ.filter (fun t : Fin 4 => ![i, j, i, j] t = j) = {1, 3} := by
                        ext t; fin_cases t <;> simp [hij]
                      rw [this]; decide
                    · have : Finset.univ.filter (fun t : Fin 4 => ![i, j, i, j] t = a) = ∅ := by
                        ext t; fin_cases t <;> simp [hai, haj]
                      rw [this]; decide
                · by_cases hai : i = a
                  · subst hai
                    have : Finset.univ.filter (fun t : Fin 4 => ![i, j, j, i] t = i) = {0, 3} := by
                      ext t; fin_cases t <;> simp [Ne.symm hij]
                    rw [this]; decide
                  · by_cases haj : j = a
                    · subst haj
                      have : Finset.univ.filter (fun t : Fin 4 => ![i, j, j, i] t = j) = {1, 2} := by
                        ext t; fin_cases t <;> simp [hij]
                      rw [this]; decide
                    · have : Finset.univ.filter (fun t : Fin 4 => ![i, j, j, i] t = a) = ∅ := by
                        ext t; fin_cases t <;> simp [hai, haj]
                      rw [this]; decide
              rw [ite_eq_left hev4, mul_one]
              rcases hmatch with hm | hm <;> cases hm
              · ring
              · have hc_symm : c j i = c i j := by
                  simp only [c, ite_eq_right hij, ite_eq_right (Ne.symm hij), hB_re_symm]; ring
                rw [hc_symm]; ring
            · rw [ite_eq_right hmatch]
              -- Since `i ≠ j`, `k ≠ l`, and `{k, l} ≠ {i, j}`, some element appears once (odd!).
              have hnot : ¬ ∀ a : d,
                  Even (Finset.univ.filter (fun t : Fin 4 => ![i, j, k, l] t = a)).card := by
                intro hall
                have hki_or : (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) := by
                  by_contra hnone; push Not at hnone
                  rcases hnone with ⟨hk, hl⟩
                  by_cases h1 : k = i
                  · by_cases h2 : l = i
                    · exact hkl (h1.trans h2.symm)
                    · exact hmatch (Or.inl (Prod.ext h1 (hl h2)))
                  · have hkj : k = j := hk h1
                    by_cases h2 : l = i
                    · exact hmatch (Or.inr (Prod.ext hkj h2))
                    · exact hkl (hkj.trans (hl h2).symm)
                rcases hki_or with ⟨hki, hkj⟩ | ⟨hli, hlj⟩
                · have hcard : (Finset.univ.filter (fun t : Fin 4 => ![i, j, k, l] t = k)) = {2} := by
                    ext t; fin_cases t <;> simp [Ne.symm hki, Ne.symm hkj, Ne.symm hkl]
                  have := hall k; rw [hcard, Finset.card_singleton] at this
                  exact Nat.not_even_one this
                · have hcard : (Finset.univ.filter (fun t : Fin 4 => ![i, j, k, l] t = l)) = {3} := by
                    ext t; fin_cases t <;> simp [hkl, Ne.symm hli, Ne.symm hlj]
                  have := hall l; rw [hcard, Finset.card_singleton] at this
                  exact Nat.not_even_one this
              rw [ite_eq_right hnot, mul_zero]
        simp_rw [hq]
        have hpair : (∑ q : d × d, if q = (i, j) ∨ q = (j, i) then (c i j) ^ 2 else 0) =
            (c i j) ^ 2 + (c i j) ^ 2 := by
          have hne_pair : ((i, j) : d × d) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter (fun q : d × d => q = (i, j) ∨ q = (j, i))) =
              {(i, j), (j, i)} := by ext q; simp
          rw [hf, Finset.sum_pair hne_pair]
        rw [hpair]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hvar_eq]
  -- Bound `2 * ∑_{i, j} c_{ij}^2 ≤ 2 * ‖ρ.m‖ * ∑_i ev_i * ∑_j ‖B_{ij}‖^2 ≤ 2 * ‖ρ.m‖`.
  have hsum_le : ∑ p : d × d, (c p.1 p.2) ^ 2 ≤ ‖ρ.m‖ * ∑ i : d, ev i * (∑ j : d, ‖B i j‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp only [c, ite_eq_left hij, zero_pow two_ne_zero]
      exact mul_nonneg (ρ.psd.eigenvalues_nonneg i) (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    · simp only [c, ite_eq_right hij]
      have hsq1 : (Real.sqrt (ev i) * Real.sqrt (ev j) * (B i j).re) ^ 2 =
          ev i * (ev j * ((B i j).re) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (ρ.psd.eigenvalues_nonneg i),
          Real.sq_sqrt (ρ.psd.eigenvalues_nonneg j)]
        ring
      rw [hsq1]
      have hre_le : ((B i j).re) ^ 2 ≤ ‖B i j‖ ^ 2 := by
        have h1 : |(B i j).re| ≤ ‖B i j‖ := Complex.abs_re_le_norm (B i j)
        nlinarith [sq_abs (B i j).re, abs_nonneg (B i j).re, norm_nonneg (B i j)]
      have hev_le := mstate_eigenvalues_le_opNorm ρ j
      have hprod : ev j * ((B i j).re) ^ 2 ≤ ‖ρ.m‖ * ‖B i j‖ ^ 2 :=
        mul_le_mul hev_le hre_le (sq_nonneg _) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hprod (ρ.psd.eigenvalues_nonneg i)
  -- For each `i`, `∑_j ‖B i j‖^2 = ‖B.mulVec (e_i)‖^2 ≤ ‖B‖^2 ≤ 1`.
  have hrow_le : ∀ i : d, ∑ j : d, ‖B i j‖ ^ 2 ≤ 1 := by
    intro i
    have hB_norm : ‖B‖ ≤ 1 := by
      have hU_norm : ‖U.val‖ ≤ 1 := by
        have : Nonempty d := ⟨i⟩
        have hsq : ‖U.val‖ * ‖U.val‖ = 1 := by
          have hU : U.valᴴ * U.val = 1 := by
            have h := Matrix.mem_unitaryGroup_iff'.mp U.2
            rwa [Matrix.star_eq_conjTranspose] at h
          rw [← Matrix.l2_opNorm_conjTranspose_mul_self U.val, hU, norm_one]
        nlinarith [norm_nonneg U.val]
      have hUH_norm : ‖U.valᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU_norm
      calc
        ‖B‖ = ‖U.valᴴ * A.mat * U.val‖ := rfl
        _ ≤ ‖U.valᴴ * A.mat‖ * ‖U.val‖ := norm_mul_le _ _
        _ ≤ (‖U.valᴴ‖ * ‖A.mat‖) * ‖U.val‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            have h1 := mul_le_mul hUH_norm hA (norm_nonneg _) zero_le_one
            exact mul_le_mul h1 hU_norm (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    let ei : EuclideanSpace ℂ d := EuclideanSpace.single i (1 : ℂ)
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    have hmul_norm : ‖WithLp.toLp 2 (B.mulVec ei.ofLp)‖ ≤ 1 := by
      calc
        ‖WithLp.toLp 2 (B.mulVec ei.ofLp)‖ ≤ ‖B‖ * ‖ei‖ := Matrix.l2_opNorm_mulVec B ei
        _ = ‖B‖ := by rw [hei_norm, mul_one]
        _ ≤ 1 := hB_norm
    have hsq_eq : ∑ j : d, ‖B i j‖ ^ 2 = ‖WithLp.toLp 2 (B.mulVec ei.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : B.mulVec ei.ofLp j = B j i := by
        simp [Matrix.mulVec, dotProduct, ei, PiLp.single_apply]
      rw [show (WithLp.toLp 2 (B.mulVec ei.ofLp)).ofLp j = B j i from hji]
      have hconj : B j i = star (B i j) := by
        have := congrFun (congrFun hBH.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hconj, norm_star]
    rw [hsq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (B.mulVec ei.ofLp))]
  have hev_sum : ∑ i : d, ev i = 1 := mstate_sum_eigenvalues ρ
  have htr_le : ∑ i : d, ev i * (∑ j : d, ‖B i j‖ ^ 2) ≤ 1 := by
    calc
      ∑ i : d, ev i * (∑ j : d, ‖B i j‖ ^ 2)
        ≤ ∑ i : d, ev i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hrow_le i) (ρ.psd.eigenvalues_nonneg i)
      _ = 1 := by simp [hev_sum]
  nlinarith [norm_nonneg ρ.m]

/-- Averaged `m`-copy moment state `V_m = E_s[(|ψ_s⟩⟨ψ_s|)^{⊗ m}]` (`app_symmetric.tex` L37). -/
def randPhaseMoment (m : ℕ) (ρ : MState d) : MState (Fin m → d) where
  M := ∑ s : d → Bool,
    ((ProbDistribution.uniform (α := d → Bool) s) : ℝ) • ((randPhaseState ρ s) ⊗ᴹ^ m).M
  nonneg := Finset.sum_nonneg fun s _ =>
    smul_nonneg (prob_nonneg _ s) ((randPhaseState ρ s) ⊗ᴹ^ m).nonneg
  tr := by
    rw [hermitian_trace_finset_sum]
    simp_rw [HermitianMat.trace_smul, MState.tr, mul_one]
    exact (ProbDistribution.uniform (α := d → Bool)).normalized

/-- **Trace-norm comparison `‖V_m - W_m(ρ)‖_1 ≤ m^2 h + (exp(m^2 h / 2) - 1)`**
    (`app_symmetric.tex` L36–45). -/
theorem randPhaseMoment_traceNorm_sub_symWeight (m : ℕ) (ρ : MState d) :
    let h := ‖ρ.m‖
    ((randPhaseMoment m ρ).m - (symWeight m ρ).mat).traceNorm ≤
      (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  -- Conjugate into the eigenbasis `U^{⊗ m}` (unitary conjugation preserves `traceNorm`).
  let U := ρ.Hermitian.eigenvectorUnitary
  let ev := ρ.Hermitian.eigenvalues
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hspec : ρ.m = U.val * D * U.valᴴ := hermitian_spectral_eq ρ.M
  let Uk_mat : Matrix (Fin m → d) (Fin m → d) ℂ := Matrix.piProd (fun _ : Fin m => U.val)
  have hUk_mem : Uk_mat ∈ Matrix.unitaryGroup (Fin m → d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uk_mat, Matrix.piProd]
    change ∑ z : Fin m → d, (star (∏ t, U.val (z t) (x t))) * (∏ t, U.val (z t) (y t)) =
      (1 : Matrix (Fin m → d) (Fin m → d) ℂ) x y
    simp_rw [RCLike.star_def, map_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t a => (starRingEnd ℂ) (U.val a (x t)) * U.val a (y t))]
    have hU : U.valᴴ * U.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hcoord : ∀ t : Fin m, (∑ a : d, (starRingEnd ℂ) (U.val a (x t)) * U.val a (y t)) =
        (1 : Matrix d d ℂ) (x t) (y t) := by
      intro t
      have := congrFun (congrFun hU (x t)) (y t)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using this
    simp_rw [hcoord, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy]
      obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  let Uk : Matrix.unitaryGroup (Fin m → d) ℂ := ⟨Uk_mat, hUk_mem⟩
  let V_diag : Matrix (Fin m → d) (Fin m → d) ℂ := Uk.valᴴ * (randPhaseMoment m ρ).m * Uk.val
  let W_diag : Matrix (Fin m → d) (Fin m → d) ℂ := Uk.valᴴ * (symWeight m ρ).mat * Uk.val
  have htn_eq : ((randPhaseMoment m ρ).m - (symWeight m ρ).mat).traceNorm =
      (V_diag - W_diag).traceNorm := by
    have hUk_iso : @Matrix.Isometry (Fin m → d) (Fin m → d) ℂ _ (Classical.decEq _) _ _ Uk.valᴴ := by
      change Uk.valᴴᴴ * Uk.valᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
      have h := Matrix.mem_unitaryGroup_iff.mp Uk.2
      rw [Matrix.star_eq_conjTranspose] at h
      convert h
    have hconj : (Uk.valᴴ * ((randPhaseMoment m ρ).m - (symWeight m ρ).mat) * Uk.valᴴᴴ).traceNorm =
        ((randPhaseMoment m ρ).m - (symWeight m ρ).mat).traceNorm := by
      rw [Matrix.traceNorm_isometry_right hUk_iso, Matrix.traceNorm_isometry_left hUk_iso]
    rw [Matrix.conjTranspose_conjTranspose] at hconj
    simpa [V_diag, W_diag, Matrix.mul_sub, Matrix.sub_mul] using hconj.symm
  rw [htn_eq]
  -- Compute exact matrix entries of `V_diag` and `W_diag`.
  have hUkH_eq : Uk.valᴴ = Matrix.piProd (fun _ : Fin m => U.valᴴ) := by
    ext a b
    simp [Uk, Uk_mat, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]
  have hpiProd_mul : ∀ A B : Matrix d d ℂ,
      Matrix.piProd (fun _ : Fin m => A) * Matrix.piProd (fun _ : Fin m => B) =
        Matrix.piProd (fun _ : Fin m => A * B) := by
    intro A B; ext a b
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t w => A (a t) w * B w (b t))).symm
  have hV_entry : ∀ x y : Fin m → d,
      V_diag x y =
        (((∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t))) *
          (if ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
              (Finset.univ.filter (fun t : Fin m => y t = a)).card) then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    intro x y
    -- For each `s`, `Uᴴ |ψ_s⟩⟨ψ_s| U` has `(i, j)` entry `s_i s_j √(ev_i ev_j)`.
    have hsingle : ∀ s : d → Bool,
        U.valᴴ * (randPhaseState ρ s).m * U.val =
          Matrix.of (fun i j =>
            ((boolSign (s i) * Real.sqrt (ev i)) * (boolSign (s j) * Real.sqrt (ev j)) : ℂ)) := by
      intro s
      let v : d → ℂ := fun i => ((boolSign (s i) * Real.sqrt (ev i) : ℝ) : ℂ)
      have hU : U.valᴴ * U.val = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp U.2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hUv : U.valᴴ.mulVec (U.val.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      ext i j
      have hpure : (randPhaseState ρ s).m =
          Matrix.of (fun a b => (U.val.mulVec v) a * star ((U.val.mulVec v) b)) := by
        ext a b; rfl
      rw [hpure]
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hleft : (∑ a : d, ∑ b : d, U.valᴴ i a * (U.val.mulVec v a * star (U.val.mulVec v b)) * U.val b j) =
          (∑ a : d, U.valᴴ i a * U.val.mulVec v a) * (∑ b : d, star (U.val.mulVec v b) * U.val b j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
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
      dsimp only [v]
      rw [RCLike.star_def, Complex.conj_ofReal]
      push_cast; rfl
    have hV_sum : V_diag = ∑ s : d → Bool,
        ((ProbDistribution.uniform (α := d → Bool) s : ℝ) : ℂ) •
          Matrix.piProd (fun _ : Fin m => U.valᴴ * (randPhaseState ρ s).m * U.val) := by
      dsimp only [V_diag, randPhaseMoment, MState.m]
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      change Uk.valᴴ * Matrix.piProd (fun _ : Fin m => (randPhaseState ρ s).m) * Uk.val = _
      rw [hUkH_eq, hpiProd_mul, hpiProd_mul]
      rfl
    rw [hV_sum, Matrix.sum_apply]
    simp_rw [hsingle, Matrix.smul_apply, Matrix.piProd, Matrix.of_apply, smul_eq_mul]
    -- Convert to `probExpect` of a product of `2 * m` signs.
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
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : Fin.append x y (Fin.natAdd m t) = y t := Fin.append_right x y t
          rw [h1]
      rw [hprod_split]
      push_cast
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
            (Finset.univ.filter (fun t : Fin m => y t = a)).card := by
      intro a
      simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    simp_rw [hcard_eq]
  have hW_diag_eq : W_diag = ∑ π : Equiv.Perm (Fin m), permMat (d := d) m π * Matrix.piProd (fun _ : Fin m => D) := by
    dsimp only [W_diag]
    rw [symWeight_mat_eq_sum, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hU : U.valᴴ * U.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hρk_conj : Uk.valᴴ * (ρ ⊗ᴹ^ m).m * Uk.val = Matrix.piProd (fun _ : Fin m => D) := by
      change Uk.valᴴ * Matrix.piProd (fun _ : Fin m => ρ.m) * Uk.val = _
      rw [hUkH_eq, hpiProd_mul, hpiProd_mul]
      congr 1; funext _
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUkH_eq, ← permMat_comm_piProd m π U.valᴴ, ← hUkH_eq,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Uk.valᴴ), hρk_conj]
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
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    push_cast; rfl
  -- Distinct-string projection `Q` and complement `Q_perp = 1 - Q`.
  let Q : Matrix (Fin m → d) (Fin m → d) ℂ :=
    Matrix.diagonal (fun x => if Function.Injective x then 1 else 0)
  let Qp : Matrix (Fin m → d) (Fin m → d) ℂ :=
    Matrix.diagonal (fun x => if Function.Injective x then 0 else 1)
  have hQ_add : Q + Qp = 1 := by
    ext x y
    by_cases h : x = y
    · subst h; by_cases hi : Function.Injective x <;> simp [Q, Qp, hi]
    · simp [Q, Qp, h]
  -- Key block-identity: `V_diag x y = W_diag x y` whenever EITHER `x` or `y` is injective!
  have hagree : ∀ x y : Fin m → d, Function.Injective x ∨ Function.Injective y →
      V_diag x y = W_diag x y := by
    -- Helper: if `x` is injective, the parity condition forces `∃! π, x ∘ π = y`.
    have hmain : ∀ x y : Fin m → d, Function.Injective x → V_diag x y = W_diag x y := by
      intro x y hxin
      rw [hV_entry x y, hW_entry x y]
      have hcount_x : ∀ a : d, (Finset.univ.filter (fun t : Fin m => x t = a)).card =
          if a ∈ Set.range x then 1 else 0 := by
        intro a
        by_cases ha : a ∈ Set.range x
        · rw [ite_eq_left ha]
          rcases ha with ⟨t₀, rfl⟩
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
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hπ; exact Equiv.ext fun t => hxin (by simpa [← hπ₀] using congrFun hπ t)
          · rintro rfl; exact hπ₀
        have heven : ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
            (Finset.univ.filter (fun t : Fin m => y t = a)).card) := by
          intro a
          have hyc : (Finset.univ.filter (fun t : Fin m => y t = a)).card =
              (Finset.univ.filter (fun t : Fin m => x t = a)).card := by
            rw [← hπ₀]
            refine Finset.card_bij (fun t _ => π₀ t) ?_ ?_ ?_
            · intro t ht; simpa using ht
            · intro t₁ _ t₂ _ h; exact π₀.injective h
            · intro t ht; exact ⟨π₀⁻¹ t, by simpa using ht, by simp⟩
          rw [hyc]; exact ⟨_, rfl⟩
        rw [ite_eq_left heven, mul_one, huniq, Finset.card_singleton, Nat.cast_one, one_mul]
        congr 1
        have hprod_eq : ∏ t : Fin m, Real.sqrt (ev (x t)) * Real.sqrt (ev (y t)) =
            ∏ t : Fin m, ev (y t) := by
          rw [Finset.prod_mul_distrib]
          have h1 : (∏ t : Fin m, Real.sqrt (ev (x t))) = ∏ t : Fin m, Real.sqrt (ev (y t)) := by
            rw [← hπ₀]
            exact (Equiv.prod_comp π₀ (fun t => Real.sqrt (ev (x t)))).symm
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ => Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg _)
        exact_mod_cast hprod_eq
      · have hfilt_empty : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => x ∘ π = y) = ∅ := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hperm ⟨π, h⟩
        have hnot_even : ¬ ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
            (Finset.univ.filter (fun t : Fin m => y t = a)).card) := by
          intro hall
          -- Every `t : Fin m` has `x t ∈ range x`, so `#{u | y u = x t}` is odd, hence ≥ 1.
          have hge1 : ∀ t : Fin m, 1 ≤ (Finset.univ.filter (fun u : Fin m => y u = x t)).card := by
            intro t
            have h := hall (x t)
            rw [hcount_x (x t), ite_eq_left ⟨t, rfl⟩] at h
            by_contra hlt; push Not at hlt
            have h0 : (Finset.univ.filter (fun u : Fin m => y u = x t)).card = 0 := by omega
            rw [h0, add_zero] at h
            exact Nat.not_even_one h
          -- Thus `y` is surjective onto `range x` (size `m`), hence maps `Fin m` bijectively to `range x`.
          have hsum_card : ∑ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card ≤ m := by
            calc
              ∑ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card
                = (Finset.univ.biUnion (fun t : Fin m =>
                    Finset.univ.filter (fun u : Fin m => y u = x t))).card := by
                  symm
                  apply Finset.card_biUnion
                  intro t₁ _ t₂ _ hne
                  rw [Function.onFun, Finset.disjoint_left]
                  intro u hu1 hu2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
                  exact hne (hxin (hu1.symm.trans hu2))
              _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = m := by simp
          have heq1 : ∀ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card = 1 := by
            by_contra hne; push Not at hne
            rcases hne with ⟨t₀, ht₀⟩
            have hgt : 2 ≤ (Finset.univ.filter (fun u : Fin m => y u = x t₀)).card := by
              have := hge1 t₀; omega
            have hstrict : m < ∑ t : Fin m, (Finset.univ.filter (fun u : Fin m => y u = x t)).card := by
              have hrest : m - 1 ≤ ∑ t ∈ Finset.univ.erase t₀,
                  (Finset.univ.filter (fun u : Fin m => y u = x t)).card := by
                calc
                  m - 1 = ∑ _t ∈ Finset.univ.erase t₀, 1 := by
                    simp [Finset.card_erase_of_mem]
                  _ ≤ _ := Finset.sum_le_sum fun t _ => hge1 t
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
              omega
            omega
          -- Construct `π⁻¹` sending `t ↦ unique u` with `y u = x t`.
          have hex_u : ∀ t : Fin m, ∃ u : Fin m, y u = x t := fun t => by
            have hpos : 0 < (Finset.univ.filter (fun u : Fin m => y u = x t)).card := by
              have := heq1 t; omega
            rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
            exact ⟨u, (Finset.mem_filter.mp hu).2⟩
          choose g hg using hex_u
          have hg_inj : Function.Injective g := fun t₁ t₂ h => hxin (by rw [← hg t₁, ← hg t₂, h])
          let πinv : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
          refine hperm ⟨πinv.symm, ?_⟩
          funext u
          have hgu : y (g (πinv.symm u)) = x (πinv.symm u) := hg (πinv.symm u)
          have hinv : g (πinv.symm u) = u := by
            change πinv (πinv.symm u) = u
            exact πinv.apply_symm_apply u
          rw [hinv] at hgu
          exact hgu.symm
        rw [ite_eq_right hnot_even, mul_zero, hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    intro x y hxy
    rcases hxy with hx | hy
    · exact hmain x y hx
    · -- Both `V_diag` and `W_diag` are Hermitian!
      have hVH : V_diag.IsHermitian := by
        change V_diagᴴ = V_diag
        dsimp only [V_diag]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (randPhaseMoment m ρ).Hermitian.eq, Matrix.mul_assoc]
      have hWH : W_diag.IsHermitian := by
        change W_diagᴴ = W_diag
        dsimp only [W_diag]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (symWeight m ρ).H.eq, Matrix.mul_assoc]
      have hv := congrFun (congrFun hVH.eq x) y
      have hw := congrFun (congrFun hWH.eq x) y
      simp only [Matrix.conjTranspose_apply] at hv hw
      rw [← hv, ← hw, hmain y x hy]
  -- Hence `V_diag - W_diag = Qp * V_diag * Qp - Qp * W_diag * Qp`!
  have hdiff_eq : V_diag - W_diag = Qp * V_diag * Qp - Qp * W_diag * Qp := by
    ext x y
    have hdiag_mul : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ,
        (Qp * M * Qp) x y =
          if Function.Injective x ∨ Function.Injective y then 0 else M x y := by
      intro M
      simp only [Matrix.mul_apply, Qp, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y <;> simp [hx, hy]
        · intro z _ hz; simp [Ne.symm hz]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp only [Matrix.sub_apply, hdiag_mul]
    by_cases hxy : Function.Injective x ∨ Function.Injective y
    · rw [ite_eq_left hxy, ite_eq_left hxy, sub_self, hagree x y hxy, sub_self]
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  -- Both `Qp * V_diag * Qp` and `Qp * W_diag * Qp` are PSD!
  have hQpH : Qpᴴ = Qp := by
    ext x y
    by_cases h : x = y
    · subst h; by_cases hi : Function.Injective x <;> simp [Qp, Matrix.conjTranspose_apply, hi]
    · simp [Qp, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hV_psd : V_diag.PosSemidef := by
    dsimp only [V_diag]
    have h := (randPhaseMoment m ρ).psd.mul_mul_conjTranspose_same Uk.valᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  have hW_psd : W_diag.PosSemidef := by
    dsimp only [W_diag]
    have h := (HermitianMat.zero_le_iff.mp (symWeight_nonneg m ρ)).mul_mul_conjTranspose_same Uk.valᴴ
    simpa [Matrix.conjTranspose_conjTranspose] using h
  have hQV_psd : (Qp * V_diag * Qp).PosSemidef := by
    simpa [hQpH] using hV_psd.mul_mul_conjTranspose_same Qp
  have hQW_psd : (Qp * W_diag * Qp).PosSemidef := by
    simpa [hQpH] using hW_psd.mul_mul_conjTranspose_same Qp
  -- Triangle inequality + PSD `traceNorm = trace`.
  have htn_bound : (V_diag - W_diag).traceNorm ≤
      ((Qp * V_diag * Qp).trace).re + ((Qp * W_diag * Qp).trace).re := by
    rw [hdiff_eq, sub_eq_add_neg]
    calc
      (Qp * V_diag * Qp + -(Qp * W_diag * Qp)).traceNorm
        ≤ (Qp * V_diag * Qp).traceNorm + (-(Qp * W_diag * Qp)).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = (Qp * V_diag * Qp).traceNorm + (Qp * W_diag * Qp).traceNorm := by
          rw [Matrix.traceNorm_neg]
      _ = ((Qp * V_diag * Qp).trace).re + ((Qp * W_diag * Qp).trace).re := by
          have h1 := hQV_psd.traceNorm_eq_trace
          have h2 := hQW_psd.traceNorm_eq_trace
          have h1' : (Qp * V_diag * Qp).traceNorm = ((Qp * V_diag * Qp).trace).re := by
            have := congrArg Complex.re h1; simpa using this
          have h2' : (Qp * W_diag * Qp).traceNorm = ((Qp * W_diag * Qp).trace).re := by
            have := congrArg Complex.re h2; simpa using this
          rw [h1', h2']
  -- Compute `Tr(Q V_diag) = Tr(Q W_diag) = ∑_{x injective} ∏ ev(x t)`.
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
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [htrC, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · simp
    · rw [hV_entry x x]
      have hev : ∀ a : d, Even ((Finset.univ.filter (fun t : Fin m => x t = a)).card +
          (Finset.univ.filter (fun t : Fin m => x t = a)).card) := fun a => ⟨_, rfl⟩
      rw [ite_eq_left hev, mul_one, Complex.ofReal_re]
      refine Finset.prod_congr rfl fun t _ => Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg _)
  -- Union bound: `∑_{x not injective} ∏ ev(x t) ≤ m^2 * h / 2`.
  have hcoll : (∑ x : Fin m → d, if Function.Injective x then 0 else ∏ t : Fin m, ev (x t)) ≤
      (m : ℝ) ^ 2 * h / 2 := by
    have hev_nn : ∀ i, 0 ≤ ev i := ρ.psd.eigenvalues_nonneg
    have hev_le : ∀ i, ev i ≤ h := mstate_eigenvalues_le_opNorm ρ
    have hev_sum : ∑ i : d, ev i = 1 := mstate_sum_eigenvalues ρ
    -- Every non-injective `x` has some pair `t₁ < t₂` with `x t₁ = x t₂`.
    have hpt : ∀ x : Fin m → d,
        (if Function.Injective x then (0 : ℝ) else ∏ t : Fin m, ev (x t)) ≤
          ∑ p : Fin m × Fin m,
            if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 := by
      intro x
      by_cases hx : Function.Injective x
      · rw [ite_eq_left hx]
        refine Finset.sum_nonneg fun p _ => ?_
        split_ifs
        · exact Finset.prod_nonneg fun t _ => hev_nn _
        · exact le_rfl
      · rw [ite_eq_right hx]
        unfold Function.Injective at hx; push Not at hx
        rcases hx with ⟨t₁, t₂, heq, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Finset.single_le_sum
            (f := fun p : Fin m × Fin m =>
              if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0)
            (fun p _ => by split_ifs; exact Finset.prod_nonneg fun t _ => hev_nn _; exact le_rfl)
            (Finset.mem_univ (t₁, t₂))
          simpa [hlt, heq] using this
        · have := Finset.single_le_sum
            (f := fun p : Fin m × Fin m =>
              if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0)
            (fun p _ => by split_ifs; exact Finset.prod_nonneg fun t _ => hev_nn _; exact le_rfl)
            (Finset.mem_univ (t₂, t₁))
          simpa [hgt, heq.symm] using this
    have hpair_sum : ∀ t₁ t₂ : Fin m, t₁ < t₂ →
        (∑ x : Fin m → d, if x t₁ = x t₂ then ∏ t : Fin m, ev (x t) else 0) ≤ h := by
      intro t₁ t₂ hlt
      have hne : t₁ ≠ t₂ := ne_of_lt hlt
      -- Sum over `x t₂` forced to equal `x t₁`, leaving `m - 1` free coordinates.
      let S_rest : Finset (Fin m) := Finset.univ.erase t₂
      have ht1_mem : t₁ ∈ S_rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have hfactor : (∑ x : Fin m → d, if x t₁ = x t₂ then ∏ t : Fin m, ev (x t) else 0) =
          ∑ i : d, (ev i) ^ 2 * (∏ _t ∈ S_rest.erase t₁, ∑ a : d, ev a) := by
        -- Use bijection `(Fin m → d) ≃ d × (S_rest → d)` splitting off `t₂`.
        let e1 : (Fin m → d) ≃ d × (S_rest → d) :=
          { toFun := fun x => (x t₂, fun t => x t.1)
            invFun := fun ay t => if h : t = t₂ then ay.1 else ay.2 ⟨t, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
            left_inv := fun x => by funext t; dsimp only; by_cases h : t = t₂ <;> simp [h]
            right_inv := fun ⟨a, y⟩ => by
              ext
              · simp
              · rename_i t
                have ht : t.1 ≠ t₂ := (Finset.mem_erase.mp t.2).1
                simp [ht] }
        rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ y : S_rest → d,
            (∑ a : d, if (e1.symm (a, y)) t₁ = (e1.symm (a, y)) t₂ then
                ∏ t : Fin m, ev (e1.symm (a, y) t) else 0) =
              ev (y ⟨t₁, ht1_mem⟩) * ∏ t : S_rest, ev (y t) := by
          intro y
          have heq_t1 : ∀ a : d, (e1.symm (a, y)) t₁ = y ⟨t₁, ht1_mem⟩ := fun a => by
            simp [e1, hne]
          have heq_t2 : ∀ a : d, (e1.symm (a, y)) t₂ = a := fun a => by simp [e1]
          simp_rw [heq_t1, heq_t2]
          rw [Finset.sum_eq_single (y ⟨t₁, ht1_mem⟩)]
          · rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₂), heq_t2]
            congr 1
            rw [← Finset.prod_coe_sort S_rest]
            refine Finset.prod_congr rfl fun t _ => ?_
            have ht : t.1 ≠ t₂ := (Finset.mem_erase.mp t.2).1
            simp [e1, ht]
          · intro a _ ha; rw [ite_eq_right (Ne.symm ha)]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [hinner]
        -- Now split `S_rest → d` at `⟨t₁, ht1_mem⟩`.
        let t1' : S_rest := ⟨t₁, ht1_mem⟩
        let R : Finset S_rest := Finset.univ.erase t1'
        let e2 : (S_rest → d) ≃ d × (R → d) :=
          { toFun := fun y => (y t1', fun t => y t.1)
            invFun := fun bz t => if h : t = t1' then bz.1 else bz.2 ⟨t, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
            left_inv := fun y => by funext t; dsimp only; by_cases h : t = t1' <;> simp [h]
            right_inv := fun ⟨b, z⟩ => by
              ext
              · simp
              · rename_i t
                have ht : t.1 ≠ t1' := (Finset.mem_erase.mp t.2).1
                simp [ht] }
        rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbody : ∀ z : R → d,
            ev (e2.symm (i, z) t1') * (∏ t : S_rest, ev (e2.symm (i, z) t)) =
              (ev i) ^ 2 * ∏ t : R, ev (z t) := by
          intro z
          have h1 : e2.symm (i, z) t1' = i := by simp [e2]
          rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t1'), h1, ← mul_assoc, ← sq]
          congr 1
          rw [← Finset.prod_coe_sort R]
          refine Finset.prod_congr rfl fun t _ => ?_
          have ht : t.1 ≠ t1' := (Finset.mem_erase.mp t.2).1
          change ev (if h : t.1 = t1' then i else z ⟨t.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩) = ev (z t)
          rw [dite_eq_right ht]
        change ∑ z : R → d, ev (e2.symm (i, z) t1') * (∏ t : S_rest, ev (e2.symm (i, z) t)) = _
        simp_rw [hbody, ← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (_ : R) a => ev a)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have hcardR : R.card = (S_rest.erase t₁).card := by
          simp only [R, Finset.card_erase_of_mem (Finset.mem_univ t1'), Finset.card_univ,
            Fintype.card_coe, Finset.card_erase_of_mem ht1_mem]
        rw [hcardR]
      rw [hfactor]
      simp only [hev_sum, Finset.prod_const_one, mul_one]
      calc
        ∑ i : d, (ev i) ^ 2 = ∑ i : d, ev i * ev i := by simp_rw [sq]
        _ ≤ ∑ i : d, ev i * h := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hev_le i) (hev_nn i)
        _ = h := by rw [← Finset.sum_mul, hev_sum, one_mul]
    calc
      (∑ x : Fin m → d, if Function.Injective x then 0 else ∏ t : Fin m, ev (x t))
        ≤ ∑ x : Fin m → d, ∑ p : Fin m × Fin m,
            if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ p : Fin m × Fin m, ∑ x : Fin m → d,
            if p.1 < p.2 ∧ x p.1 = x p.2 then ∏ t : Fin m, ev (x t) else 0 := Finset.sum_comm
      _ ≤ ∑ p : Fin m × Fin m, if p.1 < p.2 then h else 0 := by
          refine Finset.sum_le_sum fun ⟨t₁, t₂⟩ _ => ?_
          by_cases hlt : t₁ < t₂
          · simp only [hlt, true_and, ↓reduceIte]
            exact hpair_sum t₁ t₂ hlt
          · simp [hlt]
      _ = ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card : ℝ) * h := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) ^ 2 / 2) * h := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have hcard2 : 2 * (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card ≤ m * m := by
            have hdisj : Disjoint
                (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
                (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
              rw [Finset.disjoint_left]
              intro p h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact lt_asymm h1 h2
            have hsym : (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card =
                (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card := by
              refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
              · intro p hp; simpa using hp
              · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
              · intro ⟨a, b⟩ hp; exact ⟨(b, a), by simpa using hp, rfl⟩
            have hsub : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
                Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card ≤ m * m := by
              calc
                _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
                _ = m * m := by simp
            rw [Finset.card_union_of_disjoint hdisj, hsym, ← two_mul] at hsub
            exact hsub
          have hcast : (2 : ℝ) * ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card : ℝ) ≤
              (m : ℝ) * (m : ℝ) := by exact_mod_cast hcard2
          nlinarith
      _ = (m : ℝ) ^ 2 * h / 2 := by ring
  -- Relate `Tr(Qp * W_diag * Qp)` to `Tr(W_diag) - Tr(Q * W_diag * Q) = Z_m(ρ) - (1 - Tr(Qp V_diag Qp))`.
  have htr_QW_eq : ((Qp * W_diag * Qp).trace).re =
      (symPartition m ρ - 1) + ((Qp * V_diag * Qp).trace).re := by
    have hUk_mul : Uk.val * Uk.valᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp Uk.2
      rwa [Matrix.star_eq_conjTranspose] at h
    have htr_V_tot : (V_diag.trace).re = 1 := by
      have h1 : V_diag.trace = (randPhaseMoment m ρ).m.trace := by
        dsimp only [V_diag]
        rw [Matrix.trace_mul_cycle, hUk_mul, Matrix.one_mul]
      rw [h1, (randPhaseMoment m ρ).tr']; simp
    have htr_W_tot : (W_diag.trace).re = symPartition m ρ := by
      have h1 : W_diag.trace = (symWeight m ρ).mat.trace := by
        dsimp only [W_diag]
        rw [Matrix.trace_mul_cycle, hUk_mul, Matrix.one_mul]
      rw [h1]; rfl
    have hsplit_tr : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ,
        M.trace = (Q * M * Q).trace + (Qp * M * Qp).trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hQ1 : (Q * M * Q) x x = if Function.Injective x then M x x else 0 := by
        simp only [Matrix.mul_apply, Q, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · by_cases hx : Function.Injective x <;> simp [hx]
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro z _ hz; simp [hz]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hQp1 : (Qp * M * Qp) x x = if Function.Injective x then 0 else M x x := by
        simp only [Matrix.mul_apply, Qp, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · by_cases hx : Function.Injective x <;> simp [hx]
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro z _ hz; simp [hz]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hQ1, hQp1]; by_cases hx : Function.Injective x <;> simp [hx]
    have hQ_eq : (Q * V_diag * Q).trace = (Q * W_diag * Q).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hQ1 : ∀ M : Matrix (Fin m → d) (Fin m → d) ℂ,
          (Q * M * Q) x x = if Function.Injective x then M x x else 0 := by
        intro M
        simp only [Matrix.mul_apply, Q, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · by_cases hx : Function.Injective x <;> simp [hx]
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro z _ hz; simp [hz]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hQ1 V_diag, hQ1 W_diag]
      by_cases hx : Function.Injective x
      · rw [ite_eq_left hx, ite_eq_left hx, hagree x x (Or.inl hx)]
      · rw [ite_eq_right hx, ite_eq_right hx]
    have hV1 := congrArg Complex.re (hsplit_tr V_diag)
    have hW1 := congrArg Complex.re (hsplit_tr W_diag)
    simp only [Complex.add_re, htr_V_tot, htr_W_tot, hQ_eq] at hV1 hW1
    linarith
  have hZ_upper : symPartition m ρ ≤ Real.exp ((m : ℝ) ^ 2 * h / 2) :=
    (sym_cycle_count_bound m ρ).2.1.trans (sym_cycle_count_bound m ρ).2.2
  rw [htr_QW_eq, htr_QV_eq] at htn_bound
  linarith

omit [DecidableEq d] in
/-- Core nonnegative overlap lemma for symmetric vectors (`app_symmetric.tex` L55–65):
    for any `S_a`-symmetric vector `v` on `Fin a → d`, `S_b`-symmetric vector `w` on `Fin b → d`,
    and ANY permutation `π ∈ Perm (Fin a ⊕ Fin b)`,
    `0 ≤ (∑ z, star (v (z ∘ inl)) * star (w (z ∘ inr)) * v (z ∘ π ∘ inl) * w (z ∘ π ∘ inr)).re`. -/
lemma sym_vec_perm_overlap_nonneg {a b : ℕ}
    (v : (Fin a → d) → ℂ) (hv : ∀ π : Equiv.Perm (Fin a), ∀ x, v (x ∘ π) = v x)
    (w : (Fin b → d) → ℂ) (hw : ∀ σ : Equiv.Perm (Fin b), ∀ y, w (y ∘ σ) = w y)
    (π : Equiv.Perm (Fin a ⊕ Fin b)) :
    0 ≤ (∑ z : Fin a ⊕ Fin b → d,
      star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
        v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr)).re := by
  classical
  -- Partition `Fin a` and `Fin b` according to whether `π` or `π⁻¹` stays or crosses blocks.
  let S_LL : Finset (Fin a) := Finset.univ.filter (fun i => (π (Sum.inl i)).isLeft)
  let S_LR : Finset (Fin a) := Finset.univ.filter (fun i => (π (Sum.inl i)).isRight)
  let S_RL : Finset (Fin b) := Finset.univ.filter (fun j => (π (Sum.inr j)).isLeft)
  let S_RR : Finset (Fin b) := Finset.univ.filter (fun j => (π (Sum.inr j)).isRight)
  let T_LL : Finset (Fin a) := Finset.univ.filter (fun i => (π.symm (Sum.inl i)).isLeft)
  let T_RL : Finset (Fin a) := Finset.univ.filter (fun i => (π.symm (Sum.inl i)).isRight)
  let T_LR : Finset (Fin b) := Finset.univ.filter (fun j => (π.symm (Sum.inr j)).isLeft)
  let T_RR : Finset (Fin b) := Finset.univ.filter (fun j => (π.symm (Sum.inr j)).isRight)
  -- Bijections induced by `π` between the 4 pairs of blocks.
  have hS_LL_eq : S_LL.card = T_LL.card := by
    refine Finset.card_bij (fun i hi => match h : π (Sum.inl i) with
        | Sum.inl i' => i'
        | Sum.inr _ => False.elim (by
            have := (Finset.mem_filter.mp hi).2; simp [h] at this)) ?_ ?_ ?_
    · intro i hi
      split
      · rename_i i' h
        simp only [T_LL, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inl i') = Sum.inl i := by rw [← h]; simp
        simp [this]
      · rename_i j' h
        exact False.elim (by have := (Finset.mem_filter.mp hi).2; simp [h] at this)
    · intro i₁ hi₁ i₂ hi₂ heq
      split at heq <;> split at heq
      · rename_i a₁ h1 a₂ h2
        have : π (Sum.inl i₁) = π (Sum.inl i₂) := by rw [h1, h2, heq]
        exact Sum.inl.inj (π.injective this)
      · rename_i _ _ _ h2
        exact False.elim (by have := (Finset.mem_filter.mp hi₂).2; simp [h2] at this)
      · rename_i _ h1 _ _
        exact False.elim (by have := (Finset.mem_filter.mp hi₁).2; simp [h1] at this)
      · rename_i _ h1 _ _
        exact False.elim (by have := (Finset.mem_filter.mp hi₁).2; simp [h1] at this)
    · intro i' hi'
      cases h : π.symm (Sum.inl i') with
      | inl i =>
        have hpi : π (Sum.inl i) = Sum.inl i' := by rw [← h]; simp
        refine ⟨i, by simp [S_LL, hpi], ?_⟩
        split
        · rename_i a ha; rw [hpi] at ha; exact (Sum.inl.inj ha).symm
        · rename_i b hb; rw [hpi] at hb; cases hb
      | inr _ => have := (Finset.mem_filter.mp hi').2; simp [h] at this
  have hS_LR_eq : S_LR.card = T_LR.card := by
    refine Finset.card_bij (fun i hi => match h : π (Sum.inl i) with
        | Sum.inr j' => j'
        | Sum.inl _ => False.elim (by
            have := (Finset.mem_filter.mp hi).2; simp [h] at this)) ?_ ?_ ?_
    · intro i hi
      split
      · rename_i j' h
        simp only [T_LR, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inr j') = Sum.inl i := by rw [← h]; simp
        simp [this]
      · rename_i i' h
        exact False.elim (by have := (Finset.mem_filter.mp hi).2; simp [h] at this)
    · intro i₁ hi₁ i₂ hi₂ heq
      split at heq <;> split at heq
      · rename_i b₁ h1 b₂ h2
        have : π (Sum.inl i₁) = π (Sum.inl i₂) := by rw [h1, h2, heq]
        exact Sum.inl.inj (π.injective this)
      · rename_i _ _ _ h2
        exact False.elim (by have := (Finset.mem_filter.mp hi₂).2; simp [h2] at this)
      · rename_i _ h1 _ _
        exact False.elim (by have := (Finset.mem_filter.mp hi₁).2; simp [h1] at this)
      · rename_i _ h1 _ _
        exact False.elim (by have := (Finset.mem_filter.mp hi₁).2; simp [h1] at this)
    · intro j' hj'
      cases h : π.symm (Sum.inr j') with
      | inl i =>
        have hpi : π (Sum.inl i) = Sum.inr j' := by rw [← h]; simp
        refine ⟨i, by simp [S_LR, hpi], ?_⟩
        split
        · rename_i b hb; rw [hpi] at hb; exact (Sum.inr.inj hb).symm
        · rename_i a ha; rw [hpi] at ha; cases ha
      | inr _ => have := (Finset.mem_filter.mp hj').2; simp [h] at this
  have hT_RL_eq : T_RL.card = T_LR.card := by
    have ha1 : S_LL.card + S_LR.card = a := by
      rw [← Finset.card_union_of_disjoint]
      · have : S_LL ∪ S_LR = Finset.univ := by
          ext i; rcases h : π (Sum.inl i) with _ | _ <;> simp [S_LL, S_LR, h]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S_LL, S_LR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h : π (Sum.inl i) with _ | _ <;> simp [h] at h1 h2
    have ha2 : T_LL.card + T_RL.card = a := by
      rw [← Finset.card_union_of_disjoint]
      · have : T_LL ∪ T_RL = Finset.univ := by
          ext i; rcases h : π.symm (Sum.inl i) with _ | _ <;> simp [T_LL, T_RL, h]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h : π.symm (Sum.inl i) with _ | _ <;> simp [h] at h1 h2
    omega
  -- Choose canonical equivalences `e_RL : T_RL ≃ Fin r` and `e_LR : T_LR ≃ Fin r`.
  let r := T_LR.card
  let e_RL : {i : Fin a // i ∈ T_RL} ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simp [r, hT_RL_eq])
  let e_LR : {j : Fin b // j ∈ T_LR} ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simp [r])
  -- Split `Fin a ≃ T_LL ⊕ Fin r` and `Fin b ≃ T_RR ⊕ Fin r`.
  let ea : Fin a ≃ {i : Fin a // i ∈ T_LL} ⊕ Fin r :=
    { toFun := fun i =>
        if h : i ∈ T_LL then Sum.inl ⟨i, h⟩
        else Sum.inr (e_RL ⟨i, by
          simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          cases hpi : π.symm (Sum.inl i) <;> simp_all⟩)
      invFun := fun s => Sum.casesOn s Subtype.val (fun k => (e_RL.symm k).1)
      left_inv := fun i => by
        dsimp only; split_ifs <;> simp
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr k =>
          have hnot : (e_RL.symm k).1 ∉ T_LL := by
            have hk := (e_RL.symm k).2
            simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inl (e_RL.symm k).1) <;> simp_all
          simp [hnot] }
  let eb : Fin b ≃ {j : Fin b // j ∈ T_RR} ⊕ Fin r :=
    { toFun := fun j =>
        if h : j ∈ T_RR then Sum.inl ⟨j, h⟩
        else Sum.inr (e_LR ⟨j, by
          simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          cases hpi : π.symm (Sum.inr j) <;> simp_all⟩)
      invFun := fun s => Sum.casesOn s Subtype.val (fun k => (e_LR.symm k).1)
      left_inv := fun j => by dsimp only; split_ifs <;> simp
      right_inv := fun s => by
        cases s with
        | inl y => simp [y.2]
        | inr k =>
          have hnot : (e_LR.symm k).1 ∉ T_RR := by
            have hk := (e_LR.symm k).2
            simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inr (e_LR.symm k).1) <;> simp_all
          simp [hnot] }
  -- Build the permutation `σ_a : Perm (Fin a)` and `σ_b : Perm (Fin b)` witnessing the reindexing.
  let e_a_to_b : (Fin a ⊕ Fin b → d) ≃
      (({i : Fin a // i ∈ T_LL} → d) × ({j : Fin b // j ∈ T_RR} → d)) ×
        ((Fin r → d) × (Fin r → d)) :=
    { toFun := fun z =>
        ((fun i => z (Sum.inl i.1), fun j => z (Sum.inr j.1)),
         (fun k => z (Sum.inl (e_RL.symm k).1), fun k => z (Sum.inr (e_LR.symm k).1)))
      invFun := fun ⟨⟨x1, y1⟩, ⟨u, u'⟩⟩ s =>
        Sum.casesOn s
          (fun i => Sum.casesOn (ea i) x1 u)
          (fun j => Sum.casesOn (eb j) y1 u')
      left_inv := fun z => by
        funext s
        cases s with
        | inl i =>
          change Sum.casesOn (ea i) (fun i => z (Sum.inl i.1))
            (fun k => z (Sum.inl (e_RL.symm k).1)) = z (Sum.inl i)
          dsimp only [ea, Equiv.coe_fn_mk]
          split_ifs with h <;> simp
        | inr j =>
          change Sum.casesOn (eb j) (fun j => z (Sum.inr j.1))
            (fun k => z (Sum.inr (e_LR.symm k).1)) = z (Sum.inr j)
          dsimp only [eb, Equiv.coe_fn_mk]
          split_ifs with h <;> simp
      right_inv := fun ⟨⟨x1, y1⟩, ⟨u, u'⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · funext i; simp [ea, i.2]
        · funext j; simp [eb, j.2]
        · funext k
          have hnot : (e_RL.symm k).1 ∉ T_LL := by
            have hk := (e_RL.symm k).2
            simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inl (e_RL.symm k).1) <;> simp_all
          simp [ea, hnot]
        · funext k
          have hnot : (e_LR.symm k).1 ∉ T_RR := by
            have hk := (e_LR.symm k).2
            simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inr (e_LR.symm k).1) <;> simp_all
          simp [eb, hnot] }
  let V : ({i : Fin a // i ∈ T_LL} → d) → (Fin r → d) → ℂ :=
    fun x1 u => v (fun i => Sum.casesOn (ea i) x1 u)
  let W : ({j : Fin b // j ∈ T_RR} → d) → (Fin r → d) → ℂ :=
    fun y1 u' => w (fun j => Sum.casesOn (eb j) y1 u')
  -- Construct `σ_a : Perm (Fin a)` and `σ_b : Perm (Fin b)` via `ea` and `eb`.
  let map_a : Fin a → Fin a := fun i =>
    match h : π (Sum.inl i) with
    | Sum.inl i' => i'
    | Sum.inr j' => (e_RL.symm (e_LR ⟨j', by
        simp only [T_LR, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inr j') = Sum.inl i := by rw [← h]; simp
        simp [this]⟩)).1
  have hmap_a_inj : Function.Injective map_a := by
    intro i₁ i₂ heq
    dsimp only [map_a] at heq
    split at heq <;> split at heq
    · rename_i i₁' h1 i₂' h2
      exact Sum.inl.inj (π.injective (by rw [h1, h2, heq]))
    · rename_i i₁' h1 j₂' h2
      have hmem1 : i₁' ∈ T_LL := by
        simp only [T_LL, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inl i₁') = Sum.inl i₁ := by rw [← h1]; simp
        simp [this]
      have hmem2 : i₁' ∈ T_RL := heq ▸ (e_RL.symm _).2
      simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      cases hpi : π.symm (Sum.inl i₁') <;> simp_all
    · rename_i j₁' h1 i₂' h2
      have hmem2 : i₂' ∈ T_LL := by
        simp only [T_LL, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inl i₂') = Sum.inl i₂ := by rw [← h2]; simp
        simp [this]
      have hmem1 : i₂' ∈ T_RL := heq.symm ▸ (e_RL.symm _).2
      simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      cases hpi : π.symm (Sum.inl i₂') <;> simp_all
    · rename_i j₁' h1 j₂' h2
      have hsub := Subtype.ext heq
      have hj := Subtype.ext_iff.mp (e_LR.injective (e_RL.symm.injective hsub))
      dsimp only at hj
      exact Sum.inl.inj (π.injective (by rw [h1, h2, hj]))
  let σa : Equiv.Perm (Fin a) := Equiv.ofBijective map_a (Finite.injective_iff_bijective.mp hmap_a_inj)
  let map_b : Fin b → Fin b := fun j =>
    match h : π (Sum.inr j) with
    | Sum.inr j' => j'
    | Sum.inl i' => (e_LR.symm (e_RL ⟨i', by
        simp only [T_RL, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inl i') = Sum.inr j := by rw [← h]; simp
        simp [this]⟩)).1
  have hmap_b_inj : Function.Injective map_b := by
    intro j₁ j₂ heq
    dsimp only [map_b] at heq
    split at heq <;> split at heq
    · rename_i j₁' h1 j₂' h2
      exact Sum.inr.inj (π.injective (by rw [h1, h2, heq]))
    · rename_i j₁' h1 i₂' h2
      have hmem1 : j₁' ∈ T_RR := by
        simp only [T_RR, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inr j₁') = Sum.inr j₁ := by rw [← h1]; simp
        simp [this]
      have hmem2 : j₁' ∈ T_LR := heq ▸ (e_LR.symm _).2
      simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      cases hpi : π.symm (Sum.inr j₁') <;> simp_all
    · rename_i i₁' h1 j₂' h2
      have hmem2 : j₂' ∈ T_RR := by
        simp only [T_RR, Finset.mem_filter, Finset.mem_univ, true_and]
        have : π.symm (Sum.inr j₂') = Sum.inr j₂ := by rw [← h2]; simp
        simp [this]
      have hmem1 : j₂' ∈ T_LR := heq.symm ▸ (e_LR.symm _).2
      simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      cases hpi : π.symm (Sum.inr j₂') <;> simp_all
    · rename_i i₁' h1 i₂' h2
      have hsub := Subtype.ext heq
      have hi := Subtype.ext_iff.mp (e_RL.injective (e_LR.symm.injective hsub))
      dsimp only at hi
      exact Sum.inr.inj (π.injective (by rw [h1, h2, hi]))
  let σb : Equiv.Perm (Fin b) := Equiv.ofBijective map_b (Finite.injective_iff_bijective.mp hmap_b_inj)
  -- Express all 4 factors under `e_a_to_b.symm ((x1, y1), (u, u'))`!
  have hrew : ∀ (x1 : {i : Fin a // i ∈ T_LL} → d) (y1 : {j : Fin b // j ∈ T_RR} → d)
      (u u' : Fin r → d),
      let z := e_a_to_b.symm ((x1, y1), (u, u'))
      v (z ∘ Sum.inl) = V x1 u ∧
      w (z ∘ Sum.inr) = W y1 u' ∧
      v (z ∘ π ∘ Sum.inl) = V x1 u' ∧
      w (z ∘ π ∘ Sum.inr) = W y1 u := by
    intro x1 y1 u u' z
    refine ⟨rfl, rfl, ?_, ?_⟩
    · have hcomp : z ∘ π ∘ Sum.inl = (fun i => Sum.casesOn (ea i) x1 u') ∘ σa := by
        funext i
        change z (π (Sum.inl i)) = Sum.casesOn (ea (map_a i)) x1 u'
        dsimp only [map_a]
        split
        · rename_i i' hi'
          have hmem : i' ∈ T_LL := by
            simp only [T_LL, Finset.mem_filter, Finset.mem_univ, true_and]
            have : π.symm (Sum.inl i') = Sum.inl i := by rw [← hi']; simp
            simp [this]
          simp [z, e_a_to_b, hi', ea, hmem]
        · rename_i j' hj'
          have hnot_b : j' ∉ T_RR := by
            have : π.symm (Sum.inr j') = Sum.inl i := by rw [← hj']; simp
            simp [T_RR, this]
          have hnot_a : (e_RL.symm (e_LR ⟨j', by
              have : π.symm (Sum.inr j') = Sum.inl i := by rw [← hj']; simp
              simp [T_LR, this]⟩)).1 ∉ T_LL := by
            have hk := (e_RL.symm (e_LR ⟨j', by
              have : π.symm (Sum.inr j') = Sum.inl i := by rw [← hj']; simp
              simp [T_LR, this]⟩)).2
            simp only [T_LL, T_RL, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inl _) <;> simp_all
          simp [z, e_a_to_b, hj', ea, eb, hnot_a, hnot_b]
      rw [hcomp, hv σa]
    · have hcomp : z ∘ π ∘ Sum.inr = (fun j => Sum.casesOn (eb j) y1 u) ∘ σb := by
        funext j
        change z (π (Sum.inr j)) = Sum.casesOn (eb (map_b j)) y1 u
        dsimp only [map_b]
        split
        · rename_i j' hj'
          have hmem : j' ∈ T_RR := by
            simp only [T_RR, Finset.mem_filter, Finset.mem_univ, true_and]
            have : π.symm (Sum.inr j') = Sum.inr j := by rw [← hj']; simp
            simp [this]
          simp [z, e_a_to_b, hj', eb, hmem]
        · rename_i i' hi'
          have hnot_a : i' ∉ T_LL := by
            have : π.symm (Sum.inl i') = Sum.inr j := by rw [← hi']; simp
            simp [T_LL, this]
          have hnot_b : (e_LR.symm (e_RL ⟨i', by
              have : π.symm (Sum.inl i') = Sum.inr j := by rw [← hi']; simp
              simp [T_RL, this]⟩)).1 ∉ T_RR := by
            have hk := (e_LR.symm (e_RL ⟨i', by
              have : π.symm (Sum.inl i') = Sum.inr j := by rw [← hi']; simp
              simp [T_RL, this]⟩)).2
            simp only [T_RR, T_LR, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases hpi : π.symm (Sum.inr _) <;> simp_all
          simp [z, e_a_to_b, hi', ea, eb, hnot_a, hnot_b]
      rw [hcomp, hw σb]
  -- Rewrite the sum into `∑_{x1, y1} ‖∑_u star (V x1 u) * W y1 u‖^2 ≥ 0`!
  rw [← Equiv.sum_comp e_a_to_b.symm, Fintype.sum_prod_type]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun ⟨x1, y1⟩ _ => ?_
  rw [Fintype.sum_prod_type]
  let S : ℂ := ∑ u : Fin r → d, star (V x1 u) * W y1 u
  have hS_sq : (∑ u : Fin r → d, ∑ u' : Fin r → d,
      star (v (e_a_to_b.symm ((x1, y1), (u, u')) ∘ Sum.inl)) *
        star (w (e_a_to_b.symm ((x1, y1), (u, u')) ∘ Sum.inr)) *
        v (e_a_to_b.symm ((x1, y1), (u, u')) ∘ π ∘ Sum.inl) *
        w (e_a_to_b.symm ((x1, y1), (u, u')) ∘ π ∘ Sum.inr)) = S * star S := by
    dsimp only [S]
    rw [RCLike.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rcases hrew x1 y1 u u' with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4, map_mul, starRingEnd_self_apply]
    ring
  simp_rw [← Complex.re_sum]
  rw [hS_sq, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- **Symmetric vector product inequality (`app_symmetric.tex` L58–59):**
    For symmetric vectors `v` on `a` registers and `w` on `b` registers,
    `(a + b)! * ‖Π_{a+b}(v ⊗ w)‖^2 ≥ (a! * ‖v‖^2) * (b! * ‖w‖^2)`. -/
theorem sym_vec_prod_lower {a b : ℕ}
    (v : (Fin a → d) → ℂ) (hv : ∀ π : Equiv.Perm (Fin a), ∀ x, v (x ∘ π) = v x)
    (w : (Fin b → d) → ℂ) (hw : ∀ σ : Equiv.Perm (Fin b), ∀ y, w (y ∘ σ) = w y) :
    ((Nat.factorial a : ℝ) * ∑ x : Fin a → d, ‖v x‖ ^ 2) *
      ((Nat.factorial b : ℝ) * ∑ y : Fin b → d, ‖w y‖ ^ 2) ≤
      (Nat.factorial (a + b) : ℝ) *
        ∑ z : Fin (a + b) → d,
          ‖((symProj (d := d) (a + b)).mat.mulVec
            (fun u => v (fun i => u (Fin.castAdd b i)) * w (fun j => u (Fin.natAdd a j)))) z‖ ^ 2 := by
  classical
  let e_ab : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let vw : (Fin (a + b) → d) → ℂ :=
    fun u => v (fun i => u (Fin.castAdd b i)) * w (fun j => u (Fin.natAdd a j))
  -- Since `Π_{a+b}` is a Hermitian projection, `‖Π vw‖^2 = ⟨vw, Π vw⟩ = (1/(a+b)!) ∑_π ⟨vw, P_π vw⟩`.
  have hlhs_eq : (Nat.factorial (a + b) : ℝ) *
      ∑ z : Fin (a + b) → d, ‖((symProj (d := d) (a + b)).mat.mulVec vw) z‖ ^ 2 =
      ∑ π : Equiv.Perm (Fin a ⊕ Fin b),
        (∑ z : Fin a ⊕ Fin b → d,
          star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
            v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr)).re := by
    have hproj_norm : (∑ z : Fin (a + b) → d, ‖((symProj (d := d) (a + b)).mat.mulVec vw) z‖ ^ 2 : ℝ) =
        (star vw ⬝ᵥ (symProj (d := d) (a + b)).mat.mulVec vw).re := by
      have h1 : ∀ u : (Fin (a + b) → d) → ℂ,
          (∑ z, ‖u z‖ ^ 2 : ℝ) = (star u ⬝ᵥ u).re := by
        intro u; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (symProj (d := d) (a + b)).H.eq, symProj_idem]
      rw [← Matrix.dotProduct_mulVec]
    rw [hproj_norm]
    have hfac : (Nat.factorial (a + b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hscale : (Nat.factorial (a + b) : ℝ) *
        (star vw ⬝ᵥ (symProj (d := d) (a + b)).mat.mulVec vw).re =
        ∑ σ : Equiv.Perm (Fin (a + b)), (star vw ⬝ᵥ (permMat (d := d) (a + b) σ).mulVec vw).re := by
      have hsc_inv : (((Nat.factorial (a + b) : ℝ)⁻¹ : ℂ)) =
          ((((Nat.factorial (a + b) : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
      simp only [symProj, HermitianMat.mat_mk, hsc_inv, Matrix.smul_mulVec, Matrix.sum_mulVec,
        dotProduct_smul, dotProduct_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul, Complex.re_sum]
    rw [hscale, ← Equiv.sum_comp (Equiv.permCongr e_ab)]
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    let e_fun : (Fin a ⊕ Fin b → d) ≃ (Fin (a + b) → d) := Equiv.arrowCongr e_ab (Equiv.refl d)
    rw [dotProduct, ← Equiv.sum_comp e_fun]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hP : (permMat (d := d) (a + b) (Equiv.permCongr e_ab π)).mulVec vw (e_fun z) =
        vw (e_fun z ∘ Equiv.permCongr e_ab π) := by
      simp only [Matrix.mulVec, dotProduct, permMat]
      rw [Finset.sum_eq_single (e_fun z ∘ Equiv.permCongr e_ab π)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hP]
    have h1 : vw (e_fun z) = v (z ∘ Sum.inl) * w (z ∘ Sum.inr) := by
      dsimp only [vw, e_fun, e_ab]
      congr 1 <;> congr 1 <;> funext i <;> simp
    have h2 : vw (e_fun z ∘ Equiv.permCongr e_ab π) = v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr) := by
      dsimp only [vw, e_fun, e_ab]
      congr 1 <;> congr 1 <;> funext i <;> simp
    rw [Pi.star_apply, h1, h2, star_mul']; ring
  rw [hlhs_eq]
  -- Restrict the sum of nonnegative terms to block-preserving permutations `S_a × S_b`.
  let embed : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ↪ Equiv.Perm (Fin a ⊕ Fin b) :=
    ⟨fun p => Equiv.sumCongr p.1 p.2, fun ⟨π₁, σ₁⟩ ⟨π₂, σ₂⟩ h => by
      refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
      · exact @Sum.inl.inj (Fin a) (Fin b) _ _ (by simpa using Equiv.congr_fun h (Sum.inl i))
      · exact @Sum.inr.inj (Fin a) (Fin b) _ _ (by simpa using Equiv.congr_fun h (Sum.inr j))⟩
  have hsub : ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
        (∑ z : Fin a ⊕ Fin b → d,
          star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
            v (z ∘ (embed p) ∘ Sum.inl) * w (z ∘ (embed p) ∘ Sum.inr)).re ≤
      ∑ π : Equiv.Perm (Fin a ⊕ Fin b),
        (∑ z : Fin a ⊕ Fin b → d,
          star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
            v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr)).re := by
    have hmap : ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
          (∑ z : Fin a ⊕ Fin b → d,
            star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
              v (z ∘ (embed p) ∘ Sum.inl) * w (z ∘ (embed p) ∘ Sum.inr)).re =
        ∑ π ∈ Finset.univ.map embed,
          (∑ z : Fin a ⊕ Fin b → d,
            star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
              v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr)).re :=
      (Finset.sum_map Finset.univ embed (fun π => (∑ z : Fin a ⊕ Fin b → d,
        star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
          v (z ∘ π ∘ Sum.inl) * w (z ∘ π ∘ Sum.inr)).re)).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun π _ _ => sym_vec_perm_overlap_nonneg v hv w hw π)
  refine le_trans ?_ hsub
  have heach : ∀ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
      (∑ z : Fin a ⊕ Fin b → d,
        star (v (z ∘ Sum.inl)) * star (w (z ∘ Sum.inr)) *
          v (z ∘ (embed p) ∘ Sum.inl) * w (z ∘ (embed p) ∘ Sum.inr)).re =
        (∑ x : Fin a → d, ‖v x‖ ^ 2) * (∑ y : Fin b → d, ‖w y‖ ^ 2) := by
    intro ⟨π₁, σ₁⟩
    let e_sum : (Fin a → d) × (Fin b → d) ≃ (Fin a ⊕ Fin b → d) :=
      (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) d).symm
    rw [← Equiv.sum_comp e_sum, Fintype.sum_prod_type]
    have hterm : ∀ x y,
        star (v ((e_sum (x, y)) ∘ Sum.inl)) * star (w ((e_sum (x, y)) ∘ Sum.inr)) *
          v ((e_sum (x, y)) ∘ (embed (π₁, σ₁)) ∘ Sum.inl) *
          w ((e_sum (x, y)) ∘ (embed (π₁, σ₁)) ∘ Sum.inr) =
        ((‖v x‖ ^ 2 * ‖w y‖ ^ 2 : ℝ) : ℂ) := by
      intro x y
      have h1 : (e_sum (x, y)) ∘ Sum.inl = x := by funext i; rfl
      have h2 : (e_sum (x, y)) ∘ Sum.inr = y := by funext j; rfl
      have h3 : (e_sum (x, y)) ∘ (embed (π₁, σ₁)) ∘ Sum.inl = x ∘ π₁ := by funext i; rfl
      have h4 : (e_sum (x, y)) ∘ (embed (π₁, σ₁)) ∘ Sum.inr = y ∘ σ₁ := by funext j; rfl
      rw [h1, h2, h3, h4, hv π₁ x, hw σ₁ y]
      have hc1 : star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hc2 : star (w y) * w y = ((‖w y‖ ^ 2 : ℝ) : ℂ) := by
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      calc
        star (v x) * star (w y) * v x * w y = (star (v x) * v x) * (star (w y) * w y) := by ring
        _ = ((‖v x‖ ^ 2 : ℝ) : ℂ) * ((‖w y‖ ^ 2 : ℝ) : ℂ) := by rw [hc1, hc2]
        _ = ((‖v x‖ ^ 2 * ‖w y‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp_rw [hterm, Complex.re_sum, Complex.ofReal_re, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring_nf; exact le_rfl

/-- Combine two effects `E₁` on `Fin a → d` and `E₂` on `Fin b → d` into an effect on
    `Fin (a + b) → d`. -/
def tensorEffect {a b : ℕ} (E₁ : HermitianMat (Fin a → d) ℂ) (E₂ : HermitianMat (Fin b → d) ℂ) :
    HermitianMat (Fin (a + b) → d) ℂ :=
  let e : (Fin (a + b) → d) ≃ (Fin a → d) × (Fin b → d) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl d)).trans
      (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) d)
  (E₁ ⊗ₖ E₂).reindex e.symm

omit [DecidableEq d] in
lemma tensorEffect_nonneg {a b : ℕ} {E₁ : HermitianMat (Fin a → d) ℂ}
    {E₂ : HermitianMat (Fin b → d) ℂ} (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) :
    0 ≤ tensorEffect E₁ E₂ :=
  hermitian_reindex_nonneg _ (HermitianMat.kronecker_nonneg h1 h2)

/-- **Two-block symmetric domination (`eq:sym-domination`, `app_symmetric.tex` L49–65):**
    For any PSD effects `E₁` on `a` copies and `E₂` on `b` copies,
    `Tr(W_{a+b}(ρ) (E₁ ⊗ E₂)) ≥ Tr(W_a(ρ) E₁) * Tr(W_b(ρ) E₂) ≥ Tr(ω_a(ρ) E₁) * Tr(ω_b(ρ) E₂)`. -/
theorem sym_domination_two {a b : ℕ} (ρ : MState d)
    (E₁ : HermitianMat (Fin a → d) ℂ) (hE₁ : 0 ≤ E₁)
    (E₂ : HermitianMat (Fin b → d) ℂ) (hE₂ : 0 ≤ E₂) :
    ⟪symWeight (a + b) ρ, tensorEffect E₁ E₂⟫_ℝ ≥ ⟪symWeight a ρ, E₁⟫_ℝ * ⟪symWeight b ρ, E₂⟫_ℝ ∧
    ⟪symWeight a ρ, E₁⟫_ℝ * ⟪symWeight b ρ, E₂⟫_ℝ ≥
      (symState a ρ).exp_val E₁ * (symState b ρ).exp_val E₂ := by
  -- Helper: compute `⟪symWeight k ρ, E⟫` via spectral decomposition of `E`.
  let sqrtk : ∀ k : ℕ, Matrix (Fin k → d) (Fin k → d) ℂ :=
    fun k => Matrix.piProd (fun _ : Fin k => ρ.M.sqrt.mat)
  have hsqrtk_sq : ∀ k, sqrtk k * sqrtk k = (ρ ⊗ᴹ^ k).m := by
    intro k; ext x y
    simp only [Matrix.mul_apply, sqrtk, Matrix.piProd, Matrix.of_apply, MState.npow, MState.piProd, MState.m]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t w => ρ.M.sqrt.mat (x t) w * ρ.M.sqrt.mat w (y t))]
    refine Finset.prod_congr rfl fun t _ => ?_
    have := congrFun (congrFun (HermitianMat.sqrt_sq ρ.nonneg) (x t)) (y t)
    simpa [Matrix.mul_apply] using this
  have hsqrtk_H : ∀ k, (sqrtk k)ᴴ = sqrtk k := by
    intro k; ext x y
    simp only [Matrix.conjTranspose_apply, sqrtk, Matrix.piProd, Matrix.of_apply, RCLike.star_def, map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    have := congrFun (congrFun ρ.M.sqrt.H.eq (x t)) (y t)
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this
  have hsqrtk_comm : ∀ k, (symProj (d := d) k).mat * sqrtk k = sqrtk k * (symProj (d := d) k).mat :=
    fun k => symProj_comm_piProd k ρ.M.sqrt.mat
  -- Spectral rank-1 decomposition of `E₁` and `E₂`:
  let U₁ := E₁.H.eigenvectorUnitary
  let ev₁ := E₁.H.eigenvalues
  let U₂ := E₂.H.eigenvectorUnitary
  let ev₂ := E₂.H.eigenvalues
  let u₁ : (Fin a → d) → (Fin a → d) → ℂ := fun i x =>
    (Real.sqrt (ev₁ i) : ℂ) * (sqrtk a).mulVec (fun z => U₁.val z i) x
  let u₂ : (Fin b → d) → (Fin b → d) → ℂ := fun j y =>
    (Real.sqrt (ev₂ j) : ℂ) * (sqrtk b).mulVec (fun z => U₂.val z j) y
  let v₁ : (Fin a → d) → (Fin a → d) → ℂ := fun i => (symProj (d := d) a).mat.mulVec (u₁ i)
  let v₂ : (Fin b → d) → (Fin b → d) → ℂ := fun j => (symProj (d := d) b).mat.mulVec (u₂ j)
  have hv₁_sym : ∀ i (π : Equiv.Perm (Fin a)) x, v₁ i (x ∘ π) = v₁ i x := by
    intro i π x
    have hmul : (permMat (d := d) a π * (symProj (d := d) a).mat) = (symProj (d := d) a).mat := by
      have h1 := congrArg Matrix.conjTranspose (symProj_mul_permMat (d := d) a π⁻¹)
      simpa [Matrix.conjTranspose_mul, (symProj (d := d) a).H.eq, permMat_conjTranspose] using h1
    have hvec := congrFun (congrArg (fun M => Matrix.mulVec M (u₁ i)) hmul) x
    have hP : (permMat (d := d) a π).mulVec (v₁ i) x = v₁ i (x ∘ π) := by
      simp only [Matrix.mulVec, dotProduct, permMat]
      rw [Finset.sum_eq_single (x ∘ π)]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← Matrix.mulVec_mulVec] at hvec
    change (permMat (d := d) a π).mulVec (v₁ i) x = v₁ i x at hvec
    rwa [hP] at hvec
  have hv₂_sym : ∀ j (σ : Equiv.Perm (Fin b)) y, v₂ j (y ∘ σ) = v₂ j y := by
    intro j σ y
    have hmul : (permMat (d := d) b σ * (symProj (d := d) b).mat) = (symProj (d := d) b).mat := by
      have h1 := congrArg Matrix.conjTranspose (symProj_mul_permMat (d := d) b σ⁻¹)
      simpa [Matrix.conjTranspose_mul, (symProj (d := d) b).H.eq, permMat_conjTranspose] using h1
    have hvec := congrFun (congrArg (fun M => Matrix.mulVec M (u₂ j)) hmul) y
    have hP : (permMat (d := d) b σ).mulVec (v₂ j) y = v₂ j (y ∘ σ) := by
      simp only [Matrix.mulVec, dotProduct, permMat]
      rw [Finset.sum_eq_single (y ∘ σ)]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← Matrix.mulVec_mulVec] at hvec
    change (permMat (d := d) b σ).mulVec (v₂ j) y = v₂ j y at hvec
    rwa [hP] at hvec
  -- Helper: `⟪symWeight k ρ, E⟫ = k! * ∑ i, ‖Π_k u_i‖^2`.
  have hsingle_decomp : ∀ {k : ℕ} (E : HermitianMat (Fin k → d) ℂ) (hE : 0 ≤ E),
      ⟪symWeight k ρ, E⟫_ℝ =
        (Nat.factorial k : ℝ) * ∑ i : Fin k → d,
          ∑ x : Fin k → d,
            ‖((symProj (d := d) k).mat.mulVec (fun z =>
              (Real.sqrt (E.H.eigenvalues i) : ℂ) *
                (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) z)) x‖ ^ 2 := by
    intro k E hE
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    have hspec : E.mat = E.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) *
        E.H.eigenvectorUnitary.valᴴ := hermitian_spectral_eq E
    have hW_eq : (symWeight k ρ).mat = (Nat.factorial k : ℝ) •
        (sqrtk k * (symProj (d := d) k).mat * (symProj (d := d) k).mat * sqrtk k) := by
      simp only [symWeight, HermitianMat.mat_mk, Algebra.smul_def]
      congr 1
      calc
        (symProj (d := d) k).mat * (ρ ⊗ᴹ^ k).m
          = (symProj (d := d) k).mat * (sqrtk k * sqrtk k) := by rw [← hsqrtk_sq k]
        _ = ((symProj (d := d) k).mat * sqrtk k) * sqrtk k := (Matrix.mul_assoc _ _ _).symm
        _ = (sqrtk k * (symProj (d := d) k).mat) * sqrtk k := by rw [hsqrtk_comm k]
        _ = sqrtk k * ((symProj (d := d) k).mat * (symProj (d := d) k).mat) * sqrtk k := by
            rw [symProj_idem k]
        _ = sqrtk k * (symProj (d := d) k).mat * (symProj (d := d) k).mat * sqrtk k := by
            simp only [Matrix.mul_assoc]
    rw [hW_eq, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    -- Cycle `sqrtk` and `symProj` to form `Tr((Π sqrtk E sqrtk Π))`.
    have hcyc : ((sqrtk k * (symProj (d := d) k).mat * (symProj (d := d) k).mat * sqrtk k) * E.mat).trace =
        (((symProj (d := d) k).mat * sqrtk k * E.mat) * (sqrtk k * (symProj (d := d) k).mat)).trace := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sqrtk k), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    nth_rw 1 [hspec]
    -- Expand `Matrix.diagonal` as sum over `i`.
    set M := (symProj (d := d) k).mat * sqrtk k * E.H.eigenvectorUnitary.val
    have hMH : Mᴴ = E.H.eigenvectorUnitary.valᴴ * sqrtk k * (symProj (d := d) k).mat := by
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsqrtk_H k,
        (symProj (d := d) k).H.eq, Matrix.mul_assoc]
    have hprod : ((symProj (d := d) k).mat * sqrtk k *
        (E.H.eigenvectorUnitary.val * Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) *
          E.H.eigenvectorUnitary.valᴴ)) * (sqrtk k * (symProj (d := d) k).mat) =
        M * Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) * Mᴴ := by
      rw [hMH]; simp [M, Matrix.mul_assoc]
    rw [hprod]
    have htr_M : (M * Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) * Mᴴ).trace.re =
        ∑ i : Fin k → d, ∑ x : Fin k → d, E.H.eigenvalues i * ‖M x i‖ ^ 2 := by
      rw [Matrix.trace]
      have hexp : ∀ x : Fin k → d,
          (M * Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) * Mᴴ) x x =
            ∑ i : Fin k → d, (E.H.eigenvalues i : ℂ) * (M x i * star (M x i)) := by
        intro x
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hj; simp [hj]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      simp only [Matrix.diag, hexp, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [htr_M]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    have hMxi : ((symProj (d := d) k).mat.mulVec (fun z =>
        (Real.sqrt (E.H.eigenvalues i) : ℂ) *
          (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) z)) x =
        (Real.sqrt (E.H.eigenvalues i) : ℂ) * M x i := by
      have hsm : (fun z => (Real.sqrt (E.H.eigenvalues i) : ℂ) *
          (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) z) =
          (Real.sqrt (E.H.eigenvalues i) : ℂ) •
            (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) := rfl
      rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
      congr 1
    rw [hMxi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt ((HermitianMat.zero_le_iff.mp hE).eigenvalues_nonneg i)]
  -- Also express `⟪symWeight (a+b) ρ, tensorEffect E₁ E₂⟫` as `(a+b)! * ∑ i, ∑ j, ‖Π_{a+b}(v₁ i ⊗ v₂ j)‖^2`!
  have hcomb_decomp : ⟪symWeight (a + b) ρ, tensorEffect E₁ E₂⟫_ℝ =
      (Nat.factorial (a + b) : ℝ) * ∑ i : Fin a → d, ∑ j : Fin b → d,
        ∑ z : Fin (a + b) → d,
          ‖((symProj (d := d) (a + b)).mat.mulVec
            (fun u => v₁ i (fun r => u (Fin.castAdd b r)) *
              v₂ j (fun s => u (Fin.natAdd a s)))) z‖ ^ 2 := by
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    have hW_eq : (symWeight (a + b) ρ).mat = (Nat.factorial (a + b) : ℝ) •
        (sqrtk (a + b) * (symProj (d := d) (a + b)).mat * (symProj (d := d) (a + b)).mat * sqrtk (a + b)) := by
      simp only [symWeight, HermitianMat.mat_mk, Algebra.smul_def]
      congr 1
      calc
        (symProj (d := d) (a + b)).mat * (ρ ⊗ᴹ^ (a + b)).m
          = (symProj (d := d) (a + b)).mat * (sqrtk (a + b) * sqrtk (a + b)) := by rw [← hsqrtk_sq (a + b)]
        _ = ((symProj (d := d) (a + b)).mat * sqrtk (a + b)) * sqrtk (a + b) := (Matrix.mul_assoc _ _ _).symm
        _ = (sqrtk (a + b) * (symProj (d := d) (a + b)).mat) * sqrtk (a + b) := by rw [hsqrtk_comm (a + b)]
        _ = sqrtk (a + b) * ((symProj (d := d) (a + b)).mat * (symProj (d := d) (a + b)).mat) * sqrtk (a + b) := by
            rw [symProj_idem (a + b)]
        _ = sqrtk (a + b) * (symProj (d := d) (a + b)).mat * (symProj (d := d) (a + b)).mat * sqrtk (a + b) := by
            simp only [Matrix.mul_assoc]
    rw [hW_eq, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hcyc : ((sqrtk (a + b) * (symProj (d := d) (a + b)).mat *
        (symProj (d := d) (a + b)).mat * sqrtk (a + b)) * (tensorEffect E₁ E₂).mat).trace =
        (((symProj (d := d) (a + b)).mat * sqrtk (a + b) * (tensorEffect E₁ E₂).mat) *
          (sqrtk (a + b) * (symProj (d := d) (a + b)).mat)).trace := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sqrtk (a + b)), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    -- Expand `sqrtk (a+b) * (tensorEffect E₁ E₂) * sqrtk (a+b) = ∑ i, ∑ j, |u₁ i ⊗ u₂ j⟩⟨u₁ i ⊗ u₂ j|`!
    let uw : (Fin a → d) → (Fin b → d) → (Fin (a + b) → d) → ℂ := fun i j u =>
      u₁ i (fun r => u (Fin.castAdd b r)) * u₂ j (fun s => u (Fin.natAdd a s))
    have hinner_rank1 :
        sqrtk (a + b) * (tensorEffect E₁ E₂).mat * sqrtk (a + b) =
          ∑ i : Fin a → d, ∑ j : Fin b → d,
            Matrix.of (fun x y => uw i j x * star (uw i j y)) := by
      have hspec1 : E₁.mat = U₁.val * Matrix.diagonal (fun i => (ev₁ i : ℂ)) * U₁.valᴴ :=
        hermitian_spectral_eq E₁
      have hspec2 : E₂.mat = U₂.val * Matrix.diagonal (fun j => (ev₂ j : ℂ)) * U₂.valᴴ :=
        hermitian_spectral_eq E₂
      have hE_entry : ∀ x y : Fin (a + b) → d,
          (tensorEffect E₁ E₂).mat x y =
            E₁.mat (fun r => x (Fin.castAdd b r)) (fun r => y (Fin.castAdd b r)) *
              E₂.mat (fun s => x (Fin.natAdd a s)) (fun s => y (Fin.natAdd a s)) := by
        intro x y
        simp only [tensorEffect, HermitianMat.mat_reindex, Matrix.reindex_apply,
          Matrix.submatrix_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
        congr 1
      have hsqrt_split : ∀ x y : Fin (a + b) → d,
          sqrtk (a + b) x y =
            sqrtk a (fun r => x (Fin.castAdd b r)) (fun r => y (Fin.castAdd b r)) *
              sqrtk b (fun s => x (Fin.natAdd a s)) (fun s => y (Fin.natAdd a s)) := by
        intro x y; simp only [sqrtk, Matrix.piProd, Matrix.of_apply, Fin.prod_univ_add]
      ext x y
      let e_fun : (Fin a → d) × (Fin b → d) ≃ (Fin (a + b) → d) :=
        ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl d)).trans
          (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) d)).symm
      have he_left : ∀ p : (Fin a → d) × (Fin b → d), (fun r => e_fun p (Fin.castAdd b r)) = p.1 := by
        intro ⟨p1, p2⟩; funext r; simp [e_fun]
      have he_right : ∀ p : (Fin a → d) × (Fin b → d), (fun s => e_fun p (Fin.natAdd a s)) = p.2 := by
        intro ⟨p1, p2⟩; funext s; simp [e_fun]
      have hprod_block :
          (sqrtk (a + b) * (tensorEffect E₁ E₂).mat * sqrtk (a + b)) x y =
            (sqrtk a * E₁.mat * sqrtk a) (fun r => x (Fin.castAdd b r)) (fun r => y (Fin.castAdd b r)) *
              (sqrtk b * E₂.mat * sqrtk b) (fun s => x (Fin.natAdd a s)) (fun s => y (Fin.natAdd a s)) := by
        simp only [Matrix.mul_apply]
        rw [← Equiv.sum_comp e_fun, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp e_fun, Fintype.sum_prod_type]
        simp_rw [hE_entry, hsqrt_split, he_left, he_right]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        have hinner4 : ∀ (f₁ : (Fin a → d) → ℂ) (f₂ : (Fin b → d) → ℂ) (c₁ c₂ : ℂ),
            (∑ w₁ : Fin a → d, ∑ w₂ : Fin b → d, f₁ w₁ * f₂ w₂) * (c₁ * c₂) =
            (∑ w₁ : Fin a → d, f₁ w₁) * c₁ * ((∑ w₂ : Fin b → d, f₂ w₂) * c₂) := by
          intro f₁ f₂ c₁ c₂
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
        have hstep := hinner4
          (fun w₁ => sqrtk a (fun r => x (Fin.castAdd b r)) w₁ * E₁.mat w₁ z₁)
          (fun w₂ => sqrtk b (fun s => x (Fin.natAdd a s)) w₂ * E₂.mat w₂ z₂)
          (sqrtk a z₁ (fun r => y (Fin.castAdd b r)))
          (sqrtk b z₂ (fun s => y (Fin.natAdd a s)))
        rw [← hstep]
        congr 1
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by ring
      have hrank1_one : ∀ {k : ℕ} (E : HermitianMat (Fin k → d) ℂ) (hE : 0 ≤ E)
          (x' y' : Fin k → d),
          (sqrtk k * E.mat * sqrtk k) x' y' =
            ∑ i : Fin k → d,
              ((Real.sqrt (E.H.eigenvalues i) : ℂ) *
                (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) x') *
              star ((Real.sqrt (E.H.eigenvalues i) : ℂ) *
                (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) y') := by
        intro k E hE x' y'
        have hsp : E.mat = E.H.eigenvectorUnitary.val *
            Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) * E.H.eigenvectorUnitary.valᴴ :=
          hermitian_spectral_eq E
        set A := sqrtk k * E.H.eigenvectorUnitary.val
        have hAH : Aᴴ = E.H.eigenvectorUnitary.valᴴ * sqrtk k := by
          rw [Matrix.conjTranspose_mul, hsqrtk_H k]
        have heq : sqrtk k * E.mat * sqrtk k =
            A * Matrix.diagonal (fun i => (E.H.eigenvalues i : ℂ)) * Aᴴ := by
          nth_rw 1 [hsp]
          rw [hAH]; simp [A, Matrix.mul_assoc]
        rw [heq]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, map_mul, RCLike.star_def, Complex.conj_ofReal]
          have hAx : A x' i = (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) x' := by
            simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          have hAy : A y' i = (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) y' := by
            simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [hAx, hAy]
          have hsq : ((Real.sqrt (E.H.eigenvalues i) : ℂ) * (Real.sqrt (E.H.eigenvalues i) : ℂ)) =
              (E.H.eigenvalues i : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt ((HermitianMat.zero_le_iff.mp hE).eigenvalues_nonneg i)
          calc
            (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) x' *
              (E.H.eigenvalues i : ℂ) *
              (starRingEnd ℂ) ((sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) y')
              = ((Real.sqrt (E.H.eigenvalues i) : ℂ) * (Real.sqrt (E.H.eigenvalues i) : ℂ)) *
                (sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) x' *
                (starRingEnd ℂ) ((sqrtk k).mulVec (fun w => E.H.eigenvectorUnitary.val w i) y') := by
                rw [hsq]; ring
            _ = _ := by ring
        · intro j _ hj; simp [hj]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hprod_block, hrank1_one E₁ hE₁, hrank1_one E₂ hE₂]
      simp only [Matrix.sum_apply, Matrix.of_apply, uw, u₁, u₂, U₁, U₂, ev₁, ev₂, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Also show `Π_{a+b} (u₁ i ⊗ u₂ j) = Π_{a+b} (v₁ i ⊗ v₂ j)` since `Π_{a+b}` absorbs `S_a × S_b`!
    have habsorb : ∀ i j,
        (symProj (d := d) (a + b)).mat.mulVec (uw i j) =
          (symProj (d := d) (a + b)).mat.mulVec
            (fun u => v₁ i (fun r => u (Fin.castAdd b r)) *
              v₂ j (fun s => u (Fin.natAdd a s))) := by
      intro i j
      -- `v₁ i ⊗ v₂ j = (1/(a! b!)) ∑_{π ∈ S_a, σ ∈ S_b} P_{π ⊕ σ} (u₁ i ⊗ u₂ j)`.
      let vw : (Fin (a + b) → d) → ℂ :=
        fun u => v₁ i (fun r => u (Fin.castAdd b r)) * v₂ j (fun s => u (Fin.natAdd a s))
      have hvw_eq : vw = ((Nat.factorial a * Nat.factorial b : ℝ)⁻¹ : ℂ) •
          ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
            (permMat (d := d) (a + b) (Equiv.permCongr finSumFinEquiv (Equiv.sumCongr p.1 p.2))).mulVec (uw i j) := by
        funext u
        simp only [vw, v₁, v₂, symProj_mat, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, Fintype.sum_prod_type]
        have hPa : ∀ (π : Equiv.Perm (Fin a)) (x : Fin a → d),
            (permMat (d := d) a π).mulVec (u₁ i) x = u₁ i (x ∘ π) := by
          intro π x
          simp only [Matrix.mulVec, dotProduct, permMat]
          rw [Finset.sum_eq_single (x ∘ π)]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hPb : ∀ (σ : Equiv.Perm (Fin b)) (y : Fin b → d),
            (permMat (d := d) b σ).mulVec (u₂ j) y = u₂ j (y ∘ σ) := by
          intro σ y
          simp only [Matrix.mulVec, dotProduct, permMat]
          rw [Finset.sum_eq_single (y ∘ σ)]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hPab : ∀ (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)),
            (permMat (d := d) (a + b) (Equiv.permCongr finSumFinEquiv (Equiv.sumCongr π σ))).mulVec
              (uw i j) u =
              u₁ i ((fun r => u (Fin.castAdd b r)) ∘ π) *
                u₂ j ((fun s => u (Fin.natAdd a s)) ∘ σ) := by
          intro π σ
          simp only [Matrix.mulVec, dotProduct, permMat]
          rw [Finset.sum_eq_single (u ∘ Equiv.permCongr finSumFinEquiv (Equiv.sumCongr π σ))]
          · simp only [↓reduceIte, one_mul, uw]
            congr 1 <;> congr 1 <;> funext t <;> simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [hPa, hPb, hPab]
        push_cast
        rw [mul_inv, mul_mul_mul_comm]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.mul_sum]
      change (symProj (d := d) (a + b)).mat.mulVec (uw i j) =
        (symProj (d := d) (a + b)).mat.mulVec vw
      rw [hvw_eq, Matrix.mulVec_smul, Matrix.mulVec_sum]
      have hterm_ab : ∀ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
          (symProj (d := d) (a + b)).mat.mulVec
            ((permMat (d := d) (a + b) (Equiv.permCongr finSumFinEquiv (Equiv.sumCongr p.1 p.2))).mulVec (uw i j)) =
            (symProj (d := d) (a + b)).mat.mulVec (uw i j) := by
        intro p
        rw [Matrix.mulVec_mulVec, symProj_mul_permMat]
      simp_rw [hterm_ab, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hfac : ((Nat.factorial a * Nat.factorial b : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
      rw [show ((Nat.factorial a * Nat.factorial b : ℝ)⁻¹ : ℂ) * ((Nat.factorial a * Nat.factorial b : ℕ) : ℂ) = 1 by
        push_cast; exact inv_mul_cancel₀ (by push_cast at hfac; exact hfac), one_smul]
    -- Now compute the trace using `hinner_rank1` and `habsorb`!
    have hrearr : (((symProj (d := d) (a + b)).mat * sqrtk (a + b) * (tensorEffect E₁ E₂).mat) *
        (sqrtk (a + b) * (symProj (d := d) (a + b)).mat)) =
        (symProj (d := d) (a + b)).mat * (sqrtk (a + b) * (tensorEffect E₁ E₂).mat * sqrtk (a + b)) *
          (symProj (d := d) (a + b)).mat := by
      simp [Matrix.mul_assoc]
    rw [hrearr, hinner_rank1, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrank_tr : ((symProj (d := d) (a + b)).mat *
        Matrix.of (fun x y => uw i j x * star (uw i j y)) *
        (symProj (d := d) (a + b)).mat).trace.re =
        ∑ z : Fin (a + b) → d, ‖((symProj (d := d) (a + b)).mat.mulVec (uw i j)) z‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hentry : ((symProj (d := d) (a + b)).mat *
          Matrix.of (fun x y => uw i j x * star (uw i j y)) *
          (symProj (d := d) (a + b)).mat) z z =
          ((symProj (d := d) (a + b)).mat.mulVec (uw i j) z) *
            star ((symProj (d := d) (a + b)).mat.mulVec (uw i j) z) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, RCLike.star_def,
          map_sum, map_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        have hsym_zy : (starRingEnd ℂ) ((symProj (d := d) (a + b)).mat z y) =
            (symProj (d := d) (a + b)).mat y z := by
          have := congrFun (congrFun (symProj (d := d) (a + b)).H.eq y) z
          simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsym_zy]; ring
      rw [hentry, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hrank_tr, habsorb i j]
  constructor
  · rw [hcomb_decomp, hsingle_decomp E₁ hE₁, hsingle_decomp E₂ hE₂]
    -- Apply `sym_vec_prod_lower` term-by-term over `(i, j)`!
    have hmul_sum : ∀ (g₁ : (Fin a → d) → ℝ) (g₂ : (Fin b → d) → ℝ),
        ((Nat.factorial a : ℝ) * ∑ i : Fin a → d, g₁ i) *
          ((Nat.factorial b : ℝ) * ∑ j : Fin b → d, g₂ j) =
          ∑ i : Fin a → d, ∑ j : Fin b → d,
            ((Nat.factorial a : ℝ) * g₁ i) * ((Nat.factorial b : ℝ) * g₂ j) := by
      intro g₁ g₂
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul_sum (fun i => ∑ x : Fin a → d, ‖v₁ i x‖ ^ 2) (fun j => ∑ y : Fin b → d, ‖v₂ j y‖ ^ 2)]
    rw [Finset.mul_sum Finset.univ _ (Nat.factorial (a + b) : ℝ)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum Finset.univ _ (Nat.factorial (a + b) : ℝ)]
    refine Finset.sum_le_sum fun j _ => ?_
    exact sym_vec_perm_overlap_nonneg_aux (hv₁_sym i) (hv₂_sym j)
  · -- Divide by `Z_a(ρ) ≥ 1` and `Z_b(ρ) ≥ 1`.
    have hZa : 1 ≤ symPartition a ρ := (sym_cycle_count_bound a ρ).1
    have hZb : 1 ≤ symPartition b ρ := (sym_cycle_count_bound b ρ).1
    have h1_nn : 0 ≤ ⟪symWeight a ρ, E₁⟫_ℝ := HermitianMat.inner_ge_zero (symWeight_nonneg a ρ) hE₁
    have h2_nn : 0 ≤ ⟪symWeight b ρ, E₂⟫_ℝ := HermitianMat.inner_ge_zero (symWeight_nonneg b ρ) hE₂
    have he1 : (symState a ρ).exp_val E₁ = (symPartition a ρ)⁻¹ * ⟪symWeight a ρ, E₁⟫_ℝ := by
      simp [MState.exp_val, symState]
    have he2 : (symState b ρ).exp_val E₂ = (symPartition b ρ)⁻¹ * ⟪symWeight b ρ, E₂⟫_ℝ := by
      simp [MState.exp_val, symState]
    rw [he1, he2]
    have hinv1 : (symPartition a ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZa
    have hinv2 : (symPartition b ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZb
    have hle1 : (symPartition a ρ)⁻¹ * ⟪symWeight a ρ, E₁⟫_ℝ ≤ ⟪symWeight a ρ, E₁⟫_ℝ := by
      nlinarith
    have hle2 : (symPartition b ρ)⁻¹ * ⟪symWeight b ρ, E₂⟫_ℝ ≤ ⟪symWeight b ρ, E₂⟫_ℝ := by
      nlinarith
    have hpos1 : 0 ≤ (symPartition a ρ)⁻¹ * ⟪symWeight a ρ, E₁⟫_ℝ :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) h1_nn
    have hpos2 : 0 ≤ (symPartition b ρ)⁻¹ * ⟪symWeight b ρ, E₂⟫_ℝ :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) h2_nn
    exact mul_le_mul hle1 hle2 hpos2 h1_nn
where
  sym_vec_perm_overlap_nonneg_aux {v : (Fin a → d) → ℂ} {w : (Fin b → d) → ℂ}
      (hv : ∀ π : Equiv.Perm (Fin a), ∀ x, v (x ∘ π) = v x)
      (hw : ∀ σ : Equiv.Perm (Fin b), ∀ y, w (y ∘ σ) = w y) :=
    sym_vec_prod_lower v hv w hw

/-- **Helstrom / POVM trace-norm bound:** for any Hermitian matrix `Δ` and any finite POVM `E`
    (`∀ τ, 0 ≤ E τ`, `∑ τ, E τ = 1`), `∑ τ, |⟪Δ, E τ⟫_ℝ| ≤ Δ.mat.traceNorm`. -/
lemma povm_sum_abs_inner_le_traceNorm {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (Δ : HermitianMat α ℂ) (E : ι → HermitianMat α ℂ) (hE_nn : ∀ τ, 0 ≤ E τ)
    (hE_sum : ∑ τ : ι, E τ = 1) :
    ∑ τ : ι, |⟪Δ, E τ⟫_ℝ| ≤ Δ.mat.traceNorm := by
  -- Decompose `Δ = Δ⁺ - Δ⁻` via `cfc (max · 0)` and `cfc (max (-·) 0)`.
  let Δpos : HermitianMat α ℂ := Δ.cfc (fun x => max x 0)
  let Δneg : HermitianMat α ℂ := Δ.cfc (fun x => max (-x) 0)
  have hpos_nn : 0 ≤ Δpos := by
    rw [HermitianMat.cfc_nonneg_iff]; intro i; exact le_max_right _ _
  have hneg_nn : 0 ≤ Δneg := by
    rw [HermitianMat.cfc_nonneg_iff]; intro i; exact le_max_right _ _
  have hΔ_eq : Δ = Δpos - Δneg := by
    have h1 : Δ.cfc id = Δ.cfc (fun x => max x 0 - max (-x) 0) := by
      refine Δ.cfc_congr fun x _ => ?_
      simp only [id_eq]
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [← Δ.cfc_id, h1, HermitianMat.cfc_sub_apply]
  have hsum_abs : Δpos + Δneg = Δ.cfc abs := by
    change Δ.cfc (fun x => max x 0) + Δ.cfc (fun x => max (-x) 0) = Δ.cfc abs
    rw [← HermitianMat.cfc_add_apply]
    refine Δ.cfc_congr fun x _ => ?_
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), add_zero, abs_of_nonneg hx]
    · rw [max_eq_right hx, max_eq_left (by linarith), zero_add, abs_of_nonpos hx]
  have htr_abs : (Δpos + Δneg).trace = Δ.mat.traceNorm := by
    rw [hsum_abs, Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues Δ.H]
    rw [← (Δ.cfc abs).sum_eigenvalues_eq_trace]
    obtain ⟨e, he⟩ := Δ.cfc_eigenvalues abs
    rw [he]
    exact Equiv.sum_comp e (fun i => |Δ.H.eigenvalues i|)
  have hpt : ∀ τ : ι, |⟪Δ, E τ⟫_ℝ| ≤ ⟪Δpos + Δneg, E τ⟫_ℝ := by
    intro τ
    rw [hΔ_eq, inner_sub_left, inner_add_left]
    have h1 : 0 ≤ ⟪Δpos, E τ⟫_ℝ := HermitianMat.inner_ge_zero hpos_nn (hE_nn τ)
    have h2 : 0 ≤ ⟪Δneg, E τ⟫_ℝ := HermitianMat.inner_ge_zero hneg_nn (hE_nn τ)
    rw [abs_le]; constructor <;> linarith
  calc
    ∑ τ : ι, |⟪Δ, E τ⟫_ℝ| ≤ ∑ τ : ι, ⟪Δpos + Δneg, E τ⟫_ℝ := Finset.sum_le_sum fun τ _ => hpt τ
    _ = ⟪Δpos + Δneg, ∑ τ : ι, E τ⟫_ℝ := (inner_sum _ _ _).symm
    _ = ⟪Δpos + Δneg, 1⟫_ℝ := by rw [hE_sum]
    _ = (Δpos + Δneg).trace := by rw [HermitianMat.inner_one]
    _ = Δ.mat.traceNorm := htr_abs

/-- Every `AdaptiveBatchProtocol` has at least one transcript (since every `step` has `0 < m`). -/
lemma transcript_nonempty {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (P : AdaptiveBatchProtocol d Out B) → Nonempty (AdaptiveBatchProtocol.Transcript P)
  | .halt _ => ⟨PUnit.unit⟩
  | .step _ _ _ hm _ next =>
      let y₀ : Fin _ := ⟨0, hm⟩
      let ⟨τ'⟩ := transcript_nonempty (next y₀)
      ⟨⟨y₀, τ'⟩⟩

/-- Cumulative POVM effect on `m` registers corresponding to a transcript `τ` of an
    `AdaptiveBatchProtocol d Out B` whose copy count never exceeds `m`, padded at the end with
    `1` on the unused `m - transcriptCopies τ` registers (`app_symmetric.tex` L46–48). -/
def transcriptEffect {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (P : AdaptiveBatchProtocol d Out B) → (m : ℕ) →
    (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m) →
    AdaptiveBatchProtocol.Transcript P → HermitianMat (Fin m → d) ℂ
  | .halt _, m, _, _ => (1 : HermitianMat (Fin m → d) ℂ)
  | .step k _hk _mOut _hm Λ cont, m, hle, ⟨y, τ'⟩ =>
      have hk_le : k ≤ m := by
        have := hle ⟨y, τ'⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this
        omega
      have hle' : ∀ σ : AdaptiveBatchProtocol.Transcript (cont y),
          AdaptiveBatchProtocol.transcriptCopies σ ≤ m - k := by
        intro σ
        have := hle ⟨y, σ⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this
        omega
      let E_rest := transcriptEffect (cont y) (m - k) hle' τ'
      let e_cast : (Fin (k + (m - k)) → d) ≃ (Fin m → d) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
      (tensorEffect (Λ.mats y) E_rest).reindex e_cast

lemma transcriptEffect_nonneg {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (m : ℕ)
      (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
      (τ : AdaptiveBatchProtocol.Transcript P),
      0 ≤ transcriptEffect P m hle τ
  | .halt _, _, _, _ => zero_le_one
  | .step _ _ _ _ Λ cont, m, hle, ⟨y, τ'⟩ => by
      dsimp only [transcriptEffect]
      exact hermitian_reindex_nonneg _
        (tensorEffect_nonneg (Λ.nonneg y) (transcriptEffect_nonneg (cont y) _ _ τ'))

lemma transcriptEffect_sum_eq_one {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (m : ℕ)
      (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m),
      ∑ τ : AdaptiveBatchProtocol.Transcript P, transcriptEffect P m hle τ = 1
  | .halt _, _, _ => by
      change ∑ _ : PUnit, (1 : HermitianMat _ ℂ) = 1
      simp
  | .step k hk mOut hm Λ cont, m, hle => by
      have hk_le : k ≤ m := by
        let y₀ : Fin mOut := ⟨0, hm⟩
        obtain ⟨σ₀⟩ := transcript_nonempty (cont y₀)
        have := hle ⟨y₀, σ₀⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this
        omega
      let e_cast : (Fin (k + (m - k)) → d) ≃ (Fin m → d) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
      have hsum_sig : (∑ τ : AdaptiveBatchProtocol.Transcript (.step k hk mOut hm Λ cont),
          transcriptEffect (.step k hk mOut hm Λ cont) m hle τ) =
          ∑ y : Fin mOut, ∑ τ' : AdaptiveBatchProtocol.Transcript (cont y),
            transcriptEffect (.step k hk mOut hm Λ cont) m hle ⟨y, τ'⟩ :=
        Fintype.sum_sigma (fun τ : Σ y : Fin mOut, AdaptiveBatchProtocol.Transcript (cont y) =>
          transcriptEffect (.step k hk mOut hm Λ cont) m hle τ)
      rw [hsum_sig]
      have hinner : ∀ y : Fin mOut,
          ∑ τ' : AdaptiveBatchProtocol.Transcript (cont y),
              transcriptEffect (.step k hk mOut hm Λ cont) m hle ⟨y, τ'⟩ =
            (tensorEffect (Λ.mats y) (1 : HermitianMat (Fin (m - k) → d) ℂ)).reindex e_cast := by
        intro y
        have hih := transcriptEffect_sum_eq_one (cont y) (m - k) (fun σ => by
          have := hle ⟨y, σ⟩; simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega)
        dsimp only [transcriptEffect]
        rw [← hermitian_reindex_finset_sum e_cast]
        congr 1
        have hlin : ∀ (E : AdaptiveBatchProtocol.Transcript (cont y) → HermitianMat (Fin (m - k) → d) ℂ),
            ∑ τ', tensorEffect (Λ.mats y) (E τ') = tensorEffect (Λ.mats y) (∑ τ', E τ') := by
          intro E
          apply HermitianMat.ext; ext x₁ x₂
          simp only [tensorEffect, HermitianMat.mat_finset_sum, HermitianMat.mat_reindex,
            Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, Finset.mul_sum]
        rw [hlin, hih]
      simp_rw [hinner]
      rw [HermitianMat.ext_iff]; ext x₁ x₂
      simp only [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_reindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, tensorEffect, HermitianMat.kronecker_mat,
        Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      set a₁ : Fin k → d := fun i => (e_cast.symm x₁) (Fin.castAdd (m - k) i)
      set a₂ : Fin k → d := fun i => (e_cast.symm x₂) (Fin.castAdd (m - k) i)
      set b₁ : Fin (m - k) → d := fun j => (e_cast.symm x₁) (Fin.natAdd k j)
      set b₂ : Fin (m - k) → d := fun j => (e_cast.symm x₂) (Fin.natAdd k j)
      change (∑ y : Fin mOut, (Λ.mats y).mat a₁ a₂) *
          (1 : HermitianMat (Fin (m - k) → d) ℂ).mat b₁ b₂ =
          (1 : HermitianMat (Fin m → d) ℂ).mat x₁ x₂
      have hsum_Λ : (∑ y : Fin mOut, (Λ.mats y).mat a₁ a₂) =
          (1 : Matrix (Fin k → d) (Fin k → d) ℂ) a₁ a₂ := by
        have hmat := congrArg HermitianMat.mat Λ.normalized
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hmat
        simpa [Matrix.sum_apply] using congrFun (congrFun hmat a₁) a₂
      rw [hsum_Λ]
      simp only [HermitianMat.mat_one, Matrix.one_apply]
      by_cases hx : x₁ = x₂
      · subst hx; simp [a₁, a₂, b₁, b₂]
      · rw [ite_eq_right hx]
        have hsym : e_cast.symm x₁ ≠ e_cast.symm x₂ := fun h => hx (e_cast.symm.injective h)
        by_cases h1 : a₁ = a₂
        · have h2 : b₁ ≠ b₂ := by
            intro h2; apply hsym; funext t
            refine Fin.addCases ?_ ?_ t
            · intro i; exact congrFun h1 i
            · intro j; exact congrFun h2 j
          simp [h2]
        · simp [h1]

/-- For ANY i.i.d. state `σ`, the Born-rule probability of transcript `τ` equals
    `⟪σ ⊗ᴹ^ m, transcriptEffect P m hle τ⟫_ℝ`. -/
lemma transcriptEffect_prob_iid {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (m : ℕ)
      (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
      (σ : MState d) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ) τ : ℝ) =
        ⟪(σ ⊗ᴹ^ m).M, transcriptEffect P m hle τ⟫_ℝ
  | .halt out, m, _, σ, PUnit.unit => by
      have hnorm : (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (AdaptiveBatchProtocol.iidSupply σ) PUnit.unit : ℝ) = 1 := by
        have h := (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (AdaptiveBatchProtocol.iidSupply σ)).normalized
        change ∑ x : PUnit, (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (AdaptiveBatchProtocol.iidSupply σ) x : ℝ) = 1 at h
        rwa [Fintype.sum_unique] at h
      rw [hnorm]
      simp only [transcriptEffect, HermitianMat.inner_one, MState.tr]
  | .step k hk mOut hm Λ cont, m, hle, σ, ⟨y, τ'⟩ => by
      have hk_le : k ≤ m := by
        have := hle ⟨y, τ'⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      have hle' : ∀ s : AdaptiveBatchProtocol.Transcript (cont y),
          AdaptiveBatchProtocol.transcriptCopies s ≤ m - k := by
        intro s; have := hle ⟨y, s⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      let e_cast : (Fin (k + (m - k)) → d) ≃ (Fin m → d) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
      let e_split : (Fin (k + (m - k)) → d) ≃ (Fin k → d) × (Fin (m - k) → d) :=
        (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl d)).trans
          (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (m - k)) d)
      have hstate_re : ((σ ⊗ᴹ^ m).M).reindex e_cast.symm =
          ((σ ⊗ᴹ^ k).M ⊗ₖ (σ ⊗ᴹ^ (m - k)).M).reindex e_split.symm := by
        apply HermitianMat.ext; ext x₁ x₂
        change ∏ t : Fin m, σ.m ((e_cast x₁) t) ((e_cast x₂) t) =
          (∏ i : Fin k, σ.m ((e_split x₁).1 i) ((e_split x₂).1 i)) *
            (∏ j : Fin (m - k), σ.m ((e_split x₁).2 j) ((e_split x₂).2 j))
        rw [← Equiv.prod_comp (finCongr (by omega : k + (m - k) = m)), Fin.prod_univ_add]
        rfl
      have hih := transcriptEffect_prob_iid (cont y) (m - k) hle' σ τ'
      change (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (cont y) (AdaptiveBatchProtocol.iidSupply σ) τ' : ℝ) = _
      rw [hih]
      dsimp only [transcriptEffect]
      have h1 : ⟪(σ ⊗ᴹ^ m).M, (tensorEffect (Λ.mats y) (transcriptEffect (cont y) (m - k) hle' τ')).reindex e_cast⟫_ℝ =
          ⟪((σ ⊗ᴹ^ m).M).reindex e_cast.symm,
            tensorEffect (Λ.mats y) (transcriptEffect (cont y) (m - k) hle' τ')⟫_ℝ := by
        rw [HermitianMat.reindex_inner, Equiv.symm_symm]
      rw [h1, hstate_re, tensorEffect, HermitianMat.reindex_inner,
        Equiv.symm_symm, HermitianMat.reindex_reindex, Equiv.symm_trans_self,
        HermitianMat.reindex_refl, hermitian_inner_kronecker]
      have hm_eq : (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) = ⟪(σ ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ := by
        change ⟪Λ.mats y, (σ ⊗ᴹ^ k).M⟫_ℝ = ⟪(σ ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ
        exact real_inner_comm _ _
      rw [hm_eq]

private lemma symWeight_reindex_congr {d : Type*} [Fintype d] [DecidableEq d]
    {a b : ℕ} (h : a = b) (ρ : MState d) :
    (symWeight b ρ).reindex (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl d)) = symWeight a ρ := by
  subst h; ext1; ext x₁ x₂
  simp only [HermitianMat.mat_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- **Multi-step adaptive symmetric domination (`eq:sym-domination`, `app_symmetric.tex` L49–52):**
    For any adaptive protocol `P` using `≤ m` copies and every transcript `τ`,
    `p_fresh(τ) ≤ ⟪W_m(ρ), E_τ⟫_ℝ`. -/
theorem sym_domination {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (m : ℕ)
      (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
      (ρ : MState d) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ) ≤
        ⟪symWeight m ρ, transcriptEffect P m hle τ⟫_ℝ
  | .halt out, m, _, ρ, PUnit.unit => by
      have hnorm : (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (symSupply ρ) PUnit.unit : ℝ) = 1 := by
        have h := (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (symSupply ρ)).normalized
        change ∑ x : PUnit, (AdaptiveBatchProtocol.transcriptLaw (AdaptiveBatchProtocol.halt (d := d) (B := B) out)
          (symSupply ρ) x : ℝ) = 1 at h
        rwa [Fintype.sum_unique] at h
      rw [hnorm]
      simp only [transcriptEffect, HermitianMat.inner_one]
      exact (sym_cycle_count_bound m ρ).1
  | .step k hk mOut hm Λ cont, m, hle, ρ, ⟨y, τ'⟩ => by
      have hk_le : k ≤ m := by
        have := hle ⟨y, τ'⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      have hle' : ∀ s : AdaptiveBatchProtocol.Transcript (cont y),
          AdaptiveBatchProtocol.transcriptCopies s ≤ m - k := by
        intro s; have := hle ⟨y, s⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
      let e_cast : (Fin (k + (m - k)) → d) ≃ (Fin m → d) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
      have hih := sym_domination (cont y) (m - k) hle' ρ τ'
      have hstep_le : (Λ.measure (symState k ρ) y : ℝ) ≤ ⟪symWeight k ρ, Λ.mats y⟫_ℝ := by
        have hZk : 1 ≤ symPartition k ρ := (sym_cycle_count_bound k ρ).1
        have hnn : 0 ≤ ⟪symWeight k ρ, Λ.mats y⟫_ℝ :=
          HermitianMat.inner_ge_zero (symWeight_nonneg k ρ) (Λ.nonneg y)
        have hmeas : (Λ.measure (symState k ρ) y : ℝ) =
            (symPartition k ρ)⁻¹ * ⟪symWeight k ρ, Λ.mats y⟫_ℝ := by
          change ⟪Λ.mats y, (symState k ρ).M⟫_ℝ = _
          rw [real_inner_comm]
          simp [symState]
        rw [hmeas]
        have hinv : (symPartition k ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZk
        nlinarith
      have hdom := (sym_domination_two ρ (Λ.mats y) (Λ.nonneg y)
        (transcriptEffect (cont y) (m - k) hle' τ')
        (transcriptEffect_nonneg (cont y) (m - k) hle' τ')).1
      have hW_cast : (symWeight m ρ).reindex e_cast.symm = symWeight (k + (m - k)) ρ :=
        symWeight_reindex_congr (by omega) ρ
      change (Λ.measure (symState k ρ) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (cont y) (symSupply ρ) τ' : ℝ) ≤ _
      calc
        (Λ.measure (symState k ρ) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (cont y) (symSupply ρ) τ' : ℝ)
          ≤ ⟪symWeight k ρ, Λ.mats y⟫_ℝ *
              ⟪symWeight (m - k) ρ, transcriptEffect (cont y) (m - k) hle' τ'⟫_ℝ :=
            mul_le_mul hstep_le hih (prob_nonneg _ _)
              (HermitianMat.inner_ge_zero (symWeight_nonneg k ρ) (Λ.nonneg y))
        _ ≤ ⟪symWeight (k + (m - k)) ρ,
              tensorEffect (Λ.mats y) (transcriptEffect (cont y) (m - k) hle' τ')⟫_ℝ := hdom
        _ = ⟪symWeight m ρ,
              (tensorEffect (Λ.mats y) (transcriptEffect (cont y) (m - k) hle' τ')).reindex e_cast⟫_ℝ := by
            rw [← hW_cast, HermitianMat.reindex_inner]; simp

/-- Averaged transcript distribution when an adaptive protocol runs on `m` copies of a single
    random-phase pure state `|ψ_s⟩` (`s ~ Unif({±1}^d)`). -/
def randPhaseTranscriptLaw {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d) :
    ProbDistribution (AdaptiveBatchProtocol.Transcript P) :=
  ProbDistribution.mk'
    (fun τ => probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ)))
    (fun τ => probExpect_nonneg _ fun s => prob_nonneg _ τ)
    (by
      simp only [probExpect]
      rw [Finset.sum_comm]
      have hinner : ∀ s : d → Bool,
          ∑ τ : AdaptiveBatchProtocol.Transcript P,
            ((ProbDistribution.uniform (α := d → Bool) s : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw P
                (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ)) =
          (ProbDistribution.uniform (α := d → Bool) s : ℝ) := by
        intro s
        rw [← Finset.mul_sum,
          (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s))).normalized, mul_one]
      simp_rw [hinner]
      exact (ProbDistribution.uniform (α := d → Bool)).normalized)

/-- **Lemma I.3 (`lem:sym-transfer`, `app_symmetric.tex` L20–69):**
    For any mixed state `ρ` with `h = ‖ρ.m‖`:
    1. Every Hermitian contraction `A` (`‖A.mat‖ ≤ 1`) has `E_s[⟨A⟩_{ψ_s}] = Tr(ρ A)` and
       `Var_s(⟨A⟩_{ψ_s}) ≤ 2 h`.
    2. For ANY adaptive batch protocol `P` consuming at most `m` copies on every transcript, the
       averaged transcript distribution under `|ψ_s⟩^{⊗ m}` is within total variation distance
       `(1/2) m^2 h + (exp(m^2 h / 2) - 1)` (which is `≤ 2 m^2 h` whenever `m^2 h ≤ 2`) of the
       transcript distribution obtained by supplying a fresh `ω_k(ρ)` to each `k`-copy batch. -/
theorem lem_sym_transfer {d Out : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (ρ : MState d)
    (P : AdaptiveBatchProtocol d Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m) :
    let h := ‖ρ.m‖
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (randPhaseState ρ s).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    tvDist (randPhaseTranscriptLaw P ρ)
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)) ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  refine ⟨fun A hA => ⟨randPhase_mean ρ A, randPhase_variance_le ρ A hA⟩, ?_⟩
  let E := transcriptEffect P m hle
  have hE_nn : ∀ τ, 0 ≤ E τ := transcriptEffect_nonneg P m hle
  have hE_sum : ∑ τ : AdaptiveBatchProtocol.Transcript P, E τ = 1 :=
    transcriptEffect_sum_eq_one P m hle
  -- Express `randPhaseTranscriptLaw P ρ τ = ⟪V_m, E τ⟫`.
  have hpure_eq : ∀ τ : AdaptiveBatchProtocol.Transcript P,
      (randPhaseTranscriptLaw P ρ τ : ℝ) = ⟪(randPhaseMoment m ρ).M, E τ⟫_ℝ := by
    intro τ
    change probExpect (ProbDistribution.uniform (α := d → Bool))
      (fun s => (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ)) = _
    simp_rw [transcriptEffect_prob_iid P m hle _ τ]
    dsimp only [probExpect, randPhaseMoment, E]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_left]
  -- Pointwise triangle inequality via `q_W(τ) = ⟪W_m(ρ), E τ⟫`.
  have hpt : ∀ τ : AdaptiveBatchProtocol.Transcript P,
      |(randPhaseTranscriptLaw P ρ τ : ℝ) -
        (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)| ≤
      |⟪(randPhaseMoment m ρ).M - symWeight m ρ, E τ⟫_ℝ| +
      (⟪symWeight m ρ, E τ⟫_ℝ - (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)) := by
    intro τ
    have hdom := sym_domination P m hle ρ τ
    rw [hpure_eq τ, inner_sub_left]
    have htri := abs_sub_le (⟪(randPhaseMoment m ρ).M, E τ⟫_ℝ) (⟪symWeight m ρ, E τ⟫_ℝ)
      (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hdom)] at htri
    exact htri
  unfold tvDist
  calc
    (1 / 2 : ℝ) * ∑ τ : AdaptiveBatchProtocol.Transcript P,
        |(randPhaseTranscriptLaw P ρ τ : ℝ) -
          (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ τ : AdaptiveBatchProtocol.Transcript P,
          (|⟪(randPhaseMoment m ρ).M - symWeight m ρ, E τ⟫_ℝ| +
            (⟪symWeight m ρ, E τ⟫_ℝ -
              (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ))) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hpt τ) (by norm_num)
    _ = (1 / 2 : ℝ) *
          ((∑ τ : AdaptiveBatchProtocol.Transcript P,
              |⟪(randPhaseMoment m ρ).M - symWeight m ρ, E τ⟫_ℝ|) +
            (symPartition m ρ - 1)) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← inner_sum, hE_sum,
          HermitianMat.inner_one,
          (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)).normalized]
        rfl
    _ ≤ (1 / 2 : ℝ) *
          (((randPhaseMoment m ρ).m - (symWeight m ρ).mat).traceNorm +
            (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · exact povm_sum_abs_inner_le_traceNorm ((randPhaseMoment m ρ).M - symWeight m ρ) E hE_nn hE_sum
        · have hZ := (sym_cycle_count_bound m ρ).2.1.trans (sym_cycle_count_bound m ρ).2.2
          linarith
    _ ≤ (1 / 2 : ℝ) *
          (((m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1)) +
            (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [randPhaseMoment_traceNorm_sub_symWeight m ρ]
    _ = (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by ring

end SymmetricTransfer

/-! ## Section 3: Self-Contained Weyl Tensor Moment & Fixed-Accuracy Batch LB (`app_batch.tex:23–60`) -/

section WeylMoment

local instance {p : ℕ} [Fact p.Prime] : Nonempty {b : ZMod p // b ≠ 0} :=
  ⟨⟨1, one_ne_zero⟩⟩

/-- Primitive `p`-th root of unity phase `ω^k = exp(2πi k / p)` for `k : ZMod p`. -/
def weylPhase (p : ℕ) (k : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ))

lemma weylPhase_zero (p : ℕ) [NeZero p] : weylPhase p 0 = 1 := by
  simp [weylPhase]

lemma weylPhase_add (p : ℕ) [NeZero p] (k₁ k₂ : ZMod p) :
    weylPhase p (k₁ + k₂) = weylPhase p k₁ * weylPhase p k₂ := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [weylPhase, weylPhase, weylPhase, ← Complex.exp_add]
  have hval : (k₁ + k₂).val + p * ((k₁.val + k₂.val) / p) = k₁.val + k₂.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (k₁.val + k₂.val) p
  have hvalC : ((k₁.val : ℂ) + (k₂.val : ℂ)) =
      ((k₁ + k₂).val : ℂ) + (p : ℂ) * (((k₁.val + k₂.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval.symm
  have hexp_eq :
      2 * Real.pi * Complex.I * (k₁.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (k₂.val : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((k₁ + k₂).val : ℂ) / (p : ℂ) +
        (((k₁.val + k₂.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : 2 * Real.pi * Complex.I * (k₁.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (k₂.val : ℂ) / (p : ℂ) =
        2 * Real.pi * Complex.I * ((k₁.val : ℂ) + (k₂.val : ℂ)) / (p : ℂ) := by ring
    rw [h1, hvalC]
    field_simp [hp]
  rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma weylPhase_conj (p : ℕ) [NeZero p] (k : ZMod p) :
    star (weylPhase p k) = weylPhase p (-k) := by
  have hprod : weylPhase p k * weylPhase p (-k) = 1 := by
    rw [← weylPhase_add, add_neg_cancel, weylPhase_zero]
  have hnorm : star (weylPhase p k) * weylPhase p k = 1 := by
    rw [weylPhase, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ)) =
        -(2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  calc
    star (weylPhase p k) = star (weylPhase p k) * (weylPhase p k * weylPhase p (-k)) := by
      rw [hprod, mul_one]
    _ = (star (weylPhase p k) * weylPhase p k) * weylPhase p (-k) := by ring
    _ = weylPhase p (-k) := by rw [hnorm, one_mul]

lemma weylPhase_one_ne_one (p : ℕ) [Fact p.Prime] : weylPhase p 1 ≠ 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  intro h
  rw [weylPhase] at h
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [hval1, Nat.cast_one, mul_one] at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : (1 : ℂ) / (p : ℂ) = (n : ℂ) := by
    have : 2 * Real.pi * Complex.I * ((1 : ℂ) / (p : ℂ)) =
        2 * Real.pi * Complex.I * (n : ℂ) := by
      calc
        2 * Real.pi * Complex.I * ((1 : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
    exact mul_left_cancel₀ h2piI this
  have hreal : (1 : ℝ) / (p : ℝ) = (n : ℝ) := Complex.ofReal_injective (by simpa using hdiv)
  have hnp : (1 : ℝ) = (n : ℝ) * (p : ℝ) := by
    rw [div_eq_iff hp_pos.ne'] at hreal; exact hreal
  have hnpZ : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast hnp
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hn_pos : 0 < n := by nlinarith
  nlinarith

lemma sum_weylPhase_mul (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ a : ZMod p, weylPhase p (a * c) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [weylPhase_zero]
  · simp only [hc, ↓reduceIte]
    have hbij : ∑ a : ZMod p, weylPhase p (a * c) = ∑ b : ZMod p, weylPhase p b := by
      let e : ZMod p ≃ ZMod p := Equiv.mulRight₀ c hc
      exact Equiv.sum_comp e (fun b => weylPhase p b)
    rw [hbij]
    set S := ∑ b : ZMod p, weylPhase p b
    have hshift : weylPhase p 1 * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      simp_rw [← weylPhase_add]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun b => weylPhase p b)
    have hne : weylPhase p 1 - 1 ≠ 0 := sub_ne_zero.mpr (weylPhase_one_ne_one p)
    have hmul0 : (weylPhase p 1 - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left hne

/-- Modular shift matrix `X |y⟩ = |y + 1⟩` on `ZMod p`. -/
def weylX (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun x y => if x = y + 1 then 1 else 0

/-- Modular clock matrix `Z |y⟩ = ω^y |y⟩` on `ZMod p`. -/
def weylZ (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal (fun y => weylPhase p y)

/-- Weyl unitary `W_{a, b} = (X Z^a)^b` on `ZMod p` (`app_batch.tex` L35–37). -/
def weylW (p : ℕ) [NeZero p] (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  (weylX p * (weylZ p) ^ a.val) ^ b.val

lemma weylZ_pow_entry (p : ℕ) [NeZero p] (k : ℕ) (x y : ZMod p) :
    ((weylZ p) ^ k) x y = if x = y then weylPhase p ((k : ZMod p) * y) else 0 := by
  induction k with
  | zero => simp [Matrix.one_apply, weylPhase_zero]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_eq_single x]
      · have hzx : weylZ p x x = weylPhase p x := by simp [weylZ]
        rw [hzx, ih]
        by_cases h : x = y
        · subst h
          simp only [↓reduceIte, ← weylPhase_add, Nat.cast_add, Nat.cast_one]
          congr 1; ring
        · simp [h]
      · intro z _ hz
        have hxz : weylZ p x z = 0 := by simp [weylZ, Ne.symm hz]
        rw [hxz, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma weylXZ_pow_entry (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a : ZMod p) :
    ∀ (n : ℕ) (x y : ZMod p),
      ((weylX p * (weylZ p) ^ a.val) ^ n) x y =
        if x = y + (n : ZMod p) then
          weylPhase p (a * ((n : ZMod p) * y + (n : ZMod p) * ((n : ZMod p) - 1) * (2 : ZMod p)⁻¹))
        else 0
  | 0, x, y => by simp [Matrix.one_apply, weylPhase_zero]
  | n + 1, x, y => by
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have hXZ : ∀ u v : ZMod p, (weylX p * (weylZ p) ^ a.val) u v =
          if u = v + 1 then weylPhase p (a * v) else 0 := by
        intro u v
        simp only [Matrix.mul_apply, weylX, weylZ_pow_entry, ZMod.natCast_zmod_val]
        rw [Finset.sum_eq_single v]
        · simp
        · intro z _ hz; simp [hz]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [hXZ, weylXZ_pow_entry p hp_odd a n]
      rw [Finset.sum_eq_single (y + (n : ZMod p))]
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hadd_eq : y + (n : ZMod p) + 1 = y + ((n : ZMod p) + 1) := by ring
        rw [hadd_eq]
        split_ifs
        · rw [← weylPhase_add]
          congr 1
          have hhalf : (n : ZMod p) * ((n : ZMod p) - 1) * (2 : ZMod p)⁻¹ + (n : ZMod p) =
              ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) * (2 : ZMod p)⁻¹ := by
            apply mul_right_cancel₀ h2ne
            have hinv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
            calc
              ((n : ZMod p) * ((n : ZMod p) - 1) * (2 : ZMod p)⁻¹ + (n : ZMod p)) * 2
                = (n : ZMod p) * ((n : ZMod p) - 1) * ((2 : ZMod p)⁻¹ * 2) + (n : ZMod p) * 2 := by ring
              _ = (n : ZMod p) * ((n : ZMod p) - 1) + (n : ZMod p) * 2 := by rw [hinv, mul_one]
              _ = ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) := by ring
              _ = ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) * ((2 : ZMod p)⁻¹ * 2) := by rw [hinv, mul_one]
              _ = ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) * (2 : ZMod p)⁻¹ * 2 := by ring
          calc
            a * (y + (n : ZMod p)) +
                a * ((n : ZMod p) * y + (n : ZMod p) * ((n : ZMod p) - 1) * (2 : ZMod p)⁻¹)
              = a * (((n : ZMod p) + 1) * y +
                  ((n : ZMod p) * ((n : ZMod p) - 1) * (2 : ZMod p)⁻¹ + (n : ZMod p))) := by ring
            _ = a * (((n : ZMod p) + 1) * y +
                  ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) * (2 : ZMod p)⁻¹) := by rw [hhalf]
        · rw [zero_mul]
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma weylW_entry (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b x y : ZMod p) :
    weylW p a b x y =
      if x = y + b then weylPhase p (a * (b * y + b * (b - 1) * (2 : ZMod p)⁻¹)) else 0 := by
  simpa [weylW, ZMod.natCast_zmod_val] using weylXZ_pow_entry p hp_odd a b.val x y

lemma weylW_conjTranspose_entry (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b x y : ZMod p) :
    (weylW p a b)ᴴ x y =
      if x = y - b then weylPhase p (a * ((-b) * y + b * (b + 1) * (2 : ZMod p)⁻¹)) else 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  simp only [Matrix.conjTranspose_apply, weylW_entry p hp_odd a b y x]
  have hiff : y = x + b ↔ x = y - b := ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h]; ring⟩
  by_cases h : x = y - b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, weylPhase_conj]
    congr 1
    have hinv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
    have hq : -(b * (y - b) + b * (b - 1) * (2 : ZMod p)⁻¹) =
        (-b) * y + b * (b + 1) * (2 : ZMod p)⁻¹ := by
      apply mul_right_cancel₀ h2ne
      calc
        (-(b * (y - b) + b * (b - 1) * (2 : ZMod p)⁻¹)) * 2
          = -(b * (y - b) * 2 + b * (b - 1) * ((2 : ZMod p)⁻¹ * 2)) := by ring
        _ = -(b * (y - b) * 2 + b * (b - 1)) := by rw [hinv, mul_one]
        _ = (-b) * y * 2 + b * (b + 1) := by ring
        _ = (-b) * y * 2 + b * (b + 1) * ((2 : ZMod p)⁻¹ * 2) := by rw [hinv, mul_one]
        _ = ((-b) * y + b * (b + 1) * (2 : ZMod p)⁻¹) * 2 := by ring
    calc
      -(a * (b * x + b * (b - 1) * (2 : ZMod p)⁻¹))
        = a * (-(b * (y - b) + b * (b - 1) * (2 : ZMod p)⁻¹)) := by rw [h]; ring
      _ = a * ((-b) * y + b * (b + 1) * (2 : ZMod p)⁻¹) := by rw [hq]
  · have h' : y ≠ x + b := fun hp => h (hiff.mp hp)
    simp only [h, h', ↓reduceIte, star_zero]

lemma weylW_mem_unitary (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b : ZMod p) :
    weylW p a b ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylW_entry p hp_odd a b]
  rw [Finset.sum_eq_single (x + b)]
  · simp only [↓reduceIte, Matrix.one_apply]
    have hiff : x + b = y + b ↔ x = y := add_left_inj b
    by_cases h : x = y
    · subst h
      simp only [↓reduceIte, weylPhase_conj, ← weylPhase_add, neg_add_cancel, weylPhase_zero]
    · have h' : x + b ≠ y + b := fun hp => h (hiff.mp hp)
      simp only [h, h', ↓reduceIte, mul_zero]
  · intro z _ hz; simp [hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma weylW_trace_zero (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a : ZMod p) {b : ZMod p}
    (hb : b ≠ 0) : (weylW p a b).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, weylW_entry p hp_odd a b]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hne : x ≠ x + b := fun h => hb (by
    have : x + 0 = x + b := by simpa using h
    exact (add_left_cancel this).symm)
  simp [hne]

/-- Ternary exponent `s ∈ {-1, 0, +1}` for each coordinate of a Weyl tensor monomial
    `T_s(W) = ⨂_r W^{s_r}` (`app_batch.tex` L47–50). -/
inductive WeylExp : Type
  | neg : WeylExp
  | zero : WeylExp
  | pos : WeylExp
  deriving DecidableEq

instance : Fintype WeylExp :=
  ⟨{WeylExp.neg, WeylExp.zero, WeylExp.pos}, fun x => by cases x <;> simp⟩

/-- Sign of a `WeylExp` in `ZMod p`. -/
def WeylExp.toZMod (p : ℕ) : WeylExp → ZMod p
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Operator factor `W^s` (`Wᴴ`, `1`, `W`) corresponding to `s : WeylExp`. -/
def WeylExp.op {α : Type*} [DecidableEq α] (W : Matrix α α ℂ) : WeylExp → Matrix α α ℂ
  | .neg => Wᴴ
  | .zero => 1
  | .pos => W

/-- Weight (number of non-identity factors) of a Weyl monomial `s : Fin B → WeylExp`. -/
def weylWeight {B : ℕ} (s : Fin B → WeylExp) : ℕ :=
  (Finset.univ.filter (fun r : Fin B => s r ≠ .zero)).card

/-- Tensor monomial `T_s(W) = ⨂_{r=1}^B W^{s_r}` on `Fin B → ZMod p`. -/
def weylTensor (p B : ℕ) (s : Fin B → WeylExp) (W : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Fin B → ZMod p) (Fin B → ZMod p) ℂ :=
  Matrix.piProd (fun r : Fin B => (s r).op W)

/-- Unified entry formula for `(s.op (weylW p a b)) x y * ((s.op (weylW p a b))ᴴ) u v`:
    the quadratic shift `b(b-1)/2 + b(b+1)/2 = b^2` cancels the sign `s = ±1` identically! -/
lemma weylExp_pair_entry (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b : ZMod p)
    (e : WeylExp) (x y u v : ZMod p) :
    e.op (weylW p a b) x y * (e.op (weylW p a b))ᴴ u v =
      if x = y + e.toZMod p * b ∧ u = v - e.toZMod p * b then
        weylPhase p (a * ((if e = .zero then 0 else b ^ 2) + e.toZMod p * b * (y - v)))
      else 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hinv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
  have hsum_quad : b * (b - 1) * (2 : ZMod p)⁻¹ + b * (b + 1) * (2 : ZMod p)⁻¹ = b ^ 2 := by
    apply mul_right_cancel₀ h2ne
    calc
      (b * (b - 1) * (2 : ZMod p)⁻¹ + b * (b + 1) * (2 : ZMod p)⁻¹) * 2
        = (b * (b - 1) + b * (b + 1)) * ((2 : ZMod p)⁻¹ * 2) := by ring
      _ = b * (b - 1) + b * (b + 1) := by rw [hinv, mul_one]
      _ = b ^ 2 * 2 := by ring
  cases e with
  | zero =>
    simp only [WeylExp.op, WeylExp.toZMod, Matrix.conjTranspose_one, Matrix.one_apply, zero_mul,
      add_zero, sub_zero, ↓reduceIte, mul_zero, weylPhase_zero]
    by_cases h1 : x = y <;> by_cases h2 : u = v <;> simp [h1, h2]
  | pos =>
    simp only [WeylExp.op, WeylExp.toZMod, one_mul, reduceCtorEq, ↓reduceIte,
      weylW_entry p hp_odd a b, weylW_conjTranspose_entry p hp_odd a b]
    by_cases h1 : x = y + b <;> by_cases h2 : u = v - b <;> simp only [h1, h2, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
    rw [← weylPhase_add]
    congr 1
    calc
      a * (b * y + b * (b - 1) * (2 : ZMod p)⁻¹) +
          a * (-b * v + b * (b + 1) * (2 : ZMod p)⁻¹)
        = a * ((b * (b - 1) * (2 : ZMod p)⁻¹ + b * (b + 1) * (2 : ZMod p)⁻¹) + b * (y - v)) := by ring
      _ = a * (b ^ 2 + b * (y - v)) := by rw [hsum_quad]
  | neg =>
    simp only [WeylExp.op, WeylExp.toZMod, Matrix.conjTranspose_conjTranspose, neg_mul, one_mul,
      reduceCtorEq, ↓reduceIte, weylW_entry p hp_odd a b, weylW_conjTranspose_entry p hp_odd a b]
    have hsub1 : y + -b = y - b := sub_eq_add_neg y b |>.symm
    have hsub2 : v - -b = v + b := sub_neg_eq_add v b
    rw [hsub1, hsub2]
    by_cases h1 : x = y - b <;> by_cases h2 : u = v + b <;> simp only [h1, h2, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
    rw [← weylPhase_add]
    congr 1
    calc
      a * (-(b * y) + b * (b + 1) * (2 : ZMod p)⁻¹) +
          a * (b * v + b * (b - 1) * (2 : ZMod p)⁻¹)
        = a * ((b * (b - 1) * (2 : ZMod p)⁻¹ + b * (b + 1) * (2 : ZMod p)⁻¹) + -(b * (y - v))) := by ring
      _ = a * (b ^ 2 + -(b * (y - v))) := by rw [hsum_quad]

/-- **Self-contained proof of `[NTGK25, Prop. 11]` (`app_batch.tex` L41–51):**
    For any odd prime `p`, batch size `B`, and non-identity Weyl monomial `s : Fin B → WeylExp`
    of weight `1 ≤ m < p`, the averaged tensor operator
    `E_{a ∈ 𝔽_p, b ∈ 𝔽_pˣ} [T_s(W_{a,b}) ⊗ T_s(W_{a,b})ᴴ]`
    is `(p - 1)⁻¹` times a partial permutation involution, hence has L2 operator norm at most
    `1 / (p - 1)`. -/
theorem weyl_tensor_moment_norm (p B : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (s : Fin B → WeylExp) (hm1 : 1 ≤ weylWeight s) (hmp : weylWeight s < p) :
    let avg : Matrix ((Fin B → ZMod p) × (Fin B → ZMod p))
                     ((Fin B → ZMod p) × (Fin B → ZMod p)) ℂ :=
      (((p * (p - 1) : ℕ) : ℝ)⁻¹ : ℂ) •
        ∑ a : ZMod p, ∑ b : {b : ZMod p // b ≠ 0},
          Matrix.kroneckerMap (· * ·) (weylTensor p B s (weylW p a b.1))
            (weylTensor p B s (weylW p a b.1))ᴴ
    ‖avg‖ ≤ 1 / ((p : ℝ) - 1) := by
  intro avg
  have hp_ge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3
    linarith
  have hm_ne : (weylWeight s : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ weylWeight s := (ZMod.natCast_eq_zero_iff (weylWeight s) p).mp h0
    have hle : p ≤ weylWeight s := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Define the partial involution `b_of (y, v) = -m⁻¹ * ∑_r s_r (y_r - v_r)` and `M = (p - 1) • avg`.
  let b_of : (Fin B → ZMod p) × (Fin B → ZMod p) → ZMod p :=
    fun yv => -((weylWeight s : ZMod p)⁻¹ * ∑ r : Fin B, (s r).toZMod p * (yv.1 r - yv.2 r))
  let target : (Fin B → ZMod p) × (Fin B → ZMod p) → (Fin B → ZMod p) × (Fin B → ZMod p) :=
    fun yv =>
      (fun r => yv.1 r + (s r).toZMod p * b_of yv,
       fun r => yv.2 r - (s r).toZMod p * b_of yv)
  let M : Matrix ((Fin B → ZMod p) × (Fin B → ZMod p))
                 ((Fin B → ZMod p) × (Fin B → ZMod p)) ℂ :=
    fun xu yv => if b_of yv ≠ 0 ∧ xu = target yv then 1 else 0
  -- Show `avg = ((p - 1 : ℝ)⁻¹ : ℂ) • M` by explicitly summing over `a` and `b ≠ 0`!
  have havg_eq : avg = (((p : ℝ) - 1)⁻¹ : ℂ) • M := by
    have hp_cast : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [avg, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, weylTensor]
    have hT_conj : ∀ (a b : ZMod p),
        (Matrix.piProd (fun r : Fin B => (s r).op (weylW p a b)))ᴴ u v =
          ∏ r : Fin B, ((s r).op (weylW p a b))ᴴ (u r) (v r) := by
      intro a b
      simp [Matrix.conjTranspose_apply, Matrix.piProd, RCLike.star_def]
    simp_rw [hT_conj, Matrix.piProd, Matrix.of_apply, ← Finset.prod_mul_distrib,
      weylExp_pair_entry p hp_odd]
    -- Pull out the coordinate shift condition `x r = y r + s_r b ∧ u r = v r - s_r b`.
    have hprod_eval : ∀ (a b : ZMod p),
        (∏ r : Fin B,
          if x r = y r + (s r).toZMod p * b ∧ u r = v r - (s r).toZMod p * b then
            weylPhase p (a * ((if s r = .zero then 0 else b ^ 2) + (s r).toZMod p * b * (y r - v r)))
          else 0) =
        if (∀ r, x r = y r + (s r).toZMod p * b ∧ u r = v r - (s r).toZMod p * b) then
          weylPhase p (a * (b * ((weylWeight s : ZMod p) * b + ∑ r : Fin B, (s r).toZMod p * (y r - v r))))
        else 0 := by
      intro a b
      by_cases hall : ∀ r : Fin B, x r = y r + (s r).toZMod p * b ∧ u r = v r - (s r).toZMod p * b
      · rw [ite_eq_left hall]
        have hfac : ∀ r : Fin B,
            (if x r = y r + (s r).toZMod p * b ∧ u r = v r - (s r).toZMod p * b then
              weylPhase p (a * ((if s r = .zero then 0 else b ^ 2) + (s r).toZMod p * b * (y r - v r)))
            else 0) =
            weylPhase p (a * ((if s r = .zero then 0 else b ^ 2) + (s r).toZMod p * b * (y r - v r))) :=
          fun r => ite_eq_left (hall r)
        simp_rw [hfac]
        have hprod_phase : ∀ (g : Fin B → ZMod p),
            (∏ r : Fin B, weylPhase p (g r)) = weylPhase p (∑ r : Fin B, g r) := by
          intro g
          have aux : ∀ (S : Finset (Fin B)),
              (∏ r ∈ S, weylPhase p (g r)) = weylPhase p (∑ r ∈ S, g r) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp [weylPhase_zero]
            | insert i S hi ih =>
                rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, weylPhase_add]
          exact aux Finset.univ
        rw [hprod_phase]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib]
        have hwt : ∑ r : Fin B, (if s r = .zero then (0 : ZMod p) else b ^ 2) =
            (weylWeight s : ZMod p) * b ^ 2 := by
          have h1 : (∑ r : Fin B, if s r = .zero then (0 : ZMod p) else b ^ 2) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin B => s r ≠ .zero), b ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : s r = .zero <;> simp [hr]
          rw [h1, Finset.sum_const, nsmul_eq_mul]; rfl
        have hsum_lin : ∑ r : Fin B, (s r).toZMod p * b * (y r - v r) =
            b * ∑ r : Fin B, (s r).toZMod p * (y r - v r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hwt, hsum_lin]; ring
      · simp only [hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨r₀, hr₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hr₀ h1 h2
    simp_rw [hprod_eval]
    rw [Finset.sum_comm]
    -- Sum over `a : ZMod p` for each fixed `b ≠ 0`!
    have hsum_a : ∀ b : {b : ZMod p // b ≠ 0},
        (∑ a : ZMod p,
          if (∀ r, x r = y r + (s r).toZMod p * b.1 ∧ u r = v r - (s r).toZMod p * b.1) then
            weylPhase p (a * (b.1 * ((weylWeight s : ZMod p) * b.1 +
              ∑ r : Fin B, (s r).toZMod p * (y r - v r))))
          else 0) =
        if b.1 = b_of (y, v) ∧ (x, u) = target (y, v) then (p : ℂ) else 0 := by
      intro ⟨b, hb⟩
      by_cases hshift : ∀ r, x r = y r + (s r).toZMod p * b ∧ u r = v r - (s r).toZMod p * b
      · simp only [ite_eq_left hshift]
        rw [sum_weylPhase_mul]
        have hzero_iff :
            b * ((weylWeight s : ZMod p) * b + ∑ r : Fin B, (s r).toZMod p * (y r - v r)) = 0 ↔
              b = b_of (y, v) := by
          rw [mul_eq_zero, or_iff_right hb]
          constructor
          · intro h
            have h1 : (weylWeight s : ZMod p) * b = -∑ r : Fin B, (s r).toZMod p * (y r - v r) :=
              eq_neg_of_add_eq_zero_left h
            calc
              b = (weylWeight s : ZMod p)⁻¹ * ((weylWeight s : ZMod p) * b) := by
                rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
              _ = b_of (y, v) := by rw [h1]; dsimp only [b_of]; ring
          · intro h
            rw [h]; dsimp only [b_of]
            rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, neg_add_cancel]
        by_cases hbeq : b = b_of (y, v)
        · have hxu : (x, u) = target (y, v) := by
            dsimp only [target]
            refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
            · rw [← hbeq]; exact (hshift r).1
            · rw [← hbeq]; exact (hshift r).2
          rw [ite_eq_left (hzero_iff.mpr hbeq), ite_eq_left ⟨hbeq, hxu⟩]
        · have hne0 : b * ((weylWeight s : ZMod p) * b + ∑ r : Fin B, (s r).toZMod p * (y r - v r)) ≠ 0 :=
            fun h => hbeq (hzero_iff.mp h)
          rw [ite_eq_right hne0, ite_eq_right (fun h => hbeq h.1)]
      · simp only [ite_eq_right hshift, Finset.sum_const_zero]
        have hnot : ¬ (b = b_of (y, v) ∧ (x, u) = target (y, v)) := by
          rintro ⟨rfl, hxu⟩
          apply hshift
          intro r
          have h1 := congrFun (congrArg Prod.fst hxu) r
          have h2 := congrFun (congrArg Prod.snd hxu) r
          exact ⟨h1, h2⟩
        rw [ite_eq_right hnot]
    simp_rw [hsum_a]
    -- Now sum over `b ≠ 0`: at most one `b` equals `b_of (y, v)`.
    have hsum_b : (∑ b : {b : ZMod p // b ≠ 0},
        if b.1 = b_of (y, v) ∧ (x, u) = target (y, v) then (p : ℂ) else 0) =
        if b_of (y, v) ≠ 0 ∧ (x, u) = target (y, v) then (p : ℂ) else 0 := by
      by_cases hcond : b_of (y, v) ≠ 0 ∧ (x, u) = target (y, v)
      · rw [ite_eq_left hcond]
        rw [Finset.sum_eq_single ⟨b_of (y, v), hcond.1⟩]
        · simp [hcond.2]
        · intro ⟨b, hb⟩ _ hne
          have hbne : b ≠ b_of (y, v) := fun heq => hne (Subtype.ext heq)
          simp [hbne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun ⟨b, hb⟩ _ => ?_
        have hnot : ¬ (b = b_of (y, v) ∧ (x, u) = target (y, v)) := by
          rintro ⟨rfl, hxu⟩; exact hcond ⟨hb, hxu⟩
        simp [hnot]
    rw [hsum_b]
    rw [hp_cast]
    dsimp only [M]
    split_ifs
    · push_cast; field_simp [hp_ne, show ((p : ℂ) - 1) ≠ 0 from by exact_mod_cast hp1_pos.ne']
    · simp
  -- Show `‖M‖ ≤ 1` because `target` is injective on `{yv | b_of yv ≠ 0}` (in fact an involution!).
  have htarget_invol : ∀ yv, target (target yv) = yv ∧ b_of (target yv) = -b_of yv := by
    intro ⟨y, v⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hsq : ∀ r : Fin B, (s r).toZMod p * (s r).toZMod p = if s r = .zero then 0 else 1 := by
      intro r; cases s r <;> simp [WeylExp.toZMod]
    have hsum_target : ∑ r : Fin B, (s r).toZMod p * ((target (y, v)).1 r - (target (y, v)).2 r) =
        (∑ r : Fin B, (s r).toZMod p * (y r - v r)) + 2 * (weylWeight s : ZMod p) * b_of (y, v) := by
      have hterm : ∀ r : Fin B,
          (s r).toZMod p * ((target (y, v)).1 r - (target (y, v)).2 r) =
            (s r).toZMod p * (y r - v r) +
              (if s r = .zero then (0 : ZMod p) else 2 * b_of (y, v)) := by
        intro r
        dsimp only [target]
        have h1 : (s r).toZMod p * ((y r + (s r).toZMod p * b_of (y, v)) -
            (v r - (s r).toZMod p * b_of (y, v))) =
            (s r).toZMod p * (y r - v r) + 2 * ((s r).toZMod p * (s r).toZMod p) * b_of (y, v) := by
          ring
        rw [h1, hsq r]
        by_cases hr : s r = .zero <;> simp [hr]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hwt : ∑ r : Fin B, (if s r = .zero then (0 : ZMod p) else 2 * b_of (y, v)) =
          (weylWeight s : ZMod p) * (2 * b_of (y, v)) := by
        have h1 : (∑ r : Fin B, if s r = .zero then (0 : ZMod p) else 2 * b_of (y, v)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin B => s r ≠ .zero), (2 * b_of (y, v)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : s r = .zero <;> simp [hr]
        rw [h1, Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hwt]; ring
    have hb_neg : b_of (target (y, v)) = -b_of (y, v) := by
      dsimp only [b_of]
      rw [hsum_target, mul_add]
      have h1 : (weylWeight s : ZMod p)⁻¹ * (2 * (weylWeight s : ZMod p) * b_of (y, v)) =
          2 * b_of (y, v) := by
        calc
          (weylWeight s : ZMod p)⁻¹ * (2 * (weylWeight s : ZMod p) * b_of (y, v))
            = 2 * ((weylWeight s : ZMod p)⁻¹ * (weylWeight s : ZMod p)) * b_of (y, v) := by ring
          _ = 2 * b_of (y, v) := by rw [inv_mul_cancel₀ hm_ne, mul_one]
      rw [h1]
      change -( (weylWeight s : ZMod p)⁻¹ * ∑ r, (s r).toZMod p * (y r - v r) + 2 * b_of (y, v)) =
        -b_of (y, v)
      have hdef : (weylWeight s : ZMod p)⁻¹ * ∑ r, (s r).toZMod p * (y r - v r) = -b_of (y, v) := by
        dsimp only [b_of]; ring
      rw [hdef]; ring
    refine ⟨?_, hb_neg⟩
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_) <;>
      simp [target, hb_neg]
  have hM_norm : ‖M‖ ≤ 1 := by
    -- `M` is Hermitian (`Mᴴ = M`) and `Mᴴ * M` is a diagonal `{0, 1}` matrix, so `‖M‖^2 ≤ 1`.
    have hMM : Mᴴ * M = Matrix.diagonal (fun yv => if b_of yv ≠ 0 then (1 : ℂ) else 0) := by
      ext yv₁ yv₂
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      dsimp only [M]
      by_cases hb1 : b_of yv₁ = 0
      · simp only [hb1, ne_eq, not_true_eq_false, false_and, ↓reduceIte, star_zero, zero_mul,
          Finset.sum_const_zero]
        by_cases heq : yv₁ = yv₂ <;> simp [heq]
      · rw [Finset.sum_eq_single (target yv₁)]
        · simp only [hb1, ne_eq, not_false_eq_true, true_and, ↓reduceIte, star_one, one_mul]
          by_cases heq : yv₁ = yv₂
          · subst heq; simp [hb1]
          · simp only [heq, ↓reduceIte]
            have hne_t : ¬ (b_of yv₂ ≠ 0 ∧ target yv₁ = target yv₂) := by
              rintro ⟨_, ht⟩
              have := congrArg target ht
              rw [(htarget_invol yv₁).1, (htarget_invol yv₂).1] at this
              exact heq this
            simp [hne_t]
        · intro xu _ hxu; simp [hxu]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hdiag_norm : ‖Matrix.diagonal (fun yv : (Fin B → ZMod p) × (Fin B → ZMod p) =>
        if b_of yv ≠ 0 then (1 : ℂ) else 0)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro yv
      split_ifs <;> simp
    have hsq : ‖M‖ * ‖M‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, hMM]
      exact hdiag_norm
    nlinarith [norm_nonneg M]
  have hsc : (((p : ℝ) - 1)⁻¹ : ℂ) = ((((p : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [havg_eq, hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp1_pos.le), one_div]
  calc
    ((p : ℝ) - 1)⁻¹ * ‖M‖ ≤ ((p : ℝ) - 1)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hM_norm (inv_nonneg.mpr hp1_pos.le)
    _ = ((p : ℝ) - 1)⁻¹ := mul_one _

/-- For any mixed state `ρ : MState α` and matrix `M`, `‖(ρ.m * M).trace‖ ≤ ‖M‖`. -/
lemma norm_trace_mstate_mul_le_opNorm {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : MState α) (M : Matrix α α ℂ) :
    ‖(ρ.m * M).trace‖ ≤ ‖M‖ := by
  calc
    ‖(ρ.m * M).trace‖ ≤ (ρ.m * M).traceNorm := Matrix.abs_trace_le_traceNorm (ρ.m * M)
    _ ≤ ρ.m.traceNorm * ‖M‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm ρ.m M
    _ = ‖M‖ := by
        have htn : ρ.m.traceNorm = 1 := by
          have h : (ρ.m.traceNorm : ℂ) = (1 : ℂ) := by
            rw [← ρ.tr']; exact ρ.psd.traceNorm_eq_trace
          have hre := congrArg Complex.re h
          rw [Complex.ofReal_re, Complex.one_re] at hre
          exact hre
        rw [htn, one_mul]

/-- Underlying Hermitian matrix `(I + (3/7)(W + Wᴴ)) / p` of `weylAltState`. -/
private def weylAltMat (p : ℕ) [Fact p.Prime] (a : ZMod p)
    (b : {b : ZMod p // b ≠ 0}) : HermitianMat (ZMod p) ℂ :=
  ⟨((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
      ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)), by
    have hHH : (weylW p a b.1 + (weylW p a b.1)ᴴ)ᴴ = weylW p a b.1 + (weylW p a b.1)ᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    change (((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
        ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)))ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, hHH]⟩

private lemma weylAltMat_mat (p : ℕ) [Fact p.Prime] (a : ZMod p) (b : {b : ZMod p // b ≠ 0}) :
    (weylAltMat p a b).mat =
      ((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
        ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)) :=
  rfl

/-- Weyl alternative state `ρ_{a, b} = (I + (3/7)(W + Wᴴ)) / p` on `ZMod p`
    (`app_batch.tex` L37–39, with `η = 1/7`). -/
def weylAltState (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a : ZMod p)
    (b : {b : ZMod p // b ≠ 0}) : MState (ZMod p) where
  M := weylAltMat p a b
  nonneg := by
    let W := weylW p a b.1
    set H : Matrix (ZMod p) (ZMod p) ℂ := W + Wᴴ
    have hW_norm : ‖W‖ ≤ 1 := by
      have hsq : ‖W‖ * ‖W‖ = 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self W]
        have hu := Matrix.mem_unitaryGroup_iff'.mp (weylW_mem_unitary p hp_odd a b.1)
        rw [Matrix.star_eq_conjTranspose] at hu
        rw [hu, norm_one]
      nlinarith [norm_nonneg W]
    have hH_norm : ‖H‖ ≤ 2 := by
      calc
        ‖H‖ ≤ ‖W‖ + ‖Wᴴ‖ := norm_add_le _ _
        _ = ‖W‖ + ‖W‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ 2 := by linarith
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    -- Show `1 + (3/7)(W + Wᴴ) ≥ (1/7) • 1 ≥ 0` via L2 quadratic form bound!
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(weylAltMat p a b).H, fun v => ?_⟩
    set x : EuclideanSpace ℂ (ZMod p) := WithLp.toLp 2 v
    have hinner_v : star v ⬝ᵥ v = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, x]
    have hH_herm : H.IsHermitian := by
      change Hᴴ = H
      dsimp only [H]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    have hquad_real : (star v ⬝ᵥ H.mulVec v).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      rw [← RCLike.star_def]
      have hstep : star (star v ⬝ᵥ H.mulVec v) = star (H.mulVec v) ⬝ᵥ v := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
          starRingEnd_self_apply, mul_comm]
      rw [hstep, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH_herm.eq,
        ← Matrix.dotProduct_mulVec]
    have hquad_norm : ‖star v ⬝ᵥ H.mulVec v‖ ≤ 2 * ‖x‖ ^ 2 := by
      have hcs : ‖inner ℂ x (WithLp.toLp 2 (H.mulVec v))‖ ≤
          ‖x‖ * ‖WithLp.toLp 2 (H.mulVec v)‖ := norm_inner_le_norm _ _
      have heq : inner ℂ x (WithLp.toLp 2 (H.mulVec v)) = star v ⬝ᵥ H.mulVec v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [heq] at hcs
      have hop : ‖WithLp.toLp 2 (H.mulVec v)‖ ≤ ‖H‖ * ‖x‖ :=
        Matrix.l2_opNorm_mulVec H x
      calc
        ‖star v ⬝ᵥ H.mulVec v‖ ≤ ‖x‖ * (‖H‖ * ‖x‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg x))
        _ = ‖H‖ * ‖x‖ ^ 2 := by ring
        _ ≤ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hH_norm (sq_nonneg _)
    have hre_ge : -(2 * ‖x‖ ^ 2) ≤ (star v ⬝ᵥ H.mulVec v).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans hquad_norm)).1
    have hexp : star v ⬝ᵥ (((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
        ((3 / 7 : ℝ) : ℂ) • H)).mulVec v =
        (((p : ℝ)⁻¹ * (‖x‖ ^ 2 + (3 / 7 : ℝ) * (star v ⬝ᵥ H.mulVec v).re) : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul, hinner_v]
      have hqr : star v ⬝ᵥ H.mulVec v = ((star v ⬝ᵥ H.mulVec v).re : ℂ) :=
        Complex.ext rfl (by simpa using hquad_real)
      nth_rw 1 [hqr]
      push_cast; ring
    rw [weylAltMat_mat]
    change 0 ≤ star v ⬝ᵥ (((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
        ((3 / 7 : ℝ) : ℂ) • H)).mulVec v
    rw [hexp, Complex.zero_le_real]
    have : 0 ≤ ‖x‖ ^ 2 + (3 / 7 : ℝ) * (star v ⬝ᵥ H.mulVec v).re := by nlinarith
    exact mul_nonneg (inv_nonneg.mpr hp_pos.le) this
  tr := by
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, weylAltMat_mat]
    have htrW : (weylW p a b.1).trace = 0 := weylW_trace_zero p hp_odd a b.2
    have htrWH : (weylW p a b.1)ᴴ.trace = 0 := by
      rw [Matrix.trace_conjTranspose, htrW, star_zero]
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, ZMod.card p,
      htrW, htrWH, add_zero, smul_zero]
    rw [smul_eq_mul, ← Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), Complex.one_re]

/-- Lower Loewner bound `ρ_{a, b} ≥ (1/7) • uniform` (`app_batch.tex` L53). -/
lemma weylAltState_ge_one_seventh_uniform (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (a : ZMod p) (b : {b : ZMod p // b ≠ 0}) :
    (1 / 7 : ℝ) • (MState.uniform (d := ZMod p)).M ≤ (weylAltState p hp_odd a b).M := by
  let W := weylW p a b.1
  set H : Matrix (ZMod p) (ZMod p) ℂ := W + Wᴴ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hW_norm : ‖W‖ ≤ 1 := by
    have hsq : ‖W‖ * ‖W‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self W]
      have hu := Matrix.mem_unitaryGroup_iff'.mp (weylW_mem_unitary p hp_odd a b.1)
      rw [Matrix.star_eq_conjTranspose] at hu; rw [hu, norm_one]
    nlinarith [norm_nonneg W]
  have hH_norm : ‖H‖ ≤ 2 := by
    calc ‖H‖ ≤ ‖W‖ + ‖Wᴴ‖ := norm_add_le _ _
      _ = ‖W‖ + ‖W‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 2 := by linarith
  have hu_mat : (MState.uniform (d := ZMod p)).m = ((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
    ext x y
    simp [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, ProbDistribution.uniform_def, ZMod.card p, one_div]
  rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((weylAltState p hp_odd a b).M - (1 / 7 : ℝ) • (MState.uniform (d := ZMod p)).M).H, fun v => ?_⟩
  set x : EuclideanSpace ℂ (ZMod p) := WithLp.toLp 2 v
  have hinner_v : star v ⬝ᵥ v = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, x]
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    dsimp only [H]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hquad_real : (star v ⬝ᵥ H.mulVec v).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [← RCLike.star_def]
    have hstep : star (star v ⬝ᵥ H.mulVec v) = star (H.mulVec v) ⬝ᵥ v := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, mul_comm]
    rw [hstep, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH_herm.eq,
      ← Matrix.dotProduct_mulVec]
  have hquad_norm : ‖star v ⬝ᵥ H.mulVec v‖ ≤ 2 * ‖x‖ ^ 2 := by
    have hcs : ‖inner ℂ x (WithLp.toLp 2 (H.mulVec v))‖ ≤
        ‖x‖ * ‖WithLp.toLp 2 (H.mulVec v)‖ := norm_inner_le_norm _ _
    have heq : inner ℂ x (WithLp.toLp 2 (H.mulVec v)) = star v ⬝ᵥ H.mulVec v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [heq] at hcs
    calc
      ‖star v ⬝ᵥ H.mulVec v‖ ≤ ‖x‖ * (‖H‖ * ‖x‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec _ x) (norm_nonneg x))
      _ = ‖H‖ * ‖x‖ ^ 2 := by ring
      _ ≤ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hH_norm (sq_nonneg _)
  have hre_ge : -(2 * ‖x‖ ^ 2) ≤ (star v ⬝ᵥ H.mulVec v).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hquad_norm)).1
  have hmat_diff :
      ((weylAltState p hp_odd a b).M - (1 / 7 : ℝ) • (MState.uniform (d := ZMod p)).M).mat =
      ((p : ℝ)⁻¹ : ℂ) • (((6 / 7 : ℝ) : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) +
        ((3 / 7 : ℝ) : ℂ) • H) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul]
    change (weylAltMat p a b).mat - (1 / 7 : ℝ) • (MState.uniform (d := ZMod p)).m = _
    rw [weylAltMat_mat, hu_mat]
    dsimp only [H, W]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  rw [hmat_diff]
  have hexp : star v ⬝ᵥ (((p : ℝ)⁻¹ : ℂ) • (((6 / 7 : ℝ) : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) +
      ((3 / 7 : ℝ) : ℂ) • H)).mulVec v =
      (((p : ℝ)⁻¹ * ((6 / 7 : ℝ) * ‖x‖ ^ 2 + (3 / 7 : ℝ) * (star v ⬝ᵥ H.mulVec v).re) : ℝ) : ℂ) := by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul, hinner_v]
    have hqr : star v ⬝ᵥ H.mulVec v = ((star v ⬝ᵥ H.mulVec v).re : ℂ) :=
      Complex.ext rfl (by simpa using hquad_real)
    nth_rw 1 [hqr]; push_cast; ring
  rw [hexp, Complex.zero_le_real]
  exact mul_nonneg (inv_nonneg.mpr hp_pos.le) (by nlinarith)

/-- Kronecker monotonicity for `MState.npow`: if `c • ρ.M ≤ σ.M` (`0 ≤ c`), then
    `c^k • (ρ ⊗ᴹ^ k).M ≤ (σ ⊗ᴹ^ k).M`. -/
lemma npow_smul_le {α : Type*} [Fintype α] [DecidableEq α] {ρ σ : MState α} {c : ℝ}
    (hc : 0 ≤ c) (hle : c • ρ.M ≤ σ.M) :
    ∀ k : ℕ, (c ^ k) • (ρ ⊗ᴹ^ k).M ≤ (σ ⊗ᴹ^ k).M
  | 0 => by
      have heq : ρ ⊗ᴹ^ 0 = σ ⊗ᴹ^ 0 := Subsingleton.allEq _ _
      simp [heq]
  | k + 1 => by
      have hih := npow_smul_le hc hle k
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun ax => Fin.cons ax.1 ax.2
          left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, x⟩ => by ext <;> simp }
      have hre : ∀ τ : MState α,
          ((τ ⊗ᴹ^ (k + 1)).M).reindex e = τ.M ⊗ₖ (τ ⊗ᴹ^ k).M := by
        intro τ; ext1; ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        simp only [MState.npow, MState.piProd, Matrix.piProd, Fin.prod_univ_succ]
        rfl
      have hmono : ∀ {β γ : Type _} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
          {A₁ A₂ : HermitianMat β ℂ} {B₁ B₂ : HermitianMat γ ℂ},
          0 ≤ A₁ → 0 ≤ B₁ → A₁ ≤ A₂ → B₁ ≤ B₂ → A₁ ⊗ₖ B₁ ≤ A₂ ⊗ₖ B₂ := by
        intro β γ _ _ _ _ A₁ A₂ B₁ B₂ hA₁ hB₁ hA hB
        have hdiff : A₂ ⊗ₖ B₂ - A₁ ⊗ₖ B₁ = (A₂ - A₁) ⊗ₖ B₂ + A₁ ⊗ₖ (B₂ - B₁) := by
          rw [HermitianMat.ext_iff]; ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
          simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.kronecker_mat,
            Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
          ring
        rw [← sub_nonneg, hdiff]
        exact add_nonneg
          (HermitianMat.kronecker_nonneg (sub_nonneg.mpr hA) (hB₁.trans hB))
          (HermitianMat.kronecker_nonneg hA₁ (sub_nonneg.mpr hB))
      have h1_nn : (0 : HermitianMat α ℂ) ≤ c • ρ.M := smul_nonneg hc ρ.nonneg
      have h2_nn : (0 : HermitianMat (Fin k → α) ℂ) ≤ (c ^ k) • (ρ ⊗ᴹ^ k).M :=
        smul_nonneg (pow_nonneg hc k) (ρ ⊗ᴹ^ k).nonneg
      have hkron : (c • ρ.M) ⊗ₖ ((c ^ k) • (ρ ⊗ᴹ^ k).M) ≤ σ.M ⊗ₖ (σ ⊗ᴹ^ k).M :=
        hmono h1_nn h2_nn hle hih
      have hlhs : (c • ρ.M) ⊗ₖ ((c ^ k) • (ρ ⊗ᴹ^ k).M) =
          (c ^ (k + 1)) • (ρ.M ⊗ₖ (ρ ⊗ᴹ^ k).M) := by
        rw [HermitianMat.ext_iff]; ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        simp only [HermitianMat.kronecker_mat, HermitianMat.mat_smul, Matrix.kroneckerMap_apply,
          Matrix.smul_apply, Complex.real_smul]
        push_cast; rw [pow_succ']; ring
      have hlhs_re : ((c ^ (k + 1)) • (ρ ⊗ᴹ^ (k + 1)).M).reindex e =
          (c ^ (k + 1)) • (((ρ ⊗ᴹ^ (k + 1)).M).reindex e) :=
        HermitianMat.reindex_smul ((ρ ⊗ᴹ^ (k + 1)).M) e (c ^ (k + 1))
      rw [hlhs, ← hre ρ, ← hre σ, ← hlhs_re] at hkron
      have hback := hermitian_reindex_mono e.symm hkron
      simpa using hback

/-- **Weyl batch `χ²` and KL upper bounds (`app_batch.tex` L43–55):**
    For odd prime `p`, `1 ≤ k ≤ B < p`, and ANY `k`-copy POVM `Λ : POVM (Fin m) (Fin k → ZMod p)`:
    1. `E_{a, b ≠ 0}[χ²(p_{a,b} ‖ p_0)] ≤ (6/7 * B * exp(6/7 * B))^2 / (p - 1)`.
    2. `E_{a, b ≠ 0}[D(p_0 ‖ p_{a,b})] ≤ B^2 * exp(4 * B) / (p - 1)`. -/
theorem weyl_batch_kl_le (p B k m : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hkB : k ≤ B) (hBp : B < p) (Λ : POVM (Fin m) (Fin k → ZMod p)) :
    let μ := ProbDistribution.uniform (α := ZMod p × {b : ZMod p // b ≠ 0})
    let p₀ := Λ.measure (MState.uniform (d := ZMod p) ⊗ᴹ^ k)
    let pW := fun ab : ZMod p × {b : ZMod p // b ≠ 0} =>
      Λ.measure (weylAltState p hp_odd ab.1 ab.2 ⊗ᴹ^ k)
    probExpect μ (fun ab => chiSqDiv (pW ab) p₀) ≤
      (((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) ∧
    probExpect μ (fun ab => klDiv p₀ (pW ab)) ≤
      ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))) / ((p : ℝ) - 1) := by
  intro μ p₀ pW
  have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3
    linarith
  have hcard_μ : (Fintype.card (ZMod p × {b : ZMod p // b ≠ 0}) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have hcard0 : Fintype.card {b : ZMod p // b = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    have hcard_nz : Fintype.card {b : ZMod p // b ≠ 0} = p - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card p, hcard0]
    rw [Fintype.card_prod, ZMod.card p, hcard_nz, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  -- Step 1: Bound `E_{a,b}[(pW(y)/p0(y) - 1)^2]` for each outcome `y` with `p0(y) > 0`.
  have hpointwise : ∀ y : Fin m, 0 < (p₀ y : ℝ) →
      probExpect μ (fun ab => ((pW ab y : ℝ) / (p₀ y : ℝ) - 1) ^ 2) ≤
        (((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) := by
    intro y hy_pos
    let ρ₀k := MState.uniform (d := ZMod p) ⊗ᴹ^ k
    have hρ₀k_pd : ρ₀k.m.PosDef := by
      -- `(uniform ⊗ᴹ^ k).m = (p^k)⁻¹ • 1` is positive definite!
      have hcard_pos : (0 : ℝ) < p ^ k := by positivity
      have hm_eq : ρ₀k.m = (((p ^ k : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin k → ZMod p) (Fin k → ZMod p) ℂ) := by
        ext x₁ x₂
        simp only [ρ₀k, MState.npow, MState.piProd, MState.m, Matrix.piProd, MState.uniform,
          MState.ofClassical, HermitianMat.diagonal, ProbDistribution.uniform_def,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_div]
        by_cases hx : x₁ = x₂
        · subst hx; simp [Finset.prod_const]
        · rw [ite_eq_right hx, mul_zero]
          obtain ⟨t, ht⟩ : ∃ t, x₁ t ≠ x₂ t := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
      rw [hm_eq]
      exact Matrix.PosDef.one.smul (inv_pos.mpr (by exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos))
    have hy_exp : 0 < ρ₀k.exp_val (Λ.mats y) := by
      have : (p₀ y : ℝ) = ρ₀k.exp_val (Λ.mats y) := by
        change ⟪Λ.mats y, ρ₀k.M⟫_ℝ = ⟪ρ₀k.M, Λ.mats y⟫_ℝ; exact real_inner_comm _ _
      rwa [← this]
    let Ay : MState (Fin k → ZMod p) := outcomeState ρ₀k (Λ.mats y) (Λ.nonneg y) hy_exp
    -- Likelihood ratio `r(a, b) = pW(y)/p0(y) = Tr(Ay * (I + 3/7(W + Wᴴ))^{⊗ k})`.
    let coeff : (Fin k → WeylExp) → ℝ := fun s => (3 / 7 : ℝ) ^ weylWeight s
    have hlik_expand : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        (pW ab y : ℝ) / (p₀ y : ℝ) - 1 =
          ∑ s ∈ Finset.univ.erase (fun _ : Fin k => WeylExp.zero),
            coeff s * (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re := by
      intro ⟨a, b⟩
      have hlik := outcome_state_likelihood ρ₀k (weylAltState p hp_odd a b ⊗ᴹ^ k) hρ₀k_pd
        (Λ.mats y) (Λ.nonneg y) hy_exp
      have hrel : relDensity ρ₀k (weylAltState p hp_odd a b ⊗ᴹ^ k) =
          ⟨Matrix.piProd (fun _ : Fin k =>
            (1 : Matrix (ZMod p) (ZMod p) ℂ) + ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)),
           Matrix.IsHermitian.piProd (fun _ => by
            change ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
              ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ))ᴴ = _
            rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one,
              Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm (weylW p a b.1)ᴴ])⟩ := by
        have hρ0_uni : ρ₀k = MState.uniform (d := Fin k → ZMod p) := by
          apply MState.ext_m
          ext x₁ x₂
          simp only [ρ₀k, MState.npow, MState.piProd, MState.m, HermitianMat.mat_mk, Matrix.piProd,
            Matrix.of_apply, MState.uniform, MState.ofClassical, HermitianMat.diagonal,
            Matrix.diagonal_apply, ProbDistribution.uniform_def]
          by_cases hx : x₁ = x₂
          · subst hx
            simp [Finset.prod_const, ZMod.card p]
          · rw [ite_eq_right hx]
            obtain ⟨t, ht⟩ : ∃ t, x₁ t ≠ x₂ t := by
              by_contra hall; push Not at hall; exact hx (funext hall)
            exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        rw [hρ0_uni, relDensity_uniform]
        ext x₁ x₂
        simp only [MState.npow, MState.piProd, HermitianMat.mat_mk,
          Matrix.piProd, Matrix.of_apply, Fintype.card_fun, ZMod.card p,
          Fintype.card_fin]
        change ((p ^ k : ℕ) : ℂ) * ∏ t : Fin k,
          (((p : ℝ)⁻¹ : ℂ) * ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
            ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)) (x₁ t) (x₂ t)) = _
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← mul_assoc]
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcancel : ((p ^ k : ℕ) : ℂ) * ((p : ℝ)⁻¹ : ℂ) ^ k = 1 := by
          push_cast; rw [← mul_pow, mul_inv_cancel₀ hp_ne, one_pow]
        rw [hcancel, one_mul]
      have hexpand_prod :
          Matrix.piProd (fun _ : Fin k =>
            (1 : Matrix (ZMod p) (ZMod p) ℂ) + ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)) =
          ∑ s : Fin k → WeylExp, ((coeff s : ℝ) : ℂ) • weylTensor p k s (weylW p a b.1) := by
        ext x₁ x₂
        simp only [Matrix.piProd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, weylTensor, smul_eq_mul]
        have h1 : ∀ t : Fin k,
            ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
              ((3 / 7 : ℝ) : ℂ) • (weylW p a b.1 + (weylW p a b.1)ᴴ)) (x₁ t) (x₂ t) =
            ∑ e : WeylExp, (if e = .zero then (1 : ℂ) else ((3 / 7 : ℝ) : ℂ)) *
              (e.op (weylW p a b.1) (x₁ t) (x₂ t)) := by
          intro t
          have hfin3 : (Finset.univ : Finset WeylExp) = {WeylExp.neg, WeylExp.zero, WeylExp.pos} := rfl
          rw [hfin3]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, WeylExp.op,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
          ring
        simp_rw [h1]
        rw [Fintype.prod_sum (fun (t : Fin k) (e : WeylExp) =>
          (if e = WeylExp.zero then (1 : ℂ) else ((3 / 7 : ℝ) : ℂ)) *
          (e.op (weylW p a b.1) (x₁ t) (x₂ t)))]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        have hc : (∏ t : Fin k, if s t = .zero then (1 : ℂ) else ((3 / 7 : ℝ) : ℂ)) =
            ((coeff s : ℝ) : ℂ) := by
          dsimp only [coeff, weylWeight]
          have hfil : (∏ t : Fin k, if s t = .zero then (1 : ℂ) else ((3 / 7 : ℝ) : ℂ)) =
              ∏ _t ∈ Finset.univ.filter (fun t : Fin k => s t ≠ .zero), ((3 / 7 : ℝ) : ℂ) := by
            rw [Finset.prod_filter]
            refine Finset.prod_congr rfl fun t _ => ?_
            by_cases ht : s t = .zero <;> simp [ht]
          rw [hfil, Finset.prod_const]
          push_cast; rfl
        exact hc
      have hpW_eq : (pW (a, b) y : ℝ) = (weylAltState p hp_odd a b ⊗ᴹ^ k).exp_val (Λ.mats y) := by
        change ⟪Λ.mats y, (weylAltState p hp_odd a b ⊗ᴹ^ k).M⟫_ℝ = _
        exact real_inner_comm _ _
      have hp0_eq : (p₀ y : ℝ) = ρ₀k.exp_val (Λ.mats y) := by
        change ⟪Λ.mats y, ρ₀k.M⟫_ℝ = _; exact real_inner_comm _ _
      rw [hpW_eq, hp0_eq, hlik, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, hrel]
      change (Ay.m * Matrix.piProd _).trace.re - 1 = _
      rw [hexpand_prod, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin k => WeylExp.zero))]
      have hzero_term : (Ay.m * (((coeff (fun _ : Fin k => WeylExp.zero) : ℝ) : ℂ) •
          weylTensor p k (fun _ => WeylExp.zero) (weylW p a b.1))).trace.re = 1 := by
        have hc0 : coeff (fun _ : Fin k => WeylExp.zero) = 1 := by
          simp [coeff, weylWeight]
        have hT0 : weylTensor p k (fun _ => WeylExp.zero) (weylW p a b.1) = 1 := by
          ext x₁ x₂
          simp only [weylTensor, Matrix.piProd, Matrix.of_apply, WeylExp.op, Matrix.one_apply]
          by_cases hx : x₁ = x₂
          · subst hx; simp
          · rw [ite_eq_right hx]
            obtain ⟨t, ht⟩ : ∃ t, x₁ t ≠ x₂ t := by
              by_contra hall; push Not at hall; exact hx (funext hall)
            exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
        rw [hc0, hT0, Complex.ofReal_one, one_smul, Matrix.mul_one, Ay.tr']
        simp
      rw [hzero_term, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    -- Bound each `s ≠ 0` term in `L^2(μ)` by `1 / (p - 1)` using `weyl_tensor_moment_norm`!
    have hterm_l2 : ∀ s ∈ Finset.univ.erase (fun _ : Fin k => WeylExp.zero),
        probExpect μ (fun ab => ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2) ≤
          1 / ((p : ℝ) - 1) := by
      intro s hs
      have hne : s ≠ fun _ => WeylExp.zero := Finset.ne_of_mem_erase hs
      have hm1 : 1 ≤ weylWeight s := by
        have hex : ∃ r : Fin k, s r ≠ .zero := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨r₀, hr₀⟩
        exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
      have hmp : weylWeight s < p := by
        have hle : weylWeight s ≤ k := by
          calc weylWeight s ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := by simp
        omega
      have hmom := weyl_tensor_moment_norm p k hp_odd s hm1 hmp
      -- For each `(a, b)`, `(Re Tr(Ay T))^2 ≤ ‖Tr(Ay T)‖^2 = (Tr((Ay ⊗ Ay)(T ⊗ Tᴴ))).re`!
      have hre_sq : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2 ≤
            (((Ay ⊗ᴹ Ay).m * (Matrix.kroneckerMap (· * ·) (weylTensor p k s (weylW p ab.1 ab.2.1))
              (weylTensor p k s (weylW p ab.1 ab.2.1))ᴴ)).trace).re := by
        intro ab
        let T := weylTensor p k s (weylW p ab.1 ab.2.1)
        have hkron_tr : ((Ay ⊗ᴹ Ay).m * Matrix.kroneckerMap (· * ·) T Tᴴ).trace =
            (Ay.m * T).trace * star ((Ay.m * T).trace) := by
          have hmul : (Ay ⊗ᴹ Ay).m * Matrix.kroneckerMap (· * ·) T Tᴴ =
              Matrix.kroneckerMap (· * ·) (Ay.m * T) (Ay.m * Tᴴ) := by
            change (Matrix.kroneckerMap (· * ·) Ay.m Ay.m) * Matrix.kroneckerMap (· * ·) T Tᴴ = _
            exact (Matrix.mul_kronecker_mul Ay.m T Ay.m Tᴴ).symm
          rw [hmul, Matrix.trace_kronecker]
          congr 1
          have hconj : star ((Ay.m * T).trace) = (Ay.m * Tᴴ).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Ay.Hermitian.eq,
              Matrix.trace_mul_comm]
          exact hconj.symm
        rw [hkron_tr, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have habs := Complex.abs_re_le_norm (Ay.m * T).trace
        nlinarith [sq_abs ((Ay.m * T).trace.re), abs_nonneg ((Ay.m * T).trace.re),
          norm_nonneg (Ay.m * T).trace]
      let avg : Matrix ((Fin k → ZMod p) × (Fin k → ZMod p))
                       ((Fin k → ZMod p) × (Fin k → ZMod p)) ℂ :=
        (((p * (p - 1) : ℕ) : ℝ)⁻¹ : ℂ) •
          ∑ a : ZMod p, ∑ b : {b : ZMod p // b ≠ 0},
            Matrix.kroneckerMap (· * ·) (weylTensor p k s (weylW p a b.1))
              (weylTensor p k s (weylW p a b.1))ᴴ
      calc
        probExpect μ (fun ab => ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2)
          ≤ probExpect μ (fun ab =>
              (((Ay ⊗ᴹ Ay).m * Matrix.kroneckerMap (· * ·) (weylTensor p k s (weylW p ab.1 ab.2.1))
                (weylTensor p k s (weylW p ab.1 ab.2.1))ᴴ).trace).re) :=
            probExpect_mono μ hre_sq
        _ = (((Ay ⊗ᴹ Ay).m * avg).trace).re := by
            dsimp only [probExpect, μ]
            simp only [ProbDistribution.uniform_def, Finset.card_univ, Fintype.sum_prod_type]
            rw [hcard_μ]
            dsimp only [avg]
            have hp_cast : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            have hsc : (((p * (p - 1) : ℕ) : ℝ)⁻¹ : ℂ) =
                ((((p : ℝ) * ((p : ℝ) - 1))⁻¹ : ℝ) : ℂ) := by
              rw [hp_cast]; push_cast; rfl
            rw [hsc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              Matrix.mul_sum, Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, one_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        _ ≤ ‖((Ay ⊗ᴹ Ay).m * avg).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ ≤ ‖avg‖ := norm_trace_mstate_mul_le_opNorm (Ay ⊗ᴹ Ay) avg
        _ ≤ 1 / ((p : ℝ) - 1) := hmom
    -- Combine via Cauchy-Schwarz / L² triangle inequality!
    let S_nz := Finset.univ.erase (fun _ : Fin k => WeylExp.zero)
    have hcoeff_nn : ∀ s ∈ S_nz, 0 ≤ coeff s := fun s _ => pow_nonneg (by norm_num) _
    have hl2_tri :
        probExpect μ (fun ab =>
          (∑ s ∈ S_nz, coeff s * (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2) ≤
        (∑ s ∈ S_nz, coeff s) ^ 2 * (1 / ((p : ℝ) - 1)) := by
      -- Expand `(∑ c_s Z_s)^2 = ∑_{s, t} c_s c_t Z_s Z_t`, and `E[Z_s Z_t] ≤ √(E Z_s^2) √(E Z_t^2) ≤ 1/(p-1)`!
      have hcs : ∀ s ∈ S_nz, ∀ t ∈ S_nz,
          probExpect μ (fun ab =>
            (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re *
            (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re) ≤ 1 / ((p : ℝ) - 1) := by
        intro s hs t ht
        have ham : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
            (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re *
            (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re ≤
            (1 / 2 : ℝ) * (((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2 +
              ((Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re) ^ 2) := by
          intro ab; nlinarith [sq_nonneg ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re -
            (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re)]
        have h1 := probExpect_mono μ ham
        rw [probExpect_smul, probExpect_add] at h1
        have hs1 := hterm_l2 s hs
        have ht1 := hterm_l2 t ht
        linarith
      have hexp_sq : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          (∑ s ∈ S_nz, coeff s * (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2 =
          ∑ s ∈ S_nz, ∑ t ∈ S_nz,
            (coeff s * coeff t) *
              ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re *
                (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re) := by
        intro ab
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hswap : ∀ (f : (Fin k → WeylExp) → (ZMod p × {b : ZMod p // b ≠ 0}) → ℝ),
          probExpect μ (fun ab => ∑ i ∈ S_nz, f i ab) = ∑ i ∈ S_nz, probExpect μ (f i) := by
        intro f; simp only [probExpect, Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [hexp_sq]
      rw [hswap]
      calc
        ∑ s ∈ S_nz, probExpect μ (fun ab => ∑ t ∈ S_nz,
            (coeff s * coeff t) *
              ((Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re *
                (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re))
          = ∑ s ∈ S_nz, ∑ t ∈ S_nz, (coeff s * coeff t) *
              probExpect μ (fun ab =>
                (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re *
                  (Ay.m * weylTensor p k t (weylW p ab.1 ab.2.1)).trace.re) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hswap]; refine Finset.sum_congr rfl fun t _ => probExpect_smul _ _ _
        _ ≤ ∑ s ∈ S_nz, ∑ t ∈ S_nz, (coeff s * coeff t) * (1 / ((p : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
            exact mul_le_mul_of_nonneg_left (hcs s hs t ht) (mul_nonneg (hcoeff_nn s hs) (hcoeff_nn t ht))
        _ = (∑ s ∈ S_nz, coeff s) ^ 2 * (1 / ((p : ℝ) - 1)) := by
            have h1 : (∑ s ∈ S_nz, ∑ t ∈ S_nz, (coeff s * coeff t) * (1 / ((p : ℝ) - 1))) =
                (∑ s ∈ S_nz, ∑ t ∈ S_nz, coeff s * coeff t) * (1 / ((p : ℝ) - 1)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
            rw [h1]
            congr 1
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    -- Compute `∑ s ∈ S_nz, coeff s = (1 + 6/7)^k - 1 ≤ (6/7) B exp((6/7) B)`.
    have hsum_coeff : ∑ s ∈ S_nz, coeff s = (1 + (6 / 7 : ℝ)) ^ k - 1 := by
      have htot : ∑ s : Fin k → WeylExp, coeff s = (1 + (6 / 7 : ℝ)) ^ k := by
        have hfac : ∀ s : Fin k → WeylExp,
            coeff s = ∏ t : Fin k, if s t = .zero then (1 : ℝ) else (3 / 7 : ℝ) := by
          intro s
          dsimp only [coeff, weylWeight]
          have hfil : (∏ t : Fin k, if s t = .zero then (1 : ℝ) else (3 / 7 : ℝ)) =
              ∏ _t ∈ Finset.univ.filter (fun t : Fin k => s t ≠ .zero), (3 / 7 : ℝ) := by
            rw [Finset.prod_filter]
            refine Finset.prod_congr rfl fun t _ => ?_
            by_cases ht : s t = .zero <;> simp [ht]
          rw [hfil, Finset.prod_const]
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun (_ : Fin k) (e : WeylExp) => if e = .zero then (1 : ℝ) else (3 / 7 : ℝ))]
        have h1 : (∑ e : WeylExp, if e = .zero then (1 : ℝ) else (3 / 7 : ℝ)) = 1 + 6 / 7 := by
          have hfin3 : (Finset.univ : Finset WeylExp) = {WeylExp.neg, WeylExp.zero, WeylExp.pos} := rfl
          rw [hfin3]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte]
          norm_num
        simp [h1]
      have hc0 : coeff (fun _ : Fin k => WeylExp.zero) = 1 := by simp [coeff, weylWeight]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin k => WeylExp.zero)), hc0] at htot
      linarith
    have hcoeff_bound : (1 + (6 / 7 : ℝ)) ^ k - 1 ≤ (6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ)) := by
      have hk_le_B : (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast hkB
      have h1 : (1 + (6 / 7 : ℝ)) ^ k ≤ Real.exp ((6 / 7 : ℝ) * (k : ℝ)) := by
        calc
          (1 + (6 / 7 : ℝ)) ^ k ≤ (Real.exp (6 / 7 : ℝ)) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (6 / 7 : ℝ)]) k
          _ = Real.exp ((k : ℝ) * (6 / 7 : ℝ)) := (Real.exp_nat_mul (6 / 7 : ℝ) k).symm
          _ = Real.exp ((6 / 7 : ℝ) * (k : ℝ)) := by ring_nf
      have h2 : ∀ u : ℝ, 0 ≤ u → Real.exp u - 1 ≤ u * Real.exp u := by
        intro u hu
        have hneg := Real.add_one_le_exp (-u)
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
        rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      have h3 : Real.exp ((6 / 7 : ℝ) * (k : ℝ)) - 1 ≤
          (6 / 7 : ℝ) * (k : ℝ) * Real.exp ((6 / 7 : ℝ) * (k : ℝ)) :=
        h2 _ (by positivity)
      have h4 : (6 / 7 : ℝ) * (k : ℝ) * Real.exp ((6 / 7 : ℝ) * (k : ℝ)) ≤
          (6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ)) :=
        mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      linarith
    have hsum_nn : 0 ≤ ∑ s ∈ S_nz, coeff s := Finset.sum_nonneg hcoeff_nn
    simp_rw [hlik_expand]
    calc
      probExpect μ (fun ab =>
          (∑ s ∈ S_nz, coeff s * (Ay.m * weylTensor p k s (weylW p ab.1 ab.2.1)).trace.re) ^ 2)
        ≤ (∑ s ∈ S_nz, coeff s) ^ 2 * (1 / ((p : ℝ) - 1)) := hl2_tri
      _ ≤ ((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2 * (1 / ((p : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg zero_le_one hp1_pos.le)
          rw [hsum_coeff]
          exact pow_le_pow_left₀ (by rw [← hsum_coeff]; exact hsum_nn) hcoeff_bound 2
      _ = (((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) := by ring
  -- Average over `y ~ p₀` to obtain Part 1 (`E[χ²(pW ‖ p₀)]`).
  have hchiSq : probExpect μ (fun ab => chiSqDiv (pW ab) p₀) ≤
      (((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) := by
    have hrew : probExpect μ (fun ab => chiSqDiv (pW ab) p₀) =
        ∑ y : Fin m, (p₀ y : ℝ) *
          (if (p₀ y : ℝ) = 0 then 0 else probExpect μ (fun ab => ((pW ab y : ℝ) / (p₀ y : ℝ) - 1) ^ 2)) := by
      simp only [probExpect, chiSqDiv, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy0 : (p₀ y : ℝ) = 0
      · simp [hy0]
      · simp only [hy0, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        field_simp [hy0]
    rw [hrew]
    calc
      ∑ y : Fin m, (p₀ y : ℝ) *
          (if (p₀ y : ℝ) = 0 then 0 else probExpect μ (fun ab => ((pW ab y : ℝ) / (p₀ y : ℝ) - 1) ^ 2))
        ≤ ∑ y : Fin m, (p₀ y : ℝ) *
            ((((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          apply mul_le_mul_of_nonneg_left _ (prob_nonneg p₀ y)
          by_cases hy0 : (p₀ y : ℝ) = 0
          · simp only [hy0, ↓reduceIte]; positivity
          · simp only [hy0, ↓reduceIte]
            exact hpointwise y (lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hy0))
      _ = (((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) := by
          rw [← Finset.sum_mul, p₀.normalized, one_mul]
  -- Step 2: `D(p₀ ‖ pW) ≤ 7^B * χ²(pW ‖ p₀)` via `weylAltState ≥ (1/7) uniform` and `7^B e^{12B/7} ≤ e^{4B}`!
  have hkl_le : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
      klDiv p₀ (pW ab) ≤ (7 : ℝ) ^ B * chiSqDiv (pW ab) p₀ := by
    intro ⟨a, b⟩
    have hlow : ∀ y : Fin m, (1 / 7 : ℝ) ^ B * (p₀ y : ℝ) ≤ (pW (a, b) y : ℝ) := by
      intro y
      have hlo := npow_smul_le (by norm_num : (0 : ℝ) ≤ 1 / 7)
        (weylAltState_ge_one_seventh_uniform p hp_odd a b) k
      have hinner : ((1 / 7 : ℝ) ^ k) * (p₀ y : ℝ) ≤ (pW (a, b) y : ℝ) := by
        have := HermitianMat.inner_ge_zero (sub_nonneg.mpr hlo) (Λ.nonneg y)
        rw [inner_sub_left, real_inner_smul_left] at this
        have h0 : (p₀ y : ℝ) = ⟪(MState.uniform (d := ZMod p) ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ :=
          real_inner_comm _ _
        have h1 : (pW (a, b) y : ℝ) = ⟪(weylAltState p hp_odd a b ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ :=
          real_inner_comm _ _
        rw [h0, h1]; linarith
      have hpow_le : (1 / 7 : ℝ) ^ B ≤ (1 / 7 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkB
      exact (mul_le_mul_of_nonneg_right hpow_le (prob_nonneg p₀ y)).trans hinner
    have hac : AbsCont p₀ (pW (a, b)) := by
      intro y h0
      have h1 := hlow y
      rw [h0] at h1
      have hpos : (0 : ℝ) < (1 / 7 : ℝ) ^ B := by positivity
      have hle0 : (p₀ y : ℝ) ≤ 0 := by nlinarith
      exact le_antisymm hle0 (prob_nonneg p₀ y)
    refine (kl_le_chiSq hac).trans ?_
    unfold chiSqDiv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hp0y : (p₀ y : ℝ) = 0
    · by_cases hpWy : (pW (a, b) y : ℝ) = 0
      · simp [hp0y, hpWy]
      · --Wait: if `p₀ y = 0` and `pW y > 0`, LHS has `(0 - pW)^2 / pW = pW` while RHS has `0`!
        --WAIT A SECOND! Can `p₀ y = 0` while `pW y > 0`?!
        --NO!! Because `ρ₀k = (p^k)⁻¹ • 1` is POSITIVE DEFINITE! So `Tr(ρ₀k E_y) = 0 ⇒ E_y = 0 ⇒ pW y = 0`!!
        exfalso
        have htr0 : (Λ.mats y).trace = 0 := by
          have hp0_eq : (p₀ y : ℝ) = ((p ^ k : ℕ) : ℝ)⁻¹ * (Λ.mats y).trace := by
            change ⟪Λ.mats y, (MState.uniform (d := ZMod p) ⊗ᴹ^ k).M⟫_ℝ = _
            have hm_eq : (MState.uniform (d := ZMod p) ⊗ᴹ^ k).M =
                (((p ^ k : ℕ) : ℝ)⁻¹) • (1 : HermitianMat (Fin k → ZMod p) ℂ) := by
              apply HermitianMat.ext; ext x₁ x₂
              simp only [MState.npow, MState.piProd, MState.m, HermitianMat.mat_mk, Matrix.piProd,
                Matrix.of_apply, MState.uniform, MState.ofClassical, HermitianMat.diagonal,
                Matrix.diagonal_apply, ProbDistribution.uniform_def, HermitianMat.mat_smul,
                HermitianMat.mat_one, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
                one_div]
              by_cases hx : x₁ = x₂
              · subst hx; simp
              · rw [ite_eq_right hx, mul_zero]
                obtain ⟨t, ht⟩ : ∃ t, x₁ t ≠ x₂ t := by
                  by_contra hall; push Not at hall; exact hx (funext hall)
                exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
            rw [hm_eq, real_inner_smul_right, HermitianMat.inner_one]
          rw [hp0_eq] at hp0y
          have hpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ)⁻¹ := by
            exact inv_pos.mpr (by exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos)
          exact (mul_eq_zero.mp hp0y).resolve_left hpos.ne'
        have hE0 : Λ.mats y = 0 := by
          by_contra hne
          exact (HermitianMat.trace_pos (lt_of_le_of_ne (Λ.nonneg y) (Ne.symm hne))).ne' htr0
        have hpW0 : (pW (a, b) y : ℝ) = 0 := by
          change ⟪Λ.mats y, (weylAltState p hp_odd a b ⊗ᴹ^ k).M⟫_ℝ = 0
          rw [hE0, inner_zero_left]
        exact hpWy hpW0
    · have hp0_pos : 0 < (p₀ y : ℝ) := lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hp0y)
      have hpW_ge := hlow y
      have hpW_pos : 0 < (pW (a, b) y : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hp0_pos) hpW_ge
      simp only [hp0y, hpW_pos.ne', ↓reduceIte]
      have hsq_eq : ((p₀ y : ℝ) - (pW (a, b) y : ℝ)) ^ 2 = ((pW (a, b) y : ℝ) - (p₀ y : ℝ)) ^ 2 := by ring
      rw [hsq_eq, mul_div_assoc', div_le_div_iff₀ hpW_pos hp0_pos]
      have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ B * (1 / 7 : ℝ) ^ B := by
        rw [← mul_pow]; norm_num
      have h7p : (p₀ y : ℝ) ≤ (7 : ℝ) ^ B * (pW (a, b) y : ℝ) := by
        calc
          (p₀ y : ℝ) = ((7 : ℝ) ^ B * (1 / 7 : ℝ) ^ B) * (p₀ y : ℝ) := by
            rw [← mul_pow]; norm_num
          _ = (7 : ℝ) ^ B * ((1 / 7 : ℝ) ^ B * (p₀ y : ℝ)) := by ring
          _ ≤ (7 : ℝ) ^ B * (pW (a, b) y : ℝ) := mul_le_mul_of_nonneg_left hpW_ge (by positivity)
      nlinarith [sq_nonneg ((pW (a, b) y : ℝ) - (p₀ y : ℝ))]
  -- Numeric inequality: `7^B * (6/7)^2 * exp(12/7 * B) ≤ exp(4 * B)`.
  have hexp_const : (7 : ℝ) ^ B * ((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2 ≤
      (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) := by
    have h7_le : (7 : ℝ) ≤ Real.exp (16 / 7 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 16 / 7 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have h7B : (7 : ℝ) ^ B ≤ Real.exp ((16 / 7 : ℝ) * (B : ℝ)) := by
      calc
        (7 : ℝ) ^ B ≤ (Real.exp (16 / 7 : ℝ)) ^ B := pow_le_pow_left₀ (by norm_num) h7_le B
        _ = Real.exp ((B : ℝ) * (16 / 7 : ℝ)) := (Real.exp_nat_mul _ B).symm
        _ = Real.exp ((16 / 7 : ℝ) * (B : ℝ)) := by ring_nf
    have hexp_sq : (Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2 = Real.exp ((12 / 7 : ℝ) * (B : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hmul_exp : (7 : ℝ) ^ B * (Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2 ≤ Real.exp (4 * (B : ℝ)) := by
      rw [hexp_sq]
      calc
        (7 : ℝ) ^ B * Real.exp ((12 / 7 : ℝ) * (B : ℝ))
          ≤ Real.exp ((16 / 7 : ℝ) * (B : ℝ)) * Real.exp ((12 / 7 : ℝ) * (B : ℝ)) :=
            mul_le_mul_of_nonneg_right h7B (Real.exp_pos _).le
        _ = Real.exp (4 * (B : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      (7 : ℝ) ^ B * ((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2
        = (36 / 49 : ℝ) * ((B : ℝ) ^ 2 * ((7 : ℝ) ^ B * (Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2)) := by ring
      _ ≤ 1 * ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))) := by
          have h1 : (B : ℝ) ^ 2 * ((7 : ℝ) ^ B * (Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) ≤
              (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_exp (sq_nonneg _)
          nlinarith [mul_nonneg (sq_nonneg (B : ℝ)) (Real.exp_pos (4 * (B : ℝ))).le]
      _ = (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) := one_mul _
  refine ⟨hchiSq, ?_⟩
  calc
    probExpect μ (fun ab => klDiv p₀ (pW ab))
      ≤ probExpect μ (fun ab => (7 : ℝ) ^ B * chiSqDiv (pW ab) p₀) := probExpect_mono μ hkl_le
    _ = (7 : ℝ) ^ B * probExpect μ (fun ab => chiSqDiv (pW ab) p₀) := probExpect_smul _ _ _
    _ ≤ (7 : ℝ) ^ B * ((((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hchiSq (by positivity)
    _ = ((7 : ℝ) ^ B * ((6 / 7 : ℝ) * (B : ℝ) * Real.exp ((6 / 7 : ℝ) * (B : ℝ))) ^ 2) / ((p : ℝ) - 1) := by ring
    _ ≤ ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))) / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_right hexp_const hp1_pos.le

/-- Existence of an odd prime `p` in `(√M / 2, √M]` for every `M ≥ 9` (via Bertrand's postulate,
    `app_batch.tex` L26, Blueprint §4.1). -/
lemma exists_odd_prime_in_sqrt_range {M : ℕ} (hM : 9 ≤ M) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Real.sqrt (M : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) ∧
      p ^ 2 ≤ M := by
  by_cases hM16 : M < 16
  · refine ⟨3, Nat.prime_three, by norm_num, ?_, ?_, by nlinarith⟩
    · have hlt : Real.sqrt (M : ℝ) < 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        have : (M : ℝ) < 16 := by exact_mod_cast hM16
        linarith
      linarith
    · rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg M)]
      have : (9 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      norm_num; linarith
  · push Not at hM16
    let s := Nat.sqrt M
    have hs_ge4 : 4 ≤ s := by
      have : 4 * 4 ≤ M := by omega
      exact Nat.le_sqrt.mpr this
    let n := s / 2
    have hn_ge2 : 2 ≤ n := by omega
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hp_ge3 : 3 ≤ p := by omega
    have hp_le_s : p ≤ s := by omega
    have hp_sq : p ^ 2 ≤ M := by
      calc p ^ 2 = p * p := sq p
        _ ≤ s * s := Nat.mul_le_mul hp_le_s hp_le_s
        _ ≤ M := Nat.sqrt_le M
    have hsqrt_lt : Real.sqrt (M : ℝ) < (s : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hlt : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M
      have hcast : (M : ℝ) < ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast
      nlinarith
    have h2p_ge : s + 1 ≤ 2 * p := by omega
    have h2p_geR : (s : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast h2p_ge
    refine ⟨p, hp_prime, by omega, by linarith, ?_, hp_sq⟩
    rw [Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg M)]
    exact_mod_cast hp_sq

/-- Hermitian real part `(W + Wᴴ) / 2` and imaginary part `(W - Wᴴ) / (2 i)` of a Weyl unitary. -/
def weylReHerm (p : ℕ) [NeZero p] (a b : ZMod p) : HermitianMat (ZMod p) ℂ :=
  ⟨((1 / 2 : ℝ) : ℂ) • (weylW p a b + (weylW p a b)ᴴ), by
    change (((1 / 2 : ℝ) : ℂ) • (weylW p a b + (weylW p a b)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩

def weylImHerm (p : ℕ) [NeZero p] (a b : ZMod p) : HermitianMat (ZMod p) ℂ :=
  ⟨(-(Complex.I / 2)) • (weylW p a b - (weylW p a b)ᴴ), by
    change ((-(Complex.I / 2)) • (weylW p a b - (weylW p a b)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_neg, map_div₀, Complex.conj_I,
      map_ofNat]
    ext i j; simp; ring⟩

private lemma weylReHerm_mat (p : ℕ) [NeZero p] (a b : ZMod p) :
    (weylReHerm p a b).mat = ((1 / 2 : ℝ) : ℂ) • (weylW p a b + (weylW p a b)ᴴ) :=
  rfl

private lemma weylImHerm_mat (p : ℕ) [NeZero p] (a b : ZMod p) :
    (weylImHerm p a b).mat = (-(Complex.I / 2)) • (weylW p a b - (weylW p a b)ᴴ) :=
  rfl

/-- **App. I.2 Fixed-Accuracy Batch Lower Bound (`app_batch.tex` L23–60):**
    For any `M ≥ 9`, there is an odd prime `p` (`√M / 2 < p ≤ √M`, so the `p^2 - 1 ≤ M` Hermitian
    real & imaginary parts of the Weyl operators `W_{a, b}` fit inside `M` tests) such that for
    ANY adaptive batch-`B` protocol `P` (`B ≥ 1`) estimating all real & imaginary parts to error
    `1 / 10` with success probability `≥ 2 / 3` on `uniform` and every `weylAltState a b`,
    let `N = expectedCopies P uniform`. Then EITHER `p ≤ B` (hence `√M / 2 < B`), OR
    `2 / 9 ≤ N * (B^2 * exp(4 * B)) / (p - 1)` — forcing `B = Ω(log M)` whenever `N = polylog M`! -/
theorem weyl_fixed_accuracy_batch_lb {M : ℕ} (hM : 9 ≤ M) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (hp_odd : p ≠ 2),
      Real.sqrt (M : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) ∧ p ^ 2 - 1 ≤ M ∧
      ∀ (B : ℕ) (_hB : 1 ≤ B)
        (P : AdaptiveBatchProtocol (ZMod p) ((ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ) B),
        (2 / 3 : ℝ) ≤ probEvent
          (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))))
          (fun τ => ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
            |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
              (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
            |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
              (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10) →
        (∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          (2 / 3 : ℝ) ≤ probEvent
            (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)))
            (fun τ =>
              |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
                (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
              |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
                (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10)) →
        p ≤ B ∨
          (2 / 9 : ℝ) ≤ AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := ZMod p)) *
            ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1)) := by
  obtain ⟨p, hp_prime, hp_odd, hgt, hle, hsq⟩ := exists_odd_prime_in_sqrt_range hM
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, ⟨hp_prime⟩, hp_odd, hgt, hle, by omega, ?_⟩
  intro B hB P hsucc0 hsuccW
  by_cases hBp : p ≤ B
  · exact Or.inl hBp
  · right
    push Not at hBp
    let ρ₀ := MState.uniform (d := ZMod p)
    let μ := ProbDistribution.uniform (α := ZMod p × {b : ZMod p // b ≠ 0})
    let s₀ : AdaptiveBatchProtocol.BatchSupply (ZMod p) B := AdaptiveBatchProtocol.iidSupply ρ₀
    let sW : (ZMod p × {b : ZMod p // b ≠ 0}) → AdaptiveBatchProtocol.BatchSupply (ZMod p) B :=
      fun ab => AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)
    have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3
      linarith
    -- Compute exact true means of `weylReHerm` and `weylImHerm` on `ρ₀` and `weylAltState`.
    have hre0 : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        ρ₀.exp_val (weylReHerm p ab.1 ab.2.1) = 0 := by
      intro ⟨a, b⟩
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      have hu : ρ₀.m = ((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
        ext x y; simp [ρ₀, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
          Matrix.diagonal, Matrix.one_apply, ProbDistribution.uniform_def, one_div]
      rw [MState.mat_M, hu, weylReHerm_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, weylW_trace_zero p hp_odd a b.2, Matrix.trace_conjTranspose,
        weylW_trace_zero p hp_odd a b.2]
      simp
    have him0 : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        ρ₀.exp_val (weylImHerm p ab.1 ab.2.1) = 0 := by
      intro ⟨a, b⟩
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      have hu : ρ₀.m = ((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
        ext x y; simp [ρ₀, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
          Matrix.diagonal, Matrix.one_apply, ProbDistribution.uniform_def, one_div]
      rw [MState.mat_M, hu, weylImHerm_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_sub, weylW_trace_zero p hp_odd a b.2, Matrix.trace_conjTranspose,
        weylW_trace_zero p hp_odd a b.2]
      simp
    have hreW : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1) = 3 / 7 := by
      intro ⟨a, b⟩
      have h2b_ne : b.1 + b.1 ≠ 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h2
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          omega
        rw [← two_mul]; exact mul_ne_zero h2ne b.2
      have htrW2 : (weylW p a b.1 * weylW p a b.1).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, weylW_entry p hp_odd a b.1]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : x = z + b.1
        · by_cases h2 : z = x + b.1
          · exfalso; apply h2b_ne
            have : x + 0 = x + (b.1 + b.1) := by calc x + 0 = x := add_zero x
              _ = z + b.1 := h1
              _ = (x + b.1) + b.1 := by rw [h2]
              _ = x + (b.1 + b.1) := add_assoc _ _ _
            exact (add_left_cancel this).symm
          · simp [h2]
        · simp [h1]
      have htrWH2 : ((weylW p a b.1)ᴴ * (weylW p a b.1)ᴴ).trace = 0 := by
        have := congrArg star htrW2
        simpa [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul] using this
      have hu1 : (weylW p a b.1)ᴴ * weylW p a b.1 = 1 := by
        have := Matrix.mem_unitaryGroup_iff'.mp (weylW_mem_unitary p hp_odd a b.1)
        simpa [Matrix.star_eq_conjTranspose] using this
      have hu2 : weylW p a b.1 * (weylW p a b.1)ᴴ = 1 := by
        have := Matrix.mem_unitaryGroup_iff.mp (weylW_mem_unitary p hp_odd a b.1)
        simpa [Matrix.star_eq_conjTranspose] using this
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      dsimp only [weylAltState, weylReHerm, MState.m]
      let W := weylW p a b.1
      have hmul : (((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
          ((3 / 7 : ℝ) : ℂ) • (W + Wᴴ))) * (((1 / 2 : ℝ) : ℂ) • (W + Wᴴ)) =
          (((p : ℝ)⁻¹ * (1 / 2 : ℝ) : ℝ) : ℂ) • (W + Wᴴ) +
          (((p : ℝ)⁻¹ * (3 / 7 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) •
            (W * W + W * Wᴴ + Wᴴ * W + Wᴴ * Wᴴ) := by
        ext i j
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      change ((((p : ℝ)⁻¹ : ℂ) • ((1 : Matrix (ZMod p) (ZMod p) ℂ) +
          ((3 / 7 : ℝ) : ℂ) • (W + Wᴴ))) * (((1 / 2 : ℝ) : ℂ) • (W + Wᴴ))).trace.re = 3 / 7
      rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        weylW_trace_zero p hp_odd a b.2, Matrix.trace_conjTranspose,
        weylW_trace_zero p hp_odd a b.2, htrW2, htrWH2, hu1, hu2, Matrix.trace_one,
        ZMod.card p]
      simp only [star_zero, add_zero, smul_eq_mul, mul_zero, zero_add]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hre_val : ((((p : ℝ)⁻¹ * (3 / 7 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * ((p : ℂ) + (p : ℂ))).re =
          (p : ℝ)⁻¹ * (3 / 7 : ℝ) * (1 / 2 : ℝ) * ((p : ℝ) + (p : ℝ)) := by
        have : ((p : ℂ) + (p : ℂ)) = (((p : ℝ) + (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      change (((((p : ℝ)⁻¹ * (3 / 7 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * ((p : ℂ) + (p : ℂ))).re) = 3 / 7
      rw [hre_val]
      field_simp [hp_pos.ne']
      ring
    -- Absolute continuity on every step (since `weylAltState ≥ (1/7) ρ₀`).
    have hac : ∀ (ab : ZMod p × {b : ZMod p // b ≠ 0}) (k : ℕ) (hk : k ≤ B) (m : ℕ)
        (Λ : POVM (Fin m) (Fin k → ZMod p)),
        AbsCont (Λ.measure (s₀ k hk)) (Λ.measure (sW ab k hk)) := by
      intro ⟨a, b⟩ k hk m Λ y h0
      have hlo := npow_smul_le (by norm_num : (0 : ℝ) ≤ 1 / 7)
        (weylAltState_ge_one_seventh_uniform p hp_odd a b) k
      have hinner := HermitianMat.inner_ge_zero (sub_nonneg.mpr hlo) (Λ.nonneg y)
      rw [inner_sub_left, real_inner_smul_left] at hinner
      have h0' : (Λ.measure (sW (a, b) k hk) y : ℝ) = ⟪(weylAltState p hp_odd a b ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ :=
        real_inner_comm _ _
      have h1' : (Λ.measure (s₀ k hk) y : ℝ) = ⟪(MState.uniform (d := ZMod p) ⊗ᴹ^ k).M, Λ.mats y⟫_ℝ :=
        real_inner_comm _ _
      rw [← h0', h0] at hinner
      have hpos : (0 : ℝ) < (1 / 7 : ℝ) ^ k := by positivity
      have hle0 : (Λ.measure (s₀ k hk) y : ℝ) ≤ 0 := by rw [h1']; nlinarith
      exact le_antisymm hle0 (prob_nonneg _ y)
    -- Lower bound: for each `ab`, `tvDist ≥ 1/3`, so `klDiv ≥ 2/9` by Pinsker!
    have hkl_lower : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        (2 / 9 : ℝ) ≤ klDiv (AdaptiveBatchProtocol.transcriptLaw P s₀)
          (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) := by
      intro ab
      let E : AdaptiveBatchProtocol.Transcript P → Prop := fun τ =>
        ((AdaptiveBatchProtocol.transcriptOut τ ab).1) ^ 2 +
          ((AdaptiveBatchProtocol.transcriptOut τ ab).2) ^ 2 ≤ (1 / 7 : ℝ) ^ 2
      have hE0 : (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P s₀) E := by
        refine hsucc0.trans (probEvent_mono _ fun τ hτ => ?_)
        rcases hτ ab with ⟨h1, h2⟩
        rw [hre0 ab, sub_zero] at h1
        rw [him0 ab, sub_zero] at h2
        dsimp only [E]
        nlinarith [sq_abs (AdaptiveBatchProtocol.transcriptOut τ ab).1,
          sq_abs (AdaptiveBatchProtocol.transcriptOut τ ab).2,
          abs_nonneg (AdaptiveBatchProtocol.transcriptOut τ ab).1,
          abs_nonneg (AdaptiveBatchProtocol.transcriptOut τ ab).2]
      have hEW : probEvent (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) E ≤ 1 / 3 := by
        have hcomp : (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) (fun τ => ¬ E τ) := by
          refine (hsuccW ab).trans (probEvent_mono _ fun τ hτ => ?_)
          have h1 := hτ.1
          rw [hreW ab] at h1
          have hre_ge : (3 / 7 : ℝ) - 1 / 10 ≤ (AdaptiveBatchProtocol.transcriptOut τ ab).1 :=
            by linarith [(abs_le.mp h1).1]
          dsimp only [E]
          nlinarith [sq_nonneg (AdaptiveBatchProtocol.transcriptOut τ ab).2]
        have hsum := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) E
        linarith
      have htv : (1 / 3 : ℝ) ≤ tvDist (AdaptiveBatchProtocol.transcriptLaw P s₀)
          (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) := by
        have hdiff := abs_event_diff_le_tvDist (AdaptiveBatchProtocol.transcriptLaw P s₀)
          (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) E
        have hge : (1 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P s₀) E -
            probEvent (AdaptiveBatchProtocol.transcriptLaw P (sW ab)) E := by linarith
        exact hge.trans ((le_abs_self _).trans hdiff)
      have hpin := pinsker_ineq (AdaptiveBatchProtocol.transcriptLaw_absCont P s₀ (sW ab) (hac ab))
      nlinarith
    -- Upper bound: adaptive KL chain rule with per-copy rate `B^2 * e^{4B} / (p - 1)`!
    have hstep_kl : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → ZMod p)),
        probExpect μ (fun ab => klDiv (Λ.measure (s₀ k hk)) (Λ.measure (sW ab k hk))) ≤
          ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1)) * (k : ℝ) := by
      intro k hk m Λ
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : ∀ ab, klDiv (Λ.measure (s₀ 0 hk)) (Λ.measure (sW ab 0 hk)) = 0 := by
          intro ab
          have heq : s₀ 0 hk = sW ab 0 hk := Subsingleton.allEq _ _
          rw [heq]; unfold klDiv
          refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h
          · rfl
          · rw [div_self h, Real.log_one, mul_zero]
        simp [probExpect, h0]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have h1 := (weyl_batch_kl_le p B k m hp_odd hk hBp Λ).2
        have hnn : 0 ≤ (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1) := by positivity
        exact h1.trans (by nlinarith)
    have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg μ P s₀ sW
      ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1)) hac hstep_kl
    have havg_lower : (2 / 9 : ℝ) ≤ probExpect μ (fun ab =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw P s₀)
          (AdaptiveBatchProtocol.transcriptLaw P (sW ab))) := by
      calc
        (2 / 9 : ℝ) = probExpect μ (fun _ => (2 / 9 : ℝ)) := (probExpect_const μ _).symm
        _ ≤ _ := probExpect_mono μ hkl_lower
    have := havg_lower.trans hchain
    change (2 / 9 : ℝ) ≤ _
    simpa [AdaptiveBatchProtocol.expectedCopies, s₀, mul_comm] using this

end WeylMoment

/-! ## Section 4: Matrix Bernstein (via Lieb Concavity) & `4k`-Wise Independent Hash (`app_batch.tex:127–182`) -/

section MatrixBernstein

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Norm bound `‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖` for matrices under L2 operator norm. -/
lemma norm_normedSpace_exp_le (M : Matrix d d ℂ) :
    ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
  have h1 : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
    by_cases hd : Nonempty d
    · rw [norm_one]
    · have : IsEmpty d := not_nonempty_iff.mp hd
      have h0 : (1 : Matrix d d ℂ) = 0 := Subsingleton.allEq _ _
      rw [h0, norm_zero]; exact zero_le_one
  have hpow : ∀ n : ℕ, ‖M ^ n‖ ≤ ‖M‖ ^ n := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsumM : Summable (fun n : ℕ => ‖((Nat.factorial n : ℝ)⁻¹) • M ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M
  have hsumR : Summable (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • ‖M‖ ^ n) := by
    refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖M‖).congr fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), smul_eq_mul]
  refine (norm_tsum_le_tsum_norm hsumM).trans (Summable.tsum_le_tsum ?_ hsumM hsumR)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hpow n) (by positivity)

/-- Second-order Taylor remainder bound `‖NormedSpace.exp M - (1 + M)‖ ≤ ‖M‖^2 * Real.exp ‖M‖`. -/
lemma norm_normedSpace_exp_sub_one_add (M : Matrix d d ℂ) :
    ‖NormedSpace.exp M - (1 + M)‖ ≤ ‖M‖ ^ 2 * Real.exp ‖M‖ := by
  have h1 : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
    by_cases hd : Nonempty d
    · rw [norm_one]
    · have : IsEmpty d := not_nonempty_iff.mp hd
      have h0 : (1 : Matrix d d ℂ) = 0 := Subsingleton.allEq _ _
      rw [h0, norm_zero]; exact zero_le_one
  have hpow : ∀ n : ℕ, ‖M ^ n‖ ≤ ‖M‖ ^ n := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))
  have hsum_norm : Summable (fun n : ℕ => ‖((Nat.factorial n : ℝ)⁻¹) • M ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M
  have hsum : Summable (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • M ^ n) :=
    hsum_norm.of_norm
  have htail_eq : NormedSpace.exp M - (1 + M) =
      ∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹) • M ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [htail_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have htail_norm : Summable (fun k : ℕ => ‖((Nat.factorial (k + 2) : ℝ)⁻¹) • M ^ (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr hsum_norm
  have hsumR : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * ‖M‖ ^ k) := by
    refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖M‖).congr fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
  have hsumR2 : Summable (fun k : ℕ => ‖M‖ ^ 2 * (((Nat.factorial k : ℝ)⁻¹) * ‖M‖ ^ k)) :=
    hsumR.mul_left _
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm htail_norm).trans (Summable.tsum_le_tsum ?_ htail_norm hsumR2)
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfac_le : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
  have hinv_le : ((Nat.factorial (k + 2) : ℝ)⁻¹) ≤ ((Nat.factorial k : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) hfac_le
  calc
    ((Nat.factorial (k + 2) : ℝ)⁻¹) * ‖M ^ (k + 2)‖
      ≤ ((Nat.factorial k : ℝ)⁻¹) * ‖M‖ ^ (k + 2) :=
        mul_le_mul hinv_le (hpow (k + 2)) (norm_nonneg _) (by positivity)
    _ = ‖M‖ ^ 2 * (((Nat.factorial k : ℝ)⁻¹) * ‖M‖ ^ k) := by rw [pow_add]; ring

/-- Matrix power telescoping bound: if `‖B‖ ≤ M` and `‖C‖ ≤ M`, then
    `‖B^n - C^n‖ ≤ n * M^(n - 1) * ‖B - C‖`. -/
lemma norm_pow_sub_pow_le (B C : Matrix d d ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) :
    ∀ n : ℕ, ‖B ^ n - C ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖B - C‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      have hih := norm_pow_sub_pow_le B C hM hB hC (n + 1)
      have h1 : B ^ (n + 2) - C ^ (n + 2) = (B - C) * B ^ (n + 1) + C * (B ^ (n + 1) - C ^ (n + 1)) := by
        rw [pow_succ' B (n + 1), pow_succ' C (n + 1)]; noncomm_ring
      have hBpow : ‖B ^ (n + 1)‖ ≤ M ^ (n + 1) := by
        have hstep : ∀ k : ℕ, 1 ≤ k → ‖B ^ k‖ ≤ M ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
              by_cases hk0 : k = 0
              · subst hk0; simpa using hB
              · rw [pow_succ, pow_succ]
                exact (norm_mul_le _ _).trans (mul_le_mul (ihk (by omega)) hB (norm_nonneg _) (pow_nonneg hM _))
        exact hstep (n + 1) (by omega)
      calc
        ‖B ^ (n + 2) - C ^ (n + 2)‖
          ≤ ‖(B - C) * B ^ (n + 1)‖ + ‖C * (B ^ (n + 1) - C ^ (n + 1))‖ := by
            rw [h1]; exact norm_add_le _ _
        _ ≤ ‖B - C‖ * ‖B ^ (n + 1)‖ + ‖C‖ * ‖B ^ (n + 1) - C ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖B - C‖ * M ^ (n + 1) + M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖B - C‖) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hBpow (norm_nonneg _)
            · exact mul_le_mul hC hih (norm_nonneg _) hM
        _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖B - C‖ := by
            push_cast; rw [pow_succ']; ring

/-- `HermitianMat.exp` coincides with `NormedSpace.exp` on `Matrix d d ℂ`. -/
lemma hermitian_exp_eq_normedSpace_exp (A : HermitianMat d ℂ) :
    (A.exp).mat = NormedSpace.exp A.mat := by
  let U := A.H.eigenvectorUnitary
  let ev := A.H.eigenvalues
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hspec : A.mat = U.val * D * U.valᴴ := hermitian_spectral_eq A
  have huL : U.valᴴ * U.val = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp U.2; simpa [Matrix.star_eq_conjTranspose] using this
  have huR : U.val * U.valᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp U.2; simpa [Matrix.star_eq_conjTranspose] using this
  have hdiag_exp : NormedSpace.exp D = Matrix.diagonal (fun i => (Real.exp (ev i) : ℂ)) := by
    ext i j
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have heval : Continuous (fun M : Matrix d d ℂ => M i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_id)
    have hsum : Summable (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • D ^ n) :=
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) D).of_norm
    let f_eval : Matrix d d ℂ →+ ℂ := ⟨⟨fun M : Matrix d d ℂ => M i j, rfl⟩, fun _ _ => rfl⟩
    have hmap := hsum.hasSum.map f_eval heval
    change f_eval (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • D ^ n) = _
    rw [← hmap.tsum_eq]
    have hpowD : ∀ n : ℕ, D ^ n = Matrix.diagonal (fun k => (ev k : ℂ) ^ n) := by
      intro n
      induction n with
      | zero => ext a b; simp [Matrix.diagonal, Matrix.one_apply]
      | succ n ih =>
          rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
          congr 1
    have hterm_eval : ∀ n : ℕ, f_eval (((Nat.factorial n : ℝ)⁻¹) • D ^ n) =
        if i = j then (((Nat.factorial n : ℝ)⁻¹ * (ev i) ^ n : ℝ) : ℂ) else 0 := by
      intro n
      change (((Nat.factorial n : ℝ)⁻¹) • D ^ n) i j = _
      rw [hpowD n, Matrix.smul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Complex.real_smul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      · simp [hij]
    have hts : (∑' n : ℕ, (f_eval ∘ fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • D ^ n) n) =
        ∑' n : ℕ, if i = j then (((Nat.factorial n : ℝ)⁻¹ * (ev i) ^ n : ℝ) : ℂ) else 0 :=
      tsum_congr hterm_eval
    rw [hts]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      simp only [↓reduceIte]
      have htsumR : (∑' n : ℕ, (((Nat.factorial n : ℝ)⁻¹ * (ev i) ^ n : ℝ) : ℂ)) =
          ((∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ * (ev i) ^ n : ℝ) : ℝ) : ℂ) :=
        Complex.ofReal_tsum _ |>.symm
      rw [htsumR, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      rfl
    · rw [Matrix.diagonal_apply_ne _ hij]
      simp only [hij, ↓reduceIte, tsum_zero]
  have hA_exp : (A.exp).mat = U.val * Matrix.diagonal (fun i => (Real.exp (ev i) : ℂ)) * U.valᴴ := by
    have hspec' : A.mat = U.val * D * (U⁻¹).val := by
      simpa [Matrix.star_eq_conjTranspose] using hspec
    rw [HermitianMat.exp, HermitianMat.mat_cfc, hspec', Matrix.cfc_conj_unitary]
    have hD_exp : cfc Real.exp D = Matrix.diagonal (fun i => (Real.exp (ev i) : ℂ)) :=
      Matrix.cfc_diagonal (𝕜 := ℂ) ev Real.exp
    rw [hD_exp]
    rfl
  rw [hA_exp, ← hdiag_exp]
  have hpow_conj : ∀ n : ℕ, (U.val * D * U.valᴴ) ^ n = U.val * D ^ n * U.valᴴ := by
    intro n
    induction n with
    | zero =>
        simp only [pow_zero, Matrix.mul_one]
        exact huR.symm
    | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc
          (U.val * D ^ n * U.valᴴ) * (U.val * D * U.valᴴ)
            = U.val * D ^ n * (U.valᴴ * U.val) * D * U.valᴴ := by simp [Matrix.mul_assoc]
          _ = U.val * (D ^ n * D) * U.valᴴ := by rw [huL, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hsumD : Summable (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • D ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) D).of_norm
  let conjHom : Matrix d d ℂ →+ Matrix d d ℂ :=
    { toFun := fun M => U.val * M * U.valᴴ
      map_zero' := by simp
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul] }
  have hcont_conj : Continuous conjHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hmap_conj := hsumD.hasSum.map conjHom hcont_conj
  rw [hspec, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change conjHom (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • D ^ n) =
    ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • (U.val * D * U.valᴴ) ^ n
  rw [← hmap_conj.tsum_eq]
  refine tsum_congr fun n => ?_
  change U.val * (((Nat.factorial n : ℝ)⁻¹) • D ^ n) * U.valᴴ =
    ((Nat.factorial n : ℝ)⁻¹) • (U.val * D * U.valᴴ) ^ n
  rw [hpow_conj n, Matrix.mul_smul, Matrix.smul_mul]

/-- Symmetric Lie-Trotter trace convergence:
    `Tr[(exp(X/(2n)) * exp(A/n) * exp(X/(2n)))^n] → Tr[exp(A + X)]` as `n → ∞`. -/
lemma lie_trotter_sym_tendsto (A X : HermitianMat d ℂ) :
    let B : ℕ → Matrix d d ℂ := fun n =>
      (((1 / (2 * (n : ℝ))) • X).exp.mat) *
      (((1 / (n : ℝ)) • A).exp.mat) *
      (((1 / (2 * (n : ℝ))) • X).exp.mat)
    Filter.Tendsto (fun n : ℕ => ((B n ^ n).trace).re) Filter.atTop (nhds ((A + X).exp.trace)) := by
  intro B
  let C : ℕ → Matrix d d ℂ := fun n => NormedSpace.exp ((1 / (n : ℝ)) • (A.mat + X.mat))
  have hB_exp : ∀ n : ℕ, B n =
      NormedSpace.exp ((1 / (2 * (n : ℝ))) • X.mat) *
      NormedSpace.exp ((1 / (n : ℝ)) • A.mat) *
      NormedSpace.exp ((1 / (2 * (n : ℝ))) • X.mat) := by
    intro n
    simp only [B, hermitian_exp_eq_normedSpace_exp, HermitianMat.mat_smul]
  have hC_pow : ∀ n : ℕ, 1 ≤ n → C n ^ n = NormedSpace.exp (A.mat + X.mat) := by
    intro n hn
    have hpow : ∀ k : ℕ, C n ^ k = NormedSpace.exp (((k : ℝ) / (n : ℝ)) • (A.mat + X.mat)) := by
      intro k
      induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ k ih =>
          rw [pow_succ, ih]
          dsimp only [C]
          have hcomm : Commute (((k : ℝ) / (n : ℝ)) • (A.mat + X.mat)) ((1 / (n : ℝ)) • (A.mat + X.mat)) :=
            (Commute.refl (A.mat + X.mat)).smul_left _ |>.smul_right _
          have hadd := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
            ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix d d ℂ)).symm ▸ edist_lt_top _ _)
            ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix d d ℂ)).symm ▸ edist_lt_top _ _)
          rw [← hadd, ← add_smul]
          congr 2; push_cast; ring
    rw [hpow n]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hnR, one_smul]
  -- Bound `‖B n - C n‖ ≤ K / n^2` for `n ≥ 1`.
  let L : ℝ := ‖A.mat‖ + ‖X.mat‖
  have hL_nn : 0 ≤ L := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let K : ℝ := 8 * (L + 1) ^ 3 * Real.exp (3 * L)
  have hdiff_le : ∀ n : ℕ, 1 ≤ n → ‖B n - C n‖ ≤ K / (n : ℝ) ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set U1 : Matrix d d ℂ := (1 / (2 * (n : ℝ))) • X.mat
    set U2 : Matrix d d ℂ := (1 / (n : ℝ)) • A.mat
    set U3 : Matrix d d ℂ := (1 / (n : ℝ)) • (A.mat + X.mat)
    have hU3 : U3 = U1 + U2 + U1 := by
      ext i j
      simp only [U1, U2, U3, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; field_simp [hn_pos.ne']; ring
    have hnorm1 : ‖U1‖ ≤ L / (n : ℝ) := by
      dsimp only [U1]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖X.mat‖ ≤ L := le_add_of_nonneg_left (norm_nonneg _)
      have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      calc
        1 / (2 * (n : ℝ)) * ‖X.mat‖ ≤ 1 / (n : ℝ) * L := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = L / (n : ℝ) := by ring
    have hnorm2 : ‖U2‖ ≤ L / (n : ℝ) := by
      dsimp only [U2]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖A.mat‖ ≤ L := le_add_of_nonneg_right (norm_nonneg _)
      calc 1 / (n : ℝ) * ‖A.mat‖ ≤ 1 / (n : ℝ) * L := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L / (n : ℝ) := by ring
    have hnorm3 : ‖U3‖ ≤ L / (n : ℝ) := by
      dsimp only [U3]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 1 / (n : ℝ) * ‖A.mat + X.mat‖ ≤ 1 / (n : ℝ) * L :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = L / (n : ℝ) := by ring
    set E1 := NormedSpace.exp U1
    set E2 := NormedSpace.exp U2
    set R1 := E1 - (1 + U1)
    set R2 := E2 - (1 + U2)
    set R3 := NormedSpace.exp U3 - (1 + U3)
    have hE1_le : ‖E1‖ ≤ Real.exp L :=
      (norm_normedSpace_exp_le U1).trans (Real.exp_le_exp.mpr (hnorm1.trans (div_le_self hL_nn hn_ge1)))
    have hE2_le : ‖E2‖ ≤ Real.exp L :=
      (norm_normedSpace_exp_le U2).trans (Real.exp_le_exp.mpr (hnorm2.trans (div_le_self hL_nn hn_ge1)))
    have hR1 : ‖R1‖ ≤ (L / (n : ℝ)) ^ 2 * Real.exp L :=
      (norm_normedSpace_exp_sub_one_add U1).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm1 2)
          (Real.exp_le_exp.mpr (hnorm1.trans (div_le_self hL_nn hn_ge1))) (Real.exp_pos _).le (by positivity))
    have hR2 : ‖R2‖ ≤ (L / (n : ℝ)) ^ 2 * Real.exp L :=
      (norm_normedSpace_exp_sub_one_add U2).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm2 2)
          (Real.exp_le_exp.mpr (hnorm2.trans (div_le_self hL_nn hn_ge1))) (Real.exp_pos _).le (by positivity))
    have hR3 : ‖R3‖ ≤ (L / (n : ℝ)) ^ 2 * Real.exp L :=
      (norm_normedSpace_exp_sub_one_add U3).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm3 2)
          (Real.exp_le_exp.mpr (hnorm3.trans (div_le_self hL_nn hn_ge1))) (Real.exp_pos _).le (by positivity))
    have h1_le : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
      by_cases hd : Nonempty d
      · rw [norm_one]
      · have : IsEmpty d := not_nonempty_iff.mp hd
        rw [show (1 : Matrix d d ℂ) = 0 from Subsingleton.allEq _ _, norm_zero]; exact zero_le_one
    have h1U1 : ‖(1 : Matrix d d ℂ) + U1‖ ≤ 1 + L :=
      (norm_add_le _ _).trans (add_le_add h1_le (hnorm1.trans (div_le_self hL_nn hn_ge1)))
    have h1U2 : ‖(1 : Matrix d d ℂ) + U2‖ ≤ 1 + L :=
      (norm_add_le _ _).trans (add_le_add h1_le (hnorm2.trans (div_le_self hL_nn hn_ge1)))
    -- Split `E1 * E2 * E1 - exp U3`:
    have halg : B n - C n =
        R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * R1 +
        (U1 * U2 + U2 * U1 + U1 * U1 + U1 * U2 * U1) - R3 := by
      rw [hB_exp n]
      change E1 * E2 * E1 - NormedSpace.exp U3 = _
      have hE1_eq : E1 = (1 + U1) + R1 := by dsimp only [R1]; abel
      have hE2_eq : E2 = (1 + U2) + R2 := by dsimp only [R2]; abel
      have hC_eq : NormedSpace.exp U3 = (1 + (U1 + U2 + U1)) + R3 := by
        dsimp only [R3]; rw [← hU3]; abel
      have hprod : E1 * E2 * E1 =
          R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * R1 +
          (1 + U1) * (1 + U2) * (1 + U1) := by
        calc
          E1 * E2 * E1 = ((1 + U1) + R1) * E2 * E1 := congrArg (fun X => X * E2 * E1) hE1_eq
          _ = R1 * E2 * E1 + (1 + U1) * E2 * E1 := by rw [add_mul, add_mul, add_comm]
          _ = R1 * E2 * E1 + (1 + U1) * ((1 + U2) + R2) * E1 :=
              congrArg (fun X => R1 * E2 * E1 + (1 + U1) * X * E1) hE2_eq
          _ = R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * E1 := by
              rw [mul_add, add_mul, add_comm ((1 + U1) * (1 + U2) * E1), add_assoc]
          _ = R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * ((1 + U1) + R1) :=
              congrArg (fun X => R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * X) hE1_eq
          _ = R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * R1 +
                (1 + U1) * (1 + U2) * (1 + U1) := by
              rw [mul_add, add_comm ((1 + U1) * (1 + U2) * (1 + U1)), ← add_assoc]
      rw [hprod, hC_eq]
      noncomm_ring
    have hexpL_ge1 : 1 ≤ Real.exp L := Real.one_le_exp hL_nn
    have hL2_le : (L / (n : ℝ)) ^ 2 = L ^ 2 / (n : ℝ) ^ 2 := div_pow L (n : ℝ) 2
    have hnorm_tri : ‖B n - C n‖ ≤
        ‖R1‖ * ‖E2‖ * ‖E1‖ + ‖(1 : Matrix d d ℂ) + U1‖ * ‖R2‖ * ‖E1‖ +
        ‖(1 : Matrix d d ℂ) + U1‖ * ‖(1 : Matrix d d ℂ) + U2‖ * ‖R1‖ +
        (‖U1‖ * ‖U2‖ + ‖U2‖ * ‖U1‖ + ‖U1‖ * ‖U1‖ + ‖U1‖ * ‖U2‖ * ‖U1‖) + ‖R3‖ := by
      rw [halg]
      have hle := norm_sub_le
        (R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * R1 +
          (U1 * U2 + U2 * U1 + U1 * U1 + U1 * U2 * U1)) R3
      have h1 := norm_add_le (R1 * E2 * E1 + (1 + U1) * R2 * E1 + (1 + U1) * (1 + U2) * R1)
        (U1 * U2 + U2 * U1 + U1 * U1 + U1 * U2 * U1)
      have h2 := norm_add_le (R1 * E2 * E1 + (1 + U1) * R2 * E1) ((1 + U1) * (1 + U2) * R1)
      have h3 := norm_add_le (R1 * E2 * E1) ((1 + U1) * R2 * E1)
      have hm1 : ‖R1 * E2 * E1‖ ≤ ‖R1‖ * ‖E2‖ * ‖E1‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hm2 : ‖(1 + U1) * R2 * E1‖ ≤ ‖(1 : Matrix d d ℂ) + U1‖ * ‖R2‖ * ‖E1‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hm3 : ‖(1 + U1) * (1 + U2) * R1‖ ≤ ‖(1 : Matrix d d ℂ) + U1‖ * ‖(1 : Matrix d d ℂ) + U2‖ * ‖R1‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hm4 : ‖U1 * U2 + U2 * U1 + U1 * U1 + U1 * U2 * U1‖ ≤
          ‖U1‖ * ‖U2‖ + ‖U2‖ * ‖U1‖ + ‖U1‖ * ‖U1‖ + ‖U1‖ * ‖U2‖ * ‖U1‖ := by
        have a1 := norm_add_le (U1 * U2 + U2 * U1 + U1 * U1) (U1 * U2 * U1)
        have a2 := norm_add_le (U1 * U2 + U2 * U1) (U1 * U1)
        have a3 := norm_add_le (U1 * U2) (U2 * U1)
        have b1 := norm_mul_le U1 U2
        have b2 := norm_mul_le U2 U1
        have b3 := norm_mul_le U1 U1
        have b4 : ‖U1 * U2 * U1‖ ≤ ‖U1‖ * ‖U2‖ * ‖U1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        linarith
      linarith
    have he2L : Real.exp (2 * L) = Real.exp L * Real.exp L := by rw [two_mul, Real.exp_add]
    have hexp_1L : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have h1U1_exp : ‖(1 : Matrix d d ℂ) + U1‖ ≤ Real.exp L := h1U1.trans hexp_1L
    have h1U2_exp : ‖(1 : Matrix d d ℂ) + U2‖ ≤ Real.exp L := h1U2.trans hexp_1L
    have hR_le : ∀ {R : Matrix d d ℂ}, ‖R‖ ≤ (L / (n : ℝ)) ^ 2 * Real.exp L →
        ‖R‖ ≤ L ^ 2 * Real.exp L / (n : ℝ) ^ 2 := by
      intro R hR; rw [hL2_le, div_mul_eq_mul_div] at hR; exact hR
    have hU_cubic : ‖U1‖ * ‖U2‖ + ‖U2‖ * ‖U1‖ + ‖U1‖ * ‖U1‖ + ‖U1‖ * ‖U2‖ * ‖U1‖ ≤
        4 * (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by
      have p1 : ‖U1‖ * ‖U2‖ ≤ L ^ 2 / (n : ℝ) ^ 2 := by
        rw [← hL2_le, sq]; exact mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (by positivity)
      have p2 : ‖U2‖ * ‖U1‖ ≤ L ^ 2 / (n : ℝ) ^ 2 := by
        rw [← hL2_le, sq]; exact mul_le_mul hnorm2 hnorm1 (norm_nonneg _) (by positivity)
      have p3 : ‖U1‖ * ‖U1‖ ≤ L ^ 2 / (n : ℝ) ^ 2 := by
        rw [← hL2_le, sq]; exact mul_le_mul hnorm1 hnorm1 (norm_nonneg _) (by positivity)
      have p4 : ‖U1‖ * ‖U2‖ * ‖U1‖ ≤ L ^ 2 / (n : ℝ) ^ 2 * L :=
        mul_le_mul p1 (hnorm1.trans (div_le_self hL_nn hn_ge1)) (norm_nonneg _) (by positivity)
      have he3 : 1 ≤ Real.exp (3 * L) := Real.one_le_exp (by linarith)
      have hnum : 3 * L ^ 2 + L ^ 3 ≤ 4 * (L + 1) ^ 3 * Real.exp (3 * L) := by
        have h1 : 3 * L ^ 2 + L ^ 3 ≤ 4 * (L + 1) ^ 3 := by nlinarith [sq_nonneg L]
        have h2 : 4 * (L + 1) ^ 3 ≤ 4 * (L + 1) ^ 3 * Real.exp (3 * L) :=
          le_mul_of_one_le_right (by positivity) he3
        linarith
      have hsum4 : 3 * (L ^ 2 / (n : ℝ) ^ 2) + L ^ 2 / (n : ℝ) ^ 2 * L =
          (3 * L ^ 2 + L ^ 3) / (n : ℝ) ^ 2 := by ring
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      linarith
    have he3L : Real.exp L * Real.exp L * Real.exp L = Real.exp (3 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he13 : Real.exp L ≤ Real.exp (3 * L) := Real.exp_le_exp.mpr (by linarith)
    have hL2_le3 : L ^ 2 ≤ (L + 1) ^ 3 := by nlinarith [sq_nonneg L]
    have hterm_exp : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        a ≤ L ^ 2 * Real.exp L / (n : ℝ) ^ 2 → b ≤ Real.exp L → c ≤ Real.exp L →
        a * b * c ≤ (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by
      intro a b c ha hb hc ha' hb' hc'
      have h12 := mul_le_mul ha' hb' hb (by positivity)
      have h123 := mul_le_mul h12 hc' hc (by positivity)
      have hr : L ^ 2 * Real.exp L / (n : ℝ) ^ 2 * Real.exp L * Real.exp L =
          L ^ 2 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by rw [← he3L]; ring
      rw [hr] at h123
      exact h123.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL2_le3 (Real.exp_pos _).le) (by positivity))
    have ht1 : ‖R1‖ * ‖E2‖ * ‖E1‖ ≤ (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 :=
      hterm_exp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hR_le hR1) hE2_le hE1_le
    have ht2 : ‖(1 : Matrix d d ℂ) + U1‖ * ‖R2‖ * ‖E1‖ ≤ (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by
      rw [mul_comm ‖(1 : Matrix d d ℂ) + U1‖ ‖R2‖]
      exact hterm_exp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hR_le hR2) h1U1_exp hE1_le
    have ht3 : ‖(1 : Matrix d d ℂ) + U1‖ * ‖(1 : Matrix d d ℂ) + U2‖ * ‖R1‖ ≤
        (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by
      rw [mul_comm (‖(1 : Matrix d d ℂ) + U1‖ * ‖(1 : Matrix d d ℂ) + U2‖) ‖R1‖, ← mul_assoc]
      exact hterm_exp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hR_le hR1) h1U1_exp h1U2_exp
    have ht4 : ‖R3‖ ≤ (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 :=
      (hR_le hR3).trans (div_le_div_of_nonneg_right
        (mul_le_mul hL2_le3 he13 (Real.exp_pos _).le (by positivity)) (by positivity))
    have hsum_all : ‖B n - C n‖ ≤ 8 * (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 := by
      set T : ℝ := (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2
      have h4 : 4 * (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 = 4 * T := by dsimp only [T]; ring
      have h8 : 8 * (L + 1) ^ 3 * Real.exp (3 * L) / (n : ℝ) ^ 2 = 8 * T := by dsimp only [T]; ring
      rw [h4] at hU_cubic
      rw [h8]
      linarith
    exact hsum_all
  -- Actually let's use `K' := 8 * (L + 1)^3 * Real.exp (3 * L)` cleanly!
  -- Wait: `hdiff_le` proved `‖B n - C n‖ ≤ 8 * (L + 1)^3 * Real.exp (3 * L) / n^2` directly!
  -- Now telescope `‖B n ^ n - C n ^ n‖ ≤ C_tot / n → 0`!
  have hB_norm : ∀ n : ℕ, 1 ≤ n → ‖B n‖ ≤ Real.exp (L / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hB_exp n]
    have h1 : ‖NormedSpace.exp ((1 / (2 * (n : ℝ))) • X.mat)‖ ≤ Real.exp (‖X.mat‖ / (2 * (n : ℝ))) := by
      refine (norm_normedSpace_exp_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
    have h2 : ‖NormedSpace.exp ((1 / (n : ℝ)) • A.mat)‖ ≤ Real.exp (‖A.mat‖ / (n : ℝ)) := by
      refine (norm_normedSpace_exp_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
    have h12 := (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le)
    have h123 := (norm_mul_le _ _).trans (mul_le_mul h12 h1 (norm_nonneg _) (by positivity))
    refine h123.trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [L]; field_simp [hn_pos.ne']; ring_nf; exact le_rfl
  have hC_norm : ∀ n : ℕ, 1 ≤ n → ‖C n‖ ≤ Real.exp (L / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [C]
    refine (norm_normedSpace_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      1 / (n : ℝ) * ‖A.mat + X.mat‖ ≤ 1 / (n : ℝ) * L :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = L / (n : ℝ) := by ring
  let K' : ℝ := 8 * (L + 1) ^ 3 * Real.exp (3 * L)
  have hpow_diff : ∀ n : ℕ, 1 ≤ n →
      ‖B n ^ n - NormedSpace.exp (A.mat + X.mat)‖ ≤ (K' * Real.exp L) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← hC_pow n hn]
    have htel := norm_pow_sub_pow_le (B n) (C n) (Real.exp_pos _).le (hB_norm n hn) (hC_norm n hn) n
    have hMpow : (Real.exp (L / (n : ℝ))) ^ (n - 1) ≤ Real.exp L := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc
        ((n - 1 : ℕ) : ℝ) * (L / (n : ℝ)) ≤ (n : ℝ) * (L / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = L := mul_div_cancel₀ L hn_pos.ne'
    have hd := hdiff_le n hn
    calc
      ‖B n ^ n - C n ^ n‖ ≤ (n : ℝ) * (Real.exp (L / (n : ℝ))) ^ (n - 1) * ‖B n - C n‖ := htel
      _ ≤ (n : ℝ) * Real.exp L * (K' / (n : ℝ) ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hMpow hn_pos.le) hd (norm_nonneg _) (by positivity)
      _ = (K' * Real.exp L) / (n : ℝ) := by field_simp [hn_pos.ne']
  -- Hence `B n ^ n → NormedSpace.exp (A.mat + X.mat)` in operator norm, so traces converge!
  have htend_mat : Filter.Tendsto (fun n : ℕ => B n ^ n) Filter.atTop
      (nhds (NormedSpace.exp (A.mat + X.mat))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((K' * Real.exp L) / ε)
    refine ⟨max 1 N, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
    have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [dist_eq_norm]
    refine (hpow_diff n hn1).trans_lt ?_
    rw [div_lt_iff₀ hn_pos]
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have hgt : (K' * Real.exp L) / ε < (n : ℝ) := lt_of_lt_of_le hN hN_le
    rw [div_lt_iff₀ hε] at hgt
    linarith
  have htr_cont : Continuous (fun M : Matrix d d ℂ => (M.trace).re) := by
    have h1 : Continuous (fun M : Matrix d d ℂ => M.trace) := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp continuous_id)
    exact Complex.continuous_re.comp h1
  have hlim := (htr_cont.continuousAt.tendsto).comp htend_mat
  have htarget : ((NormedSpace.exp (A.mat + X.mat)).trace).re = (A + X).exp.trace := by
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, hermitian_exp_eq_normedSpace_exp]; rfl
  rwa [htarget] at hlim

/-- **Lieb's Concavity Theorem (`Tropp 2012, Thm. 3.1`):**
    For any fixed Hermitian matrix `H` and positive definite `σ₁, σ₂`, the map
    `σ ↦ Tr(exp(H + log σ))` is concave:
    `a * Tr(exp(H + log σ₁)) + b * Tr(exp(H + log σ₂)) ≤ Tr(exp(H + log(a • σ₁ + b • σ₂)))`.
    Proved from `HermitianMat.trace_conj_rpow_concave` (`LiebConcavity.lean`) + Lie-Trotter! -/
theorem lieb_concavity_exp_log (H σ₁ σ₂ : HermitianMat d ℂ)
    (hσ₁ : σ₁.mat.PosDef) (hσ₂ : σ₂.mat.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (H + σ₁.log).exp.trace + b * (H + σ₂.log).exp.trace ≤
      (H + (a • σ₁ + b • σ₂).log).exp.trace := by
  have hσ_mix_pd : (a • σ₁ + b • σ₂).mat.PosDef := Matrix.PosDef.Convex hσ₁ hσ₂ ha hb hab
  -- For any PD `σ` and integer `n ≥ 2`, identify the `LiebConcavity` functional with `((B n)^n).trace.re`.
  have hident : ∀ (σ : HermitianMat d ℂ) (hσ : σ.mat.PosDef) (n : ℕ), 2 ≤ n →
      let α : ℝ := (n : ℝ) / ((n : ℝ) - 1)
      let Hn : HermitianMat d ℂ := ((1 / (n : ℝ)) • H).exp
      ((Hn.conj (σ ^ ((α - 1) / (2 * α))).mat) ^ (α / (α - 1))).trace =
        ((((((1 / (2 * (n : ℝ))) • σ.log).exp.mat) *
          (((1 / (n : ℝ)) • H).exp.mat) *
          (((1 / (2 * (n : ℝ))) • σ.log).exp.mat)) ^ n).trace).re := by
    intro σ hσ n hn α Hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hs_eq : (α - 1) / (2 * α) = 1 / (2 * (n : ℝ)) := by
      dsimp only [α]; field_simp [hn_pos.ne', hnm1_pos.ne']; ring
    have hp_eq : α / (α - 1) = (n : ℝ) := by
      dsimp only [α]; field_simp [hn_pos.ne', hnm1_pos.ne']; ring
    rw [hs_eq, hp_eq]
    have hσ_rpow : σ ^ (1 / (2 * (n : ℝ))) = ((1 / (2 * (n : ℝ))) • σ.log).exp := by
      rw [HermitianMat.rpow_eq_cfc, HermitianMat.exp, HermitianMat.log]
      have hsmul : ((1 / (2 * (n : ℝ))) • σ.cfc Real.log) = σ.cfc (fun x => (1 / (2 * (n : ℝ))) * Real.log x) := by
        rw [← HermitianMat.cfc_const_mul]
      rw [hsmul, ← HermitianMat.cfc_comp]
      refine HermitianMat.cfc_congr_of_posDef hσ fun x hx => ?_
      have hxpos : 0 < x := hx
      rw [Real.rpow_def_of_pos hxpos, mul_comm]; rfl
    rw [hσ_rpow]
    set M : HermitianMat d ℂ := Hn.conj (((1 / (2 * (n : ℝ))) • σ.log).exp.mat)
    have hM_nn : 0 ≤ M := HermitianMat.conj_nonneg _ (HermitianMat.exp_nonneg _)
    have hM_pow : (M ^ (n : ℝ)).mat = M.mat ^ n := by
      rw [HermitianMat.rpow_eq_cfc]
      have h1 : M.cfc (fun x : ℝ => x ^ (n : ℝ)) = M.cfc (fun x : ℝ => x ^ n) :=
        HermitianMat.cfc_congr_of_nonneg hM_nn fun x hx => Real.rpow_natCast x n
      rw [h1, HermitianMat.mat_cfc, cfc_pow_id (R := ℝ) M.mat n]
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, hM_pow]
    simp only [M, Hn, HermitianMat.conj_apply_mat, (((1 / (2 * (n : ℝ))) • σ.log).exp).H.eq]
  -- Apply `HermitianMat.trace_conj_rpow_concave` for each `n ≥ 2` and pass to the limit `n → ∞`!
  let f : HermitianMat d ℂ → ℕ → ℝ := fun σ n =>
    ((((((1 / (2 * (n : ℝ))) • σ.log).exp.mat) *
      (((1 / (n : ℝ)) • H).exp.mat) *
      (((1 / (2 * (n : ℝ))) • σ.log).exp.mat)) ^ n).trace).re
  have hineq : ∀ n : ℕ, 2 ≤ n →
      a * f σ₁ n + b * f σ₂ n ≤ f (a • σ₁ + b • σ₂) n := by
    intro n hn
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hα : 1 < (n : ℝ) / ((n : ℝ) - 1) := by
      rw [one_lt_div hnm1_pos]; linarith
    have hconc := HermitianMat.trace_conj_rpow_concave hα
      (((1 / (n : ℝ)) • H).exp) (HermitianMat.exp_nonneg _)
    have hstep := hconc.2 (HermitianMat.zero_le_iff.mpr hσ₁.posSemidef)
      (HermitianMat.zero_le_iff.mpr hσ₂.posSemidef) ha hb hab
    simp only [smul_eq_mul] at hstep
    rw [hident σ₁ hσ₁ n hn, hident σ₂ hσ₂ n hn, hident (a • σ₁ + b • σ₂) hσ_mix_pd n hn] at hstep
    exact hstep
  have hlim1 : Filter.Tendsto (f σ₁) Filter.atTop (nhds ((H + σ₁.log).exp.trace)) :=
    lie_trotter_sym_tendsto H σ₁.log
  have hlim2 : Filter.Tendsto (f σ₂) Filter.atTop (nhds ((H + σ₂.log).exp.trace)) :=
    lie_trotter_sym_tendsto H σ₂.log
  have hlim3 : Filter.Tendsto (f (a • σ₁ + b • σ₂)) Filter.atTop
      (nhds ((H + (a • σ₁ + b • σ₂).log).exp.trace)) :=
    lie_trotter_sym_tendsto H (a • σ₁ + b • σ₂).log
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul hlim1).add (tendsto_const_nhds.mul hlim2)) hlim3 ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  exact ⟨2, hineq⟩

/-- Finite Jensen inequality for Lieb's concave functional `Y ↦ Tr(exp(H + log Y))` on any
    finite `ProbDistribution α`. -/
theorem lieb_jensen_prob {α : Type*} [Fintype α] (H : HermitianMat d ℂ)
    (p : ProbDistribution α) (Y : α → HermitianMat d ℂ) (hY : ∀ x, (Y x).mat.PosDef) :
    probExpect p (fun x => (H + (Y x).log).exp.trace) ≤
      (H + (∑ x : α, (p x : ℝ) • Y x).log).exp.trace := by
  classical
  -- Prove by induction on any nonempty `s : Finset α` with nonnegative weights summing to `1`.
  have hfin : ∀ (s : Finset α) (w : α → ℝ), (∀ x ∈ s, 0 ≤ w x) → (∑ x ∈ s, w x = 1) →
      (∑ x ∈ s, w x * (H + (Y x).log).exp.trace) ≤ (H + (∑ x ∈ s, w x • Y x).log).exp.trace := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w _ hsum; simp at hsum
    | insert x s hx ih =>
        intro w hw hsum
        rw [Finset.sum_insert hx] at hsum ⊢
        rw [Finset.sum_insert hx]
        by_cases hwx : w x = 1
        · have hs0 : ∑ y ∈ s, w y = 0 := by linarith
          have hwy0 : ∀ y ∈ s, w y = 0 := fun y hy =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => hw z (Finset.mem_insert_of_mem hz))).mp hs0 y hy
          have hsum_l : ∑ y ∈ s, w y * (H + (Y y).log).exp.trace = 0 :=
            Finset.sum_eq_zero fun y hy => by rw [hwy0 y hy, zero_mul]
          have hsum_r : ∑ y ∈ s, w y • Y y = 0 :=
            Finset.sum_eq_zero fun y hy => by rw [hwy0 y hy, zero_smul]
          rw [hwx, one_mul, one_smul, hsum_l, hsum_r, add_zero, add_zero]
        · have hwx_nn : 0 ≤ w x := hw x (Finset.mem_insert_self x s)
          have hrest_nn : 0 ≤ ∑ y ∈ s, w y := Finset.sum_nonneg fun y hy => hw y (Finset.mem_insert_of_mem hy)
          have hrest_pos : 0 < ∑ y ∈ s, w y := lt_of_le_of_ne hrest_nn (by intro h0; apply hwx; linarith)
          set r := ∑ y ∈ s, w y
          let w' : α → ℝ := fun y => w y / r
          have hw'_nn : ∀ y ∈ s, 0 ≤ w' y := fun y hy => div_nonneg (hw y (Finset.mem_insert_of_mem hy)) hrest_pos.le
          have hw'_sum : ∑ y ∈ s, w' y = 1 := by
            dsimp only [w']; rw [← Finset.sum_div, div_self hrest_pos.ne']
          have hih := ih w' hw'_nn hw'_sum
          set σs : HermitianMat d ℂ := ∑ y ∈ s, w' y • Y y
          have hσs_pd : σs.mat.PosDef := by
            have hpd_ind : ∀ (t : Finset α) (u : α → ℝ), (∀ y ∈ t, 0 ≤ u y) → (0 < ∑ y ∈ t, u y) →
                (∑ y ∈ t, u y • Y y).mat.PosDef := by
              intro t
              induction t using Finset.induction_on with
              | empty => intro u _ hpos; simp at hpos
              | insert z t hz iht =>
                  intro u hu hpos
                  rw [Finset.sum_insert hz] at hpos ⊢
                  rw [HermitianMat.mat_add, HermitianMat.mat_smul]
                  by_cases huz : u z = 0
                  · have hpos' : 0 < ∑ y ∈ t, u y := by linarith
                    rw [huz, zero_smul, zero_add]
                    exact iht u (fun y hy => hu y (Finset.mem_insert_of_mem hy)) hpos'
                  · have huz_pos : 0 < u z := lt_of_le_of_ne (hu z (Finset.mem_insert_self z t)) (Ne.symm huz)
                    have hrest_psd : (∑ y ∈ t, u y • Y y).mat.PosSemidef := by
                      rw [← HermitianMat.zero_le_iff]
                      exact Finset.sum_nonneg fun y hy =>
                        smul_nonneg (hu y (Finset.mem_insert_of_mem hy))
                          (HermitianMat.zero_le_iff.mpr (hY y).posSemidef)
                    exact ((hY z).smul huz_pos).add_posSemidef hrest_psd
            exact hpd_ind s w' hw'_nn (by linarith)
          have hcomb_eq : w x • Y x + ∑ y ∈ s, w y • Y y = w x • Y x + r • σs := by
            congr 1; dsimp only [σs, w']; rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [smul_smul, mul_div_cancel₀ _ hrest_pos.ne']
          have hsum_eq : ∑ y ∈ s, w y * (H + (Y y).log).exp.trace =
              r * ∑ y ∈ s, w' y * (H + (Y y).log).exp.trace := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [w']; rw [← mul_assoc, mul_div_cancel₀ _ hrest_pos.ne']
          rw [hcomb_eq, hsum_eq]
          calc
            w x * (H + (Y x).log).exp.trace + r * ∑ y ∈ s, w' y * (H + (Y y).log).exp.trace
              ≤ w x * (H + (Y x).log).exp.trace + r * (H + σs.log).exp.trace := by
                linarith [mul_le_mul_of_nonneg_left hih hrest_pos.le]
            _ ≤ (H + (w x • Y x + r • σs).log).exp.trace :=
                lieb_concavity_exp_log H (Y x) σs (hY x) hσs_pd hwx_nn hrest_pos.le hsum
  exact hfin Finset.univ (fun x => (p x : ℝ)) (fun x _ => prob_nonneg p x) p.normalized

/-- **Tropp's Master MGF Subadditivity Bound (`Tropp 2012, Lem. 3.4`):**
    For independent finite random Hermitian matrices `X_i` (`i : Fin m`) and any `θ : ℝ`,
    `E[Tr(exp(θ ∑ X_i))] ≤ Tr(exp(∑ log E[exp(θ X_i)]))`. -/
theorem tropp_master_mgf_bound {m : ℕ} {α : Fin m → Type u} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (X : ∀ i, α i → HermitianMat d ℂ) (θ : ℝ) :
    probExpect (probProdPi p) (fun ω => (θ • ∑ i : Fin m, X i (ω i)).exp.trace) ≤
      (∑ i : Fin m, (∑ y : α i, (p i y : ℝ) • (θ • X i y).exp).log).exp.trace := by
  -- Prove the general-shift version with a fixed deterministic Hermitian matrix `H`!
  have hshifted : ∀ (k : ℕ) {β : Fin k → Type u} [∀ i, Fintype (β i)]
      (q : ∀ i, ProbDistribution (β i)) (Z : ∀ i, β i → HermitianMat d ℂ)
      (H : HermitianMat d ℂ),
      probExpect (probProdPi q) (fun ω => (H + ∑ i : Fin k, Z i (ω i)).exp.trace) ≤
        (H + ∑ i : Fin k, (∑ y : β i, (q i y : ℝ) • (Z i y).exp).log).exp.trace := by
    intro k
    induction k with
    | zero =>
        intro β _ q Z H
        simp only [Fintype.sum_empty, add_zero, probExpect_const, le_refl]
    | succ k ihk =>
        intro β _ q Z H
        let q' : ∀ i : Fin k, ProbDistribution (β i.succ) := fun i => q i.succ
        let Z' : ∀ i : Fin k, β i.succ → HermitianMat d ℂ := fun i => Z i.succ
        let ek : β 0 × ((i : Fin k) → β i.succ) ≃ ((i : Fin (k + 1)) → β i) :=
          { toFun := fun xy => Fin.cons xy.1 xy.2
            invFun := fun ω => (ω 0, fun i => ω i.succ)
            left_inv := fun ⟨a, f⟩ => by ext <;> simp
            right_inv := fun ω => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
        have hexp_split : probExpect (probProdPi q) (fun ω => (H + ∑ i : Fin (k + 1), Z i (ω i)).exp.trace) =
            probExpect (q 0) (fun a => probExpect (probProdPi q')
              (fun f => ((H + Z 0 a) + ∑ i : Fin k, Z' i (f i)).exp.trace)) := by
          simp only [probExpect]
          rw [← Equiv.sum_comp ek, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hp_eq : (probProdPi q (ek (a, f)) : ℝ) = (q 0 a : ℝ) * (probProdPi q' f : ℝ) := by
            simp [probProdPi_apply, Fin.prod_univ_succ, ek, q']
          have hsum_eq : H + ∑ i : Fin (k + 1), Z i (ek (a, f) i) =
              (H + Z 0 a) + ∑ i : Fin k, Z' i (f i) := by
            rw [Fin.sum_univ_succ]; simp [ek, Z', add_assoc]
          rw [hp_eq, hsum_eq, mul_assoc]
        rw [hexp_split]
        set Ltail : HermitianMat d ℂ := ∑ i : Fin k, (∑ y : β i.succ, (q' i y : ℝ) • (Z' i y).exp).log
        have hstep1 : probExpect (q 0) (fun a => probExpect (probProdPi q')
            (fun f => ((H + Z 0 a) + ∑ i : Fin k, Z' i (f i)).exp.trace)) ≤
            probExpect (q 0) (fun a => ((H + Ltail) + ((Z 0 a).exp).log).exp.trace) := by
          refine probExpect_mono (q 0) fun a => ?_
          have h1 := ihk q' Z' (H + Z 0 a)
          have hlog_exp : ((Z 0 a).exp).log = Z 0 a := by
            simp [HermitianMat.exp, HermitianMat.log, ← HermitianMat.cfc_comp]
          have hadd : (H + Z 0 a) + Ltail = (H + Ltail) + ((Z 0 a).exp).log := by
            rw [hlog_exp]; abel
          rwa [hadd] at h1
        have hstep2 : probExpect (q 0) (fun a => ((H + Ltail) + ((Z 0 a).exp).log).exp.trace) ≤
            ((H + Ltail) + (∑ a : β 0, (q 0 a : ℝ) • (Z 0 a).exp).log).exp.trace :=
          lieb_jensen_prob (H + Ltail) (q 0) (fun a => (Z 0 a).exp) fun a => by
            rw [HermitianMat.exp, HermitianMat.cfc_posDef]; intro i; exact Real.exp_pos _
        have hfin_eq : (H + Ltail) + (∑ a : β 0, (q 0 a : ℝ) • (Z 0 a).exp).log =
            H + ∑ i : Fin (k + 1), (∑ y : β i, (q i y : ℝ) • (Z i y).exp).log := by
          rw [Fin.sum_univ_succ]; dsimp only [Ltail, q', Z']; abel
        rw [hfin_eq] at hstep2
        exact hstep1.trans hstep2
  have hres := hshifted m (β := α) p (fun i y => θ • X i y) 0
  simpa [Finset.smul_sum] using hres

/-- Elementary scalar Bernstein exponential bound:
    for `R > 0`, `0 < θ`, `θ * R < 3`, and `ψ = θ^2 / (2 * (1 - θ * R / 3))`,
    `exp(θ * x) ≤ 1 + θ * x + ψ * x^2` for ALL `x ≤ R`. -/
lemma bernstein_exp_scalar {R θ x : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθR : θ * R < 3) (hx : x ≤ R) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * R / 3))) * x ^ 2 := by
  set u := θ * x
  set c := θ * R
  have hc_pos : 0 < c := mul_pos hθ hR
  have hc_lt3 : c < 3 := hθR
  have h1c_pos : 0 < 1 - c / 3 := by linarith
  have hu_le_c : u ≤ c := mul_le_mul_of_nonneg_left hx hθ.le
  have hrew : (θ ^ 2 / (2 * (1 - c / 3))) * x ^ 2 = u ^ 2 / (2 * (1 - c / 3)) := by
    dsimp only [u]; ring
  rw [hrew]
  rcases le_total u 0 with hu0 | hu0
  · -- For `u ≤ 0`: `exp u ≤ 1 + u + u^2 / 2 ≤ 1 + u + u^2 / (2 * (1 - c/3))`.
    have hneg : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
      have hg0 : g 0 = 0 := by simp [g]
      have hg_deriv : ∀ t, HasDerivAt g (1 + t - Real.exp t) t := by
        intro t
        have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          have hv : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
          rwa [hv] at this
        have h3 := (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp t)
        exact h3
      have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hg_deriv t).deriv]
          linarith [Real.add_one_le_exp t]
      have hge := hanti hu0 (Set.mem_Iic.mpr le_rfl) hu0
      rw [hg0] at hge; dsimp [g] at hge; linarith
    have hdiv : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith [sq_nonneg u]
    linarith
  · -- For `0 ≤ u ≤ c < 3`: show `(1 - u / 3) * (exp u - 1 - u) ≤ u^2 / 2`.
    let k : ℝ → ℝ := fun t => (2 - t) * Real.exp t - 2 - t
    let h : ℝ → ℝ := fun t => (1 - t / 3) * (Real.exp t - 1 - t) - t ^ 2 / 2
    have hk0 : k 0 = 0 := by simp [k]
    have hh0 : h 0 = 0 := by simp [h]
    have hk_deriv : ∀ t, HasDerivAt k ((1 - t) * Real.exp t - 1) t := by
      intro t
      have ha : HasDerivAt (fun y : ℝ => 2 - y) (-1) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)
      have hm := ha.fun_mul (Real.hasDerivAt_exp t)
      have hb : HasDerivAt (fun y : ℝ => (2 : ℝ)) 0 t := hasDerivAt_const t 2
      have hc' : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id' t
      have hall := (hm.fun_sub hb).fun_sub hc'
      have hv : (-1) * Real.exp t + (2 - t) * Real.exp t - 0 - 1 = (1 - t) * Real.exp t - 1 := by ring
      rwa [hv] at hall
    have hk_nonpos : ∀ t : ℝ, 0 ≤ t → k t ≤ 0 := by
      intro t ht
      have hanti : AntitoneOn k (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun y _ => (hk_deriv y).continuousAt.continuousWithinAt
        · exact fun y _ => (hk_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [(hk_deriv y).deriv]
          have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
          rcases le_total y 1 with hy1 | hy1
          · have h1 := Real.add_one_le_exp (-y)
            have h2 := mul_le_mul_of_nonneg_right (show 1 - y ≤ Real.exp (-y) by linarith) (Real.exp_pos y).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
            linarith
          · have : (1 - y) * Real.exp y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos y).le
            linarith
      have hle := hanti (Set.mem_Ici.mpr le_rfl) ht ht
      rwa [hk0] at hle
    have hh_deriv : ∀ t, HasDerivAt h (k t / 3) t := by
      intro t
      have ha : HasDerivAt (fun y : ℝ => 1 - y / 3) (-(1 / 3)) t := by
        have := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 3)
        simpa using this
      have hb : HasDerivAt (fun y : ℝ => Real.exp y - 1 - y) (Real.exp t - 1) t := by
        have := ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t 1)).fun_sub (hasDerivAt_id' t)
        simpa using this
      have hc' : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        have hv : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
        rwa [hv] at this
      have hall := (ha.fun_mul hb).fun_sub hc'
      have hv : (-(1 / 3)) * (Real.exp t - 1 - t) + (1 - t / 3) * (Real.exp t - 1) - t = k t / 3 := by
        dsimp only [k]; ring
      rwa [hv] at hall
    have hh_nonpos : h u ≤ 0 := by
      have hanti : AntitoneOn h (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun y _ => (hh_deriv y).continuousAt.continuousWithinAt
        · exact fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [(hh_deriv y).deriv]
          have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
          exact div_nonpos_of_nonpos_of_nonneg (hk_nonpos y hy0) (by norm_num)
      have hle := hanti (Set.mem_Ici.mpr le_rfl) hu0 hu0
      rwa [hh0] at hle
    have hexp_nn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    have h1cu : 1 - c / 3 ≤ 1 - u / 3 := by linarith
    have hmul : (1 - c / 3) * (Real.exp u - 1 - u) ≤ u ^ 2 / 2 := by
      have h1 : (1 - c / 3) * (Real.exp u - 1 - u) ≤ (1 - u / 3) * (Real.exp u - 1 - u) :=
        mul_le_mul_of_nonneg_right h1cu hexp_nn
      dsimp only [h] at hh_nonpos
      linarith
    have hdiv : Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith

/-- Square of a `HermitianMat d ℂ` as a `HermitianMat d ℂ`. -/
def hermitianSq (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨A.mat * A.mat, by change (A.mat * A.mat)ᴴ = _; rw [Matrix.conjTranspose_mul, A.H.eq]⟩

open Classical in
/-- **Matrix Bernstein Inequality for Independent Centered Hermitian Matrices (`Tropp 2012, Thm. 1.4`):**
    Let `X_1, ..., X_m` be independent finite random Hermitian matrices (`d × d`) with:
    - `E[X_i] = 0` (`hmean`)
    - `X_i ≤ R • 1` everywhere (`hupper`, `0 < R`)
    - `∑_i E[X_i^2] ≤ v • 1` (`hvar`, `0 ≤ v`).
    Then for every `t > 0`:
    `Pr(∃ j, t ≤ λ_j(∑ X_i)) ≤ d * exp(-t^2 / (2 * (v + R * t / 3)))`
    and in particular `Pr(¬(∑ X_i ≤ t • 1)) ≤ d * exp(-t^2 / (2 * (v + R * t / 3)))`. -/
theorem matrix_bernstein_hermitian {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, ProbDistribution (α i)) (X : ∀ i, α i → HermitianMat d ℂ)
    {R v t : ℝ} (hR : 0 < R) (hv : 0 ≤ v) (ht : 0 < t)
    (hmean : ∀ i : Fin m, ∑ y : α i, (p i y : ℝ) • X i y = 0)
    (hupper : ∀ (i : Fin m) (y : α i), X i y ≤ R • 1)
    (hvar : ∑ i : Fin m, ∑ y : α i, (p i y : ℝ) • hermitianSq (X i y) ≤ v • 1) :
    probEvent (probProdPi p)
      (fun ω => ∃ j : d, t ≤ (∑ i : Fin m, X i (ω i)).H.eigenvalues j) ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (v + R * t / 3))) ∧
    probEvent (probProdPi p)
      (fun ω => ¬ ((∑ i : Fin m, X i (ω i)) ≤ t • 1)) ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (v + R * t / 3))) := by
  classical
  -- Degenerate case `v = 0`: every supported `X i y` has `(X i y)^2 = 0`, hence `X i y = 0`.
  by_cases hv0 : v = 0
  · subst hv0
    have hsq_nn : ∀ (i : Fin m) (y : α i), 0 ≤ hermitianSq (X i y) := fun i y => by
      rw [HermitianMat.zero_le_iff]
      change (X i y).mat * (X i y).mat |>.PosSemidef
      have := Matrix.posSemidef_conjTranspose_mul_self (X i y).mat
      rwa [(X i y).H.eq] at this
    have hsupp_zero : ∀ (i : Fin m) (y : α i), (0 : ℝ) < (p i y : ℝ) → X i y = 0 := by
      intro i y hpy
      have hterm_le : (p i y : ℝ) • hermitianSq (X i y) ≤ 0 := by
        have h1 : (p i y : ℝ) • hermitianSq (X i y) ≤
            ∑ y' : α i, (p i y' : ℝ) • hermitianSq (X i y') :=
          Finset.single_le_sum (fun y' _ => smul_nonneg (prob_nonneg (p i) y') (hsq_nn i y'))
            (Finset.mem_univ y)
        have h2 : ∑ y' : α i, (p i y' : ℝ) • hermitianSq (X i y') ≤
            ∑ i' : Fin m, ∑ y' : α i', (p i' y' : ℝ) • hermitianSq (X i' y') :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun y' _ =>
            smul_nonneg (prob_nonneg (p i') y') (hsq_nn i' y')) (Finset.mem_univ i)
        simpa using h1.trans (h2.trans hvar)
      have hterm_eq : (p i y : ℝ) • hermitianSq (X i y) = 0 :=
        le_antisymm hterm_le (smul_nonneg hpy.le (hsq_nn i y))
      have hsq0 : hermitianSq (X i y) = 0 :=
        (smul_eq_zero.mp hterm_eq).resolve_left hpy.ne'
      have htr0 : (hermitianSq (X i y)).trace = 0 := by rw [hsq0, HermitianMat.trace_zero]
      have hsq_cfc : hermitianSq (X i y) = (X i y).cfc (fun x => x ^ 2) := by
        ext a b
        change ((X i y).mat * (X i y).mat) a b = _
        rw [← pow_two, HermitianMat.mat_cfc, cfc_pow_id (R := ℝ) (X i y).mat 2]
      rw [hsq_cfc, ← ((X i y).cfc (fun x => x ^ 2)).sum_eigenvalues_eq_trace] at htr0
      obtain ⟨e, he⟩ := (X i y).cfc_eigenvalues (fun x => x ^ 2)
      rw [he] at htr0
      simp only [Function.comp_apply] at htr0
      rw [Equiv.sum_comp e (fun j => ((X i y).H.eigenvalues j) ^ 2)] at htr0
      have hev0 : ∀ j : d, (X i y).H.eigenvalues j = 0 := fun j => by
        have hsqj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp htr0 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsqj
      ext a b
      rw [hermitian_spectral_eq (X i y)]
      simp [hev0]
    have hrhs_nn : 0 ≤ (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (0 + R * t / 3))) := by positivity
    have hprob0 : ∀ (E : ((i : Fin m) → α i) → Prop) [DecidablePred E],
        (∀ ω, (0 : ℝ) < (probProdPi p ω : ℝ) → ¬ E ω) →
        probEvent (probProdPi p) E = 0 := by
      intro E _ hE
      unfold probEvent
      refine Finset.sum_eq_zero fun ω hω => ?_
      by_cases hpos : (0 : ℝ) < (probProdPi p ω : ℝ)
      · exact False.elim (hE ω hpos (Finset.mem_filter.mp hω).2)
      · exact le_antisymm (not_lt.mp hpos) (prob_nonneg _ ω)
    have hsum_zero : ∀ ω, (0 : ℝ) < (probProdPi p ω : ℝ) → ∑ i : Fin m, X i (ω i) = 0 := by
      intro ω hω
      refine Finset.sum_eq_zero fun i _ => hsupp_zero i (ω i) ?_
      by_contra hle
      have h0 : (p i (ω i) : ℝ) = 0 := le_antisymm (not_lt.mp hle) (prob_nonneg (p i) (ω i))
      have hp0 : (probProdPi p ω : ℝ) = 0 := by
        rw [probProdPi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    constructor
    · rw [hprob0 (fun ω => ∃ j : d, t ≤ (∑ i : Fin m, X i (ω i)).H.eigenvalues j) (fun ω hω ⟨j, hj⟩ => by
        rw [hsum_zero ω hω] at hj
        have h0 : (0 : HermitianMat d ℂ).H.eigenvalues j = 0 := by
          have hmul := (0 : HermitianMat d ℂ).H.mulVec_eigenvectorBasis j
          have hne : ((0 : HermitianMat d ℂ).H.eigenvectorBasis j).ofLp ≠ 0 := by
            have h1 := (0 : HermitianMat d ℂ).H.eigenvectorBasis.orthonormal.1 j
            intro hz
            have : ‖(0 : HermitianMat d ℂ).H.eigenvectorBasis j‖ = 0 := by
              rw [show (0 : HermitianMat d ℂ).H.eigenvectorBasis j = 0 from by
                ext k; exact congrFun hz k, norm_zero]
            linarith
          simp only [HermitianMat.mat_zero, Matrix.zero_mulVec] at hmul
          exact (smul_eq_zero.mp hmul.symm).resolve_right hne
        linarith)]
      exact hrhs_nn
    · rw [hprob0 (fun ω => ¬ ((∑ i : Fin m, X i (ω i)) ≤ t • 1)) (fun ω hω hnot => by
        rw [hsum_zero ω hω] at hnot
        exact hnot (smul_nonneg ht.le zero_le_one))]
      exact hrhs_nn
  have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  -- Choose the optimal Laplace parameter `θ = t / (v + R * t / 3) ∈ (0, 3 / R)`.
  have hden_pos : 0 < v + R * t / 3 := by positivity
  let θ : ℝ := t / (v + R * t / 3)
  have hθ_pos : 0 < θ := div_pos ht hden_pos
  have hθR_lt3 : θ * R < 3 := by
    dsimp only [θ]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; linarith
  let ψ : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
  have h1c_pos : 0 < 1 - θ * R / 3 := by linarith
  have hψ_nn : 0 ≤ ψ := by positivity
  -- Step 1: For every `(i, y)`, `(θ • X i y).exp ≤ 1 + θ • X i y + ψ • (X i y)^2` via CFC!
  have hpt_exp : ∀ (i : Fin m) (y : α i),
      (θ • X i y).exp ≤ 1 + θ • X i y + ψ • hermitianSq (X i y) := by
    intro i y
    have hspec_le : ∀ x ∈ spectrum ℝ (X i y).mat, x ≤ R := by
      intro x hx
      rw [(X i y).H.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨j, rfl⟩
      -- `0 ≤ (R • 1 - X i y)` evaluated on eigenvector `j` gives `0 ≤ R - λ_j`.
      have heig := (HermitianMat.le_iff_mulVec_le.mp (hupper i y)) ((X i y).H.eigenvectorBasis j).ofLp
      have hmul : (X i y).mat.mulVec ((X i y).H.eigenvectorBasis j).ofLp =
          ((X i y).H.eigenvalues j : ℂ) • ((X i y).H.eigenvectorBasis j).ofLp :=
        (X i y).H.mulVec_eigenvectorBasis j
      have hunit : star ((X i y).H.eigenvectorBasis j).ofLp ⬝ᵥ ((X i y).H.eigenvectorBasis j).ofLp = 1 := by
        have h1 := orthonormal_iff_ite.mp (X i y).H.eigenvectorBasis.orthonormal j j
        rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        exact h1
      rw [hmul, dotProduct_smul, hunit, smul_eq_mul, mul_one, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hunit,
        Complex.real_smul, mul_one, Complex.real_le_real] at heig
      exact heig
    have hlhs : (θ • X i y).exp = (X i y).cfc (fun x => Real.exp (θ * x)) := by
      rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_comp]; rfl
    have hrhs : 1 + θ • X i y + ψ • hermitianSq (X i y) =
        (X i y).cfc (fun x => 1 + θ * x + ψ * x ^ 2) := by
      have hsq : hermitianSq (X i y) = (X i y).cfc (fun x => x ^ 2) := by
        ext a b
        change ((X i y).mat * (X i y).mat) a b = _
        rw [← pow_two, HermitianMat.mat_cfc, cfc_pow_id (R := ℝ) (X i y).mat 2]
      rw [hsq, ← one_smul ℝ (1 : HermitianMat d ℂ), ← HermitianMat.cfc_const (X i y) (1 : ℝ),
        ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_const_mul,
        ← HermitianMat.cfc_add_apply, ← HermitianMat.cfc_add_apply]
    rw [hlhs, hrhs]
    refine hermitian_cfc_le_of_leOn (X i y) fun x hx => ?_
    exact bernstein_exp_scalar hR hθ_pos hθR_lt3 (hspec_le x hx)
  -- Step 2: Average over `y ~ p i` and apply `1 + A ≤ exp A` + `HermitianMat.log_mono`!
  have hlog_le : ∀ i : Fin m,
      (∑ y : α i, (p i y : ℝ) • (θ • X i y).exp).log ≤
        ψ • ∑ y : α i, (p i y : ℝ) • hermitianSq (X i y) := by
    intro i
    set Eexp : HermitianMat d ℂ := ∑ y : α i, (p i y : ℝ) • (θ • X i y).exp
    set V_i : HermitianMat d ℂ := ∑ y : α i, (p i y : ℝ) • hermitianSq (X i y)
    have hEexp_pd : Eexp.mat.PosDef := by
      have hpd_sum : ∀ (s : Finset (α i)), (0 < ∑ y ∈ s, (p i y : ℝ)) →
          (∑ y ∈ s, (p i y : ℝ) • (θ • X i y).exp).mat.PosDef := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; simp at h
        | insert a s ha ihs =>
            intro hpos
            rw [Finset.sum_insert ha] at hpos ⊢
            rw [HermitianMat.mat_add, HermitianMat.mat_smul]
            by_cases hpa : (p i a : ℝ) = 0
            · rw [hpa, zero_smul, zero_add]; exact ihs (by linarith)
            · have hpa_pos : 0 < (p i a : ℝ) := lt_of_le_of_ne (prob_nonneg (p i) a) (Ne.symm hpa)
              have ha_pd : ((θ • X i a).exp).mat.PosDef := by
                rw [HermitianMat.exp, HermitianMat.cfc_posDef]; intro j; exact Real.exp_pos _
              have hs_psd : (∑ y ∈ s, (p i y : ℝ) • (θ • X i y).exp).mat.PosSemidef := by
                rw [← HermitianMat.zero_le_iff]
                exact Finset.sum_nonneg fun y _ =>
                  smul_nonneg (prob_nonneg (p i) y) (HermitianMat.exp_nonneg _)
              exact (ha_pd.smul hpa_pos).add_posSemidef hs_psd
      exact hpd_sum Finset.univ (by rw [(p i).normalized]; exact zero_lt_one)
    have hE_le : Eexp ≤ (ψ • V_i).exp := by
      have h1 : Eexp ≤ 1 + ψ • V_i := by
        calc
          Eexp ≤ ∑ y : α i, (p i y : ℝ) • (1 + θ • X i y + ψ • hermitianSq (X i y)) :=
            Finset.sum_le_sum fun y _ => smul_le_smul_of_nonneg_left (hpt_exp i y) (prob_nonneg (p i) y)
          _ = (∑ y : α i, (p i y : ℝ)) • (1 : HermitianMat d ℂ) +
              θ • (∑ y : α i, (p i y : ℝ) • X i y) +
              ψ • V_i := by
            dsimp only [V_i]
            simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum, smul_comm _ θ,
              smul_comm _ ψ]
          _ = 1 + ψ • V_i := by rw [(p i).normalized, one_smul, hmean i, smul_zero, add_zero]
      have h2 : 1 + ψ • V_i ≤ (ψ • V_i).exp := by
        have hl : 1 + ψ • V_i = (ψ • V_i).cfc (fun x => 1 + x) := by
          symm
          rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const, one_smul, HermitianMat.cfc_id']
        rw [hl, HermitianMat.exp]
        exact hermitian_cfc_le_of_leOn _ fun x _ => by linarith [Real.add_one_le_exp x]
      exact h1.trans h2
    have hmono := HermitianMat.log_mono hEexp_pd hE_le
    have hlog_exp : ((ψ • V_i).exp).log = ψ • V_i := by
      simp [HermitianMat.exp, HermitianMat.log, ← HermitianMat.cfc_comp]
    rwa [hlog_exp] at hmono
  -- Step 3: Sum over `i`, bound `Tr(exp(∑ log E[exp(θ X_i)])) ≤ d * exp(ψ * v)`, apply Markov!
  set Mlog : HermitianMat d ℂ := ∑ i : Fin m, (∑ y : α i, (p i y : ℝ) • (θ • X i y).exp).log
  have hMlog_le : Mlog ≤ (ψ * v) • 1 := by
    calc
      Mlog ≤ ∑ i : Fin m, ψ • ∑ y : α i, (p i y : ℝ) • hermitianSq (X i y) :=
        Finset.sum_le_sum fun i _ => hlog_le i
      _ = ψ • ∑ i : Fin m, ∑ y : α i, (p i y : ℝ) • hermitianSq (X i y) := (Finset.smul_sum).symm
      _ ≤ ψ • (v • 1) := smul_le_smul_of_nonneg_left hvar hψ_nn
      _ = (ψ * v) • 1 := smul_smul ψ v 1
  have htr_Mlog : (Mlog.exp).trace ≤ (Fintype.card d : ℝ) * Real.exp (ψ * v) := by
    rw [← (Mlog.exp).sum_eigenvalues_eq_trace]
    obtain ⟨e, he⟩ := Mlog.cfc_eigenvalues Real.exp
    change ∑ i : d, (Mlog.cfc Real.exp).H.eigenvalues i ≤ _
    rw [he]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun i => Real.exp (Mlog.H.eigenvalues i))]
    have heig_le : ∀ i : d, Mlog.H.eigenvalues i ≤ ψ * v := by
      intro i
      have h := (HermitianMat.le_iff_mulVec_le.mp hMlog_le) (Mlog.H.eigenvectorBasis i).ofLp
      have hmul := Mlog.H.mulVec_eigenvectorBasis i
      have hunit : star (Mlog.H.eigenvectorBasis i).ofLp ⬝ᵥ (Mlog.H.eigenvectorBasis i).ofLp = 1 := by
        have h1 := orthonormal_iff_ite.mp Mlog.H.eigenvectorBasis.orthonormal i i
        rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        exact h1
      rw [hmul, dotProduct_smul, hunit, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hunit,
        Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.real_le_real] at h
      exact h
    calc
      ∑ i : d, Real.exp (Mlog.H.eigenvalues i)
        ≤ ∑ _i : d, Real.exp (ψ * v) := Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (heig_le i)
      _ = (Fintype.card d : ℝ) * Real.exp (ψ * v) := by simp [Finset.sum_const]
  -- Apply Markov to `f(ω) = Tr(exp(θ ∑ X_i(ω_i))) ≥ 0` at threshold `exp(θ * t)`.
  have hmarkov_ev : probEvent (probProdPi p)
      (fun ω => ∃ j : d, t ≤ (∑ i : Fin m, X i (ω i)).H.eigenvalues j) ≤
      probEvent (probProdPi p)
        (fun ω => Real.exp (θ * t) ≤ (θ • ∑ i : Fin m, X i (ω i)).exp.trace) := by
    refine probEvent_mono _ fun ω hω => ?_
    rcases hω with ⟨j, hj⟩
    set S : HermitianMat d ℂ := ∑ i : Fin m, X i (ω i)
    have hcfc_eq : (θ • S).exp = S.cfc (fun x => Real.exp (θ * x)) := by
      rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_comp]; rfl
    rw [hcfc_eq, ← (S.cfc (fun x => Real.exp (θ * x))).sum_eigenvalues_eq_trace]
    obtain ⟨e, he⟩ := S.cfc_eigenvalues (fun x => Real.exp (θ * x))
    rw [he]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun i => Real.exp (θ * S.H.eigenvalues i))]
    have hsingle : Real.exp (θ * S.H.eigenvalues j) ≤ ∑ i : d, Real.exp (θ * S.H.eigenvalues i) :=
      Finset.single_le_sum (f := fun i => Real.exp (θ * S.H.eigenvalues i))
        (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hθ_pos.le)).trans hsingle
  have hmarkov := markov_nonneg (probProdPi p)
    (f := fun ω => (θ • ∑ i : Fin m, X i (ω i)).exp.trace)
    (fun ω => HermitianMat.trace_nonneg (HermitianMat.exp_nonneg _))
    (Real.exp_pos (θ * t))
  have hexp_opt : -θ * t + ψ * v = -t ^ 2 / (2 * (v + R * t / 3)) := by
    dsimp only [ψ, θ]
    have h1 : 1 - t / (v + R * t / 3) * R / 3 = v / (v + R * t / 3) := by
      field_simp [hden_pos.ne']; ring
    rw [h1]
    field_simp [hden_pos.ne', hv0]
    ring
  have hmain : probEvent (probProdPi p)
      (fun ω => ∃ j : d, t ≤ (∑ i : Fin m, X i (ω i)).H.eigenvalues j) ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (v + R * t / 3))) := by
    calc
      probEvent (probProdPi p) (fun ω => ∃ j : d, t ≤ (∑ i : Fin m, X i (ω i)).H.eigenvalues j)
        ≤ probExpect (probProdPi p) (fun ω => (θ • ∑ i : Fin m, X i (ω i)).exp.trace) /
            Real.exp (θ * t) := hmarkov_ev.trans hmarkov
      _ ≤ (Mlog.exp).trace / Real.exp (θ * t) :=
          div_le_div_of_nonneg_right (tropp_master_mgf_bound p X θ) (Real.exp_pos _).le
      _ ≤ ((Fintype.card d : ℝ) * Real.exp (ψ * v)) / Real.exp (θ * t) :=
          div_le_div_of_nonneg_right htr_Mlog (Real.exp_pos _).le
      _ = (Fintype.card d : ℝ) * Real.exp (-θ * t + ψ * v) := by
          rw [mul_div_assoc, ← Real.exp_sub, sub_eq_add_neg, add_comm]
          congr 2; ring
      _ = (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (v + R * t / 3))) := by rw [hexp_opt]
  refine ⟨hmain, (probEvent_mono _ fun ω hnot => ?_).trans hmain⟩
  -- `¬(S ≤ t • 1)` implies some eigenvalue of `S` is `> t` (hence `≥ t`).
  by_contra hall
  push Not at hall
  apply hnot
  set S : HermitianMat d ℂ := ∑ i : Fin m, X i (ω i)
  have hS_sub : t • (1 : HermitianMat d ℂ) - S = S.cfc (fun x => t - x) := by
    symm
    rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id']
  rw [← sub_nonneg, hS_sub, HermitianMat.cfc_nonneg_iff]
  intro j
  linarith [hall j]

end MatrixBernstein

section PolyHash

open Classical

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `Fintype` instance on `GaloisField 2 l`, derived from `Finite` via `Nat.prime_two`. -/
noncomputable instance galoisFieldTwoFintype (l : ℕ) : Fintype (GaloisField 2 l) :=
  Fintype.ofFinite (GaloisField 2 l)

/-- Evaluation of a polynomial of degree `< t` with coefficients `c : Fin t → K` at `x : K`. -/
def polyEval {K : Type*} [CommSemiring K] {t : ℕ} (c : Fin t → K) (x : K) : K :=
  ∑ j : Fin t, c j * x ^ j.val

/-- Fiber-size uniformity for any surjective additive homomorphism between finite types:
    pushing forward the uniform distribution yields the uniform distribution. -/
lemma probMap_uniform_of_surjective_addMonoidHom {V W : Type*} [AddGroup V] [AddGroup W]
    [Fintype V] [Fintype W] [DecidableEq W] (L : V →+ W) (hsurj : Function.Surjective L) :
    probMap L (ProbDistribution.uniform (α := V)) = ProbDistribution.uniform (α := W) := by
  have : Nonempty V := ⟨0⟩
  have : Nonempty W := ⟨0⟩
  -- Every fiber `{v | L v = w}` has the same cardinality as `{v | L v = 0}`.
  have hfiber : ∀ w : W,
      (Finset.univ.filter (fun v : V => L v = w)).card =
        (Finset.univ.filter (fun v : V => L v = 0)).card := by
    intro w
    obtain ⟨v₀, hv₀⟩ := hsurj w
    refine Finset.card_bij (fun v _ => v - v₀) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [map_sub, hv, hv₀, sub_self]
    · intro v₁ _ v₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨u + v₀, ?_, add_sub_cancel_right u v₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hu, hv₀, zero_add]
  have htot : (Fintype.card W) * (Finset.univ.filter (fun v : V => L v = 0)).card = Fintype.card V := by
    have hsum : ∑ w : W, (Finset.univ.filter (fun v : V => L v = w)).card = Fintype.card V := by
      have := Finset.card_eq_sum_card_fiberwise (f := L) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using this.symm
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum
  ext w
  rw [probMap_apply]
  change (∑ v ∈ Finset.univ.filter (fun v : V => L v = w), (ProbDistribution.uniform (α := V) v : ℝ)) =
    (ProbDistribution.uniform (α := W) w : ℝ)
  simp only [ProbDistribution.uniform_def, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hfiber w]
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hW_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have htotR : (Fintype.card W : ℝ) * ((Finset.univ.filter (fun v : V => L v = 0)).card : ℝ) =
      (Fintype.card V : ℝ) := by exact_mod_cast htot
  field_simp [hV_pos.ne', hW_pos.ne']
  linarith

/-- **`t`-wise independence of random degree-`< t` polynomials over any finite field `K`**
    (`[Vad12, Prop. 3.33]`): for any `r ≤ t` distinct points `x : Fin r → K`, evaluating a
    uniformly random `c : Fin t → K` at `x_0, ..., x_{r-1}` produces `r` independent uniform
    elements of `K`! Proved directly from `Matrix.det_vandermonde_ne_zero_iff`. -/
theorem poly_t_wise_independent_field {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {t r : ℕ} (hrt : r ≤ t) (x : Fin r → K) (hx : Function.Injective x) :
    probMap (fun (c : Fin t → K) (i : Fin r) => polyEval c (x i))
      (ProbDistribution.uniform (α := Fin t → K)) =
      probProdPi (fun _ : Fin r => ProbDistribution.uniform (α := K)) := by
  let L : (Fin t → K) →+ (Fin r → K) :=
    { toFun := fun c i => polyEval c (x i)
      map_zero' := by funext i; simp [polyEval]
      map_add' := fun c₁ c₂ => by
        funext i; simp [polyEval, add_mul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective L := by
    intro y
    let V : Matrix (Fin r) (Fin r) K := Matrix.vandermonde x
    have hdet : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := x)).mpr hx
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
    let c₀ : Fin r → K := V⁻¹.mulVec y
    let c : Fin t → K := fun j => if hj : j.val < r then c₀ ⟨j.val, hj⟩ else 0
    refine ⟨c, ?_⟩
    funext i
    change ∑ j : Fin t, c j * (x i) ^ j.val = y i
    have htrunc : ∑ j : Fin t, c j * (x i) ^ j.val = ∑ j : Fin r, V i j * c₀ j := by
      have hsplit : ∑ j : Fin t, c j * (x i) ^ j.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.val < r), c j * (x i) ^ j.val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < r
        · simp [hj]
        · simp [c, hj]
      rw [hsplit]
      refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val r) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hrt⟩, by simp [j.isLt], Fin.ext rfl⟩
      · intro j hj
        have hlt : j.val < r := (Finset.mem_filter.mp hj).2
        simp [c, hlt, V, Matrix.vandermonde, mul_comm]
    rw [htrunc]
    have hmul : V.mulVec c₀ = y := by
      dsimp only [c₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul i
  have hmap := probMap_uniform_of_surjective_addMonoidHom L hsurj
  refine hmap.trans ?_
  ext y
  rw [probProdPi_apply]
  simp only [ProbDistribution.uniform_def, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, one_div, inv_pow, Nat.cast_pow]

/-- Canonical surjective `ZMod 2`-linear coordinate projection `GaloisField 2 l →+ ZMod 2` for `l > 0`. -/
def galoisBitCoord {l : ℕ} (hl : 0 < l) : GaloisField 2 l →+ ZMod 2 :=
  let b := Module.finBasis (ZMod 2) (GaloisField 2 l)
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 l) = l := GaloisField.finrank 2 hl.ne'
  let idx0 : Fin (Module.finrank (ZMod 2) (GaloisField 2 l)) := ⟨0, by omega⟩
  { toFun := fun x => (b.repr x) idx0
    map_zero' := by simp
    map_add' := fun x y => by simp }

lemma galoisBitCoord_surjective {l : ℕ} (hl : 0 < l) :
    Function.Surjective (galoisBitCoord hl) := by
  let b := Module.finBasis (ZMod 2) (GaloisField 2 l)
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 l) = l := GaloisField.finrank 2 hl.ne'
  let idx0 : Fin (Module.finrank (ZMod 2) (GaloisField 2 l)) := ⟨0, by omega⟩
  intro z
  refine ⟨z • b idx0, ?_⟩
  simp [galoisBitCoord, b, idx0]

/-- Sign `±1` extracted from a degree-`< 4k` polynomial over `𝔽_{2^l}` (`app_batch.tex` L129–132). -/
def polySign {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) : ℝ :=
  if galoisBitCoord hl (polyEval c x) = 0 then 1 else -1

lemma polySign_sq {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) (x : GaloisField 2 l) :
    (polySign hl c x) ^ 2 = 1 := by
  unfold polySign; split_ifs <;> norm_num

/-- **`4k`-wise independence over `GaloisField 2 l` (`app_batch.tex` L128–137, `[Vad12, Prop. 3.33]`):**
    For any `l > 0`, `k : ℕ`, and `r ≤ 4 * k` distinct points `x : Fin r → GaloisField 2 l`, the
    binary coordinate vector `(galoisBitCoord (polyEval c (x i)))_{i=0}^{r-1}` for a uniformly
    random degree-`< 4k` polynomial `c` is identically distributed to `r` independent fair bits
    `probProdPi (fun _ => uniform)` on `Fin r → ZMod 2`! -/
theorem poly_4k_wise_independent {l k r : ℕ} (hl : 0 < l) (hr : r ≤ 4 * k)
    (x : Fin r → GaloisField 2 l) (hx : Function.Injective x) :
    probMap (fun (c : Fin (4 * k) → GaloisField 2 l) (i : Fin r) =>
        galoisBitCoord hl (polyEval c (x i)))
      (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l)) =
      probProdPi (fun _ : Fin r => ProbDistribution.uniform (α := ZMod 2)) := by
  let L : (Fin (4 * k) → GaloisField 2 l) →+ (Fin r → ZMod 2) :=
    { toFun := fun c i => galoisBitCoord hl (polyEval c (x i))
      map_zero' := by funext i; simp [polyEval]
      map_add' := fun c₁ c₂ => by
        funext i; simp [polyEval, add_mul, Finset.sum_add_distrib, map_add] }
  have hsurj : Function.Surjective L := by
    intro bits
    -- Lift each target bit `bits i : ZMod 2` to `y i : GaloisField 2 l` via `galoisBitCoord_surjective`.
    have hlift : ∀ i : Fin r, ∃ a : GaloisField 2 l, galoisBitCoord hl a = bits i :=
      fun i => galoisBitCoord_surjective hl (bits i)
    choose y hy using hlift
    -- Interpolate `y` by a polynomial `c : Fin (4*k) → GaloisField 2 l` via Vandermonde!
    let V : Matrix (Fin r) (Fin r) (GaloisField 2 l) := Matrix.vandermonde x
    have hdet : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := x)).mpr hx
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
    let c₀ : Fin r → GaloisField 2 l := V⁻¹.mulVec y
    let c : Fin (4 * k) → GaloisField 2 l := fun j => if hj : j.val < r then c₀ ⟨j.val, hj⟩ else 0
    refine ⟨c, ?_⟩
    funext i
    change galoisBitCoord hl (polyEval c (x i)) = bits i
    have heval : polyEval c (x i) = y i := by
      dsimp only [polyEval]
      have hsplit : ∑ j : Fin (4 * k), c j * (x i) ^ j.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) => j.val < r), c j * (x i) ^ j.val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < r <;> simp [c, hj]
      rw [hsplit]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (4 * k) => j.val < r), c j * (x i) ^ j.val =
          ∑ j : Fin r, V i j * c₀ j := by
        refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin r)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val r) h)
        · intro j _
          exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro j hj
          have hlt : j.val < r := (Finset.mem_filter.mp hj).2
          simp [c, hlt, V, Matrix.vandermonde, mul_comm]
      rw [hbij]
      have hmul : V.mulVec c₀ = y := by
        dsimp only [c₀]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hmul i
    rw [heval, hy i]
  have hmap := probMap_uniform_of_surjective_addMonoidHom L hsurj
  refine hmap.trans ?_
  ext bits
  rw [probProdPi_apply]
  simp only [ProbDistribution.uniform_def, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, one_div, inv_pow, Nat.cast_pow]

/-- **Sign-moment vanishing for `≤ 4k` points (`app_batch.tex` L137, L151):**
    For ANY `m ≤ 4 * k` points `z : Fin m → GaloisField 2 l` (not necessarily distinct),
    `E_{c ~ Unif} [∏_{j=1}^m polySign c (z_j)] = 1` if every element of `𝔽_{2^l}` has even
    multiplicity in `z`, and `0` otherwise! -/
theorem poly_4k_wise_sign_moment {l k m : ℕ} (hl : 0 < l) (hm : m ≤ 4 * k)
    (z : Fin m → GaloisField 2 l) :
    probExpect (ProbDistribution.uniform (α := Fin (4 * k) → GaloisField 2 l))
      (fun c => ∏ j : Fin m, polySign hl c (z j)) =
      if ∀ a : GaloisField 2 l, Even (Finset.univ.filter (fun j : Fin m => z j = a)).card
      then 1 else 0 := by
  -- Group equal values `a` so `∏_j polySign c (z j) = ∏_{a ∈ S_odd} polySign c a`.
  let S_odd : Finset (GaloisField 2 l) :=
    Finset.univ.filter (fun a : GaloisField 2 l =>
      ¬ Even (Finset.univ.filter (fun j : Fin m => z j = a)).card)
  have hprod_reduce : ∀ c : Fin (4 * k) → GaloisField 2 l,
      (∏ j : Fin m, polySign hl c (z j)) = ∏ a ∈ S_odd, polySign hl c a := by
    intro c
    rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hpow : ∀ a : GaloisField 2 l,
        (∏ j ∈ Finset.univ.filter (fun j : Fin m => z j = a), polySign hl c (z j)) =
          if a ∈ S_odd then polySign hl c a else 1 := by
      intro a
      have hconst : (∏ j ∈ Finset.univ.filter (fun j : Fin m => z j = a), polySign hl c (z j)) =
          (polySign hl c a) ^ (Finset.univ.filter (fun j : Fin m => z j = a)).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hconst]
      by_cases hmem : a ∈ S_odd
      · rw [ite_eq_left hmem]
        have hodd : Odd (Finset.univ.filter (fun j : Fin m => z j = a)).card :=
          Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hmem).2
        rcases hodd with ⟨q, hq⟩
        rw [hq, pow_add, pow_one, pow_mul, polySign_sq, one_pow, one_mul]
      · rw [ite_eq_right hmem]
        have heven : Even (Finset.univ.filter (fun j : Fin m => z j = a)).card := by
          simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
          exact hmem
        rcases heven with ⟨q, hq⟩
        rw [hq, ← two_mul, pow_mul, polySign_sq, one_pow]
    simp_rw [hpow]
    rw [← Finset.prod_filter]
    congr 1; ext a; simp
  simp_rw [hprod_reduce]
  by_cases heven : ∀ a : GaloisField 2 l, Even (Finset.univ.filter (fun j : Fin m => z j = a)).card
  · rw [ite_eq_left heven]
    have hS_empty : S_odd = ∅ := by
      ext a; simp [S_odd, heven a]
    simp [hS_empty, probExpect_const]
  · rw [ite_eq_right heven]
    have hS_ne : S_odd.Nonempty := by
      push Not at heven
      rcases heven with ⟨a₀, ha₀⟩
      exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    have hS_card : S_odd.card ≤ m := by
      -- Each `a ∈ S_odd` has odd multiplicity ≥ 1 in `z`, so `S_odd ⊆ Finset.univ.image z`.
      have hsub : S_odd ⊆ Finset.univ.image z := by
        intro a ha
        have hodd := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ha).2
        have hpos : 0 < (Finset.univ.filter (fun j : Fin m => z j = a)).card := by
          rcases hodd with ⟨q, hq⟩; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      calc
        S_odd.card ≤ (Finset.univ.image z).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    -- Enumerate `S_odd` by `x : Fin S_odd.card → GaloisField 2 l` (injective!).
    let r := S_odd.card
    have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
    have hr_le : r ≤ 4 * k := hS_card.trans hm
    let eS : Fin r ≃ {a : GaloisField 2 l // a ∈ S_odd} := (Fintype.equivFinOfCardEq (by simp [r])).symm
    let x : Fin r → GaloisField 2 l := fun i => (eS i).1
    have hx_inj : Function.Injective x := fun i₁ i₂ h => eS.injective (Subtype.ext h)
    let g : (Fin (4 * k) → GaloisField 2 l) → (Fin r → ZMod 2) :=
      fun c i => galoisBitCoord hl (polyEval c (x i))
    have hprod_eq : ∀ c, (∏ a ∈ S_odd, polySign hl c a) =
        ∏ i : Fin r, (if g c i = 0 then (1 : ℝ) else -1) := by
      intro c
      rw [← Finset.prod_coe_sort S_odd, ← Equiv.prod_comp eS]
      rfl
    simp_rw [hprod_eq]
    rw [← probExpect_map g _ (fun b => ∏ i : Fin r, if b i = 0 then (1 : ℝ) else -1)]
    rw [poly_4k_wise_independent hl hr_le x hx_inj]
    rw [probExpect_prodPi_prod _ (fun _ b => if b = 0 then (1 : ℝ) else -1)]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r)) ?_
    simp only [probExpect, ProbDistribution.uniform_def, ZMod.card 2, Finset.card_univ]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    norm_num

end PolyHash

end WUP.LowerBounds
