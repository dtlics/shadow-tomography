import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import WUP.Foundations
import WUP.LowerBounds.Core
import WUP.ADAPTGradients.Identities

/-!
# ADAPT-VQE Residual Amplification, Common Suffix & Phase Calibration
(WUP.ADAPTGradients.ResidualAmp)

Imports and re-exports WUP.ADAPTGradients.Identities (Sections 0-2) and proves Section 3
from Appendix L (app_extensions.tex L.1, L.3):

- grad_residual_norm_identity (eq:grad-residual, ‖C‖_1 = Δ_H)
- grad_common_suffix_identity (eq:grad-common) & grad_continuous_evolution_deriv
- grover_residual_aa_identity (eq:block-enc-split, eq:phi-aa-identity)
- calibration_ratio_deriv_bound (|R'(u)| < 40, |f̃ - f| ≤ τ/16) &
  grover_qpe_calibration ([BHMT02, Thm. 11] via QPE unitary + Fejér kernel + lem_median_amp)
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.LowerBounds
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 3: Residual Amplification, Common Suffix & Phase Calibration (`app_extensions.tex` L.1, L.3) -/

section ResidualAmplificationAndCalibration

/-! ### Vector Inner Product, Rank-One Projectors & Exact Rank-2 Trace Norm -/

/-- Complex Euclidean inner product `⟨u, v⟩ = ∑_x u_x^* v_x` (conjugate-linear in the first arg). -/
def vecInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ x : α, star (u x) * v x

/-- Squared Euclidean norm `‖u‖^2 = ∑_x ‖u_x‖^2`. -/
def vecNormSq {α : Type*} [Fintype α] (u : α → ℂ) : ℝ :=
  ∑ x : α, ‖u x‖ ^ 2

/-- Euclidean norm `‖u‖ = √(∑_x ‖u_x‖^2)`. -/
def vecNorm {α : Type*} [Fintype α] (u : α → ℂ) : ℝ :=
  Real.sqrt (vecNormSq u)

/-- Outer product `|u⟩⟨v|`. -/
def rankOneMat {α : Type*} (u v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y => u x * star (v y)

lemma vecNormSq_nonneg {α : Type*} [Fintype α] (u : α → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {α : Type*} [Fintype α] (u : α → ℂ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {α : Type*} [Fintype α] (u : α → ℂ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

lemma vecInner_self_eq_ofReal {α : Type*} [Fintype α] (u : α → ℂ) :
    vecInner u u = (vecNormSq u : ℂ) := by
  unfold vecInner vecNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma vecInner_conj {α : Type*} [Fintype α] (u v : α → ℂ) :
    star (vecInner u v) = vecInner v u := by
  unfold vecInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul, star_star]

lemma vecInner_zero_left {α : Type*} [Fintype α] (v : α → ℂ) : vecInner 0 v = 0 := by
  simp [vecInner]

lemma vecInner_zero_right {α : Type*} [Fintype α] (u : α → ℂ) : vecInner u 0 = 0 := by
  simp [vecInner]

lemma vecInner_add_left {α : Type*} [Fintype α] (u₁ u₂ v : α → ℂ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  simp [vecInner, add_mul, Finset.sum_add_distrib]

lemma vecInner_add_right {α : Type*} [Fintype α] (u v₁ v₂ : α → ℂ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  simp [vecInner, mul_add, Finset.sum_add_distrib]

lemma vecInner_sub_left {α : Type*} [Fintype α] (u₁ u₂ v : α → ℂ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by
  simp [vecInner, sub_mul, Finset.sum_sub_distrib]

lemma vecInner_sub_right {α : Type*} [Fintype α] (u v₁ v₂ : α → ℂ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by
  simp [vecInner, mul_sub, Finset.sum_sub_distrib]

lemma vecInner_smul_left {α : Type*} [Fintype α] (c : ℂ) (u v : α → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma vecInner_smul_right {α : Type*} [Fintype α] (c : ℂ) (u v : α → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma vecInner_mulVec_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (u : β → ℂ) (v : α → ℂ) :
    vecInner (A *ᵥ u) v = vecInner u (Aᴴ *ᵥ v) := by
  unfold vecInner
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

lemma vecInner_herm_self_im {α : Type*} [Fintype α]
    (H : HermitianMat α ℂ) (u : α → ℂ) :
    (vecInner u (H.mat *ᵥ u)).im = 0 := by
  have hconj : star (vecInner u (H.mat *ᵥ u)) = vecInner u (H.mat *ᵥ u) := by
    rw [vecInner_conj, vecInner_mulVec_left, H.H.eq]
  have him : -(vecInner u (H.mat *ᵥ u)).im = (vecInner u (H.mat *ᵥ u)).im := by
    have := congrArg Complex.im hconj
    simpa [Complex.star_def] using this
  linarith

lemma vecNormSq_ket {α : Type*} [Fintype α] [DecidableEq α] (ψ : Ket α) : vecNormSq ψ.vec = 1 := by
  have htr : ((MState.pure ψ).m.trace).re = 1 := by
    simp [(MState.pure ψ).tr']
  unfold vecNormSq
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag_apply, MState.pure_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ‖ψ.vec x‖ ^ 2 = (ψ.vec x * star (ψ.vec x)).re
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma vecNorm_ket {α : Type*} [Fintype α] [DecidableEq α] (ψ : Ket α) : vecNorm ψ.vec = 1 := by
  rw [vecNorm, vecNormSq_ket, Real.sqrt_one]

lemma vecNormSq_eq_zero_iff {α : Type*} [Fintype α] (u : α → ℂ) :
    vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext x
    have hx : ‖u x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖u y‖)).mp h x (Finset.mem_univ x)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro rfl; simp [vecNormSq]

lemma vecNormSq_smul {α : Type*} [Fintype α] (c : ℂ) (u : α → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma vecNormSq_add_orthog {α : Type*} [Fintype α] {u v : α → ℂ} (huv : vecInner u v = 0) :
    vecNormSq (u + v) = vecNormSq u + vecNormSq v := by
  have hvu : vecInner v u = 0 := by rw [← vecInner_conj, huv, star_zero]
  have h := vecInner_self_eq_ofReal (u + v)
  rw [vecInner_add_left, vecInner_add_right, vecInner_add_right, huv, hvu,
    vecInner_self_eq_ofReal, vecInner_self_eq_ofReal] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_add] using h.symm)

lemma norm_vecInner_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    ‖vecInner u v‖ ≤ vecNorm u * vecNorm v := by
  let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
  let ev : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hin : @inner ℂ (EuclideanSpace ℂ α) _ eu ev = vecInner u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct vecInner
    refine Finset.sum_congr rfl fun x _ => by simp [eu, ev, mul_comm]
  have hnu : ‖eu‖ = vecNorm u := by
    have hsq : ‖eu‖ ^ 2 = vecNorm u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
    nlinarith [norm_nonneg eu, vecNorm_nonneg u]
  have hnv : ‖ev‖ = vecNorm v := by
    have hsq : ‖ev‖ ^ 2 = vecNorm v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
    nlinarith [norm_nonneg ev, vecNorm_nonneg v]
  rw [← hin, ← hnu, ← hnv]
  exact norm_inner_le_norm eu ev

lemma vecNorm_mulVec_le {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (u : α → ℂ) :
    vecNorm (A *ᵥ u) ≤ ‖A‖ * vecNorm u := by
  let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
  have hnu : ‖eu‖ = vecNorm u := by
    have hsq : ‖eu‖ ^ 2 = vecNorm u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
    nlinarith [norm_nonneg eu, vecNorm_nonneg u]
  have hAu : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A eu‖ = vecNorm (A *ᵥ u) := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A eu‖ ^ 2 = vecNorm (A *ᵥ u) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]
      simp [vecNormSq, eu]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A eu), vecNorm_nonneg (A *ᵥ u)]
  rw [← hAu, ← hnu, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ eu

lemma vecNormSq_unitary_mulVec {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (u : α → ℂ) :
    vecNormSq (U *ᵥ u) = vecNormSq u := by
  have hU'U : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have h : (vecNormSq (U *ᵥ u) : ℂ) = (vecNormSq u : ℂ) := by
    rw [← vecInner_self_eq_ofReal, vecInner_mulVec_left, Matrix.mulVec_mulVec, hU'U,
      Matrix.one_mulVec, vecInner_self_eq_ofReal]
  exact Complex.ofReal_injective h

lemma pure_exp_val_eq_vecInner_re {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : Ket α) (A : HermitianMat α ℂ) :
    (MState.pure ψ).exp_val A = (vecInner ψ.vec (A.mat *ᵥ ψ.vec)).re := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
    vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  change ψ.vec x * star (ψ.vec y) * A.mat y x = star (ψ.vec y) * (A.mat y x * ψ.vec x)
  ring

lemma rankOneMat_conjTranspose {α : Type*} (u v : α → ℂ) :
    (rankOneMat u v)ᴴ = rankOneMat v u := by
  ext x y
  simp [rankOneMat, Matrix.conjTranspose_apply, star_mul]

lemma rankOneMat_mulVec {α : Type*} [Fintype α] (u v w : α → ℂ) :
    rankOneMat u v *ᵥ w = vecInner v w • u := by
  funext x
  simp only [Matrix.mulVec, dotProduct, rankOneMat, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, vecInner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma rankOneMat_mul {α : Type*} [Fintype α] (u₁ v₁ u₂ v₂ : α → ℂ) :
    rankOneMat u₁ v₁ * rankOneMat u₂ v₂ = vecInner v₁ u₂ • rankOneMat u₁ v₂ := by
  ext x y
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    vecInner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

lemma rankOneMat_trace {α : Type*} [Fintype α] (u v : α → ℂ) :
    (rankOneMat u v).trace = vecInner v u := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneMat, Matrix.of_apply, vecInner]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Rank-one Hermitian positive semidefinite operator `|u⟩⟨u|`. -/
def rankOneHerm {α : Type*} (u : α → ℂ) : HermitianMat α ℂ :=
  ⟨rankOneMat u u, rankOneMat_conjTranspose u u⟩

lemma rankOneHerm_mat {α : Type*} (u : α → ℂ) : (rankOneHerm u).mat = rankOneMat u u := rfl

lemma rankOneHerm_nonneg {α : Type*} [Fintype α] (u : α → ℂ) : 0 ≤ rankOneHerm u := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rankOneMat_conjTranspose u u, fun x => ?_⟩
  have h : star x ⬝ᵥ (rankOneMat u u *ᵥ x) = ((‖vecInner u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [rankOneMat_mulVec]
    change vecInner x (vecInner u x • u) = _
    rw [vecInner_smul_right, ← vecInner_conj u x, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [rankOneHerm_mat, h]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

lemma rankOneHerm_trace {α : Type*} [Fintype α] (u : α → ℂ) :
    (rankOneHerm u).trace = vecNormSq u := by
  rw [HermitianMat.trace_eq_re_trace, rankOneHerm_mat, rankOneMat_trace,
    vecInner_self_eq_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

lemma rankOneHerm_orthog_sum_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {u v : α → ℂ} (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) (huv : vecInner u v = 0) :
    rankOneHerm u + rankOneHerm v ≤ (1 : HermitianMat α ℂ) := by
  rw [← sub_nonneg, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(1 - (rankOneHerm u + rankOneHerm v)).H, fun x => ?_⟩
  let w : α → ℂ := x - vecInner u x • u - vecInner v x • v
  have hvu : vecInner v u = 0 := by rw [← vecInner_conj, huv, star_zero]
  have huu : vecInner u u = 1 := by rw [vecInner_self_eq_ofReal, hu, Complex.ofReal_one]
  have hvv : vecInner v v = 1 := by rw [vecInner_self_eq_ofReal, hv, Complex.ofReal_one]
  have hwu : vecInner u w = 0 := by
    simp only [w, vecInner_sub_right, vecInner_smul_right, huu, huv, mul_one, mul_zero, sub_self]
  have hwv : vecInner v w = 0 := by
    simp only [w, vecInner_sub_right, vecInner_smul_right, hvu, hvv, mul_zero, sub_zero, mul_one, sub_self]
  have hww : vecInner w w = vecInner x x - star (vecInner u x) * vecInner u x -
      star (vecInner v x) * vecInner v x := by
    have h1 : vecInner w w = vecInner x w := by
      simp only [w, vecInner_sub_left, vecInner_smul_left]
      rw [hwu, hwv]; ring
    rw [h1]
    simp only [w, vecInner_sub_right, vecInner_smul_right]
    rw [← vecInner_conj u x, ← vecInner_conj v x]
    ring
  have hdot : star x ⬝ᵥ ((1 - (rankOneHerm u + rankOneHerm v)).mat *ᵥ x) = (vecNormSq w : ℂ) := by
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_one, rankOneHerm_mat,
      Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, rankOneMat_mulVec]
    change vecInner x (x - (vecInner u x • u + vecInner v x • v)) = _
    rw [vecInner_sub_right, vecInner_add_right, vecInner_smul_right, vecInner_smul_right,
      ← vecInner_conj u x, ← vecInner_conj v x, ← vecInner_self_eq_ofReal w, hww]
    ring
  rw [hdot]
  exact Complex.zero_le_real.mpr (vecNormSq_nonneg w)

/-- **Exact Rank-2 Orthogonal Trace-Norm Formula:**
    For orthonormal vectors `v₁, v₂` and `s ≥ 0`, `‖s (|v₁⟩⟨v₁| - |v₂⟩⟨v₂|)‖_1 = 2 s`. -/
lemma traceNorm_rank2_orthog {α : Type*} [Fintype α] [DecidableEq α]
    {v₁ v₂ : α → ℂ} (hv₁ : vecNormSq v₁ = 1) (hv₂ : vecNormSq v₂ = 1) (h12 : vecInner v₁ v₂ = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    ((s • (rankOneHerm v₁ - rankOneHerm v₂)).mat).traceNorm = 2 * s := by
  let C : HermitianMat α ℂ := s • (rankOneHerm v₁ - rankOneHerm v₂)
  have hup : C.mat.traceNorm ≤ 2 * s := by
    have hsplit : C.mat = (s • rankOneHerm v₁).mat + -((s • rankOneHerm v₂).mat) := by
      simp [C, HermitianMat.mat_smul, smul_sub, sub_eq_add_neg]
    have hp1 : (s • rankOneHerm v₁).mat.PosSemidef :=
      HermitianMat.zero_le_iff.mp (smul_nonneg hs (rankOneHerm_nonneg v₁))
    have hp2 : (s • rankOneHerm v₂).mat.PosSemidef :=
      HermitianMat.zero_le_iff.mp (smul_nonneg hs (rankOneHerm_nonneg v₂))
    have ht1 : (s • rankOneHerm v₁).mat.traceNorm = s := by
      have hre : (s • rankOneHerm v₁).mat.traceNorm = ((s • rankOneHerm v₁).mat.trace).re := by
        simpa using congrArg Complex.re hp1.traceNorm_eq_trace
      rw [hre]
      have htr : ((s • rankOneHerm v₁).mat.trace).re = (s • rankOneHerm v₁).trace := by
        rw [HermitianMat.trace_eq_re_trace]; rfl
      rw [htr, HermitianMat.trace_smul, rankOneHerm_trace, hv₁, mul_one]
    have ht2 : (s • rankOneHerm v₂).mat.traceNorm = s := by
      have hre : (s • rankOneHerm v₂).mat.traceNorm = ((s • rankOneHerm v₂).mat.trace).re := by
        simpa using congrArg Complex.re hp2.traceNorm_eq_trace
      rw [hre]
      have htr : ((s • rankOneHerm v₂).mat.trace).re = (s • rankOneHerm v₂).trace := by
        rw [HermitianMat.trace_eq_re_trace]; rfl
      rw [htr, HermitianMat.trace_smul, rankOneHerm_trace, hv₂, mul_one]
    calc C.mat.traceNorm
        = ((s • rankOneHerm v₁).mat + -((s • rankOneHerm v₂).mat)).traceNorm := by rw [hsplit]
      _ ≤ (s • rankOneHerm v₁).mat.traceNorm + (-((s • rankOneHerm v₂).mat)).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = (s • rankOneHerm v₁).mat.traceNorm + (s • rankOneHerm v₂).mat.traceNorm := by
          rw [Matrix.traceNorm_neg]
      _ = 2 * s := by rw [ht1, ht2]; ring
  have hlo : 2 * s ≤ C.mat.traceNorm := by
    let E : Fin 3 → HermitianMat α ℂ := fun k =>
      match k with
      | ⟨0, _⟩ => rankOneHerm v₁
      | ⟨1, _⟩ => rankOneHerm v₂
      | ⟨2, _⟩ => 1 - (rankOneHerm v₁ + rankOneHerm v₂)
    have hE_nn : ∀ k : Fin 3, 0 ≤ E k := by
      intro k; fin_cases k
      · exact rankOneHerm_nonneg v₁
      · exact rankOneHerm_nonneg v₂
      · exact sub_nonneg.mpr (rankOneHerm_orthog_sum_le_one hv₁ hv₂ h12)
    have hE_sum : ∑ k : Fin 3, E k = 1 := by
      rw [Fin.sum_univ_three]
      dsimp only [E]
      abel
    have hbound := povm_sum_abs_inner_le_traceNorm C E hE_nn hE_sum
    have hinner_rk : ∀ u w : α → ℂ, ⟪rankOneHerm u, rankOneHerm w⟫ = ‖vecInner u w‖ ^ 2 := by
      intro u w
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, rankOneHerm_mat, rankOneHerm_mat,
        rankOneMat_mul, Matrix.trace_smul, rankOneMat_trace, smul_eq_mul,
        ← vecInner_conj u w, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h11 : ⟪rankOneHerm v₁, rankOneHerm v₁⟫ = 1 := by
      rw [hinner_rk, vecInner_self_eq_ofReal, hv₁]; simp
    have h22 : ⟪rankOneHerm v₂, rankOneHerm v₂⟫ = 1 := by
      rw [hinner_rk, vecInner_self_eq_ofReal, hv₂]; simp
    have h12' : ⟪rankOneHerm v₁, rankOneHerm v₂⟫ = 0 := by rw [hinner_rk, h12]; simp
    have h21' : ⟪rankOneHerm v₂, rankOneHerm v₁⟫ = 0 := by rw [real_inner_comm, h12']
    have hE0 : ⟪C, E 0⟫ = s := by
      dsimp only [C, E]
      rw [real_inner_smul_left, inner_sub_left, h11, h21']; ring
    have hE1 : ⟪C, E 1⟫ = -s := by
      dsimp only [C, E]
      rw [real_inner_smul_left, inner_sub_left, h12', h22]; ring
    have hsum_ge : 2 * s ≤ ∑ k : Fin 3, |⟪C, E k⟫| := by
      rw [Fin.sum_univ_three, hE0, hE1, abs_neg, abs_of_nonneg hs]
      linarith [abs_nonneg ⟪C, E 2⟫]
    exact hsum_ge.trans hbound
  exact le_antisymm hup hlo

/-! ### Residual Norm Identity (`eq:grad-residual`, `app_extensions.tex:21-38`) -/

/-- Optimal flagged residual state `|Φ_*⟩ = (|0⟩|ψ⟩ + |1⟩|ẑ⟩) / √2` attaining scale `Δ_H`. -/
def optimalResidualFlagKet {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (hΔ : 0 < vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)) :
    Ket (Qubit × d) :=
  let E := (MState.pure ψ).exp_val H
  let z := (H.mat - (E : ℂ) • 1) *ᵥ ψ.vec
  let Δ := vecNorm z
  let zhat : d → ℂ := ((Δ⁻¹ : ℝ) : ℂ) • z
  ⟨fun p =>
    if p.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec p.2
    else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zhat p.2, by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hnorm_s : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hzhat_norm : vecNormSq zhat = 1 := by
      rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hΔ.le), inv_pow, ← vecNorm_sq z]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hΔ.ne')
    have h0 : ∑ x : d, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec x‖ ^ 2 = 1 / 2 := by
      simp_rw [norm_mul, mul_pow, hnorm_s, ← Finset.mul_sum]
      change (1 / 2 : ℝ) * vecNormSq ψ.vec = 1 / 2
      rw [vecNormSq_ket, mul_one]
    have h1 : ∑ x : d, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zhat x‖ ^ 2 = 1 / 2 := by
      simp_rw [norm_mul, mul_pow, hnorm_s, ← Finset.mul_sum]
      change (1 / 2 : ℝ) * vecNormSq zhat = 1 / 2
      rw [hzhat_norm, mul_one]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h0, h1]
    norm_num⟩

/-- **Residual Norm & Optimal Scale Identity (`eq:grad-residual`, `app_extensions.tex:21-38`):**
    For any Hermitian `H` and pure state `ρ = |ψ⟩⟨ψ|` with `E = ⟨H⟩_ψ`, residual vector
    `|z⟩ = (H - E I)|ψ⟩`, and standard deviation `Δ_H = ‖|z⟩‖`:
    1. `⟨ψ|z⟩ = 0` and `Δ_H^2 = ⟨H^2⟩_ψ - E^2`.
    2. For every Hermitian `D`, `g(D) = -Im ⟨ψ|D|z⟩`.
    3. `|g(D)| ≤ ‖D‖ * Δ_H` for all Hermitian `D`, attained by an explicit Hermitian contraction
       `D_*` (`‖D_*‖ ≤ 1`) whenever `Δ_H > 0`, and `‖C‖_1 = Δ_H` for `C = (i/2)[H, ρ]`.
    4. Whenever `Δ_H > 0`, `|Φ_*⟩ = (|0⟩|ψ⟩ + |1⟩|ẑ⟩)/√2` attains `Tr(|Φ_*⟩⟨Φ_*|(-Y ⊗ D)) = g(D) / Δ_H`. -/
theorem grad_residual_norm_identity {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) :
    let ρ := MState.pure ψ
    let E := ρ.exp_val H
    let z := (H.mat - (E : ℂ) • 1) *ᵥ ψ.vec
    let Δ := vecNorm z
    (vecInner ψ.vec z = 0 ∧ Δ ^ 2 = ρ.exp_val (H ^ 2) - E ^ 2) ∧
    (∀ D : HermitianMat d ℂ, gradDir H ρ D = -Complex.im (vecInner ψ.vec (D.mat *ᵥ z))) ∧
    ((∀ D : HermitianMat d ℂ, |gradDir H ρ D| ≤ ‖D.mat‖ * Δ) ∧
     (0 < Δ → ∃ Dstar : HermitianMat d ℂ, ‖Dstar.mat‖ ≤ 1 ∧ gradDir H ρ Dstar = Δ) ∧
     (gradCommOp H ρ).mat.traceNorm = Δ) ∧
    (∀ hΔ : 0 < Δ, ∀ D : HermitianMat d ℂ,
      (MState.pure (optimalResidualFlagKet H ψ hΔ)).exp_val (negYFlagOp D) = gradDir H ρ D / Δ) := by
  intro ρ E z Δ
  have hE_eq : vecInner ψ.vec (H.mat *ᵥ ψ.vec) = (E : ℂ) := by
    have hre : (vecInner ψ.vec (H.mat *ᵥ ψ.vec)).re = E := (pure_exp_val_eq_vecInner_re ψ H).symm
    have him : (vecInner ψ.vec (H.mat *ᵥ ψ.vec)).im = 0 := vecInner_herm_self_im H ψ.vec
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hψψ : vecInner ψ.vec ψ.vec = 1 := by
    rw [vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one]
  have horth : vecInner ψ.vec z = 0 := by
    dsimp only [z]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
      vecInner_smul_right, hE_eq, hψψ, mul_one, sub_self]
  have hvar : Δ ^ 2 = ρ.exp_val (H ^ 2) - E ^ 2 := by
    rw [vecNorm_sq]
    have hH2 : (H ^ 2).mat = H.mat * H.mat := by rw [HermitianMat.mat_pow, sq]
    have hzz : (vecNormSq z : ℂ) = ((ρ.exp_val (H ^ 2) - E ^ 2 : ℝ) : ℂ) := by
      rw [← vecInner_self_eq_ofReal]
      have h1 : vecInner z z = vecInner (H.mat *ᵥ ψ.vec) (H.mat *ᵥ ψ.vec) - (E : ℂ) * (E : ℂ) := by
        have hsub : z = H.mat *ᵥ ψ.vec - (E : ℂ) • ψ.vec := by
          simp [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hsub, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
          vecInner_smul_left, vecInner_smul_right, vecInner_smul_right, vecInner_smul_left,
          hψψ, hE_eq, ← vecInner_conj ψ.vec (H.mat *ᵥ ψ.vec), hE_eq]
        simp only [Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h1, vecInner_mulVec_left, H.H.eq, Matrix.mulVec_mulVec, ← hH2]
      have hre2 : vecInner ψ.vec ((H ^ 2).mat *ᵥ ψ.vec) = (ρ.exp_val (H ^ 2) : ℂ) := by
        have hre_H2 : (vecInner ψ.vec ((H ^ 2).mat *ᵥ ψ.vec)).re = ρ.exp_val (H ^ 2) :=
          (pure_exp_val_eq_vecInner_re ψ (H ^ 2)).symm
        have him_H2 : (vecInner ψ.vec ((H ^ 2).mat *ᵥ ψ.vec)).im = 0 :=
          vecInner_herm_self_im (H ^ 2) ψ.vec
        exact Complex.ext (by rw [Complex.ofReal_re]; exact hre_H2)
          (by rw [Complex.ofReal_im]; exact him_H2)
      rw [hre2]
      push_cast; ring
    exact Complex.ofReal_injective hzz
  have hgrad : ∀ D : HermitianMat d ℂ, gradDir H ρ D = -Complex.im (vecInner ψ.vec (D.mat *ᵥ z)) := by
    intro D
    unfold gradDir
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      hermCommutator_mat]
    have htr_sub : (ρ.m * ((Complex.I / 2 : ℂ) • (D.mat * H.mat - H.mat * D.mat))).trace =
        (Complex.I / 2 : ℂ) * (vecInner ψ.vec ((D.mat * H.mat) *ᵥ ψ.vec) -
          vecInner ψ.vec ((H.mat * D.mat) *ᵥ ψ.vec)) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
      congr 1
      have htr_op : ∀ A : Matrix d d ℂ, (ρ.m * A).trace = vecInner ψ.vec (A *ᵥ ψ.vec) := by
        intro A
        simp only [ρ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
          vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        change ψ.vec x * star (ψ.vec y) * A y x = star (ψ.vec y) * (A y x * ψ.vec x)
        ring
      rw [htr_op, htr_op]
    rw [htr_sub]
    have hconj : vecInner ψ.vec ((H.mat * D.mat) *ᵥ ψ.vec) =
        star (vecInner ψ.vec ((D.mat * H.mat) *ᵥ ψ.vec)) := by
      rw [vecInner_conj, vecInner_mulVec_left, Matrix.conjTranspose_mul, H.H.eq, D.H.eq]
    rw [hconj]
    set w := vecInner ψ.vec ((D.mat * H.mat) *ᵥ ψ.vec)
    have hre : ((Complex.I / 2 : ℂ) * (w - star w)).re = -w.im := by
      have : w - star w = (2 * w.im : ℝ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [this]
      have hsimp : (Complex.I / 2 : ℂ) * ((2 * w.im : ℝ) * Complex.I) = ((-w.im : ℝ) : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (w.im : ℂ) * hI2
      rw [hsimp, Complex.ofReal_re]
    rw [hre]
    have hDH : w = vecInner ψ.vec (D.mat *ᵥ z) + (E : ℂ) * vecInner ψ.vec (D.mat *ᵥ ψ.vec) := by
      have hz_eq : H.mat *ᵥ ψ.vec = z + (E : ℂ) • ψ.vec := by
        simp [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      dsimp only [w]
      rw [← Matrix.mulVec_mulVec, hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul,
        vecInner_add_right, vecInner_smul_right]
    rw [hDH, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      vecInner_herm_self_im D ψ.vec, mul_zero, zero_mul, add_zero, add_zero]
  have hle : ∀ D : HermitianMat d ℂ, |gradDir H ρ D| ≤ ‖D.mat‖ * Δ := by
    intro D
    rw [hgrad D, abs_neg]
    calc |Complex.im (vecInner ψ.vec (D.mat *ᵥ z))|
        ≤ ‖vecInner ψ.vec (D.mat *ᵥ z)‖ := Complex.abs_im_le_norm _
      _ ≤ vecNorm ψ.vec * vecNorm (D.mat *ᵥ z) := norm_vecInner_le _ _
      _ = vecNorm (D.mat *ᵥ z) := by rw [vecNorm_ket, one_mul]
      _ ≤ ‖D.mat‖ * Δ := vecNorm_mulVec_le D.mat z
  have hattain : 0 < Δ → ∃ Dstar : HermitianMat d ℂ, ‖Dstar.mat‖ ≤ 1 ∧ gradDir H ρ Dstar = Δ := by
    intro hΔ
    let zhat : d → ℂ := ((Δ⁻¹ : ℝ) : ℂ) • z
    have hzhat_norm : vecNormSq zhat = 1 := by
      rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hΔ.le), inv_pow, ← vecNorm_sq z]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hΔ.ne')
    have hzhat_orth : vecInner ψ.vec zhat = 0 := by
      rw [vecInner_smul_right, horth, mul_zero]
    have hzhat_orth' : vecInner zhat ψ.vec = 0 := by
      rw [← vecInner_conj, hzhat_orth, star_zero]
    let Dmat : Matrix d d ℂ := (-Complex.I) • (rankOneMat ψ.vec zhat - rankOneMat zhat ψ.vec)
    have hDH : Dmat.IsHermitian := by
      ext x y
      simp only [Dmat, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
        rankOneMat, Matrix.of_apply, smul_eq_mul, star_mul, star_sub, star_neg,
        Complex.star_def, Complex.conj_I, starRingEnd_self_apply]
      ring
    let Dstar : HermitianMat d ℂ := ⟨Dmat, hDH⟩
    refine ⟨Dstar, ?_, ?_⟩
    · have hD2 : Dmatᴴ * Dmat = rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat := by
        rw [hDH.eq]
        dsimp only [Dmat]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
        simp only [Matrix.sub_mul, Matrix.mul_sub, rankOneMat_mul, hzhat_orth, hzhat_orth',
          hψψ, vecInner_self_eq_ofReal zhat, hzhat_norm, Complex.ofReal_one, zero_smul, one_smul]
        abel
      have hnorm_sq : ‖Dstar.mat‖ ^ 2 ≤ 1 := by
        rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
        change ‖Dmatᴴ * Dmat‖ ≤ 1
        rw [hD2, Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat) x‖ ^ 2 ≤
            ‖x‖ ^ 2 := by
          have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat) x‖ ^ 2 =
              vecNormSq ((rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat) *ᵥ x.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq]; rfl
          have h2 : ‖x‖ ^ 2 = vecNormSq x.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
          rw [h1, h2, Matrix.add_mulVec, rankOneMat_mulVec, rankOneMat_mulVec]
          have horth_sum : vecInner (vecInner ψ.vec x.ofLp • ψ.vec) (vecInner zhat x.ofLp • zhat) = 0 := by
            rw [vecInner_smul_left, vecInner_smul_right, hzhat_orth, mul_zero, mul_zero]
          rw [vecNormSq_add_orthog horth_sum, vecNormSq_smul, vecNormSq_smul,
            vecNormSq_ket, hzhat_norm, mul_one, mul_one]
          have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr
              (rankOneHerm_orthog_sum_le_one (vecNormSq_ket ψ) hzhat_norm hzhat_orth)))).2 x.ofLp
          have hval : star x.ofLp ⬝ᵥ ((1 - (rankOneHerm ψ.vec + rankOneHerm zhat)).mat *ᵥ x.ofLp) =
              ((vecNormSq x.ofLp - (‖vecInner ψ.vec x.ofLp‖ ^ 2 + ‖vecInner zhat x.ofLp‖ ^ 2) : ℝ) : ℂ) := by
            simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_one,
              rankOneHerm_mat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
              rankOneMat_mulVec]
            change vecInner x.ofLp (x.ofLp - (vecInner ψ.vec x.ofLp • ψ.vec + vecInner zhat x.ofLp • zhat)) = _
            rw [vecInner_sub_right, vecInner_add_right, vecInner_smul_right, vecInner_smul_right,
              vecInner_self_eq_ofReal, ← vecInner_conj ψ.vec x.ofLp, ← vecInner_conj zhat x.ofLp,
              Complex.star_def, Complex.mul_conj, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
            push_cast; ring
          rw [hval] at hpsd
          have hreal := Complex.zero_le_real.mp hpsd
          linarith
        have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat) x‖ ≤ ‖x‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMat ψ.vec ψ.vec + rankOneMat zhat zhat) x), norm_nonneg x]
        exact hle_n
      nlinarith [norm_nonneg Dstar.mat]
    · rw [hgrad Dstar]
      have hDz : Dstar.mat *ᵥ z = ((-Complex.I) * (Δ : ℂ)) • ψ.vec := by
        change ((-Complex.I) • (rankOneMat ψ.vec zhat - rankOneMat zhat ψ.vec)) *ᵥ z = _
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, rankOneMat_mulVec, rankOneMat_mulVec,
          horth, zero_smul, sub_zero, smul_smul]
        congr 1
        have hzz : vecInner zhat z = (Δ : ℂ) := by
          dsimp only [zhat]
          rw [vecInner_smul_left, vecInner_self_eq_ofReal, Complex.star_def, Complex.conj_ofReal,
            ← vecNorm_sq z]
          change ((Δ⁻¹ : ℝ) : ℂ) * ((Δ ^ 2 : ℝ) : ℂ) = (Δ : ℂ)
          have hΔC : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
          push_cast; field_simp [hΔC]
        rw [hzz]
      rw [hDz, vecInner_smul_right, hψψ, mul_one]
      simp
  have htrNorm : (gradCommOp H ρ).mat.traceNorm = Δ := by
    have hC_rank2 : (gradCommOp H ρ).mat = (Complex.I / 2 : ℂ) • (rankOneMat z ψ.vec - rankOneMat ψ.vec z) := by
      unfold gradCommOp
      rw [hermCommutator_mat]
      have hHρ : H.mat * ρ.m = rankOneMat (H.mat *ᵥ ψ.vec) ψ.vec := by
        ext x y
        simp only [ρ, Matrix.mul_apply, MState.pure_apply, rankOneMat, Matrix.of_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by
          change H.mat x k * (ψ.vec k * star (ψ.vec y)) = H.mat x k * ψ.vec k * star (ψ.vec y)
          ring
      have hρH : ρ.m * H.mat = rankOneMat ψ.vec (H.mat *ᵥ ψ.vec) := by
        have h1 := congrArg Matrix.conjTranspose hHρ
        rw [Matrix.conjTranspose_mul, H.H.eq, ρ.Hermitian.eq, rankOneMat_conjTranspose] at h1
        exact h1
      rw [MState.mat_M, hHρ, hρH]
      congr 1
      have hz_eq : H.mat *ᵥ ψ.vec = z + (E : ℂ) • ψ.vec := by
        simp [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext x y
      simp only [Matrix.sub_apply, rankOneMat, Matrix.of_apply, hz_eq, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    by_cases hΔ0 : Δ = 0
    · have hz0 : z = 0 := (vecNormSq_eq_zero_iff z).mp (by
        have hsq : vecNorm z ^ 2 = 0 := by change Δ ^ 2 = 0; rw [hΔ0]; norm_num
        rwa [← vecNorm_sq])
      have hC0 : (gradCommOp H ρ).mat = 0 := by
        rw [hC_rank2, hz0]
        ext x y; simp [rankOneMat]
      rw [hC0, hΔ0, Matrix.traceNorm_zero]
    · have hΔpos : 0 < Δ := lt_of_le_of_ne (vecNorm_nonneg z) (Ne.symm hΔ0)
      let zhat : d → ℂ := ((Δ⁻¹ : ℝ) : ℂ) • z
      have hzhat_norm : vecNormSq zhat = 1 := by
        rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hΔpos.le), inv_pow, ← vecNorm_sq z]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hΔpos.ne')
      have hzhat_orth : vecInner ψ.vec zhat = 0 := by rw [vecInner_smul_right, horth, mul_zero]
      have hzhat_orth' : vecInner zhat ψ.vec = 0 := by rw [← vecInner_conj, hzhat_orth, star_zero]
      let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have hs2_sq : s2 * star s2 = (1 / 2 : ℂ) := by
        dsimp only [s2]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; norm_num
      let v₁ : d → ℂ := s2 • (ψ.vec + Complex.I • zhat)
      let v₂ : d → ℂ := s2 • (ψ.vec - Complex.I • zhat)
      have hv₁ : vecNormSq v₁ = 1 := by
        have hor : vecInner ψ.vec (Complex.I • zhat) = 0 := by
          rw [vecInner_smul_right, hzhat_orth, mul_zero]
        rw [vecNormSq_smul, vecNormSq_add_orthog hor, vecNormSq_smul, vecNormSq_ket, hzhat_norm]
        simp only [Complex.norm_I, one_pow, mul_one, s2, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hv₂ : vecNormSq v₂ = 1 := by
        have hsub : v₂ = s2 • (ψ.vec + (-Complex.I) • zhat) := by
          funext x; simp only [v₂, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
        have hor : vecInner ψ.vec ((-Complex.I) • zhat) = 0 := by
          rw [vecInner_smul_right, hzhat_orth, mul_zero]
        rw [hsub, vecNormSq_smul, vecNormSq_add_orthog hor, vecNormSq_smul, vecNormSq_ket, hzhat_norm]
        simp only [norm_neg, Complex.norm_I, one_pow, mul_one, s2, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h12 : vecInner v₁ v₂ = 0 := by
        dsimp only [v₁, v₂]
        simp only [vecInner_smul_left, vecInner_smul_right, vecInner_add_left, vecInner_sub_right,
          hψψ, hzhat_orth, hzhat_orth', vecInner_self_eq_ofReal zhat, hzhat_norm,
          Complex.ofReal_one, Complex.star_def, Complex.conj_I]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (starRingEnd ℂ s2 * s2) * hI2
      have hC_eq : gradCommOp H ρ = (Δ / 2 : ℝ) • (rankOneHerm v₁ - rankOneHerm v₂) := by
        apply HermitianMat.ext_iff.mpr
        rw [hC_rank2, HermitianMat.mat_smul, HermitianMat.mat_sub, rankOneHerm_mat, rankOneHerm_mat]
        ext x y
        simp only [Matrix.smul_apply, Matrix.sub_apply, rankOneMat, Matrix.of_apply,
          Complex.real_smul, smul_eq_mul, v₁, v₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
          star_mul, star_add, star_sub, Complex.star_def, Complex.conj_I, zhat, Complex.conj_ofReal]
        have hΔC : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔpos.ne'
        have hs2' : s2 * (starRingEnd ℂ) s2 = 1 / 2 := hs2_sq
        push_cast
        have hscale : (Δ / 2 : ℂ) * ((s2 * (starRingEnd ℂ) s2) * (2 * Complex.I * ((Δ : ℂ)⁻¹ * z x * (starRingEnd ℂ) (ψ.vec y) -
            ψ.vec x * ((Δ : ℂ)⁻¹ * (starRingEnd ℂ) (z y))))) =
            Complex.I / 2 * (z x * (starRingEnd ℂ) (ψ.vec y) - ψ.vec x * (starRingEnd ℂ) (z y)) := by
          rw [hs2']
          field_simp [hΔC]
        rw [← hscale]
        ring
      rw [hC_eq, traceNorm_rank2_orthog hv₁ hv₂ h12 (by positivity)]
      ring
  refine ⟨⟨horth, hvar⟩, hgrad, ⟨hle, hattain, htrNorm⟩, ?_⟩
  intro hΔ D
  rw [pure_exp_val_eq_vecInner_re, hgrad D]
  let zhat : d → ℂ := ((Δ⁻¹ : ℝ) : ℂ) • z
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2_sq : s2 * star s2 = (1 / 2 : ℂ) := by
    dsimp only [s2]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; norm_num
  have h10 : (1 : Qubit) ≠ 0 := by decide
  have hf00 : flagNegY.mat 0 0 = 0 := by change (-pauli1Mat .Y) 0 0 = 0; simp [pauli1Mat, Qubit.Y]
  have hf01 : flagNegY.mat 0 1 = Complex.I := by change (-pauli1Mat .Y) 0 1 = Complex.I; simp [pauli1Mat, Qubit.Y]
  have hf10 : flagNegY.mat 1 0 = -Complex.I := by change (-pauli1Mat .Y) 1 0 = -Complex.I; simp [pauli1Mat, Qubit.Y]
  have hf11 : flagNegY.mat 1 1 = 0 := by change (-pauli1Mat .Y) 1 1 = 0; simp [pauli1Mat, Qubit.Y]
  have hinner : vecInner (optimalResidualFlagKet H ψ hΔ).vec
      ((negYFlagOp D).mat *ᵥ (optimalResidualFlagKet H ψ hΔ).vec) =
      ((1 / 2 : ℂ) * Complex.I) * (vecInner ψ.vec (D.mat *ᵥ zhat) - vecInner zhat (D.mat *ᵥ ψ.vec)) := by
    conv_lhs => unfold vecInner
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hmul : ∀ (b : Qubit) (x : d),
        ((negYFlagOp D).mat *ᵥ (optimalResidualFlagKet H ψ hΔ).vec) (b, x) =
        if b = 0 then (Complex.I * s2) * (D.mat *ᵥ zhat) x
        else (-Complex.I * s2) * (D.mat *ᵥ ψ.vec) x := by
      intro b x
      simp only [Matrix.mulVec, dotProduct, negYFlagOp, HermitianMat.kronecker_mat,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b
      · simp only [Fin.zero_eta, hf00, hf01, zero_mul, Finset.sum_const_zero, zero_add,
          ↓reduceIte, h10, optimalResidualFlagKet, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [s2, zhat, z, E, Δ, ρ]; ring
      · simp only [Fin.mk_one, hf10, hf11, zero_mul, Finset.sum_const_zero, add_zero,
          ↓reduceIte, h10, optimalResidualFlagKet, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [s2, zhat, z, E, Δ, ρ]; ring
    simp_rw [hmul]
    simp only [↓reduceIte, h10]
    have h0 : ∑ x : d, star ((optimalResidualFlagKet H ψ hΔ).vec (0, x)) *
        (Complex.I * s2 * (D.mat *ᵥ zhat) x) =
        ((1 / 2 : ℂ) * Complex.I) * vecInner ψ.vec (D.mat *ᵥ zhat) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (s2 * ψ.vec x) * (Complex.I * s2 * (D.mat *ᵥ zhat) x) = _
      rw [star_mul]
      calc star (ψ.vec x) * star s2 * (Complex.I * s2 * (D.mat *ᵥ zhat) x)
          = (s2 * star s2 * Complex.I) * (star (ψ.vec x) * (D.mat *ᵥ zhat) x) := by ring
        _ = (1 / 2 : ℂ) * Complex.I * (star (ψ.vec x) * (D.mat *ᵥ zhat) x) := by rw [hs2_sq]
    have h1 : ∑ x : d, star ((optimalResidualFlagKet H ψ hΔ).vec (1, x)) *
        (-Complex.I * s2 * (D.mat *ᵥ ψ.vec) x) =
        -((1 / 2 : ℂ) * Complex.I) * vecInner zhat (D.mat *ᵥ ψ.vec) := by
      unfold vecInner; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (s2 * zhat x) * (-Complex.I * s2 * (D.mat *ᵥ ψ.vec) x) = _
      rw [star_mul]
      calc star (zhat x) * star s2 * (-Complex.I * s2 * (D.mat *ᵥ ψ.vec) x)
          = -(s2 * star s2 * Complex.I) * (star (zhat x) * (D.mat *ᵥ ψ.vec) x) := by ring
        _ = -((1 / 2 : ℂ) * Complex.I) * (star (zhat x) * (D.mat *ᵥ ψ.vec) x) := by rw [hs2_sq]
    rw [h0, h1]; ring
  rw [hinner]
  have hconj : vecInner zhat (D.mat *ᵥ ψ.vec) = star (vecInner ψ.vec (D.mat *ᵥ zhat)) := by
    rw [vecInner_conj, vecInner_mulVec_left, D.H.eq]
  rw [hconj]
  set w := vecInner ψ.vec (D.mat *ᵥ zhat)
  have hw_im : (((1 / 2 : ℂ) * Complex.I) * (w - star w)).re = -w.im := by
    have hdiff : w - star w = (2 * w.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hdiff]
    have hsimp : ((1 / 2 : ℂ) * Complex.I) * ((2 * w.im : ℝ) * Complex.I) = ((-w.im : ℝ) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination (w.im : ℂ) * hI2
    rw [hsimp, Complex.ofReal_re]
  rw [hw_im]
  have hw_scale : w = ((Δ⁻¹ : ℝ) : ℂ) * vecInner ψ.vec (D.mat *ᵥ z) := by
    dsimp only [w, zhat]
    rw [Matrix.mulVec_smul, vecInner_smul_right]
  rw [hw_scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-! ### Common-Suffix Flag Identity & Continuous-Evolution Duhamel Derivative (`eq:grad-common`) -/

/-- **Common-Suffix Flag Identity (`eq:grad-common`, `app_extensions.tex:60-73`):**
    Given a flagged state `Σ` at scale `f ≥ 0` (`f Tr(Σ (-Y ⊗ D)) = g(D)`) and a suffix
    distribution `(p, V)`, applying `I ⊗ V_s†` on each draw produces the averaged flagged state
    `Σbar` satisfying `T E_s[g(V_s Q V_s†)] = T f Tr(Σbar (-Y ⊗ Q))`, and tied-parameter sums
    with `∑_j |β_j| ≤ β` have magnitude at most `β |T| Δ_H` (when `ρ = |ψ⟩⟨ψ|`). -/
theorem grad_common_suffix_identity {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    (H : HermitianMat d ℂ) (ρ : MState d) (sigmaState : MState (Qubit × d)) (f T : ℝ)
    (hSigma : ∀ D : HermitianMat d ℂ, f * sigmaState.exp_val (negYFlagOp D) = gradDir H ρ D)
    (p : ProbDistribution ι) (V : ι → Matrix d d ℂ)
    (hV : ∀ s : ι, V s ∈ Matrix.unitaryGroup d ℂ) :
    let hI_Vd : ∀ s : ι, ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V s)ᴴ) ∈
        Matrix.unitaryGroup (Qubit × d) ℂ := fun s => by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker (1 : Matrix Qubit Qubit ℂ) (V s)ᴴ,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      have hV'V : (V s)ᴴ * V s = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff').mp (hV s)
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [hV'V, Matrix.one_kronecker_one]
    let sigmaBar : MState (Qubit × d) :=
      mixMState p (fun s => unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V s)ᴴ) (hI_Vd s) sigmaState)
    ∀ Q : HermitianMat d ℂ,
      T * probExpect p (fun s => gradDir H ρ (unitaryConjHerm (V s) Q)) =
        T * f * sigmaBar.exp_val (negYFlagOp Q) := by
  intro hI_Vd sigmaBar Q
  rw [mixMState_exp_val]
  unfold probExpect
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hconj_exp :
      (unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V s)ᴴ) (hI_Vd s) sigmaState).exp_val (negYFlagOp Q) =
      sigmaState.exp_val (negYFlagOp (unitaryConjHerm (V s) Q)) := by
    rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
      HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, RCLike.re_to_complex,
      MState.mat_M, MState.mat_M, unitaryConjState_m]
    congr 1
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle,
      Matrix.conjTranspose_kronecker (1 : Matrix Qubit Qubit ℂ) (V s)ᴴ,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    simp only [negYFlagOp, HermitianMat.kronecker_mat, unitaryConjHerm_mat,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.trace_mul_comm _ _
  dsimp only
  rw [hconj_exp, ← hSigma (unitaryConjHerm (V s) Q)]
  ring

/-- **Continuous-Evolution Duhamel Derivative (`app_extensions.tex:51-66`):**
    For `K(θ) = H_0 + (θ / 2) • Q`, `U(θ) = exp(-i T K(θ)) U_ref`, `ρ(θ) = U(θ) ρ_ref U(θ)†`,
    `E(θ) = Tr(ρ(θ) H)`, suffix `V_s = exp(-i (T - s) H_0)`, and unperturbed state
    `ρ₀ = U(0) ρ_ref U(0)†`:
    `d/dθ E(θ)|_{θ=0} = ∫ s in (0 : ℝ)..T, g(V_s Q V_s†)`. -/
theorem grad_continuous_evolution_deriv {d : Type} [Fintype d] [DecidableEq d]
    (H H₀ Q : HermitianMat d ℂ) (T : ℝ)
    (U_ref : Matrix d d ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup d ℂ) (ρ_ref : MState d) :
    let K : ℝ → HermitianMat d ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q
    let U : ℝ → Matrix d d ℂ := fun θ => unitaryEvol (K θ) T * U_ref
    let hU : ∀ θ, U θ ∈ Matrix.unitaryGroup d ℂ := fun θ =>
      Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) T) hU_ref
    let ρ₀ : MState d := unitaryConjState (U 0) (hU 0) ρ_ref
    let V : ℝ → Matrix d d ℂ := fun s => unitaryEvol H₀ (T - s)
    HasDerivAt (fun θ : ℝ => (unitaryConjState (U θ) (hU θ) ρ_ref).exp_val H)
      (∫ s in (0 : ℝ)..T, gradDir H ρ₀ (unitaryConjHerm (V s) Q)) 0 := by
  intro K U hU ρ₀ V
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  -- Step 1: Differentiate `θ ↦ unitaryEvol (K θ) T` at `θ = 0` via Duhamel's integral formula.
  let I0 : Matrix d d ℂ := ∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol H₀ s
  have hcont_V : Continuous (fun s : ℝ => V s) := by
    have hd : ∀ s : ℝ, DifferentiableAt ℝ (fun u : ℝ => unitaryEvol H₀ (T - u)) s := fun s =>
      ((hasDerivAt_unitaryEvol H₀ (T - s)).scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s))).differentiableAt
    exact continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hcont_U : ∀ θ : ℝ, Continuous (fun s : ℝ => unitaryEvol (K θ) s) := fun θ =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_unitaryEvol (K θ) s).differentiableAt.continuousAt
  have hcont_integrand : ∀ θ : ℝ, Continuous (fun s : ℝ => V s * Q.mat * unitaryEvol (K θ) s) :=
    fun θ => (hcont_V.mul continuous_const).mul (hcont_U θ)
  have hduhamel : ∀ θ : ℝ,
      unitaryEvol (K θ) T - unitaryEvol H₀ T =
        ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol (K θ) s) := by
    intro θ
    let F : ℝ → Matrix d d ℂ := fun s => V s * unitaryEvol (K θ) s
    have hF_deriv : ∀ s : ℝ, HasDerivAt F
        ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • (V s * Q.mat * unitaryEvol (K θ) s)) s := by
      intro s
      have hV_deriv : HasDerivAt V (V s * (Complex.I • H₀.mat)) s := by
        have h1 := (hasDerivAt_unitaryEvol H₀ (T - s)).scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s))
        refine h1.congr_deriv ?_
        rw [Matrix.smul_mul, ← unitaryEvol_comm_H H₀ (T - s)]
        change ((0 - 1 : ℝ) : ℝ) • ((-Complex.I) • (V s * H₀.mat)) = V s * (Complex.I • H₀.mat)
        rw [zero_sub, neg_one_smul, ← neg_smul, neg_neg, Matrix.mul_smul]
      have hK_deriv := hasDerivAt_unitaryEvol (K θ) s
      refine (hV_deriv.mul hK_deriv).congr_deriv ?_
      have hK_mat : (K θ).mat = H₀.mat + ((θ / 2 : ℝ) : ℂ) • Q.mat := by
        ext x y
        simp only [K, HermitianMat.mat_add, HermitianMat.mat_smul,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hK_mat]
      ext x y
      simp only [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.mul_assoc, smul_eq_mul]
      ring
    have hint : IntervalIntegrable (fun s => (-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (V s * Q.mat * unitaryEvol (K θ) s)) MeasureTheory.volume 0 T :=
      ((continuous_const (y := (-Complex.I * ((θ / 2 : ℝ) : ℂ)))).smul (hcont_integrand θ)).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF_deriv s) hint
    rw [intervalIntegral.integral_smul] at hftc
    have hFT : F T = unitaryEvol (K θ) T := by simp [F, V]
    have hF0 : F 0 = unitaryEvol H₀ T := by simp [F, V]
    rw [hFT, hF0] at hftc
    exact hftc.symm
  have hderiv_evol : HasDerivAt (fun θ : ℝ => unitaryEvol (K θ) T) ((-Complex.I / 2 : ℂ) • I0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hK0 : K 0 = H₀ := by simp [K]
    have hI0 : I0 = ∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol (K 0) s := by simp [I0, hK0]
    have hbound : ∀ᶠ θ : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
        ‖θ⁻¹ • (unitaryEvol (K θ) T - unitaryEvol (K 0) T) - (-Complex.I / 2 : ℂ) • I0‖ ≤
          ((1 / 4 : ℝ) * |T| ^ 2 * ‖Q.mat‖ ^ 2) * |θ| := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ_ne : θ ≠ 0 := hθ
      rw [hK0, hduhamel θ]
      have hsm : θ⁻¹ • ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol (K θ) s) =
          (-Complex.I / 2 : ℂ) • ∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol (K θ) s := by
        ext x y
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        have hθC : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ_ne
        push_cast; field_simp [hθC]
      rw [hsm, hI0, ← smul_sub, ← intervalIntegral.integral_sub
        ((hcont_integrand θ).intervalIntegrable 0 T)
        ((hcont_integrand 0).intervalIntegrable 0 T)]
      have hnorm_I : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [norm_smul, hnorm_I]
      have hpt : ∀ s ∈ Set.uIoc 0 T,
          ‖V s * Q.mat * unitaryEvol (K θ) s - V s * Q.mat * unitaryEvol H₀ s‖ ≤
            |T| * (|θ| / 2) * ‖Q.mat‖ ^ 2 := by
        intro s hs
        have hs_abs : |s| ≤ |T| := by
          rcases le_total 0 T with hT | hT
          · rw [Set.uIoc_of_le hT] at hs
            rw [abs_of_pos hs.1, abs_of_nonneg hT]; exact hs.2
          · rw [Set.uIoc_of_ge hT] at hs
            rw [abs_of_nonpos hs.2, abs_of_nonpos hT]; linarith [hs.1]
        have hdiff_K : ‖(K θ).mat - H₀.mat‖ = (|θ| / 2) * ‖Q.mat‖ := by
          have : (K θ).mat - H₀.mat = ((θ / 2 : ℝ) : ℂ) • Q.mat := by
            ext x y
            simp only [K, HermitianMat.mat_add, HermitianMat.mat_smul,
              Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
              smul_eq_mul, add_sub_cancel_left]
          rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
        have hdu := duhamel_unitary_bound (K θ) H₀ s
        rw [hdiff_K] at hdu
        calc ‖V s * Q.mat * unitaryEvol (K θ) s - V s * Q.mat * unitaryEvol H₀ s‖
            = ‖V s * Q.mat * (unitaryEvol (K θ) s - unitaryEvol H₀ s)‖ := by rw [Matrix.mul_sub]
          _ ≤ ‖V s * Q.mat‖ * ‖unitaryEvol (K θ) s - unitaryEvol H₀ s‖ := norm_mul_le _ _
          _ ≤ (‖V s‖ * ‖Q.mat‖) * (|s| * ((|θ| / 2) * ‖Q.mat‖)) :=
              mul_le_mul (norm_mul_le _ _) hdu (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * ‖Q.mat‖) * (|T| * ((|θ| / 2) * ‖Q.mat‖)) := by
              have hV1 : ‖V s‖ ≤ 1 := unitaryEvol_norm_le_one H₀ (T - s)
              gcongr
          _ = |T| * (|θ| / 2) * ‖Q.mat‖ ^ 2 := by ring
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun s => V s * Q.mat * unitaryEvol (K θ) s - V s * Q.mat * unitaryEvol H₀ s)
        (C := |T| * (|θ| / 2) * ‖Q.mat‖ ^ 2)
        (by
          intro s hs
          simpa [K] using hpt s hs)
      calc (1 / 2 : ℝ) * ‖∫ s in (0 : ℝ)..T, (V s * Q.mat * unitaryEvol (K θ) s - V s * Q.mat * unitaryEvol (K 0) s)‖
          ≤ (1 / 2 : ℝ) * ((|T| * (|θ| / 2) * ‖Q.mat‖ ^ 2) * |T - 0|) := by
            gcongr
            simpa [K] using hint_bound
        _ = ((1 / 4 : ℝ) * |T| ^ 2 * ‖Q.mat‖ ^ 2) * |θ| := by
            rw [sub_zero]; ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (1 / 4 : ℝ) * |T| ^ 2 * ‖Q.mat‖ ^ 2
    have hC_nn : 0 ≤ C := by positivity
    have hδ_pos : 0 < ε / (C + 1) := div_pos hε (by linarith)
    filter_upwards [hbound, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with θ hbd hball
    rw [dist_eq_norm, zero_add]
    have hθ_lt : |θ| < ε / (C + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hball
    calc ‖θ⁻¹ • (unitaryEvol (K θ) T - unitaryEvol (K 0) T) - (-Complex.I / 2 : ℂ) • I0‖
        ≤ C * |θ| := hbd
      _ ≤ (C + 1) * |θ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg θ)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hθ_lt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- Step 2: Chain with `hasDerivAt_conj_exp_val` at `θ = 0`.
  have hderiv_U : HasDerivAt U (((-Complex.I / 2 : ℂ) • I0) * U_ref) 0 :=
    hderiv_evol.mul_const U_ref
  have hderiv_E := hasDerivAt_conj_exp_val hU hderiv_U ρ_ref H
  refine hderiv_E.congr_deriv ?_
  have hre_doub :
      ((H.mat * ((((-Complex.I / 2 : ℂ) • I0) * U_ref) * ρ_ref.m * (U 0)ᴴ +
        U 0 * ρ_ref.m * (((-Complex.I / 2 : ℂ) • I0) * U_ref)ᴴ)).trace).re =
      2 * (((((-Complex.I / 2 : ℂ) • I0) * U_ref) * ρ_ref.m * (U 0)ᴴ * H.mat).trace).re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 : (H.mat * ((((-Complex.I / 2 : ℂ) • I0) * U_ref) * ρ_ref.m * (U 0)ᴴ)).trace =
        (((((-Complex.I / 2 : ℂ) • I0) * U_ref) * ρ_ref.m * (U 0)ᴴ) * H.mat).trace :=
      Matrix.trace_mul_comm _ _
    have h2 : (H.mat * (U 0 * ρ_ref.m * (((-Complex.I / 2 : ℂ) • I0) * U_ref)ᴴ)).trace =
        star ((((((-Complex.I / 2 : ℂ) • I0) * U_ref) * ρ_ref.m * (U 0)ᴴ) * H.mat).trace) := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, H.H.eq, ρ_ref.Hermitian.eq, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, h2, Complex.star_def, Complex.conj_re]; ring
  rw [hre_doub]
  -- Step 3: Simplify `2 * Re Tr(U'(0) ρ_ref U(0)† H) = ∫ s in 0..T, g(V_s Q V_s†)`.
  have hL_eq : ((-Complex.I / 2 : ℂ) • I0) * U_ref =
      ∫ s in (0 : ℝ)..T, (-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0) := by
    have hK0 : K 0 = H₀ := by simp [K]
    have hstep : ∀ s : ℝ,
        (-Complex.I / 2 : ℂ) • (V s * Q.mat * unitaryEvol H₀ s) * U_ref =
        (-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0) := by
      intro s
      have hV'U0 : (V s)ᴴ * unitaryEvol H₀ T = unitaryEvol H₀ s := by
        dsimp only [V]
        rw [unitaryEvol_conjTranspose, ← unitaryEvol_add]
        congr 1; ring
      dsimp only [U]
      rw [hK0, Matrix.smul_mul]
      congr 1
      calc V s * Q.mat * unitaryEvol H₀ s * U_ref
          = V s * Q.mat * ((V s)ᴴ * unitaryEvol H₀ T) * U_ref := by rw [hV'U0]
        _ = (V s * Q.mat * (V s)ᴴ) * (unitaryEvol H₀ T * U_ref) := by simp only [Matrix.mul_assoc]
    have hmul_int : (∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol H₀ s) * U_ref =
        ∫ s in (0 : ℝ)..T, (V s * Q.mat * unitaryEvol H₀ s) * U_ref := by
      let Rmul : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
        (LinearMap.mulRight ℝ U_ref).toContinuousLinearMap
      have hcont0 : Continuous (fun s : ℝ => V s * Q.mat * unitaryEvol H₀ s) := by
        simpa only [hK0] using hcont_integrand 0
      exact (Rmul.intervalIntegral_comp_comm (hcont0.intervalIntegrable 0 T)).symm
    rw [Matrix.smul_mul]
    change (-Complex.I / 2 : ℂ) • ((∫ s in (0 : ℝ)..T, V s * Q.mat * unitaryEvol H₀ s) * U_ref) = _
    rw [hmul_int, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simpa only [Matrix.smul_mul] using hstep s
  rw [hL_eq]
  -- Apply linear functional `M ↦ 2 * Re Tr(M * ρ_ref.m * (U 0)ᴴ * H.mat)` inside `intervalIntegral`.
  let φ_lin : Matrix d d ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => 2 * ((M * ρ_ref.m * (U 0)ᴴ * H.mat).trace).re
      map_add' := fun M N => by
        simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]; ring
      map_smul' := fun c M => by
        simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]
        ring }
  let φ : Matrix d d ℂ →L[ℝ] ℝ := φ_lin.toContinuousLinearMap
  have hcont_f : Continuous (fun s : ℝ => (-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0)) := by
    have hVdag : Continuous (fun s : ℝ => (V s)ᴴ) := by
      have : (fun s : ℝ => (V s)ᴴ) = fun s => unitaryEvol H₀ (-(T - s)) :=
        funext fun s => unitaryEvol_conjTranspose H₀ (T - s)
      rw [this]
      refine continuous_iff_continuousAt.mpr fun s => ?_
      change ContinuousAt ((fun t => unitaryEvol H₀ t) ∘ fun u => -(T - u)) s
      exact ((hasDerivAt_unitaryEvol H₀ (-(T - s))).scomp s
        (((hasDerivAt_const s T).sub (hasDerivAt_id s)).neg)).differentiableAt.continuousAt
    exact (continuous_const (y := (-Complex.I / 2 : ℂ))).smul
      (((hcont_V.mul continuous_const).mul hVdag).mul continuous_const)
  have hcomm_φ := φ.intervalIntegral_comp_comm (hcont_f.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  change φ (∫ s in (0 : ℝ)..T, (-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0)) = _
  rw [← hcomm_φ]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only [φ]
  change 2 * ((((-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0)) * ρ_ref.m * (U 0)ᴴ * H.mat).trace).re =
    gradDir H ρ₀ (unitaryConjHerm (V s) Q)
  have hrew : ((-Complex.I / 2 : ℂ) • ((V s * Q.mat * (V s)ᴴ) * U 0)) * ρ_ref.m * (U 0)ᴴ * H.mat =
      (-Complex.I / 2 : ℂ) • ((unitaryConjHerm (V s) Q).mat * ρ₀.m * H.mat) := by
    simp only [unitaryConjHerm_mat, ρ₀, unitaryConjState_m, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hrew, Matrix.trace_smul, smul_eq_mul]
  -- `2 * Re((-i/2) Tr(D ρ₀ H)) = Re((i/2) Tr(ρ₀ (D H - H D))) = g(D)`
  set D := unitaryConjHerm (V s) Q
  have hconj_tr : (ρ₀.m * (H.mat * D.mat)).trace = star ((ρ₀.m * (D.mat * H.mat)).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      D.H.eq, H.H.eq, ρ₀.Hermitian.eq]
    exact Matrix.trace_mul_comm ρ₀.m (H.mat * D.mat)
  have hcyc : (D.mat * ρ₀.m * H.mat).trace = (ρ₀.m * (H.mat * D.mat)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm D.mat (ρ₀.m * H.mat), Matrix.mul_assoc]
  rw [hcyc, hconj_tr]
  unfold gradDir
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
    hermCommutator_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub,
    Matrix.trace_sub, hconj_tr]
  set ztr := (ρ₀.m * (D.mat * H.mat)).trace
  have h1 : 2 * ((-Complex.I / 2 : ℂ) * star ztr).re = -ztr.im := by
    simp [Complex.mul_re]; ring
  have h2 : ((Complex.I / 2 : ℂ) * (ztr - star ztr)).re = -ztr.im := by
    have hdiff : ztr - star ztr = (2 * ztr.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hdiff]
    have hsimp : (Complex.I / 2 : ℂ) * ((2 * ztr.im : ℝ) * Complex.I) = ((-ztr.im : ℝ) : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination (ztr.im : ℂ) * hI2
    rw [hsimp, Complex.ofReal_re]
  rw [h1, h2]

/-! ### Grover Residual Amplitude Amplification (`eq:block-enc-split`, `eq:phi-aa-identity`) -/

/-- Clean-block projector `P = |0^a⟩⟨0^a| ⊗ I_d` on `a × d`. -/
def cleanBlockProj (a d : Type) [DecidableEq a] [Zero a] [DecidableEq d] :
    Matrix (a × d) (a × d) ℂ :=
  Matrix.of fun p q => if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 then 1 else 0

/-- Clean-ancilla trial vector `|u⟩ = |0^a⟩ ⊗ |ψ⟩` on `a × d`. -/
def cleanStateVec {a d : Type} [DecidableEq a] [Zero a] [Fintype d] (ψ : Ket d) : a × d → ℂ :=
  fun p => if p.1 = 0 then ψ.vec p.2 else 0

/-- Residual projector `P_res = P - |u⟩⟨u|` (`eq:block-enc-split`). -/
def residualProj (a d : Type) [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d] (ψ : Ket d) :
    Matrix (a × d) (a × d) ℂ :=
  cleanBlockProj a d - rankOneMat (cleanStateVec ψ) (cleanStateVec ψ)

/-- Grover residual iterate `G = (2 |w⟩⟨w| - I)(I - 2 P_res)` (`eq:block-enc-split`). -/
def groverResidualOp {a d : Type} [Fintype a] [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d]
    (U_H : Matrix (a × d) (a × d) ℂ) (ψ : Ket d) : Matrix (a × d) (a × d) ℂ :=
  let w := U_H *ᵥ cleanStateVec ψ
  ((2 : ℂ) • rankOneMat w w - 1) * (1 - (2 : ℂ) • residualProj a d ψ)

lemma cleanStateVec_normSq {a d : Type} [Fintype a] [DecidableEq a] [Zero a] [Fintype d]
    [DecidableEq d] (ψ : Ket d) : vecNormSq (cleanStateVec (a := a) ψ) = 1 := by
  unfold vecNormSq cleanStateVec
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : a)]
  · simp only [↓reduceIte]; exact vecNormSq_ket ψ
  · intro x _ hx; simp [hx]
  · simp

lemma cleanBlockProj_herm {a d : Type} [DecidableEq a] [Zero a] [DecidableEq d] :
    (cleanBlockProj a d)ᴴ = cleanBlockProj a d := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.conjTranspose_apply, cleanBlockProj, Matrix.of_apply]
  by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0 <;> by_cases hx : x₁ = x₂ <;>
    simp [h1, h2, hx, eq_comm]

lemma cleanBlockProj_sq {a d : Type} [Fintype a] [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d] :
    cleanBlockProj a d * cleanBlockProj a d = cleanBlockProj a d := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, cleanBlockProj, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h1 : a₁ = 0
  · subst h1
    rw [Finset.sum_eq_single (0 : a)]
    · rw [Finset.sum_eq_single x₁]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun z _ => by simp [hb]
    · simp
  · simp only [h1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

lemma cleanBlockProj_mul_rankOne_u {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] (ψ : Ket d) :
    cleanBlockProj a d * rankOneMat (cleanStateVec ψ) (cleanStateVec ψ) =
      rankOneMat (cleanStateVec ψ) (cleanStateVec ψ) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, cleanBlockProj, rankOneMat, cleanStateVec, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases h1 : a₁ = 0
  · subst h1
    rw [Finset.sum_eq_single (0 : a)]
    · rw [Finset.sum_eq_single x₁]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun z _ => by simp [hb]
    · simp
  · simp [h1]

lemma rankOne_u_mul_cleanBlockProj {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] (ψ : Ket d) :
    rankOneMat (cleanStateVec ψ) (cleanStateVec ψ) * cleanBlockProj a d =
      rankOneMat (cleanStateVec ψ) (cleanStateVec ψ) := by
  have h := congrArg Matrix.conjTranspose (cleanBlockProj_mul_rankOne_u (a := a) ψ)
  rw [Matrix.conjTranspose_mul, rankOneMat_conjTranspose, cleanBlockProj_herm] at h
  exact h

lemma residualProj_herm {a d : Type} [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d] (ψ : Ket d) :
    (residualProj a d ψ)ᴴ = residualProj a d ψ := by
  unfold residualProj
  rw [Matrix.conjTranspose_sub, cleanBlockProj_herm, rankOneMat_conjTranspose]

lemma residualProj_sq {a d : Type} [Fintype a] [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d]
    (ψ : Ket d) : residualProj a d ψ * residualProj a d ψ = residualProj a d ψ := by
  unfold residualProj
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, cleanBlockProj_sq,
    cleanBlockProj_mul_rankOne_u, rankOne_u_mul_cleanBlockProj, rankOneMat_mul,
    vecInner_self_eq_ofReal, cleanStateVec_normSq, Complex.ofReal_one, one_smul]
  abel

lemma groverResidualOp_refl_factor {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] (ψ : Ket d) :
    1 - (2 : ℂ) • residualProj a d ψ =
      (1 - (2 : ℂ) • cleanBlockProj a d) *
        (1 - (2 : ℂ) • rankOneMat (cleanStateVec ψ) (cleanStateVec ψ)) := by
  unfold residualProj
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, cleanBlockProj_mul_rankOne_u]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma reflection_mem_unitary {α : Type} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hH : Pᴴ = P) (hsq : P * P = P) :
    (1 - (2 : ℂ) • P) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH]
  have h2 : star (2 : ℂ) = 2 := by simp
  simp only [h2, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hsq]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma groverResidualOp_unitary {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U_H : Matrix (a × d) (a × d) ℂ}
    (hU : U_H ∈ Matrix.unitaryGroup (a × d) ℂ) (ψ : Ket d) :
    groverResidualOp U_H ψ ∈ Matrix.unitaryGroup (a × d) ℂ := by
  unfold groverResidualOp
  set w := U_H *ᵥ cleanStateVec ψ
  have hw : vecNormSq w = 1 := by
    rw [vecNormSq_unitary_mulVec hU, cleanStateVec_normSq]
  have hPw_sq : rankOneMat w w * rankOneMat w w = rankOneMat w w := by
    rw [rankOneMat_mul, vecInner_self_eq_ofReal, hw, Complex.ofReal_one, one_smul]
  have h1 : ((2 : ℂ) • rankOneMat w w - 1) ∈ Matrix.unitaryGroup (a × d) ℂ := by
    have hneg : ((2 : ℂ) • rankOneMat w w - 1) = -(1 - (2 : ℂ) • rankOneMat w w) := by abel
    rw [hneg, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hm := (Matrix.mem_unitaryGroup_iff).mp
      (reflection_mem_unitary (rankOneMat_conjTranspose w w) hPw_sq)
    rwa [Matrix.star_eq_conjTranspose] at hm
  have h2 : (1 - (2 : ℂ) • residualProj a d ψ) ∈ Matrix.unitaryGroup (a × d) ℂ :=
    reflection_mem_unitary (residualProj_herm ψ) (residualProj_sq ψ)
  exact Submonoid.mul_mem _ h1 h2

/-- General exact 2D Grover rotation & eigenstate decomposition for ANY unit vector `w` and
    Hermitian idempotent `P_res`, with `s = ‖P_res w‖ ∈ [0, 1]` and `t = arcsin(s) / π ∈ [0, 1/2]`. -/
lemma grover_2d_rotation_and_eigen {α : Type} [Fintype α] [DecidableEq α]
    (w : α → ℂ) (hw : vecNormSq w = 1)
    (P_res : Matrix α α ℂ) (hPH : P_resᴴ = P_res) (hPsq : P_res * P_res = P_res) :
    let g₀ := P_res *ᵥ w
    let b₀ := (1 - P_res) *ᵥ w
    let s := vecNorm g₀
    let t := Real.arcsin s / Real.pi
    let G := ((2 : ℂ) • rankOneMat w w - 1) * (1 - (2 : ℂ) • P_res)
    (0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 / 2 ∧ Real.sin (Real.pi * t) = s) ∧
    (∀ r : ℕ,
      (0 < s → s < 1 →
        (G ^ r) *ᵥ w =
          ((Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) / s : ℝ) : ℂ) • g₀ +
          ((Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) / Real.cos (Real.pi * t) : ℝ) : ℂ) • b₀) ∧
      (s = 0 → (G ^ r) *ᵥ w = w) ∧
      (s = 1 → (G ^ r) *ᵥ w = ((-1 : ℂ) ^ r) • w)) ∧
    (∃ (v₁ v₂ : α → ℂ),
      vecInner v₁ v₂ = 0 ∧
      vecNormSq v₁ + vecNormSq v₂ = 1 ∧
      (∀ x : ℕ,
        (G ^ x) *ᵥ w =
          Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₁ +
          Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₂)) := by
  intro g₀ b₀ s t G
  have horth_gb : vecInner g₀ b₀ = 0 := by
    dsimp only [g₀, b₀]
    rw [vecInner_mulVec_left, hPH, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPsq,
      sub_self, Matrix.zero_mulVec, vecInner_zero_right]
  have hw_split : w = g₀ + b₀ := by
    dsimp only [g₀, b₀]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hgb_normSq : vecNormSq g₀ + vecNormSq b₀ = 1 := by
    rw [← vecNormSq_add_orthog horth_gb, ← hw_split, hw]
  have hs0 : 0 ≤ s := vecNorm_nonneg g₀
  have hs1 : s ≤ 1 := by
    have hsq : s ^ 2 ≤ 1 := by
      rw [vecNorm_sq]; linarith [vecNormSq_nonneg b₀]
    nlinarith
  have ht0 : 0 ≤ t := div_nonneg (Real.arcsin_nonneg.mpr hs0) Real.pi_pos.le
  have ht1 : t ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    have := Real.arcsin_le_pi_div_two s
    linarith
  have hsin_t : Real.sin (Real.pi * t) = s := by
    have hpi : Real.pi * t = Real.arcsin s := mul_div_cancel₀ _ Real.pi_pos.ne'
    rw [hpi, Real.sin_arcsin (by linarith) hs1]
  have hcos_t_nonneg : 0 ≤ Real.cos (Real.pi * t) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  have hcos_t_sq : Real.cos (Real.pi * t) ^ 2 = vecNormSq b₀ := by
    have := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [hsin_t, vecNorm_sq] at this
    linarith
  have hPg : P_res *ᵥ g₀ = g₀ := by dsimp only [g₀]; rw [Matrix.mulVec_mulVec, hPsq]
  have hPb : P_res *ᵥ b₀ = 0 := by
    dsimp only [b₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPsq, sub_self, Matrix.zero_mulVec]
  have hwg : vecInner w g₀ = (s ^ 2 : ℂ) := by
    rw [hw_split, vecInner_add_left, ← vecInner_conj g₀ b₀, horth_gb, star_zero, add_zero,
      vecInner_self_eq_ofReal, ← vecNorm_sq g₀, Complex.ofReal_pow]
  have hwb : vecInner w b₀ = (vecNormSq b₀ : ℂ) := by
    rw [hw_split, vecInner_add_left, horth_gb, zero_add, vecInner_self_eq_ofReal]
  have hGg : G *ᵥ g₀ = ((1 - 2 * s ^ 2 : ℝ) : ℂ) • g₀ + ((-2 * s ^ 2 : ℝ) : ℂ) • b₀ := by
    dsimp only [G]
    have h1 : (1 - (2 : ℂ) • P_res) *ᵥ g₀ = -g₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPg]
      funext x; simp; ring
    rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, rankOneMat_mulVec, hwg, hw_split]
    funext x
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hGb : G *ᵥ b₀ = ((2 * vecNormSq b₀ : ℝ) : ℂ) • g₀ + ((2 * vecNormSq b₀ - 1 : ℝ) : ℂ) • b₀ := by
    dsimp only [G]
    have h1 : (1 - (2 : ℂ) • P_res) *ᵥ b₀ = b₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPb, smul_zero, sub_zero]
    rw [← Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      rankOneMat_mulVec, hwb, hw_split]
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hGw0 : s = 0 → G *ᵥ w = w := by
    intro hs0'
    have hg0_sq : vecNormSq g₀ = 0 := by
      rw [← vecNorm_sq]; change s ^ 2 = 0; rw [hs0']; norm_num
    have hg0 : g₀ = 0 := (vecNormSq_eq_zero_iff g₀).mp hg0_sq
    have hb1 : vecNormSq b₀ = 1 := by linarith
    rw [hw_split, hg0, zero_add, hGb, hb1]
    funext x; simp only [hg0, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; push_cast; ring
  have hGw1 : s = 1 → G *ᵥ w = -w := by
    intro hs1'
    have hg1_sq : vecNormSq g₀ = 1 := by
      rw [← vecNorm_sq]; change s ^ 2 = 1; rw [hs1']; norm_num
    have hb0 : b₀ = 0 := (vecNormSq_eq_zero_iff b₀).mp (by linarith)
    rw [hw_split, hb0, add_zero, hGg, hs1']
    funext x; simp only [hb0, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  -- Part 2: iterate formulas by induction on `r`.
  have hiter : ∀ r : ℕ,
      (0 < s → s < 1 →
        (G ^ r) *ᵥ w =
          ((Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) / s : ℝ) : ℂ) • g₀ +
          ((Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) / Real.cos (Real.pi * t) : ℝ) : ℂ) • b₀) ∧
      (s = 0 → (G ^ r) *ᵥ w = w) ∧
      (s = 1 → (G ^ r) *ᵥ w = ((-1 : ℂ) ^ r) • w) := by
    intro r
    induction r with
    | zero =>
        refine ⟨fun hspos hslt => ?_, fun _ => by simp, fun _ => by simp⟩
        have hcos_pos : 0 < Real.cos (Real.pi * t) := by
          have : 0 < Real.cos (Real.pi * t) ^ 2 := by
            rw [hcos_t_sq]; have : s ^ 2 < 1 := by nlinarith
            rw [vecNorm_sq] at this; linarith
          nlinarith [hcos_t_nonneg]
        simp only [pow_zero, Matrix.one_mulVec, mul_zero, zero_add, Nat.cast_one, mul_one,
          hsin_t, div_self hspos.ne', div_self hcos_pos.ne', Complex.ofReal_one, one_smul]
        exact hw_split
    | succ r ih =>
        refine ⟨fun hspos hslt => ?_, fun hs0' => ?_, fun hs1' => ?_⟩
        · have hcos_pos : 0 < Real.cos (Real.pi * t) := by
            have : 0 < Real.cos (Real.pi * t) ^ 2 := by
              rw [hcos_t_sq]; have : s ^ 2 < 1 := by nlinarith
              rw [vecNorm_sq] at this; linarith
            nlinarith [hcos_t_nonneg]
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih.1 hspos hslt, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hGg, hGb]
          have hcos2 : 1 - 2 * s ^ 2 = Real.cos (2 * Real.pi * t) := by
            rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul', hsin_t]
            have := Real.sin_sq_add_cos_sq (Real.pi * t)
            rw [hsin_t] at this; linarith
          have hcos2' : 2 * vecNormSq b₀ - 1 = Real.cos (2 * Real.pi * t) := by
            rw [← hcos_t_sq, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
          have hsin2 : 2 * s * Real.cos (Real.pi * t) = Real.sin (2 * Real.pi * t) := by
            rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul, hsin_t]
          set θ := Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t
          have hθ_next : Real.pi * ((2 * (r + 1) + 1 : ℕ) : ℝ) * t = θ + 2 * Real.pi * t := by
            dsimp only [θ]; push_cast; ring
          rw [hθ_next, Real.sin_add, Real.cos_add]
          have hcg : (Real.sin θ / s) * (1 - 2 * s ^ 2) +
              (Real.cos θ / Real.cos (Real.pi * t)) * (2 * vecNormSq b₀) =
              (Real.sin θ * Real.cos (2 * Real.pi * t) + Real.cos θ * Real.sin (2 * Real.pi * t)) / s := by
            rw [hcos2, ← hsin2, ← hcos_t_sq]
            field_simp [hspos.ne', hcos_pos.ne']
          have hcb : (Real.sin θ / s) * (-2 * s ^ 2) +
              (Real.cos θ / Real.cos (Real.pi * t)) * (2 * vecNormSq b₀ - 1) =
              (Real.cos θ * Real.cos (2 * Real.pi * t) - Real.sin θ * Real.sin (2 * Real.pi * t)) /
                Real.cos (Real.pi * t) := by
            rw [hcos2', ← hsin2]
            field_simp [hspos.ne', hcos_pos.ne']
            ring
          funext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hcgC : ((Real.sin θ / s : ℝ) : ℂ) * ((1 - 2 * s ^ 2 : ℝ) : ℂ) +
              ((Real.cos θ / Real.cos (Real.pi * t) : ℝ) : ℂ) * ((2 * vecNormSq b₀ : ℝ) : ℂ) =
              (((Real.sin θ * Real.cos (2 * Real.pi * t) + Real.cos θ * Real.sin (2 * Real.pi * t)) / s : ℝ) : ℂ) := by
            exact_mod_cast hcg
          have hcbC : ((Real.sin θ / s : ℝ) : ℂ) * ((-2 * s ^ 2 : ℝ) : ℂ) +
              ((Real.cos θ / Real.cos (Real.pi * t) : ℝ) : ℂ) * ((2 * vecNormSq b₀ - 1 : ℝ) : ℂ) =
              (((Real.cos θ * Real.cos (2 * Real.pi * t) - Real.sin θ * Real.sin (2 * Real.pi * t)) /
                Real.cos (Real.pi * t) : ℝ) : ℂ) := by
            exact_mod_cast hcb
          linear_combination g₀ x * hcgC + b₀ x * hcbC
        · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.2.1 hs0', hGw0 hs0']
        · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.2.2 hs1', Matrix.mulVec_smul, hGw1 hs1',
            pow_succ']
          funext x; simp
  -- Part 3: Eigenstate decomposition (valid for ALL `0 ≤ s ≤ 1`, including endpoints `s = 0` and `s = 1`!).
  have heigen : ∃ (v₁ v₂ : α → ℂ),
      vecInner v₁ v₂ = 0 ∧
      vecNormSq v₁ + vecNormSq v₂ = 1 ∧
      (∀ x : ℕ,
        (G ^ x) *ᵥ w =
          Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₁ +
          Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₂) := by
    by_cases hmid : 0 < s ∧ s < 1
    · rcases hmid with ⟨hspos, hslt⟩
      have hcos_pos : 0 < Real.cos (Real.pi * t) := by
        have : 0 < Real.cos (Real.pi * t) ^ 2 := by
          rw [hcos_t_sq]; have : s ^ 2 < 1 := by nlinarith
          rw [vecNorm_sq] at this; linarith
        nlinarith [hcos_t_nonneg]
      let g : α → ℂ := ((s⁻¹ : ℝ) : ℂ) • g₀
      let b : α → ℂ := (((Real.cos (Real.pi * t))⁻¹ : ℝ) : ℂ) • b₀
      have hg_n : vecNormSq g = 1 := by
        rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hspos.le), inv_pow, ← vecNorm_sq g₀]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hspos.ne')
      have hb_n : vecNormSq b = 1 := by
        rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hcos_pos.le), inv_pow, ← hcos_t_sq]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hcos_pos.ne')
      have hgb_o : vecInner g b = 0 := by
        rw [vecInner_smul_left, vecInner_smul_right, horth_gb, mul_zero, mul_zero]
      have hbg_o : vecInner b g = 0 := by rw [← vecInner_conj, hgb_o, star_zero]
      let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      let e₁ : α → ℂ := s2 • (b - Complex.I • g)
      let e₂ : α → ℂ := s2 • (b + Complex.I • g)
      let c₁ : ℂ := s2 * Complex.exp ((Real.pi * t : ℝ) * Complex.I)
      let c₂ : ℂ := s2 * Complex.exp (-(Real.pi * t : ℝ) * Complex.I)
      have hs2_n : ‖s2‖ ^ 2 = (1 / 2 : ℝ) := by
        simp only [s2, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have he₁ : vecNormSq e₁ = 1 := by
        have hsub : e₁ = s2 • (b + (-Complex.I) • g) := by
          funext x; simp only [e₁, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
        have ho : vecInner b ((-Complex.I) • g) = 0 := by rw [vecInner_smul_right, hbg_o, mul_zero]
        rw [hsub, vecNormSq_smul s2, vecNormSq_add_orthog ho, vecNormSq_smul (-Complex.I), hb_n, hg_n, hs2_n]
        simp; norm_num
      have he₂ : vecNormSq e₂ = 1 := by
        have ho : vecInner b (Complex.I • g) = 0 := by rw [vecInner_smul_right, hbg_o, mul_zero]
        rw [vecNormSq_smul s2, vecNormSq_add_orthog ho, vecNormSq_smul Complex.I, hb_n, hg_n, hs2_n]
        simp; norm_num
      have he12 : vecInner e₁ e₂ = 0 := by
        dsimp only [e₁, e₂]
        simp only [vecInner_smul_left, vecInner_smul_right, vecInner_sub_left, vecInner_add_right,
          hbg_o, hgb_o, vecInner_self_eq_ofReal b, vecInner_self_eq_ofReal g,
          hb_n, hg_n, Complex.ofReal_one, Complex.star_def, Complex.conj_I]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (starRingEnd ℂ s2 * s2) * hI2
      have hc12 : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 1 := by
        dsimp only [c₁, c₂]
        rw [norm_mul, norm_mul, mul_pow, mul_pow, hs2_n,
          Complex.norm_exp_ofReal_mul_I, show -(Real.pi * t : ℝ) * Complex.I = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
        norm_num
      refine ⟨c₁ • e₁, c₂ • e₂, ?_, ?_, fun x => ?_⟩
      · rw [vecInner_smul_left, vecInner_smul_right, he12, mul_zero, mul_zero]
      · rw [vecNormSq_smul c₁, vecNormSq_smul c₂, he₁, he₂, mul_one, mul_one, hc12]
      · rw [(hiter x).1 hspos hslt]
        set φ := Real.pi * ((2 * x + 1 : ℕ) : ℝ) * t
        have hφ1 : (Real.pi * t : ℝ) * Complex.I + (2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I =
            (φ : ℂ) * Complex.I := by
          dsimp only [φ]; push_cast; ring
        have hφ2 : -(Real.pi * t : ℝ) * Complex.I + -(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I =
            (-(φ : ℂ)) * Complex.I := by
          dsimp only [φ]; push_cast; ring
        have hexp1 : Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) =
            (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
          rw [← Complex.exp_add, hφ1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hexp2 : Complex.exp (-(Real.pi * t : ℝ) * Complex.I) *
            Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) =
            (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
          rw [← Complex.exp_add, hφ2, show (-(φ : ℂ)) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
          dsimp only [s2]
          rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        funext y
        dsimp only [e₁, e₂, c₁, c₂, g, b]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hmul1 : Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) *
              (s2 * Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
                (s2 * (((Real.cos (Real.pi * t))⁻¹ : ℝ) * b₀ y - Complex.I * ((s⁻¹ : ℝ) * g₀ y)))) =
            (s2 * s2) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
              (((Real.cos (Real.pi * t))⁻¹ : ℝ) * b₀ y - Complex.I * ((s⁻¹ : ℝ) * g₀ y)) := by
          rw [← hexp1]; ring
        have hmul2 : Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) *
              (s2 * Complex.exp (-(Real.pi * t : ℝ) * Complex.I) *
                (s2 * (((Real.cos (Real.pi * t))⁻¹ : ℝ) * b₀ y + Complex.I * ((s⁻¹ : ℝ) * g₀ y)))) =
            (s2 * s2) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) *
              (((Real.cos (Real.pi * t))⁻¹ : ℝ) * b₀ y + Complex.I * ((s⁻¹ : ℝ) * g₀ y)) := by
          rw [← hexp2]; ring
        rw [hmul1, hmul2, hs2_sq]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
        linear_combination ((Real.sin φ : ℂ) * ((s : ℂ)⁻¹ * g₀ y)) * hI2
    · -- Endpoint cases: `s = 0` (`t = 0`) or `s = 1` (`t = 1/2`): take `v₁ = w, v₂ = 0`!
      refine ⟨w, 0, vecInner_zero_right w, by rw [show vecNormSq (0 : α → ℂ) = 0 by simp [vecNormSq], add_zero, hw], fun x => ?_⟩
      rw [smul_zero, add_zero]
      by_cases hs0' : s = 0
      · have ht0' : t = 0 := by dsimp only [t]; rw [hs0', Real.arcsin_zero, zero_div]
        rw [(hiter x).2.1 hs0', ht0']
        simp
      · have hs1' : s = 1 := by
          have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
          have hge : 1 ≤ s := not_lt.mp (fun hlt => hmid ⟨hspos, hlt⟩)
          exact le_antisymm hs1 hge
        have ht1' : t = 1 / 2 := by
          dsimp only [t]; rw [hs1', Real.arcsin_one]; field_simp [Real.pi_pos.ne']
        rw [(hiter x).2.2 hs1', ht1']
        have hexp : Complex.exp ((2 * Real.pi * (x : ℝ) * (1 / 2 : ℝ) : ℝ) * Complex.I) = (-1 : ℂ) ^ x := by
          have harg : ((2 * Real.pi * (x : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I =
              (x : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        rw [hexp]
  exact ⟨⟨hs0, hs1, ht0, ht1, hsin_t⟩, hiter, heigen⟩

/-- Flagged amplified state `|Φ_r⟩ = (|0⟩|u⟩ + |1⟩(G^r|w⟩)) / √2` on `Qubit × (a × d)`
    (`fig_chemistry_circuit.tex`, `eq:phi-aa-identity`). -/
def residualFlagAmpKet {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d]
    (U_H : Matrix (a × d) (a × d) ℂ) (hU : U_H ∈ Matrix.unitaryGroup (a × d) ℂ)
    (ψ : Ket d) (r : ℕ) : Ket (Qubit × (a × d)) :=
  let u := cleanStateVec (a := a) ψ
  let w := U_H *ᵥ u
  let G := groverResidualOp U_H ψ
  let v := (G ^ r) *ᵥ w
  ⟨fun q =>
    if q.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u q.2
    else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v q.2, by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hnorm_s : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hv_norm : vecNormSq v = 1 := by
      dsimp only [v, w]
      have hGr : G ^ r ∈ Matrix.unitaryGroup (a × d) ℂ :=
        Submonoid.pow_mem _ (groverResidualOp_unitary hU ψ) r
      rw [vecNormSq_unitary_mulVec hGr, vecNormSq_unitary_mulVec hU, cleanStateVec_normSq]
    have h0 : ∑ p : a × d, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u p‖ ^ 2 = 1 / 2 := by
      simp_rw [norm_mul, mul_pow, hnorm_s, ← Finset.mul_sum]
      change (1 / 2 : ℝ) * vecNormSq u = 1 / 2
      rw [cleanStateVec_normSq, mul_one]
    have h1 : ∑ p : a × d, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v p‖ ^ 2 = 1 / 2 := by
      simp_rw [norm_mul, mul_pow, hnorm_s, ← Finset.mul_sum]
      change (1 / 2 : ℝ) * vecNormSq v = 1 / 2
      rw [hv_norm, mul_one]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h0, h1]
    norm_num⟩

/-- **Grover Residual Amplitude-Amplification Identity (`eq:block-enc-split`, `eq:phi-aa-identity`):**
    Given an exact block encoding `U_H` of `H / lamH` on `a × d` (`IsBlockEncoding U_H (lamH⁻¹ • H) 1 0`)
    and pure trial state `ψ : Ket d` with residual `|z⟩ = (H - E I)|ψ⟩`, `Δ_H = ‖|z⟩‖`:
    1. Reflection factorization `I - 2 P_res = (I - 2 P)(I - 2 |u⟩⟨u|)` and `G ∈ 𝐔[a × d]`.
    2. Residual projection `P_res |w⟩ = lamH⁻¹ (|0^a⟩ ⊗ |z⟩)` with `‖P_res |w⟩‖ = Δ_H / lamH ≤ 1`.
    3. For `t = arcsin(Δ_H / lamH) / π ∈ [0, 1/2]`, `k = 2 r + 1`, and ANY Hermitian `D` on `d`:
       - `Tr(|Φ_r⟩⟨Φ_r| (-Y ⊗ I_a ⊗ D)) = -Im ⟨u | (I_a ⊗ D) G^r |w⟩`;
       - if `Δ_H > 0`, `Tr(|Φ_r⟩⟨Φ_r| (-Y ⊗ I_a ⊗ D)) = (sin(π k t) / Δ_H) * g(D)`;
       - if `Δ_H = 0`, `Tr(|Φ_r⟩⟨Φ_r| (-Y ⊗ I_a ⊗ D)) = 0` and `g(D) = 0`. -/
theorem grover_residual_aa_identity {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (a × d) (a × d) ℂ)
    (hBE : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (ψ : Ket d) :
    let u := cleanStateVec (a := a) ψ
    let w := U_H *ᵥ u
    let P := cleanBlockProj a d
    let P_res := residualProj a d ψ
    let G := groverResidualOp U_H ψ
    let E := (MState.pure ψ).exp_val H
    let z := (H.mat - (E : ℂ) • 1) *ᵥ ψ.vec
    let Δ := vecNorm z
    let t := Real.arcsin (Δ / lamH) / Real.pi
    (1 - (2 : ℂ) • P_res = (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • rankOneMat u u) ∧
     G ∈ Matrix.unitaryGroup (a × d) ℂ) ∧
    (P_res *ᵥ w = ((lamH⁻¹ : ℝ) : ℂ) • (fun p : a × d => if p.1 = 0 then z p.2 else 0) ∧
     vecNorm (P_res *ᵥ w) = Δ / lamH ∧ Δ ≤ lamH ∧ 0 ≤ t ∧ t ≤ 1 / 2 ∧ Real.sin (Real.pi * t) = Δ / lamH) ∧
    (∀ (r : ℕ) (D : HermitianMat d ℂ),
      let Φ := residualFlagAmpKet U_H hBE.1 ψ r
      let obs := flagNegY.kronecker ((1 : HermitianMat a ℂ).kronecker D)
      (MState.pure Φ).exp_val obs =
        -Complex.im (vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((G ^ r) *ᵥ w))) ∧
      (0 < Δ → (MState.pure Φ).exp_val obs =
        (Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) / Δ) * gradDir H (MState.pure ψ) D) ∧
      (Δ = 0 → (MState.pure Φ).exp_val obs = 0 ∧ gradDir H (MState.pure ψ) D = 0)) := by
  intro u w P P_res G E z Δ t
  have hzb : zeroBlock U_H = ((lamH⁻¹ : ℝ) : ℂ) • H.mat := by
    have h0 : ‖((lamH⁻¹ : ℝ) : ℂ) • H.mat - (1 : ℂ) • zeroBlock U_H‖ ≤ 0 := by
      simpa using hBE.2
    have heq := norm_le_zero_iff.mp h0
    rw [one_smul, sub_eq_zero] at heq
    exact heq.symm
  have hPw : P *ᵥ w = ((lamH⁻¹ : ℝ) : ℂ) • (fun p : a × d => if p.1 = 0 then (H.mat *ᵥ ψ.vec) p.2 else 0) := by
    funext ⟨b, x⟩
    simp only [P, cleanBlockProj, w, u, cleanStateVec, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    by_cases hb : b = 0
    · subst hb
      rw [Finset.sum_eq_single (0 : a)]
      · rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (0 : a)]
          · simp only [↓reduceIte, and_self, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hxy : U_H (0, x) (0, y) = ((lamH⁻¹ : ℝ) : ℂ) * H.mat x y := by
              simpa [zeroBlock_apply, Matrix.smul_apply, smul_eq_mul] using congrFun₂ hzb x y
            rw [hxy]; ring
          · intro b' _ hb'; refine Finset.sum_eq_zero fun y _ => by simp [hb']
          · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun y _ => by simp [hb']
      · simp
    · simp [hb]
  have huw : vecInner u w = ((E / lamH : ℝ) : ℂ) := by
    have h1 : vecInner u w = vecInner u (P *ᵥ w) := by
      have hPu : P *ᵥ u = u := by
        funext ⟨b, x⟩
        simp only [P, cleanBlockProj, u, cleanStateVec, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_prod_type]
        by_cases hb : b = 0
        · subst hb
          rw [Finset.sum_eq_single (0 : a)]
          · rw [Finset.sum_eq_single x] <;> simp (config := { contextual := true }) [Ne.symm]
          · intro b' _ hb'; refine Finset.sum_eq_zero fun y _ => by simp [hb']
          · simp
        · simp [hb]
      calc vecInner u w
          = vecInner (P *ᵥ u) w := by rw [hPu]
        _ = vecInner u (Pᴴ *ᵥ w) := vecInner_mulVec_left P u w
        _ = vecInner u (P *ᵥ w) := by rw [cleanBlockProj_herm]
    rw [h1, hPw, vecInner_smul_right]
    have hsum : vecInner u (fun p : a × d => if p.1 = 0 then (H.mat *ᵥ ψ.vec) p.2 else 0) = (E : ℂ) := by
      unfold vecInner u cleanStateVec
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : a)]
      · simp only [↓reduceIte]
        have hre : (vecInner ψ.vec (H.mat *ᵥ ψ.vec)).re = E := (pure_exp_val_eq_vecInner_re ψ H).symm
        have him : (vecInner ψ.vec (H.mat *ᵥ ψ.vec)).im = 0 := vecInner_herm_self_im H ψ.vec
        exact Complex.ext (by simpa [vecInner] using hre) (by simpa [vecInner] using him)
      · intro b _ hb; simp [hb]
      · simp
    rw [hsum]; push_cast; ring
  have hPw_res : P_res *ᵥ w = ((lamH⁻¹ : ℝ) : ℂ) • (fun p : a × d => if p.1 = 0 then z p.2 else 0) := by
    dsimp only [P_res, residualProj]
    rw [Matrix.sub_mulVec, hPw, rankOneMat_mulVec, huw]
    funext ⟨b, x⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cleanStateVec, z,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte]; push_cast; ring
    · simp [hb]
  have hPw_res_norm : vecNorm (P_res *ᵥ w) = Δ / lamH := by
    have hsq : vecNormSq (P_res *ᵥ w) = (Δ / lamH) ^ 2 := by
      rw [hPw_res, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hlam.le)]
      have hpad : vecNormSq (fun p : a × d => if p.1 = 0 then z p.2 else 0) = vecNormSq z := by
        unfold vecNormSq
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : a)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hpad, ← vecNorm_sq z]
      ring
    rw [vecNorm, hsq, Real.sqrt_sq (div_nonneg (vecNorm_nonneg z) hlam.le)]
  have hw_n : vecNormSq w = 1 := by
    rw [vecNormSq_unitary_mulVec hBE.1, cleanStateVec_normSq]
  have hrot := grover_2d_rotation_and_eigen w hw_n P_res (residualProj_herm ψ) (residualProj_sq ψ)
  have hΔ_le : Δ ≤ lamH := by
    have h1 : Δ / lamH ≤ 1 := by rw [← hPw_res_norm]; exact hrot.1.2.1
    exact (div_le_one hlam).mp h1
  have ht_eq : Real.arcsin (vecNorm (P_res *ᵥ w)) / Real.pi = t := by rw [hPw_res_norm]
  have ht0 : 0 ≤ t := by rw [← ht_eq]; exact hrot.1.2.2.1
  have ht1 : t ≤ 1 / 2 := by rw [← ht_eq]; exact hrot.1.2.2.2.1
  have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := by
    rw [← ht_eq, ← hPw_res_norm]; exact hrot.1.2.2.2.2
  refine ⟨⟨groverResidualOp_refl_factor ψ, groverResidualOp_unitary hBE.1 ψ⟩,
    ⟨hPw_res, hPw_res_norm, hΔ_le, ht0, ht1, hsin_t⟩, ?_⟩
  intro r D Φ obs
  have hgrad_res := (grad_residual_norm_identity H ψ).2.1 D
  -- Part 3a: Expectation of `-Y ⊗ I_a ⊗ D` on `|Φ_r⟩` equals `-Im ⟨u | (I_a ⊗ D) G^r |w⟩`.
  have hexp_im : (MState.pure Φ).exp_val obs =
      -Complex.im (vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((G ^ r) *ᵥ w))) := by
    rw [pure_exp_val_eq_vecInner_re]
    let v := (G ^ r) *ᵥ w
    let D' : HermitianMat (a × d) ℂ := (1 : HermitianMat a ℂ).kronecker D
    let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs2_sq : s2 * star s2 = (1 / 2 : ℂ) := by
      dsimp only [s2]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; norm_num
    have h10 : (1 : Qubit) ≠ 0 := by decide
    have hf00 : flagNegY.mat 0 0 = 0 := by change (-pauli1Mat .Y) 0 0 = 0; simp [pauli1Mat, Qubit.Y]
    have hf01 : flagNegY.mat 0 1 = Complex.I := by change (-pauli1Mat .Y) 0 1 = Complex.I; simp [pauli1Mat, Qubit.Y]
    have hf10 : flagNegY.mat 1 0 = -Complex.I := by change (-pauli1Mat .Y) 1 0 = -Complex.I; simp [pauli1Mat, Qubit.Y]
    have hf11 : flagNegY.mat 1 1 = 0 := by change (-pauli1Mat .Y) 1 1 = 0; simp [pauli1Mat, Qubit.Y]
    have hinner : vecInner Φ.vec (obs.mat *ᵥ Φ.vec) =
        ((1 / 2 : ℂ) * Complex.I) * (vecInner u (D'.mat *ᵥ v) - vecInner v (D'.mat *ᵥ u)) := by
      conv_lhs => unfold vecInner
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hmul : ∀ (b : Qubit) (p : a × d),
          (obs.mat *ᵥ Φ.vec) (b, p) =
          if b = 0 then (Complex.I * s2) * (D'.mat *ᵥ v) p
          else (-Complex.I * s2) * (D'.mat *ᵥ u) p := by
        intro b p
        simp only [Matrix.mulVec, dotProduct, obs, D', HermitianMat.kronecker_mat,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        fin_cases b
        · simp only [Fin.zero_eta, hf00, hf01, zero_mul, Finset.sum_const_zero, zero_add,
            ↓reduceIte, h10, Φ, residualFlagAmpKet, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
          dsimp only [s2, v, G, w, u]; ring
        · simp only [Fin.mk_one, hf10, hf11, zero_mul, Finset.sum_const_zero, add_zero,
            ↓reduceIte, h10, Φ, residualFlagAmpKet, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
          dsimp only [s2, v, G, w, u]; ring
      simp_rw [hmul]
      have h0 : ∑ p : a × d, star (Φ.vec (0, p)) * (Complex.I * s2 * (D'.mat *ᵥ v) p) =
          ((1 / 2 : ℂ) * Complex.I) * vecInner u (D'.mat *ᵥ v) := by
        unfold vecInner; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        change star (s2 * u p) * (Complex.I * s2 * (D'.mat *ᵥ v) p) = _
        rw [star_mul]
        calc star (u p) * star s2 * (Complex.I * s2 * (D'.mat *ᵥ v) p)
            = (s2 * star s2 * Complex.I) * (star (u p) * (D'.mat *ᵥ v) p) := by ring
          _ = (1 / 2 : ℂ) * Complex.I * (star (u p) * (D'.mat *ᵥ v) p) := by rw [hs2_sq]
      have h1 : ∑ p : a × d, star (Φ.vec (1, p)) * (-Complex.I * s2 * (D'.mat *ᵥ u) p) =
          -((1 / 2 : ℂ) * Complex.I) * vecInner v (D'.mat *ᵥ u) := by
        unfold vecInner; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        change star (s2 * v p) * (-Complex.I * s2 * (D'.mat *ᵥ u) p) = _
        rw [star_mul]
        calc star (v p) * star s2 * (-Complex.I * s2 * (D'.mat *ᵥ u) p)
            = -(s2 * star s2 * Complex.I) * (star (v p) * (D'.mat *ᵥ u) p) := by ring
          _ = -((1 / 2 : ℂ) * Complex.I) * (star (v p) * (D'.mat *ᵥ u) p) := by rw [hs2_sq]
      simp only [↓reduceIte, h10, h0, h1]
      ring
    rw [hinner]
    have hconj : vecInner v (D'.mat *ᵥ u) = star (vecInner u (D'.mat *ᵥ v)) := by
      rw [← vecInner_conj (D'.mat *ᵥ u) v, vecInner_mulVec_left D'.mat u v, D'.H.eq]
    rw [hconj]
    set zc := vecInner u (D'.mat *ᵥ v)
    have hre : (((1 / 2 : ℂ) * Complex.I) * (zc - star zc)).re = -zc.im := by
      have hdiff : zc - star zc = (2 * zc.im : ℝ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [hdiff]
      have hsimp : ((1 / 2 : ℂ) * Complex.I) * ((2 * zc.im : ℝ) * Complex.I) = ((-zc.im : ℝ) : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast; linear_combination (zc.im : ℂ) * hI2
      rw [hsimp, Complex.ofReal_re]
    exact hre
  -- Helper: `⟨u | (I_a ⊗ D) | (1 - P_res) w⟩` is real (it equals `(E / lamH) ⟨ψ|D|ψ⟩`), and
  -- `⟨u | (I_a ⊗ D) | P_res w⟩ = lamH⁻¹ ⟨ψ|D|z⟩`!
  have hinner_g : vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ (P_res *ᵥ w)) =
      ((lamH⁻¹ : ℝ) : ℂ) * vecInner ψ.vec (D.mat *ᵥ z) := by
    rw [hPw_res, Matrix.mulVec_smul, vecInner_smul_right]
    congr 1
    unfold vecInner u cleanStateVec
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : a)]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : a)]
      · simp
      · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [hb]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  have hinner_b_im : (vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((1 - P_res) *ᵥ w))).im = 0 := by
    have hPb : P *ᵥ ((1 - P_res) *ᵥ w) = ((E / lamH : ℝ) : ℂ) • u := by
      have hmul : P * (1 - P_res) = rankOneMat u u := by
        dsimp only [P_res, residualProj]
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, cleanBlockProj_sq,
          cleanBlockProj_mul_rankOne_u]
        abel
      rw [Matrix.mulVec_mulVec, hmul, rankOneMat_mulVec, huw]
    have hDcommP : P * ((1 : Matrix a a ℂ) ⊗ₖ D.mat) = ((1 : Matrix a a ℂ) ⊗ₖ D.mat) * P := by
      ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
      simp only [Matrix.mul_apply, P, cleanBlockProj, Matrix.of_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      have hLHS : (∑ b : a, ∑ y : d,
          (if a₁ = 0 ∧ b = 0 ∧ x₁ = y then (1 : ℂ) else 0) * ((if b = a₂ then 1 else 0) * D.mat y x₂)) =
          if a₁ = 0 ∧ a₂ = 0 then D.mat x₁ x₂ else 0 := by
        rw [Finset.sum_eq_single (0 : a)]
        · rw [Finset.sum_eq_single x₁]
          · by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0 <;> simp [h1, h2, eq_comm]
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [hb]
        · simp
      have hRHS : (∑ b : a, ∑ y : d,
          ((if a₁ = b then (1 : ℂ) else 0) * D.mat x₁ y) * (if b = 0 ∧ a₂ = 0 ∧ y = x₂ then 1 else 0)) =
          if a₁ = 0 ∧ a₂ = 0 then D.mat x₁ x₂ else 0 := by
        rw [Finset.sum_eq_single (0 : a)]
        · rw [Finset.sum_eq_single x₂]
          · by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0 <;> simp [h1, h2]
          · intro y _ hy; simp [hy]
          · simp
        · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [hb]
        · simp
      rw [hLHS, hRHS]
    have hPu : P *ᵥ u = u := by
      funext ⟨b, x⟩
      simp only [P, cleanBlockProj, u, cleanStateVec, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_prod_type]
      by_cases hb : b = 0
      · subst hb
        rw [Finset.sum_eq_single (0 : a)]
        · rw [Finset.sum_eq_single x] <;> simp (config := { contextual := true }) [Ne.symm]
        · intro b' _ hb'; refine Finset.sum_eq_zero fun y _ => by simp [hb']
        · simp
      · simp [hb]
    have heq : vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((1 - P_res) *ᵥ w)) =
        ((E / lamH : ℝ) : ℂ) * vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ u) := by
      calc vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((1 - P_res) *ᵥ w))
          = vecInner (P *ᵥ u) (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((1 - P_res) *ᵥ w)) := by rw [hPu]
        _ = vecInner u (P *ᵥ (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ ((1 - P_res) *ᵥ w))) := by
            rw [vecInner_mulVec_left, cleanBlockProj_herm]
        _ = vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ (P *ᵥ ((1 - P_res) *ᵥ w))) := by
            rw [Matrix.mulVec_mulVec, hDcommP, ← Matrix.mulVec_mulVec]
        _ = ((E / lamH : ℝ) : ℂ) * vecInner u (((1 : Matrix a a ℂ) ⊗ₖ D.mat) *ᵥ u) := by
            rw [hPb, Matrix.mulVec_smul, vecInner_smul_right]
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hDH : ((1 : HermitianMat a ℂ).kronecker D).mat = (1 : Matrix a a ℂ) ⊗ₖ D.mat := by
      simp [HermitianMat.kronecker_mat]
    rw [← hDH, vecInner_herm_self_im, mul_zero]
  have hG_def : G = ((2 : ℂ) • rankOneMat w w - 1) * (1 - (2 : ℂ) • P_res) := rfl
  refine ⟨hexp_im, ?_, ?_⟩
  · intro hΔpos
    rw [hexp_im]
    by_cases hlt : Δ < lamH
    · have hspos : 0 < vecNorm (P_res *ᵥ w) := by rw [hPw_res_norm]; exact div_pos hΔpos hlam
      have hslt : vecNorm (P_res *ᵥ w) < 1 := by rw [hPw_res_norm]; exact (div_lt_one hlam).mpr hlt
      have hGr := (hrot.2.1 r).1 hspos hslt
      rw [ht_eq, hPw_res_norm] at hGr
      rw [hG_def, hGr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        vecInner_add_right, vecInner_smul_right, vecInner_smul_right, Complex.add_im,
        Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, hinner_b_im]
      simp only [zero_mul, mul_zero, add_zero]
      rw [hinner_g, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hgrad_res]
      have hlam_ne : lamH ≠ 0 := hlam.ne'
      have hΔ_ne : Δ ≠ 0 := hΔpos.ne'
      field_simp [hlam_ne, hΔ_ne]
      rfl
    · have hΔeq : Δ = lamH := le_antisymm hΔ_le (not_lt.mp hlt)
      have hs1 : vecNorm (P_res *ᵥ w) = 1 := by rw [hPw_res_norm, hΔeq, div_self hlam.ne']
      have ht_half : t = 1 / 2 := by
        dsimp only [t]; rw [hΔeq, div_self hlam.ne', Real.arcsin_one]; field_simp [Real.pi_pos.ne']
      have hGr := (hrot.2.1 r).2.2 hs1
      have hsin_val : Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) = (-1 : ℝ) ^ r := by
        rw [ht_half]
        have harg : Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (1 / 2) =
            Real.pi / 2 + (r : ℝ) * Real.pi := by push_cast; ring
        rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
      have hb0 : (1 - P_res) *ᵥ w = 0 := by
        have hor : vecInner (P_res *ᵥ w) ((1 - P_res) *ᵥ w) = 0 := by
          rw [vecInner_mulVec_left, residualProj_herm, Matrix.mulVec_mulVec, Matrix.mul_sub,
            Matrix.mul_one, residualProj_sq, sub_self, Matrix.zero_mulVec, vecInner_zero_right]
        have hsum : vecNormSq (P_res *ᵥ w) + vecNormSq ((1 - P_res) *ᵥ w) = 1 := by
          rw [← vecNormSq_add_orthog hor, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec, hw_n]
        have h1 : vecNormSq (P_res *ᵥ w) = 1 := by rw [← vecNorm_sq, hs1]; norm_num
        exact (vecNormSq_eq_zero_iff _).mp (by linarith)
      have hw_eq_Pw : w = P_res *ᵥ w := by
        have := congrArg (fun v => P_res *ᵥ w + v) hb0
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec, add_zero] at this
        exact this
      rw [hG_def, hGr, hw_eq_Pw, Matrix.mulVec_smul, vecInner_smul_right, hinner_g]
      have hpow : (-1 : ℂ) ^ r = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hsin_val, hgrad_res, hΔeq]
      ring
  · intro hΔ0
    have hs0 : vecNorm (P_res *ᵥ w) = 0 := by rw [hPw_res_norm, hΔ0, zero_div]
    have hz0 : z = 0 := (vecNormSq_eq_zero_iff z).mp (by
      rw [← vecNorm_sq]; change Δ ^ 2 = 0; rw [hΔ0]; norm_num)
    have hg0 : gradDir H (MState.pure ψ) D = 0 := by
      rw [hgrad_res]
      change -(vecInner ψ.vec (D.mat *ᵥ z)).im = 0
      rw [hz0, Matrix.mulVec_zero, vecInner_zero_right, Complex.zero_im, neg_zero]
    refine ⟨?_, hg0⟩
    rw [hexp_im, hG_def, (hrot.2.1 r).2.1 hs0]
    have hPw0 : P_res *ᵥ w = 0 := (vecNormSq_eq_zero_iff _).mp (by rw [← vecNorm_sq, hs0]; norm_num)
    have hw_eq_b : w = (1 - P_res) *ᵥ w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPw0, sub_zero]
    rw [hw_eq_b, hinner_b_im, neg_zero]

/-! ### Phase Calibration Ratio Derivative Bound (`app_extensions.tex:207-214`) -/

/-- Amplification ratio `R_k(u) = sin(π u) / sin(π k u)` (`app_extensions.tex:211`). -/
def calibRatio (k : ℕ) (u : ℝ) : ℝ :=
  Real.sin (Real.pi * u) / Real.sin (Real.pi * (k : ℝ) * u)

/-- Self-contained elementary bounds `3 ≤ π ≤ 16 / 5` (via `sin(π/6) = 1/2` and 4th-order Taylor of `cos`). -/
private lemma pi_ge_three_and_le_32 : (3 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 16 / 5 := by
  have hge3 : (3 : ℝ) ≤ Real.pi := by
    have h := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)
    rw [Real.sin_pi_div_six] at h
    linarith
  have hcos_lb : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hf_d : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hf_d t).differentiableAt.continuousAt.continuousWithinAt)
        (fun t _ => (hf_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf_d t).deriv]
          have ht0 : 0 ≤ t := interior_subset ht
          linarith [Real.sin_le ht0])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [f, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
    linarith
  have hsin_lb : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
    have hf_d : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
        exact ((hasDerivAt_id t).sub (hp.div_const 6)).congr_deriv (by ring)
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hf_d t).differentiableAt.continuousAt.continuousWithinAt)
        (fun t _ => (hf_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf_d t).deriv]
          linarith [hcos_lb t (interior_subset ht)])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [f, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
    linarith
  have hcos_ub : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hf_d : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hp4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hp2.div_const 2)).add (hp4.div_const 24)).congr_deriv (by ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hf_d t).differentiableAt.continuousAt.continuousWithinAt)
        (fun t _ => (hf_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf_d t).deriv]
          linarith [hsin_lb t (interior_subset ht)])
    have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [f, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, sub_self] at h0
    linarith
  have hle32 : Real.pi ≤ 16 / 5 := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < Real.cos (8 / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hub : Real.cos (8 / 5) ≤ 1 - (8 / 5 : ℝ) ^ 2 / 2 + (8 / 5 : ℝ) ^ 4 / 24 :=
      hcos_ub (8 / 5) (by norm_num)
    linarith
  exact ⟨hge3, hle32⟩

lemma sin_pi_mul_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  let f : ℝ → ℝ := fun u => Real.sin (Real.pi * u) - 2 * u
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (Real.pi * Real.cos (Real.pi * u) - 2) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * u)) (Real.cos (Real.pi * u) * Real.pi) u :=
      (Real.hasDerivAt_sin (Real.pi * u)).comp u (by simpa using (hasDerivAt_id u).const_mul Real.pi)
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hf_diff : Differentiable ℝ f := fun u => (hf_deriv u).differentiableAt
  have hf_cont : Continuous f := hf_diff.continuous
  have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h2pi_le : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [pi_ge_three_and_le_32.1])
  let x₀ : ℝ := Real.arccos (2 / Real.pi) / Real.pi
  have hpi_x0 : Real.pi * x₀ = Real.arccos (2 / Real.pi) := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hcos_x0 : Real.cos (Real.pi * x₀) = 2 / Real.pi := by
    rw [hpi_x0, Real.cos_arccos (by linarith) h2pi_le]
  have hx0_nn : 0 ≤ x₀ := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hx0_le : x₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    by_contra hlt
    push Not at hlt
    have hanti := Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      (by linarith : Real.pi / 2 < Real.arccos (2 / Real.pi))
    rw [Real.cos_pi_div_two, ← hpi_x0, hcos_x0] at hanti
    linarith
  have hfx_nn : 0 ≤ f x := by
    rcases le_total x x₀ with hle | hge
    · have hmono : MonotoneOn f (Set.Icc 0 x₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hf_cont.continuousOn
          hf_diff.differentiableOn
        intro u hu
        have hu' : u ∈ Set.Icc 0 x₀ := interior_subset hu
        rw [(hf_deriv u).deriv]
        have hu0 : 0 ≤ u := hu'.1
        have hu1 : u ≤ x₀ := hu'.2
        have hcos_ge : Real.cos (Real.pi * x₀) ≤ Real.cos (Real.pi * u) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg Real.pi_pos.le hu0, by nlinarith [Real.pi_pos]⟩
            ⟨mul_nonneg Real.pi_pos.le hx0_nn, by nlinarith [Real.pi_pos]⟩
            (mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le)
        rw [hcos_x0] at hcos_ge
        have hmul := mul_le_mul_of_nonneg_left hcos_ge Real.pi_pos.le
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul
        linarith
      have h0 := hmono ⟨le_rfl, hx0_nn⟩ ⟨hx0, hle⟩ hx0
      have hf0 : f 0 = 0 := by simp [f]
      linarith
    · have hanti : AntitoneOn f (Set.Icc x₀ (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x₀ (1 / 2)) hf_cont.continuousOn
          hf_diff.differentiableOn
        intro u hu
        have hu' : u ∈ Set.Icc x₀ (1 / 2) := interior_subset hu
        rw [(hf_deriv u).deriv]
        have hu1 : x₀ ≤ u := hu'.1
        have hu2 : u ≤ 1 / 2 := hu'.2
        have hcos_le : Real.cos (Real.pi * u) ≤ Real.cos (Real.pi * x₀) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg Real.pi_pos.le hx0_nn, by nlinarith [Real.pi_pos]⟩
            ⟨mul_nonneg Real.pi_pos.le (hx0_nn.trans hu1), by nlinarith [Real.pi_pos]⟩
            (mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le)
        rw [hcos_x0] at hcos_le
        have hmul := mul_le_mul_of_nonneg_left hcos_le Real.pi_pos.le
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul
        linarith
      have h1 := hanti ⟨hge, hx1⟩ ⟨hx0_le, le_rfl⟩ hx1
      have hf1 : f (1 / 2) = 0 := by
        dsimp only [f]
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        norm_num
      linarith
  dsimp only [f] at hfx_nn
  linarith

lemma sin_pi_ge_half_of_mem {x : ℝ} (hlo : 1 / 6 ≤ x) (hhi : x ≤ 5 / 6) :
    1 / 2 ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 / 2) with hx | hx
  · have h1 : Real.pi / 6 ≤ Real.pi * x := by nlinarith [Real.pi_pos]
    have h2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], h2⟩ h1
    rw [Real.sin_pi_div_six] at hmono
    exact hmono
  · have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsym]
    have h1 : Real.pi / 6 ≤ Real.pi * (1 - x) := by nlinarith [Real.pi_pos]
    have h2 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], h2⟩ h1
    rw [Real.sin_pi_div_six] at hmono
    exact hmono

/-- **Phase Calibration Ratio & Derivative Bound (`app_extensions.tex:207-214`):**
    Under the paper's calibration regime (`τ > 0`, `λ_H > 0`, `Λ ∈ [λ_H, λ_H + τ/4]`,
    `A = Λ / τ > 1`, `0 ≤ Δ_H ≤ λ_H`, `t = arcsin(Δ_H / λ_H) / π`, and `|t̂ - t| ≤ 1 / (1024 A)`):
    1. If `A * t̂ ≤ 1/4`, then `Δ_H ≤ π Λ t < τ` (early return zero is valid).
    2. If `A * t̂ > 1/4`, then `Δ_H ≥ 2 λ_H t > τ / 3`, and taking the least odd `k = 2 r + 1`
       with `k * t̂ ≥ 1 / 4`:
       - `1 / 4 ≤ k * t̂ ≤ 3 / 4` and `(k : ℝ) < 3 * A`;
       - for all `u ∈ uIcc t t̂`, `sin(π k u) ≥ 1 / 2` and `|R'_k(u)| ≤ π (2 + 4 π k u) < 40`;
       - `f = λ_H R_k(t)` satisfies `Δ_H ≤ f ≤ 2 Δ_H`;
       - any rational rounding `f̃` with `|f̃ - λ_H R_k(t̂)| ≤ τ / 64` obeys `|f̃ - f| ≤ τ / 16`. -/
theorem calibration_ratio_deriv_bound {τ lamH Λ Δ_H t_hat : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lamH) (hΛ_lo : lamH ≤ Λ) (hΛ_hi : Λ ≤ lamH + τ / 4)
    (hA_gt : 1 < Λ / τ) (hΔ0 : 0 ≤ Δ_H) (hΔ_le : Δ_H ≤ lamH)
    (ht_err : |t_hat - Real.arcsin (Δ_H / lamH) / Real.pi| ≤ 1 / (1024 * (Λ / τ))) :
    let A := Λ / τ
    let t := Real.arcsin (Δ_H / lamH) / Real.pi
    (A * t_hat ≤ 1 / 4 → Δ_H ≤ Real.pi * Λ * t ∧ Real.pi * Λ * t < τ) ∧
    (1 / 4 < A * t_hat →
      Δ_H ≥ 2 * lamH * t ∧ 2 * lamH * t > τ / 3 ∧
      ∃ r : ℕ,
        let k := 2 * r + 1
        (1 / 4 ≤ (k : ℝ) * t_hat ∧ (∀ r' < r, ((2 * r' + 1 : ℕ) : ℝ) * t_hat < 1 / 4)) ∧
        ((k : ℝ) * t_hat ≤ 3 / 4 ∧ (k : ℝ) < 3 * A) ∧
        (∀ u ∈ Set.uIcc t t_hat,
          1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * u) ∧
          ∃ dR : ℝ, HasDerivAt (calibRatio k) dR u ∧
            |dR| ≤ Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) ∧
            Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) < 40) ∧
        (Δ_H ≤ lamH * calibRatio k t ∧ lamH * calibRatio k t ≤ 2 * Δ_H) ∧
        (∀ f_tilde : ℝ, |f_tilde - lamH * calibRatio k t_hat| ≤ τ / 64 →
          |f_tilde - lamH * calibRatio k t| ≤ τ / 16)) := by
  intro A t
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hlam hΛ_lo
  have ht0 : 0 ≤ t := div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg hΔ0 hlam.le)) Real.pi_pos.le
  have ht1 : t ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two (Δ_H / lamH)]
  have hsin_t : Real.sin (Real.pi * t) = Δ_H / lamH := by
    have harg : Real.pi * t = Real.arcsin (Δ_H / lamH) := mul_div_cancel₀ _ Real.pi_pos.ne'
    rw [harg, Real.sin_arcsin (by linarith [div_nonneg hΔ0 hlam.le]) ((div_le_one hlam).mpr hΔ_le)]
  have hΔ_eq : Δ_H = lamH * Real.sin (Real.pi * t) := by
    rw [hsin_t]; field_simp [hlam.ne']
  have hpi_le : Real.pi ≤ 16 / 5 := pi_ge_three_and_le_32.2
  have herr_abs := abs_le.mp ht_err
  constructor
  · intro hsmall
    have ht_hat_le : t_hat ≤ 1 / (4 * A) := by
      have : A * t_hat ≤ 1 / 4 := hsmall
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)]
      linarith
    have ht_le : t ≤ 257 / (1024 * A) := by
      have h1 : t ≤ t_hat + 1 / (1024 * A) := by linarith [herr_abs.1]
      have h2 : 1 / (4 * A) + 1 / (1024 * A) = 257 / (1024 * A) := by field_simp [hA_pos.ne']; ring
      linarith
    have hΔ_le_pi : Δ_H ≤ Real.pi * Λ * t := by
      rw [hΔ_eq]
      have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le (by positivity)
      calc lamH * Real.sin (Real.pi * t)
          ≤ lamH * (Real.pi * t) := mul_le_mul_of_nonneg_left hsin_le hlam.le
        _ ≤ Λ * (Real.pi * t) := mul_le_mul_of_nonneg_right hΛ_lo (by positivity)
        _ = Real.pi * Λ * t := by ring
    refine ⟨hΔ_le_pi, ?_⟩
    have hΛ_eq : Λ = A * τ := by dsimp only [A]; field_simp [hτ.ne']
    calc Real.pi * Λ * t
        ≤ Real.pi * Λ * (257 / (1024 * A)) := mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = Real.pi * (257 / 1024) * τ := by rw [hΛ_eq]; field_simp [hA_pos.ne']
      _ ≤ (16 / 5) * (257 / 1024) * τ := by nlinarith [hpi_le, hτ]
      _ < τ := by nlinarith [hτ]
  · intro hbig
    have ht_hat_gt : 1 / (4 * A) < t_hat := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * A)]; linarith
    have ht_gt : 255 / (1024 * A) < t := by
      have h1 : t_hat - 1 / (1024 * A) ≤ t := by linarith [herr_abs.2]
      have h2 : 1 / (4 * A) - 1 / (1024 * A) = 255 / (1024 * A) := by field_simp [hA_pos.ne']; ring
      linarith
    have hΔ_ge : Δ_H ≥ 2 * lamH * t := by
      rw [hΔ_eq]
      have hJ := sin_pi_mul_ge_two_mul ht0 ht1
      nlinarith [hlam]
    have hΔ_gt : 2 * lamH * t > τ / 3 := by
      have hlam_ge : (A - 1 / 4) * τ ≤ lamH := by
        have hΛ_eq : Λ = A * τ := by dsimp only [A]; field_simp [hτ.ne']
        linarith
      have hA_fac : (3 / 4 : ℝ) * A < A - 1 / 4 := by linarith [hA_gt]
      have hlam_gt : (3 / 4 : ℝ) * A * τ < lamH := by nlinarith [hA_fac, hτ, hlam_ge]
      calc 2 * lamH * t
          > 2 * ((3 / 4 : ℝ) * A * τ) * (255 / (1024 * A)) := by
            have ht_pos : 0 < 255 / (1024 * A) := by positivity
            have h1 : 2 * ((3 / 4 : ℝ) * A * τ) < 2 * lamH := by linarith
            nlinarith
        _ = (765 / 2048 : ℝ) * τ := by field_simp [hA_pos.ne']; ring
        _ > τ / 3 := by nlinarith [hτ]
    have ht_hat_pos : 0 < t_hat := lt_trans (by positivity) ht_hat_gt
    -- Choose the least `r : ℕ` with `(2 * r + 1) * t_hat ≥ 1 / 4`.
    have hex_r : ∃ r : ℕ, 1 / 4 ≤ ((2 * r + 1 : ℕ) : ℝ) * t_hat := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * t_hat))
      refine ⟨N, ?_⟩
      have h1 : 1 / 4 < (N : ℝ) * t_hat := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * t_hat)).mp hN |> fun h => by linarith
      have h2 : (N : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * N + 1)
      nlinarith
    classical
    obtain ⟨r, hk_ge, hk_min⟩ : ∃ r : ℕ,
        1 / 4 ≤ ((2 * r + 1 : ℕ) : ℝ) * t_hat ∧
        ∀ r' < r, ((2 * r' + 1 : ℕ) : ℝ) * t_hat < 1 / 4 :=
      ⟨Nat.find hex_r, Nat.find_spec hex_r, fun r' hr' => not_le.mp (Nat.find_min hex_r hr')⟩
    set k : ℕ := 2 * r + 1
    have ht_hat_le_half : t_hat ≤ 1 / 2 + 1 / 1024 := by
      have h1 : 1 / (1024 * A) ≤ 1 / 1024 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [herr_abs.2, ht1]
    have hk_upper : (k : ℝ) * t_hat ≤ 3 / 4 ∧ (k : ℝ) < 3 * A := by
      by_cases hr0 : r = 0
      · have hk1 : k = 1 := by simp [k, hr0]
        rw [hk1, Nat.cast_one, one_mul]
        exact ⟨by linarith, by linarith⟩
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hprev := hk_min (r - 1) (by omega)
        have hprev0 := hk_min 0 hr_pos
        have ht_hat_lt_q : t_hat < 1 / 4 := by simpa using hprev0
        have hk_split : (k : ℝ) = ((2 * (r - 1) + 1 : ℕ) : ℝ) + 2 := by
          have : k = (2 * (r - 1) + 1) + 2 := by dsimp only [k]; omega
          exact_mod_cast this
        constructor
        · rw [hk_split]; nlinarith
        · have hkm2_lt : ((2 * (r - 1) + 1 : ℕ) : ℝ) < A := by
            have h1 : ((2 * (r - 1) + 1 : ℕ) : ℝ) * (1 / (4 * A)) < 1 / 4 := by
              have hpos : (0 : ℝ) < ((2 * (r - 1) + 1 : ℕ) : ℝ) := by positivity
              nlinarith
            have h2 : ((2 * (r - 1) + 1 : ℕ) : ℝ) / (4 * A) < 1 / 4 := by
              rwa [mul_one_div] at h1
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * A)] at h2
            linarith
          rw [hk_split]; linarith
    have hu_bounds : ∀ u ∈ Set.uIcc t t_hat,
        1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * u) ∧
        ∃ dR : ℝ, HasDerivAt (calibRatio k) dR u ∧
          |dR| ≤ Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) ∧
          Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) < 40 := by
      intro u hu
      have hu_close : |u - t_hat| ≤ 1 / (1024 * A) := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]; constructor <;> linarith [herr_abs.1, herr_abs.2]
        · rw [abs_le]; constructor <;> linarith [herr_abs.1, herr_abs.2]
      have hku_diff : |(k : ℝ) * u - (k : ℝ) * t_hat| < 3 / 1024 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |u - t_hat|
            ≤ (k : ℝ) * (1 / (1024 * A)) := mul_le_mul_of_nonneg_left hu_close (Nat.cast_nonneg k)
          _ < (3 * A) * (1 / (1024 * A)) :=
              mul_lt_mul_of_pos_right hk_upper.2 (by positivity)
          _ = 3 / 1024 := by field_simp [hA_pos.ne']
      have hku_abs := abs_lt.mp hku_diff
      have hku_lo : 1 / 6 ≤ (k : ℝ) * u := by linarith
      have hku_hi : (k : ℝ) * u ≤ 5 / 6 := by linarith [hk_upper.1]
      have hku_hi' : (k : ℝ) * u ≤ 771 / 1024 := by linarith [hk_upper.1]
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hu0 : 0 ≤ u := by nlinarith only [hku_lo, hk1_ge]
      have hu_le1 : u ≤ 1 := by nlinarith only [hku_hi, hk1_ge, hu0]
      have hsin_ge : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * u) := by
        rw [mul_assoc]; exact sin_pi_ge_half_of_mem hku_lo hku_hi
      have hsin_ne : Real.sin (Real.pi * (k : ℝ) * u) ≠ 0 := by linarith only [hsin_ge]
      -- Differentiate `calibRatio k u = sin(π u) / sin(π k u)`.
      have hnum : HasDerivAt (fun x => Real.sin (Real.pi * x)) (Real.cos (Real.pi * u) * Real.pi) u := by
        have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi u := by
          simpa using (hasDerivAt_id u).const_mul Real.pi
        exact (Real.hasDerivAt_sin (Real.pi * u)).comp u h1
      have hden : HasDerivAt (fun x => Real.sin (Real.pi * (k : ℝ) * x))
          (Real.cos (Real.pi * (k : ℝ) * u) * (Real.pi * (k : ℝ))) u := by
        have h1 : HasDerivAt (fun x : ℝ => Real.pi * (k : ℝ) * x) (Real.pi * (k : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (Real.pi * (k : ℝ))
        exact (Real.hasDerivAt_sin (Real.pi * (k : ℝ) * u)).comp u h1
      have hdiv := hnum.div hden hsin_ne
      set dR := (Real.cos (Real.pi * u) * Real.pi * Real.sin (Real.pi * (k : ℝ) * u) -
          Real.sin (Real.pi * u) * (Real.cos (Real.pi * (k : ℝ) * u) * (Real.pi * (k : ℝ)))) /
          Real.sin (Real.pi * (k : ℝ) * u) ^ 2
      have hsin_u_abs : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
        have hnonneg : 0 ≤ Real.pi * u := by positivity
        have hle_pi : Real.pi * u ≤ Real.pi := by nlinarith only [hu_le1, Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * u) := Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi
        rw [abs_of_nonneg hsin_nn]
        exact Real.sin_le hnonneg
      have hku_nn : 0 ≤ (k : ℝ) * u := by linarith only [hku_lo]
      have hdR_le : |dR| ≤ Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) := by
        have hSpos : 0 < Real.sin (Real.pi * (k : ℝ) * u) := by linarith only [hsin_ge]
        have hsplit : dR = Real.pi * Real.cos (Real.pi * u) / Real.sin (Real.pi * (k : ℝ) * u) -
            Real.pi * (k : ℝ) * Real.sin (Real.pi * u) * Real.cos (Real.pi * (k : ℝ) * u) /
              Real.sin (Real.pi * (k : ℝ) * u) ^ 2 := by
          dsimp only [dR]; field_simp [hsin_ne]
        rw [hsplit]
        have ht1' : |Real.pi * Real.cos (Real.pi * u) / Real.sin (Real.pi * (k : ℝ) * u)| ≤ 2 * Real.pi := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hSpos, div_le_iff₀ hSpos]
          have hcos1 := Real.abs_cos_le_one (Real.pi * u)
          nlinarith only [Real.pi_pos, hcos1, hsin_ge]
        have ht2' : |Real.pi * (k : ℝ) * Real.sin (Real.pi * u) * Real.cos (Real.pi * (k : ℝ) * u) /
            Real.sin (Real.pi * (k : ℝ) * u) ^ 2| ≤ 4 * Real.pi ^ 2 * (k : ℝ) * u := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos (sq_pos_of_pos hSpos),
            div_le_iff₀ (sq_pos_of_pos hSpos)]
          have hcos1 := Real.abs_cos_le_one (Real.pi * (k : ℝ) * u)
          have hS2 : 1 / 4 ≤ Real.sin (Real.pi * (k : ℝ) * u) ^ 2 := by nlinarith only [hsin_ge]
          have hnum_le : Real.pi * (k : ℝ) * |Real.sin (Real.pi * u)| * |Real.cos (Real.pi * (k : ℝ) * u)| ≤
              Real.pi * (k : ℝ) * (Real.pi * u) * 1 := by
            have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
            gcongr
          have hprod_nn : 0 ≤ Real.pi ^ 2 * ((k : ℝ) * u) := mul_nonneg (sq_nonneg Real.pi) hku_nn
          nlinarith only [hnum_le, hS2, hprod_nn]
        calc |Real.pi * Real.cos (Real.pi * u) / Real.sin (Real.pi * (k : ℝ) * u) -
              Real.pi * (k : ℝ) * Real.sin (Real.pi * u) * Real.cos (Real.pi * (k : ℝ) * u) /
                Real.sin (Real.pi * (k : ℝ) * u) ^ 2|
            ≤ |Real.pi * Real.cos (Real.pi * u) / Real.sin (Real.pi * (k : ℝ) * u)| +
              |Real.pi * (k : ℝ) * Real.sin (Real.pi * u) * Real.cos (Real.pi * (k : ℝ) * u) /
                Real.sin (Real.pi * (k : ℝ) * u) ^ 2| := abs_sub _ _
          _ ≤ 2 * Real.pi + 4 * Real.pi ^ 2 * (k : ℝ) * u := add_le_add ht1' ht2'
          _ = Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) := by ring
      have hlt40 : Real.pi * (2 + 4 * Real.pi * (k : ℝ) * u) < 40 := by
        have h1 : 4 * Real.pi * (k : ℝ) * u ≤ 4 * (16 / 5) * (771 / 1024) := by
          nlinarith only [hpi_le, Real.pi_pos, hku_hi', hku_nn]
        nlinarith only [h1, hpi_le, Real.pi_pos]
      exact ⟨hsin_ge, ⟨dR, hdiv, hdR_le, hlt40⟩⟩
    have hf_range : Δ_H ≤ lamH * calibRatio k t ∧ lamH * calibRatio k t ≤ 2 * Δ_H := by
      have hsin_ge := (hu_bounds t Set.left_mem_uIcc).1
      have hsin_le : Real.sin (Real.pi * (k : ℝ) * t) ≤ 1 := Real.sin_le_one _
      have hSpos : 0 < Real.sin (Real.pi * (k : ℝ) * t) := by linarith only [hsin_ge]
      have hf_eq : lamH * calibRatio k t = Δ_H / Real.sin (Real.pi * (k : ℝ) * t) := by
        unfold calibRatio; rw [hsin_t]; field_simp [hlam.ne', hSpos.ne']
      rw [hf_eq]
      constructor
      · rw [le_div_iff₀ hSpos]; nlinarith only [hΔ0, hsin_le]
      · rw [div_le_iff₀ hSpos]; nlinarith only [hΔ0, hsin_ge]
    have hmvt_diff : |lamH * calibRatio k t_hat - lamH * calibRatio k t| ≤ (3 / 64 : ℝ) * τ := by
      have hR_mvt : |calibRatio k t_hat - calibRatio k t| ≤ 40 * |t_hat - t| := by
        have hconv : Convex ℝ (Set.uIcc t t_hat) := convex_uIcc t t_hat
        have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := calibRatio k) (f' := fun u => deriv (calibRatio k) u)
          (s := Set.uIcc t t_hat) (C := 40)
          (fun u hu => by
            rcases (hu_bounds u hu).2 with ⟨dR, hdR, _, _⟩
            rw [hdR.deriv]; exact hdR.hasDerivWithinAt)
          (fun u hu => by
            rcases (hu_bounds u hu).2 with ⟨dR, hdR, hle, h40⟩
            rw [hdR.deriv, Real.norm_eq_abs]; linarith only [hle, h40])
          hconv Set.left_mem_uIcc Set.right_mem_uIcc
        simpa only [Real.norm_eq_abs] using hbd
      have hΛ_eq : Λ = A * τ := by dsimp only [A]; field_simp [hτ.ne']
      calc |lamH * calibRatio k t_hat - lamH * calibRatio k t|
          = lamH * |calibRatio k t_hat - calibRatio k t| := by
            rw [← mul_sub, abs_mul, abs_of_pos hlam]
        _ ≤ lamH * (40 * |t_hat - t|) := mul_le_mul_of_nonneg_left hR_mvt hlam.le
        _ ≤ Λ * (40 * (1 / (1024 * A))) := by
            have h1 : 0 ≤ 40 * |t_hat - t| := by positivity
            have h2 : 40 * |t_hat - t| ≤ 40 * (1 / (1024 * A)) := by linarith only [ht_err]
            calc lamH * (40 * |t_hat - t|)
                ≤ Λ * (40 * |t_hat - t|) := mul_le_mul_of_nonneg_right hΛ_lo h1
              _ ≤ Λ * (40 * (1 / (1024 * A))) := mul_le_mul_of_nonneg_left h2 hΛ_pos.le
        _ = (40 / 1024 : ℝ) * τ := by rw [hΛ_eq]; field_simp [hA_pos.ne']
        _ ≤ (3 / 64 : ℝ) * τ := by linarith only [hτ]
    refine ⟨hΔ_ge, hΔ_gt, r, ⟨hk_ge, hk_min⟩, hk_upper, hu_bounds, hf_range, ?_⟩
    intro f_tilde hf_round
    calc |f_tilde - lamH * calibRatio k t|
        = |(f_tilde - lamH * calibRatio k t_hat) + (lamH * calibRatio k t_hat - lamH * calibRatio k t)| := by ring_nf
      _ ≤ |f_tilde - lamH * calibRatio k t_hat| + |lamH * calibRatio k t_hat - lamH * calibRatio k t| :=
          abs_add_le _ _
      _ ≤ τ / 64 + (3 / 64 : ℝ) * τ := add_le_add hf_round hmvt_diff
      _ = τ / 16 := by ring

/-! ### Self-Contained Grover Phase-Estimation Calibration (`[BHMT02, Thm. 11]`) -/

/-- Circular turn distance `min(y/M, 1 - y/M) ∈ [0, 1/2]` of QPE grid point `y : Fin M` to `0`. -/
def circTurnDist {M : ℕ} (y : Fin M) : ℝ :=
  min ((y.val : ℝ) / (M : ℝ)) (1 - (y.val : ℝ) / (M : ℝ))

/-- Circular arc distance on `ℝ / ℤ`, valued in `[0, 1/2]`. -/
def circArcDist (a b : ℝ) : ℝ :=
  min (Int.fract (a - b)) (1 - Int.fract (a - b))

lemma circArcDist_nonneg (a b : ℝ) : 0 ≤ circArcDist a b :=
  le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (a - b)])

/-- Exact QPE Fejér kernel probability at grid point `y : Fin M` for eigenphase `θ` (in turns):
    `K_M(θ, y) = M^{-2} ‖∑_{x=0}^{M-1} exp(2π i x (θ - y/M))‖^2`. -/
def fejerKernel (M : ℕ) (θ : ℝ) (y : Fin M) : ℝ :=
  (‖∑ x : Fin M, Complex.exp ((2 * Real.pi * (x.val : ℝ) * (θ - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)‖ /
    (M : ℝ)) ^ 2

/-- Genuine quantum phase estimation state `(QFT† ⊗ I) (ctrl-G^x) (|unif⟩ ⊗ |w⟩)` on `Fin M × α`. -/
def qpeState {α : Type} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (hG : G ∈ Matrix.unitaryGroup α ℂ)
    (w : α → ℂ) (hw : vecNormSq w = 1) (M : ℕ) (hM : 0 < M) : Ket (Fin M × α) :=
  ⟨fun p => (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin M,
      Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.1.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
      ((G ^ x.val) *ᵥ w) p.2, by
    -- Parseval / unitarity of inverse QFT on `Fin M` and unitarity of `G ^ x`.
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hortho : ∀ x₁ x₂ : Fin M,
        ∑ y : Fin M,
          star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
          Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) =
        if x₁ = x₂ then (M : ℂ) else 0 := by
      intro x₁ x₂
      have hterm : ∀ y : Fin M,
          star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
          Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) =
          (Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)) ^ y.val := by
        intro y
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          ← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      simp_rw [hterm]
      by_cases h : x₁ = x₂
      · subst h
        simp [Finset.sum_const, Finset.card_univ]
      · simp only [h, ↓reduceIte]
        set ω := Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)
        have hωM : ω ^ M = 1 := by
          dsimp only [ω]
          rw [← Complex.exp_nat_mul]
          have harg : (M : ℂ) * (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I) =
              (((x₁.val : ℤ) - (x₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hMne]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨k, hk⟩
          have him := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_im,
            Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
          have hdiv : ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ) = (k : ℝ) := by
            have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            have hmul : (2 * Real.pi) * (((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) = (2 * Real.pi) * (k : ℝ) := by
              rw [← mul_div_assoc]; linarith [him]
            exact mul_left_cancel₀ h2pi hmul
          have hlt : |((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)| < 1 := by
            rw [abs_div, abs_of_pos hMpos, div_lt_one hMpos, abs_lt]
            have hx1 : (x₁.val : ℝ) < (M : ℝ) := by exact_mod_cast x₁.isLt
            have hx2 : (x₂.val : ℝ) < (M : ℝ) := by exact_mod_cast x₂.isLt
            have hx1' : (0 : ℝ) ≤ x₁.val := Nat.cast_nonneg _
            have hx2' : (0 : ℝ) ≤ x₂.val := Nat.cast_nonneg _
            constructor <;> linarith
          rw [hdiv] at hlt
          have hk0 : k = 0 := by
            have habs : |(k : ℝ)| < 1 := hlt
            rw [← Int.cast_abs] at habs
            have hk1 : |k| < 1 := by exact_mod_cast habs
            rcases abs_lt.mp hk1 with ⟨h1, h2⟩
            omega
          subst hk0
          have hxeq : (x₁.val : ℝ) = (x₂.val : ℝ) := by
            simp only [Int.cast_zero, div_eq_zero_iff, hMpos.ne', or_false, sub_eq_zero] at hdiv
            exact hdiv
          exact h (Fin.ext (by exact_mod_cast hxeq))
        have hgeom : (ω - 1) * ∑ y : Fin M, ω ^ y.val = ω ^ M - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n), mul_comm]
          exact geom_sum_mul ω M
        rw [hωM, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)
    -- Compute `∑ y, ∑ z, ‖ψ(y,z)‖^2 = 1` via `Complex.ofReal_injective`.
    have hsumC : ((∑ p : Fin M × α,
        ‖(((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin M,
          Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.1.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
          ((G ^ x.val) *ᵥ w) p.2‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, Fintype.sum_prod_type]
      have hexp : ∀ (y : Fin M) (z : α),
          ((‖(((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin M,
            Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
            ((G ^ x.val) *ᵥ w) z‖ ^ 2 : ℝ) : ℂ) =
          ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
          ∑ x₁ : Fin M, ∑ x₂ : Fin M,
            (star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
              Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
            (star (((G ^ x₁.val) *ᵥ w) z) * ((G ^ x₂.val) *ᵥ w) z) := by
        intro y z
        set c : ℂ := (((M : ℝ)⁻¹ : ℝ) : ℂ)
        have hc : star c = c := by simp [c]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, ← Complex.star_def,
          star_mul, hc, star_sum]
        have hst : (∑ x₁ : Fin M, star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
              ((G ^ x₁.val) *ᵥ w) z)) =
            ∑ x₁ : Fin M, star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
              star (((G ^ x₁.val) *ᵥ w) z) := by
          refine Finset.sum_congr rfl fun x₁ _ => by rw [star_mul, mul_comm]
        rw [hst]
        calc (∑ x₁ : Fin M,
                star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                star (((G ^ x₁.val) *ᵥ w) z)) * c * (c * ∑ x₂ : Fin M,
                Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
                ((G ^ x₂.val) *ᵥ w) z)
            = (c * c) * ((∑ x₁ : Fin M,
                star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                star (((G ^ x₁.val) *ᵥ w) z)) *
                (∑ x₂ : Fin M,
                Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
                ((G ^ x₂.val) *ᵥ w) z)) := by ring
          _ = (c * c) * ∑ x₁ : Fin M, ∑ x₂ : Fin M,
                (star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                  Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                (star (((G ^ x₁.val) *ᵥ w) z) * ((G ^ x₂.val) *ᵥ w) z) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₂ _ => by ring
      simp_rw [hexp, ← Finset.mul_sum]
      calc ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∑ y : Fin M, ∑ z : α, ∑ x₁ : Fin M, ∑ x₂ : Fin M,
              (star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
              (star (((G ^ x₁.val) *ᵥ w) z) * ((G ^ x₂.val) *ᵥ w) z)
          = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∑ z : α, ∑ x₁ : Fin M, ∑ x₂ : Fin M,
              (∑ y : Fin M,
                star (Complex.exp ((-(2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
                Complex.exp ((-(2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
              (star (((G ^ x₁.val) *ᵥ w) z) * ((G ^ x₂.val) *ᵥ w) z) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₂ _ => by rw [Finset.sum_mul]
        _ = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∑ z : α, ∑ x₁ : Fin M, (M : ℂ) * (star (((G ^ x₁.val) *ᵥ w) z) * ((G ^ x₁.val) *ᵥ w) z) := by
              congr 1
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x₁ _ => ?_
              simp_rw [hortho]
              rw [Finset.sum_eq_single x₁]
              · simp
              · intro x₂ _ hx₂; simp [Ne.symm hx₂]
              · simp
        _ = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∑ x₁ : Fin M, (M : ℂ) * vecInner ((G ^ x₁.val) *ᵥ w) ((G ^ x₁.val) *ᵥ w) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ => by rw [← Finset.mul_sum]; rfl
        _ = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) * ((M : ℂ) * (M : ℂ)) := by
              congr 1
              have hunit : ∀ x₁ : Fin M,
                  (M : ℂ) * vecInner ((G ^ x₁.val) *ᵥ w) ((G ^ x₁.val) *ᵥ w) = (M : ℂ) := by
                intro x₁
                rw [vecInner_self_eq_ofReal, vecNormSq_unitary_mulVec (Submonoid.pow_mem _ hG x₁.val),
                  hw, Complex.ofReal_one, mul_one]
              simp_rw [hunit]
              simp [Finset.sum_const, Finset.card_univ]
        _ = 1 := by push_cast; field_simp [hMne]
    exact Complex.ofReal_injective (by simpa using hsumC)⟩

private def qpeProjMat (M : ℕ) (α : Type) [DecidableEq α] (y : Fin M) :
    HermitianMat (Fin M × α) ℂ :=
  ⟨Matrix.of fun p q => if p.1 = y ∧ q.1 = y ∧ p.2 = q.2 then 1 else 0, by
    change (Matrix.of fun p q : Fin M × α => if p.1 = y ∧ q.1 = y ∧ p.2 = q.2 then (1 : ℂ) else 0)ᴴ = _
    ext ⟨y₁, z₁⟩ ⟨y₂, z₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : y₁ = y <;> by_cases h2 : y₂ = y <;> by_cases hz : z₁ = z₂ <;>
      simp [h1, h2, hz, eq_comm]⟩

private lemma qpeProjMat_mat (M : ℕ) (α : Type) [DecidableEq α] (y : Fin M) :
    (qpeProjMat M α y).mat = Matrix.of fun p q => if p.1 = y ∧ q.1 = y ∧ p.2 = q.2 then 1 else 0 := rfl

/-- Projective computational-basis POVM measuring the `Fin M` phase register of `Fin M × α`. -/
def qpePhasePOVM (M : ℕ) (α : Type) [Fintype α] [DecidableEq α] : POVM (Fin M) (Fin M × α) where
  mats := fun y => qpeProjMat M α y
  nonneg := fun y => by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(qpeProjMat M α y).H, fun v => ?_⟩
    rw [qpeProjMat_mat]
    have hval : star v ⬝ᵥ ((Matrix.of fun p q : Fin M × α =>
        if p.1 = y ∧ q.1 = y ∧ p.2 = q.2 then (1 : ℂ) else 0) *ᵥ v) =
        ((∑ z : α, ‖v (y, z)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single z]
          · simp only [and_self, ↓reduceIte, one_mul, Pi.star_apply, Complex.star_def]
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · intro z' _ hz'; simp [Ne.symm hz']
          · simp
        · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp [hy']
        · simp
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z _ => ?_
        have hzero : ∑ y'' : Fin M, ∑ z' : α,
            (if y' = y ∧ y'' = y ∧ z = z' then (1 : ℂ) else 0) * v (y'', z') = 0 :=
          Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun z' _ => by simp [hy']
        rw [hzero, mul_zero]
      · simp
    rw [hval]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  normalized := by
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext ⟨y₁, z₁⟩ ⟨y₂, z₂⟩
    simp only [Matrix.sum_apply, qpeProjMat_mat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single y₁]
    · by_cases hy : y₁ = y₂ <;> by_cases hz : z₁ = z₂ <;> simp [hy, hz, eq_comm]
    · intro y _ hy; simp [Ne.symm hy]
    · simp

/-- Exact Born-rule measurement law of `qpePhasePOVM` on `qpeState` equals the Fejér mixture
    for ANY `G`-invariant orthogonal eigenstate decomposition
    `G^x w = e^{2π i x t} v₁ + e^{-2π i x t} v₂` (including endpoints where `v₂ = 0`). -/
lemma qpe_born_eq_fejer {α : Type} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (hG : G ∈ Matrix.unitaryGroup α ℂ)
    (w : α → ℂ) (hw : vecNormSq w = 1) (M : ℕ) (hM : 0 < M) (t : ℝ)
    (v₁ v₂ : α → ℂ) (hv12 : vecInner v₁ v₂ = 0)
    (hpow : ∀ x : ℕ,
      (G ^ x) *ᵥ w =
        Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₁ +
        Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₂)
    (y : Fin M) :
    ((qpePhasePOVM M α).measure (MState.pure (qpeState G hG w hw M hM)) y : ℝ) =
      vecNormSq v₁ * fejerKernel M t y + vecNormSq v₂ * fejerKernel M (-t) y := by
  let ψ := qpeState G hG w hw M hM
  have hmeas : ((qpePhasePOVM M α).measure (MState.pure ψ) y : ℝ) =
      ∑ z : α, ‖ψ.vec (y, z)‖ ^ 2 := by
    change (⟪(qpePhasePOVM M α).mats y, (MState.pure ψ).M⟫ : ℝ) = _
    rw [real_inner_comm, ← MState.exp_val, pure_exp_val_eq_vecInner_re]
    have hval : vecInner ψ.vec (((qpePhasePOVM M α).mats y).mat *ᵥ ψ.vec) =
        ((∑ z : α, ‖ψ.vec (y, z)‖ ^ 2 : ℝ) : ℂ) := by
      unfold vecInner
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hmv : (((qpePhasePOVM M α).mats y).mat *ᵥ ψ.vec) (y, z) = ψ.vec (y, z) := by
          simp only [Matrix.mulVec, dotProduct, qpePhasePOVM, qpeProjMat_mat, Matrix.of_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single z] <;> simp (config := { contextual := true }) [Ne.symm]
          · intro y' _ hy'; refine Finset.sum_eq_zero fun z' _ => by simp [hy']
          · simp
        rw [hmv, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z _ => ?_
        have hmv : (((qpePhasePOVM M α).mats y).mat *ᵥ ψ.vec) (y', z) = 0 := by
          simp only [Matrix.mulVec, dotProduct, qpePhasePOVM, qpeProjMat_mat, Matrix.of_apply, Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun z' _ => by simp [hy']
        rw [hmv, mul_zero]
      · simp
    rw [hval, Complex.ofReal_re]
  rw [hmeas]
  let S₁ : ℂ := ∑ x : Fin M, Complex.exp ((2 * Real.pi * (x.val : ℝ) * (t - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)
  let S₂ : ℂ := ∑ x : Fin M, Complex.exp ((2 * Real.pi * (x.val : ℝ) * (-t - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)
  have hvec : (fun z : α => ψ.vec (y, z)) =
      ((((M : ℝ)⁻¹ : ℝ) : ℂ) * S₁) • v₁ + ((((M : ℝ)⁻¹ : ℝ) : ℂ) * S₂) • v₂ := by
    funext z
    simp only [ψ, qpeState, hpow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ x : Fin M,
        Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
          (Complex.exp ((2 * Real.pi * (x.val : ℝ) * t : ℝ) * Complex.I) * v₁ z) =
        S₁ * v₁ z := by
      dsimp only [S₁]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * (x.val : ℝ) * t : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (x.val : ℝ) * (t - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_assoc, hexp]
    have h2 : ∑ x : Fin M,
        Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
          (Complex.exp (-(2 * Real.pi * (x.val : ℝ) * t : ℝ) * Complex.I) * v₂ z) =
        S₂ * v₂ z := by
      dsimp only [S₂]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * (x.val : ℝ) * t : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (x.val : ℝ) * (-t - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_assoc, hexp]
    rw [h1, h2]; ring
  change vecNormSq (fun z : α => ψ.vec (y, z)) = _
  have hor : vecInner (((((M : ℝ)⁻¹ : ℝ) : ℂ) * S₁) • v₁) (((((M : ℝ)⁻¹ : ℝ) : ℂ) * S₂) • v₂) = 0 := by
    rw [vecInner_smul_left, vecInner_smul_right, hv12, mul_zero, mul_zero]
  rw [hvec, vecNormSq_add_orthog hor, vecNormSq_smul, vecNormSq_smul]
  unfold fejerKernel
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hMpos.le), mul_pow, div_pow, inv_pow, S₁, S₂]
  ring

/-- Pointwise Fejér kernel upper bound `K_M(θ, y) ≤ 1 / (4 (M * circArcDist (y/M) θ)^2)`
    whenever `0 < circArcDist (y/M) θ`. -/
lemma fejerKernel_le_inv_sq {M : ℕ} (hM : 0 < M) (θ : ℝ) (y : Fin M)
    (hδ : 0 < circArcDist ((y.val : ℝ) / (M : ℝ)) θ) :
    fejerKernel M θ y ≤ 1 / (4 * ((M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ) ^ 2) := by
  set α := θ - (y.val : ℝ) / (M : ℝ)
  set δ := circArcDist ((y.val : ℝ) / (M : ℝ)) θ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ, circArcDist]
    rcases le_total (Int.fract ((y.val : ℝ) / (M : ℝ) - θ)) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  -- `|sin(π α)| = sin(π δ) ≥ 2 δ`!
  have hsin_eq : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * δ) := by
    set u := (y.val : ℝ) / (M : ℝ) - θ
    have hαu : α = -u := by dsimp only [α, u]; ring
    rw [hαu, mul_neg, Real.sin_neg, abs_neg]
    have hu_split : u = Int.fract u + (⌊u⌋ : ℝ) := by rw [Int.fract]; ring
    rw [hu_split, mul_add, mul_comm Real.pi (⌊u⌋ : ℝ), Real.sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]
    have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hf1 : Int.fract u < 1 := Int.fract_lt_one u
    have hsin_nn : 0 ≤ Real.sin (Real.pi * Int.fract u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nn]
    dsimp only [δ, circArcDist]
    rcases le_total (Int.fract u) (1 / 2) with h | h
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), show Real.pi * (1 - Int.fract u) = Real.pi - Real.pi * Int.fract u by ring,
        Real.sin_pi_sub]
  have hsin_ge : 2 * δ ≤ |Real.sin (Real.pi * α)| := by
    rw [hsin_eq]; exact sin_pi_mul_ge_two_mul hδ.le hδ_le
  -- Geometric sum bound: `‖∑_{x<M} e^{2π i x α}‖ = ‖e^{2π i M α} - 1‖ / ‖e^{2π i α} - 1‖ ≤ 2 / (2 |sin(π α)|) = 1 / |sin(π α)|`.
  set ω := Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I)
  have hnorm_diff : ∀ β : ℝ, ‖Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I) - 1‖ =
      2 * |Real.sin (Real.pi * β)| := by
    intro β
    have hfac : Complex.exp ((2 * Real.pi * β : ℝ) * Complex.I) - 1 =
        Complex.exp ((Real.pi * β : ℝ) * Complex.I) *
          (Complex.exp ((Real.pi * β : ℝ) * Complex.I) - Complex.exp (-(Real.pi * β : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · rw [show (Real.pi * β : ℝ) * Complex.I + -(Real.pi * β : ℝ) * Complex.I = 0 by ring, Complex.exp_zero]
    have hsin_c : Complex.exp ((Real.pi * β : ℝ) * Complex.I) -
        Complex.exp (-(Real.pi * β : ℝ) * Complex.I) =
        ((2 * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, show -(Real.pi * β : ℝ) * Complex.I = ((-(Real.pi * β) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hfac, hsin_c, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  have hω_sub_norm : ‖ω - 1‖ = 2 * |Real.sin (Real.pi * α)| := hnorm_diff α
  have hω_ne : ω ≠ 1 := by
    intro h1
    have h0 : ‖ω - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hω_sub_norm] at h0
    linarith
  have hsum_eq : (∑ x : Fin M, Complex.exp ((2 * Real.pi * (x.val : ℝ) * α : ℝ) * Complex.I)) =
      ∑ x : Fin M, ω ^ x.val := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hgeom : (ω - 1) * (∑ x : Fin M, ω ^ x.val) = ω ^ M - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n), mul_comm]
    exact geom_sum_mul ω M
  have hnum_le : ‖ω ^ M - 1‖ ≤ 2 := by
    calc ‖ω ^ M - 1‖ ≤ ‖ω ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ω‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, one_pow]; norm_num
  have hsum_norm : ‖∑ x : Fin M, ω ^ x.val‖ ≤ 1 / (2 * δ) := by
    have hmul_norm : ‖ω - 1‖ * ‖∑ x : Fin M, ω ^ x.val‖ = ‖ω ^ M - 1‖ := by
      rw [← norm_mul, hgeom]
    have hpos : 0 < 2 * |Real.sin (Real.pi * α)| := by linarith
    calc ‖∑ x : Fin M, ω ^ x.val‖
        = ‖ω ^ M - 1‖ / (2 * |Real.sin (Real.pi * α)|) := by
          rw [← hω_sub_norm, eq_div_iff (by linarith : ‖ω - 1‖ ≠ 0), mul_comm]; exact hmul_norm
      _ ≤ 2 / (2 * (2 * δ)) := by
          gcongr
      _ = 1 / (2 * δ) := by field_simp [hδ.ne']
  unfold fejerKernel
  rw [show (∑ x : Fin M, Complex.exp ((2 * Real.pi * (x.val : ℝ) * (θ - (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) =
      ∑ x : Fin M, ω ^ x.val from hsum_eq]
  have hquot : ‖∑ x : Fin M, ω ^ x.val‖ / (M : ℝ) ≤ 1 / (2 * (M : ℝ) * δ) := by
    calc ‖∑ x : Fin M, ω ^ x.val‖ / (M : ℝ)
        ≤ (1 / (2 * δ)) / (M : ℝ) := div_le_div_of_nonneg_right hsum_norm hMpos.le
      _ = 1 / (2 * (M : ℝ) * δ) := by field_simp [hMpos.ne', hδ.ne']
  calc (‖∑ x : Fin M, ω ^ x.val‖ / (M : ℝ)) ^ 2
      ≤ (1 / (2 * (M : ℝ) * δ)) ^ 2 := by
        gcongr
    _ = 1 / (4 * ((M : ℝ) * δ) ^ 2) := by ring

/-- Single-phase Fejér tail bound: `∑_{y : circArcDist(y/M, θ) > 8/M} K_M(θ, y) ≤ 1 / 8`. -/
lemma fejer_single_tail {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin M => (8 : ℝ) / (M : ℝ) < circArcDist ((y.val : ℝ) / (M : ℝ)) θ),
      fejerKernel M θ y ≤ 1 / 8 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let bad := Finset.univ.filter (fun y : Fin M => (8 : ℝ) / (M : ℝ) < circArcDist ((y.val : ℝ) / (M : ℝ)) θ)
  let bucket : Fin M → ℕ := fun y => Nat.floor ((M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ)
  -- Every `y ∈ bad` satisfies `8 ≤ bucket y ≤ M`, and `fejerKernel M θ y ≤ 1 / (4 * (bucket y)^2)`.
  have hbucket_mem : ∀ y ∈ bad, bucket y ∈ Finset.Icc 8 M := by
    intro y hy
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hgt : (8 : ℝ) < (M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ := by
      rwa [div_lt_iff₀ hMpos, mul_comm] at hy
    have hle : (M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ ≤ (M : ℝ) := by
      have hd1 : circArcDist ((y.val : ℝ) / (M : ℝ)) θ ≤ 1 / 2 := by
        unfold circArcDist
        rcases le_total (Int.fract ((y.val : ℝ) / (M : ℝ) - θ)) (1 / 2) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      nlinarith
    simp only [Finset.mem_Icc]
    exact ⟨Nat.le_floor (by linarith), Nat.floor_le_of_le hle⟩
  -- Signed representative `r_y ∈ (-M/2, M/2]` of `y - M θ (mod M)` with `|r_y| = M * circArcDist`,
  -- and for `y₁ ≠ y₂`, `r_{y₁} - r_{y₂}` is a nonzero integer so `|r_{y₁} - r_{y₂}| ≥ 1`!
  let srep : Fin M → ℝ := fun y =>
    let f := Int.fract ((y.val : ℝ) / (M : ℝ) - θ)
    if f ≤ 1 / 2 then (M : ℝ) * f else (M : ℝ) * (f - 1)
  have hsrep_abs : ∀ y : Fin M, |srep y| = (M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ := by
    intro y
    dsimp only [srep, circArcDist]
    set f := Int.fract ((y.val : ℝ) / (M : ℝ) - θ)
    have hf0 : 0 ≤ f := Int.fract_nonneg _
    have hf1 : f < 1 := Int.fract_lt_one _
    split_ifs with h
    · rw [min_eq_left (by linarith), abs_of_nonneg (by positivity)]
    · rw [min_eq_right (by linarith), abs_of_nonpos (by nlinarith)]; ring
  have hsrep_sep : ∀ y₁ y₂ : Fin M, y₁ ≠ y₂ → 1 ≤ |srep y₁ - srep y₂| := by
    intro y₁ y₂ hne
    -- Show `srep y₁ - srep y₂ = ((y₁ - y₂) + M * n : ℤ)` for some integer `n`.
    have hex_int : ∀ y : Fin M, ∃ n : ℤ, srep y = (y.val : ℝ) - (M : ℝ) * θ + (M : ℝ) * (n : ℝ) := by
      intro y
      dsimp only [srep]
      set u := (y.val : ℝ) / (M : ℝ) - θ
      have hMu : (M : ℝ) * Int.fract u = (y.val : ℝ) - (M : ℝ) * θ - (M : ℝ) * (⌊u⌋ : ℝ) := by
        rw [Int.fract]; dsimp only [u]; field_simp [hMpos.ne']
      split_ifs
      · refine ⟨-⌊u⌋, ?_⟩; push_cast; linarith
      · refine ⟨-⌊u⌋ - 1, ?_⟩; push_cast; linarith
    rcases hex_int y₁ with ⟨n₁, hn₁⟩
    rcases hex_int y₂ with ⟨n₂, hn₂⟩
    let d : ℤ := ((y₁.val : ℤ) - (y₂.val : ℤ)) + (M : ℤ) * (n₁ - n₂)
    have hdiff : srep y₁ - srep y₂ = (d : ℝ) := by
      rw [hn₁, hn₂]; dsimp only [d]; push_cast; ring
    have hd_ne : d ≠ 0 := by
      intro h0
      have hy1 : (y₁.val : ℤ) < M := by exact_mod_cast y₁.isLt
      have hy2 : (y₂.val : ℤ) < M := by exact_mod_cast y₂.isLt
      have hmod : (y₁.val : ℤ) - (y₂.val : ℤ) = (M : ℤ) * (n₂ - n₁) := by
        dsimp only [d] at h0; linarith
      have hlt : |(y₁.val : ℤ) - (y₂.val : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hmod, abs_mul, abs_of_pos (by exact_mod_cast hM : (0 : ℤ) < M)] at hlt
      have hn_eq : n₂ - n₁ = 0 := by
        have h1 : |n₂ - n₁| < 1 := by nlinarith
        rcases abs_lt.mp h1 with ⟨ha, hb⟩
        omega
      rw [hn_eq, mul_zero] at hmod
      exact hne (Fin.ext (by omega))
    rw [hdiff, ← Int.cast_abs]
    have hge1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hd_ne
    exact_mod_cast hge1
  -- Hence each bucket `k` contains at most 2 elements of `Fin M` (at most 1 with `srep ≥ 0` and 1 with `srep < 0`).
  have hbucket_card : ∀ k : ℕ, (bad.filter (fun y => bucket y = k)).card ≤ 2 := by
    intro k
    let Spos := (bad.filter (fun y => bucket y = k)).filter (fun y => 0 ≤ srep y)
    let Sneg := (bad.filter (fun y => bucket y = k)).filter (fun y => ¬ 0 ≤ srep y)
    have hcard_split : (bad.filter (fun y => bucket y = k)).card = Spos.card + Sneg.card := by
      rw [← Finset.card_filter_add_card_filter_not (p := fun y => 0 ≤ srep y)]
    have hpos_le : Spos.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      by_contra hne
      simp only [Spos, Finset.mem_filter] at hy₁ hy₂
      have h1_lo : (k : ℝ) ≤ srep y₁ := by
        rw [← abs_of_nonneg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.floor_le (mul_nonneg hMpos.le (circArcDist_nonneg _ _))
      have h1_hi : srep y₁ < (k : ℝ) + 1 := by
        rw [← abs_of_nonneg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.lt_floor_add_one _
      have h2_lo : (k : ℝ) ≤ srep y₂ := by
        rw [← abs_of_nonneg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.floor_le (mul_nonneg hMpos.le (circArcDist_nonneg _ _))
      have h2_hi : srep y₂ < (k : ℝ) + 1 := by
        rw [← abs_of_nonneg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.lt_floor_add_one _
      have hsep := hsrep_sep y₁ y₂ hne
      have : |srep y₁ - srep y₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hneg_le : Sneg.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      by_contra hne
      simp only [Sneg, Finset.mem_filter, not_le] at hy₁ hy₂
      have h1_lo : (k : ℝ) ≤ -srep y₁ := by
        rw [← abs_of_neg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.floor_le (mul_nonneg hMpos.le (circArcDist_nonneg _ _))
      have h1_hi : -srep y₁ < (k : ℝ) + 1 := by
        rw [← abs_of_neg hy₁.2, hsrep_abs, ← hy₁.1.2]
        exact Nat.lt_floor_add_one _
      have h2_lo : (k : ℝ) ≤ -srep y₂ := by
        rw [← abs_of_neg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.floor_le (mul_nonneg hMpos.le (circArcDist_nonneg _ _))
      have h2_hi : -srep y₂ < (k : ℝ) + 1 := by
        rw [← abs_of_neg hy₂.2, hsrep_abs, ← hy₂.1.2]
        exact Nat.lt_floor_add_one _
      have hsep := hsrep_sep y₁ y₂ hne
      have : |srep y₁ - srep y₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    omega
  -- Sum over buckets `k ∈ Icc 8 M` and telescope `1 / k^2 ≤ 1 / (k - 1) - 1 / k`.
  have hsum_bucket :
      ∑ y ∈ bad, fejerKernel M θ y ≤
        ∑ k ∈ Finset.Icc 8 M, (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hbucket_mem]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpt : ∀ y ∈ bad.filter (fun y => bucket y = k),
        fejerKernel M θ y ≤ 1 / (4 * (k : ℝ) ^ 2) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      have hδ_gt : (8 : ℝ) / (M : ℝ) < circArcDist ((y.val : ℝ) / (M : ℝ)) θ :=
        (Finset.mem_filter.mp hy.1).2
      have hδ_pos : 0 < circArcDist ((y.val : ℝ) / (M : ℝ)) θ := lt_trans (by positivity) hδ_gt
      have hle_k : (k : ℝ) ≤ (M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ := by
        rw [← hy.2]; exact Nat.floor_le (mul_nonneg hMpos.le (circArcDist_nonneg _ _))
      calc fejerKernel M θ y
          ≤ 1 / (4 * ((M : ℝ) * circArcDist ((y.val : ℝ) / (M : ℝ)) θ) ^ 2) :=
            fejerKernel_le_inv_sq hM θ y hδ_pos
        _ ≤ 1 / (4 * (k : ℝ) ^ 2) := by gcongr
    have hcard : ((bad.filter (fun y => bucket y = k)).card : ℝ) ≤ 2 := by
      exact_mod_cast hbucket_card k
    have htele : 2 * (1 / (4 * (k : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
        linarith
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hk1.ne']; ring
      rw [hdiff]
      have hle : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hinv : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
        one_div_le_one_div_of_le (mul_pos hk_pos hk1) hle
      have h24 : 2 * (1 / (4 * (k : ℝ) ^ 2)) = (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring
      linarith
    calc ∑ y ∈ bad.filter (fun y => bucket y = k), fejerKernel M θ y
        ≤ ∑ _y ∈ bad.filter (fun y => bucket y = k), (1 / (4 * (k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = ((bad.filter (fun y => bucket y = k)).card : ℝ) * (1 / (4 * (k : ℝ) ^ 2)) := by
          simp
      _ ≤ 2 * (1 / (4 * (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := htele
  -- Evaluate the finite telescoping sum on `Icc 8 M`: `≤ (1/2) * (1/7) = 1/14 ≤ 1/8`.
  have htele_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc 8 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / 7 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        by_cases h8 : 8 ≤ N + 1
        · have hIcc : Finset.Icc 8 (N + 1) = insert (N + 1) (Finset.Icc 8 N) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          by_cases h8' : 8 ≤ N
          · -- Exact telescoping identity: `∑_{k=8}^N (1/(k-1) - 1/k) = 1/7 - 1/N`.
            have hexact : ∀ m : ℕ, 8 ≤ m →
                ∑ k ∈ Finset.Icc 8 m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 7 - 1 / (m : ℝ) := by
              intro m hm
              induction m with
              | zero => omega
              | succ m ihm =>
                  by_cases hm8 : 8 ≤ m
                  · have hI : Finset.Icc 8 (m + 1) = insert (m + 1) (Finset.Icc 8 m) := by
                      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp), ihm hm8]
                    push_cast; rw [add_sub_cancel_right]; ring
                  · have hm7 : m = 7 := by omega
                    subst hm7
                    have hI : Finset.Icc 8 8 = {8} := by ext k; simp
                    rw [hI, Finset.sum_singleton]; norm_num
            rw [hexact N h8']
            have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            push_cast
            rw [add_sub_cancel_right]
            linarith [one_div_nonneg.mpr hN1.le]
          · have hN7 : N = 7 := by omega
            subst hN7
            have hE : Finset.Icc 8 7 = ∅ := by ext k; simp
            rw [hE, Finset.sum_empty]; norm_num
        · have hE : Finset.Icc 8 (N + 1) = ∅ := by ext k; simp; omega
          rw [hE, Finset.sum_empty]; norm_num
  calc ∑ y ∈ bad, fejerKernel M θ y
      ≤ ∑ k ∈ Finset.Icc 8 M, (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := hsum_bucket
    _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 8 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * (1 / 7 : ℝ) := by linarith [htele_sum M]
    _ ≤ 1 / 8 := by norm_num

lemma abs_circTurnDist_sub_le_circArcDist {M : ℕ} (hM : 0 < M) (y : Fin M) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |circTurnDist y - t| ≤ circArcDist ((y.val : ℝ) / (M : ℝ)) t ∧
    |circTurnDist y - t| ≤ circArcDist ((y.val : ℝ) / (M : ℝ)) (-t) := by
  set u : ℝ := (y.val : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast y.isLt)
  have haux : ∀ (v s : ℝ), 0 ≤ v → v < 1 → 0 ≤ s → s ≤ 1 / 2 →
      |min v (1 - v) - s| ≤ circArcDist v s := by
    intro v s hv0 hv1 hs0 hs1
    unfold circArcDist
    -- Compute `Int.fract (v - s)` in the two regimes `s ≤ v` (`v - s ∈ [0, 1)`) and `v < s` (`v - s ∈ [-1/2, 0)`).
    by_cases hsv : s ≤ v
    · have hfl : ⌊v - s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp; linarith, by simp; linarith⟩
      have hfr : Int.fract (v - s) = v - s := by rw [Int.fract, hfl, Int.cast_zero, sub_zero]
      rw [hfr]
      rcases le_total v (1 / 2) with hv | hv
      · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]
        exact le_min le_rfl (by linarith)
      · rw [min_eq_right (by linarith)]
        rcases le_total (v - s) (1 - (v - s)) with h | h
        · rw [min_eq_left h, abs_le]; constructor <;> linarith
        · rw [min_eq_right h, abs_le]; constructor <;> linarith
    · push Not at hsv
      have hfl : ⌊v - s⌋ = -1 := Int.floor_eq_iff.mpr ⟨by simp; linarith, by simp; linarith⟩
      have hfr : Int.fract (v - s) = v - s + 1 := by rw [Int.fract, hfl, Int.cast_neg, Int.cast_one]; ring
      rw [hfr, min_eq_left (by linarith : v ≤ 1 - v), abs_of_nonpos (by linarith)]
      exact le_min (by linarith) (by linarith)
  constructor
  · exact haux u t hu0 hu1 ht0 ht1
  · -- Symmetrically, `circArcDist u (-t)` for `u ∈ [0, 1)`, `t ∈ [0, 1/2]`:
    unfold circTurnDist circArcDist
    by_cases hut : u + t < 1
    · have hfl : ⌊u - -t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp; linarith, by simp; linarith⟩
      have hfr : Int.fract (u - -t) = u + t := by rw [Int.fract, hfl, Int.cast_zero, sub_zero]; ring
      rw [hfr]
      rcases le_total u (1 / 2) with hu | hu
      · rw [min_eq_left (by linarith)]
        rcases le_total (u + t) (1 - (u + t)) with h | h
        · rw [min_eq_left h, abs_le]; constructor <;> linarith
        · rw [min_eq_right h, abs_le]; constructor <;> linarith
      · rw [min_eq_right (by linarith)]
        rcases le_total (u + t) (1 - (u + t)) with h | h
        · rw [min_eq_left h, abs_le]; constructor <;> linarith
        · rw [min_eq_right h, abs_le]; constructor <;> linarith
    · push Not at hut
      have hfl : ⌊u - -t⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simp; linarith, by simp; linarith⟩
      have hfr : Int.fract (u - -t) = u + t - 1 := by rw [Int.fract, hfl, Int.cast_one]; ring
      rw [hfr, min_eq_right (by linarith : 1 - u ≤ u)]
      rcases le_total (u + t - 1) (1 - (u + t - 1)) with h | h
      · rw [min_eq_left h, abs_le]; constructor <;> linarith
      · rw [min_eq_right h, abs_le]; constructor <;> linarith

/-- **Self-Contained Grover Phase-Estimation Calibration (`[BHMT02, Thm. 11]`, `app_extensions.tex:198-206`):**
    For any `A > 1`, failure probability `δ > 0`, and Grover residual operator `G` on `|w⟩`
    with exact eigenphase `t = arcsin(Δ_H / lamH) / π ∈ [0, 1/2]` (`Δ_H ≤ lamH`, `0 < lamH`):
    taking dyadic grid size `M_grid = 2 ^ m_bits` with `m_bits = Nat.clog 2 (Nat.ceil (8192 * A))`
    and `b = 2 * k_med + 1` independent runs of the genuine QPE circuit `qpeState` + `qpePhasePOVM`
    (`k_med = Nat.clog 2 (Nat.ceil (4 / δ))`):
    1. Each single run obeys `Pr[|circTurnDist y - t| > 8 / M_grid] ≤ 1 / 8`.
    2. The median estimator `realMedian` over `b` independent runs obeys
       `Pr[|t̂ - t| > 1 / (1024 * A)] ≤ δ / 4` (via `lem_median_amp_coordwise`).
    3. Total `G`-query count satisfies `b * (M_grid - 1) ≤ (2 * k_med + 1) * (16384 * A)`. -/
theorem grover_qpe_calibration {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {lamH A δ : ℝ} (hlam : 0 < lamH) (hA : 1 < A)
    (hδ0 : 0 < δ)
    (U_H : Matrix (a × d) (a × d) ℂ)
    (hBE : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (ψ : Ket d) :
    let E := (MState.pure ψ).exp_val H
    let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    let t := Real.arcsin (Δ / lamH) / Real.pi
    let G := groverResidualOp U_H ψ
    let hG := groverResidualOp_unitary hBE.1 ψ
    let w := U_H *ᵥ cleanStateVec (a := a) ψ
    let hw : vecNormSq w = 1 := by rw [vecNormSq_unitary_mulVec hBE.1, cleanStateVec_normSq]
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let hM : 0 < M_grid := Nat.pos_of_ne_zero (by positivity)
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let qpeDist := (qpePhasePOVM M_grid (a × d)).measure (MState.pure (qpeState G hG w hw M_grid hM))
    (probEvent qpeDist (fun y => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|) ≤ 1 / 8) ∧
    (probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => qpeDist))
      (fun runs => 1 / (1024 * A) < |realMedian (fun i => circTurnDist (runs i)) - t|) ≤ δ / 4) ∧
    (((2 * k_med + 1) * (M_grid - 1) : ℕ) : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A) := by
  intro E Δ t G hG w hw m_bits M_grid hM k_med qpeDist
  have hAA := grover_residual_aa_identity H hlam U_H hBE ψ
  have hPw_res_norm : vecNorm (residualProj a d ψ *ᵥ w) = Δ / lamH := hAA.2.1.2.1
  have ht0 : 0 ≤ t := hAA.2.1.2.2.2.1
  have ht1 : t ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hrot := grover_2d_rotation_and_eigen w hw (residualProj a d ψ)
    (residualProj_herm ψ) (residualProj_sq ψ)
  -- Obtain the orthogonal eigenstate decomposition from `hrot.2.2` (valid for ALL `0 ≤ Δ ≤ lamH`, incl. endpoints!).
  have hts_eq : Real.arcsin (vecNorm (residualProj a d ψ *ᵥ w)) / Real.pi = t := by
    rw [hPw_res_norm]
  rcases hrot.2.2 with ⟨v₁, v₂, hv12, hvnorm, hpow⟩
  have hpow' : ∀ x : ℕ,
      (G ^ x) *ᵥ w =
        Complex.exp ((2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₁ +
        Complex.exp (-(2 * Real.pi * (x : ℝ) * t : ℝ) * Complex.I) • v₂ := by
    intro x
    dsimp only [G]
    rw [← hts_eq]
    exact hpow x
  -- Step 1: Single-run failure probability `≤ 1/8`.
  have hsingle : probEvent qpeDist (fun y => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|) ≤ 1 / 8 := by
    unfold probEvent
    have hborn : ∀ y : Fin M_grid,
        (qpeDist y : ℝ) = vecNormSq v₁ * fejerKernel M_grid t y + vecNormSq v₂ * fejerKernel M_grid (-t) y :=
      fun y => qpe_born_eq_fejer G hG w hw M_grid hM t v₁ v₂ hv12 hpow' y
    simp_rw [hborn]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsub1 : Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|) ⊆
        Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < circArcDist ((y.val : ℝ) / (M_grid : ℝ)) t) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_of_lt_of_le hy (abs_circTurnDist_sub_le_circArcDist hM y ht0 ht1).1
    have hsub2 : Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|) ⊆
        Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < circArcDist ((y.val : ℝ) / (M_grid : ℝ)) (-t)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_of_lt_of_le hy (abs_circTurnDist_sub_le_circArcDist hM y ht0 ht1).2
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|),
        fejerKernel M_grid t y ≤ 1 / 8 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => sq_nonneg _)).trans
        (fejer_single_tail hM t)
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin M_grid => (8 : ℝ) / (M_grid : ℝ) < |circTurnDist y - t|),
        fejerKernel M_grid (-t) y ≤ 1 / 8 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => sq_nonneg _)).trans
        (fejer_single_tail hM (-t))
    calc vecNormSq v₁ * ∑ y ∈ _, fejerKernel M_grid t y + vecNormSq v₂ * ∑ y ∈ _, fejerKernel M_grid (-t) y
        ≤ vecNormSq v₁ * (1 / 8) + vecNormSq v₂ * (1 / 8) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (vecNormSq_nonneg v₁))
            (mul_le_mul_of_nonneg_left h2 (vecNormSq_nonneg v₂))
      _ = (vecNormSq v₁ + vecNormSq v₂) * (1 / 8) := by ring
      _ = 1 / 8 := by rw [hvnorm, one_mul]
  -- Step 2: Grid precision `8 / M_grid ≤ 1 / (1024 * A)` and `M_grid ≤ 16384 * A`.
  have hM_ge : 8192 * A ≤ (M_grid : ℝ) := by
    have h1 : Nat.ceil (8192 * A) ≤ 2 ^ m_bits := Nat.le_pow_clog (by norm_num) _
    have h2 : 8192 * A ≤ (Nat.ceil (8192 * A) : ℝ) := Nat.le_ceil _
    exact h2.trans (by exact_mod_cast h1)
  have hgrid_err : (8 : ℝ) / (M_grid : ℝ) ≤ 1 / (1024 * A) := by
    have hApos : 0 < A := lt_trans zero_lt_one hA
    have hMpos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM
    rw [div_le_div_iff₀ hMpos (by positivity)]
    linarith
  have hsingle_A : probEvent qpeDist (fun y => 1 / (1024 * A) < |circTurnDist y - t|) ≤ 1 / 8 :=
    (probEvent_mono qpeDist fun _ hy => lt_of_le_of_lt hgrid_err hy).trans hsingle
  -- Step 3: Median amplification via `lem_median_amp_coordwise` (`M = 1`) from `WUP.Foundations.ProbInfo`.
  have hmed : probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => qpeDist))
      (fun runs => 1 / (1024 * A) < |realMedian (fun i => circTurnDist (runs i)) - t|) ≤ δ / 4 := by
    have hamp := lem_median_amp_coordwise (α := Fin M_grid) k_med 1
      (fun _ => qpeDist) (fun _ y _ => circTurnDist y) (fun _ => t)
      (ε := 1 / (1024 * A)) (p := 1 / 8) (by norm_num)
      (fun _ => by
        refine (probEvent_mono qpeDist fun y hy => ?_).trans hsingle_A
        rcases hy with ⟨j, hj⟩; exact hj)
    have hmono : probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => qpeDist))
        (fun runs => 1 / (1024 * A) < |realMedian (fun i => circTurnDist (runs i)) - t|) ≤
        probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => qpeDist))
          (fun runs => ∃ j : Fin 1, 1 / (1024 * A) < |realMedian (fun i => circTurnDist (runs i)) - t|) :=
      probEvent_mono _ fun _ h => ⟨0, h⟩
    have hpow_le : (2 : ℝ) ^ (2 * k_med) * (1 / 8 : ℝ) ^ (k_med + 1) ≤ δ / 4 := by
      have hsimp : (2 : ℝ) ^ (2 * k_med) * (1 / 8 : ℝ) ^ (k_med + 1) =
          (1 / 8 : ℝ) * ((2 : ℝ) ^ k_med)⁻¹ := by
        rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        calc (4 : ℝ) ^ k_med * ((1 / 8 : ℝ) ^ k_med * (1 / 8 : ℝ))
            = (1 / 8 : ℝ) * ((4 : ℝ) * (1 / 8 : ℝ)) ^ k_med := by rw [mul_pow]; ring
          _ = (1 / 8 : ℝ) * ((2 : ℝ) ^ k_med)⁻¹ := by
              rw [show (4 : ℝ) * (1 / 8 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      rw [hsimp]
      have h2k : 4 / δ ≤ (2 : ℝ) ^ k_med := by
        have h1 : Nat.ceil (4 / δ) ≤ 2 ^ k_med := Nat.le_pow_clog (by norm_num) _
        exact (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast h1)
      have hinv : ((2 : ℝ) ^ k_med)⁻¹ ≤ δ / 4 := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        simpa [one_div] using h2k
      linarith
    exact (hmono.trans hamp).trans hpow_le
  -- Step 4: Total query count bound `M_grid - 1 ≤ 16384 * A`.
  have hM_le : ((M_grid - 1 : ℕ) : ℝ) ≤ 16384 * A := by
    have hN_ge2 : 2 ≤ Nat.ceil (8192 * A) := by
      have : (2 : ℝ) ≤ 8192 * A := by linarith
      exact Nat.le_ceil _ |> fun h => by
        have : (2 : ℝ) ≤ (Nat.ceil (8192 * A) : ℝ) := this.trans h
        exact_mod_cast this
    have hm_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) (by omega)
    have hlt_prev : 2 ^ (m_bits - 1) < Nat.ceil (8192 * A) := by
      have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < Nat.ceil (8192 * A))
      exact h
    have hM_lt : M_grid < 2 * Nat.ceil (8192 * A) := by
      have hpow : M_grid = 2 * 2 ^ (m_bits - 1) := by
        dsimp only [M_grid]
        have : m_bits = (m_bits - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
    have hceil_lt : (Nat.ceil (8192 * A) : ℝ) < 8192 * A + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hM_le_nat : M_grid - 1 ≤ 2 * Nat.ceil (8192 * A) - 2 := by omega
    have hcast : ((M_grid - 1 : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * A) : ℝ) - 2 := by
      have h1 : (M_grid - 1 : ℕ) + 2 ≤ 2 * Nat.ceil (8192 * A) := by omega
      have h2 : ((M_grid - 1 : ℕ) : ℝ) + 2 ≤ 2 * (Nat.ceil (8192 * A) : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  refine ⟨hsingle, hmed, ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)

end ResidualAmplificationAndCalibration

end WUP.ADAPTGradients
