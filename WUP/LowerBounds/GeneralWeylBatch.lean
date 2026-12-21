import WUP.LowerBounds.GeneralWeylCore

/-!
# Proposition I.4: General Observables Batch-Size Lower Bound (`app_batch.tex`, `prop:weyl`)

Completes the faithful formalization of Appendix I.3 (`app_batch.tex:63–226`) atop
`WUP.LowerBounds.GeneralWeylCore` (which provides `realInvolution`, `realInvolutionCircuit`,
`realInvolutionCircuit_correct`, `real_involutions_contraction`, `exists_good_involution_list`,
`preconditioned_batch_second_moment`, `uniform_discarded_mass_le`, and `symUniform_discarded_mass_le`):

1. **Section 4 (`BatchKLBounds`, `app_batch.tex:88–126, 210–225`):**
   - Alternative mixed states `involutionAltState` (`(I + a O_c) / d`) and exact 4th-power and
     inverse operator identities (`involutionTensor_pow4`, `involutionTensor_mul_inv`)
   - Capping error (`cfc_sub_capped_le`), operator Jensen (`operator_jensen_inv`), and tangent-line
     small-likelihood tail bound (`kl_small_tail_tangent_le`)
   - Explicit parameter regime `WeylParamBounds` / `weylParams_bounds` for `0 < ε ≤ 1/4`,
     `R = M ε^2 / ln M ≥ exp 100`
   - Single-batch KL bounds `mixed_batch_kl_le` (`≤ 19 η ln R`) and `sym_batch_kl_le` (`≤ 32 η ln R`).
2. **Section 5 (`PropWeyl`, `app_batch.tex:70–99, 193–226`):**
   - Mixed-state batch lower bound `prop_weyl_mixed` via `adaptive_batch_kl_reduction`
   - Real-pure-state transfer `prop_weyl_real_pure` via explicit real orthogonal eigenbases
     (`realNullKet`, `realAltKet`), `unitaryConjProtocol` + `lem_sym_transfer`, truncation
     `truncateProtocol`, and `2B`-block grouping `groupProtocol`
   - Combined Proposition I.4 (`prop_weyl`) and fixed-`ν` corollary `prop_weyl_polylog_batch_lb`.
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset WUP.Foundations
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 4: Single-Batch KL Divergence Bounds (`app_batch.tex:88–126, 210–225`) -/

section BatchKLBounds

local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

/-- Alternative mixed state `ρ_{c, a} = (I + a O_c) / 2^l` on `GaloisField 2 l`
    (`app_batch.tex:90`). -/
def involutionAltState {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) : MState (GaloisField 2 l) where
  M := (((2 ^ l : ℕ) : ℝ)⁻¹) • ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c)
  nonneg := smul_nonneg (by positivity) (one_add_smul_realInvolution_nonneg hl ha c)
  tr := by
    have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
    rw [HermitianMat.trace_smul, HermitianMat.trace_add, HermitianMat.trace_one,
      HermitianMat.trace_smul, galoisCard hl, realInvolution_trace_zero hl c, mul_zero, add_zero,
      inv_mul_cancel₀ hd_pos.ne']

lemma involutionAltState_M {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) :
    (involutionAltState hl c a ha).M =
      (((2 ^ l : ℕ) : ℝ)⁻¹) • ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c) :=
  rfl

lemma involutionAltState_exp_val {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) :
    (involutionAltState hl c a ha).exp_val (realInvolution hl c) = a := by
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  rw [MState.exp_val, involutionAltState_M, inner_smul_left, inner_add_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  have h1 : ⟪(1 : HermitianMat (GaloisField 2 l) ℂ), realInvolution hl c⟫_ℝ = 0 := by
    rw [real_inner_comm, HermitianMat.inner_one, realInvolution_trace_zero hl c]
  have h2 : ⟪realInvolution hl c, realInvolution hl c⟫_ℝ = ((2 ^ l : ℕ) : ℝ) := by
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, realInvolution_sq_one hl c,
      Matrix.trace_one, galoisCard hl, Complex.natCast_re]
  rw [h1, h2, zero_add]
  field_simp [hd_pos.ne']

lemma uniform_M_galois {l : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (MState.uniform (d := GaloisField 2 l)).M =
      (((2 ^ l : ℕ) : ℝ)⁻¹) • (1 : HermitianMat (GaloisField 2 l) ℂ) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  ext1; ext x y
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Complex.real_smul,
    Matrix.one_apply]
  change Matrix.diagonal (fun z : GaloisField 2 l =>
    ((ProbDistribution.uniform (α := GaloisField 2 l) z : ℝ) : ℂ)) x y = _
  rw [Matrix.diagonal_apply]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h, mul_one, ProbDistribution.uniform_def, Finset.card_univ,
      galoisCard hl, one_div]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma uniform_exp_val_realInvolution {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (MState.uniform (d := GaloisField 2 l)).exp_val (realInvolution hl c) = 0 := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  rw [MState.exp_val, uniform_M_galois hl, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm, HermitianMat.inner_one, realInvolution_trace_zero hl c, mul_zero]

lemma involutionAltState_ge_smul_uniform {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (a : ℝ) (ha : |a| ≤ 1) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (1 - |a|) • (MState.uniform (d := GaloisField 2 l)).M ≤ (involutionAltState hl c a ha).M := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  rw [uniform_M_galois hl, involutionAltState_M, smul_smul, mul_comm (1 - |a|), ← smul_smul]
  refine smul_le_smul_of_nonneg_left ?_ (by positivity)
  rw [← sub_nonneg]
  have hdiff : ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c) -
      (1 - |a|) • 1 = |a| • 1 + a • realInvolution hl c := by
    ext1; ext x y
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast; ring
  rw [hdiff]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hapos : 0 < |a| := abs_pos.mpr ha0
    have hrew : |a| • (1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c =
        |a| • (1 + (a / |a|) • realInvolution hl c) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hapos.ne']
    rw [hrew]
    refine smul_nonneg hapos.le (one_add_smul_realInvolution_nonneg hl ?_ c)
    rw [abs_div, abs_abs, div_self hapos.ne']

lemma involutionAltState_le_smul_uniform {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (a : ℝ) (ha : |a| ≤ 1) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (involutionAltState hl c a ha).M ≤ (1 + |a|) • (MState.uniform (d := GaloisField 2 l)).M := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  rw [uniform_M_galois hl, involutionAltState_M, smul_smul, mul_comm (1 + |a|), ← smul_smul]
  refine smul_le_smul_of_nonneg_left ?_ (by positivity)
  rw [← sub_nonneg]
  have hdiff : (1 + |a|) • (1 : HermitianMat (GaloisField 2 l) ℂ) -
      (1 + a • realInvolution hl c) = |a| • 1 + (-a) • realInvolution hl c := by
    ext1; ext x y
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
    push_cast; ring
  rw [hdiff]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hapos : 0 < |a| := abs_pos.mpr ha0
    have hrew : |a| • (1 : HermitianMat (GaloisField 2 l) ℂ) + (-a) • realInvolution hl c =
        |a| • (1 + ((-a) / |a|) • realInvolution hl c) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hapos.ne']
    rw [hrew]
    refine smul_nonneg hapos.le (one_add_smul_realInvolution_nonneg hl ?_ c)
    rw [abs_div, abs_neg, abs_abs, div_self hapos.ne']

lemma involutionAltState_opNorm_le {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (a : ℝ) (ha : |a| ≤ 1) :
    ‖(involutionAltState hl c a ha).m‖ ≤ (1 + |a|) / ((2 ^ l : ℕ) : ℝ) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  have hmat : (involutionAltState hl c a ha).m =
      (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) •
        ((1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) +
          (Complex.ofReal a) • (realInvolution hl c).mat) := by
    ext x y
    simp only [involutionAltState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_one, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
  rw [hmat, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
  have htri : ‖(1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) +
      (Complex.ofReal a) • (realInvolution hl c).mat‖ ≤ 1 + |a| := by
    calc
      ‖(1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) +
          (Complex.ofReal a) • (realInvolution hl c).mat‖
        ≤ ‖(1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ)‖ +
            ‖(Complex.ofReal a) • (realInvolution hl c).mat‖ := norm_add_le _ _
      _ = 1 + |a| * ‖(realInvolution hl c).mat‖ := by
            rw [norm_one, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |a| * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (realInvolution_opNorm_le_one hl c) (abs_nonneg a))
      _ = 1 + |a| := by ring
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hd_pos.le)

lemma uniform_opNorm_galois_le {l : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ‖(MState.uniform (d := GaloisField 2 l)).m‖ ≤ ((2 ^ l : ℕ) : ℝ)⁻¹ := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  have hmat : (MState.uniform (d := GaloisField 2 l)).m =
      (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) •
        (1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) := by
    ext x y
    have h := congrFun₂ (congrArg HermitianMat.mat (uniform_M_galois hl)) x y
    change (MState.uniform (d := GaloisField 2 l)).M.mat x y = _
    rw [h, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
  rw [hmat, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd_pos.le),
    norm_one, mul_one]

/-- Tensor product `(MState.uniform (GaloisField 2 l)) ⊗ᴹ^ k` equals `MState.uniform` on `Fin k → G`. -/
lemma uniform_npow_eq_uniform {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k =
      MState.uniform (d := Fin k → GaloisField 2 l) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  ext1; ext1; ext x y
  change Matrix.piProd (fun _ : Fin k => (MState.uniform (d := GaloisField 2 l)).m) x y =
    Matrix.diagonal (fun z : Fin k → GaloisField 2 l =>
      ((ProbDistribution.uniform (α := Fin k → GaloisField 2 l) z : ℝ) : ℂ)) x y
  simp only [Matrix.piProd, Matrix.of_apply, Matrix.diagonal_apply]
  have h1 : ∀ r : Fin k, (MState.uniform (d := GaloisField 2 l)).m (x r) (y r) =
      if x r = y r then Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹) else 0 := by
    intro r
    have h := congrFun₂ (congrArg HermitianMat.mat (uniform_M_galois hl)) (x r) (y r)
    change (MState.uniform (d := GaloisField 2 l)).M.mat (x r) (y r) = _
    rw [h, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases hxy : x r = y r <;> simp [hxy]
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ProbDistribution.uniform_def, Fintype.card_fun, galoisCard hl, one_div]
    push_cast; rw [inv_pow]
  · rw [ite_eq_right hxy]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

/-- Reusable matrix identity `((MState.uniform) ⊗ᴹ^ k).M = (d^k)⁻¹ • 1`. -/
lemma uniform_npow_M_galois {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).M =
      ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹) • (1 : HermitianMat (Fin k → GaloisField 2 l) ℂ) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  rw [uniform_npow_eq_uniform hl]
  ext1; ext x y
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Complex.real_smul,
    Matrix.one_apply]
  change Matrix.diagonal (fun z : Fin k → GaloisField 2 l =>
    ((ProbDistribution.uniform (α := Fin k → GaloisField 2 l) z : ℝ) : ℂ)) x y = _
  rw [Matrix.diagonal_apply]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h, mul_one, ProbDistribution.uniform_def, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, galoisCard hl, one_div, Nat.cast_pow]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Exact scaling `d^k • (involutionAltState hl c a ha ⊗ᴹ^ k).M = involutionTensor hl a c`. -/
lemma smul_involutionAltState_npow_eq_tensor {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (a : ℝ) (ha : |a| ≤ 1) :
    (((2 ^ l : ℕ) : ℝ) ^ k) • ((involutionAltState hl c a ha) ⊗ᴹ^ k).M =
      involutionTensor hl a c := by
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  ext1; ext x y
  rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
  change (Complex.ofReal (((2 ^ l : ℕ) : ℝ) ^ k)) *
      (∏ r : Fin k, (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) *
        ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat (x r) (y r)) =
      ∏ r : Fin k, ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat (x r) (y r)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, mul_inv_cancel₀ (pow_pos hd_pos k).ne',
    Complex.ofReal_one, one_mul]

/-- Relative density `relDensity ((I/d)^{⊗ k}) (ρ_{c,a}^{⊗ k}) = (I + a O_c)^{⊗ k}`. -/
lemma relDensity_uniform_involutionAltState_npow {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) (a : ℝ) (ha : |a| ≤ 1) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    relDensity ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k)
      ((involutionAltState hl c a ha) ⊗ᴹ^ k) = involutionTensor hl a c := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  rw [uniform_npow_eq_uniform hl, relDensity_uniform, Fintype.card_fun, Fintype.card_fin,
    galoisCard hl, Nat.cast_pow]
  exact smul_involutionAltState_npow_eq_tensor hl c a ha

/-- Uniform state on `Fin k → GaloisField 2 l` is positive definite. -/
lemma uniform_npow_posDef {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).m.PosDef := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hdiag : ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).m =
      Matrix.diagonal (fun _ : Fin k → GaloisField 2 l =>
        Complex.ofReal ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹)) := by
    ext x y
    have h := congrFun₂ (congrArg HermitianMat.mat (uniform_npow_M_galois (k := k) hl)) x y
    change ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k).M.mat x y = _
    rw [h, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Complex.real_smul]
    by_cases hxy : x = y <;> simp [hxy]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro _
  exact Complex.zero_lt_real.mpr (by positivity)

/-- Helper: `hermitianSq (r • A) = (r ^ 2) • hermitianSq A`. -/
lemma hermitianSq_smul {α : Type*} [Fintype α] [DecidableEq α] (r : ℝ) (A : HermitianMat α ℂ) :
    hermitianSq (r • A) = (r ^ 2) • hermitianSq A := by
  ext1; ext x y
  simp only [hermitianSq_mat, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Complex.real_smul]
  push_cast; ring

/-- Helper: `A.cfc (fun x => x ^ 4) = hermitianSq (hermitianSq A)`. -/
lemma hermitian_cfc_pow4 {α : Type*} [Fintype α] [DecidableEq α] (A : HermitianMat α ℂ) :
    A.cfc (fun x => x ^ 4) = hermitianSq (hermitianSq A) := by
  rw [hermitianSq_eq_cfc_sq, hermitianSq_eq_cfc_sq, ← HermitianMat.cfc_comp]
  congr 1; funext x; dsimp only [Function.comp_apply]; ring

/-- Fourth-power coefficient `b₄ = 4 a (1 + a^2) / (1 + 6 a^2 + a^4)` satisfies `|b₄| ≤ 1`. -/
lemma abs_pow4_coeff_le_one (a : ℝ) :
    |4 * a * (1 + a ^ 2) / (1 + 6 * a ^ 2 + a ^ 4)| ≤ 1 := by
  have hpos : (0 : ℝ) < 1 + 6 * a ^ 2 + a ^ 4 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor
  · have : (1 + a) ^ 4 = (1 + 6 * a ^ 2 + a ^ 4) + 4 * a * (1 + a ^ 2) := by ring
    nlinarith [sq_nonneg ((1 + a) ^ 2)]
  · have : (1 - a) ^ 4 = (1 + 6 * a ^ 2 + a ^ 4) - 4 * a * (1 + a ^ 2) := by ring
    nlinarith [sq_nonneg ((1 - a) ^ 2)]

/-- Exact 4th-power identity `(I + a O_c)^{⊗ k}` raised to the 4th power (`app_batch.tex:118`). -/
lemma involutionTensor_pow4 {l k : ℕ} (hl : 0 < l) (a : ℝ)
    (c : Fin (4 * k) → GaloisField 2 l) :
    (involutionTensor hl a c).cfc (fun x => x ^ 4) =
      ((1 + 6 * a ^ 2 + a ^ 4) ^ k : ℝ) •
        involutionTensor hl (4 * a * (1 + a ^ 2) / (1 + 6 * a ^ 2 + a ^ 4)) c := by
  have h1pos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have h4pos : (0 : ℝ) < 1 + 6 * a ^ 2 + a ^ 4 := by positivity
  rw [hermitian_cfc_pow4, hermitianSq_involutionTensor hl a c, hermitianSq_smul,
    hermitianSq_involutionTensor hl (2 * a / (1 + a ^ 2)) c, smul_smul]
  have hscalar : ((1 + a ^ 2) ^ k) ^ 2 * (1 + (2 * a / (1 + a ^ 2)) ^ 2) ^ k =
      (1 + 6 * a ^ 2 + a ^ 4) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
    congr 1
    field_simp [h1pos.ne']
    ring
  have hcoeff : 2 * (2 * a / (1 + a ^ 2)) / (1 + (2 * a / (1 + a ^ 2)) ^ 2) =
      4 * a * (1 + a ^ 2) / (1 + 6 * a ^ 2 + a ^ 4) := by
    field_simp [h1pos.ne', h4pos.ne']
    ring
  rw [hscalar, hcoeff]

/-- Exact inverse identity `(I + a O_c)^{⊗ k} * ((1 - a^2)^{-k} (I - a O_c)^{⊗ k}) = 1`
    for `|a| < 1` (`app_batch.tex:122`). -/
lemma involutionTensor_mul_inv {l k : ℕ} (hl : 0 < l) {a : ℝ} (ha : |a| < 1)
    (c : Fin (4 * k) → GaloisField 2 l) :
    (involutionTensor hl a c).mat *
      ((((1 - a ^ 2) ^ k : ℝ)⁻¹) • involutionTensor hl (-a) c).mat = 1 := by
  have h1m : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hsingle :
      ((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat *
      ((1 : HermitianMat (GaloisField 2 l) ℂ) + (-a) • realInvolution hl c).mat =
      ((1 - a ^ 2 : ℝ) : ℂ) • (1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) := by
    simp only [HermitianMat.mat_add, HermitianMat.mat_one, HermitianMat.mat_smul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
      realInvolution_sq_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    push_cast; ring
  ext x y
  rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_apply, Complex.real_smul]
  have hprod : ((involutionTensor hl a c).mat * (involutionTensor hl (-a) c).mat) x y =
      ∏ r : Fin k,
        (((1 : HermitianMat (GaloisField 2 l) ℂ) + a • realInvolution hl c).mat *
         ((1 : HermitianMat (GaloisField 2 l) ℂ) + (-a) • realInvolution hl c).mat) (x r) (y r) := by
    rw [Matrix.mul_apply]
    change (∑ z : Fin k → GaloisField 2 l,
      (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) (z r)) *
      (∏ r : Fin k, ((1 : HermitianMat _ ℂ) + (-a) • realInvolution hl c).mat (z r) (y r))) = _
    simp_rw [← Finset.prod_mul_distrib, Matrix.mul_apply]
    exact (Fintype.prod_sum (fun r j =>
      ((1 : HermitianMat _ ℂ) + a • realInvolution hl c).mat (x r) j *
      ((1 : HermitianMat _ ℂ) + (-a) • realInvolution hl c).mat j (y r))).symm
  rw [hprod]
  simp_rw [hsingle, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_pos h1m k).ne', Complex.ofReal_one, one_mul, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Operator capping error bound: for `0 ≤ Z` and `0 < T`,
    `Z - Z.cfc (min · T) ≤ T⁻³ • Z.cfc (· ^ 4)` (`app_batch.tex:118`). -/
lemma cfc_sub_capped_le {α : Type*} [Fintype α] [DecidableEq α]
    {Z : HermitianMat α ℂ} (hZ : 0 ≤ Z) {T : ℝ} (hT : 0 < T) :
    Z - Z.cfc (fun x => min x T) ≤ (T ^ 3)⁻¹ • Z.cfc (fun x => x ^ 4) := by
  have hid : Z = Z.cfc id := by ext1; simp
  have hsmul : (T ^ 3)⁻¹ • Z.cfc (fun x => x ^ 4) = Z.cfc (fun x => (T ^ 3)⁻¹ * x ^ 4) := by
    ext1; simp only [HermitianMat.mat_smul, HermitianMat.mat_cfc]; rw [← cfc_smul]; rfl
  rw [hsmul]
  nth_rw 1 [hid]
  rw [← HermitianMat.cfc_sub]
  refine hermitian_cfc_le_of_leOn Z fun x hx => ?_
  rw [Z.H.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  have hx0 : 0 ≤ Z.H.eigenvalues i := (HermitianMat.zero_le_iff.mp hZ).eigenvalues_nonneg i
  dsimp only [Pi.sub_apply, id]
  rcases le_total (Z.H.eigenvalues i) T with hle | hge
  · rw [min_eq_left hle, sub_self]; positivity
  · rw [min_eq_right hge]
    have hT3 : 0 < T ^ 3 := pow_pos hT 3
    have hle4 : (Z.H.eigenvalues i) * T ^ 3 ≤ (Z.H.eigenvalues i) ^ 4 := by
      have h3 : T ^ 3 ≤ (Z.H.eigenvalues i) ^ 3 := pow_le_pow_left₀ hT.le hge 3
      calc (Z.H.eigenvalues i) * T ^ 3 ≤ (Z.H.eigenvalues i) * (Z.H.eigenvalues i) ^ 3 :=
            mul_le_mul_of_nonneg_left h3 hx0
        _ = (Z.H.eigenvalues i) ^ 4 := by ring
    have hinv : Z.H.eigenvalues i ≤ (T ^ 3)⁻¹ * (Z.H.eigenvalues i) ^ 4 := by
      rw [inv_mul_eq_div, le_div_iff₀ hT3]; exact hle4
    linarith

/-- Operator Jensen inequality for `x ↦ x⁻¹`: if `A` is a state and `0 ≤ Z`, `0 ≤ Z_inv`
    satisfy `Z * Z_inv = 1`, then `1 ≤ ⟪A, Z⟫ * ⟪A, Z_inv⟫` (`app_batch.tex:122`). -/
lemma operator_jensen_inv {α : Type*} [Fintype α] [DecidableEq α]
    (A : MState α) {Z Z_inv : HermitianMat α ℂ}
    (hZ : 0 ≤ Z) (_hZinv : 0 ≤ Z_inv) (hmul : Z.mat * Z_inv.mat = 1) :
    1 ≤ ⟪A.M, Z⟫_ℝ * ⟪A.M, Z_inv⟫_ℝ := by
  let ev := Z.H.eigenvalues
  let U := Z.H.eigenvectorUnitary
  have hU_left : U.valᴴ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU_right : U.val * U.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hspec : Z.mat = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    have h := Z.H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U, ev] using h
  have hev_pos : ∀ i, 0 < ev i := by
    intro i
    have hnn : 0 ≤ ev i := (HermitianMat.zero_le_iff.mp hZ).eigenvalues_nonneg i
    apply lt_of_le_of_ne hnn
    intro h0
    have hdiag_inv : Matrix.diagonal (fun j => (ev j : ℂ)) * (U.valᴴ * Z_inv.mat * U.val) = 1 := by
      calc
        Matrix.diagonal (fun j => (ev j : ℂ)) * (U.valᴴ * Z_inv.mat * U.val)
          = U.valᴴ * (U.val * Matrix.diagonal (fun j => (ev j : ℂ)) * U.valᴴ) * Z_inv.mat * U.val := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U.valᴴ U.val, hU_left, Matrix.one_mul]
        _ = U.valᴴ * (Z.mat * Z_inv.mat) * U.val := by rw [← hspec]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hmul, Matrix.mul_one, hU_left]
    have hii := congrFun₂ hdiag_inv i i
    simp only [Matrix.diagonal_mul, Matrix.one_apply_eq, ← h0, Complex.ofReal_zero, zero_mul] at hii
    exact zero_ne_one hii
  have hspec_inv : Z_inv.mat = U.val * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * U.valᴴ := by
    let Dinv : Matrix α α ℂ := U.val * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * U.valᴴ
    have hDinv_mul : Dinv * Z.mat = 1 := by
      dsimp only [Dinv]; rw [hspec]
      calc
        U.val * Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) * U.valᴴ *
            (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ)
          = U.val * (Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) *
              ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (ev i : ℂ)))) * U.valᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U.val * (Matrix.diagonal (fun i => ((ev i)⁻¹ : ℂ)) *
              Matrix.diagonal (fun i => (ev i : ℂ))) * U.valᴴ := by
              rw [hU_left, Matrix.one_mul]
        _ = U.val * 1 * U.valᴴ := by
              congr 2; ext i j
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              by_cases h : i = j
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_inv,
                  ← Complex.ofReal_mul, inv_mul_cancel₀ (hev_pos i).ne', Complex.ofReal_one]
              · rw [ite_eq_right h, ite_eq_right h]
        _ = 1 := by rw [Matrix.mul_one, hU_right]
    calc
      Z_inv.mat = 1 * Z_inv.mat := (Matrix.one_mul _).symm
      _ = (Dinv * Z.mat) * Z_inv.mat := by rw [hDinv_mul]
      _ = Dinv * (Z.mat * Z_inv.mat) := Matrix.mul_assoc _ _ _
      _ = Dinv := by rw [hmul, Matrix.mul_one]
  let w (i : α) : ℝ := (U.valᴴ * A.m * U.val) i i |>.re
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i
    let col : α → ℂ := fun x => U.val x i
    have heq : w i = ∑ x, ‖(A.M.sqrt.mat.mulVec col) x‖ ^ 2 := by
      have h1 : (∑ x, ‖(A.M.sqrt.mat.mulVec col) x‖ ^ 2 : ℝ) =
          (dotProduct (star (A.M.sqrt.mat.mulVec col)) (A.M.sqrt.mat.mulVec col)).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        A.M.sqrt.H.eq, HermitianMat.sqrt_sq A.nonneg]
      dsimp only [w]
      congr 1
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_sum : ∑ i : α, w i = 1 := by
    have htr : (U.valᴴ * A.m * U.val).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul, A.tr']
    have hre := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum, Complex.one_re] at hre
    exact hre
  have hdiag_inner : ∀ (f : α → ℝ) (M : HermitianMat α ℂ),
      M.mat = U.val * Matrix.diagonal (fun i => (f i : ℂ)) * U.valᴴ →
      ⟪A.M, M⟫_ℝ = ∑ i : α, w i * f i := by
    intro f M hM
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    change (A.m * M.mat).trace.re = _
    rw [hM]
    have hcyc : (A.m * ((U.val * Matrix.diagonal (fun i => (f i : ℂ))) * U.valᴴ)).trace =
        ((U.valᴴ * A.m * U.val) * Matrix.diagonal (fun i => (f i : ℂ))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [Matrix.mul_diagonal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hZ_inner : ⟪A.M, Z⟫_ℝ = ∑ i : α, w i * ev i := hdiag_inner ev Z hspec
  have hZinv_inner : ⟪A.M, Z_inv⟫_ℝ = ∑ i : α, w i * (ev i)⁻¹ :=
    hdiag_inner (fun i => (ev i)⁻¹) Z_inv (by simpa [Complex.ofReal_inv] using hspec_inv)
  rw [hZ_inner, hZinv_inner]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => Real.sqrt (w i * ev i))
    (fun i => Real.sqrt (w i * (ev i)⁻¹))
  have hlhs : ∑ i : α, Real.sqrt (w i * ev i) * Real.sqrt (w i * (ev i)⁻¹) = 1 := by
    rw [← hw_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hw_nn i) (hev_pos i).le)]
    have hprod : (w i * ev i) * (w i * (ev i)⁻¹) = (w i) ^ 2 := by
      field_simp [(hev_pos i).ne']
    rw [hprod, Real.sqrt_sq (hw_nn i)]
  have hr1 : ∑ i : α, (Real.sqrt (w i * ev i)) ^ 2 = ∑ i : α, w i * ev i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hw_nn i) (hev_pos i).le)
  have hr2 : ∑ i : α, (Real.sqrt (w i * (ev i)⁻¹)) ^ 2 = ∑ i : α, w i * (ev i)⁻¹ :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hw_nn i) (inv_nonneg.mpr (hev_pos i).le))
  rw [hlhs, one_pow, hr1, hr2] at hcs
  exact hcs

/-- Elementary tangent-line bound for the small-likelihood tail of `kl_clipped_bound`:
    for any `M_cut > 0`, `∑_{p y ≠ 0, r y < 1/2} p y * log(1 / r y) ≤
    Pr(r < 1/2) * log M_cut + M_cut⁻¹ * ∑_{p y ≠ 0} p y * (1 / r y)`. -/
lemma kl_small_tail_tangent_le {α : Type*} [Fintype α]
    (p q : ProbDistribution α) (hac : AbsCont p q) {M_cut : ℝ} (hM : 0 < M_cut) :
    let r := fun x => (q x : ℝ) / (p x : ℝ)
    (∑ x : α, if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) * Real.log (1 / r x) else 0) ≤
      (∑ x : α, if (p x : ℝ) ≠ 0 ∧ r x < 1 / 2 then (p x : ℝ) else 0) * Real.log M_cut +
      M_cut⁻¹ * (∑ x : α, if (p x : ℝ) ≠ 0 then (p x : ℝ) * (1 / r x) else 0) := by
  intro r
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp0 : (p x : ℝ) = 0
  · simp [hp0]
  · have hp_pos : 0 < (p x : ℝ) := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hp0)
    have hq_ne : (q x : ℝ) ≠ 0 := fun hq0 => hp0 (hac x hq0)
    have hq_pos : 0 < (q x : ℝ) := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm hq_ne)
    have hr_pos : 0 < r x := div_pos hq_pos hp_pos
    have hu_pos : 0 < 1 / r x := one_div_pos.mpr hr_pos
    by_cases hlt : r x < 1 / 2
    · rw [ite_eq_left ⟨hp0, hlt⟩, ite_eq_left ⟨hp0, hlt⟩, ite_eq_left hp0]
      have hlog : Real.log (1 / r x) ≤ Real.log M_cut + M_cut⁻¹ * (1 / r x) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hM)
        rw [Real.log_div hu_pos.ne' hM.ne'] at h1
        have hdiv : (1 / r x) / M_cut = M_cut⁻¹ * (1 / r x) := by rw [div_eq_inv_mul]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      linarith
    · rw [ite_eq_right (fun h => hlt h.2), ite_eq_right (fun h => hlt h.2), ite_eq_left hp0,
        zero_mul, zero_add]
      positivity

/-! ### Self-Contained Elementary Numerical Bounds (`exp 1`, `log 2`, Geometric Tail) -/

/-- Self-contained proof of `Real.exp 1 < 3` (via `(8/7)^8 < 3`). -/
lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hneg : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith
  have h8 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 8 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hpow : Real.exp 1 ≤ (8 / 7 : ℝ) ^ 8 := by
    calc Real.exp 1 = (Real.exp (1 / 8 : ℝ)) ^ 8 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (8 / 7 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h8 8
  have hnum : (8 / 7 : ℝ) ^ 8 < 3 := by norm_num
  linarith

/-- Self-contained proof of `2.7 < Real.exp 1` (via 5-term Taylor lower bound `65 / 24 > 2.7`). -/
lemma two_point_seven_lt_exp_one : (27 / 10 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-- Self-contained proof of `2 / 3 < Real.log 2` (via `(15/14)^10 < 2`). -/
lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hneg : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 15 : ℝ)); linarith
  have h15 : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 15 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have hpow : Real.exp (2 / 3 : ℝ) ≤ (15 / 14 : ℝ) ^ 10 := by
      calc Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
        _ ≤ (15 / 14 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h15 10
    have hnum : (15 / 14 : ℝ) ^ 10 < 2 := by norm_num
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- Self-contained proof of `Real.log 2 < 1`. -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  have hlt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) two_point_seven_lt_exp_one
  have hlog := Real.log_lt_log (by norm_num) hlt
  rwa [Real.log_exp] at hlog

/-- Convexity bound `Real.exp u - 1 ≤ 2 u` for `0 ≤ u ≤ 1`. -/
lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith [exp_one_lt_three]

/-- Helper: `171 * u < Real.exp u` for every `u ≥ 10`. -/
lemma mul_171_lt_exp_of_ge_10 {u : ℝ} (hu : 10 ≤ u) :
    171 * u < Real.exp u := by
  have he10 : (20000 : ℝ) < Real.exp 10 := by
    have h1 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ two_point_seven_lt_exp_one (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1
    have h2 : (20000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
    linarith
  have htail : u / 10 ≤ Real.exp (u - 10) := by
    have h := Real.add_one_le_exp (u - 10)
    linarith
  have hlt1 : (20000 : ℝ) * (u / 10) < Real.exp 10 * (u / 10) :=
    mul_lt_mul_of_pos_right he10 (by linarith)
  have hle2 : Real.exp 10 * (u / 10) ≤ Real.exp 10 * Real.exp (u - 10) :=
    mul_le_mul_of_nonneg_left htail (Real.exp_pos 10).le
  have hmul : (20000 : ℝ) * (u / 10) < Real.exp u := by
    have heq : Real.exp 10 * Real.exp (u - 10) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  linarith

/-- Helper: geometric tail `∑_{s ∈ Icc 1 N} r^s ≤ 2 * r` whenever `0 ≤ r ≤ 1/2`. -/
lemma sum_Icc_pow_le_two_mul {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ∑ s ∈ Finset.Icc 1 N, r ^ s ≤ 2 * r := by
  cases N with
  | zero => simp; linarith
  | succ n =>
      have htele : (1 - r) * (∑ s ∈ Finset.Icc 1 (n + 1), r ^ s) = r - r ^ (n + 2) := by
        have h1 : ∑ s ∈ Finset.Icc 1 (n + 1), r ^ s = ∑ j ∈ Finset.range (n + 1), r ^ (j + 1) := by
          refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
          · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs; simp only [Finset.mem_Icc] at hs; congr 1; omega
        rw [h1]
        have hfac : (∑ j ∈ Finset.range (n + 1), r ^ (j + 1)) =
            r * ∑ j ∈ Finset.range (n + 1), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hfac, ← mul_assoc, mul_comm (1 - r) r, mul_assoc]
        have hgeom := mul_geom_sum r (n + 1)
        have hneg : (1 - r) * ∑ j ∈ Finset.range (n + 1), r ^ j = 1 - r ^ (n + 1) := by linarith
        rw [hneg, mul_sub, mul_one, ← pow_succ']
      have hpow_nn : 0 ≤ r ^ (n + 2) := pow_nonneg hr0 _
      have h1mr : 1 / 2 ≤ 1 - r := by linarith
      nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 (n + 1)) fun s _ => pow_nonneg hr0 s]

/-! ### Parameter Regime Bundle for Proposition I.4 (`prop:weyl`) -/

/-- Parameter bundle for Proposition I.4 (`prop:weyl`, `app_batch.tex:70–86`):
    given `0 < ε ≤ 1/4` and `R = M ε^2 / ln M ≥ exp 100`, establishes all parameter,
    gate-count, Bernstein-failure, contraction, trace-moment, and collision-mass bounds. -/
structure WeylParamBounds (M : ℕ) (ε : ℝ) : Prop where
  M_ge_three : 3 ≤ M
  logM_ge_100 : 100 ≤ Real.log (M : ℝ)
  R_def : let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ); Real.exp 100 ≤ R ∧ R ≤ (M : ℝ) / 16
  logR_bounds : let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ); 100 ≤ Real.log R ∧ Real.log R ≤ Real.log (M : ℝ)
  l_pos : 0 < Nat.clog 2 (M ^ 6)
  l_le_10logM : (Nat.clog 2 (M ^ 6) : ℝ) ≤ 10 * Real.log (M : ℝ)
  d_ge_M6 : M ^ 6 ≤ 2 ^ (Nat.clog 2 (M ^ 6))
  B_ge_4 : 4 ≤ Nat.floor (Real.log ((M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) / (360 * ε ^ 2))
  B_bounds :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    Real.log R / (480 * ε ^ 2) ≤ (B : ℝ) ∧ (B : ℝ) ≤ Real.log R / (360 * ε ^ 2)
  ka2_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    (k : ℝ) * (3 * ε) ^ 2 ≤ Real.log R / 20
  k_le_M :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    (k : ℝ) ≤ (M : ℝ) / 180
  gate_bound :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    ((64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 : ℕ) : ℝ) ≤
      40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3
  bernstein_lt_one :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let a := 3 * ε
    let T := R ^ (1 / 4 : ℝ)
    let η := R ^ (-(2 / 5 : ℝ))
    2 * (((2 ^ l : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
        (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3))) < 1
  contraction_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let η := R ^ (-(2 / 5 : ℝ))
    ∑ s ∈ Finset.Icc 1 (2 * k), ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s ≤ η / 32
  k2_div_d_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let η := R ^ (-(2 / 5 : ℝ))
    (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ η / 1000 ∧
    (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ 1 / (32400 * R ^ 4)
  gentle_restore_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let T := R ^ (1 / 4 : ℝ)
    let η := R ^ (-(2 / 5 : ℝ))
    4 * T ^ 2 * Real.sqrt ((3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ))) ≤ η / 16
  pow4_tail_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let a := 3 * ε
    let T := R ^ (1 / 4 : ℝ)
    let η := R ^ (-(2 / 5 : ℝ))
    (T ^ 3)⁻¹ * (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ η
  inv_moment_le :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let k := 2 * Nat.floor (Real.log R / (360 * ε ^ 2))
    let a := 3 * ε
    ((1 - a ^ 2) ^ k)⁻¹ ≤ R

/-- Verification of all parameter bounds in `WeylParamBounds M ε` whenever
    `0 < ε ≤ 1/4` and `R = M ε^2 / ln M ≥ exp 100`. -/
theorem weylParams_bounds {M : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) :
    WeylParamBounds M ε := by
  have hM3 : 3 ≤ M := by
    have hR0 : 0 < (M : ℝ) * ε ^ 2 / Real.log (M : ℝ) := lt_of_lt_of_le (Real.exp_pos 100) hR
    have hR1 : (1 : ℝ) < (M : ℝ) * ε ^ 2 / Real.log (M : ℝ) := by
      have : (1 : ℝ) < Real.exp 100 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    by_contra hlt; push Not at hlt
    interval_cases M
    · norm_num at hR0
    · norm_num at hR0
    · have hlog2 : (2 / 3 : ℝ) < Real.log 2 := two_thirds_lt_log_two
      have hε2 : ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hε0, hε1]
      have hR_le : ((2 : ℕ) : ℝ) * ε ^ 2 / Real.log ((2 : ℕ) : ℝ) ≤ (2 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 / 3 : ℝ) := by
        push_cast
        exact div_le_div₀ (by positivity) (by nlinarith only [hε2]) (by norm_num) hlog2.le
      linarith only [hR1, hR_le]
  set R : ℝ := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have hR_gt1 : 1 < R := by
    have : (1 : ℝ) < Real.exp 100 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hlogR_ge100 : 100 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos 100) hR
    rwa [Real.log_exp] at h
  have hM_ge3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
    have he1 : Real.exp 1 < (M : ℝ) := lt_of_lt_of_le exp_one_lt_three hM_ge3R
    have := Real.log_lt_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hR_le_M16 : R ≤ (M : ℝ) / 16 := by
    dsimp only [R]
    have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε0, hε1]
    have hnum : (M : ℝ) * ε ^ 2 ≤ (M : ℝ) / 16 := by nlinarith only [hε2, hM_ge3R]
    exact (div_le_self (by positivity) hlogM_gt1.le).trans hnum
  have hR_le_M : R ≤ (M : ℝ) := by linarith
  have hlogR_le_logM : Real.log R ≤ Real.log (M : ℝ) := Real.log_le_log hR_pos hR_le_M
  have hlogM_ge100 : 100 ≤ Real.log (M : ℝ) := le_trans hlogR_ge100 hlogR_le_logM
  set l : ℕ := Nat.clog 2 (M ^ 6)
  have hM6_gt1 : 1 < M ^ 6 := by
    have : 3 ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left hM3 6
    omega
  have hl_pos : 0 < l := Nat.clog_pos (by norm_num) hM6_gt1
  have hd_ge_M6 : M ^ 6 ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) (M ^ 6)
  have hd_lt_2M6 : 2 ^ (l - 1) < M ^ 6 := by
    by_contra hle; push Not at hle
    have hclog := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).mpr hle
    change l ≤ l - 1 at hclog
    omega
  have hl_log2 : ((l - 1 : ℕ) : ℝ) * Real.log 2 < 6 * Real.log (M : ℝ) := by
    have hcast : ((2 ^ (l - 1) : ℕ) : ℝ) < ((M ^ 6 : ℕ) : ℝ) := by exact_mod_cast hd_lt_2M6
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
    simpa [Nat.cast_ofNat] using hlog
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := two_thirds_lt_log_two
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  have hl_le_10logM : (l : ℝ) ≤ 10 * Real.log (M : ℝ) := by
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl_pos]; simp
    rw [hl1] at hl_log2
    have hlm1_nn : 0 ≤ (l : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
      linarith
    nlinarith only [hl_log2, hlog2_gt, hlm1_nn, hlogM_ge100]
  have hlogd_le : Real.log ((2 ^ l : ℕ) : ℝ) ≤ 7 * Real.log (M : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl_pos]; simp
    rw [hl1] at hl_log2
    linarith
  set B : ℕ := Nat.floor (Real.log R / (360 * ε ^ 2))
  have hdiv_ge : (40 / 9 : ℝ) ≤ Real.log R / (360 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε0, hε1]
    nlinarith only [hε2, hlogR_ge100]
  have hB_ge4 : 4 ≤ B := Nat.le_floor (by linarith)
  have hB_upper : (B : ℝ) ≤ Real.log R / (360 * ε ^ 2) := Nat.floor_le (by positivity)
  have hB_lower : Real.log R / (480 * ε ^ 2) ≤ (B : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (Real.log R / (360 * ε ^ 2))
    have h1 : Real.log R / (480 * ε ^ 2) = (3 / 4 : ℝ) * (Real.log R / (360 * ε ^ 2)) := by ring
    linarith
  set k : ℕ := 2 * B
  set a : ℝ := 3 * ε
  have hka2 : (k : ℝ) * a ^ 2 ≤ Real.log R / 20 := by
    have hk_eq : (k : ℝ) = 2 * (B : ℝ) := by push_cast [k]; rfl
    rw [hk_eq]
    have hmul := mul_le_mul_of_nonneg_right hB_upper (by positivity : (0 : ℝ) ≤ 18 * ε ^ 2)
    have hrhs : Real.log R / (360 * ε ^ 2) * (18 * ε ^ 2) = Real.log R / 20 := by
      field_simp [hε0.ne']; ring
    rw [hrhs] at hmul
    linarith only [hmul, show 2 * (B : ℝ) * a ^ 2 = (B : ℝ) * (18 * ε ^ 2) by dsimp only [a]; ring]
  have hk_le_MR : (k : ℝ) ≤ (M : ℝ) / (180 * R) := by
    have hk_eq : (k : ℝ) = 2 * (B : ℝ) := by push_cast [k]; rfl
    rw [hk_eq]
    have h1 : 2 * (B : ℝ) ≤ Real.log R / (180 * ε ^ 2) := by
      linarith only [hB_upper, show 2 * (Real.log R / (360 * ε ^ 2)) = Real.log R / (180 * ε ^ 2) by ring]
    have h2 : Real.log R / (180 * ε ^ 2) ≤ Real.log (M : ℝ) / (180 * ε ^ 2) :=
      div_le_div_of_nonneg_right hlogR_le_logM (by positivity)
    have h3 : Real.log (M : ℝ) / (180 * ε ^ 2) = (M : ℝ) / (180 * R) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hMR' : (M : ℝ) * ε ^ 2 = R * Real.log (M : ℝ) := by
        dsimp only [R]; field_simp [hlogM_pos.ne']
      linarith
    linarith
  have hk_le_M : (k : ℝ) ≤ (M : ℝ) / 180 := by
    have h1 : (M : ℝ) / (180 * R) ≤ (M : ℝ) / 180 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hR_gt1, hM_ge3R]
    linarith
  have hgate : ((64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 : ℕ) : ℝ) ≤
      40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := by
    push_cast
    have hk_logM : (k : ℝ) ≤ Real.log (M : ℝ) / (180 * ε ^ 2) := by
      have hk_eq : (k : ℝ) = 2 * (B : ℝ) := by push_cast [k]; rfl
      rw [hk_eq]
      calc 2 * (B : ℝ) ≤ 2 * (Real.log R / (360 * ε ^ 2)) := by linarith
        _ = Real.log R / (180 * ε ^ 2) := by ring
        _ ≤ Real.log (M : ℝ) / (180 * ε ^ 2) := div_le_div_of_nonneg_right hlogR_le_logM (by positivity)
    have hk_inv : (k : ℝ) ≤ (1 / 180 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) := by
      rw [inv_pow]
      linarith [show Real.log (M : ℝ) / (180 * ε ^ 2) = (1 / 180 : ℝ) * (ε ^ 2)⁻¹ * Real.log (M : ℝ) by ring]
    have hεinv2 : (16 : ℝ) ≤ ε⁻¹ ^ 2 := by
      rw [inv_pow]
      have h1 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε0, hε1]
      rw [show (16 : ℝ) = (1 / 16 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) h1
    have hL2 : (l : ℝ) ^ 2 ≤ 100 * (Real.log (M : ℝ)) ^ 2 := by
      nlinarith only [hl_le_10logM, Nat.cast_nonneg (α := ℝ) l, hlogM_pos]
    have ht1 : 64 * (k : ℝ) * (l : ℝ) ^ 2 ≤ 36 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := by
      have h1 := mul_le_mul hk_inv hL2 (sq_nonneg _) (by positivity)
      linarith only [h1,
        show (64 : ℝ) * ((1 / 180 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) * (100 * (Real.log (M : ℝ)) ^ 2)) =
          (320 / 9 : ℝ) * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 by ring,
        show (0 : ℝ) ≤ ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 by positivity]
    have ht2 : 16 * (k : ℝ) * (l : ℝ) ≤ 1 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := by
      have h1 := mul_le_mul hk_inv hl_le_10logM (Nat.cast_nonneg l) (by positivity)
      have h2 : (Real.log (M : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hlogM_ge100, sq_nonneg (Real.log (M : ℝ))]
      have h3 : (16 : ℝ) * ((1 / 180 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) * (10 * Real.log (M : ℝ))) =
          (8 / 9 : ℝ) * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 2 := by ring
      linarith only [h1, h3,
        mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (8 / 9 : ℝ) * ε⁻¹ ^ 2),
        show (0 : ℝ) ≤ ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 by positivity]
    have ht3 : 5 * (l : ℝ) + 2 ≤ 1 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := by
      have h1 : 5 * (l : ℝ) + 2 ≤ 51 * Real.log (M : ℝ) := by linarith only [hl_le_10logM, hlogM_ge100]
      have h2 : 51 * Real.log (M : ℝ) ≤ 16 * (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hlogM_ge100, sq_nonneg (Real.log (M : ℝ))]
      have h3 : 16 * (Real.log (M : ℝ)) ^ 3 ≤ ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hεinv2, pow_nonneg hlogM_pos.le 3]
      linarith only [h1, h2, h3]
    linarith [show (0 : ℝ) ≤ ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 by positivity]
  set T : ℝ := R ^ (1 / 4 : ℝ)
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  have hR_rpow : ∀ p : ℝ, R ^ p = Real.exp (p * Real.log R) := fun p => by
    rw [Real.rpow_def_of_pos hR_pos]; ring_nf
  have hT2 : T ^ 2 = R ^ (1 / 2 : ℝ) := by
    dsimp only [T]
    rw [hR_rpow, hR_rpow, sq, ← Real.exp_add]; congr 1; ring
  have hT3_inv : (T ^ 3)⁻¹ = R ^ (-(3 / 4 : ℝ)) := by
    dsimp only [T]
    rw [hR_rpow, hR_rpow, show Real.exp ((1 / 4 : ℝ) * Real.log R) ^ 3 =
      Real.exp ((1 / 4 : ℝ) * Real.log R) * Real.exp ((1 / 4 : ℝ) * Real.log R) *
      Real.exp ((1 / 4 : ℝ) * Real.log R) by ring,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hbern : 2 * (((2 ^ l : ℕ) : ℝ) ^ (2 * k)) *
      Real.exp (-(η * (M : ℝ) / 8) ^ 2 /
        (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3))) < 1 := by
    have h1a2 : (1 + a ^ 2) ^ (2 * k) ≤ R ^ (1 / 10 : ℝ) := by
      calc
        (1 + a ^ 2) ^ (2 * k) ≤ (Real.exp (a ^ 2)) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a ^ 2)]) _
        _ = Real.exp ((2 * k : ℕ) * a ^ 2) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 / 10 : ℝ) * Real.log R) := by
            apply Real.exp_le_exp.mpr; push_cast; linarith
        _ = R ^ (1 / 10 : ℝ) := (hR_rpow _).symm
    have hT2η : T ^ 2 * η = R ^ (1 / 10 : ℝ) := by
      rw [hT2]; dsimp only [η]
      rw [hR_rpow, hR_rpow, hR_rpow, ← Real.exp_add]; congr 1; ring
    have hη2 : η ^ 2 = R ^ (-(4 / 5 : ℝ)) := by
      dsimp only [η]
      rw [hR_rpow, hR_rpow, sq, ← Real.exp_add]; congr 1; ring
    have hR10_pos : 0 < R ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hR_pos _
    have hden_le : 2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3) ≤
        3 * (M : ℝ) * R ^ (1 / 10 : ℝ) := by
      have h1 : (M : ℝ) * (1 + a ^ 2) ^ (2 * k) ≤ (M : ℝ) * R ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left h1a2 (by positivity)
      have h2 : T ^ 2 * (η * (M : ℝ) / 8) / 3 = ((M : ℝ) / 24) * R ^ (1 / 10 : ℝ) := by
        rw [← hT2η]; ring
      linarith [mul_pos (by positivity : (0 : ℝ) < M) hR10_pos]
    have hden_pos : 0 < 2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3) := by
      positivity
    have hexp_ge : (1 / 192 : ℝ) * ((M : ℝ) / R) * R ^ (1 / 10 : ℝ) ≤
        (η * (M : ℝ) / 8) ^ 2 /
          (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3)) := by
      have hnum : (η * (M : ℝ) / 8) ^ 2 = ((M : ℝ) ^ 2 / 64) * R ^ (-(4 / 5 : ℝ)) := by
        rw [← hη2]; ring
      rw [hnum]
      calc
        (1 / 192 : ℝ) * ((M : ℝ) / R) * R ^ (1 / 10 : ℝ)
          = ((M : ℝ) ^ 2 / 64) * R ^ (-(4 / 5 : ℝ)) / (3 * (M : ℝ) * R ^ (1 / 10 : ℝ)) := by
              have hprod : R ^ (-(4 / 5 : ℝ)) = R⁻¹ * R ^ (1 / 10 : ℝ) * R ^ (1 / 10 : ℝ) := by
                have hRinv : R⁻¹ = Real.exp (-Real.log R) := by rw [Real.exp_neg, Real.exp_log hR_pos]
                rw [hR_rpow (-(4 / 5 : ℝ)), hR_rpow (1 / 10 : ℝ), hRinv, ← Real.exp_add, ← Real.exp_add]
                congr 1; ring
              rw [hprod]
              field_simp [hR_pos.ne', hR10_pos.ne', (show (M : ℝ) ≠ 0 by positivity)]
              ring
        _ ≤ ((M : ℝ) ^ 2 / 64) * R ^ (-(4 / 5 : ℝ)) /
              (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hlog_lhs : Real.log (2 * (((2 ^ l : ℕ) : ℝ) ^ (2 * k))) ≤
        (4 / 45 : ℝ) * ((M : ℝ) / R) * Real.log R := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h1 : ((2 * k : ℕ) : ℝ) * Real.log ((2 ^ l : ℕ) : ℝ) ≤
          (7 / 90 : ℝ) * ((M : ℝ) / R) * Real.log R := by
        have h2k : ((2 * k : ℕ) : ℝ) ≤ (1 / 90 : ℝ) * ((M : ℝ) / R) * (Real.log R / Real.log (M : ℝ)) := by
          have hk_eq : ((2 * k : ℕ) : ℝ) = 4 * (B : ℝ) := by push_cast [k]; ring
          rw [hk_eq]
          have hMR : (M : ℝ) / R = Real.log (M : ℝ) / ε ^ 2 := by
            dsimp only [R]; field_simp [hε0.ne', hlogM_pos.ne']
          have hrhs : (1 / 90 : ℝ) * ((M : ℝ) / R) * (Real.log R / Real.log (M : ℝ)) =
              Real.log R / (90 * ε ^ 2) := by
            rw [hMR]; field_simp [hε0.ne', hlogM_pos.ne']
          rw [hrhs]
          linarith only [hB_upper, show 4 * (Real.log R / (360 * ε ^ 2)) = Real.log R / (90 * ε ^ 2) by ring]
        calc
          ((2 * k : ℕ) : ℝ) * Real.log ((2 ^ l : ℕ) : ℝ)
            ≤ ((1 / 90 : ℝ) * ((M : ℝ) / R) * (Real.log R / Real.log (M : ℝ))) *
                (7 * Real.log (M : ℝ)) :=
              mul_le_mul h2k hlogd_le (Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)) (by positivity)
          _ = (7 / 90 : ℝ) * ((M : ℝ) / R) * Real.log R := by field_simp [hlogM_pos.ne']
      have h2 : Real.log 2 ≤ (1 / 90 : ℝ) * ((M : ℝ) / R) * Real.log R := by
        have hMR16 : (16 : ℝ) ≤ (M : ℝ) / R := by rw [le_div_iff₀ hR_pos]; linarith only [hR_le_M16]
        nlinarith only [hlog2_lt, hMR16, hlogR_ge100]
      linarith only [h1, h2]
    have hstrict : (4 / 45 : ℝ) * ((M : ℝ) / R) * Real.log R <
        (1 / 192 : ℝ) * ((M : ℝ) / R) * R ^ (1 / 10 : ℝ) := by
      have h171 := mul_171_lt_exp_of_ge_10 (u := Real.log R / 10) (by linarith only [hlogR_ge100])
      have hR10_eq : R ^ (1 / 10 : ℝ) = Real.exp (Real.log R / 10) := by
        rw [hR_rpow]; congr 1; ring
      rw [← hR10_eq] at h171
      have hMR_pos : 0 < (M : ℝ) / R := div_pos (by positivity) hR_pos
      nlinarith only [h171, hMR_pos, hlogR_ge100]
    have hlog_lt : Real.log (2 * (((2 ^ l : ℕ) : ℝ) ^ (2 * k))) <
        (η * (M : ℝ) / 8) ^ 2 /
          (2 * ((M : ℝ) * (1 + a ^ 2) ^ (2 * k) + T ^ 2 * (η * (M : ℝ) / 8) / 3)) :=
      lt_of_le_of_lt hlog_lhs (lt_of_lt_of_le hstrict hexp_ge)
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity)] at hexp_lt
    rw [neg_div, Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by simpa [one_mul] using hexp_lt)
  have hd_sqrt_ge : (M : ℝ) ^ 3 ≤ Real.sqrt ((2 ^ l : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hd_ge_M6
    linarith [show ((M : ℝ) ^ 3) ^ 2 = (M : ℝ) ^ 6 by ring]
  have hratio_le : 4 * (k : ℝ) / Real.sqrt ((2 ^ l : ℕ) : ℝ) ≤ 1 / (45 * R ^ 2) := by
    have h1 : 4 * (k : ℝ) / Real.sqrt ((2 ^ l : ℕ) : ℝ) ≤ (4 * ((M : ℝ) / 180)) / (M : ℝ) ^ 3 :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hd_sqrt_ge
    have h2 : (4 * ((M : ℝ) / 180)) / (M : ℝ) ^ 3 = 1 / (45 * (M : ℝ) ^ 2) := by
      field_simp [(show (M : ℝ) ≠ 0 by positivity)]; ring
    have h3 : 1 / (45 * (M : ℝ) ^ 2) ≤ 1 / (45 * R ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith only [pow_le_pow_left₀ hR_pos.le hR_le_M 2]
    linarith only [h1, h2, h3]
  have hR_ge_100 : (100 : ℝ) ≤ R := by linarith only [hR, Real.add_one_le_exp (100 : ℝ)]
  have hcontr : ∑ s ∈ Finset.Icc 1 (2 * k),
      ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s ≤ η / 32 := by
    have hr1 : 4 * (k : ℝ) / Real.sqrt ((2 ^ l : ℕ) : ℝ) ≤ 1 / 2 := by
      have : 1 / (45 * R ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hR_ge_100]
      linarith only [hratio_le, this]
    have hsum := sum_Icc_pow_le_two_mul (N := 2 * k) (by positivity) hr1
    have hR2_le : 2 * (1 / (45 * R ^ 2)) ≤ η / 32 := by
      have h1 : 2 * (1 / (45 * R ^ 2)) = (2 / 45 : ℝ) * (R⁻¹ * R⁻¹) := by
        field_simp [hR_pos.ne']
      have hRinv : R⁻¹ ≤ 1 / 100 := by
        rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hR_ge_100
      have hRinv_le_η : R⁻¹ ≤ η := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by norm_num)
      rw [h1]
      calc (2 / 45 : ℝ) * (R⁻¹ * R⁻¹) ≤ (2 / 45 : ℝ) * ((1 / 100 : ℝ) * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hRinv hRinv_le_η (by positivity) (by norm_num)) (by norm_num)
        _ ≤ η / 32 := by linarith
    linarith
  have hk2_d_R4 : (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ 1 / (32400 * R ^ 4) := by
    have h1 : (k : ℝ) ^ 2 ≤ ((M : ℝ) / 180) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_M 2
    have h2 : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hd_ge_M6
    have h3 : (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ ((M : ℝ) / 180) ^ 2 / (M : ℝ) ^ 6 :=
      div_le_div₀ (by positivity) h1 (by positivity) h2
    have h4 : ((M : ℝ) / 180) ^ 2 / (M : ℝ) ^ 6 = 1 / (32400 * (M : ℝ) ^ 4) := by
      field_simp [(show (M : ℝ) ≠ 0 by positivity)]; ring
    have h5 : 1 / (32400 * (M : ℝ) ^ 4) ≤ 1 / (32400 * R ^ 4) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := pow_le_pow_left₀ hR_pos.le hR_le_M 4
      linarith
    linarith
  have hk2_d_η : (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ η / 1000 := by
    have hR4 : (R ^ 4)⁻¹ ≤ η := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by norm_num)
    have h1 : 1 / (32400 * R ^ 4) = (1 / 32400 : ℝ) * (R ^ 4)⁻¹ := by ring
    linarith
  have hgentle : 4 * T ^ 2 * Real.sqrt ((3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ))) ≤ η / 16 := by
    have hinside : (3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) ≤ (1 / (100 * R ^ 2)) ^ 2 := by
      have h1 : (3 / 2 : ℝ) * (1 / (32400 * R ^ 4)) = (1 / 21600 : ℝ) / R ^ 4 := by ring
      have h2 : (1 / (100 * R ^ 2)) ^ 2 = (1 / 10000 : ℝ) / R ^ 4 := by ring
      have h3 : (1 / 21600 : ℝ) / R ^ 4 ≤ (1 / 10000 : ℝ) / R ^ 4 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hk2_d_R4 (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hsq : Real.sqrt ((3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ))) ≤ 1 / (100 * R ^ 2) := by
      calc _ ≤ Real.sqrt ((1 / (100 * R ^ 2)) ^ 2) := Real.sqrt_le_sqrt hinside
        _ = 1 / (100 * R ^ 2) := Real.sqrt_sq (by positivity)
    have hprod : 4 * T ^ 2 * (1 / (100 * R ^ 2)) = (1 / 25 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by
      rw [hT2, hR_rpow, hR_rpow]
      have hR2 : R ^ 2 = Real.exp (2 * Real.log R) := by
        rw [← Real.rpow_natCast, hR_rpow]; norm_num
      rw [hR2]
      have hdiv : Real.exp ((1 / 2 : ℝ) * Real.log R) / Real.exp (2 * Real.log R) =
          Real.exp (-(3 / 2 : ℝ) * Real.log R) := by
        rw [← Real.exp_sub]; congr 1; ring
      calc 4 * Real.exp ((1 / 2 : ℝ) * Real.log R) * (1 / (100 * Real.exp (2 * Real.log R)))
          = (1 / 25 : ℝ) * (Real.exp ((1 / 2 : ℝ) * Real.log R) / Real.exp (2 * Real.log R)) := by ring
        _ = (1 / 25 : ℝ) * Real.exp (-(3 / 2 : ℝ) * Real.log R) := by rw [hdiv]
    have hR32_le : R ^ (-(3 / 2 : ℝ)) ≤ η :=
      Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by norm_num)
    have hstep := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * T ^ 2)
    linarith
  have hpow4 : (T ^ 3)⁻¹ * (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ η := by
    have ha2_le1 : a ^ 2 ≤ 1 := by dsimp only [a]; nlinarith only [hε0, hε1]
    have hbase : 1 + 6 * a ^ 2 + a ^ 4 ≤ Real.exp (7 * a ^ 2) := by
      have h1 : 1 + 6 * a ^ 2 + a ^ 4 ≤ 1 + 7 * a ^ 2 := by nlinarith only [ha2_le1, sq_nonneg a]
      exact h1.trans (by linarith only [Real.add_one_le_exp (7 * a ^ 2)])
    have hk_pow : (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ R ^ (7 / 20 : ℝ) := by
      calc
        (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ (Real.exp (7 * a ^ 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
        _ = Real.exp ((k : ℝ) * (7 * a ^ 2)) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp ((7 / 20 : ℝ) * Real.log R) := Real.exp_le_exp.mpr (by linarith)
        _ = R ^ (7 / 20 : ℝ) := (hR_rpow _).symm
    rw [hT3_inv]
    calc
      R ^ (-(3 / 4 : ℝ)) * (1 + 6 * a ^ 2 + a ^ 4) ^ k
        ≤ R ^ (-(3 / 4 : ℝ)) * R ^ (7 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hk_pow (Real.rpow_nonneg hR_pos.le _)
      _ = η := by
          dsimp only [η]
          rw [hR_rpow, hR_rpow, hR_rpow, ← Real.exp_add]; congr 1; ring
  have hinv_mom : ((1 - a ^ 2) ^ k)⁻¹ ≤ R := by
    have ha2_le : a ^ 2 ≤ 9 / 16 := by dsimp only [a]; nlinarith only [hε0, hε1]
    have h1ma2_pos : 0 < 1 - a ^ 2 := by linarith only [ha2_le]
    have hbase : (1 - a ^ 2)⁻¹ ≤ Real.exp (3 * a ^ 2) := by
      have h1 : (1 - a ^ 2)⁻¹ ≤ 1 + 3 * a ^ 2 := by
        rw [inv_le_iff_one_le_mul₀' h1ma2_pos]
        nlinarith only [ha2_le, sq_nonneg a]
      exact h1.trans (by linarith only [Real.add_one_le_exp (3 * a ^ 2)])
    calc
      ((1 - a ^ 2) ^ k)⁻¹ = ((1 - a ^ 2)⁻¹) ^ k := (inv_pow _ _).symm
      _ ≤ (Real.exp (3 * a ^ 2)) ^ k := pow_le_pow_left₀ (inv_nonneg.mpr h1ma2_pos.le) hbase k
      _ = Real.exp ((k : ℝ) * (3 * a ^ 2)) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr (by linarith)
      _ = R := Real.exp_log hR_pos
  exact
    { M_ge_three := hM3
      logM_ge_100 := hlogM_ge100
      R_def := ⟨hR, hR_le_M16⟩
      logR_bounds := ⟨hlogR_ge100, hlogR_le_logM⟩
      l_pos := hl_pos
      l_le_10logM := hl_le_10logM
      d_ge_M6 := hd_ge_M6
      B_ge_4 := hB_ge4
      B_bounds := ⟨hB_lower, hB_upper⟩
      ka2_le := hka2
      k_le_M := hk_le_M
      gate_bound := hgate
      bernstein_lt_one := hbern
      contraction_le := hcontr
      k2_div_d_le := ⟨hk2_d_η, hk2_d_R4⟩
      gentle_restore_le := hgentle
      pow4_tail_le := hpow4
      inv_moment_le := hinv_mom }

/-- **Mixed-Reference Single-Batch KL Divergence Bound (`app_batch.tex:100–125`):**
    Parameterized cleanly over general `(l, k, M, R, a, T, η)` so no `Nat.clog`/`Nat.floor`
    unfolding occurs during `HermitianMat` elaboration. -/
theorem mixed_batch_kl_le {l k M : ℕ} (hl : 0 < l) (hM : 0 < M)
    {R a T : ℝ} (hR : Real.exp 100 ≤ R) (ha : |a| < 1) (hT : 0 < T)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (hgood :
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare hl a T (cs i)) ≤
        phaseMomentOp hl (k := k) a +
          (η / 8) • (1 + phaseMomentOp hl (k := k) (2 * a / (1 + a ^ 2))))
    (hcontr : ∑ s ∈ Finset.Icc 1 (2 * k),
      ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s ≤ R ^ (-(2 / 5 : ℝ)) / 32)
    (hgentle : 4 * T ^ 2 * Real.sqrt ((3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ))) ≤
      R ^ (-(2 / 5 : ℝ)) / 16)
    (hpow4 : (T ^ 3)⁻¹ * (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ R ^ (-(2 / 5 : ℝ)))
    (hinv_R : ((1 - a ^ 2) ^ k)⁻¹ ≤ R)
    {m : ℕ} (Λ : POVM (Fin m) (Fin k → GaloisField 2 l)) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (M : ℝ)⁻¹ * ∑ i : Fin M,
      klDiv (Λ.measure ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k))
            (Λ.measure ((involutionAltState hl (cs i) a ha.le) ⊗ᴹ^ k)) ≤
      19 * (R ^ (-(2 / 5 : ℝ))) * Real.log R := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  have hlogR_ge : 100 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos 100) hR; rwa [Real.log_exp] at h
  have hη_le1 : η ≤ 1 := by
    have h1 : 1 ≤ R := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let ρ₀k := ρ₀ ⊗ᴹ^ k
  let p₀ : ProbDistribution (Fin m) := Λ.measure ρ₀k
  let ρi (i : Fin M) := involutionAltState hl (cs i) a ha.le
  let qi (i : Fin M) : ProbDistribution (Fin m) := Λ.measure (ρi i ⊗ᴹ^ k)
  let Zi (i : Fin M) := involutionTensor hl a (cs i)
  let Fi (i : Fin M) := cappedLikelihood hl a T (cs i)
  have hge_low : ∀ i : Fin M, ((1 - |a|) ^ k) • ρ₀k.M ≤ (ρi i ⊗ᴹ^ k).M := fun i =>
    npow_smul_le (by linarith) (involutionAltState_ge_smul_uniform hl (cs i) a ha.le) k
  have hle_high : ∀ i : Fin M, (ρi i ⊗ᴹ^ k).M ≤ ((1 + |a|) ^ k) • ρ₀k.M := fun i => by
    have h := npow_smul_le (by positivity : (0 : ℝ) ≤ (1 + |a|)⁻¹)
      (by
        have h1 := involutionAltState_le_smul_uniform hl (cs i) a ha.le
        have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + |a|))
        rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2) k
    have h3 := smul_le_smul_of_nonneg_left h (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |a|) k)
    rwa [smul_smul, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_smul] at h3
  have hac : ∀ i : Fin M, AbsCont p₀ (qi i) := fun i y hq0 => by
    have h := HermitianMat.inner_mono (Λ.nonneg y) (hge_low i)
    rw [inner_smul_right] at h
    have hp0_eq : (p₀ y : ℝ) = ⟪Λ.mats y, ρ₀k.M⟫_ℝ := rfl
    have hqi_eq : (qi i y : ℝ) = ⟪Λ.mats y, (ρi i ⊗ᴹ^ k).M⟫_ℝ := rfl
    rw [← hp0_eq, ← hqi_eq, hq0] at h
    have hpos : (0 : ℝ) < (1 - |a|) ^ k := pow_pos (by linarith only [ha]) k
    exact le_antisymm (by nlinarith only [h, hpos]) (prob_nonneg p₀ y)
  have hrev_ac : ∀ i : Fin M, ∀ y : Fin m, (p₀ y : ℝ) = 0 → (qi i y : ℝ) = 0 := fun i y hp0 => by
    have h := HermitianMat.inner_mono (Λ.nonneg y) (hle_high i)
    rw [inner_smul_right] at h
    have hp0_eq : (p₀ y : ℝ) = ⟪Λ.mats y, ρ₀k.M⟫_ℝ := rfl
    have hqi_eq : (qi i y : ℝ) = ⟪Λ.mats y, (ρi i ⊗ᴹ^ k).M⟫_ℝ := rfl
    rw [← hp0_eq, ← hqi_eq, hp0, mul_zero] at h
    exact le_antisymm h (prob_nonneg (qi i) y)
  let Ay (y : Fin m) : MState (Fin k → GaloisField 2 l) :=
    if h : 0 < ρ₀k.exp_val (Λ.mats y) then outcomeState ρ₀k (Λ.mats y) (Λ.nonneg y) h else ρ₀k
  have hprob_eq : ∀ y : Fin m, (p₀ y : ℝ) = ρ₀k.exp_val (Λ.mats y) := fun y =>
    (real_inner_comm (Λ.mats y) ρ₀k.M).symm
  have hAy_avg : ∑ y : Fin m, (p₀ y : ℝ) • (Ay y).M = ρ₀k.M := by
    have hterm : ∀ y : Fin m, (p₀ y : ℝ) • (Ay y).M =
        if h : 0 < ρ₀k.exp_val (Λ.mats y) then
          (p₀ y : ℝ) • (outcomeState ρ₀k (Λ.mats y) (Λ.nonneg y) h).M
        else 0 := by
      intro y; dsimp only [Ay]
      split_ifs with h
      · rfl
      · have h0 : (p₀ y : ℝ) = 0 := by
          rw [hprob_eq y]
          exact le_antisymm (not_lt.mp h) (ρ₀k.exp_val_nonneg (Λ.nonneg y))
        rw [h0, zero_smul]
    simp_rw [hterm]
    exact outcomeState_avg_eq_ref ρ₀k Λ
  have hlik_eq : ∀ (i : Fin M) (y : Fin m), (p₀ y : ℝ) ≠ 0 →
      (qi i y : ℝ) / (p₀ y : ℝ) = ⟪(Ay y).M, Zi i⟫_ℝ := by
    intro i y hp0
    have hpos : 0 < ρ₀k.exp_val (Λ.mats y) := by
      rw [← hprob_eq y]; exact lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hp0)
    have hAy_y : Ay y = outcomeState ρ₀k (Λ.mats y) (Λ.nonneg y) hpos := dite_eq_left hpos
    rw [hAy_y]
    have hq_exp : (qi i y : ℝ) = (ρi i ⊗ᴹ^ k).exp_val (Λ.mats y) := (real_inner_comm _ _).symm
    rw [hq_exp, hprob_eq y, outcome_state_likelihood ρ₀k (ρi i ⊗ᴹ^ k) (uniform_npow_posDef hl)
      (Λ.mats y) (Λ.nonneg y) hpos, relDensity_uniform_involutionAltState_npow hl (cs i) a ha.le]
    rfl
  let f (i : Fin M) (y : Fin m) : ℝ := ⟪(Ay y).M, Fi i⟫_ℝ
  have hf_bounds : ∀ (i : Fin M) (y : Fin m), (p₀ y : ℝ) ≠ 0 →
      0 ≤ f i y ∧ f i y ≤ (qi i y : ℝ) / (p₀ y : ℝ) := fun i y hp0 => by
    rw [hlik_eq i y hp0]
    exact ⟨HermitianMat.inner_ge_zero (Ay y).nonneg (cappedLikelihood_nonneg hl ha.le hT.le (cs i)),
      HermitianMat.inner_mono (Ay y).nonneg (cappedLikelihood_le_involutionTensor hl a T (cs i))⟩
  have hρ₀k_tensor : ∀ (c' : Fin (4 * k) → GaloisField 2 l) (b' : ℝ) (hb' : |b'| ≤ 1),
      ⟪ρ₀k.M, involutionTensor hl b' c'⟫_ℝ = 1 := by
    intro c' b' hb'
    rw [← smul_involutionAltState_npow_eq_tensor hl c' b' hb', inner_smul_right,
      show ρ₀k.M = ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹) • (1 : HermitianMat (Fin k → GaloisField 2 l) ℂ) from
        uniform_npow_M_galois hl,
      inner_smul_left, real_inner_comm, HermitianMat.inner_one, MState.tr]
    simp only [starRingEnd_apply, star_trivial, mul_one]
    exact mul_inv_cancel₀ (by positivity)
  -- (1) Lost mass `1 - E[f] ≤ η`:
  have hlost : ∀ i : Fin M, 1 - probExpect p₀ (f i) ≤ η := by
    intro i
    have hr_avg : probExpect p₀ (fun y => ⟪(Ay y).M, Zi i⟫_ℝ) = 1 := by
      unfold probExpect
      have hterm : ∀ y : Fin m, (p₀ y : ℝ) * ⟪(Ay y).M, Zi i⟫_ℝ = (qi i y : ℝ) := by
        intro y
        by_cases hp0 : (p₀ y : ℝ) = 0
        · rw [hp0, zero_mul, hrev_ac i y hp0]
        · rw [← hlik_eq i y hp0, mul_div_cancel₀ _ hp0]
      simp_rw [hterm]
      exact (qi i).normalized
    have hdiff : 1 - probExpect p₀ (f i) = ⟪ρ₀k.M, Zi i - Fi i⟫_ℝ := by
      rw [← hr_avg, ← probExpect_sub]
      unfold probExpect
      have hterm : ∀ y : Fin m, (p₀ y : ℝ) * (⟪(Ay y).M, Zi i⟫_ℝ - f i y) =
          ⟪(p₀ y : ℝ) • (Ay y).M, Zi i - Fi i⟫_ℝ := fun y => by
        rw [inner_smul_left, inner_sub_right]; simp [f]
      simp_rw [hterm, ← sum_inner, hAy_avg]
    rw [hdiff]
    have hcap := cfc_sub_capped_le (involutionTensor_nonneg hl ha.le (cs i)) hT
    have hle1 : ⟪ρ₀k.M, Zi i - Fi i⟫_ℝ ≤ (T ^ 3)⁻¹ * ⟪ρ₀k.M, (Zi i).cfc (fun x => x ^ 4)⟫_ℝ := by
      have := HermitianMat.inner_mono ρ₀k.nonneg hcap
      rwa [inner_smul_right] at this
    have htr4 : ⟪ρ₀k.M, (Zi i).cfc (fun x => x ^ 4)⟫_ℝ = (1 + 6 * a ^ 2 + a ^ 4) ^ k := by
      rw [involutionTensor_pow4 hl a (cs i), inner_smul_right,
        hρ₀k_tensor (cs i) _ (abs_pow4_coeff_le_one a), mul_one]
    rw [htr4] at hle1
    exact hle1.trans hpow4
  -- (2) Average second moment `E_{i, y}[f^2] ≤ 1 + η`:
  have hsec : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p₀ (fun y => (f i y) ^ 2) ≤ 1 + η := by
    have hswap : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p₀ (fun y => (f i y) ^ 2) =
        probExpect p₀ (fun y => (M : ℝ)⁻¹ * ∑ i : Fin M, (f i y) ^ 2) := by
      simp only [probExpect, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    have h2m := preconditioned_batch_second_moment hl hM ha.le hT.le hη_pos.le cs
      hgood p₀ Ay ρ₀k hAy_avg
    have hdisc : 4 * T ^ 2 * Real.sqrt ⟪ρ₀k.M, 1 - distinctProj l k⟫_ℝ ≤ η / 16 := by
      have h1 : ⟪ρ₀k.M, 1 - distinctProj l k⟫_ℝ ≤ (3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) := by
        have h2 := uniform_discarded_mass_le (k := k) hl
        have h3 : (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) by positivity]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by positivity)).trans hgentle
    have hprod : (1 + η / 4) * (1 + ∑ s ∈ Finset.Icc 1 (2 * k),
        ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s) ≤ 1 + (1 / 2 : ℝ) * η := by
      nlinarith only [hcontr, hη_pos, hη_le1]
    dsimp only [f, Fi]
    linarith only [h2m, hdisc, hprod, hη_pos]
  -- (3) Inverse moment `E_y[1 / r_i] ≤ R`:
  have hinv_mom : ∀ i : Fin M,
      (∑ y : Fin m, if (p₀ y : ℝ) ≠ 0 then (p₀ y : ℝ) * (1 / ((qi i y : ℝ) / (p₀ y : ℝ))) else 0) ≤ R := by
    intro i
    let Zinv : HermitianMat (Fin k → GaloisField 2 l) ℂ :=
      (((1 - a ^ 2) ^ k : ℝ)⁻¹) • involutionTensor hl (-a) (cs i)
    have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith only [ha, sq_abs a, abs_nonneg a]
    have hZinv_nn : 0 ≤ Zinv :=
      smul_nonneg (by positivity) (involutionTensor_nonneg hl (by rw [abs_neg]; exact ha.le) (cs i))
    have hmul1 : (Zi i).mat * Zinv.mat = 1 := involutionTensor_mul_inv hl ha (cs i)
    have hpt : ∀ y : Fin m,
        (if (p₀ y : ℝ) ≠ 0 then (p₀ y : ℝ) * (1 / ((qi i y : ℝ) / (p₀ y : ℝ))) else 0) ≤
        (p₀ y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ := by
      intro y
      by_cases hp0 : (p₀ y : ℝ) = 0
      · simp [hp0]
      · rw [ite_eq_left hp0, hlik_eq i y hp0]
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg p₀ y)
        have hpos_r : 0 < ⟪(Ay y).M, Zi i⟫_ℝ := by
          rw [← hlik_eq i y hp0]
          have hpp : 0 < (p₀ y : ℝ) := lt_of_le_of_ne (prob_nonneg p₀ y) (Ne.symm hp0)
          have hqp : 0 < (qi i y : ℝ) :=
            lt_of_le_of_ne (prob_nonneg (qi i) y) (Ne.symm fun h0 => hp0 (hac i y h0))
          exact div_pos hqp hpp
        rw [one_div, inv_le_iff_one_le_mul₀' hpos_r]
        exact operator_jensen_inv (Ay y) (involutionTensor_nonneg hl ha.le (cs i)) hZinv_nn hmul1
    calc
      (∑ y : Fin m, if (p₀ y : ℝ) ≠ 0 then (p₀ y : ℝ) * (1 / ((qi i y : ℝ) / (p₀ y : ℝ))) else 0)
        ≤ ∑ y : Fin m, (p₀ y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ := Finset.sum_le_sum fun y _ => hpt y
      _ = ⟪ρ₀k.M, Zinv⟫_ℝ := by
          have hterm : ∀ y : Fin m, (p₀ y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ = ⟪(p₀ y : ℝ) • (Ay y).M, Zinv⟫_ℝ :=
            fun y => by rw [inner_smul_left]; simp
          simp_rw [hterm, ← sum_inner, hAy_avg]
      _ = ((1 - a ^ 2) ^ k)⁻¹ := by
          dsimp only [Zinv]
          rw [inner_smul_right, hρ₀k_tensor (cs i) (-a) (by rw [abs_neg]; exact ha.le), mul_one]
      _ ≤ R := hinv_R
  -- (4) Combine with `kl_clipped_bound` + `kl_small_tail_tangent_le` (`M_cut = R / η`):
  have hper_i : ∀ i : Fin M,
      klDiv p₀ (qi i) ≤
        (1 - probExpect p₀ (f i)) + 2 * probExpect p₀ (fun y => (f i y - 1) ^ 2) +
        4 * probExpect p₀ (fun y => (f i y - 1) ^ 2) * Real.log (R / η) + η := by
    intro i
    have hclip := kl_clipped_bound (hac i) (f i) (hf_bounds i)
    have htan := kl_small_tail_tangent_le p₀ (qi i) (hac i) (M_cut := R / η) (div_pos hR_pos hη_pos)
    have hMcut_ge1 : 1 ≤ R / η := by
      have : 1 ≤ R := by linarith [Real.add_one_le_exp (100 : ℝ)]
      rw [one_le_div hη_pos]; linarith
    have hlog_nn : 0 ≤ Real.log (R / η) := Real.log_nonneg hMcut_ge1
    have hplow : (∑ y : Fin m, if (p₀ y : ℝ) ≠ 0 ∧ (qi i y : ℝ) / (p₀ y : ℝ) < 1 / 2 then (p₀ y : ℝ) else 0) ≤
        4 * probExpect p₀ (fun y => (f i y - 1) ^ 2) := by
      unfold probExpect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · have hf_lt : f i y < 1 / 2 := lt_of_le_of_lt (hf_bounds i y h.1).2 h.2
        have hsq : (1 / 4 : ℝ) ≤ (f i y - 1) ^ 2 := by nlinarith only [hf_lt]
        nlinarith only [hsq, prob_nonneg p₀ y]
      · exact mul_nonneg (by norm_num) (mul_nonneg (prob_nonneg p₀ y) (sq_nonneg _))
    have htail2 : (R / η)⁻¹ * (∑ y : Fin m, if (p₀ y : ℝ) ≠ 0 then
        (p₀ y : ℝ) * (1 / ((qi i y : ℝ) / (p₀ y : ℝ))) else 0) ≤ η := by
      calc _ ≤ (R / η)⁻¹ * R := mul_le_mul_of_nonneg_left (hinv_mom i) (by positivity)
        _ = η := by field_simp [hR_pos.ne', hη_pos.ne']
    dsimp only at hclip htan
    linarith only [hclip, htan, htail2, mul_le_mul_of_nonneg_right hplow hlog_nn]
  have hlog_Rη : Real.log (R / η) = (7 / 5 : ℝ) * Real.log R := by
    rw [Real.log_div hR_pos.ne' hη_pos.ne', Real.log_rpow hR_pos]; ring
  have havg_lost : (M : ℝ)⁻¹ * ∑ i : Fin M, (1 - probExpect p₀ (f i)) ≤ η := by
    calc _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, η :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hlost i) (by positivity)
      _ = η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hM_posR.ne', one_mul]
  have havg_sq : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p₀ (fun y => (f i y - 1) ^ 2) ≤ 3 * η := by
    have hexpand : ∀ i : Fin M, probExpect p₀ (fun y => (f i y - 1) ^ 2) =
        (probExpect p₀ (fun y => (f i y) ^ 2) - 1) + 2 * (1 - probExpect p₀ (f i)) := by
      intro i
      unfold probExpect
      have h1 : ∑ y : Fin m, (p₀ y : ℝ) * (f i y - 1) ^ 2 =
          (∑ y : Fin m, (p₀ y : ℝ) * (f i y) ^ 2) - 2 * (∑ y : Fin m, (p₀ y : ℝ) * f i y) +
          ∑ y : Fin m, (p₀ y : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, p₀.normalized]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_add, mul_sub, ← mul_assoc (M : ℝ)⁻¹ (2 : ℝ), mul_comm (M : ℝ)⁻¹ 2, mul_assoc,
      inv_mul_cancel₀ hM_posR.ne']
    linarith
  calc
    (M : ℝ)⁻¹ * ∑ i : Fin M, klDiv p₀ (qi i)
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ((1 - probExpect p₀ (f i)) + 2 * probExpect p₀ (fun y => (f i y - 1) ^ 2) +
           4 * probExpect p₀ (fun y => (f i y - 1) ^ 2) * Real.log (R / η) + η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_i i) (by positivity)
    _ = ((M : ℝ)⁻¹ * ∑ i : Fin M, (1 - probExpect p₀ (f i))) +
        (2 + 4 * Real.log (R / η)) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p₀ (fun y => (f i y - 1) ^ 2)) + η := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_posR.ne']; ring
    _ ≤ η + (2 + 4 * ((7 / 5 : ℝ) * Real.log R)) * (3 * η) + η := by
        rw [hlog_Rη]
        have hpos_c : 0 ≤ 2 + 4 * ((7 / 5 : ℝ) * Real.log R) := by linarith only [hlogR_ge]
        linarith only [havg_lost, mul_le_mul_of_nonneg_left havg_sq hpos_c]
    _ ≤ 19 * η * Real.log R := by nlinarith only [hlogR_ge, hη_pos]

/-- Helper: for any `MState ρ` on `GaloisField 2 l` and `k : ℕ`,
    `symWeight k ρ = k! • HermitianMat.conj (symProj k).mat (ρ ⊗ᴹ^ k).M`. -/
lemma symWeight_eq_conj_symProj {l k : ℕ} (ρ : MState (GaloisField 2 l)) :
    symWeight k ρ = (Nat.factorial k : ℝ) • HermitianMat.conj (symProj k).mat (ρ ⊗ᴹ^ k).M := by
  ext1
  have hcomm : (symProj k).mat * (ρ ⊗ᴹ^ k).m = (ρ ⊗ᴹ^ k).m * (symProj k).mat :=
    symProj_comm_piProd k ρ.m
  rw [symWeight_mat, HermitianMat.mat_smul, HermitianMat.conj_apply_mat, (symProj k).H.eq]
  change (Nat.factorial k : ℂ) • ((symProj k).mat * (ρ ⊗ᴹ^ k).m) =
    (Nat.factorial k : ℝ) • ((symProj k).mat * (ρ ⊗ᴹ^ k).m * (symProj k).mat)
  rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, symProj_idem k]
  ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_natCast]

/-- Helper: `(symState k (MState.uniform)).M = (k! / (d^k * Z_k(ρ₀))) • symProj k`. -/
lemma symState_uniform_M_galois {l k : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    let ρ₀ := MState.uniform (d := GaloisField 2 l)
    (symState k ρ₀).M =
      ((Nat.factorial k : ℝ) / ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k ρ₀)) • symProj k := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  intro ρ₀
  ext1
  have h1 : (ρ₀ ⊗ᴹ^ k).m =
      (Complex.ofReal ((((2 ^ l : ℕ) : ℝ) ^ k)⁻¹)) •
        (1 : Matrix (Fin k → GaloisField 2 l) (Fin k → GaloisField 2 l) ℂ) := by
    ext x y
    have h := congrFun₂ (congrArg HermitianMat.mat (uniform_npow_M_galois (k := k) hl)) x y
    change (ρ₀ ⊗ᴹ^ k).M.mat x y = _
    rw [h, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
  simp only [symState, HermitianMat.mat_smul, symWeight_mat]
  rw [h1, Matrix.mul_smul, Matrix.mul_one]
  ext x y
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- Symmetric-subspace outcome state `A_y = (c₀ / p_y) • (Π_k E_y Π_k)` for `p_y = Tr(ω_k(I/d) E_y) > 0`,
    avoiding inversion of singular `ω_k(I/d)` (`app_batch.tex:210–222`). -/
private def symOutcomeState {l k : ℕ} (hl : 0 < l)
    (E : HermitianMat (Fin k → GaloisField 2 l) ℂ) (hE : 0 ≤ E)
    (hp : letI : Nonempty (GaloisField 2 l) := ⟨0⟩
          0 < (symState k (MState.uniform (d := GaloisField 2 l))).exp_val E) :
    MState (Fin k → GaloisField 2 l) where
  M :=
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    let ρ₀ := MState.uniform (d := GaloisField 2 l)
    let c₀ := (Nat.factorial k : ℝ) / ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k ρ₀)
    (c₀ / (symState k ρ₀).exp_val E) • E.conj (symProj k).mat
  nonneg := by
    have : Nonempty (GaloisField 2 l) := ⟨0⟩
    have hZ : 1 ≤ symPartition k (MState.uniform (d := GaloisField 2 l)) :=
      (sym_cycle_count_bound k _).1
    have hc₀ : 0 ≤ (Nat.factorial k : ℝ) /
        ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k (MState.uniform (d := GaloisField 2 l))) := by
      have : (0 : ℝ) < symPartition k (MState.uniform (d := GaloisField 2 l)) := by linarith
      positivity
    exact smul_nonneg (div_nonneg hc₀ hp.le) (HermitianMat.conj_nonneg _ hE)
  tr := by
    have : Nonempty (GaloisField 2 l) := ⟨0⟩
    let ρ₀ := MState.uniform (d := GaloisField 2 l)
    have hsym_mat : (symState k ρ₀).M =
        ((Nat.factorial k : ℝ) / ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k ρ₀)) • symProj k :=
      symState_uniform_M_galois hl
    have htr_conj : (E.conj (symProj k).mat).trace = ⟪symProj k, E⟫_ℝ := by
      rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
      simp only [HermitianMat.conj_apply_mat, (symProj k).H.eq]
      rw [Matrix.trace_mul_cycle, symProj_idem k]
    have hexp_eq : (symState k ρ₀).exp_val E =
        ((Nat.factorial k : ℝ) / ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k ρ₀)) * ⟪symProj k, E⟫_ℝ := by
      rw [MState.exp_val, hsym_mat, inner_smul_left]; simp
    rw [HermitianMat.trace_smul, htr_conj, div_mul_eq_mul_div, ← hexp_eq, div_self hp.ne']

/-- **Symmetric-Reference Single-Batch KL Divergence Bound (`app_batch.tex:210–225`):**
    Under the SAME deterministic list `cs` and general parameters `(l, k, M, R, a, T, η)`,
    replacing `(I/d)^{⊗ k}` and `ρ_{i,a}^{⊗ k}` by fresh symmetric batches `ω_k(I/d)` and
    `ω_k(ρ_{i,a})` yields average KL divergence at most `32 * η * Real.log R` for EVERY `k`-copy
    measurement `Λ`! -/
theorem sym_batch_kl_le {l k M : ℕ} (hl : 0 < l) (hM : 0 < M)
    {R a T : ℝ} (hR : Real.exp 100 ≤ R) (ha : |a| < 1) (hT : 0 < T)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (hgood :
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare hl a T (cs i)) ≤
        phaseMomentOp hl (k := k) a +
          (η / 8) • (1 + phaseMomentOp hl (k := k) (2 * a / (1 + a ^ 2))))
    (hcontr : ∑ s ∈ Finset.Icc 1 (2 * k),
      ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s ≤ R ^ (-(2 / 5 : ℝ)) / 32)
    (hk2 : (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) ≤ R ^ (-(2 / 5 : ℝ)) / 1000)
    (hgentle : 4 * T ^ 2 * Real.sqrt ((3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ))) ≤
      R ^ (-(2 / 5 : ℝ)) / 16)
    (hpow4 : (T ^ 3)⁻¹ * (1 + 6 * a ^ 2 + a ^ 4) ^ k ≤ R ^ (-(2 / 5 : ℝ)))
    (hinv_R : ((1 - a ^ 2) ^ k)⁻¹ ≤ R)
    {m : ℕ} (Λ : POVM (Fin m) (Fin k → GaloisField 2 l)) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    (M : ℝ)⁻¹ * ∑ i : Fin M,
      klDiv (Λ.measure (symState k (MState.uniform (d := GaloisField 2 l))))
            (Λ.measure (symState k (involutionAltState hl (cs i) a ha.le))) ≤
      32 * (R ^ (-(2 / 5 : ℝ))) * Real.log R := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  have hlogR_ge : 100 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos 100) hR; rwa [Real.log_exp] at h
  have hη_le1 : η ≤ 1 := by
    have h1 : 1 ≤ R := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let ω₀ := symState k ρ₀
  let p_sym : ProbDistribution (Fin m) := Λ.measure ω₀
  let ρi (i : Fin M) := involutionAltState hl (cs i) a ha.le
  let ωi (i : Fin M) := symState k (ρi i)
  let q_sym (i : Fin M) : ProbDistribution (Fin m) := Λ.measure (ωi i)
  let Zi (i : Fin M) := involutionTensor hl a (cs i)
  let Fi (i : Fin M) := cappedLikelihood hl a T (cs i)
  have hZ0_ge1 : 1 ≤ symPartition k ρ₀ := (sym_cycle_count_bound k ρ₀).1
  have hZ0_pos : 0 < symPartition k ρ₀ := by linarith
  have hZ0_le : symPartition k ρ₀ ≤ 1 + (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) := by
    have h1 := (sym_cycle_count_bound k ρ₀).2.1.trans (sym_cycle_count_bound k ρ₀).2.2
    have hnorm := uniform_opNorm_galois_le hl
    have hu_le : (k : ℝ) ^ 2 * ‖ρ₀.m‖ / 2 ≤ (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hnorm (sq_nonneg (k : ℝ))
      have heq : (k : ℝ) ^ 2 * ((2 ^ l : ℕ) : ℝ)⁻¹ / 2 = (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      linarith
    have hu1 : (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) ≤ 1 := by
      have : (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) = (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) := by ring
      linarith
    have h3 := exp_sub_one_le_two_mul (u := (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ))) (by positivity) hu1
    have : 2 * ((k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ))) = (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) := by ring
    linarith [Real.exp_le_exp.mpr hu_le]
  have hZalt_le2 : ∀ (c' : Fin (4 * k) → GaloisField 2 l) (b' : ℝ) (hb' : |b'| ≤ 1),
      symPartition k (involutionAltState hl c' b' hb') ≤ 2 := by
    intro c' b' hb'
    have h1 := (sym_cycle_count_bound k (involutionAltState hl c' b' hb')).2.1.trans
      (sym_cycle_count_bound k (involutionAltState hl c' b' hb')).2.2
    have hnorm := involutionAltState_opNorm_le hl c' b' hb'
    have hnorm2 : ‖(involutionAltState hl c' b' hb').m‖ ≤ 2 / ((2 ^ l : ℕ) : ℝ) :=
      hnorm.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hu : (k : ℝ) ^ 2 * ‖(involutionAltState hl c' b' hb').m‖ / 2 ≤
        (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnorm2 (sq_nonneg (k : ℝ))
      linarith [show (k : ℝ) ^ 2 * (2 / ((2 ^ l : ℕ) : ℝ)) / 2 = (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ) by ring]
    have h3 := exp_sub_one_le_two_mul (u := (k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) (by positivity) (by linarith)
    linarith [Real.exp_le_exp.mpr hu]
  have hZi_ge1 : ∀ i : Fin M, 1 ≤ symPartition k (ρi i) := fun i => (sym_cycle_count_bound k (ρi i)).1
  let ci (i : Fin M) : ℝ := symPartition k ρ₀ / symPartition k (ρi i)
  have hci_pos : ∀ i : Fin M, 0 < ci i := fun i => div_pos hZ0_pos (by linarith [hZi_ge1 i])
  have hci_le : ∀ i : Fin M, ci i ≤ 1 + η / 32 := fun i => by
    have h1 : ci i ≤ symPartition k ρ₀ := div_le_self hZ0_pos.le (hZi_ge1 i)
    linarith
  have hW_low : ∀ i : Fin M, ((1 - |a|) ^ k) • symWeight k ρ₀ ≤ symWeight k (ρi i) := fun i => by
    rw [symWeight_eq_conj_symProj ρ₀, symWeight_eq_conj_symProj (ρi i), smul_comm]
    refine smul_le_smul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := hermitian_conj_le (symProj k).mat
      (npow_smul_le (by linarith) (involutionAltState_ge_smul_uniform hl (cs i) a ha.le) k)
    rwa [hermitian_conj_smul] at h1
  have hW_high : ∀ i : Fin M, symWeight k (ρi i) ≤ ((1 + |a|) ^ k) • symWeight k ρ₀ := fun i => by
    rw [symWeight_eq_conj_symProj ρ₀, symWeight_eq_conj_symProj (ρi i), smul_comm]
    refine smul_le_smul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hle := npow_smul_le (by positivity : (0 : ℝ) ≤ (1 + |a|)⁻¹)
      (by
        have h1 := involutionAltState_le_smul_uniform hl (cs i) a ha.le
        have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + |a|))
        rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2) k
    have hle' := smul_le_smul_of_nonneg_left hle (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |a|) k)
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_smul] at hle'
    have h1 := hermitian_conj_le (symProj k).mat hle'
    rwa [hermitian_conj_smul] at h1
  have hac : ∀ i : Fin M, AbsCont p_sym (q_sym i) := fun i y hq0 => by
    have h := HermitianMat.inner_mono (Λ.nonneg y) (hW_low i)
    rw [inner_smul_right] at h
    have hp_eq : (p_sym y : ℝ) = (symPartition k ρ₀)⁻¹ * ⟪Λ.mats y, symWeight k ρ₀⟫_ℝ := by
      change ⟪Λ.mats y, ω₀.M⟫_ℝ = _; simp [ω₀, symState, inner_smul_right]
    have hq_eq : (q_sym i y : ℝ) = (symPartition k (ρi i))⁻¹ * ⟪Λ.mats y, symWeight k (ρi i)⟫_ℝ := by
      change ⟪Λ.mats y, (ωi i).M⟫_ℝ = _; simp [ωi, symState, inner_smul_right]
    have hZpos_i : 0 < symPartition k (ρi i) := by linarith [hZi_ge1 i]
    have hWq0 : ⟪Λ.mats y, symWeight k (ρi i)⟫_ℝ = 0 := by
      rw [hq_eq] at hq0
      exact (mul_eq_zero.mp hq0).resolve_left (inv_ne_zero hZpos_i.ne')
    rw [hWq0] at h
    have hW0_nn : 0 ≤ ⟪Λ.mats y, symWeight k ρ₀⟫_ℝ :=
      HermitianMat.inner_ge_zero (Λ.nonneg y) (symWeight_nonneg k ρ₀)
    have hW0_0 : ⟪Λ.mats y, symWeight k ρ₀⟫_ℝ = 0 :=
      le_antisymm (by nlinarith only [h, pow_pos (show 0 < 1 - |a| by linarith only [ha]) k]) hW0_nn
    rw [hp_eq, hW0_0, mul_zero]
  have hrev_ac : ∀ i : Fin M, ∀ y : Fin m, (p_sym y : ℝ) = 0 → (q_sym i y : ℝ) = 0 := fun i y hp0 => by
    have h := HermitianMat.inner_mono (Λ.nonneg y) (hW_high i)
    rw [inner_smul_right] at h
    have hp_eq : (p_sym y : ℝ) = (symPartition k ρ₀)⁻¹ * ⟪Λ.mats y, symWeight k ρ₀⟫_ℝ := by
      change ⟪Λ.mats y, ω₀.M⟫_ℝ = _; simp [ω₀, symState, inner_smul_right]
    have hq_eq : (q_sym i y : ℝ) = (symPartition k (ρi i))⁻¹ * ⟪Λ.mats y, symWeight k (ρi i)⟫_ℝ := by
      change ⟪Λ.mats y, (ωi i).M⟫_ℝ = _; simp [ωi, symState, inner_smul_right]
    have hW0_0 : ⟪Λ.mats y, symWeight k ρ₀⟫_ℝ = 0 := by
      rw [hp_eq] at hp0
      exact (mul_eq_zero.mp hp0).resolve_left (inv_ne_zero hZ0_pos.ne')
    rw [hW0_0, mul_zero] at h
    have hWq_nn : 0 ≤ ⟪Λ.mats y, symWeight k (ρi i)⟫_ℝ :=
      HermitianMat.inner_ge_zero (Λ.nonneg y) (symWeight_nonneg k (ρi i))
    have hWq_0 : ⟪Λ.mats y, symWeight k (ρi i)⟫_ℝ = 0 := le_antisymm h hWq_nn
    rw [hq_eq, hWq_0, mul_zero]
  let c₀ : ℝ := (Nat.factorial k : ℝ) / ((((2 ^ l : ℕ) : ℝ) ^ k) * symPartition k ρ₀)
  have hc₀_pos : 0 < c₀ := by positivity
  have hω₀_eq : ω₀.M = c₀ • symProj k := symState_uniform_M_galois hl
  let Ay (y : Fin m) : MState (Fin k → GaloisField 2 l) :=
    if h : 0 < ω₀.exp_val (Λ.mats y) then symOutcomeState hl (Λ.mats y) (Λ.nonneg y) h else ω₀
  have hp_exp : ∀ y : Fin m, (p_sym y : ℝ) = ω₀.exp_val (Λ.mats y) := fun y =>
    (real_inner_comm (Λ.mats y) ω₀.M).symm
  have hAy_avg : ∑ y : Fin m, (p_sym y : ℝ) • (Ay y).M = ω₀.M := by
    have hterm : ∀ y : Fin m, (p_sym y : ℝ) • (Ay y).M = c₀ • (Λ.mats y).conj (symProj k).mat := by
      intro y; dsimp only [Ay]
      split_ifs with h
      · dsimp only [symOutcomeState]
        rw [hp_exp y, smul_smul]
        congr 1
        exact mul_div_cancel₀ c₀ h.ne'
      · have hp0 : (p_sym y : ℝ) = 0 := by
          rw [hp_exp y]; exact le_antisymm (not_lt.mp h) (ω₀.exp_val_nonneg (Λ.nonneg y))
        rw [hp0, zero_smul]
        have hconj_nn : 0 ≤ (Λ.mats y).conj (symProj k).mat :=
          HermitianMat.conj_nonneg _ (Λ.nonneg y)
        have hconj_tr : ((Λ.mats y).conj (symProj k).mat).trace = 0 := by
          have htr1 : ((Λ.mats y).conj (symProj k).mat).trace = ⟪symProj k, Λ.mats y⟫_ℝ := by
            rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
            simp only [HermitianMat.conj_apply_mat, (symProj k).H.eq]
            rw [Matrix.trace_mul_cycle, symProj_idem k]
          rw [htr1]
          have h2 : c₀ * ⟪symProj k, Λ.mats y⟫_ℝ = 0 := by
            rw [← hp0, hp_exp y, MState.exp_val, hω₀_eq, inner_smul_left]; simp
          exact (mul_eq_zero.mp h2).resolve_left hc₀_pos.ne'
        have hconj_zero : (Λ.mats y).conj (symProj k).mat = 0 := by
          by_contra hne
          exact (HermitianMat.trace_pos (lt_of_le_of_ne hconj_nn (Ne.symm hne))).ne' hconj_tr
        rw [hconj_zero, smul_zero]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [hω₀_eq]
    congr 1
    ext1
    rw [HermitianMat.mat_finset_sum]
    have hsum : (∑ y : Fin m, ((Λ.mats y).conj (symProj k).mat).mat) =
        (symProj k).mat * (∑ y : Fin m, (Λ.mats y).mat) * (symProj k).mat := by
      simp only [HermitianMat.conj_apply_mat, (symProj k).H.eq, Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum, ← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one, Matrix.mul_one,
      symProj_idem k]
  -- Exact symmetric likelihood ratio identity `q_sym i y / p_sym y = ci i * ⟪Ay y, Zi i⟫`:
  have hlik_eq : ∀ (i : Fin M) (y : Fin m), (p_sym y : ℝ) ≠ 0 →
      (q_sym i y : ℝ) / (p_sym y : ℝ) = ci i * ⟪(Ay y).M, Zi i⟫_ℝ := by
    intro i y hp0
    have hpos : 0 < ω₀.exp_val (Λ.mats y) := by
      rw [← hp_exp y]; exact lt_of_le_of_ne (prob_nonneg p_sym y) (Ne.symm hp0)
    have hAy_y : Ay y = symOutcomeState hl (Λ.mats y) (Λ.nonneg y) hpos := dite_eq_left hpos
    rw [hAy_y]
    have hinner_eq : ⟪(symOutcomeState hl (Λ.mats y) (Λ.nonneg y) hpos).M, Zi i⟫_ℝ =
        (c₀ / (p_sym y : ℝ)) * (((2 ^ l : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ)) *
          ⟪symWeight k (ρi i), Λ.mats y⟫_ℝ := by
      dsimp only [symOutcomeState]
      rw [← hp_exp y, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial, mul_assoc]
      congr 1
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
        RCLike.re_to_complex]
      have hcomm : (symProj k).mat * (Zi i).mat = (Zi i).mat * (symProj k).mat :=
        symProj_comm_piProd k _
      have htr1 : (((Λ.mats y).conj (symProj k).mat).mat * (Zi i).mat).trace =
          ((symProj k).mat * (Zi i).mat * (Λ.mats y).mat).trace := by
        simp only [HermitianMat.conj_apply_mat, (symProj k).H.eq]
        calc
          ((symProj k).mat * (Λ.mats y).mat * (symProj k).mat * (Zi i).mat).trace
            = ((symProj k).mat * (Λ.mats y).mat * ((symProj k).mat * (Zi i).mat)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (((symProj k).mat * (Zi i).mat) * ((symProj k).mat * (Λ.mats y).mat)).trace :=
                Matrix.trace_mul_comm _ _
          _ = (((Zi i).mat * (symProj k).mat) * ((symProj k).mat * (Λ.mats y).mat)).trace := by
                rw [hcomm]
          _ = ((Zi i).mat * ((symProj k).mat * (symProj k).mat) * (Λ.mats y).mat).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((symProj k).mat * (Zi i).mat * (Λ.mats y).mat).trace := by
                rw [symProj_idem k, ← hcomm]
      rw [htr1]
      have hZ_to_W : (symProj k).mat * (Zi i).mat =
          (Complex.ofReal (((2 ^ l : ℕ) : ℝ) ^ k / (Nat.factorial k : ℝ))) • (symWeight k (ρi i)).mat := by
        have hsc := congrArg HermitianMat.mat (smul_involutionAltState_npow_eq_tensor hl (cs i) a ha.le)
        dsimp only [Zi]
        rw [← hsc, HermitianMat.mat_smul, symWeight_mat, Matrix.mul_smul, smul_smul]
        have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        ext u v
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hfac]; rfl
      rw [hZ_to_W, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hinner_eq]
    have hq_eq : (q_sym i y : ℝ) = (symPartition k (ρi i))⁻¹ * ⟪symWeight k (ρi i), Λ.mats y⟫_ℝ := by
      change ⟪Λ.mats y, (ωi i).M⟫_ℝ = _
      rw [real_inner_comm]; simp [ωi, symState, inner_smul_left]
    rw [hq_eq]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hZpos_i : 0 < symPartition k (ρi i) := by linarith [hZi_ge1 i]
    have hd_ne : ((2 ^ l : ℕ) : ℝ) ^ k ≠ 0 := by positivity
    dsimp only [ci, c₀]
    field_simp [hp0, hfac, hZ0_pos.ne', hZpos_i.ne', hd_ne]
  have hω₀_tensor_inner : ∀ (c' : Fin (4 * k) → GaloisField 2 l) (b' : ℝ) (hb' : |b'| ≤ 1),
      ⟪ω₀.M, involutionTensor hl b' c'⟫_ℝ =
        (symPartition k ρ₀)⁻¹ * symPartition k (involutionAltState hl c' b' hb') := by
    intro c' b' hb'
    rw [hω₀_eq, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [← smul_involutionAltState_npow_eq_tensor hl c' b' hb', inner_smul_right]
    have htr : ⟪symProj k, (involutionAltState hl c' b' hb' ⊗ᴹ^ k).M⟫_ℝ =
        (Nat.factorial k : ℝ)⁻¹ * symPartition k (involutionAltState hl c' b' hb') := by
      rw [symPartition, HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace,
        symWeight_mat, Matrix.trace_smul, RCLike.re_to_complex, RCLike.re_to_complex, smul_eq_mul,
        ← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      change ((symProj k).mat * (involutionAltState hl c' b' hb' ⊗ᴹ^ k).m).trace.re = _
      field_simp [hfac]
    rw [htr]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hd_ne : ((2 ^ l : ℕ) : ℝ) ^ k ≠ 0 := by positivity
    dsimp only [c₀]
    field_simp [hfac, hZ0_pos.ne', hd_ne]
  let f_sym (i : Fin M) (y : Fin m) : ℝ := ci i * ⟪(Ay y).M, Fi i⟫_ℝ
  have hf_bounds : ∀ (i : Fin M) (y : Fin m), (p_sym y : ℝ) ≠ 0 →
      0 ≤ f_sym i y ∧ f_sym i y ≤ (q_sym i y : ℝ) / (p_sym y : ℝ) := fun i y hp0 => by
    rw [hlik_eq i y hp0]
    exact ⟨mul_nonneg (hci_pos i).le
        (HermitianMat.inner_ge_zero (Ay y).nonneg (cappedLikelihood_nonneg hl ha.le hT.le (cs i))),
      mul_le_mul_of_nonneg_left
        (HermitianMat.inner_mono (Ay y).nonneg (cappedLikelihood_le_involutionTensor hl a T (cs i)))
        (hci_pos i).le⟩
  -- (1) Lost mass `1 - E[f_sym i] ≤ 2 * η`:
  have hlost : ∀ i : Fin M, 1 - probExpect p_sym (f_sym i) ≤ 2 * η := by
    intro i
    have hr_avg : probExpect p_sym (fun y => ci i * ⟪(Ay y).M, Zi i⟫_ℝ) = 1 := by
      unfold probExpect
      have hterm : ∀ y : Fin m, (p_sym y : ℝ) * (ci i * ⟪(Ay y).M, Zi i⟫_ℝ) = (q_sym i y : ℝ) := by
        intro y
        by_cases hp0 : (p_sym y : ℝ) = 0
        · rw [hp0, zero_mul, hrev_ac i y hp0]
        · rw [← hlik_eq i y hp0, mul_div_cancel₀ _ hp0]
      simp_rw [hterm]
      exact (q_sym i).normalized
    have hdiff : 1 - probExpect p_sym (f_sym i) = ci i * ⟪ω₀.M, Zi i - Fi i⟫_ℝ := by
      rw [← hr_avg, ← probExpect_sub]
      unfold probExpect
      have hterm : ∀ y : Fin m, (p_sym y : ℝ) * (ci i * ⟪(Ay y).M, Zi i⟫_ℝ - f_sym i y) =
          ci i * ⟪(p_sym y : ℝ) • (Ay y).M, Zi i - Fi i⟫_ℝ := fun y => by
        rw [inner_smul_left, inner_sub_right]; simp [f_sym]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← sum_inner, hAy_avg]
    rw [hdiff]
    have hcap := cfc_sub_capped_le (involutionTensor_nonneg hl ha.le (cs i)) hT
    have hle1 : ⟪ω₀.M, Zi i - Fi i⟫_ℝ ≤ (T ^ 3)⁻¹ * ⟪ω₀.M, (Zi i).cfc (fun x => x ^ 4)⟫_ℝ := by
      have := HermitianMat.inner_mono ω₀.nonneg hcap
      rwa [inner_smul_right] at this
    have htr4 : ci i * ⟪ω₀.M, (Zi i).cfc (fun x => x ^ 4)⟫_ℝ ≤
        2 * (1 + 6 * a ^ 2 + a ^ 4) ^ k := by
      rw [involutionTensor_pow4 hl a (cs i), inner_smul_right,
        hω₀_tensor_inner (cs i) _ (abs_pow4_coeff_le_one a)]
      have hZ4 := hZalt_le2 (cs i) _ (abs_pow4_coeff_le_one a)
      have hcancel : ci i * ((1 + 6 * a ^ 2 + a ^ 4) ^ k *
          ((symPartition k ρ₀)⁻¹ * symPartition k (involutionAltState hl (cs i) _ (abs_pow4_coeff_le_one a)))) =
          (symPartition k (ρi i))⁻¹ * symPartition k (involutionAltState hl (cs i) _ (abs_pow4_coeff_le_one a)) *
            (1 + 6 * a ^ 2 + a ^ 4) ^ k := by
        dsimp only [ci]; field_simp [hZ0_pos.ne', (show symPartition k (ρi i) ≠ 0 by linarith [hZi_ge1 i])]
      rw [hcancel]
      have hinv1 : (symPartition k (ρi i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hZi_ge1 i)
      have hnnZ4 : 0 ≤ symPartition k (involutionAltState hl (cs i) _ (abs_pow4_coeff_le_one a)) := by
        linarith only [(sym_cycle_count_bound k (involutionAltState hl (cs i) _ (abs_pow4_coeff_le_one a))).1]
      have hcoeff : (symPartition k (ρi i))⁻¹ *
          symPartition k (involutionAltState hl (cs i) _ (abs_pow4_coeff_le_one a)) ≤ 2 := by
        nlinarith only [hinv1, hZ4, hnnZ4]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hle1 (hci_pos i).le
    calc
      ci i * ⟪ω₀.M, Zi i - Fi i⟫_ℝ
        ≤ (T ^ 3)⁻¹ * (ci i * ⟪ω₀.M, (Zi i).cfc (fun x => x ^ 4)⟫_ℝ) := by linarith
      _ ≤ (T ^ 3)⁻¹ * (2 * (1 + 6 * a ^ 2 + a ^ 4) ^ k) :=
          mul_le_mul_of_nonneg_left htr4 (by positivity)
      _ = 2 * ((T ^ 3)⁻¹ * (1 + 6 * a ^ 2 + a ^ 4) ^ k) := by ring
      _ ≤ 2 * η := by linarith
  -- (2) Average second moment `E_{i, y}[f_sym^2] ≤ 1 + η`:
  have hsec : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => (f_sym i y) ^ 2) ≤ 1 + η := by
    have hci_sq : ∀ i : Fin M, (ci i) ^ 2 ≤ (1 + η / 32) ^ 2 := fun i =>
      pow_le_pow_left₀ (hci_pos i).le (hci_le i) 2
    have hle_drop : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => (f_sym i y) ^ 2) ≤
        (1 + η / 32) ^ 2 * probExpect p_sym (fun y => (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(Ay y).M, Fi i⟫_ℝ ^ 2) := by
      have hswap : probExpect p_sym (fun y => (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(Ay y).M, Fi i⟫_ℝ ^ 2) =
          (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => ⟪(Ay y).M, Fi i⟫_ℝ ^ 2) := by
        simp only [probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hswap, ← mul_assoc, mul_comm ((1 + η / 32) ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← probExpect_smul]
      refine probExpect_mono p_sym fun y => ?_
      dsimp only [f_sym]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hci_sq i) (sq_nonneg _)
    have h2m := preconditioned_batch_second_moment hl hM ha.le hT.le hη_pos.le cs
      hgood p_sym Ay ω₀ hAy_avg
    have hdisc : 4 * T ^ 2 * Real.sqrt ⟪ω₀.M, 1 - distinctProj l k⟫_ℝ ≤ η / 16 := by
      have h1 : ⟪ω₀.M, 1 - distinctProj l k⟫_ℝ ≤ (3 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) := by
        have h2 := symUniform_discarded_mass_le (k := k) hl
        dsimp only at h2
        have h3 : (k : ℝ) ^ 2 / (2 * ((2 ^ l : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / ((2 ^ l : ℕ) : ℝ)) := by ring
        linarith
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by positivity)).trans hgentle
    have h2m_num : probExpect p_sym (fun y => (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪(Ay y).M, Fi i⟫_ℝ ^ 2) ≤
        1 + (1 / 2 : ℝ) * η := by
      have hprod : (1 + η / 4) * (1 + ∑ s ∈ Finset.Icc 1 (2 * k),
          ((4 * (k : ℝ)) / Real.sqrt ((2 ^ l : ℕ) : ℝ)) ^ s) ≤ 1 + (3 / 8 : ℝ) * η := by
        nlinarith only [hcontr, hη_pos, hη_le1]
      dsimp only [Fi]
      linarith only [h2m, hdisc, hprod, hη_pos]
    calc
      _ ≤ (1 + η / 32) ^ 2 * (1 + (1 / 2 : ℝ) * η) :=
        hle_drop.trans (mul_le_mul_of_nonneg_left h2m_num (by positivity))
      _ ≤ 1 + η := by
        have hsq : (1 + η / 32) ^ 2 ≤ 1 + η / 8 := by nlinarith only [hη_pos, hη_le1]
        nlinarith only [hsq, hη_pos, hη_le1]
  -- (3) Inverse moment `E_y[1 / r_sym i] ≤ 4 * R`:
  have hinv_mom : ∀ i : Fin M,
      (∑ y : Fin m, if (p_sym y : ℝ) ≠ 0 then (p_sym y : ℝ) * (1 / ((q_sym i y : ℝ) / (p_sym y : ℝ))) else 0) ≤
        4 * R := by
    intro i
    let Zinv : HermitianMat (Fin k → GaloisField 2 l) ℂ :=
      (((1 - a ^ 2) ^ k : ℝ)⁻¹) • involutionTensor hl (-a) (cs i)
    have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith only [ha, sq_abs a, abs_nonneg a]
    have hZinv_nn : 0 ≤ Zinv :=
      smul_nonneg (by positivity) (involutionTensor_nonneg hl (by rw [abs_neg]; exact ha.le) (cs i))
    have hmul1 : (Zi i).mat * Zinv.mat = 1 := involutionTensor_mul_inv hl ha (cs i)
    have hpt : ∀ y : Fin m,
        (if (p_sym y : ℝ) ≠ 0 then (p_sym y : ℝ) * (1 / ((q_sym i y : ℝ) / (p_sym y : ℝ))) else 0) ≤
        (ci i)⁻¹ * ((p_sym y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ) := by
      intro y
      by_cases hp0 : (p_sym y : ℝ) = 0
      · simp [hp0]
      · rw [ite_eq_left hp0, hlik_eq i y hp0, one_div, mul_inv]
        have hpos_z : 0 < ⟪(Ay y).M, Zi i⟫_ℝ := by
          have hpp : 0 < (p_sym y : ℝ) := lt_of_le_of_ne (prob_nonneg p_sym y) (Ne.symm hp0)
          have hqp : 0 < (q_sym i y : ℝ) :=
            lt_of_le_of_ne (prob_nonneg (q_sym i) y) (Ne.symm fun h0 => hp0 (hac i y h0))
          have hrp : 0 < ci i * ⟪(Ay y).M, Zi i⟫_ℝ := by
            rw [← hlik_eq i y hp0]; exact div_pos hqp hpp
          exact pos_of_mul_pos_right hrp (hci_pos i).le
        have hj : (⟪(Ay y).M, Zi i⟫_ℝ)⁻¹ ≤ ⟪(Ay y).M, Zinv⟫_ℝ := by
          rw [inv_le_iff_one_le_mul₀' hpos_z]
          exact operator_jensen_inv (Ay y) (involutionTensor_nonneg hl ha.le (cs i)) hZinv_nn hmul1
        have hmul := mul_le_mul_of_nonneg_left hj
          (mul_nonneg (prob_nonneg p_sym y) (inv_nonneg.mpr (hci_pos i).le))
        linarith
    calc
      (∑ y : Fin m, if (p_sym y : ℝ) ≠ 0 then (p_sym y : ℝ) * (1 / ((q_sym i y : ℝ) / (p_sym y : ℝ))) else 0)
        ≤ ∑ y : Fin m, (ci i)⁻¹ * ((p_sym y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = (ci i)⁻¹ * ⟪ω₀.M, Zinv⟫_ℝ := by
          rw [← Finset.mul_sum]
          congr 1
          have hterm : ∀ y : Fin m, (p_sym y : ℝ) * ⟪(Ay y).M, Zinv⟫_ℝ = ⟪(p_sym y : ℝ) • (Ay y).M, Zinv⟫_ℝ :=
            fun y => by rw [inner_smul_left]; simp
          simp_rw [hterm, ← sum_inner, hAy_avg]
      _ = ((1 - a ^ 2) ^ k)⁻¹ * (symPartition k (ρi i) * (symPartition k ρ₀)⁻¹ *
            ((symPartition k ρ₀)⁻¹ * symPartition k (involutionAltState hl (cs i) (-a) (by rw [abs_neg]; exact ha.le)))) := by
          dsimp only [Zinv, ci]
          rw [inner_smul_right, hω₀_tensor_inner (cs i) (-a) (by rw [abs_neg]; exact ha.le), inv_div,
            div_eq_mul_inv]
          ring
      _ ≤ R * 4 := by
          have hZ_i := hZalt_le2 (cs i) a ha.le
          have hZ_neg := hZalt_le2 (cs i) (-a) (by rw [abs_neg]; exact ha.le)
          have hZ0_inv1 : (symPartition k ρ₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ0_ge1
          have hZ_i_nn : 0 ≤ symPartition k (ρi i) := by linarith [hZi_ge1 i]
          have hZ_neg_nn : 0 ≤ symPartition k (involutionAltState hl (cs i) (-a) (by rw [abs_neg]; exact ha.le)) := by
            linarith only [(sym_cycle_count_bound k (involutionAltState hl (cs i) (-a) (by rw [abs_neg]; exact ha.le))).1]
          have hfac4 : symPartition k (ρi i) * (symPartition k ρ₀)⁻¹ *
              ((symPartition k ρ₀)⁻¹ * symPartition k (involutionAltState hl (cs i) (-a) (by rw [abs_neg]; exact ha.le))) ≤ 4 := by
            have h1 : symPartition k (ρi i) * (symPartition k ρ₀)⁻¹ ≤ 2 := by
              nlinarith only [hZ_i, hZ0_inv1, hZ_i_nn, inv_nonneg.mpr hZ0_pos.le]
            have h2 : (symPartition k ρ₀)⁻¹ *
                symPartition k (involutionAltState hl (cs i) (-a) (by rw [abs_neg]; exact ha.le)) ≤ 2 := by
              nlinarith only [hZ_neg, hZ0_inv1, hZ_neg_nn, inv_nonneg.mpr hZ0_pos.le]
            nlinarith only [h1, h2, mul_nonneg hZ_i_nn (inv_nonneg.mpr hZ0_pos.le),
              mul_nonneg (inv_nonneg.mpr hZ0_pos.le) hZ_neg_nn]
          exact mul_le_mul hinv_R hfac4 (by positivity) hR_pos.le
      _ = 4 * R := by ring
  -- (4) Combine with `kl_clipped_bound` + `kl_small_tail_tangent_le` (`M_cut = 4 * R / η`):
  have hper_i : ∀ i : Fin M,
      klDiv p_sym (q_sym i) ≤
        (1 - probExpect p_sym (f_sym i)) + 2 * probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) +
        4 * probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) * Real.log (4 * R / η) + η := by
    intro i
    have hclip := kl_clipped_bound (hac i) (f_sym i) (hf_bounds i)
    have htan := kl_small_tail_tangent_le p_sym (q_sym i) (hac i) (M_cut := 4 * R / η)
      (div_pos (by linarith) hη_pos)
    have hMcut_ge1 : 1 ≤ 4 * R / η := by
      have : 1 ≤ R := by linarith [Real.add_one_le_exp (100 : ℝ)]
      rw [one_le_div hη_pos]; linarith
    have hlog_nn : 0 ≤ Real.log (4 * R / η) := Real.log_nonneg hMcut_ge1
    have hplow : (∑ y : Fin m, if (p_sym y : ℝ) ≠ 0 ∧ (q_sym i y : ℝ) / (p_sym y : ℝ) < 1 / 2 then (p_sym y : ℝ) else 0) ≤
        4 * probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) := by
      unfold probExpect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · have hf_lt : f_sym i y < 1 / 2 := lt_of_le_of_lt (hf_bounds i y h.1).2 h.2
        have hsq : (1 / 4 : ℝ) ≤ (f_sym i y - 1) ^ 2 := by nlinarith only [hf_lt]
        nlinarith only [hsq, prob_nonneg p_sym y]
      · exact mul_nonneg (by norm_num) (mul_nonneg (prob_nonneg p_sym y) (sq_nonneg _))
    have htail2 : (4 * R / η)⁻¹ * (∑ y : Fin m, if (p_sym y : ℝ) ≠ 0 then
        (p_sym y : ℝ) * (1 / ((q_sym i y : ℝ) / (p_sym y : ℝ))) else 0) ≤ η := by
      calc _ ≤ (4 * R / η)⁻¹ * (4 * R) := mul_le_mul_of_nonneg_left (hinv_mom i) (by positivity)
        _ = η := by field_simp [hR_pos.ne', hη_pos.ne']
    dsimp only at hclip htan
    linarith only [hclip, htan, htail2, mul_le_mul_of_nonneg_right hplow hlog_nn]
  have hlog_4Rη : Real.log (4 * R / η) ≤ (3 / 2 : ℝ) * Real.log R := by
    rw [Real.log_div (by positivity) hη_pos.ne', Real.log_mul (by norm_num) hR_pos.ne',
      Real.log_rpow hR_pos]
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [log_two_lt_one]
    linarith
  have havg_lost : (M : ℝ)⁻¹ * ∑ i : Fin M, (1 - probExpect p_sym (f_sym i)) ≤ 2 * η := by
    calc _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, (2 * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hlost i) (by positivity)
      _ = 2 * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hM_posR.ne', one_mul]
  have havg_sq : (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) ≤ 5 * η := by
    have hexpand : ∀ i : Fin M, probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) =
        (probExpect p_sym (fun y => (f_sym i y) ^ 2) - 1) + 2 * (1 - probExpect p_sym (f_sym i)) := by
      intro i
      unfold probExpect
      have h1 : ∑ y : Fin m, (p_sym y : ℝ) * (f_sym i y - 1) ^ 2 =
          (∑ y : Fin m, (p_sym y : ℝ) * (f_sym i y) ^ 2) - 2 * (∑ y : Fin m, (p_sym y : ℝ) * f_sym i y) +
          ∑ y : Fin m, (p_sym y : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, p_sym.normalized]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_add, mul_sub, ← mul_assoc (M : ℝ)⁻¹ (2 : ℝ), mul_comm (M : ℝ)⁻¹ 2, mul_assoc,
      inv_mul_cancel₀ hM_posR.ne']
    linarith
  have havg_sq_nn : 0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => probExpect_nonneg _ fun _ => sq_nonneg _)
  calc
    (M : ℝ)⁻¹ * ∑ i : Fin M, klDiv p_sym (q_sym i)
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ((1 - probExpect p_sym (f_sym i)) + 2 * probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) +
           4 * probExpect p_sym (fun y => (f_sym i y - 1) ^ 2) * Real.log (4 * R / η) + η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_i i) (by positivity)
    _ = ((M : ℝ)⁻¹ * ∑ i : Fin M, (1 - probExpect p_sym (f_sym i))) +
        (2 + 4 * Real.log (4 * R / η)) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, probExpect p_sym (fun y => (f_sym i y - 1) ^ 2)) + η := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_posR.ne']; ring
    _ ≤ 2 * η + (2 + 4 * ((3 / 2 : ℝ) * Real.log R)) * (5 * η) + η := by
        have h1 : 2 + 4 * Real.log (4 * R / η) ≤ 2 + 4 * ((3 / 2 : ℝ) * Real.log R) := by
          linarith only [hlog_4Rη]
        have h2 : 0 ≤ 2 + 4 * ((3 / 2 : ℝ) * Real.log R) := by linarith only [hlogR_ge]
        linarith only [havg_lost, mul_le_mul h1 havg_sq havg_sq_nn h2]
    _ ≤ 32 * η * Real.log R := by nlinarith only [hlogR_ge, hη_pos]

end BatchKLBounds

end WUP.LowerBounds
