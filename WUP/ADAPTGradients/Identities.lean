import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import WUP.Foundations
import WUP.LowerBounds.Core

/-!
# ADAPT-VQE Gradient Identities & Fermionic Dual-Rail Swap Cancellation
(`WUP.ADAPTGradients.Identities`)

Sections 0–2 of the ADAPT-VQE gradient core formalization (`app_gradients.tex`, `app_interior.tex`),
imported and re-exported by `WUP.ADAPTGradients.Core`:

1. **Gradient commutator & reversed-shift identities (`app_gradients.tex`):**
   - `grad_swap_identity` (`eq:grad-swap`) and `abbas_commutator_identity` (`eq:abbas`)
   - `direct_block_encoding_commutator` (direct zero-block encoding of `(i/2)[D, H]`)
   - `direct_reverse_shift_identity` (`eq:direct-reverse`, `eq:gradient-flag`)
   - `grad_tied_rule` (`eq:grad-tied`) and `single_sweep_suffix_compile` (`Ξ` single-sweep suffix circuit)
2. **Interior excitation-circuit reduction & fermionic swap sign cancellation (`app_interior.tex`):**
   - `reverse_batch_preserving_reduction` (`U(θ) = ∏ C_j† e^{-i θ_j Y_0 / 2} C_j`, `H = X_0`)
   - `dual_rail_excitation_gates` (`S_r = -i Y_r`, `D_{rs} = -(i/2)(Y_r X_s + X_r Y_s)`)
   - `cross_pair_swap_sign_cancellation` (`L_{AB}|x, mid, y⟩ = |1 - y, mid, 1 - x⟩` for any `k`
     intervening dual-rail pairs) and `dual_rail_swap_transfer`
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.LowerBounds
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 0: Shared Quantum, Unitary Conjugation & Exponential Helpers -/

section Helpers

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Conjugation of a Hermitian matrix by a matrix `U`: `U A U†`. -/
def unitaryConjHerm (U : Matrix d d ℂ) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨U * A.mat * Uᴴ, by
    change (U * A.mat * Uᴴ)ᴴ = U * A.mat * Uᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩

omit [DecidableEq d] in
@[simp]
lemma unitaryConjHerm_mat (U : Matrix d d ℂ) (A : HermitianMat d ℂ) :
    (unitaryConjHerm U A).mat = U * A.mat * Uᴴ := rfl

/-- Conjugation of a mixed state by a unitary matrix: `U ρ U†`. -/
def unitaryConjState (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (ρ : MState d) : MState d where
  M := unitaryConjHerm U ρ.M
  nonneg := by
    rw [HermitianMat.zero_le_iff, unitaryConjHerm_mat, MState.mat_M]
    exact ρ.psd.mul_mul_conjTranspose_same U
  tr := by
    have hUU : Uᴴ * U = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp hU
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [HermitianMat.trace_eq_re_trace, unitaryConjHerm_mat, MState.mat_M,
      Matrix.trace_mul_comm (U * ρ.m) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    simp

@[simp]
lemma unitaryConjState_m (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    (unitaryConjState U hU ρ).m = U * ρ.m * Uᴴ := rfl

lemma unitaryConjState_exp_val (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (ρ : MState d) (A : HermitianMat d ℂ) :
    (unitaryConjState U hU ρ).exp_val A = ρ.exp_val (unitaryConjHerm Uᴴ A) := by
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [RCLike.re_to_complex, MState.mat_M, unitaryConjState_m, unitaryConjHerm_mat,
    Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
  simp [Matrix.mul_assoc]

/-- Finite convex mixture `∑ i, p i • ρ i` of mixed states weighted by a `ProbDistribution`. -/
def mixMState {ι : Type*} [Fintype ι] (p : ProbDistribution ι) (ρ : ι → MState d) : MState d where
  M := ∑ i : ι, (p i : ℝ) • (ρ i).M
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
    refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
    rw [HermitianMat.mat_smul, MState.mat_M]
    exact (ρ i).psd.smul (prob_nonneg p i)
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum,
      RCLike.re_to_complex, Complex.re_sum]
    have hterm : ∀ i : ι, (((p i : ℝ) • (ρ i).M).mat.trace).re = (p i : ℝ) := by
      intro i
      rw [HermitianMat.mat_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr : ((ρ i).M.mat.trace).re = 1 := by
        simp
      rw [htr, mul_one]
    simp_rw [hterm]
    exact_mod_cast p.normalized

@[simp]
lemma mixMState_m {ι : Type*} [Fintype ι] (p : ProbDistribution ι) (ρ : ι → MState d) :
    (mixMState p ρ).m = ∑ i : ι, ((p i : ℝ) : ℂ) • (ρ i).m := by
  change (∑ i : ι, (p i : ℝ) • (ρ i).M).mat = _
  rw [HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x y
  simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rfl

lemma mixMState_exp_val {ι : Type*} [Fintype ι] (p : ProbDistribution ι) (ρ : ι → MState d)
    (A : HermitianMat d ℂ) :
    (mixMState p ρ).exp_val A = ∑ i : ι, (p i : ℝ) * (ρ i).exp_val A := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
    mixMState_m, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]

omit [DecidableEq d] in
/-- The trace of a product of two Hermitian matrices is real (`Im(Tr(AB)) = 0`). -/
lemma trace_mul_hermitian_im_zero (A B : HermitianMat d ℂ) :
    ((A.mat * B.mat).trace).im = 0 := by
  have hconj : star (A.mat * B.mat).trace = (A.mat * B.mat).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H, B.H, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

omit [DecidableEq d] in
lemma trace_mul_hermitian_eq_ofReal_re (A B : HermitianMat d ℂ) :
    (A.mat * B.mat).trace = (((A.mat * B.mat).trace).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_mul_hermitian_im_zero A B]

lemma prod_exp_val_kronecker {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A₁ : HermitianMat d₁ ℂ) (A₂ : HermitianMat d₂ ℂ) :
    (ρ₁ ⊗ᴹ ρ₂).exp_val (A₁.kronecker A₂) = ρ₁.exp_val A₁ * ρ₂.exp_val A₂ := by
  rw [MState.exp_val, MState.exp_val, MState.exp_val,
    HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [RCLike.re_to_complex, MState.mat_M]
  change ((ρ₁.m ⊗ₖ ρ₂.m) * (A₁.mat ⊗ₖ A₂.mat)).trace.re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← MState.mat_M ρ₁, ← MState.mat_M ρ₂,
    trace_mul_hermitian_eq_ofReal_re ρ₁.M A₁, trace_mul_hermitian_eq_ofReal_re ρ₂.M A₂]
  simp

/-- Closed-form Euler formula for `unitaryEvol P t = exp(-i t P)` whenever `P` is a Hermitian
    involution (`P^2 = I`): `exp(-i t P) = cos(t) I - i sin(t) P`. -/
theorem unitaryEvol_involutory (P : HermitianMat d ℂ) (hsq : P.mat * P.mat = 1) (t : ℝ) :
    unitaryEvol P t = (Real.cos t : ℂ) • (1 : Matrix d d ℂ) -
      (Complex.I * (Real.sin t : ℂ)) • P.mat := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let G : ℝ → Matrix d d ℂ := fun s =>
    (Real.cos s : ℂ) • (1 : Matrix d d ℂ) - (Complex.I * (Real.sin s : ℂ)) • P.mat
  let F : ℝ → Matrix d d ℂ := fun s => (unitaryEvol P s)ᴴ * G s
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (((-Complex.I) • P.mat) * G s) s := by
    intro s
    have hcos : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) ((-Real.sin s : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
    have hsin : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) ((Real.cos s : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
    have h1 : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ) • (1 : Matrix d d ℂ))
        (((-Real.sin s : ℝ) : ℂ) • (1 : Matrix d d ℂ)) s :=
      hcos.smul_const (1 : Matrix d d ℂ)
    have h2 : HasDerivAt (fun u : ℝ => (Complex.I * (Real.sin u : ℂ)) • P.mat)
        ((Complex.I * ((Real.cos s : ℝ) : ℂ)) • P.mat) s :=
      (hsin.const_mul Complex.I).smul_const P.mat
    refine (h1.sub h2).congr_deriv ?_
    have hmul : ((-Complex.I) • P.mat) * G s =
        ((-Real.sin s : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
        (Complex.I * ((Real.cos s : ℝ) : ℂ)) • P.mat := by
      dsimp only [G]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_one, hsq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.ofReal_neg, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    exact hmul.symm
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose P s
    have h2 := hG_deriv s
    refine (h1.mul h2).congr_deriv ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  have hF_const : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 1 := by simp [F, G]
  rw [hF0] at hF_const
  have hmul : unitaryEvol P t * F t = G t := by
    dsimp only [F]
    rw [← Matrix.mul_assoc]
    have hu : unitaryEvol P t * (unitaryEvol P t)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary P t)
    rw [hu, Matrix.one_mul]
  rw [hF_const, Matrix.mul_one] at hmul
  exact hmul

/-- Euler formula for a multi-qubit Pauli rotation `exp(-i t P) = cos(t) I - i sin(t) P`. -/
theorem unitaryEvol_pauli {n : ℕ} (P : PauliString n) (t : ℝ) :
    unitaryEvol (pauliHerm P) t =
      (Real.cos t : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) -
        (Complex.I * (Real.sin t : ℂ)) • pauliMat P :=
  unitaryEvol_involutory (pauliHerm P) (pauliMat_sq_one P) t

/-- Differentiating `s ↦ Re(Tr(A * f s))` for any matrix-valued differentiable curve `f`. -/
lemma hasDerivAt_trace_mul_re (A : Matrix d d ℂ) {f : ℝ → Matrix d d ℂ} {f' : Matrix d d ℂ}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => ((A * f s).trace).re) ((A * f').trace).re t := by
  let L : Matrix d d ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => ((A * M).trace).re
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h : A * (c • M) = (c : ℂ) • (A * M) := by
          ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm]
        rw [h, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Differentiating `s ↦ (U(s) ρ U(s)†).exp_val H` from `HasDerivAt U U' t`. -/
lemma hasDerivAt_conj_exp_val {U : ℝ → Matrix d d ℂ} {U' : Matrix d d ℂ} {t : ℝ}
    (hU_mem : ∀ s, U s ∈ Matrix.unitaryGroup d ℂ)
    (hU : HasDerivAt U U' t) (ρ : MState d) (H : HermitianMat d ℂ) :
    HasDerivAt (fun s : ℝ => (unitaryConjState (U s) (hU_mem s) ρ).exp_val H)
      ((H.mat * (U' * ρ.m * (U t)ᴴ + U t * ρ.m * U'ᴴ)).trace).re t := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let adjMap : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ :=
    { toFun := fun M => Mᴴ
      map_add' := fun M N => Matrix.conjTranspose_add M N
      map_smul' := fun c M => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  have hUdag : HasDerivAt (fun s => (U s)ᴴ) U'ᴴ t :=
    adjMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hU
  have hprod : HasDerivAt (fun s => U s * ρ.m * (U s)ᴴ)
      (U' * ρ.m * (U t)ᴴ + U t * ρ.m * U'ᴴ) t := by
    have h1 := (hU.mul_const ρ.m).mul hUdag
    exact h1.congr_deriv (by simp [Matrix.mul_assoc])
  have htr := hasDerivAt_trace_mul_re H.mat hprod
  refine htr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change (unitaryConjState (U s) (hU_mem s) ρ).exp_val H = _
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
    unitaryConjState_m, Matrix.trace_mul_comm]

/-- Product of a list of unitaries is unitary. -/
lemma list_prod_mem_unitary (L : List (Matrix d d ℂ))
    (hL : ∀ U ∈ L, U ∈ Matrix.unitaryGroup d ℂ) :
    L.prod ∈ Matrix.unitaryGroup d ℂ := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons U Us ih =>
    rw [List.prod_cons]
    exact Submonoid.mul_mem _ (hL U List.mem_cons_self)
      (ih fun V hV => hL V (List.mem_cons_of_mem U hV))

/-- Derivative of a finite list product `t ↦ (L.map (fun f => f t)).prod`. -/
lemma hasDerivAt_list_prod :
    ∀ (L : List (ℝ → Matrix d d ℂ)) (L' : List (Matrix d d ℂ)) (t : ℝ)
      (hlen : L.length = L'.length),
      (∀ i (hi : i < L.length), HasDerivAt L[i] (L'[i]'(hlen ▸ hi)) t) →
      HasDerivAt (fun s : ℝ => (L.map fun f => f s).prod)
        (∑ i : Fin L.length,
          ((L.take i.val).map fun f => f t).prod *
            (L'[i.val]'(hlen ▸ i.isLt)) *
          ((L.drop (i.val + 1)).map fun f => f t).prod) t
  | [], [], t, _, _ => by
      simpa using (hasDerivAt_const (x := t) (1 : Matrix d d ℂ))
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | f :: fs, d0 :: ds, t, hlen, hderiv => by
      let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
      have hlen' : fs.length = ds.length := by simpa using hlen
      have hf0 : HasDerivAt f d0 t := hderiv 0 (by simp)
      have hfs : HasDerivAt (fun s => (fs.map fun g => g s).prod)
          (∑ j : Fin fs.length,
            ((fs.take j.val).map fun g => g t).prod *
              (ds[j.val]'(hlen' ▸ j.isLt)) *
            ((fs.drop (j.val + 1)).map fun g => g t).prod) t :=
        hasDerivAt_list_prod fs ds t hlen' (fun i hi =>
          hderiv (i + 1) (by simp; omega))
      have hmul : HasDerivAt (fun s => f s * (fs.map fun g => g s).prod) _ t :=
        hf0.mul hfs
      refine hmul.congr_deriv ?_
      let e : Fin (f :: fs).length ≃ Fin (fs.length + 1) := finCongr List.length_cons
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, List.take_zero,
        List.map_nil, List.prod_nil, Matrix.one_mul, List.getElem_cons_zero, List.drop_succ_cons,
        List.drop_zero, Fin.val_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
        List.getElem_cons_succ, Finset.mul_sum, Matrix.mul_assoc]

/-- Block-diagonal matrix on `ι × d` placing `M l` in the `(l, l)` diagonal block. -/
def blkDiagMat {ι : Type*} [DecidableEq ι] (M : ι → Matrix d d ℂ) :
    Matrix (ι × d) (ι × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0

omit [Fintype d] in
lemma blkDiagMat_one {ι : Type*} [DecidableEq ι] :
    blkDiagMat (d := d) (fun _ : ι => (1 : Matrix d d ℂ)) = 1 := by
  ext ⟨l₁, x⟩ ⟨l₂, y⟩
  by_cases h : l₁ = l₂ <;> simp [blkDiagMat, h, Matrix.one_apply]

omit [DecidableEq d] in
lemma blkDiagMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : ι → Matrix d d ℂ) :
    blkDiagMat M * blkDiagMat N = blkDiagMat (fun l => M l * N l) := by
  ext ⟨l₁, x⟩ ⟨l₂, y⟩
  simp only [blkDiagMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : l₁ = l₂
  · subst h
    rw [Finset.sum_eq_single l₁]
    · simp
    · intro l _ hl; refine Finset.sum_eq_zero fun k _ => ?_; simp [Ne.symm hl]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : l₁ = l
    · have h2 : l ≠ l₂ := fun h' => h (h1.trans h')
      simp [h1, h2]
    · simp [h1]

omit [Fintype d] [DecidableEq d] in
lemma blkDiagMat_conjTranspose {ι : Type*} [DecidableEq ι] (M : ι → Matrix d d ℂ) :
    (blkDiagMat M)ᴴ = blkDiagMat (fun l => (M l)ᴴ) := by
  ext ⟨l₁, x⟩ ⟨l₂, y⟩
  by_cases h : l₁ = l₂
  · subst h; simp [blkDiagMat]
  · simp [blkDiagMat, h, Ne.symm h]

lemma blkDiagMat_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ls : List (ι → Matrix d d ℂ)) :
    (Ls.map blkDiagMat).prod = blkDiagMat (fun l => (Ls.map fun M => M l).prod) := by
  induction Ls with
  | nil => simpa using (blkDiagMat_one (d := d) (ι := ι)).symm
  | cons M Ms ih =>
      rw [List.map_cons, List.prod_cons, ih, blkDiagMat_mul]
      rfl

lemma blkDiagMat_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix d d ℂ) (hM : ∀ l, M l ∈ Matrix.unitaryGroup d ℂ) :
    blkDiagMat M ∈ Matrix.unitaryGroup (ι × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blkDiagMat_conjTranspose,
    blkDiagMat_mul]
  have h1 : ∀ l, M l * (M l)ᴴ = 1 := fun l => by
    have h := (Matrix.mem_unitaryGroup_iff).mp (hM l)
    rwa [Matrix.star_eq_conjTranspose] at h
  simp_rw [h1]
  exact blkDiagMat_one

/-- The `-Y` Hermitian observable on a single flag qubit (`Qubit`). -/
def flagNegY : HermitianMat Qubit ℂ :=
  ⟨-pauli1Mat .Y, by
    change (-pauli1Mat .Y)ᴴ = -pauli1Mat .Y
    rw [Matrix.conjTranspose_neg, pauli1Mat_hermitian .Y]⟩

@[simp]
lemma flagNegY_mat : flagNegY.mat = -pauli1Mat .Y := rfl

/-- Tensor product `(-Y) ⊗ D` on `Qubit × d` (used in `eq:gradient-flag`, `eq:grad-common`,
    and `eq:phi-aa-identity`). -/
def negYFlagOp (D : HermitianMat d ℂ) : HermitianMat (Qubit × d) ℂ :=
  flagNegY.kronecker D

omit [Fintype d] [DecidableEq d] in
@[simp]
lemma negYFlagOp_mat (D : HermitianMat d ℂ) :
    (negYFlagOp D).mat = (-pauli1Mat .Y) ⊗ₖ D.mat := by
  simp [negYFlagOp, HermitianMat.kronecker_mat]

/-- Eigenstate `|-y⟩ = (|0⟩ - i |1⟩) / √2` of `-Y` with eigenvalue `+1`. -/
def ketNegY : Ket Qubit where
  vec := fun b => if b = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  normalized' := by
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_mul, norm_neg,
      Complex.norm_I, one_mul]
    have h2 : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [h2]; norm_num

/-- Eigenstate `|+y⟩ = (|0⟩ + i |1⟩) / √2` of `-Y` with eigenvalue `-1`. -/
def ketPosY : Ket Qubit where
  vec := fun b => if b = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  normalized' := by
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_mul,
      Complex.norm_I, one_mul]
    have h2 : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [h2]; norm_num

lemma ketNegY_exp_val_negY : (MState.pure ketNegY).exp_val flagNegY = 1 := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  have h0 : ketNegY 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have h1 : ketNegY 1 = -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have htr : ((MState.pure ketNegY).m * flagNegY.mat).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
      flagNegY_mat, Matrix.neg_apply, pauli1Mat, Qubit.Y, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h1]
    simp only [map_mul, map_neg, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
    linear_combination -2 * hsq * Complex.I ^ 2 - (1 : ℂ) * Complex.I_sq
  rw [htr]; simp

lemma ketPosY_exp_val_negY : (MState.pure ketPosY).exp_val flagNegY = -1 := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  have h0 : ketPosY 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have h1 : ketPosY 1 = Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := rfl
  have htr : ((MState.pure ketPosY).m * flagNegY.mat).trace = -1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
      flagNegY_mat, Matrix.neg_apply, pauli1Mat, Qubit.Y, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h1]
    simp only [map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
    linear_combination 2 * hsq * Complex.I ^ 2 + (1 : ℂ) * Complex.I_sq
  rw [htr]; simp

/-- Single-qubit Pauli string acting as `p` on qubit `i` and `I` elsewhere. -/
def singleQubitPauli {n : ℕ} (i : Fin n) (p : Pauli1) : PauliString n :=
  fun j => if j = i then p else .I

end Helpers

/-! ## Section 1: Gradient Commutator & Reversed-Shift Identities (`app_gradients.tex`) -/

section GradientIdentities

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Hermitian commutator `(i/2) [A, B] = (i/2)(A B - B A)` for Hermitian matrices `A, B`. -/
def hermCommutator (A B : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨(Complex.I / 2 : ℂ) • (A.mat * B.mat - B.mat * A.mat), by
    change ((Complex.I / 2 : ℂ) • (A.mat * B.mat - B.mat * A.mat))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, A.H, B.H]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.star_def, map_div₀, Complex.conj_I,
      map_ofNat, smul_eq_mul]
    ring⟩

omit [DecidableEq d] in
@[simp]
lemma hermCommutator_mat (A B : HermitianMat d ℂ) :
    (hermCommutator A B).mat = (Complex.I / 2 : ℂ) • (A.mat * B.mat - B.mat * A.mat) := rfl

/-- Gradient commutator operator `C = (i/2) [H, ρ]` (`eq:direct-reverse`, `app_gradients.tex:64`). -/
def gradCommOp (H : HermitianMat d ℂ) (ρ : MState d) : HermitianMat d ℂ :=
  hermCommutator H ρ.M

/-- Directional energy derivative `g(D) = Tr(ρ · (i/2)[D, H])` (`eq:grad-swap`). -/
def gradDir (H : HermitianMat d ℂ) (ρ : MState d) (D : HermitianMat d ℂ) : ℝ :=
  ρ.exp_val (hermCommutator D H)

lemma gradDir_eq_inner_gradCommOp (H : HermitianMat d ℂ) (ρ : MState d) (D : HermitianMat d ℂ) :
    gradDir H ρ D = ⟪D, gradCommOp H ρ⟫ := by
  unfold gradDir gradCommOp
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [RCLike.re_to_complex, MState.mat_M, hermCommutator_mat, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
  congr 1; congr 1
  rw [Matrix.trace_mul_comm ρ.m (D.mat * H.mat), Matrix.mul_assoc D.mat H.mat ρ.m,
    Matrix.trace_mul_comm ρ.m (H.mat * D.mat), Matrix.mul_assoc H.mat D.mat ρ.m,
    Matrix.trace_mul_comm H.mat (D.mat * ρ.m), Matrix.mul_assoc D.mat ρ.m H.mat]

lemma gradDir_add (H : HermitianMat d ℂ) (ρ : MState d) (D₁ D₂ : HermitianMat d ℂ) :
    gradDir H ρ (D₁ + D₂) = gradDir H ρ D₁ + gradDir H ρ D₂ := by
  rw [gradDir_eq_inner_gradCommOp, gradDir_eq_inner_gradCommOp, gradDir_eq_inner_gradCommOp,
    inner_add_left]

lemma gradDir_smul (H : HermitianMat d ℂ) (ρ : MState d) (c : ℝ) (D : HermitianMat d ℂ) :
    gradDir H ρ (c • D) = c * gradDir H ρ D := by
  rw [gradDir_eq_inner_gradCommOp, gradDir_eq_inner_gradCommOp, real_inner_smul_left]

lemma gradDir_finset_sum {ι : Type*} (s : Finset ι) (H : HermitianMat d ℂ) (ρ : MState d)
    (D : ι → HermitianMat d ℂ) :
    gradDir H ρ (∑ i ∈ s, D i) = ∑ i ∈ s, gradDir H ρ (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, gradDir_eq_inner_gradCommOp, inner_zero_left]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, gradDir_add, ih]

/-- **Gradient-Swap Identity (`eq:grad-swap`, `sec_applications.tex:55-58`, `app_gradients.tex`):**
    Appending `e^{-i t D / 2}` to `ρ` gives derivative at `t = 0`:
    `(d/dt) Tr(H e^{-i t D / 2} ρ e^{i t D / 2})|_{t=0} = (i/2) Tr(ρ [D, H]) = Tr(D C)`,
    where `C = (i/2) [H, ρ]`. -/
theorem grad_swap_identity (H : HermitianMat d ℂ) (ρ : MState d) (D : HermitianMat d ℂ) :
    HasDerivAt
      (fun t : ℝ =>
        (unitaryConjState (unitaryEvol ((1 / 2 : ℝ) • D) t)
          (unitaryEvol_unitary _ t) ρ).exp_val H)
      (gradDir H ρ D) 0 ∧
    gradDir H ρ D = ⟪D, gradCommOp H ρ⟫ ∧
    gradDir H ρ D = ((Complex.I / 2 : ℂ) * (ρ.m * (D.mat * H.mat - H.mat * D.mat)).trace).re := by
  refine ⟨?_, gradDir_eq_inner_gradCommOp H ρ D, ?_⟩
  · have hU := hasDerivAt_unitaryEvol ((1 / 2 : ℝ) • D) 0
    have hD := hasDerivAt_conj_exp_val (fun s => unitaryEvol_unitary ((1 / 2 : ℝ) • D) s) hU ρ H
    refine hD.congr_deriv ?_
    rw [unitaryEvol_zero, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    have hconj : ((-Complex.I) • ((1 / 2 : ℝ) • D).mat)ᴴ = (Complex.I / 2 : ℂ) • D.mat := by
      rw [Matrix.conjTranspose_smul, HermitianMat.mat_smul, Matrix.conjTranspose_smul, D.H]
      ext i j
      simp only [Matrix.smul_apply, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
        Complex.real_smul, star_trivial, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    have hleft : (-Complex.I) • ((1 / 2 : ℝ) • D).mat = (-(Complex.I / 2 : ℂ)) • D.mat := by
      rw [HermitianMat.mat_smul]
      ext i j; simp [Complex.real_smul]; ring
    rw [hconj, hleft]
    rw [gradDir_eq_inner_gradCommOp, gradCommOp, HermitianMat.inner_eq_re_trace,
      RCLike.re_to_complex, hermCommutator_mat, MState.mat_M]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
    have h1 : (H.mat * (D.mat * ρ.m)).trace = (D.mat * (ρ.m * H.mat)).trace := by
      rw [Matrix.trace_mul_comm H.mat (D.mat * ρ.m), Matrix.mul_assoc]
    have h2 : (H.mat * (ρ.m * D.mat)).trace = (D.mat * (H.mat * ρ.m)).trace := by
      rw [← Matrix.mul_assoc H.mat ρ.m D.mat, Matrix.trace_mul_comm (H.mat * ρ.m) D.mat]
    rw [h1, h2]
    ring
  · unfold gradDir
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      hermCommutator_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Abbas Circuit-Gradient Commutator Identity (`eq:abbas`, `app_gradients.tex:10-20`):**
    For `U(t) = W e^{i t P} V` (`W, V` unitary, `P, A` Hermitian), suffix-conjugated generator
    `D = W P W†`, and `ρ_out = U(0) ρ_in U(0)†`:
    `(1/2) (d/dt) ⟨A⟩_{U(t) ρ_in U(t)†}|_{t=0} = Tr(ρ_out · (i/2)[A, D])`. -/
theorem abbas_commutator_identity
    (W V : Matrix d d ℂ) (hW : W ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ)
    (P A : HermitianMat d ℂ) (ρ_in : MState d) :
    let U : ℝ → Matrix d d ℂ := fun t => W * unitaryEvol (-P) t * V
    let hU : ∀ t, U t ∈ Matrix.unitaryGroup d ℂ := fun t =>
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hW (unitaryEvol_unitary (-P) t)) hV
    let ρ_out : MState d := unitaryConjState (U 0) (hU 0) ρ_in
    let D : HermitianMat d ℂ := unitaryConjHerm W P
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (unitaryConjState (U t) (hU t) ρ_in).exp_val A)
      (ρ_out.exp_val (hermCommutator A D)) 0 := by
  intro U hU ρ_out D
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have hU_deriv : HasDerivAt U (Complex.I • (D.mat * U 0)) 0 := by
    have h1 := ((hasDerivAt_unitaryEvol (-P) 0).const_mul W).mul_const V
    refine h1.congr_deriv ?_
    have hWW : Wᴴ * W = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp hW
      rwa [Matrix.star_eq_conjTranspose] at h
    simp only [U, D, unitaryConjHerm_mat, unitaryEvol_zero, Matrix.mul_one, HermitianMat.mat_neg,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    rw [Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W V, hWW, Matrix.one_mul, smul_neg, neg_neg]
  have hexp := (hasDerivAt_conj_exp_val hU hU_deriv ρ_in A).const_mul (1 / 2 : ℝ)
  refine hexp.congr_deriv ?_
  have hconj : (Complex.I • (D.mat * U 0))ᴴ = (-Complex.I) • ((U 0)ᴴ * D.mat) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, D.H]
    simp
  rw [hconj, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
    hermCommutator_mat]
  have hρ_out : ρ_out.m = U 0 * ρ_in.m * (U 0)ᴴ := rfl
  rw [hρ_out]
  have h_eq : ((1 / 2 : ℝ) : ℂ) *
      (A.mat * (Complex.I • (D.mat * U 0) * ρ_in.m * (U 0)ᴴ +
        U 0 * ρ_in.m * ((-Complex.I) • ((U 0)ᴴ * D.mat)))).trace =
      (U 0 * ρ_in.m * (U 0)ᴴ * ((Complex.I / 2 : ℂ) • (A.mat * D.mat - D.mat * A.mat))).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, neg_mul]
    have ht1 : (A.mat * (D.mat * U 0 * ρ_in.m * (U 0)ᴴ)).trace =
        (U 0 * ρ_in.m * (U 0)ᴴ * (A.mat * D.mat)).trace := by
      rw [Matrix.trace_mul_comm (U 0 * ρ_in.m * (U 0)ᴴ) (A.mat * D.mat)]
      simp [Matrix.mul_assoc]
    have ht2 : (A.mat * (U 0 * ρ_in.m * ((U 0)ᴴ * D.mat))).trace =
        (U 0 * ρ_in.m * (U 0)ᴴ * (D.mat * A.mat)).trace := by
      rw [Matrix.trace_mul_comm (U 0 * ρ_in.m * (U 0)ᴴ) (D.mat * A.mat)]
      have : (D.mat * A.mat * (U 0 * ρ_in.m * (U 0)ᴴ)).trace =
          (A.mat * (U 0 * ρ_in.m * (U 0)ᴴ) * D.mat).trace := by
        rw [Matrix.mul_assoc D.mat A.mat, Matrix.trace_mul_comm D.mat]
      rw [this]; simp [Matrix.mul_assoc]
    rw [ht1, ht2]
    push_cast
    ring
  have hre := congrArg Complex.re h_eq
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

/-- Reverse-order block-encoding product `(I_{a₁} ⊗ U₂) * (U₁ ⊗ I_{a₂})` on `(a₁ × a₂) × d`,
    having zero block `zeroBlock U₂ * zeroBlock U₁` on the exact same ancilla register `a₁ × a₂`. -/
def blockProdRev {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂] [Fintype a₁] [Fintype a₂]
    [Fintype d] (U₁ : Matrix (a₁ × d) (a₁ × d) ℂ) (U₂ : Matrix (a₂ × d) (a₂ × d) ℂ) :
    Matrix ((a₁ × a₂) × d) ((a₁ × a₂) × d) ℂ :=
  (Matrix.of fun p q => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0) *
  (Matrix.of fun p q => if p.1.2 = q.1.2 then U₁ (p.1.1, p.2) (q.1.1, q.2) else 0)

lemma zeroBlock_blockProdRev {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂]
    [Zero a₁] [Zero a₂] [Fintype a₁] [Fintype a₂] [Fintype d]
    (U₁ : Matrix (a₁ × d) (a₁ × d) ℂ) (U₂ : Matrix (a₂ × d) (a₂ × d) ℂ) :
    zeroBlock (blockProdRev U₁ U₂) = zeroBlock U₂ * zeroBlock U₁ := by
  ext i j
  simp only [zeroBlock_apply, blockProdRev, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : a₁)]
  · rw [Finset.sum_eq_single (0 : a₂)]
    · simp
    · intro b₂ _ hb₂; simp [hb₂]
    · simp
  · intro b₁ _ hb₁
    refine Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun k _ => ?_
    simp [Ne.symm hb₁]
  · simp

lemma blockProdRev_unitary {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂]
    [Fintype a₁] [Fintype a₂] [Fintype d] [DecidableEq d]
    {U₁ : Matrix (a₁ × d) (a₁ × d) ℂ} {U₂ : Matrix (a₂ × d) (a₂ × d) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (a₁ × d) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (a₂ × d) ℂ) :
    blockProdRev U₁ U₂ ∈ Matrix.unitaryGroup ((a₁ × a₂) × d) ℂ := by
  let e : ((a₁ × a₂) × d) ≃ ((a₂ × a₁) × d) :=
    (Equiv.prodComm a₁ a₂).prodCongr (Equiv.refl d)
  have hsub : blockProdRev U₁ U₂ = (blockProd U₂ U₁).submatrix e e := by
    ext ⟨⟨x₁, x₂⟩, i⟩ ⟨⟨y₁, y₂⟩, j⟩
    simp only [blockProdRev, blockProd, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, e, Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply,
      Prod.swap_prod_mk, Prod.map_apply]
    rw [Finset.sum_comm]
  rw [hsub, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hbp : blockProd U₂ U₁ * (blockProd U₂ U₁)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (blockProd_unitary hU₂ hU₁)
    rwa [Matrix.star_eq_conjTranspose] at h
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e (fun z => blockProd U₂ U₁ (e p) z * star (blockProd U₂ U₁ (e q) z))]
  have hij := congrFun₂ hbp (e p) (e q)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] at hij
  exact hij

/-- Direct branch-encoded commutator unitary on `(Qubit × (a_D × a_H)) × d`
    (`app_gradients.tex:21-24, 44-48`): `(H ⊗ I) · (|0⟩⟨0| ⊗ i B₁ + |1⟩⟨1| ⊗ (-i) B₂) · (H ⊗ I)`. -/
def commBlockUnitary {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂] [DecidableEq d]
    [Fintype a₁] [Fintype a₂] [Fintype d]
    (U₁ : Matrix (a₁ × d) (a₁ × d) ℂ) (U₂ : Matrix (a₂ × d) (a₂ × d) ℂ) :
    Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
  let Hctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
    Matrix.of fun p q =>
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then hadamard1Mat p.1.1 q.1.1 else 0
  let B₁ := blockProd U₁ U₂
  let B₂ := blockProdRev U₁ U₂
  let ctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 then
        if p.1.1 = 0 then Complex.I * B₁ (p.1.2, p.2) (q.1.2, q.2)
        else (-Complex.I) * B₂ (p.1.2, p.2) (q.1.2, q.2)
      else 0
  Hctrl * ctrl * Hctrl

/-- **Direct Block Encoding of `(i/2)[D, H]` (`app_gradients.tex:21-24, 44-53`):**
    Given exact zero-block encodings `U_D, U_H` of Hermitian contractions `D, H`,
    `commBlockUnitary U_D U_H` is a unitary encoding `(i/2)[D, H]` at scale `1` and error `0`. -/
theorem direct_block_encoding_commutator {a₁ a₂ d : Type}
    [Fintype a₁] [DecidableEq a₁] [Zero a₁]
    [Fintype a₂] [DecidableEq a₂] [Zero a₂]
    [Fintype d] [DecidableEq d]
    {U_D : Matrix (a₁ × d) (a₁ × d) ℂ} {U_H : Matrix (a₂ × d) (a₂ × d) ℂ}
    {D H : HermitianMat d ℂ}
    (hD : IsBlockEncoding U_D D.mat 1 0) (hH : IsBlockEncoding U_H H.mat 1 0) :
    IsBlockEncoding (commBlockUnitary U_D U_H) (hermCommutator D H).mat 1 0 := by
  have hD0 : zeroBlock U_D = D.mat := by
    have h := hD.2; rw [norm_le_zero_iff, sub_eq_zero] at h; simpa using h.symm
  have hH0 : zeroBlock U_H = H.mat := by
    have h := hH.2; rw [norm_le_zero_iff, sub_eq_zero] at h; simpa using h.symm
  have hHad_u : hadamard1Mat * hadamard1Matᴴ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hadamard1Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      ring_nf
    · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hB₁_u : blockProd U_D U_H * (blockProd U_D U_H)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (blockProd_unitary hD.1 hH.1)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hB₂_u : blockProdRev U_D U_H * (blockProdRev U_D U_H)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (blockProdRev_unitary hD.1 hH.1)
    rwa [Matrix.star_eq_conjTranspose] at h
  refine ⟨?_, ?_⟩
  · unfold commBlockUnitary
    set Hctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
      Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then hadamard1Mat p.1.1 q.1.1 else 0
    set ctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
      Matrix.of fun p q =>
        if p.1.1 = q.1.1 then
          if p.1.1 = 0 then Complex.I * blockProd U_D U_H (p.1.2, p.2) (q.1.2, q.2)
          else (-Complex.I) * blockProdRev U_D U_H (p.1.2, p.2) (q.1.2, q.2)
        else 0
    have hHu : Hctrl ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨⟨c₁, r₁⟩, i⟩ ⟨⟨c₂, r₂⟩, j⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Hctrl, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun (x : Qubit × (a₁ × a₂)) => _)]
      by_cases hr : r₁ = r₂ ∧ i = j
      · rcases hr with ⟨rfl, rfl⟩
        have hsum : ∑ c : Qubit, ∑ r : a₁ × a₂, ∑ k : d,
              (if r₁ = r ∧ i = k then hadamard1Mat c₁ c else 0) *
                star (if r₁ = r ∧ i = k then hadamard1Mat c₂ c else 0) =
            ∑ c : Qubit, hadamard1Mat c₁ c * star (hadamard1Mat c₂ c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun k _ => ?_; simp [Ne.symm hr]
          · simp
        rw [hsum]
        have hc := congrFun₂ hHad_u c₁ c₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hc
        simpa using hc
      · rw [ite_eq_right_iff.mpr fun h => (hr ⟨h.1.2, h.2⟩).elim]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : r₁ = r ∧ i = k
        · have h2 : ¬ (r₂ = r ∧ j = k) := fun h => hr ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
          simp [h2]
        · simp [h1]
    have hcu : ctrl ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨⟨c₁, r₁⟩, i⟩ ⟨⟨c₂, r₂⟩, j⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrl, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun (x : Qubit × (a₁ × a₂)) => _)]
      by_cases hc : c₁ = c₂
      · subst hc
        rw [Finset.sum_eq_single c₁]
        · simp only [↓reduceIte, true_and]
          by_cases h0 : c₁ = 0
          · simp only [h0, ↓reduceIte]
            have h1 := congrFun₂ hB₁_u (r₁, i) (r₂, j)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
              Prod.mk.injEq] at h1
            rw [Fintype.sum_prod_type] at h1
            have hfac : ∀ (r : a₁ × a₂) (k : d),
                Complex.I * blockProd U_D U_H (r₁, i) (r, k) *
                  star (Complex.I * blockProd U_D U_H (r₂, j) (r, k)) =
                blockProd U_D U_H (r₁, i) (r, k) *
                  star (blockProd U_D U_H (r₂, j) (r, k)) := by
              intro r k
              rw [star_mul', Complex.star_def, Complex.conj_I]
              have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
              linear_combination (blockProd U_D U_H (r₁, i) (r, k) *
                (starRingEnd ℂ) (blockProd U_D U_H (r₂, j) (r, k))) * hI
            simp_rw [hfac]
            exact h1
          · simp only [h0, ↓reduceIte]
            have h2 := congrFun₂ hB₂_u (r₁, i) (r₂, j)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
              Prod.mk.injEq] at h2
            rw [Fintype.sum_prod_type] at h2
            have hfac : ∀ (r : a₁ × a₂) (k : d),
                -Complex.I * blockProdRev U_D U_H (r₁, i) (r, k) *
                  star (-Complex.I * blockProdRev U_D U_H (r₂, j) (r, k)) =
                blockProdRev U_D U_H (r₁, i) (r, k) *
                  star (blockProdRev U_D U_H (r₂, j) (r, k)) := by
              intro r k
              rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg]
              have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
              linear_combination (blockProdRev U_D U_H (r₁, i) (r, k) *
                (starRingEnd ℂ) (blockProdRev U_D U_H (r₂, j) (r, k))) * hI
            simp_rw [hfac]
            exact h2
        · intro c _ hne
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hne]
        · simp
      · rw [ite_eq_right_iff.mpr fun h => (hc h.1.1).elim]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : c₁ = c
        · have h2 : c₂ ≠ c := fun h => hc (h1.trans h.symm)
          simp [h2]
        · simp [h1]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hHu hcu) hHu
  · have hz : zeroBlock (commBlockUnitary U_D U_H) = (hermCommutator D H).mat := by
      let Hctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
        Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then hadamard1Mat p.1.1 q.1.1 else 0
      let ctrl : Matrix ((Qubit × (a₁ × a₂)) × d) ((Qubit × (a₁ × a₂)) × d) ℂ :=
        Matrix.of fun p q =>
          if p.1.1 = q.1.1 then
            if p.1.1 = 0 then Complex.I * blockProd U_D U_H (p.1.2, p.2) (q.1.2, q.2)
            else (-Complex.I) * blockProdRev U_D U_H (p.1.2, p.2) (q.1.2, q.2)
          else 0
      have hHC : ∀ (i : d) (c : Qubit) (r : a₁ × a₂) (k : d),
          (Hctrl * ctrl) ((0, (0 : a₁ × a₂)), i) ((c, r), k) =
          hadamard1Mat 0 c *
            (if c = 0 then Complex.I * blockProd U_D U_H (0, i) (r, k)
             else (-Complex.I) * blockProdRev U_D U_H (0, i) (r, k)) := by
        intro i c r k
        rw [Matrix.mul_apply, Finset.sum_eq_single ((c, (0 : a₁ × a₂)), i)]
        · simp [Hctrl, ctrl]
        · intro x _ hx
          simp only [Hctrl, ctrl, Matrix.of_apply]
          by_cases h1 : (0 : a₁ × a₂) = x.1.2 ∧ i = x.2
          · have h2 : x.1.1 ≠ c := fun h => hx (Prod.ext (Prod.ext h h1.1.symm) h1.2.symm)
            simp [h2]
          · simp [h1]
        · simp
      ext i j
      change (Hctrl * ctrl * Hctrl) ((0, (0 : a₁ × a₂)), i) ((0, (0 : a₁ × a₂)), j) =
        (hermCommutator D H).mat i j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun (x : Qubit × (a₁ × a₂)) => _)]
      have hsum_rk : ∀ c : Qubit,
          ∑ r : a₁ × a₂, ∑ k : d,
            (Hctrl * ctrl) ((0, (0 : a₁ × a₂)), i) ((c, r), k) *
              Hctrl ((c, r), k) ((0, (0 : a₁ × a₂)), j) =
          (Hctrl * ctrl) ((0, (0 : a₁ × a₂)), i) ((c, (0 : a₁ × a₂)), j) * hadamard1Mat c 0 := by
        intro c
        rw [Finset.sum_eq_single (0 : a₁ × a₂)]
        · rw [Finset.sum_eq_single j]
          · simp [Hctrl]
          · intro k _ hk; simp [Hctrl, hk]
          · simp
        · intro r _ hr; refine Finset.sum_eq_zero fun k _ => ?_; simp [Hctrl, hr]
        · simp
      simp_rw [hsum_rk, hHC, Fin.sum_univ_two]
      have hb1 : blockProd U_D U_H (0, i) (0, j) = (D.mat * H.mat) i j := by
        change zeroBlock (blockProd U_D U_H) i j = _
        rw [zeroBlock_blockProd, hD0, hH0]
      have hb2 : blockProdRev U_D U_H (0, i) (0, j) = (H.mat * D.mat) i j := by
        change zeroBlock (blockProdRev U_D U_H) i j = _
        rw [zeroBlock_blockProdRev, hD0, hH0]
      rw [hb1, hb2]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hadamard1Mat,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, hermCommutator_mat, Matrix.sub_apply]
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring_nf
      rw [hsq]
      ring
    simp [hz]

/-- Sign factor `±1` for a real coefficient `c` (takes `+1` for `c ≥ 0`, `-1` for `c < 0`). -/
def coeffSign (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

lemma coeffSign_sq (c : ℝ) : (coeffSign c) ^ 2 = 1 := by
  unfold coeffSign; split_ifs <;> norm_num

lemma abs_mul_coeffSign (c : ℝ) : |c| * coeffSign c = c := by
  unfold coeffSign
  by_cases h : 0 ≤ c
  · simp [h, abs_of_nonneg h]
  · push Not at h; simp [not_le.mpr h, abs_of_neg h]

/-- Reversed-shift rotation unitary `R_{ℓ, b} = exp(i s(b) sgn(c_ℓ) π P_ℓ / 4)`
    (`eq:direct-reverse`, `app_gradients.tex:60`). -/
def revShiftUnit {n : ℕ} (c_l : ℝ) (P_l : PauliString n) (b : Bool) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  unitaryEvol (pauliHerm P_l) (-(boolSign b) * coeffSign c_l * (Real.pi / 4))

lemma revShiftUnit_mem_unitary {n : ℕ} (c_l : ℝ) (P_l : PauliString n) (b : Bool) :
    revShiftUnit c_l P_l b ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
  unitaryEvol_unitary _ _

lemma revShiftUnit_eq {n : ℕ} (c_l : ℝ) (P_l : PauliString n) (b : Bool) :
    revShiftUnit c_l P_l b =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
          (Complex.I * ((boolSign b * coeffSign c_l : ℝ) : ℂ)) • pauliMat P_l) := by
  unfold revShiftUnit
  rw [unitaryEvol_pauli]
  have hs : boolSign b * coeffSign c_l = 1 ∨ boolSign b * coeffSign c_l = -1 := by
    cases b <;> unfold boolSign coeffSign <;> split_ifs <;> norm_num
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases hs with h1 | h1
  · have harg : -(boolSign b) * coeffSign c_l * (Real.pi / 4) = -(Real.pi / 4) := by
      calc -(boolSign b) * coeffSign c_l * (Real.pi / 4)
          = -(boolSign b * coeffSign c_l) * (Real.pi / 4) := by ring
        _ = -(Real.pi / 4) := by rw [h1]; ring
    rw [harg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt, h1]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv]
    ring
  · have harg : -(boolSign b) * coeffSign c_l * (Real.pi / 4) = Real.pi / 4 := by
      calc -(boolSign b) * coeffSign c_l * (Real.pi / 4)
          = -(boolSign b * coeffSign c_l) * (Real.pi / 4) := by ring
        _ = Real.pi / 4 := by rw [h1]; ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt, h1]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_inv]
    ring

lemma revShift_diff_conj {n : ℕ} (c_l : ℝ) (P_l : PauliString n) (ρ : MState (QubitVec n)) :
    (unitaryConjState (revShiftUnit c_l P_l true) (revShiftUnit_mem_unitary _ _ _) ρ).m -
    (unitaryConjState (revShiftUnit c_l P_l false) (revShiftUnit_mem_unitary _ _ _) ρ).m =
      (Complex.I * (coeffSign c_l : ℂ)) • (pauliMat P_l * ρ.m - ρ.m * pauliMat P_l) := by
  have hb_true : boolSign true * coeffSign c_l = coeffSign c_l := by simp [boolSign]
  have hb_false : boolSign false * coeffSign c_l = -coeffSign c_l := by simp [boolSign]
  simp only [unitaryConjState_m, revShiftUnit_eq, hb_true, hb_false]
  have hconj : ∀ (σ : ℝ),
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + (Complex.I * (σ : ℂ)) • pauliMat P_l))ᴴ =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) - (Complex.I * (σ : ℂ)) • pauliMat P_l) := by
    intro σ
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, pauliMat_hermitian P_l]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.star_def,
      map_inv₀, Complex.conj_ofReal, map_mul, Complex.conj_I, smul_eq_mul]
    ring
  rw [hconj (coeffSign c_l), hconj (-coeffSign c_l)]
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_neg,
    smul_eq_mul]
  linear_combination (2 * Complex.I * (coeffSign c_l : ℂ) *
    ((pauliMat P_l * ρ.m) x y - (ρ.m * pauliMat P_l) x y)) * hsq

/-- Sampling distribution `|c_ℓ| / λ_H` over Pauli terms of `H = h I + ∑ c_ℓ P_ℓ`. -/
def revShiftDist {T_H : ℕ} (c : Fin T_H → ℝ) (hlam : 0 < ∑ l : Fin T_H, |c l|) :
    ProbDistribution (Fin T_H) :=
  ProbDistribution.mk' (fun l => |c l| / ∑ k : Fin T_H, |c k|)
    (fun l => div_nonneg (abs_nonneg _) hlam.le)
    (by rw [← Finset.sum_div, div_self hlam.ne'])

/-- Shifted mixture `ρ_± = E_ℓ [R_{ℓ,±} ρ R_{ℓ,±}†]` (`eq:direct-reverse`). -/
def revShiftRho {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n)) (b : Bool) :
    MState (QubitVec n) :=
  mixMState (revShiftDist c hlam)
    (fun l => unitaryConjState (revShiftUnit (c l) (P l) b) (revShiftUnit_mem_unitary _ _ _) ρ)

/-- Flagged gradient state `Σ = (1/2)(|-y⟩⟨-y| ⊗ ρ_+ + |+y⟩⟨+y| ⊗ ρ_-)`
    (`eq:gradient-flag`, `app_gradients.tex:67-70`). -/
def revShiftFlagState {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n)) :
    MState (Qubit × QubitVec n) :=
  mixMState (ProbDistribution.uniform (α := Bool))
    (fun b => if b then MState.pure ketNegY ⊗ᴹ revShiftRho c P hlam ρ true
              else MState.pure ketPosY ⊗ᴹ revShiftRho c P hlam ρ false)

/-- **Reversed-Shift & Flagged Gradient Identity (`eq:direct-reverse`, `eq:gradient-flag`,
    `app_gradients.tex:57-76`):**
    For `H = h I + ∑ c_ℓ P_ℓ` with `λ_H = ∑ |c_ℓ| > 0`, the shifted mixtures `ρ_±` and flagged
    state `Σ` satisfy:
    1. `C = (i/2)[H, ρ] = (λ_H / 2)(ρ_+ - ρ_-)`,
    2. `Tr(Σ (-Y ⊗ D)) = g(D) / λ_H` for every Hermitian `D`,
    3. `(1/2)(Tr(ρ_+ D) - Tr(ρ_- D)) = g(D) / λ_H` (classical-flag / two-mixture form). -/
theorem direct_reverse_shift_identity {n T_H : ℕ} (h0 : ℝ) (c : Fin T_H → ℝ)
    (P : Fin T_H → PauliString n) (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (ρ : MState (QubitVec n)) :
    let lamH := ∑ l : Fin T_H, |c l|
    let H : HermitianMat (QubitVec n) ℂ :=
      h0 • (1 : HermitianMat (QubitVec n) ℂ) + ∑ l : Fin T_H, c l • pauliHerm (P l)
    let ρPlus := revShiftRho c P hlam ρ true
    let ρMinus := revShiftRho c P hlam ρ false
    let sigmaState := revShiftFlagState c P hlam ρ
    gradCommOp H ρ = (lamH / 2 : ℝ) • (ρPlus.M - ρMinus.M) ∧
    (∀ D : HermitianMat (QubitVec n) ℂ,
      sigmaState.exp_val (negYFlagOp D) = gradDir H ρ D / lamH) ∧
    (∀ D : HermitianMat (QubitVec n) ℂ,
      (1 / 2 : ℝ) * (ρPlus.exp_val D - ρMinus.exp_val D) = gradDir H ρ D / lamH) := by
  intro lamH H ρPlus ρMinus sigmaState
  have hC : gradCommOp H ρ = (lamH / 2 : ℝ) • (ρPlus.M - ρMinus.M) := by
    apply HermitianMat.ext_iff.mpr
    simp only [gradCommOp, hermCommutator_mat, MState.mat_M, HermitianMat.mat_smul,
      HermitianMat.mat_sub]
    have hdiff : ρPlus.m - ρMinus.m =
        ∑ l : Fin T_H, ((|c l| / lamH : ℝ) : ℂ) •
          ((Complex.I * (coeffSign (c l) : ℂ)) • (pauliMat (P l) * ρ.m - ρ.m * pauliMat (P l))) := by
      simp only [ρPlus, ρMinus, revShiftRho, mixMState_m, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← smul_sub, revShift_diff_conj]
      rfl
    rw [hdiff]
    have hHmat : H.mat = (h0 : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
        ∑ l : Fin T_H, (c l : ℂ) • pauliMat (P l) := by
      ext x y
      simp only [H, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
        HermitianMat.mat_finset_sum, pauliHerm_mat, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hHmat]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Finset.sum_mul, Finset.mul_sum]
    have hcancel :
        ((h0 : ℂ) • ρ.m + ∑ l : Fin T_H, (c l : ℂ) • (pauliMat (P l) * ρ.m)) -
        ((h0 : ℂ) • ρ.m + ∑ l : Fin T_H, (c l : ℂ) • (ρ.m * pauliMat (P l))) =
        ∑ l : Fin T_H, (c l : ℂ) • (pauliMat (P l) * ρ.m - ρ.m * pauliMat (P l)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => (smul_sub _ _ _).symm
    rw [hcancel, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hcs : ((|c l| : ℝ) : ℂ) * (coeffSign (c l) : ℂ) = (c l : ℂ) := by
      exact_mod_cast abs_mul_coeffSign (c l)
    have hlamC : (lamH : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    push_cast
    rw [← hcs]
    field_simp [hlamC]
  have htwo : ∀ D : HermitianMat (QubitVec n) ℂ,
      (1 / 2 : ℝ) * (ρPlus.exp_val D - ρMinus.exp_val D) = gradDir H ρ D / lamH := by
    intro D
    rw [gradDir_eq_inner_gradCommOp, hC, real_inner_smul_right, inner_sub_right]
    have hp : ⟪D, ρPlus.M⟫ = ρPlus.exp_val D := by
      rw [MState.exp_val, real_inner_comm]
    have hm : ⟪D, ρMinus.M⟫ = ρMinus.exp_val D := by
      rw [MState.exp_val, real_inner_comm]
    rw [hp, hm]
    have hlam_ne : lamH ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
  refine ⟨hC, ?_, htwo⟩
  intro D
  rw [← htwo D]
  unfold sigmaState revShiftFlagState
  rw [mixMState_exp_val]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, negYFlagOp, prod_exp_val_kronecker,
    ketNegY_exp_val_negY, ketPosY_exp_val_negY]
  have hu : ∀ b : Bool, (ProbDistribution.uniform (α := Bool) b : ℝ) = 1 / 2 := fun b => by
    simp [ProbDistribution.uniform]; rfl
  rw [hu true, hu false]
  dsimp only [ρPlus, ρMinus]
  ring

/-- **Tied-Parameter Gradient Rule (`eq:grad-tied`, `app_gradients.tex:103-113`):**
    For a product circuit `U(t) = G_0(t) * G_1(t) * ⋯ * G_{R-1}(t)` (index `0` latest/outermost,
    index `R-1` earliest/innermost) where each gate is `G_r(t) = exp(-i φ_r(t) B_r / 2)` with
    `B_r = ∑_l β_{rl} Q_{rl}` and suffix `W_r = G_0(t₀) ⋯ G_{r-1}(t₀)`:
    1. `d/dt E(t)|_{t₀} = ∑_{r, l} φ'_r(t₀) β_{rl} g(W_r Q_{rl} W_r†)`
    2. `|d/dt E(t)|_{t₀}| ≤ (∑_{r, l} |φ'_r(t₀) β_{rl}|) * max_{r, l} |g(W_r Q_{rl} W_r†)|`. -/
theorem grad_tied_rule {R : ℕ} (m : Fin R → ℕ)
    (Q : (r : Fin R) → Fin (m r) → HermitianMat d ℂ)
    (β : (r : Fin R) → Fin (m r) → ℝ)
    (φ : Fin R → ℝ → ℝ) (φ' : Fin R → ℝ) (t₀ : ℝ)
    (hφ : ∀ r : Fin R, HasDerivAt (φ r) (φ' r) t₀)
    (H : HermitianMat d ℂ) (ρ_in : MState d) :
    let B : Fin R → HermitianMat d ℂ := fun r => ∑ l : Fin (m r), β r l • Q r l
    let G : Fin R → ℝ → Matrix d d ℂ := fun r t => unitaryEvol ((1 / 2 : ℝ) • B r) (φ r t)
    let U : ℝ → Matrix d d ℂ := fun t => (List.ofFn fun r : Fin R => G r t).prod
    let hU : ∀ t, U t ∈ Matrix.unitaryGroup d ℂ := fun t =>
      list_prod_mem_unitary _ (by
        intro M hM; rw [List.mem_ofFn] at hM; rcases hM with ⟨r, rfl⟩
        exact unitaryEvol_unitary _ _)
    let ρ_out : MState d := unitaryConjState (U t₀) (hU t₀) ρ_in
    let W : Fin R → Matrix d d ℂ := fun r => ((List.ofFn fun k : Fin R => G k t₀).take r.val).prod
    let derivVal : ℝ := ∑ r : Fin R, ∑ l : Fin (m r),
      (φ' r * β r l) * gradDir H ρ_out (unitaryConjHerm (W r) (Q r l))
    HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_in).exp_val H) derivVal t₀ ∧
    (∀ M_bound : ℝ, (∀ r l, |gradDir H ρ_out (unitaryConjHerm (W r) (Q r l))| ≤ M_bound) →
      |derivVal| ≤ (∑ r : Fin R, ∑ l : Fin (m r), |φ' r * β r l|) * M_bound) := by
  intro B G U hU ρ_out W derivVal
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have hW_u : ∀ r : Fin R, W r ∈ Matrix.unitaryGroup d ℂ := fun r =>
    list_prod_mem_unitary _ (fun M hM => by
      have hM' := List.mem_of_mem_take hM
      rw [List.mem_ofFn] at hM'
      rcases hM' with ⟨k, rfl⟩
      exact unitaryEvol_unitary _ _)
  have hG_deriv : ∀ r : Fin R,
      HasDerivAt (G r) (((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (B r).mat) * G r t₀) t₀ := by
    intro r
    have hcomp := (hasDerivAt_unitaryEvol ((1 / 2 : ℝ) • B r) (φ r t₀)).scomp t₀ (hφ r)
    refine hcomp.congr_deriv ?_
    ext x y
    simp only [G, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hU_deriv : HasDerivAt U
      (((-Complex.I / 2 : ℂ) •
        ∑ r : Fin R, ((φ' r : ℂ) • (unitaryConjHerm (W r) (B r)).mat)) * U t₀) t₀ := by
    let Lf : List (ℝ → Matrix d d ℂ) := List.ofFn G
    let Ld : List (Matrix d d ℂ) :=
      List.ofFn fun r : Fin R => ((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (B r).mat) * G r t₀
    have hlen : Lf.length = Ld.length := by simp [Lf, Ld]
    have hdp := hasDerivAt_list_prod Lf Ld t₀ hlen (fun i hi => by
      have hiR : i < R := by simpa [Lf] using hi
      simpa [Lf, Ld] using hG_deriv ⟨i, hiR⟩)
    have hfun : (fun s => (Lf.map fun f => f s).prod) = U := by
      funext s; simp [Lf, U, List.map_ofFn, Function.comp_def]
    rw [hfun] at hdp
    refine hdp.congr_deriv ?_
    have hlenLf : Lf.length = R := by simp [Lf]
    rw [Finset.smul_sum, Finset.sum_mul]
    let eR : Fin Lf.length ≃ Fin R := finCongr hlenLf
    rw [← Equiv.sum_comp eR.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have htake : ((Lf.take (eR.symm r).val).map fun f => f t₀).prod = W r := by
      simp [Lf, W, eR, List.map_take, List.map_ofFn, Function.comp_def]
    have hsplit : W r * (G r t₀ * ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod) = U t₀ := by
      have hfull : List.ofFn (fun k : Fin R => G k t₀) =
          (List.ofFn (fun k : Fin R => G k t₀)).take r.val ++
          G r t₀ :: (List.ofFn (fun k : Fin R => G k t₀)).drop (r.val + 1) := by
        have h1 := List.take_append_drop r.val (List.ofFn fun k : Fin R => G k t₀)
        have h2 : (List.ofFn fun k : Fin R => G k t₀).drop r.val =
            G r t₀ :: (List.ofFn fun k : Fin R => G k t₀).drop (r.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp)]
          simp
        rw [← h2]; exact h1.symm
      have hdrop : ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod =
          ((List.ofFn fun k : Fin R => G k t₀).drop (r.val + 1)).prod := by
        simp [Lf, eR, List.map_drop, List.map_ofFn, Function.comp_def]
      rw [hdrop]
      dsimp only [U, W]
      conv_rhs => rw [hfull]
      rw [List.prod_append, List.prod_cons]
    have hWW : (W r)ᴴ * W r = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp (hW_u r)
      rwa [Matrix.star_eq_conjTranspose] at h
    have hget : Ld[(eR.symm r).val]'(hlen ▸ (eR.symm r).isLt) =
        ((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (B r).mat) * G r t₀ := by
      simp [Ld, eR]
    rw [htake, hget]
    calc W r * (((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (B r).mat) * G r t₀) *
            ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod
        = ((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (W r * (B r).mat)) *
            (G r t₀ * ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod) := by
          simp [Matrix.mul_assoc]
      _ = ((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (W r * (B r).mat * ((W r)ᴴ * W r))) *
            (G r t₀ * ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod) := by
          rw [hWW, Matrix.mul_one]
      _ = ((-Complex.I * ((φ' r / 2 : ℝ) : ℂ)) • (W r * (B r).mat * (W r)ᴴ)) *
            (W r * (G r t₀ * ((Lf.drop ((eR.symm r).val + 1)).map fun f => f t₀).prod)) := by
          simp [Matrix.mul_assoc]
      _ = ((-Complex.I / 2 : ℂ) • ((φ' r : ℂ) • (unitaryConjHerm (W r) (B r)).mat)) * U t₀ := by
          rw [hsplit, unitaryConjHerm_mat, smul_smul]
          congr 1; congr 1
          push_cast; ring
  constructor
  · let Dtot : HermitianMat d ℂ := ∑ r : Fin R, φ' r • unitaryConjHerm (W r) (B r)
    have hDtot_mat : Dtot.mat = ∑ r : Fin R, (φ' r : ℂ) • (unitaryConjHerm (W r) (B r)).mat := by
      simp only [Dtot, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ext x y; simp [Complex.real_smul]
    have hU_deriv' : HasDerivAt U (((-Complex.I / 2 : ℂ) • Dtot.mat) * U t₀) t₀ := by
      rwa [← hDtot_mat] at hU_deriv
    have hexp := hasDerivAt_conj_exp_val hU hU_deriv' ρ_in H
    refine hexp.congr_deriv ?_
    have hconj : (((-Complex.I / 2 : ℂ) • Dtot.mat) * U t₀)ᴴ =
        (U t₀)ᴴ * ((Complex.I / 2 : ℂ) • Dtot.mat) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Dtot.H]
      congr 1
      ext x y
      simp only [Matrix.smul_apply, Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg,
        map_ofNat, smul_eq_mul]
    rw [hconj]
    have htr_eq : (H.mat * (((-Complex.I / 2 : ℂ) • Dtot.mat) * U t₀ * ρ_in.m * (U t₀)ᴴ +
          U t₀ * ρ_in.m * ((U t₀)ᴴ * ((Complex.I / 2 : ℂ) • Dtot.mat)))).trace =
        (ρ_out.m * (hermCommutator Dtot H).mat).trace := by
      have hρo : ρ_out.m = U t₀ * ρ_in.m * (U t₀)ᴴ := rfl
      rw [hρo, hermCommutator_mat]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have ht1 : (H.mat * (Dtot.mat * U t₀ * ρ_in.m * (U t₀)ᴴ)).trace =
          (U t₀ * ρ_in.m * (U t₀)ᴴ * (H.mat * Dtot.mat)).trace := by
        rw [Matrix.trace_mul_comm (U t₀ * ρ_in.m * (U t₀)ᴴ) (H.mat * Dtot.mat)]
        simp [Matrix.mul_assoc]
      have ht2 : (H.mat * (U t₀ * ρ_in.m * ((U t₀)ᴴ * Dtot.mat))).trace =
          (U t₀ * ρ_in.m * (U t₀)ᴴ * (Dtot.mat * H.mat)).trace := by
        rw [Matrix.trace_mul_comm (U t₀ * ρ_in.m * (U t₀)ᴴ) (Dtot.mat * H.mat),
          Matrix.mul_assoc Dtot.mat H.mat, Matrix.trace_mul_comm Dtot.mat]
        simp [Matrix.mul_assoc]
      rw [ht1, ht2]; ring
    rw [htr_eq]
    have hg : ((ρ_out.m * (hermCommutator Dtot H).mat).trace).re = gradDir H ρ_out Dtot := by
      rw [gradDir, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
    rw [hg]
    dsimp only [Dtot, derivVal]
    rw [gradDir_finset_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [gradDir_smul]
    have hconjSum : unitaryConjHerm (W r) (B r) =
        ∑ l : Fin (m r), β r l • unitaryConjHerm (W r) (Q r l) := by
      apply HermitianMat.ext_iff.mpr
      simp only [B, unitaryConjHerm_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
        Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ext x y; simp [Complex.real_smul]
    rw [hconjSum, gradDir_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gradDir_smul]; ring
  · intro M_bound hM
    calc |derivVal|
        ≤ ∑ r : Fin R, |∑ l : Fin (m r), (φ' r * β r l) * gradDir H ρ_out (unitaryConjHerm (W r) (Q r l))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin R, ∑ l : Fin (m r), |(φ' r * β r l) * gradDir H ρ_out (unitaryConjHerm (W r) (Q r l))| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin R, ∑ l : Fin (m r), |φ' r * β r l| * M_bound :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM r l) (abs_nonneg _)
      _ = (∑ r : Fin R, ∑ l : Fin (m r), |φ' r * β r l|) * M_bound := by
          simp_rw [← Finset.sum_mul]

/-- Controlled gap insertion on label register `Fin L × d`: applies `Q l` on branch `l`
    whenever `gap l = r`, and identity otherwise. -/
def ctrlGapUnitary {R L : ℕ} (gap : Fin L → Fin R) (Q : Fin L → Matrix d d ℂ) (r : Fin R) :
    Matrix (Fin L × d) (Fin L × d) ℂ :=
  blkDiagMat (fun l => if gap l = r then Q l else 1)

/-- Single-sweep suffix compilation unitary on `Fin L × d` (`app_gradients.tex:137-148`):
    undoes the full gate product `(G_0 ⋯ G_{R-1})†` once, then sweeps forward applying each `G_r`
    followed by `ctrlGapUnitary gap Q r` at gap `r`. -/
def singleSweepUnitary {R L : ℕ} (G : Fin R → Matrix d d ℂ) (gap : Fin L → Fin R)
    (Q : Fin L → Matrix d d ℂ) : Matrix (Fin L × d) (Fin L × d) ℂ :=
  let fwd : Matrix (Fin L × d) (Fin L × d) ℂ :=
    (List.ofFn fun r : Fin R =>
      ctrlGapUnitary gap Q r * ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ G r)).prod
  let undo : Matrix (Fin L × d) (Fin L × d) ℂ :=
    (1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ (List.ofFn G).prodᴴ
  fwd * undo

/-- **Single-Sweep Suffix Compilation Identity & Gate Bound (`app_gradients.tex:137-148`):**
    1. `singleSweepUnitary G gap Q` is unitary whenever all `G r` and `Q l` are unitary.
    2. It is block-diagonal in the label register `Fin L`, and on branch `l` its data block equals
       EXACTLY `W (gap l) * Q l * (W (gap l))†` where `W r = (G_0 ⋯ G_{r-1})` is the suffix after
       gap `r` (all gates at positions `≥ gap l` cancel their inverses!).
    3. Gate count bound: `Ξ = 2 * s_* + ∑ l, (wt l + 2 * (⌈log₂(max 2 L)⌉ + 1))`
       (two passes of `s_* = ∑ r, gateCost r` plus one label-controlled word insertion per `l`). -/
theorem single_sweep_suffix_compile {R L : ℕ} (G : Fin R → Matrix d d ℂ)
    (hG : ∀ r : Fin R, G r ∈ Matrix.unitaryGroup d ℂ)
    (gap : Fin L → Fin R) (Q : Fin L → Matrix d d ℂ)
    (hQ : ∀ l : Fin L, Q l ∈ Matrix.unitaryGroup d ℂ)
    (gateCost : Fin R → ℕ) (wt : Fin L → ℕ) :
    let W : Fin R → Matrix d d ℂ := fun r => ((List.ofFn G).take r.val).prod
    let U := singleSweepUnitary G gap Q
    U ∈ Matrix.unitaryGroup (Fin L × d) ℂ ∧
    (∀ l₁ l₂ : Fin L, ∀ x y : d,
      U (l₁, x) (l₂, y) = if l₁ = l₂ then (W (gap l₁) * Q l₁ * (W (gap l₁))ᴴ) x y else 0) ∧
    (2 * (∑ r : Fin R, gateCost r) + ∑ l : Fin L, (wt l + 2 * (Nat.clog 2 (max 2 L) + 1)) =
      2 * (∑ r : Fin R, gateCost r) + ∑ l : Fin L, wt l + 2 * L * (Nat.clog 2 (max 2 L) + 1)) := by
  intro W U
  have hctrl_blk : ∀ r : Fin R,
      ctrlGapUnitary gap Q r * ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ G r) =
      blkDiagMat (fun l => (if gap l = r then Q l else 1) * G r) := by
    intro r
    have h2 : ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ G r) = blkDiagMat (fun _ : Fin L => G r) := by
      ext ⟨l₁, x⟩ ⟨l₂, y⟩
      by_cases h : l₁ = l₂ <;> simp [blkDiagMat, Matrix.kroneckerMap_apply, h]
    rw [ctrlGapUnitary, h2, blkDiagMat_mul]
  have hundo_blk : ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ (List.ofFn G).prodᴴ) =
      blkDiagMat (fun _ : Fin L => (List.ofFn G).prodᴴ) := by
    ext ⟨l₁, x⟩ ⟨l₂, y⟩
    by_cases h : l₁ = l₂ <;> simp [blkDiagMat, Matrix.kroneckerMap_apply, h]
  have hU_blk : U = blkDiagMat (fun l => W (gap l) * Q l * (W (gap l))ᴴ) := by
    dsimp only [U, singleSweepUnitary]
    have hfwd : (List.ofFn fun r : Fin R =>
          ctrlGapUnitary gap Q r * ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ G r)).prod =
        blkDiagMat (fun l => (List.ofFn fun r : Fin R => (if gap l = r then Q l else 1) * G r).prod) := by
      have hmap : (List.ofFn fun r : Fin R =>
            ctrlGapUnitary gap Q r * ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ G r)) =
          (List.ofFn fun r : Fin R => fun l : Fin L => (if gap l = r then Q l else 1) * G r).map blkDiagMat := by
        rw [List.map_ofFn]
        congr 1; funext r; exact hctrl_blk r
      rw [hmap, blkDiagMat_list_prod]
      congr 1; funext l
      rw [List.map_ofFn]; rfl
    rw [hfwd, hundo_blk, blkDiagMat_mul]
    congr 1
    funext l
    set r0 := gap l
    let F : Fin R → Matrix d d ℂ := fun r => (if r0 = r then Q l else 1) * G r
    have hsplit_F : (List.ofFn F).prod =
        ((List.ofFn G).take r0.val).prod * (Q l * G r0) * ((List.ofFn G).drop (r0.val + 1)).prod := by
      have htake : (List.ofFn F).take r0.val = (List.ofFn G).take r0.val := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_take, List.getElem_ofFn, F]
          have hlt : i < r0.val := by simp [List.length_take] at hi1; omega
          have hne : r0 ≠ ⟨i, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      have hdrop : (List.ofFn F).drop (r0.val + 1) = (List.ofFn G).drop (r0.val + 1) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_drop, List.getElem_ofFn, F]
          have hltR : r0.val + 1 + i < R := by simp [List.length_drop] at hi1; omega
          have hne : r0 ≠ ⟨r0.val + 1 + i, hltR⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      have hfull : List.ofFn F = (List.ofFn F).take r0.val ++ F r0 :: (List.ofFn F).drop (r0.val + 1) := by
        have h1 := List.take_append_drop r0.val (List.ofFn F)
        have h2 : (List.ofFn F).drop r0.val = F r0 :: (List.ofFn F).drop (r0.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp)]
          simp
        rw [← h2]; exact h1.symm
      rw [hfull, htake, hdrop, List.prod_append, List.prod_cons]
      simp [F, Matrix.mul_assoc]
    have hsplit_G : (List.ofFn G).prod =
        ((List.ofFn G).take r0.val).prod * (G r0 * ((List.ofFn G).drop (r0.val + 1)).prod) := by
      have h1 := List.take_append_drop r0.val (List.ofFn G)
      have h2 : (List.ofFn G).drop r0.val = G r0 :: (List.ofFn G).drop (r0.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]
        simp
      conv_lhs => rw [← h1, h2]
      rw [List.prod_append, List.prod_cons]
    let Rtail : Matrix d d ℂ := G r0 * ((List.ofFn G).drop (r0.val + 1)).prod
    have hRtail_u : Rtail ∈ Matrix.unitaryGroup d ℂ := by
      refine Submonoid.mul_mem _ (hG r0) (list_prod_mem_unitary _ fun M hM => ?_)
      have hM' := List.mem_of_mem_drop hM
      rw [List.mem_ofFn] at hM'
      rcases hM' with ⟨k, rfl⟩
      exact hG k
    have hRR : Rtail * Rtailᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp hRtail_u
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [hsplit_F, hsplit_G, Matrix.conjTranspose_mul]
    dsimp only [W]
    calc ((List.ofFn G).take r0.val).prod * (Q l * G r0) * ((List.ofFn G).drop (r0.val + 1)).prod *
            (Rtailᴴ * ((List.ofFn G).take r0.val).prodᴴ)
        = ((List.ofFn G).take r0.val).prod * Q l * (Rtail * Rtailᴴ) *
            ((List.ofFn G).take r0.val).prodᴴ := by
          dsimp only [Rtail]; simp only [Matrix.mul_assoc]
      _ = ((List.ofFn G).take r0.val).prod * Q l * ((List.ofFn G).take r0.val).prodᴴ := by
          rw [hRR, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU_blk]
    refine blkDiagMat_mem_unitary _ fun l => ?_
    have hW_u : W (gap l) ∈ Matrix.unitaryGroup d ℂ :=
      list_prod_mem_unitary _ fun M hM => by
        have hM' := List.mem_of_mem_take hM
        rw [List.mem_ofFn] at hM'
        rcases hM' with ⟨k, rfl⟩
        exact hG k
    have hWdag_u : (W (gap l))ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have h := (Matrix.mem_unitaryGroup_iff').mp hW_u
      rwa [Matrix.star_eq_conjTranspose] at h
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hW_u (hQ l)) hWdag_u
  · intro l₁ l₂ x y
    rw [hU_blk]; rfl
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

end GradientIdentities

/-! ## Section 2: Interior Excitation-Circuit Reduction & Fermionic Swap Sign Cancellation
(`app_interior.tex`) -/

section InteriorExcitationCircuits

/-- Computational basis ket `|x₀⟩` on a finite type `α`. -/
def ketBasis {α : Type} [Fintype α] [DecidableEq α] (x₀ : α) : Ket α where
  vec := fun x => if x = x₀ then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp

/-- Single-qubit `|0⟩` ket. -/
def ketZero : Ket Qubit := ketBasis 0

/-- Controlled unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ W` on `Qubit × α` (`app_interior.tex:7-8`). -/
def ctrlOnOne {α : Type} [DecidableEq α] (W : Matrix α α ℂ) :
    Matrix (Qubit × α) (Qubit × α) ℂ :=
  blkDiagMat (fun b : Qubit => if b = 1 then W else 1)

lemma ctrlOnOne_mem_unitary {α : Type} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) :
    ctrlOnOne W ∈ Matrix.unitaryGroup (Qubit × α) ℂ :=
  blkDiagMat_mem_unitary _ fun b => by
    fin_cases b
    · exact Submonoid.one_mem _
    · exact hW

/-- Single-qubit Pauli `X`, `Y`, `Z` as `HermitianMat Qubit ℂ`. -/
def qubitXHerm : HermitianMat Qubit ℂ := ⟨pauli1Mat .X, pauli1Mat_hermitian .X⟩
def qubitYHerm : HermitianMat Qubit ℂ := ⟨pauli1Mat .Y, pauli1Mat_hermitian .Y⟩
def qubitZHerm : HermitianMat Qubit ℂ := ⟨pauli1Mat .Z, pauli1Mat_hermitian .Z⟩

lemma ketZero_exp_val_Z : (MState.pure ketZero).exp_val qubitZHerm = 1 := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  have h0 : ketZero 0 = 1 := rfl
  have h1 : ketZero 1 = 0 := rfl
  have htr : ((MState.pure ketZero).m * qubitZHerm.mat).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
      qubitZHerm, pauli1Mat, Qubit.Z, Fin.sum_univ_two, Fin.isValue]
    rw [h0, h1]; simp
  rw [htr]; simp

/-- Unitary conjugation commutes with `unitaryEvol`: `U† exp(-i t H) U = exp(-i t (U† H U))`. -/
lemma unitaryEvol_conj {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (H : HermitianMat α ℂ) (t : ℝ) :
    Uᴴ * unitaryEvol H t * U = unitaryEvol (unitaryConjHerm Uᴴ H) t := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix α α ℂ)
  have hUU : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU'U : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  let F : ℝ → Matrix α α ℂ := fun s =>
    (unitaryEvol (unitaryConjHerm Uᴴ H) s)ᴴ * (Uᴴ * unitaryEvol H s * U)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose (unitaryConjHerm Uᴴ H) s
    have h2 := ((hasDerivAt_unitaryEvol H s).const_mul Uᴴ).mul_const U
    refine (h1.mul h2).congr_deriv ?_
    simp only [unitaryConjHerm_mat, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ (unitaryEvol H s * U), hUU, Matrix.one_mul]
    abel
  have hF_const : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 1 := by simp [F, hU'U]
  rw [hF0] at hF_const
  have hmul : unitaryEvol (unitaryConjHerm Uᴴ H) t * F t = Uᴴ * unitaryEvol H t * U := by
    dsimp only [F]
    rw [← Matrix.mul_assoc]
    have hu : unitaryEvol (unitaryConjHerm Uᴴ H) t * (unitaryEvol (unitaryConjHerm Uᴴ H) t)ᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (unitaryConjHerm Uᴴ H) t)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [hu, Matrix.one_mul]
  rw [hF_const, Matrix.mul_one] at hmul
  exact hmul.symm

private def povmAbsorbLeftCopyMat {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    {m k : ℕ} (Λ : POVM (Fin m) (Fin k → a × d)) (α : MState a) (y : Fin m) :
    HermitianMat (Fin k → d) ℂ :=
  ⟨Matrix.of fun x z =>
    ∑ u : Fin k → a, ∑ v : Fin k → a,
      (α ⊗ᴹ^ k).M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)), by
    change (Matrix.of fun x z : Fin k → d =>
        ∑ u : Fin k → a, ∑ v : Fin k → a,
          (α ⊗ᴹ^ k).M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)))ᴴ = _
    ext x z
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hαH : star ((α ⊗ᴹ^ k).M.mat v u) = (α ⊗ᴹ^ k).M.mat u v := by
      have h := congrFun₂ (α ⊗ᴹ^ k).M.H u v
      simpa only [Matrix.conjTranspose_apply] using h
    have hΛH : star ((Λ.mats y).mat (fun i => (u i, z i)) (fun i => (v i, x i))) =
        (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun₂ (Λ.mats y).H (fun i => (v i, x i)) (fun i => (u i, z i))
    rw [hαH, hΛH, mul_comm]⟩

private lemma povmAbsorbLeftCopyMat_mat {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    {m k : ℕ} (Λ : POVM (Fin m) (Fin k → a × d)) (α : MState a) (y : Fin m) :
    (povmAbsorbLeftCopyMat Λ α y).mat = Matrix.of fun x z =>
      ∑ u : Fin k → a, ∑ v : Fin k → a,
        (α ⊗ᴹ^ k).M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) := rfl

/-- Absorb a fixed left ancilla state `α` into a `k`-copy POVM on `a × d`, producing a `k`-copy
    POVM on `d` with identical Born-rule probabilities on `(α ⊗ᴹ ρ) ⊗ᴹ^ k`. -/
def povmAbsorbLeftCopy {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    {m k : ℕ} (Λ : POVM (Fin m) (Fin k → a × d)) (α : MState a) : POVM (Fin m) (Fin k → d) where
  mats := fun y => povmAbsorbLeftCopyMat Λ α y
  nonneg := fun y => by
    rw [HermitianMat.zero_le_iff, povmAbsorbLeftCopyMat_mat]
    set σ := α ⊗ᴹ^ k
    let U := σ.Hermitian.eigenvectorUnitary.val
    let ev := σ.Hermitian.eigenvalues
    have hspec : σ.M.mat = ∑ j : Fin k → a, (ev j : ℂ) •
        Matrix.of (fun u v => U u j * star (U v j)) := by
      have h1 : σ.M.mat = U * Matrix.diagonal (fun j => (ev j : ℂ)) * Uᴴ := by
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, MState.mat_M,
          Matrix.star_eq_conjTranspose] using σ.Hermitian.spectral_theorem
      rw [h1]
      ext u v
      simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hmid : ∀ j : Fin k → a,
          (∑ k' : Fin k → a, U u k' * (if k' = j then (ev k' : ℂ) else 0)) * star (U v j) =
          (ev j : ℂ) * (U u j * star (U v j)) := by
        intro j
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k' _ hk'; simp [hk']
        · simp
      simp_rw [hmid]
    let V : (Fin k → a) → Matrix (Fin k → a × d) (Fin k → d) ℂ := fun j =>
      Matrix.of fun p z => if (fun i => (p i).2) = z then U (fun i => (p i).1) j else 0
    have hdecomp : Matrix.of (fun x z : Fin k → d =>
        ∑ u : Fin k → a, ∑ v : Fin k → a,
          σ.M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i))) =
        ∑ j : Fin k → a, (ev j : ℂ) • ((V j)ᴴ * (Λ.mats y).mat * V j) := by
      ext x z
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hspec]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hswap : ∀ j : Fin k → a,
          ∑ u : Fin k → a, ∑ v : Fin k → a,
            (ev j : ℂ) * (U u j * star (U v j)) *
              (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) =
          (ev j : ℂ) * ((V j)ᴴ * (Λ.mats y).mat * V j) x z := by
        intro j
        let e : (Fin k → a) × (Fin k → d) ≃ (Fin k → a × d) :=
          { toFun := fun p i => (p.1 i, p.2 i)
            invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hV : ((V j)ᴴ * (Λ.mats y).mat * V j) x z =
            ∑ u : Fin k → a, ∑ v : Fin k → a,
              star (U v j) * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) * U u j := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply]
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single z]
          · have heq : (fun i => (e (u, z) i).2) = z := rfl
            simp only [heq, ↓reduceIte]
            rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
            have hinner : ∀ v : Fin k → a,
                ∑ x' : Fin k → d,
                  star (if (fun i => (e (v, x') i).2) = x then U (fun i => (e (v, x') i).1) j else 0) *
                    (Λ.mats y).mat (e (v, x')) (e (u, z)) =
                star (U v j) * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) := by
              intro v
              rw [Finset.sum_eq_single x]
              · have heqx : (fun i => (e (v, x) i).2) = x := rfl
                simp only [heqx, ↓reduceIte]; rfl
              · intro x' _ hx'
                have hne : (fun i => (e (v, x') i).2) ≠ x := fun h => hx' h
                simp only [hne, ↓reduceIte, star_zero, zero_mul]
              · simp
            have hsum_v :
                ∑ v : Fin k → a, ∑ x' : Fin k → d,
                  star (if (fun i => (e (v, x') i).2) = x then U (fun i => (e (v, x') i).1) j else 0) *
                    (Λ.mats y).mat (e (v, x')) (e (u, z)) =
                ∑ v : Fin k → a, star (U v j) * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) :=
              Finset.sum_congr rfl fun v _ => hinner v
            rw [hsum_v, Finset.sum_mul]
            rfl
          · intro z' _ hz'
            have hne : (fun i => (e (u, z') i).2) ≠ z := fun h => hz' h
            simp only [hne, ↓reduceIte, mul_zero]
          · simp
        rw [hV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [← Finset.sum_comm]
      have hcomm2 :
          ∑ u : Fin k → a, ∑ v : Fin k → a,
            ∑ j : Fin k → a,
              (ev j : ℂ) * (U u j * star (U v j)) *
                (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) =
          ∑ j : Fin k → a, ∑ u : Fin k → a, ∑ v : Fin k → a,
            (ev j : ℂ) * (U u j * star (U v j)) *
              (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) := by
        calc ∑ u, ∑ v, ∑ j, (ev j : ℂ) * (U u j * star (U v j)) *
                (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i))
            = ∑ u, ∑ j, ∑ v, (ev j : ℂ) * (U u j * star (U v j)) *
                (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ u, ∑ v, (ev j : ℂ) * (U u j * star (U v j)) *
                (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) :=
              Finset.sum_comm
      rw [hcomm2]
      exact Finset.sum_congr rfl fun j _ => hswap j
    rw [hdecomp]
    refine Finset.sum_induction _ (fun M : Matrix (Fin k → d) (Fin k → d) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun j _ => ?_
    have hE : (Λ.mats y).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg y)
    have hev : 0 ≤ ev j := σ.psd.eigenvalues_nonneg j
    have hsm : ((ev j : ℂ) • ((V j)ᴴ * (Λ.mats y).mat * V j)) =
        (ev j : ℝ) • ((V j)ᴴ * (Λ.mats y).mat * V j) := by
      ext x z; simp [Complex.real_smul]
    rw [hsm]
    exact (hE.conjTranspose_mul_mul_same (V j)).smul hev
  normalized := by
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext x z
    simp only [Matrix.sum_apply, povmAbsorbLeftCopyMat_mat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin k → a,
        ∑ y : Fin m, ∑ v : Fin k → a,
          (α ⊗ᴹ^ k).M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) =
        (α ⊗ᴹ^ k).M.mat u u * (if x = z then 1 else 0) := by
      intro u
      rw [Finset.sum_comm]
      have hnorm : ∀ v : Fin k → a,
          ∑ y : Fin m, (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) =
          if v = u ∧ x = z then 1 else 0 := by
        intro v
        have h1 : (∑ y : Fin m, (Λ.mats y).mat) = (1 : Matrix (Fin k → a × d) (Fin k → a × d) ℂ) := by
          rw [← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one]
        have h2 := congrFun₂ h1 (fun i => (v i, x i)) (fun i => (u i, z i))
        simp only [Matrix.sum_apply, Matrix.one_apply] at h2
        rw [h2]
        have hiff : ((fun i => (v i, x i)) = (fun i => (u i, z i))) ↔ (v = u ∧ x = z) :=
          ⟨fun h => ⟨funext fun i => congrArg Prod.fst (congrFun h i),
                     funext fun i => congrArg Prod.snd (congrFun h i)⟩,
           fun ⟨hv, hx⟩ => by subst hv; subst hx; rfl⟩
        simp [hiff]
      have hstep : ∀ v : Fin k → a,
          ∑ y : Fin m, (α ⊗ᴹ^ k).M.mat u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) =
          (α ⊗ᴹ^ k).M.mat u v * (if v = u ∧ x = z then 1 else 0) := by
        intro v; rw [← Finset.mul_sum, hnorm v]
      simp_rw [hstep]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv; simp [hv]
      · simp
    simp_rw [hinner, ← Finset.sum_mul]
    have htr : ∑ u : Fin k → a, (α ⊗ᴹ^ k).M.mat u u = 1 := by
      change ∑ u : Fin k → a, (α ⊗ᴹ^ k).m u u = 1
      have h := (α ⊗ᴹ^ k).tr'
      simpa [Matrix.trace, Matrix.diag_apply] using h
    rw [htr, one_mul]

lemma povmAbsorbLeftCopy_measure {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    {m k : ℕ} (Λ : POVM (Fin m) (Fin k → a × d)) (α : MState a) (ρ : MState d) :
    (povmAbsorbLeftCopy Λ α).measure (ρ ⊗ᴹ^ k) = Λ.measure ((α ⊗ᴹ ρ) ⊗ᴹ^ k) := by
  ext y
  change (⟪(povmAbsorbLeftCopy Λ α).mats y, (ρ ⊗ᴹ^ k).M⟫ : ℝ) =
    (⟪Λ.mats y, ((α ⊗ᴹ ρ) ⊗ᴹ^ k).M⟫ : ℝ)
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    RCLike.re_to_complex, MState.mat_M, MState.mat_M]
  congr 1
  let e : (Fin k → a) × (Fin k → d) ≃ (Fin k → a × d) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hprod_m : ∀ u v x z,
      ((α ⊗ᴹ ρ) ⊗ᴹ^ k).m (fun i => (u i, z i)) (fun i => (v i, x i)) =
      (α ⊗ᴹ^ k).m u v * (ρ ⊗ᴹ^ k).m z x := by
    intro u v x z
    change (∏ i : Fin k, (α ⊗ᴹ ρ).m (u i, z i) (v i, x i)) =
      (∏ i : Fin k, α.m (u i) (v i)) * (∏ i : Fin k, ρ.m (z i) (x i))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ((α.M.kronecker ρ.M).mat) (u i, z i) (v i, x i) = α.m (u i) (v i) * ρ.m (z i) (x i)
    rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, povmAbsorbLeftCopy,
    povmAbsorbLeftCopyMat_mat, Matrix.of_apply, MState.mat_M]
  conv_rhs =>
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hrhs :
      ∑ v : Fin k → a, ∑ x : Fin k → d,
        ∑ p : Fin k → a × d,
          (Λ.mats y).mat (e (v, x)) p * ((α ⊗ᴹ ρ) ⊗ᴹ^ k).m p (e (v, x)) =
      ∑ x : Fin k → d, ∑ z : Fin k → d,
        (∑ u : Fin k → a, ∑ v : Fin k → a,
          (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i))) *
        (ρ ⊗ᴹ^ k).m z x := by
    have hinner : ∀ (v : Fin k → a) (x : Fin k → d),
        ∑ p : Fin k → a × d,
          (Λ.mats y).mat (e (v, x)) p * ((α ⊗ᴹ ρ) ⊗ᴹ^ k).m p (e (v, x)) =
        ∑ u : Fin k → a, ∑ z : Fin k → d,
          (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
            (ρ ⊗ᴹ^ k).m z x := by
      intro v x
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      change (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
          ((α ⊗ᴹ ρ) ⊗ᴹ^ k).m (fun i => (u i, z i)) (fun i => (v i, x i)) = _
      rw [hprod_m u v x z]; ring
    simp_rw [hinner]
    calc ∑ v, ∑ x, ∑ u, ∑ z,
            (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
              (ρ ⊗ᴹ^ k).m z x
        = ∑ x, ∑ v, ∑ u, ∑ z,
            (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
              (ρ ⊗ᴹ^ k).m z x := Finset.sum_comm
      _ = ∑ x, ∑ z, ∑ u, ∑ v,
            (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
              (ρ ⊗ᴹ^ k).m z x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ v, ∑ u, ∑ z,
                  (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
                    (ρ ⊗ᴹ^ k).m z x
              = ∑ u, ∑ v, ∑ z,
                  (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
                    (ρ ⊗ᴹ^ k).m z x := Finset.sum_comm
            _ = ∑ u, ∑ z, ∑ v,
                  (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
                    (ρ ⊗ᴹ^ k).m z x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ z, ∑ u, ∑ v,
                  (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i)) *
                    (ρ ⊗ᴹ^ k).m z x := Finset.sum_comm
      _ = ∑ x, ∑ z,
            (∑ u, ∑ v,
              (α ⊗ᴹ^ k).m u v * (Λ.mats y).mat (fun i => (v i, x i)) (fun i => (u i, z i))) *
            (ρ ⊗ᴹ^ k).m z x := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          simp_rw [Finset.sum_mul]
  exact hrhs.symm

/-- Lift any batch-`B` protocol on `a × d` to a batch-`B` protocol on `d` by attaching a clean
    ancilla state `α` to every supplied copy (`app_interior.tex:19-20`). -/
def protocolAbsorbLeft {a d Out : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    {B : ℕ} : AdaptiveBatchProtocol (a × d) Out B → MState a → AdaptiveBatchProtocol d Out B
  | .halt out, _ => .halt out
  | .step k hk m hm Λ next, α =>
      .step k hk m hm (povmAbsorbLeftCopy Λ α) (fun y => protocolAbsorbLeft (next y) α)

lemma protocolAbsorbLeft_law_and_copies {a d Out : Type}
    [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d] {B : ℕ}
    (prot : AdaptiveBatchProtocol (a × d) Out B) (α : MState a) (ρ : MState d) :
    (∀ (E : Out → Prop) [DecidablePred E],
      probEvent ((protocolAbsorbLeft prot α).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (α ⊗ᴹ ρ)))
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t))) ∧
    (protocolAbsorbLeft prot α).expectedCopies ρ = prot.expectedCopies (α ⊗ᴹ ρ) := by
  induction prot with
  | halt out =>
      refine ⟨fun E _ => ?_, ?_⟩
      · rfl
      · simp [protocolAbsorbLeft, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | step k hk m hm Λ next ih =>
      have hmeas : (povmAbsorbLeftCopy Λ α).measure (ρ ⊗ᴹ^ k) = Λ.measure ((α ⊗ᴹ ρ) ⊗ᴹ^ k) :=
        povmAbsorbLeftCopy_measure Λ α ρ
      refine ⟨fun E _ => ?_, ?_⟩
      · have hstep : ∀ {α' : Type} [Fintype α'] [DecidableEq α']
            (k' : ℕ) (hk' : k' ≤ B) (m' : ℕ) (hm' : 0 < m')
            (Λ' : POVM (Fin m') (Fin k' → α')) (nxt : Fin m' → AdaptiveBatchProtocol α' Out B)
            (σ : MState α'),
            probEvent ((AdaptiveBatchProtocol.step k' hk' m' hm' Λ' nxt).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply σ))
              (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
            probExpect (Λ'.measure (σ ⊗ᴹ^ k')) (fun y =>
              probEvent ((nxt y).transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
                (fun t => E (AdaptiveBatchProtocol.transcriptOut t))) := by
          intro α' _ _ k' hk' m' hm' Λ' nxt σ
          rw [probEvent_eq_expect]
          unfold probExpect
          rw [AdaptiveBatchProtocol.sum_transcript_step]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only
          rw [probEvent_eq_expect]
          unfold probExpect
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          change ((Λ'.measure (σ ⊗ᴹ^ k') y : ℝ) * ((nxt y).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply σ) t : ℝ)) *
              (if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) =
            (Λ'.measure (σ ⊗ᴹ^ k') y : ℝ) * (((nxt y).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply σ) t : ℝ) *
              (if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0))
          exact mul_assoc _ _ _
        have hL := hstep k hk m hm (povmAbsorbLeftCopy Λ α)
          (fun y => protocolAbsorbLeft (next y) α) ρ
        have hR := hstep k hk m hm Λ next (α ⊗ᴹ ρ)
        calc probEvent ((protocolAbsorbLeft (AdaptiveBatchProtocol.step k hk m hm Λ next) α).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
            = probExpect ((povmAbsorbLeftCopy Λ α).measure (ρ ⊗ᴹ^ k)) (fun y =>
                probEvent ((protocolAbsorbLeft (next y) α).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply ρ))
                (fun t => E (AdaptiveBatchProtocol.transcriptOut t))) := hL
          _ = probExpect (Λ.measure ((α ⊗ᴹ ρ) ⊗ᴹ^ k)) (fun y =>
                probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply (α ⊗ᴹ ρ)))
                  (fun t => E (AdaptiveBatchProtocol.transcriptOut t))) := by
              rw [hmeas]
              unfold probExpect
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only
              rw [(ih y).1 E]
          _ = _ := hR.symm
      · dsimp only [protocolAbsorbLeft]
        rw [AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step,
          AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step]
        change (k : ℝ) + probExpect ((povmAbsorbLeftCopy Λ α).measure (ρ ⊗ᴹ^ k))
            (fun y => (protocolAbsorbLeft (next y) α).expectedCopies ρ) =
          (k : ℝ) + probExpect (Λ.measure ((α ⊗ᴹ ρ) ⊗ᴹ^ k))
            (fun y => (next y).expectedCopies (α ⊗ᴹ ρ))
        rw [hmeas]
        congr 1
        unfold probExpect
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only
        rw [(ih y).2]

/-- **Batch-Preserving Reverse Reduction (`app_interior.tex:4-20`, `[Abbas23, Thm. 12]`):**
    Given Hermitian zero blocks `O_j = ⟨0^a| V_j |0^a⟩` of unitaries `V_j` on `a × d`, let
    `C_j = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V_j`, `U(θ) = ∏_j C_j† e^{-i θ_j Y_0 / 2} C_j`, `H = X_0 ⊗ I`,
    and clean-ancilla input `ρ̃ = |0⟩⟨0|_0 ⊗ |0^a⟩⟨0^a| ⊗ ρ`. Then:
    1. At `θ = 0`, `U(0) = I` (all blocks cancel).
    2. `(i/2) [C_j† (Y_0 ⊗ I) C_j, X_0 ⊗ I] = Z_0 ⊗ ((V_j + V_j†) / 2)`.
    3. For every `j` and `ρ`, `∂_j E|_{θ=0} = Tr(ρ O_j)`.
    4. Any batch-`B` protocol on trial copies of `ρ̃` transfers via `protocolAbsorbLeft` to a
       batch-`B` protocol on `ρ` with identical outcome probabilities and expected copy count. -/
theorem reverse_batch_preserving_reduction {M : ℕ} {a d : Type}
    [Fintype a] [DecidableEq a] [Zero a] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix (a × d) (a × d) ℂ)
    (hV : ∀ j : Fin M, V j ∈ Matrix.unitaryGroup (a × d) ℂ)
    (O : Fin M → HermitianMat d ℂ)
    (hO : ∀ j : Fin M, zeroBlock (V j) = (O j).mat) :
    let C : Fin M → Matrix (Qubit × (a × d)) (Qubit × (a × d)) ℂ := fun j => ctrlOnOne (V j)
    let Y0 : HermitianMat (Qubit × (a × d)) ℂ := qubitYHerm.kronecker 1
    let X0 : HermitianMat (Qubit × (a × d)) ℂ := qubitXHerm.kronecker 1
    let U : (Fin M → ℝ) → Matrix (Qubit × (a × d)) (Qubit × (a × d)) ℂ := fun θ =>
      (List.ofFn fun j : Fin M => (C j)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0) (θ j) * C j).prod
    let hU : ∀ θ, U θ ∈ Matrix.unitaryGroup (Qubit × (a × d)) ℂ := fun θ =>
      list_prod_mem_unitary _ fun W hW => by
        rw [List.mem_ofFn] at hW; rcases hW with ⟨j, rfl⟩
        have hCj : C j ∈ Matrix.unitaryGroup (Qubit × (a × d)) ℂ := ctrlOnOne_mem_unitary (hV j)
        have hCjd : (C j)ᴴ ∈ Matrix.unitaryGroup (Qubit × (a × d)) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          have h := (Matrix.mem_unitaryGroup_iff').mp hCj
          rwa [Matrix.star_eq_conjTranspose] at h
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hCjd (unitaryEvol_unitary _ _)) hCj
    let cleanAnc : MState (Qubit × a) := MState.pure ketZero ⊗ᴹ MState.pure (ketBasis (0 : a))
    let eAssoc : (Qubit × (a × d)) ≃ ((Qubit × a) × d) := (Equiv.prodAssoc Qubit a d).symm
    let liftState : MState d → MState (Qubit × (a × d)) :=
      fun ρ => (cleanAnc ⊗ᴹ ρ).relabel eAssoc
    U 0 = 1 ∧
    (∀ j : Fin M,
      (hermCommutator (unitaryConjHerm (C j)ᴴ Y0) X0).mat =
        qubitZHerm.mat ⊗ₖ ((1 / 2 : ℂ) • (V j + (V j)ᴴ))) ∧
    (∀ (j : Fin M) (ρ : MState d),
      HasDerivAt
        (fun t : ℝ =>
          (unitaryConjState (U (Function.update 0 j t)) (hU _) (liftState ρ)).exp_val X0)
        (ρ.exp_val (O j)) 0) ∧
    (∀ {Out : Type} {B : ℕ} (prot : AdaptiveBatchProtocol ((Qubit × a) × d) Out B) (ρ : MState d),
      (∀ (E : Out → Prop) [DecidablePred E],
        probEvent ((protocolAbsorbLeft prot cleanAnc).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
        probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply (cleanAnc ⊗ᴹ ρ)))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))) ∧
      (protocolAbsorbLeft prot cleanAnc).expectedCopies ρ = prot.expectedCopies (cleanAnc ⊗ᴹ ρ)) := by
  intro C Y0 X0 U hU cleanAnc eAssoc liftState
  have hCC : ∀ j : Fin M, (C j)ᴴ * C j = 1 := fun j => by
    have h := (Matrix.mem_unitaryGroup_iff').mp (ctrlOnOne_mem_unitary (hV j))
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    have h1 : (List.ofFn fun j : Fin M => (C j)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0) (0 : ℝ) * C j) =
        List.replicate M (1 : Matrix (Qubit × (a × d)) (Qubit × (a × d)) ℂ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hiM : i < M := by simpa using hi1
        simp [unitaryEvol_zero, hCC ⟨i, hiM⟩]
    change (List.ofFn fun j : Fin M => (C j)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0) (0 : ℝ) * C j).prod = 1
    rw [h1, List.prod_replicate, one_pow]
  have hcomm : ∀ j : Fin M,
      (hermCommutator (unitaryConjHerm (C j)ᴴ Y0) X0).mat =
        qubitZHerm.mat ⊗ₖ ((1 / 2 : ℂ) • (V j + (V j)ᴴ)) := by
    intro j
    have hCYC : (unitaryConjHerm (C j)ᴴ Y0).mat =
        Matrix.of fun (p q : Qubit × (a × d)) =>
          if p.1 = 0 ∧ q.1 = 1 then (-Complex.I) • V j p.2 q.2
          else if p.1 = 1 ∧ q.1 = 0 then Complex.I • (V j)ᴴ p.2 q.2
          else 0 := by
      ext ⟨b₁, x⟩ ⟨b₂, y⟩
      simp only [unitaryConjHerm_mat, Matrix.conjTranspose_conjTranspose, Y0,
        HermitianMat.kronecker_mat, Matrix.mul_apply, Matrix.of_apply, C, ctrlOnOne,
        blkDiagMat_conjTranspose]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ b : Qubit, ∑ z : a × d,
          (∑ p : Qubit × (a × d),
            blkDiagMat (fun c : Qubit => (if c = 1 then V j else 1)ᴴ) (b₁, x) p *
              (qubitYHerm.mat ⊗ₖ (1 : Matrix (a × d) (a × d) ℂ)) p (b, z)) *
            blkDiagMat (fun c : Qubit => if c = 1 then V j else 1) (b, z) (b₂, y) =
          if b = b₂ then
            qubitYHerm.mat b₁ b₂ *
              (((if b₁ = 1 then V j else 1)ᴴ * (if b₂ = 1 then V j else 1)) x y)
          else 0 := by
        intro b
        by_cases hbb : b = b₂
        · subst hbb
          simp only [↓reduceIte]
          have hinner : ∀ z : a × d,
              (∑ p : Qubit × (a × d),
                blkDiagMat (fun c : Qubit => (if c = 1 then V j else 1)ᴴ) (b₁, x) p *
                  (qubitYHerm.mat ⊗ₖ (1 : Matrix (a × d) (a × d) ℂ)) p (b, z)) =
              ((if b₁ = 1 then V j else 1)ᴴ x z) * qubitYHerm.mat b₁ b := by
            intro z
            rw [Finset.sum_eq_single (b₁, z)]
            · simp [blkDiagMat, Matrix.kroneckerMap_apply]
            · intro ⟨c, w⟩ _ hcw
              by_cases hc : b₁ = c
              · subst hc
                have hw : w ≠ z := fun h => hcw (Prod.ext rfl h)
                simp [blkDiagMat, Matrix.kroneckerMap_apply, hw]
              · simp [blkDiagMat, hc]
            · simp
          simp_rw [hinner]
          simp only [blkDiagMat, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        · simp only [hbb, ↓reduceIte]
          refine Finset.sum_eq_zero fun z _ => ?_
          simp [blkDiagMat, hbb]
      refine (Finset.sum_congr rfl fun b _ => h1 b).trans ?_
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte]
        fin_cases b₁ <;> fin_cases b₂ <;>
          simp [qubitYHerm, pauli1Mat, Qubit.Y]
      · intro b _ hb; simp [hb]
      · simp
    ext ⟨b₁, x⟩ ⟨b₂, y⟩
    simp only [hermCommutator_mat, hCYC, X0, HermitianMat.kronecker_mat, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [qubitXHerm, qubitZHerm, pauli1Mat, Qubit.X, Qubit.Z,
        Matrix.add_apply, Matrix.one_apply] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring
  refine ⟨hU0, hcomm, ?_, fun prot ρ => protocolAbsorbLeft_law_and_copies prot cleanAnc ρ⟩
  intro j ρ
  have hU_single : ∀ t : ℝ,
      U (Function.update 0 j t) =
        unitaryEvol ((1 / 2 : ℝ) • unitaryConjHerm (C j)ᴴ Y0) t := by
    intro t
    have hL : (List.ofFn fun k : Fin M => (C k)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0)
          (Function.update (0 : Fin M → ℝ) j t k) * C k) =
        List.replicate j.val (1 : Matrix _ _ ℂ) ++
        ((C j)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0) t * C j) ::
        List.replicate (M - 1 - j.val) (1 : Matrix _ _ ℂ) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hiM : i < M := by simpa using hi1
        simp only [List.getElem_ofFn]
        by_cases hlt : i < j.val
        · have hne : (⟨i, hiM⟩ : Fin M) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [Function.update, hne, unitaryEvol_zero, hCC]
        · by_cases heq : i = j.val
          · have hij : (⟨i, hiM⟩ : Fin M) = j := Fin.ext heq
            rw [List.getElem_append_right (by simp; omega)]
            simp [heq, Function.update]
          · have hgt : j.val < i := by omega
            have hne : (⟨i, hiM⟩ : Fin M) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate]
            have hcons : ∀ (n : ℕ) (hn : n < M - j.val), 0 < n →
                ((C j)ᴴ * unitaryEvol ((1 / 2 : ℝ) • Y0) t * C j ::
                  List.replicate (M - 1 - j.val) 1)[n]'(by simp; omega) = 1 := by
              intro n hn hpos
              cases n with
              | zero => omega
              | succ r => simp [List.getElem_cons_succ, List.getElem_replicate]
            rw [hcons (i - j.val) (by omega) (by omega)]
            simp [Function.update, hne, unitaryEvol_zero, hCC]
    dsimp only [U]
    rw [hL, List.prod_append, List.prod_cons, List.prod_replicate, List.prod_replicate,
      one_pow, one_pow, Matrix.one_mul, Matrix.mul_one]
    rw [unitaryEvol_conj (C j) (ctrlOnOne_mem_unitary (hV j))]
    congr 1
    apply HermitianMat.ext_iff.mpr
    simp [unitaryConjHerm_mat, HermitianMat.mat_smul]
  have hswap := (grad_swap_identity X0 (liftState ρ) (unitaryConjHerm (C j)ᴴ Y0)).1
  have hfun_eq : (fun t : ℝ =>
        (unitaryConjState (U (Function.update 0 j t)) (hU _) (liftState ρ)).exp_val X0) =
      (fun t : ℝ =>
        (unitaryConjState (unitaryEvol ((1 / 2 : ℝ) • unitaryConjHerm (C j)ᴴ Y0) t)
          (unitaryEvol_unitary _ t) (liftState ρ)).exp_val X0) := by
    funext t
    simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      unitaryConjState_m, hU_single t]
  rw [hfun_eq]
  refine hswap.congr_deriv ?_
  unfold gradDir
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, hcomm j]
  have hlift_m : (liftState ρ).m =
      (MState.pure ketZero).m ⊗ₖ ((MState.pure (ketBasis (0 : a))).m ⊗ₖ ρ.m) := by
    dsimp only [liftState]
    rw [MState.relabel_m]
    ext ⟨b₁, ⟨a₁, x₁⟩⟩ ⟨b₂, ⟨a₂, x₂⟩⟩
    simp only [Matrix.submatrix_apply, eAssoc]
    change ((cleanAnc.M.kronecker ρ.M).mat) ((b₁, a₁), x₁) ((b₂, a₂), x₂) = _
    simp only [cleanAnc, MState.prod, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
      MState.mat_M]
    ring
  rw [hlift_m, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have hZ : ((MState.pure ketZero).m * qubitZHerm.mat).trace = 1 := by
    have h := ketZero_exp_val_Z
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M] at h
    rw [← MState.mat_M, trace_mul_hermitian_eq_ofReal_re (MState.pure ketZero).M qubitZHerm]
    simp [MState.mat_M, h]
  rw [hZ, one_mul]
  have htr_ad : (((MState.pure (ketBasis (0 : a))).m ⊗ₖ ρ.m) *
        ((1 / 2 : ℂ) • (V j + (V j)ᴴ))).trace =
      (ρ.m * (O j).mat).trace := by
    have hV_half : zeroBlock ((1 / 2 : ℂ) • (V j + (V j)ᴴ)) = (O j).mat := by
      ext x y
      simp only [zeroBlock_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : V j (0, x) (0, y) = (O j).mat x y := congrFun₂ (hO j) x y
      have h2 : (V j)ᴴ (0, x) (0, y) = (O j).mat x y := by
        change star (V j (0, y) (0, x)) = (O j).mat x y
        rw [show V j (0, y) (0, x) = (O j).mat y x from congrFun₂ (hO j) y x]
        simpa [Matrix.conjTranspose_apply] using congrFun₂ (O j).H x y
      rw [h1, h2]; ring
    have hkb : ∀ a' : a, (ketBasis (0 : a)) a' = if a' = 0 then (1 : ℂ) else 0 := fun _ => rfl
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      MState.pure_apply, hkb, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : a)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (0 : a)]
      · simp only [↓reduceIte, map_one, one_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        exact congrFun₂ hV_half y x
      · intro a' _ ha'; refine Finset.sum_eq_zero fun y _ => ?_; simp [ha']
      · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a'' _ =>
        Finset.sum_eq_zero fun y _ => ?_
      simp [ha']
    · simp
  rw [htr_ad, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]

/-! ### Dual-Rail Fermionic Encoding, Excitation Gates & Cross-Pair Swap Sign Cancellation -/

/-- Occupied mode `i_r = 2 r` of dual-rail pair `r : Fin m`. -/
def occMode (m : ℕ) (r : Fin m) : Fin (2 * m) := ⟨2 * r.val, by omega⟩

/-- Virtual mode `a_r = 2 r + 1` of dual-rail pair `r : Fin m`. -/
def virMode (m : ℕ) (r : Fin m) : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩

/-- The occupied spin-orbital index of pair `r` encoding logical bit `b ∈ {0, 1}`:
    `0 ↦ i_r` (reference occupied), `1 ↦ a_r` (excited virtual). -/
def pairOccMode (m : ℕ) (r : Fin m) (b : Qubit) : Fin (2 * m) :=
  if b = 0 then occMode m r else virMode m r

/-- Dual-rail code embedding `QubitVec m → QubitVec (2 * m)` at exact half filling (`m` particles):
    logical `0` maps to `(1, 0)` on `(i_r, a_r)` and logical `1` maps to `(0, 1)`. -/
def dualRailCode (m : ℕ) (x : QubitVec m) : QubitVec (2 * m) :=
  fun k =>
    if k.val % 2 = 0 then 1 - x ⟨k.val / 2, by omega⟩
    else x ⟨k.val / 2, by omega⟩

lemma dualRailCode_occ (m : ℕ) (x : QubitVec m) (r : Fin m) :
    dualRailCode m x (occMode m r) = 1 - x r := by
  simp [dualRailCode, occMode]

lemma dualRailCode_vir (m : ℕ) (x : QubitVec m) (r : Fin m) :
    dualRailCode m x (virMode m r) = x r := by
  have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * r.val + 1) / 2 = r.val := by omega
  simp [dualRailCode, virMode, h2]

lemma dualRailCode_injective (m : ℕ) : Function.Injective (dualRailCode m) := by
  intro x y h
  funext r
  have := congrFun h (virMode m r)
  simpa [dualRailCode_vir] using this

lemma dualRailCode_half_filling (m : ℕ) (x : QubitVec m) :
    ∑ k : Fin (2 * m), (dualRailCode m x k).val = m := by
  let e : (Fin m × Fin 2) ≃ Fin (2 * m) :=
    { toFun := fun ⟨r, b⟩ => ⟨2 * r.val + b.val, by omega⟩
      invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨r, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hpair : ∀ r : Fin m, ∑ b : Fin 2, (dualRailCode m x (e (r, b))).val = 1 := by
    intro r
    rw [Fin.sum_univ_two]
    have h0 : e (r, 0) = occMode m r := Fin.ext (by simp [e, occMode])
    have h1 : e (r, 1) = virMode m r := Fin.ext (by simp [e, virMode])
    rw [h0, h1, dualRailCode_occ, dualRailCode_vir]
    have hbit : ∀ b : Qubit, ((1 - b : Qubit).val + b.val) = 1 := by decide
    exact hbit (x r)
  simp_rw [hpair]
  simp

/-- Dual-rail code isometry `V_code : ℂ^{2^m} → ℂ^{2^{2m}}`. -/
def dualRailIsometry (m : ℕ) : Matrix (QubitVec (2 * m)) (QubitVec m) ℂ :=
  Matrix.of fun y x => if y = dualRailCode m x then 1 else 0

lemma dualRailIsometry_isometry (m : ℕ) :
    (dualRailIsometry m)ᴴ * dualRailIsometry m = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dualRailIsometry, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (dualRailCode m x)]
  · simp [dualRailCode_injective m |>.eq_iff]
  · intro y _ hy; simp [hy]
  · simp

/-- Basis vector `|dualRailCode m x⟩` in `QubitVec (2 * m) → ℂ`. -/
def dualRailBasisVec (m : ℕ) (x : QubitVec m) : QubitVec (2 * m) → ℂ :=
  fun y => if y = dualRailCode m x then 1 else 0

/-- Jordan-Wigner parity sign on modes `< j`. -/
def jwSign {n : ℕ} (j : Fin n) (y : QubitVec n) : ℂ :=
  ∏ i : Fin n, if i.val < j.val then (if y i = 0 then (1 : ℂ) else -1) else 1

private lemma qubit_eq_zero_or_one (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma fermiAnn_apply (n : ℕ) (j : Fin n) (x y : QubitVec n) :
    fermiAnn n j x y =
      if (∀ i : Fin n, i ≠ j → x i = y i) ∧ x j = 0 ∧ y j = 1 then jwSign j y else 0 := by
  let a0 : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  let a1 : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
  have hmaj_other : ∀ i : Fin n, i ≠ j →
      majoranaPauli n a0 i = majoranaPauli n a1 i ∧
      majoranaPauli n a0 i = (if i.val < j.val then Pauli1.Z else Pauli1.I) := by
    intro i hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h0 : a0.val / 2 = j.val := by dsimp [a0]; omega
    have h1 : a1.val / 2 = j.val := by dsimp [a1]; omega
    simp [majoranaPauli, h0, h1, hne]
  have hmaj_j0 : majoranaPauli n a0 j = Pauli1.X := by
    have h0 : a0.val / 2 = j.val := by dsimp [a0]; omega
    have hm0 : a0.val % 2 = 0 := by dsimp [a0]; omega
    simp [majoranaPauli, h0, hm0]
  have hmaj_j1 : majoranaPauli n a1 j = Pauli1.Y := by
    have h1 : a1.val / 2 = j.val := by dsimp [a1]; omega
    have hm1 : a1.val % 2 ≠ 0 := by dsimp [a1]; omega
    simp [majoranaPauli, h1, hm1]
  change (1 / 2 : ℂ) * (pauliMat (majoranaPauli n a0) x y +
      Complex.I * pauliMat (majoranaPauli n a1) x y) = _
  simp only [pauliMat_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hmaj_j0, hmaj_j1]
  have hprod_eq :
      (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a1 i) (x i) (y i)) =
      (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 i) (x i) (y i)) :=
    Finset.prod_congr rfl fun i hi => by rw [(hmaj_other i (Finset.mem_erase.mp hi).1).1]
  rw [hprod_eq]
  have hfact : (1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) *
        (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 i) (x i) (y i)) +
      Complex.I * (pauli1Mat .Y (x j) (y j) *
        (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 i) (x i) (y i)))) =
      ((1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) + Complex.I * pauli1Mat .Y (x j) (y j))) *
        (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 i) (x i) (y i)) := by ring
  rw [hfact]
  have hxy : (1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) + Complex.I * pauli1Mat .Y (x j) (y j)) =
      if x j = 0 ∧ y j = 1 then 1 else 0 := by
    rcases qubit_eq_zero_or_one (x j) with hx | hx <;>
      rcases qubit_eq_zero_or_one (y j) with hy | hy <;>
      simp [hx, hy, pauli1Mat, Qubit.X, Qubit.Y]
    norm_num
  rw [hxy]
  by_cases hother : ∀ i : Fin n, i ≠ j → x i = y i
  · have hprod_sign :
        (∏ i ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 i) (x i) (y i)) = jwSign j y := by
      unfold jwSign
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [(hmaj_other i hij).2, hother i hij]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, pauli1Mat, Qubit.Z]
        rcases qubit_eq_zero_or_one (y i) with hy | hy <;> simp [hy]
      · simp [hlt, pauli1Mat]
    rw [hprod_sign]
    by_cases hj : x j = 0 ∧ y j = 1
    · rw [ite_eq_left_iff.mpr (fun hn => (hn hj).elim),
          ite_eq_left_iff.mpr (fun hn => (hn ⟨hother, hj⟩).elim), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => (hj h).elim),
          ite_eq_right_iff.mpr (fun h => (hj h.2).elim), zero_mul]
  · simp only [hother, false_and, ↓reduceIte]
    push Not at hother
    rcases hother with ⟨i, hij, hne⟩
    have hzero : (∏ k ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 k) (x k) (y k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
      rw [(hmaj_other i hij).2]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, pauli1Mat, Qubit.Z]
        rcases qubit_eq_zero_or_one (x i) with hx | hx <;>
          rcases qubit_eq_zero_or_one (y i) with hy | hy <;> simp_all
      · simp [hlt, pauli1Mat, hne]
    rw [hzero, mul_zero]

lemma fermiCre_apply (n : ℕ) (j : Fin n) (x y : QubitVec n) :
    fermiCre n j x y =
      if (∀ i : Fin n, i ≠ j → x i = y i) ∧ x j = 1 ∧ y j = 0 then jwSign j y else 0 := by
  change star (fermiAnn n j y x) = _
  rw [fermiAnn_apply]
  have hiff : ((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 0 ∧ x j = 1) ↔
      ((∀ i : Fin n, i ≠ j → x i = y i) ∧ x j = 1 ∧ y j = 0) :=
    ⟨fun ⟨h, h1, h2⟩ => ⟨fun i hi => (h i hi).symm, h2, h1⟩,
     fun ⟨h, h1, h2⟩ => ⟨fun i hi => (h i hi).symm, h2, h1⟩⟩
  by_cases h : (∀ i : Fin n, i ≠ j → x i = y i) ∧ x j = 1 ∧ y j = 0
  · rw [ite_eq_left_iff.mpr fun hn => (hn (hiff.mpr h)).elim, ite_eq_left_iff.mpr fun hn => (hn h).elim]
    unfold jwSign
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hlt : i.val < j.val
    · have hij : i ≠ j := fun heq => by subst heq; omega
      rw [h.1 i hij]
      by_cases hy : y i = 0 <;> simp [hlt, hy]
    · simp [hlt]
  · rw [ite_eq_right_iff.mpr fun hc => (h (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc => (h hc).elim, star_zero]

lemma fermiAnn_mulVec_vac (n : ℕ) (j : Fin n) :
    fermiAnn n j *ᵥ (fun x : QubitVec n => if x = 0 then (1 : ℂ) else 0) = 0 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [Finset.sum_eq_single (0 : QubitVec n)]
  · simp [fermiAnn_apply]
  · intro y _ hy; simp [hy]
  · simp

lemma fermiCre_mulVec_basis_of_lt_zero (n : ℕ) (j : Fin n) (y : QubitVec n)
    (hzero : ∀ i : Fin n, i.val ≤ j.val → y i = 0) :
    fermiCre n j *ᵥ (fun z : QubitVec n => if z = y then (1 : ℂ) else 0) =
      (fun x : QubitVec n => if x = Function.update y j 1 then (1 : ℂ) else 0) := by
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, mul_one, fermiCre_apply]
    have hyj : y j = 0 := hzero j le_rfl
    have hsign : jwSign j y = 1 := by
      unfold jwSign
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hlt : i.val < j.val
      · simp [hlt, hzero i hlt.le]
      · simp [hlt]
    rw [hsign]
    have hiff : ((∀ i : Fin n, i ≠ j → x i = y i) ∧ x j = 1 ∧ y j = 0) ↔
        x = Function.update y j 1 := by
      constructor
      · rintro ⟨ho, hx, _⟩
        funext i
        by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi, ho i hi]
      · rintro rfl
        exact ⟨fun i hi => by simp [Function.update, hi], by simp, hyj⟩
    simp [hiff]
  · intro z _ hz; simp [hz]
  · simp

/-- Occupied-to-virtual pair transition operator `T_r = a_{a_r}† a_{i_r}` (`app_interior.tex:39`). -/
def dualRailPairT (m : ℕ) (r : Fin m) : Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  fermiCre (2 * m) (virMode m r) * fermiAnn (2 * m) (occMode m r)

/-- Single excitation generator `S_r = T_r - T_r†` on dual-rail pair `r` (`app_interior.tex:43`). -/
def dualRailSingleS (m : ℕ) (r : Fin m) : Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  dualRailPairT m r - (dualRailPairT m r)ᴴ

/-- Double excitation generator `D_{rs} = T_r T_s - (T_r T_s)†` on pairs `r, s` (`app_interior.tex:44`). -/
def dualRailDoubleD (m : ℕ) (r s : Fin m) : Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  dualRailPairT m r * dualRailPairT m s - (dualRailPairT m r * dualRailPairT m s)ᴴ

/-- Two-qubit Pauli string acting as `p` on qubit `r`, `q` on qubit `s`, and `I` elsewhere. -/
def twoQubitPauli {n : ℕ} (r : Fin n) (p : Pauli1) (s : Fin n) (q : Pauli1) : PauliString n :=
  fun k => if k = r then p else if k = s then q else .I

lemma dualRailPairT_apply (m : ℕ) (r : Fin m) (x y : QubitVec (2 * m)) :
    dualRailPairT m r x y =
      if (∀ k : Fin (2 * m), k ≠ occMode m r ∧ k ≠ virMode m r → x k = y k) ∧
         x (occMode m r) = 0 ∧ y (occMode m r) = 1 ∧
         x (virMode m r) = 1 ∧ y (virMode m r) = 0 then 1 else 0 := by
  let z0 : QubitVec (2 * m) := Function.update y (occMode m r) 0
  have hne_ov : occMode m r ≠ virMode m r := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this
  unfold dualRailPairT
  rw [Matrix.mul_apply, Finset.sum_eq_single z0]
  · rw [fermiCre_apply, fermiAnn_apply]
    have hiff :
        (((∀ i, i ≠ virMode m r → x i = z0 i) ∧ x (virMode m r) = 1 ∧ z0 (virMode m r) = 0) ∧
         ((∀ i, i ≠ occMode m r → z0 i = y i) ∧ z0 (occMode m r) = 0 ∧ y (occMode m r) = 1)) ↔
        ((∀ k, k ≠ occMode m r ∧ k ≠ virMode m r → x k = y k) ∧
          x (occMode m r) = 0 ∧ y (occMode m r) = 1 ∧
          x (virMode m r) = 1 ∧ y (virMode m r) = 0) := by
      constructor
      · rintro ⟨⟨hx, hxv, hzv⟩, ⟨_, _, hyo⟩⟩
        refine ⟨fun k ⟨hko, hkv⟩ => ?_, ?_, hyo, hxv, ?_⟩
        · rw [hx k hkv]; simp [z0, hko]
        · rw [hx (occMode m r) hne_ov]; simp [z0]
        · simpa [z0, hne_ov.symm] using hzv
      · rintro ⟨hother, hxo, hyo, hxv, hyv⟩
        refine ⟨⟨fun i hi => ?_, hxv, ?_⟩, ⟨fun i hi => by simp [z0, hi], by simp [z0], hyo⟩⟩
        · by_cases ho : i = occMode m r
          · subst ho; simp [z0, hxo]
          · simp [z0, ho, hother i ⟨ho, hi⟩]
        · simp [z0, hne_ov.symm, hyv]
    by_cases h : (∀ k, k ≠ occMode m r ∧ k ≠ virMode m r → x k = y k) ∧
        x (occMode m r) = 0 ∧ y (occMode m r) = 1 ∧
        x (virMode m r) = 1 ∧ y (virMode m r) = 0
    · have h12 := hiff.mpr h
      rw [ite_eq_left_iff.mpr fun hn => (hn h12.1).elim,
          ite_eq_left_iff.mpr fun hn => (hn h12.2).elim,
          ite_eq_left_iff.mpr fun hn => (hn h).elim]
      unfold jwSign
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hlt1 : i.val < (occMode m r).val
      · have hlt2 : i.val < (virMode m r).val := by simp [occMode, virMode] at hlt1 ⊢; omega
        have hi_ne : i ≠ occMode m r := fun hc => by subst hc; omega
        have hzi : z0 i = y i := by simp [z0, hi_ne]
        rw [hzi]
        by_cases hyi : y i = 0 <;> simp [hlt1, hlt2, hyi]
      · by_cases heq : i = occMode m r
        · subst heq
          have hlt2 : (occMode m r).val < (virMode m r).val := by simp [occMode, virMode]
          simp [hlt2, z0]
        · have hlt2 : ¬ i.val < (virMode m r).val := by
            have hne : i.val ≠ (occMode m r).val := fun hc => heq (Fin.ext hc)
            simp [occMode, virMode] at hlt1 hne ⊢; omega
          simp [hlt1, hlt2]
    · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
      by_cases h1 : (∀ i, i ≠ virMode m r → x i = z0 i) ∧ x (virMode m r) = 1 ∧ z0 (virMode m r) = 0
      · have h2 : ¬ ((∀ i, i ≠ occMode m r → z0 i = y i) ∧ z0 (occMode m r) = 0 ∧ y (occMode m r) = 1) :=
          fun hc => h (hiff.mp ⟨h1, hc⟩)
        simp [h1, h2]
      · simp [h1]
  · intro z _ hz
    rw [fermiAnn_apply]
    have hnot : ¬ ((∀ i, i ≠ occMode m r → z i = y i) ∧ z (occMode m r) = 0 ∧ y (occMode m r) = 1) := by
      rintro ⟨ho, hzo, _⟩
      apply hz
      funext i
      by_cases hi : i = occMode m r
      · subst hi; simp [z0, hzo]
      · simp [z0, hi, ho i hi]
    simp [hnot]
  · simp

lemma dualRailPairT_intertwine (m : ℕ) (r : Fin m) :
    dualRailPairT m r * dualRailIsometry m =
      dualRailIsometry m *
        ((1 / 2 : ℂ) • (pauliMat (singleQubitPauli r .X) - Complex.I • pauliMat (singleQubitPauli r .Y))) := by
  ext y x
  simp only [Matrix.mul_apply, dualRailIsometry, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (dualRailCode m x)]
  · simp only [↓reduceIte, mul_one, dualRailPairT_apply]
    have hxy_entry : ∀ x' : QubitVec m,
        ((1 / 2 : ℂ) * (pauliMat (singleQubitPauli r .X) x' x -
          Complex.I * pauliMat (singleQubitPauli r .Y) x' x)) =
        if (∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 1 ∧ x r = 0 then 1 else 0 := by
      intro x'
      simp only [pauliMat_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hother : ∀ (p : Pauli1),
          (∏ j ∈ Finset.univ.erase r, pauli1Mat (singleQubitPauli r p j) (x' j) (x j)) =
          if ∀ j : Fin m, j ≠ r → x' j = x j then 1 else 0 := by
        intro p
        by_cases ho : ∀ j : Fin m, j ≠ r → x' j = x j
        · rw [ite_eq_left_iff.mpr fun hn => (hn ho).elim]
          refine Finset.prod_eq_one fun j hj => ?_
          have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
          simp [singleQubitPauli, hjr, pauli1Mat, Matrix.one_apply, ho j hjr]
        · rw [ite_eq_right_iff.mpr fun hc => (ho hc).elim]
          push Not at ho; rcases ho with ⟨j, hjr, hne⟩
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j⟩) ?_
          simp [singleQubitPauli, hjr, pauli1Mat, hne]
      rw [hother .X, hother .Y]
      simp only [singleQubitPauli, ↓reduceIte]
      by_cases ho : ∀ j : Fin m, j ≠ r → x' j = x j
      · have hite : (if ∀ j : Fin m, j ≠ r → x' j = x j then (1 : ℂ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hn => (hn ho).elim
        rw [hite, mul_one, mul_one]
        have hcond : ((∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 1 ∧ x r = 0) ↔
            (x' r = 1 ∧ x r = 0) := ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
        rw [if_congr hcond rfl rfl]
        rcases qubit_eq_zero_or_one (x' r) with hx' | hx' <;>
          rcases qubit_eq_zero_or_one (x r) with hx | hx <;>
          simp [hx', hx, pauli1Mat, Qubit.X, Qubit.Y]
        norm_num
      · simp [ho]
    simp_rw [hxy_entry]
    let x1 : QubitVec m := Function.update x r 1
    rw [Finset.sum_eq_single x1]
    · have h1_iff : ((∀ j : Fin m, j ≠ r → x1 j = x j) ∧ x1 r = 1 ∧ x r = 0) ↔ x r = 0 :=
        ⟨fun h => h.2.2, fun h => ⟨fun j hj => by simp [x1, hj], by simp [x1], h⟩⟩
      simp only [h1_iff]
      have hcode_iff :
          ((∀ k : Fin (2 * m), k ≠ occMode m r ∧ k ≠ virMode m r → y k = dualRailCode m x k) ∧
            y (occMode m r) = 0 ∧ dualRailCode m x (occMode m r) = 1 ∧
            y (virMode m r) = 1 ∧ dualRailCode m x (virMode m r) = 0) ↔
          (y = dualRailCode m x1 ∧ x r = 0) := by
        rw [dualRailCode_occ, dualRailCode_vir]
        constructor
        · rintro ⟨ho, hyo, _, hyv, hxr⟩
          refine ⟨funext fun k => ?_, hxr⟩
          by_cases hk1 : k = occMode m r
          · subst hk1; rw [hyo, dualRailCode_occ]; simp [x1]
          · by_cases hk2 : k = virMode m r
            · subst hk2; rw [hyv, dualRailCode_vir]; simp [x1]
            · rw [ho k ⟨hk1, hk2⟩]
              have hkr : (⟨k.val / 2, by omega⟩ : Fin m) ≠ r := by
                intro heq
                have hval := congrArg Fin.val heq; dsimp at hval
                by_cases hev : k.val % 2 = 0
                · exact hk1 (Fin.ext (by simp [occMode]; omega))
                · exact hk2 (Fin.ext (by simp [virMode]; omega))
              simp [dualRailCode, x1, hkr]
        · rintro ⟨rfl, hxr⟩
          refine ⟨fun k ⟨hk1, hk2⟩ => ?_, ?_, by simp [hxr], ?_, hxr⟩
          · have hkr : (⟨k.val / 2, by omega⟩ : Fin m) ≠ r := by
              intro heq
              have hval := congrArg Fin.val heq; dsimp at hval
              by_cases hev : k.val % 2 = 0
              · exact hk1 (Fin.ext (by simp [occMode]; omega))
              · exact hk2 (Fin.ext (by simp [virMode]; omega))
            simp [dualRailCode, x1, hkr]
          · rw [dualRailCode_occ]; simp [x1]
          · rw [dualRailCode_vir]; simp [x1]
      rw [if_congr hcode_iff rfl rfl]
      by_cases hy : y = dualRailCode m x1 <;> by_cases hx : x r = 0 <;> simp [hy, hx]
    · intro x' _ hx'
      have hnot : ¬ ((∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 1 ∧ x r = 0) := by
        rintro ⟨ho, hxr, _⟩
        apply hx'; funext j
        by_cases hj : j = r
        · subst hj; simp [x1, hxr]
        · simp [x1, hj, ho j hj]
      simp [hnot]
    · simp
  · intro z _ hz; simp [hz]
  · simp

lemma dualRailPairT_adj_intertwine (m : ℕ) (r : Fin m) :
    (dualRailPairT m r)ᴴ * dualRailIsometry m =
      dualRailIsometry m *
        ((1 / 2 : ℂ) • (pauliMat (singleQubitPauli r .X) + Complex.I • pauliMat (singleQubitPauli r .Y))) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dualRailIsometry, Matrix.of_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (dualRailCode m x)]
  · simp only [↓reduceIte, mul_one, dualRailPairT_apply]
    have hxy_entry : ∀ x' : QubitVec m,
        ((1 / 2 : ℂ) * (pauliMat (singleQubitPauli r .X) x' x +
          Complex.I * pauliMat (singleQubitPauli r .Y) x' x)) =
        if (∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 0 ∧ x r = 1 then 1 else 0 := by
      intro x'
      simp only [pauliMat_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hother : ∀ (p : Pauli1),
          (∏ j ∈ Finset.univ.erase r, pauli1Mat (singleQubitPauli r p j) (x' j) (x j)) =
          if ∀ j : Fin m, j ≠ r → x' j = x j then 1 else 0 := by
        intro p
        by_cases ho : ∀ j : Fin m, j ≠ r → x' j = x j
        · rw [ite_eq_left_iff.mpr fun hn => (hn ho).elim]
          refine Finset.prod_eq_one fun j hj => ?_
          have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
          simp [singleQubitPauli, hjr, pauli1Mat, Matrix.one_apply, ho j hjr]
        · rw [ite_eq_right_iff.mpr fun hc => (ho hc).elim]
          push Not at ho; rcases ho with ⟨j, hjr, hne⟩
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j⟩) ?_
          simp [singleQubitPauli, hjr, pauli1Mat, hne]
      rw [hother .X, hother .Y]
      simp only [singleQubitPauli, ↓reduceIte]
      by_cases ho : ∀ j : Fin m, j ≠ r → x' j = x j
      · have hite : (if ∀ j : Fin m, j ≠ r → x' j = x j then (1 : ℂ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hn => (hn ho).elim
        rw [hite, mul_one, mul_one]
        have hcond : ((∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 0 ∧ x r = 1) ↔
            (x' r = 0 ∧ x r = 1) := ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩
        rw [if_congr hcond rfl rfl]
        rcases qubit_eq_zero_or_one (x' r) with hx' | hx' <;>
          rcases qubit_eq_zero_or_one (x r) with hx | hx <;>
          simp [hx', hx, pauli1Mat, Qubit.X, Qubit.Y]
        norm_num
      · simp [ho]
    simp_rw [hxy_entry]
    let x0 : QubitVec m := Function.update x r 0
    rw [Finset.sum_eq_single x0]
    · have h0_iff : ((∀ j : Fin m, j ≠ r → x0 j = x j) ∧ x0 r = 0 ∧ x r = 1) ↔ x r = 1 :=
        ⟨fun h => h.2.2, fun h => ⟨fun j hj => by simp [x0, hj], by simp [x0], h⟩⟩
      simp only [h0_iff]
      have hcode_iff :
          ((∀ k : Fin (2 * m), k ≠ occMode m r ∧ k ≠ virMode m r → dualRailCode m x k = y k) ∧
            dualRailCode m x (occMode m r) = 0 ∧ y (occMode m r) = 1 ∧
            dualRailCode m x (virMode m r) = 1 ∧ y (virMode m r) = 0) ↔
          (y = dualRailCode m x0 ∧ x r = 1) := by
        rw [dualRailCode_occ, dualRailCode_vir]
        constructor
        · rintro ⟨ho, _, hyo, hxr, hyv⟩
          refine ⟨funext fun k => ?_, hxr⟩
          by_cases hk1 : k = occMode m r
          · subst hk1; rw [hyo, dualRailCode_occ]; simp [x0]
          · by_cases hk2 : k = virMode m r
            · subst hk2; rw [hyv, dualRailCode_vir]; simp [x0]
            · rw [← ho k ⟨hk1, hk2⟩]
              have hkr : (⟨k.val / 2, by omega⟩ : Fin m) ≠ r := by
                intro heq
                have hval := congrArg Fin.val heq; dsimp at hval
                by_cases hev : k.val % 2 = 0
                · exact hk1 (Fin.ext (by simp [occMode]; omega))
                · exact hk2 (Fin.ext (by simp [virMode]; omega))
              simp [dualRailCode, x0, hkr]
        · rintro ⟨rfl, hxr⟩
          refine ⟨fun k ⟨hk1, hk2⟩ => ?_, by simp [hxr], ?_, hxr, ?_⟩
          · have hkr : (⟨k.val / 2, by omega⟩ : Fin m) ≠ r := by
              intro heq
              have hval := congrArg Fin.val heq; dsimp at hval
              by_cases hev : k.val % 2 = 0
              · exact hk1 (Fin.ext (by simp [occMode]; omega))
              · exact hk2 (Fin.ext (by simp [virMode]; omega))
            simp [dualRailCode, x0, hkr]
          · rw [dualRailCode_occ]; simp [x0]
          · rw [dualRailCode_vir]; simp [x0]
      rw [if_congr hcode_iff rfl rfl]
      by_cases hy : y = dualRailCode m x0 <;> by_cases hx : x r = 1 <;> simp [hy, hx]
    · intro x' _ hx'
      have hnot : ¬ ((∀ j : Fin m, j ≠ r → x' j = x j) ∧ x' r = 0 ∧ x r = 1) := by
        rintro ⟨ho, hxr, _⟩
        apply hx'; funext j
        by_cases hj : j = r
        · subst hj; simp [x0, hxr]
        · simp [x0, hj, ho j hj]
      simp [hnot]
    · simp
  · intro z _ hz; simp [hz]
  · simp

/-- Intertwining of `unitaryEvol` under any matrix `V`: if `H_big * V = V * H_small`, then
    `unitaryEvol H_big t * V = V * unitaryEvol H_small t`. -/
lemma unitaryEvol_intertwine {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (H₁ : HermitianMat d₁ ℂ) (H₂ : HermitianMat d₂ ℂ) (V : Matrix d₁ d₂ ℂ)
    (hV : H₁.mat * V = V * H₂.mat) (t : ℝ) :
    unitaryEvol H₁ t * V = V * unitaryEvol H₂ t := by
  let _ : NormedAlgebra ℝ (Matrix d₁ d₁ ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d₁ d₁ ℂ)
  let _ : NormedAlgebra ℝ (Matrix d₂ d₂ ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d₂ d₂ ℂ)
  -- Differentiate `F(s) = U₁(s)† * V * U₂(s)` via entrywise product rule.
  have hentry : ∀ (i : d₁) (j : d₂),
      ((unitaryEvol H₁ t)ᴴ * V * unitaryEvol H₂ t) i j = V i j := by
    intro i j
    let f : ℝ → ℂ := fun s => ((unitaryEvol H₁ s)ᴴ * V * unitaryEvol H₂ s) i j
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have h1 : ∀ a b, HasDerivAt (fun u => (unitaryEvol H₁ u)ᴴ a b)
          (((unitaryEvol H₁ s)ᴴ * (Complex.I • H₁.mat)) a b) s := by
        intro a b
        let ev : Matrix d₁ d₁ ℂ →ₗ[ℝ] ℂ :=
          { toFun := fun M => M a b, map_add' := fun _ _ => rfl,
            map_smul' := fun c M => by simp [Complex.real_smul] }
        exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_unitaryEvol_conjTranspose H₁ s)
      have h2 : ∀ a b, HasDerivAt (fun u => unitaryEvol H₂ u a b)
          (((-Complex.I • H₂.mat) * unitaryEvol H₂ s) a b) s := by
        intro a b
        let ev : Matrix d₂ d₂ ℂ →ₗ[ℝ] ℂ :=
          { toFun := fun M => M a b, map_add' := fun _ _ => rfl,
            map_smul' := fun c M => by simp [Complex.real_smul] }
        exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_unitaryEvol H₂ s)
      have hsum : HasDerivAt f
          (∑ k : d₂, ∑ l : d₁,
            ((((unitaryEvol H₁ s)ᴴ * (Complex.I • H₁.mat)) i l * V l k) * unitaryEvol H₂ s k j +
              ((unitaryEvol H₁ s)ᴴ i l * V l k) *
                (((-Complex.I • H₂.mat) * unitaryEvol H₂ s) k j))) s := by
        have hf_eq : f = fun u => ∑ k : d₂, ∑ l : d₁,
            ((unitaryEvol H₁ u)ᴴ i l * V l k) * unitaryEvol H₂ u k j := by
          funext u
          simp only [f, Matrix.mul_apply, Finset.sum_mul]
        rw [hf_eq]
        exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
          ((h1 i l).mul_const (V l k)).mul (h2 k j)
      refine hsum.congr_deriv ?_
      have hmat :
          (∑ k : d₂, ∑ l : d₁,
            ((((unitaryEvol H₁ s)ᴴ * (Complex.I • H₁.mat)) i l * V l k) * unitaryEvol H₂ s k j +
              ((unitaryEvol H₁ s)ᴴ i l * V l k) *
                (((-Complex.I • H₂.mat) * unitaryEvol H₂ s) k j))) =
          ((unitaryEvol H₁ s)ᴴ * (Complex.I • H₁.mat) * V * unitaryEvol H₂ s +
            (unitaryEvol H₁ s)ᴴ * V * ((-Complex.I • H₂.mat) * unitaryEvol H₂ s)) i j := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_mul]
      rw [hmat]
      have hzero : (unitaryEvol H₁ s)ᴴ * (Complex.I • H₁.mat) * V * unitaryEvol H₂ s +
          (unitaryEvol H₁ s)ᴴ * V * ((-Complex.I • H₂.mat) * unitaryEvol H₂ s) = 0 := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc H₁.mat V (unitaryEvol H₂ s), hV, Matrix.mul_assoc]
        abel
      rw [hzero]; rfl
    exact is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0 |>.trans (by simp [f])
  have hF : (unitaryEvol H₁ t)ᴴ * V * unitaryEvol H₂ t = V := Matrix.ext hentry
  have hu : unitaryEvol H₁ t * (unitaryEvol H₁ t)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H₁ t)
    rwa [Matrix.star_eq_conjTranspose] at h
  calc unitaryEvol H₁ t * V
      = unitaryEvol H₁ t * ((unitaryEvol H₁ t)ᴴ * V * unitaryEvol H₂ t) := by rw [hF]
    _ = (unitaryEvol H₁ t * (unitaryEvol H₁ t)ᴴ) * (V * unitaryEvol H₂ t) := by
        simp only [Matrix.mul_assoc]
    _ = V * unitaryEvol H₂ t := by rw [hu, Matrix.one_mul]

/-- Pauli conjugation under an anticommuting Pauli rotation:
    `e^{-i θ P} Q e^{i θ P} = cos(2θ) Q + sin(2θ) (-i P Q)` whenever `P, Q` anticommute. -/
lemma pauli_rot_conj_anticomm {m : ℕ} (P Q : PauliString m) (θ : ℝ)
    (hanti : pauliSymplectic P Q = 1) :
    unitaryEvol (pauliHerm P) θ * pauliMat Q * (unitaryEvol (pauliHerm P) θ)ᴴ =
      (Real.cos (2 * θ) : ℂ) • pauliMat Q +
      (Real.sin (2 * θ) : ℂ) • ((-Complex.I) • (pauliMat P * pauliMat Q)) := by
  have hQP : pauliMat Q * (unitaryEvol (pauliHerm P) θ)ᴴ =
      unitaryEvol (pauliHerm P) θ * pauliMat Q := by
    rw [unitaryEvol_conjTranspose, unitaryEvol_pauli, unitaryEvol_pauli,
      Real.cos_neg, Real.sin_neg]
    have hQP' : pauliMat Q * pauliMat P = -(pauliMat P * pauliMat Q) := by
      have h := pauliMat_anticomm_of_symplectic_one hanti
      rw [h, neg_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hQP']
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.ofReal_neg, smul_eq_mul]
    ring
  rw [Matrix.mul_assoc, hQP, ← Matrix.mul_assoc, ← unitaryEvol_add, ← two_mul,
    unitaryEvol_pauli, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Pauli conjugation under a commuting Pauli rotation leaves `Q` invariant. -/
lemma pauli_rot_conj_comm {m : ℕ} (P Q : PauliString m) (θ : ℝ)
    (hcomm : pauliSymplectic P Q = 0) :
    unitaryEvol (pauliHerm P) θ * pauliMat Q * (unitaryEvol (pauliHerm P) θ)ᴴ = pauliMat Q := by
  have hQP : unitaryEvol (pauliHerm P) θ * pauliMat Q = pauliMat Q * unitaryEvol (pauliHerm P) θ := by
    rw [unitaryEvol_pauli]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, pauliMat_comm_of_symplectic_zero hcomm]
  have hu : unitaryEvol (pauliHerm P) θ * (unitaryEvol (pauliHerm P) θ)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (pauliHerm P) θ)
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [hQP, Matrix.mul_assoc, hu, Matrix.mul_one]

private lemma dualRailSingleS_herm (m : ℕ) (s : Fin m) :
    (Complex.I • dualRailSingleS m s).IsHermitian := by
  unfold dualRailSingleS
  change (Complex.I • (dualRailPairT m s - (dualRailPairT m s)ᴴ))ᴴ =
    Complex.I • (dualRailPairT m s - (dualRailPairT m s)ᴴ)
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
  abel

private lemma dualRailDoubleD_herm (m : ℕ) (r s : Fin m) :
    (Complex.I • dualRailDoubleD m r s).IsHermitian := by
  unfold dualRailDoubleD
  change (Complex.I • (dualRailPairT m r * dualRailPairT m s -
    (dualRailPairT m r * dualRailPairT m s)ᴴ))ᴴ =
    Complex.I • (dualRailPairT m r * dualRailPairT m s -
      (dualRailPairT m r * dualRailPairT m s)ᴴ)
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
  abel

/-- **Dual-Rail Excitation Gates & Compilation Identities (`app_interior.tex:37-53`):**
    On the half-filled dual-rail code `V_code = dualRailIsometry m`:
    1. `S_r = T_r - T_r†` restricts to `-i Y_r`.
    2. For `r ≠ s`, `D_{rs} = T_r T_s - (T_r T_s)†` restricts to `-(i/2)(Y_r X_s + X_r Y_s)`.
    3. Conjugation identity `e^{t D_{rs}} R_s e^{-t D_{rs}} R_s†` (`R_s = e^{π S_s / 2}`) restricts
       to `e^{-i t Y_r X_s}` on the code.
    4. Conjugating `Y_r X_s` by `e^{-π S_s / 4}` gives `Y_r Z_s`, and conjugating `Y_r X_s` by
       `e^{-i π Y_s Z_a / 4}` (for pairwise distinct `r, s, a`) gives `-Y_r Z_s Z_a`. -/
theorem dual_rail_excitation_gates (m : ℕ) :
    (∀ r : Fin m,
      dualRailSingleS m r * dualRailIsometry m =
        dualRailIsometry m * ((-Complex.I) • pauliMat (singleQubitPauli r .Y))) ∧
    (∀ r s : Fin m, r ≠ s →
      dualRailDoubleD m r s * dualRailIsometry m =
        dualRailIsometry m *
          ((-(Complex.I / 2 : ℂ)) •
            (pauliMat (twoQubitPauli r .Y s .X) + pauliMat (twoQubitPauli r .X s .Y)))) ∧
    (∀ (r s : Fin m), r ≠ s → ∀ t : ℝ,
      let Rs := unitaryEvol ⟨Complex.I • dualRailSingleS m s, dualRailSingleS_herm m s⟩ (Real.pi / 2)
      let eD : ℝ → Matrix _ _ ℂ := fun u =>
        unitaryEvol ⟨Complex.I • dualRailDoubleD m r s, dualRailDoubleD_herm m r s⟩ u
      (eD t * Rs * eD (-t) * Rsᴴ) * dualRailIsometry m =
        dualRailIsometry m * unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) t) ∧
    (∀ (r s : Fin m), r ≠ s →
      unitaryEvol (pauliHerm (singleQubitPauli s .Y)) (-(Real.pi / 4)) *
        pauliMat (twoQubitPauli r .Y s .X) *
        (unitaryEvol (pauliHerm (singleQubitPauli s .Y)) (-(Real.pi / 4)))ᴴ =
      pauliMat (twoQubitPauli r .Y s .Z)) ∧
    (∀ (r s a : Fin m), r ≠ s → r ≠ a → s ≠ a →
      unitaryEvol (pauliHerm (twoQubitPauli s .Y a .Z)) (Real.pi / 4) *
        pauliMat (twoQubitPauli r .Y s .X) *
        (unitaryEvol (pauliHerm (twoQubitPauli s .Y a .Z)) (Real.pi / 4))ᴴ =
      -(pauliMat fun k => if k = r then .Y else if k = s then .Z else if k = a then .Z else .I)) := by
  have hS : ∀ r : Fin m,
      dualRailSingleS m r * dualRailIsometry m =
        dualRailIsometry m * ((-Complex.I) • pauliMat (singleQubitPauli r .Y)) := by
    intro r
    unfold dualRailSingleS
    rw [Matrix.sub_mul, dualRailPairT_intertwine, dualRailPairT_adj_intertwine, ← Matrix.mul_sub]
    congr 1
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hmul_disj : ∀ (r s : Fin m) (hrs : r ≠ s) (p q : Pauli1),
      pauliMat (singleQubitPauli r p) * pauliMat (singleQubitPauli s q) =
        pauliMat (twoQubitPauli r p s q) := by
    intro r s hrs p q
    ext x z
    rw [pauliMat_mul_apply, pauliMat_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hkr : k = r
    · subst hkr; simp [singleQubitPauli, twoQubitPauli, hrs, pauli1Mat]
    · by_cases hks : k = s
      · subst hks; simp [singleQubitPauli, twoQubitPauli, hkr, pauli1Mat]
      · simp [singleQubitPauli, twoQubitPauli, hkr, hks, pauli1Mat]
  have hD : ∀ r s : Fin m, r ≠ s →
      dualRailDoubleD m r s * dualRailIsometry m =
        dualRailIsometry m *
          ((-(Complex.I / 2 : ℂ)) •
            (pauliMat (twoQubitPauli r .Y s .X) + pauliMat (twoQubitPauli r .X s .Y))) := by
    intro r s hrs
    unfold dualRailDoubleD
    rw [Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, dualRailPairT_intertwine,
      ← Matrix.mul_assoc, dualRailPairT_intertwine, Matrix.mul_assoc,
      Matrix.mul_assoc (dualRailPairT m s)ᴴ (dualRailPairT m r)ᴴ (dualRailIsometry m),
      dualRailPairT_adj_intertwine m r, ← Matrix.mul_assoc (dualRailPairT m s)ᴴ,
      dualRailPairT_adj_intertwine m s, Matrix.mul_assoc, ← Matrix.mul_sub]
    congr 1
    have hcomm_p : ∀ p q : Pauli1,
        pauliMat (singleQubitPauli s q) * pauliMat (singleQubitPauli r p) =
          pauliMat (twoQubitPauli r p s q) := by
      intro p q
      rw [hmul_disj s r hrs.symm q p]
      congr 1; funext k
      by_cases hkr : k = r
      · subst hkr; simp [twoQubitPauli, hrs]
      · by_cases hks : k = s
        · subst hks; simp [twoQubitPauli, hkr]
        · simp [twoQubitPauli, hkr, hks]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, hmul_disj r s hrs, hcomm_p]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hS, hD, ?_, ?_, ?_⟩
  · intro r s hrs t Rs eD
    let Hs : HermitianMat (QubitVec m) ℂ := pauliHerm (singleQubitPauli s .Y)
    let Hd : HermitianMat (QubitVec m) ℂ :=
      (1 / 2 : ℝ) • (pauliHerm (twoQubitPauli r .Y s .X) + pauliHerm (twoQubitPauli r .X s .Y))
    let HbigS : HermitianMat (QubitVec (2 * m)) ℂ :=
      ⟨Complex.I • dualRailSingleS m s, dualRailSingleS_herm m s⟩
    let HbigD : HermitianMat (QubitVec (2 * m)) ℂ :=
      ⟨Complex.I • dualRailDoubleD m r s, dualRailDoubleD_herm m r s⟩
    have hS_int : HbigS.mat * dualRailIsometry m = dualRailIsometry m * Hs.mat := by
      change (Complex.I • dualRailSingleS m s) * dualRailIsometry m = _
      rw [Matrix.smul_mul, hS s, Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rfl
    have hD_int : HbigD.mat * dualRailIsometry m = dualRailIsometry m * Hd.mat := by
      change (Complex.I • dualRailDoubleD m r s) * dualRailIsometry m = _
      rw [Matrix.smul_mul, hD r s hrs, Matrix.mul_smul, smul_smul, ← Matrix.mul_smul]
      refine congrArg (dualRailIsometry m * ·) ?_
      ext x y
      simp only [Hd, HermitianMat.mat_smul, HermitianMat.mat_add, pauliHerm_mat,
        Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(1 / 2 : ℂ) * (pauliMat (twoQubitPauli r .Y s .X) x y +
        pauliMat (twoQubitPauli r .X s .Y) x y)) * hI2
    have hRs_int : Rs * dualRailIsometry m = dualRailIsometry m * unitaryEvol Hs (Real.pi / 2) :=
      unitaryEvol_intertwine HbigS Hs (dualRailIsometry m) hS_int (Real.pi / 2)
    have hRsd_int : Rsᴴ * dualRailIsometry m = dualRailIsometry m * (unitaryEvol Hs (Real.pi / 2))ᴴ := by
      change (unitaryEvol HbigS (Real.pi / 2))ᴴ * dualRailIsometry m = _
      rw [unitaryEvol_conjTranspose, unitaryEvol_conjTranspose]
      exact unitaryEvol_intertwine HbigS Hs (dualRailIsometry m) hS_int (-(Real.pi / 2))
    have heD_int : ∀ u, eD u * dualRailIsometry m = dualRailIsometry m * unitaryEvol Hd u :=
      fun u => unitaryEvol_intertwine HbigD Hd (dualRailIsometry m) hD_int u
    calc (eD t * Rs * eD (-t) * Rsᴴ) * dualRailIsometry m
        = eD t * (Rs * (eD (-t) * (Rsᴴ * dualRailIsometry m))) := by simp [Matrix.mul_assoc]
      _ = dualRailIsometry m *
            (unitaryEvol Hd t * (unitaryEvol Hs (Real.pi / 2) *
              unitaryEvol Hd (-t) * (unitaryEvol Hs (Real.pi / 2))ᴴ)) := by
          rw [hRsd_int, ← Matrix.mul_assoc (eD (-t)), heD_int (-t), Matrix.mul_assoc,
            ← Matrix.mul_assoc Rs, hRs_int, Matrix.mul_assoc, ← Matrix.mul_assoc (eD t),
            heD_int t]
          simp [Matrix.mul_assoc]
      _ = dualRailIsometry m * unitaryEvol (pauliHerm (twoQubitPauli r .Y s .X)) t := by
          congr 1
          have hRs_eq : unitaryEvol Hs (Real.pi / 2) = (-Complex.I) • pauliMat (singleQubitPauli s .Y) := by
            dsimp only [Hs]
            rw [unitaryEvol_pauli, Real.cos_pi_div_two, Real.sin_pi_div_two]
            simp
          have hconj_Hd : unitaryConjHerm (unitaryEvol Hs (Real.pi / 2)) Hd =
              (1 / 2 : ℝ) • (-pauliHerm (twoQubitPauli r .Y s .X) + pauliHerm (twoQubitPauli r .X s .Y)) := by
            apply HermitianMat.ext_iff.mpr
            rw [unitaryConjHerm_mat, hRs_eq, Matrix.conjTranspose_smul, pauliMat_hermitian]
            have hanti_YX : pauliSymplectic (singleQubitPauli s .Y) (twoQubitPauli r .Y s .X) = 1 := by
              unfold pauliSymplectic
              rw [Finset.sum_eq_single s]
              · simp [singleQubitPauli, twoQubitPauli, hrs.symm, pauli1Symplectic, pauli1X, pauli1Z]
              · intro k _ hks; simp [singleQubitPauli, hks, pauli1Symplectic, pauli1X, pauli1Z]
              · simp
            have hcomm_XY : pauliSymplectic (singleQubitPauli s .Y) (twoQubitPauli r .X s .Y) = 0 := by
              unfold pauliSymplectic
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hks : k = s
              · subst hks
                simp only [singleQubitPauli, twoQubitPauli, hrs.symm, ↓reduceIte]
                decide
              · simp [singleQubitPauli, hks, pauli1Symplectic, pauli1X, pauli1Z]
            have h1 : pauliMat (singleQubitPauli s .Y) * pauliMat (twoQubitPauli r .Y s .X) *
                pauliMat (singleQubitPauli s .Y) = -pauliMat (twoQubitPauli r .Y s .X) := by
              rw [pauliMat_anticomm_of_symplectic_one hanti_YX, Matrix.neg_mul, Matrix.mul_assoc,
                pauliMat_sq_one, Matrix.mul_one]
            have h2 : pauliMat (singleQubitPauli s .Y) * pauliMat (twoQubitPauli r .X s .Y) *
                pauliMat (singleQubitPauli s .Y) = pauliMat (twoQubitPauli r .X s .Y) := by
              rw [pauliMat_comm_of_symplectic_zero hcomm_XY, Matrix.mul_assoc, pauliMat_sq_one,
                Matrix.mul_one]
            have hI : (-Complex.I) * star (-Complex.I) = 1 := by
              simp
            simp only [Hd, HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_neg,
              pauliHerm_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
              h1, h2]
            ext x y
            simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Complex.real_smul,
              Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul]
            linear_combination ((1 / 2 : ℂ) * (-pauliMat (twoQubitPauli r .Y s .X) x y +
              pauliMat (twoQubitPauli r .X s .Y) x y)) * hI
          have hconj_evol : unitaryEvol Hs (Real.pi / 2) * unitaryEvol Hd (-t) *
              (unitaryEvol Hs (Real.pi / 2))ᴴ =
              unitaryEvol (unitaryConjHerm (unitaryEvol Hs (Real.pi / 2)) Hd) (-t) := by
            have h := unitaryEvol_conj (unitaryEvol Hs (Real.pi / 2))ᴴ
              (by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                    Matrix.conjTranspose_conjTranspose]
                  have h' := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary Hs (Real.pi / 2))
                  rwa [Matrix.star_eq_conjTranspose] at h') Hd (-t)
            simpa only [Matrix.conjTranspose_conjTranspose] using h
          rw [hconj_evol, hconj_Hd]
          -- Both terms `Y_r X_s` and `X_r Y_s` commute (`pauliSymplectic = 0`), so exponentials add!
          have hcomm_terms : pauliSymplectic (twoQubitPauli r .Y s .X) (twoQubitPauli r .X s .Y) = 0 := by
            unfold pauliSymplectic
            have hsum : ∑ k : Fin m, pauli1Symplectic (twoQubitPauli r .Y s .X k)
                  (twoQubitPauli r .X s .Y k) =
                pauli1Symplectic .Y .X + pauli1Symplectic .X .Y := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
              have hrest : ∑ k ∈ (Finset.univ.erase r).erase s,
                  pauli1Symplectic (twoQubitPauli r .Y s .X k) (twoQubitPauli r .X s .Y k) = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hks : k ≠ s := (Finset.mem_erase.mp hk).1
                have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [twoQubitPauli, hkr, hks, pauli1Symplectic, pauli1X, pauli1Z]
              rw [hrest, add_zero]
              simp [twoQubitPauli, hrs.symm]
            rw [hsum]; decide
          let P₁ := pauliHerm (twoQubitPauli r .Y s .X)
          let P₂ := pauliHerm (twoQubitPauli r .X s .Y)
          have hP12 : P₁.mat * P₂.mat = P₂.mat * P₁.mat :=
            pauliMat_comm_of_symplectic_zero hcomm_terms
          have hcomm_H : Commute
              ((-Complex.I * (t : ℂ)) • Hd.mat)
              ((-Complex.I * ((-t : ℝ) : ℂ)) • ((1 / 2 : ℝ) • (-P₁ + P₂)).mat) := by
            change Commute ((-Complex.I * (t : ℂ)) • ((1 / 2 : ℝ) • (P₁ + P₂)).mat) _
            simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_neg]
            refine (Commute.smul_left (Commute.smul_right ?_ _) _).smul_left _ |>.smul_right _
            show (P₁.mat + P₂.mat) * (-P₁.mat + P₂.mat) = (-P₁.mat + P₂.mat) * (P₁.mat + P₂.mat)
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, hP12]
            abel
          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec m)
          let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec m)
          let _ : NormedAlgebra ℚ (Matrix (QubitVec m) (QubitVec m) ℂ) :=
            NormedAlgebra.restrictScalars ℚ ℂ (Matrix (QubitVec m) (QubitVec m) ℂ)
          unfold unitaryEvol
          change NormedSpace.exp ((-Complex.I * (t : ℂ)) • Hd.mat) *
              NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • ((1 / 2 : ℝ) • (-P₁ + P₂)).mat) = _
          rw [← NormedSpace.exp_add_of_commute hcomm_H]
          congr 1
          ext x y
          simp only [Hd, P₁, P₂, HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_neg,
            pauliHerm_mat, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
            Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_ofNat, smul_eq_mul]
          ring
  · intro r s hrs
    have hanti : pauliSymplectic (singleQubitPauli s .Y) (twoQubitPauli r .Y s .X) = 1 := by
      unfold pauliSymplectic
      rw [Finset.sum_eq_single s]
      · simp [singleQubitPauli, twoQubitPauli, hrs.symm, pauli1Symplectic, pauli1X, pauli1Z]
      · intro k _ hks; simp [singleQubitPauli, hks, pauli1Symplectic, pauli1X, pauli1Z]
      · simp
    have hmul_YX : pauliMat (singleQubitPauli s .Y) * pauliMat (twoQubitPauli r .Y s .X) =
        (-Complex.I) • pauliMat (twoQubitPauli r .Y s .Z) := by
      ext x z
      rw [pauliMat_mul_apply, Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      have hother : (∏ k ∈ Finset.univ.erase s,
            (pauli1Mat (singleQubitPauli s .Y k) * pauli1Mat (twoQubitPauli r .Y s .X k)) (x k) (z k)) =
          (∏ k ∈ Finset.univ.erase s, pauli1Mat (twoQubitPauli r .Y s .Z k) (x k) (z k)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hks : k ≠ s := (Finset.mem_erase.mp hk).1
        simp [singleQubitPauli, twoQubitPauli, hks, pauli1Mat]
      rw [hother, ← mul_assoc]
      congr 1
      simp only [singleQubitPauli, twoQubitPauli, hrs.symm, ↓reduceIte]
      have hYX1 : pauli1Mat .Y * pauli1Mat .X = (-Complex.I) • pauli1Mat .Z := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun₂ hYX1 (x s) (z s)
    rw [pauli_rot_conj_anticomm _ _ _ hanti, hmul_YX]
    have h2 : 2 * (-(Real.pi / 4)) = -(Real.pi / 2) := by ring
    rw [h2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [smul_smul, Complex.I_mul_I]
  · intro r s a hrs hra hsa
    let P := twoQubitPauli s .Y a .Z
    let Q := twoQubitPauli r .Y s .X
    let R : PauliString m := fun k => if k = r then .Y else if k = s then .Z else if k = a then .Z else .I
    have hanti : pauliSymplectic P Q = 1 := by
      unfold pauliSymplectic
      rw [Finset.sum_eq_single s]
      · simp [P, Q, twoQubitPauli, hrs.symm, pauli1Symplectic, pauli1X, pauli1Z]
      · intro k _ hks
        by_cases hka : k = a
        · subst hka; simp [P, Q, twoQubitPauli, hsa.symm, hra.symm, pauli1Symplectic, pauli1X, pauli1Z]
        · simp [P, Q, twoQubitPauli, hks, hka, pauli1Symplectic, pauli1X, pauli1Z]
      · simp
    have hPQ : pauliMat P * pauliMat Q = (-Complex.I) • pauliMat R := by
      ext x z
      rw [pauliMat_mul_apply, Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      have hother : (∏ k ∈ Finset.univ.erase s, (pauli1Mat (P k) * pauli1Mat (Q k)) (x k) (z k)) =
          (∏ k ∈ Finset.univ.erase s, pauli1Mat (R k) (x k) (z k)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hks : k ≠ s := (Finset.mem_erase.mp hk).1
        by_cases hkr : k = r
        · subst hkr; simp [P, Q, R, twoQubitPauli, hrs, hra, pauli1Mat]
        · by_cases hka : k = a
          · subst hka; simp [P, Q, R, twoQubitPauli, hks, hkr, pauli1Mat]
          · simp [P, Q, R, twoQubitPauli, hks, hkr, hka, pauli1Mat]
      rw [hother, ← mul_assoc]
      congr 1
      simp only [P, Q, R, twoQubitPauli, hrs.symm, ↓reduceIte]
      have hYX1 : pauli1Mat .Y * pauli1Mat .X = (-Complex.I) • pauli1Mat .Z := by
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun₂ hYX1 (x s) (z s)
    change unitaryEvol (pauliHerm P) (Real.pi / 4) * pauliMat Q *
        (unitaryEvol (pauliHerm P) (Real.pi / 4))ᴴ = -pauliMat R
    rw [pauli_rot_conj_anticomm P Q (Real.pi / 4) hanti, hPQ]
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [smul_smul, Complex.I_mul_I]

/-- Skew-Hermitian single-excitation generator `S_{pq} = a_q† a_p - a_p† a_q` between two
    fermionic modes `p, q : Fin n`. -/
def fermiPairGen (n : ℕ) (p q : Fin n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  fermiCre n q * fermiAnn n p - fermiCre n p * fermiAnn n q

/-- Hermitian generator `i S_{pq}` whose `unitaryEvol` equals `exp(θ S_{pq})`. -/
def fermiPairHerm (n : ℕ) (p q : Fin n) : HermitianMat (QubitVec n) ℂ :=
  ⟨Complex.I • fermiPairGen n p q, by
    unfold fermiPairGen
    change (Complex.I • (fermiCre n q * fermiAnn n p - fermiCre n p * fermiAnn n q))ᴴ =
      Complex.I • (fermiCre n q * fermiAnn n p - fermiCre n p * fermiAnn n q)
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      fermiCre, Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
      smul_sub]
    abel⟩

/-- Fermionic single-excitation rotation `exp(θ S_{pq}) = unitaryEvol (i S_{pq}) θ`. -/
def fermiPairExp (n : ℕ) (p q : Fin n) (θ : ℝ) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  unitaryEvol (fermiPairHerm n p q) θ

lemma fermiPairGen_comm_left (n : ℕ) {p q : Fin n} (hpq : p ≠ q) :
    fermiPairGen n p q * fermiCre n p - fermiCre n p * fermiPairGen n p q = fermiCre n q := by
  have hcar_pp : fermiAnn n p * fermiCre n p + fermiCre n p * fermiAnn n p = 1 := by
    simpa [fermiCre] using fermiAnn_cre_anticomm n p p
  have hcar_qp : fermiAnn n q * fermiCre n p + fermiCre n p * fermiAnn n q = 0 := by
    simpa [fermiCre, hpq.symm] using fermiAnn_cre_anticomm n q p
  have hcre_qp : fermiCre n q * fermiCre n p + fermiCre n p * fermiCre n q = 0 := by
    simpa [fermiCre] using fermiCre_anticomm n q p
  have hcre_pp : fermiCre n p * fermiCre n p = 0 := by
    have h : fermiCre n p * fermiCre n p + fermiCre n p * fermiCre n p = 0 := by
      simpa [fermiCre] using fermiCre_anticomm n p p
    have h2 : (2 : ℂ) • (fermiCre n p * fermiCre n p) = 0 := by rwa [two_smul]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 : fermiCre n q * fermiAnn n p * fermiCre n p -
      fermiCre n p * (fermiCre n q * fermiAnn n p) = fermiCre n q := by
    have ha : fermiAnn n p * fermiCre n p = 1 - fermiCre n p * fermiAnn n p :=
      eq_sub_of_add_eq hcar_pp
    have hb : fermiCre n p * fermiCre n q = -(fermiCre n q * fermiCre n p) :=
      eq_neg_of_add_eq_zero_right hcre_qp
    rw [Matrix.mul_assoc, ha, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (fermiCre n p),
      hb, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add, sub_add_cancel]
  have h2 : fermiCre n p * fermiAnn n q * fermiCre n p -
      fermiCre n p * (fermiCre n p * fermiAnn n q) = 0 := by
    have ha : fermiAnn n q * fermiCre n p = -(fermiCre n p * fermiAnn n q) :=
      eq_neg_of_add_eq_zero_left hcar_qp
    have hb : fermiCre n p * (fermiCre n p * fermiAnn n q) = 0 := by
      rw [← Matrix.mul_assoc, hcre_pp, Matrix.zero_mul]
    rw [Matrix.mul_assoc, ha, Matrix.mul_neg, hb, neg_zero, sub_self]
  unfold fermiPairGen
  rw [Matrix.sub_mul, Matrix.mul_sub]
  calc fermiCre n q * fermiAnn n p * fermiCre n p - fermiCre n p * fermiAnn n q * fermiCre n p -
        (fermiCre n p * (fermiCre n q * fermiAnn n p) - fermiCre n p * (fermiCre n p * fermiAnn n q))
      = (fermiCre n q * fermiAnn n p * fermiCre n p - fermiCre n p * (fermiCre n q * fermiAnn n p)) -
        (fermiCre n p * fermiAnn n q * fermiCre n p - fermiCre n p * (fermiCre n p * fermiAnn n q)) := by abel
    _ = fermiCre n q - 0 := by rw [h1, h2]
    _ = fermiCre n q := sub_zero _

lemma fermiPairGen_comm_right (n : ℕ) {p q : Fin n} (hpq : p ≠ q) :
    fermiPairGen n p q * fermiCre n q - fermiCre n q * fermiPairGen n p q = -fermiCre n p := by
  have hflip : fermiPairGen n p q = -fermiPairGen n q p := by
    unfold fermiPairGen; abel
  rw [hflip, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, ← neg_sub,
    fermiPairGen_comm_left n hpq.symm]

lemma fermiPairGen_comm_other (n : ℕ) {p q r : Fin n} (hrp : r ≠ p) (hrq : r ≠ q) :
    fermiPairGen n p q * fermiCre n r - fermiCre n r * fermiPairGen n p q = 0 := by
  have hterm : ∀ (a b : Fin n), r ≠ a → r ≠ b →
      fermiCre n a * fermiAnn n b * fermiCre n r = fermiCre n r * (fermiCre n a * fermiAnn n b) := by
    intro a b hra hrb
    have h1 : fermiAnn n b * fermiCre n r = -(fermiCre n r * fermiAnn n b) :=
      eq_neg_of_add_eq_zero_left (by simpa [fermiCre, hrb.symm] using fermiAnn_cre_anticomm n b r)
    have h2 : fermiCre n a * fermiCre n r = -(fermiCre n r * fermiCre n a) :=
      eq_neg_of_add_eq_zero_left (by simpa [fermiCre] using fermiCre_anticomm n a r)
    rw [Matrix.mul_assoc, h1, Matrix.mul_neg, ← Matrix.mul_assoc, h2, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  unfold fermiPairGen
  rw [Matrix.sub_mul, Matrix.mul_sub, hterm q p hrq hrp, hterm p q hrp hrq, sub_self]

lemma fermiPairExp_conj_left_right (n : ℕ) {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    fermiPairExp n p q θ * fermiCre n p * (fermiPairExp n p q θ)ᴴ =
      (Real.cos θ : ℂ) • fermiCre n p + (Real.sin θ : ℂ) • fermiCre n q ∧
    fermiPairExp n p q θ * fermiCre n q * (fermiPairExp n p q θ)ᴴ =
      (Real.cos θ : ℂ) • fermiCre n q - (Real.sin θ : ℂ) • fermiCre n p := by
  let _ : NormedAlgebra ℝ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
    NormedAlgebra.restrictScalars ℝ ℂ (Matrix (QubitVec n) (QubitVec n) ℂ)
  let H := fermiPairHerm n p q
  let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => unitaryEvol H s
  have hH_mul : (-Complex.I) • H.mat = fermiPairGen n p q := by
    change (-Complex.I) • (Complex.I • fermiPairGen n p q) = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hH_dag : Complex.I • H.mat = -fermiPairGen n p q := by
    change Complex.I • (Complex.I • fermiPairGen n p q) = _
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hU_deriv : ∀ s, HasDerivAt U (fermiPairGen n p q * U s) s := fun s => by
    have h := hasDerivAt_unitaryEvol H s
    rwa [hH_mul] at h
  have hUdag_deriv : ∀ s, HasDerivAt (fun u => (U u)ᴴ) ((U s)ᴴ * (-fermiPairGen n p q)) s := fun s => by
    have h := hasDerivAt_unitaryEvol_conjTranspose H s
    rwa [hH_dag] at h
  have hUU : ∀ s, U s * (U s)ᴴ = 1 := fun s => by
    have h := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hcomm_p := fermiPairGen_comm_left n hpq
  have hcomm_q := fermiPairGen_comm_right n hpq
  constructor
  · let A : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      (Real.cos s : ℂ) • fermiCre n p + (Real.sin s : ℂ) • fermiCre n q
    let F : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => (U s)ᴴ * A s * U s
    have hF_deriv : ∀ s, HasDerivAt F 0 s := by
      intro s
      have hcos : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) ((-Real.sin s : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
      have hsin : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) ((Real.cos s : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
      have hA : HasDerivAt A
          (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q) s :=
        (hcos.smul_const (fermiCre n p)).add (hsin.smul_const (fermiCre n q))
      have hF := ((hUdag_deriv s).mul hA).mul (hU_deriv s)
      refine hF.congr_deriv ?_
      have hinner : -fermiPairGen n p q * A s +
          (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q) +
          A s * fermiPairGen n p q = 0 := by
        have h1 : fermiCre n p * fermiPairGen n p q - fermiPairGen n p q * fermiCre n p =
            -fermiCre n q := by rw [← neg_sub, hcomm_p]
        have h2 : fermiCre n q * fermiPairGen n p q - fermiPairGen n p q * fermiCre n q =
            fermiCre n p := by rw [← neg_sub, hcomm_q, neg_neg]
        have hrew : -fermiPairGen n p q * A s +
            (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q) +
            A s * fermiPairGen n p q =
            (Real.cos s : ℂ) • (fermiCre n p * fermiPairGen n p q - fermiPairGen n p q * fermiCre n p) +
            (Real.sin s : ℂ) • (fermiCre n q * fermiPairGen n p q - fermiPairGen n p q * fermiCre n q) +
            (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q) := by
          dsimp only [A]
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_sub, smul_neg]
          abel
        rw [hrew, h1, h2]
        simp only [Complex.ofReal_neg, smul_neg, neg_smul]
        abel
      calc ((U s)ᴴ * -fermiPairGen n p q * A s +
              (U s)ᴴ * (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q)) * U s +
            (U s)ᴴ * A s * (fermiPairGen n p q * U s)
          = (U s)ᴴ * (-fermiPairGen n p q * A s +
              (((-Real.sin s : ℝ) : ℂ) • fermiCre n p + ((Real.cos s : ℝ) : ℂ) • fermiCre n q) +
              A s * fermiPairGen n p q) * U s := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hinner, Matrix.mul_zero, Matrix.zero_mul]
    have hF_const : F θ = F 0 :=
      is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
        (fun s => (hF_deriv s).deriv) θ 0
    have hF0 : F 0 = fermiCre n p := by simp [F, U, A]
    rw [hF0] at hF_const
    calc U θ * fermiCre n p * (U θ)ᴴ
        = U θ * F θ * (U θ)ᴴ := by rw [hF_const]
      _ = (U θ * (U θ)ᴴ) * A θ * (U θ * (U θ)ᴴ) := by simp only [F, Matrix.mul_assoc]
      _ = A θ := by rw [hUU θ, Matrix.one_mul, Matrix.mul_one]
  · let B : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      (Real.cos s : ℂ) • fermiCre n q - (Real.sin s : ℂ) • fermiCre n p
    let F : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun s => (U s)ᴴ * B s * U s
    have hF_deriv : ∀ s, HasDerivAt F 0 s := by
      intro s
      have hcos : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) ((-Real.sin s : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
      have hsin : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) ((Real.cos s : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
      have hB : HasDerivAt B
          (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p) s :=
        (hcos.smul_const (fermiCre n q)).sub (hsin.smul_const (fermiCre n p))
      have hF := ((hUdag_deriv s).mul hB).mul (hU_deriv s)
      refine hF.congr_deriv ?_
      have hinner : -fermiPairGen n p q * B s +
          (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p) +
          B s * fermiPairGen n p q = 0 := by
        have h1 : fermiCre n p * fermiPairGen n p q - fermiPairGen n p q * fermiCre n p =
            -fermiCre n q := by rw [← neg_sub, hcomm_p]
        have h2 : fermiCre n q * fermiPairGen n p q - fermiPairGen n p q * fermiCre n q =
            fermiCre n p := by rw [← neg_sub, hcomm_q, neg_neg]
        have hrew : -fermiPairGen n p q * B s +
            (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p) +
            B s * fermiPairGen n p q =
            (Real.cos s : ℂ) • (fermiCre n q * fermiPairGen n p q - fermiPairGen n p q * fermiCre n q) -
            (Real.sin s : ℂ) • (fermiCre n p * fermiPairGen n p q - fermiPairGen n p q * fermiCre n p) +
            (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p) := by
          dsimp only [B]
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_sub, smul_neg]
          abel
        rw [hrew, h1, h2]
        simp only [Complex.ofReal_neg, smul_neg, neg_smul]
        abel
      calc ((U s)ᴴ * -fermiPairGen n p q * B s +
              (U s)ᴴ * (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p)) * U s +
            (U s)ᴴ * B s * (fermiPairGen n p q * U s)
          = (U s)ᴴ * (-fermiPairGen n p q * B s +
              (((-Real.sin s : ℝ) : ℂ) • fermiCre n q - ((Real.cos s : ℝ) : ℂ) • fermiCre n p) +
              B s * fermiPairGen n p q) * U s := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hinner, Matrix.mul_zero, Matrix.zero_mul]
    have hF_const : F θ = F 0 :=
      is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
        (fun s => (hF_deriv s).deriv) θ 0
    have hF0 : F 0 = fermiCre n q := by simp [F, U, B]
    rw [hF0] at hF_const
    calc U θ * fermiCre n q * (U θ)ᴴ
        = U θ * F θ * (U θ)ᴴ := by rw [hF_const]
      _ = (U θ * (U θ)ᴴ) * B θ * (U θ * (U θ)ᴴ) := by simp only [F, Matrix.mul_assoc]
      _ = B θ := by rw [hUU θ, Matrix.one_mul, Matrix.mul_one]

lemma fermiPairExp_conj_other (n : ℕ) {p q r : Fin n} (hrp : r ≠ p) (hrq : r ≠ q) (θ : ℝ) :
    fermiPairExp n p q θ * fermiCre n r * (fermiPairExp n p q θ)ᴴ = fermiCre n r := by
  have hcomm := fermiPairGen_comm_other n hrp hrq
  have hcomm_H : (fermiPairHerm n p q).mat * fermiCre n r = fermiCre n r * (fermiPairHerm n p q).mat := by
    change (Complex.I • fermiPairGen n p q) * fermiCre n r =
      fermiCre n r * (Complex.I • fermiPairGen n p q)
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_eq_zero.mp hcomm]
  have hint := unitaryEvol_intertwine (fermiPairHerm n p q) (fermiPairHerm n p q) (fermiCre n r) hcomm_H θ
  have hu : unitaryEvol (fermiPairHerm n p q) θ * (unitaryEvol (fermiPairHerm n p q) θ)ᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (fermiPairHerm n p q) θ)
    rwa [Matrix.star_eq_conjTranspose] at h
  change unitaryEvol (fermiPairHerm n p q) θ * fermiCre n r * (unitaryEvol (fermiPairHerm n p q) θ)ᴴ = _
  rw [hint, Matrix.mul_assoc, hu, Matrix.mul_one]

lemma fermiPairExp_mulVec_vac (n : ℕ) (p q : Fin n) (θ : ℝ) :
    fermiPairExp n p q θ *ᵥ (fun x : QubitVec n => if x = 0 then (1 : ℂ) else 0) =
      (fun x : QubitVec n => if x = 0 then (1 : ℂ) else 0) := by
  let vac : QubitVec n → ℂ := fun x => if x = 0 then 1 else 0
  have hSvac : fermiPairGen n p q *ᵥ vac = 0 := by
    unfold fermiPairGen
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      fermiAnn_mulVec_vac, fermiAnn_mulVec_vac, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]
  have hHvac : (fermiPairHerm n p q).mat *ᵥ vac = 0 := by
    change (Complex.I • fermiPairGen n p q) *ᵥ vac = 0
    rw [Matrix.smul_mulVec, hSvac, smul_zero]
  funext x
  let f : ℝ → ℂ := fun s => (unitaryEvol (fermiPairHerm n p q) s *ᵥ vac) x
  have hf_deriv : ∀ s, HasDerivAt f 0 s := by
    intro s
    let ev : Matrix (QubitVec n) (QubitVec n) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => (M *ᵥ vac) x
        map_add' := fun M N => by simp [Matrix.add_mulVec]
        map_smul' := fun c M => by
          have hsm : ((c : ℝ) • M) *ᵥ vac = (c : ℂ) • (M *ᵥ vac) := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply,
              Complex.real_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
          simp only [RingHom.id_apply, hsm, Pi.smul_apply, Complex.real_smul, smul_eq_mul] }
    have hd := ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_unitaryEvol (fermiPairHerm n p q) s)
    refine hd.congr_deriv ?_
    change (((-Complex.I) • (fermiPairHerm n p q).mat * unitaryEvol (fermiPairHerm n p q) s) *ᵥ vac) x = 0
    rw [Matrix.smul_mul, ← unitaryEvol_comm_H, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hHvac, Matrix.mulVec_zero, smul_zero, Pi.zero_apply]
  exact is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
    (fun s => (hf_deriv s).deriv) θ 0 |>.trans (by simp [f, unitaryEvol_zero]; rfl)

/-- Cross-pair single swap `L_{AB} = e^{-π S_{BA} / 2} e^{π S_{AB} / 2}` (`app_interior.tex:76-78`). -/
def crossSwapL (m : ℕ) (A B : Fin m) : Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
  fermiPairExp (2 * m) (occMode m B) (virMode m A) (-(Real.pi / 2)) *
  fermiPairExp (2 * m) (occMode m A) (virMode m B) (Real.pi / 2)

lemma crossSwapL_mem_unitary (m : ℕ) (A B : Fin m) :
    crossSwapL m A B ∈ Matrix.unitaryGroup (QubitVec (2 * m)) ℂ :=
  Submonoid.mul_mem _ (unitaryEvol_unitary _ _) (unitaryEvol_unitary _ _)

lemma crossSwapL_conj_modes (m : ℕ) {A B : Fin m} (hAB : A ≠ B) :
    crossSwapL m A B * fermiCre (2 * m) (occMode m A) * (crossSwapL m A B)ᴴ =
      fermiCre (2 * m) (virMode m B) ∧
    crossSwapL m A B * fermiCre (2 * m) (virMode m A) * (crossSwapL m A B)ᴴ =
      fermiCre (2 * m) (occMode m B) ∧
    crossSwapL m A B * fermiCre (2 * m) (occMode m B) * (crossSwapL m A B)ᴴ =
      -fermiCre (2 * m) (virMode m A) ∧
    crossSwapL m A B * fermiCre (2 * m) (virMode m B) * (crossSwapL m A B)ᴴ =
      -fermiCre (2 * m) (occMode m A) ∧
    (∀ r : Fin m, r ≠ A → r ≠ B → ∀ b : Qubit,
      crossSwapL m A B * fermiCre (2 * m) (pairOccMode m r b) * (crossSwapL m A B)ᴴ =
        fermiCre (2 * m) (pairOccMode m r b)) := by
  have hval : A.val ≠ B.val := fun h => hAB (Fin.ext h)
  have h_iA_aB : occMode m A ≠ virMode m B := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this; omega
  have h_iB_aA : occMode m B ≠ virMode m A := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this; omega
  have h_iA_iB : occMode m A ≠ occMode m B := fun h => by
    have := congrArg Fin.val h; simp [occMode] at this; omega
  have h_iA_aA : occMode m A ≠ virMode m A := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this
  have h_aB_iB : virMode m B ≠ occMode m B := fun h => by
    have := congrArg Fin.val h; simp [occMode, virMode] at this
  have h_aB_aA : virMode m B ≠ virMode m A := fun h => by
    have := congrArg Fin.val h; simp [virMode] at this; omega
  have h1 := fermiPairExp_conj_left_right (2 * m) h_iA_aB (Real.pi / 2)
  have h2 := fermiPairExp_conj_left_right (2 * m) h_iB_aA (-(Real.pi / 2))
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_smul, one_smul,
    neg_one_smul, zero_add, zero_sub, sub_neg_eq_add] at h1 h2
  have hstep : ∀ (X : Matrix _ _ ℂ),
      crossSwapL m A B * X * (crossSwapL m A B)ᴴ =
      fermiPairExp (2 * m) (occMode m B) (virMode m A) (-(Real.pi / 2)) *
        (fermiPairExp (2 * m) (occMode m A) (virMode m B) (Real.pi / 2) * X *
          (fermiPairExp (2 * m) (occMode m A) (virMode m B) (Real.pi / 2))ᴴ) *
        (fermiPairExp (2 * m) (occMode m B) (virMode m A) (-(Real.pi / 2)))ᴴ := by
    intro X; unfold crossSwapL; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, h1.1]
    exact fermiPairExp_conj_other (2 * m) h_aB_iB h_aB_aA (-(Real.pi / 2))
  · rw [hstep, fermiPairExp_conj_other (2 * m) h_iA_aA.symm h_aB_aA.symm (Real.pi / 2), h2.2]
  · rw [hstep, fermiPairExp_conj_other (2 * m) h_iA_iB.symm h_aB_iB.symm (Real.pi / 2), h2.1]
  · rw [hstep, h1.2, Matrix.mul_neg, Matrix.neg_mul]
    rw [fermiPairExp_conj_other (2 * m) h_iA_iB h_iA_aA (-(Real.pi / 2))]
  · intro r hrA hrB b
    have hrAv : r.val ≠ A.val := fun h => hrA (Fin.ext h)
    have hrBv : r.val ≠ B.val := fun h => hrB (Fin.ext h)
    have hne1 : pairOccMode m r b ≠ occMode m A := fun h => by
      have := congrArg Fin.val h; simp only [pairOccMode, occMode, virMode] at this
      split_ifs at this <;> dsimp at this <;> omega
    have hne2 : pairOccMode m r b ≠ virMode m B := fun h => by
      have := congrArg Fin.val h; simp only [pairOccMode, occMode, virMode] at this
      split_ifs at this <;> dsimp at this <;> omega
    have hne3 : pairOccMode m r b ≠ occMode m B := fun h => by
      have := congrArg Fin.val h; simp only [pairOccMode, occMode, virMode] at this
      split_ifs at this <;> dsimp at this <;> omega
    have hne4 : pairOccMode m r b ≠ virMode m A := fun h => by
      have := congrArg Fin.val h; simp only [pairOccMode, occMode, virMode] at this
      split_ifs at this <;> dsimp at this <;> omega
    rw [hstep, fermiPairExp_conj_other (2 * m) hne1 hne2 (Real.pi / 2),
      fermiPairExp_conj_other (2 * m) hne3 hne4 (-(Real.pi / 2))]

lemma fermiCre_mul_list_comm {n : ℕ} (a : Fin n) (L : List (Fin n)) :
    fermiCre n a * (L.map (fermiCre n)).prod =
      ((-1 : ℂ) ^ L.length) • ((L.map (fermiCre n)).prod * fermiCre n a) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
      have hswap : fermiCre n a * fermiCre n b = -(fermiCre n b * fermiCre n a) :=
        eq_neg_of_add_eq_zero_left (by simpa [fermiCre] using fermiCre_anticomm n a b)
      rw [List.map_cons, List.prod_cons, List.length_cons, ← Matrix.mul_assoc, hswap,
        Matrix.neg_mul, Matrix.mul_assoc, ih, Matrix.mul_smul, ← neg_smul, pow_succ',
        neg_one_mul, Matrix.mul_assoc]

lemma dualRailBasisVec_eq_creProd (m : ℕ) (x : QubitVec m) :
    dualRailBasisVec m x =
      (List.ofFn fun r : Fin m => fermiCre (2 * m) (pairOccMode m r (x r))).prod *ᵥ
        (fun z : QubitVec (2 * m) => if z = 0 then (1 : ℂ) else 0) := by
  -- Prove for every suffix starting at `k ≤ m`.
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      ((List.ofFn fun r : Fin m => fermiCre (2 * m) (pairOccMode m r (x r))).drop k).prod *ᵥ
        (fun z : QubitVec (2 * m) => if z = 0 then (1 : ℂ) else 0) =
      (fun z : QubitVec (2 * m) =>
        if z = (fun idx : Fin (2 * m) => if k ≤ idx.val / 2 then dualRailCode m x idx else 0)
        then (1 : ℂ) else 0) by
    have h0 := h 0 (Nat.zero_le m)
    rw [List.drop_zero] at h0
    rw [h0]
    funext z; simp [dualRailBasisVec]
  intro k hk
  induction hrem : m - k generalizing k with
  | zero =>
      have hkm : k = m := by omega
      rw [hkm]
      have hdrop : (List.ofFn fun r : Fin m => fermiCre (2 * m) (pairOccMode m r (x r))).drop m = [] :=
        List.drop_eq_nil_of_le (by simp)
      rw [hdrop, List.prod_nil, Matrix.one_mulVec]
      funext z
      have hzero : (fun idx : Fin (2 * m) => if m ≤ idx.val / 2 then dualRailCode m x idx else 0) = 0 := by
        funext idx
        have hlt : ¬ m ≤ idx.val / 2 := by omega
        simp [hlt]
      rw [hzero]
  | succ d ih =>
      have hlt : k < m := by omega
      have hdrop : (List.ofFn fun r : Fin m => fermiCre (2 * m) (pairOccMode m r (x r))).drop k =
          fermiCre (2 * m) (pairOccMode m ⟨k, hlt⟩ (x ⟨k, hlt⟩)) ::
          (List.ofFn fun r : Fin m => fermiCre (2 * m) (pairOccMode m r (x r))).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hdrop, List.prod_cons, ← Matrix.mulVec_mulVec, ih (k + 1) (by omega) (by omega)]
      let y : QubitVec (2 * m) := fun idx => if k + 1 ≤ idx.val / 2 then dualRailCode m x idx else 0
      have hzero : ∀ idx : Fin (2 * m), idx.val ≤ (pairOccMode m ⟨k, hlt⟩ (x ⟨k, hlt⟩)).val → y idx = 0 := by
        intro idx hle
        have hdiv : idx.val / 2 ≤ k := by
          simp only [pairOccMode, occMode, virMode] at hle
          split_ifs at hle <;> dsimp at hle <;> omega
        have hnot : ¬ k + 1 ≤ idx.val / 2 := by omega
        simp only [y, hnot, ↓reduceIte]
      rw [fermiCre_mulVec_basis_of_lt_zero (2 * m) _ y hzero]
      have hupd : Function.update y (pairOccMode m ⟨k, hlt⟩ (x ⟨k, hlt⟩)) 1 =
          fun idx : Fin (2 * m) => if k ≤ idx.val / 2 then dualRailCode m x idx else 0 := by
        funext idx
        by_cases heq : idx = pairOccMode m ⟨k, hlt⟩ (x ⟨k, hlt⟩)
        · subst heq
          simp only [Function.update_self]
          unfold pairOccMode
          by_cases hxk : x ⟨k, hlt⟩ = 0
          · simp only [hxk, ↓reduceIte]
            have h1 : k ≤ (occMode m ⟨k, hlt⟩).val / 2 := by simp [occMode]
            simp only [h1, ↓reduceIte, dualRailCode_occ, hxk]; decide
          · simp only [hxk, ↓reduceIte]
            have h1 : k ≤ (virMode m ⟨k, hlt⟩).val / 2 := by simp [virMode]; omega
            have hx1 : x ⟨k, hlt⟩ = 1 :=
              (qubit_eq_zero_or_one (x ⟨k, hlt⟩)).resolve_left hxk
            simp only [h1, ↓reduceIte, dualRailCode_vir, hx1]
        · simp only [Function.update, heq, ↓reduceDIte, y]
          by_cases hk1 : k + 1 ≤ idx.val / 2
          · have hk0 : k ≤ idx.val / 2 := by omega
            simp [hk1, hk0]
          · by_cases hk0 : k ≤ idx.val / 2
            · have hdiv : idx.val / 2 = k := by omega
              simp only [hk1, hk0, ↓reduceIte]
              unfold pairOccMode at heq
              by_cases hxk : x ⟨k, hlt⟩ = 0
              · simp only [hxk, ↓reduceIte] at heq
                have hidx_v : idx = virMode m ⟨k, hlt⟩ := by
                  apply Fin.ext; simp [virMode]
                  have hne_v : idx.val ≠ 2 * k := fun h => heq (Fin.ext (by simpa [occMode] using h))
                  omega
                rw [hidx_v, dualRailCode_vir, hxk]
              · simp only [hxk, ↓reduceIte] at heq
                have hx1 : x ⟨k, hlt⟩ = 1 :=
                  (qubit_eq_zero_or_one (x ⟨k, hlt⟩)).resolve_left hxk
                have hidx_o : idx = occMode m ⟨k, hlt⟩ := by
                  apply Fin.ext; simp [occMode]
                  have hne_v : idx.val ≠ 2 * k + 1 := fun h => heq (Fin.ext (by simpa [virMode] using h))
                  omega
                rw [hidx_o, dualRailCode_occ, hx1]; decide
            · simp [hk1, hk0]
      rw [hupd]

/-- Swap-and-flip map on logical dual-rail bits: `(x_A, x_B) ↦ (1 - x_B, 1 - x_A)`. -/
def dualRailSwapFlip {m : ℕ} (x : QubitVec m) (A B : Fin m) : QubitVec m :=
  fun r => if r = A then 1 - x B else if r = B then 1 - x A else x r

/-- **Cross-Pair Fermionic Swap with Exact Sign Cancellation (`app_interior.tex:74-85`,
    Blueprint §4.7):**
    For ANY `m` dual-rail pairs, ANY two distinct pairs `A ≠ B : Fin m` (with ANY number `k`
    of intervening dual-rail pairs — even or odd, in either order `A < B` or `B < A`), and ANY
    logical basis state `x : QubitVec m`:
    `L_{AB} |x⟩ = |dualRailSwapFlip x A B⟩` with exact sign `+1`! -/
theorem cross_pair_swap_sign_cancellation (m : ℕ) {A B : Fin m} (hAB : A ≠ B) (x : QubitVec m) :
    crossSwapL m A B *ᵥ dualRailBasisVec m x = dualRailBasisVec m (dualRailSwapFlip x A B) := by
  let L := crossSwapL m A B
  have hLu : L * Lᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (crossSwapL_mem_unitary m A B)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hLvac : L *ᵥ (fun z : QubitVec (2 * m) => if z = 0 then (1 : ℂ) else 0) =
      (fun z : QubitVec (2 * m) => if z = 0 then (1 : ℂ) else 0) := by
    dsimp only [L, crossSwapL]
    rw [← Matrix.mulVec_mulVec, fermiPairExp_mulVec_vac, fermiPairExp_mulVec_vac]
  have hconj := crossSwapL_conj_modes m hAB
  -- Conjugation of any `List.prod` by unitary `L`: `L * (Ls.prod) * Lᴴ = (Ls.map (L * · * Lᴴ)).prod`.
  have hconj_list : ∀ (Ls : List (Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ)),
      L * Ls.prod * Lᴴ = (Ls.map fun M => L * M * Lᴴ).prod := by
    intro Ls
    induction Ls with
    | nil => simp [hLu]
    | cons M Ms ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih]
        calc L * (M * Ms.prod) * Lᴴ
            = L * M * (Lᴴ * L) * Ms.prod * Lᴴ := by
              have hL'L : Lᴴ * L = 1 := by
                have h := (Matrix.mem_unitaryGroup_iff').mp (crossSwapL_mem_unitary m A B)
                rwa [Matrix.star_eq_conjTranspose] at h
              rw [hL'L, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = (L * M * Lᴴ) * (L * Ms.prod * Lᴴ) := by simp only [Matrix.mul_assoc]
  let modesX : Fin m → Fin (2 * m) := fun r => pairOccMode m r (x r)
  let modesY : Fin m → Fin (2 * m) := fun r => pairOccMode m r (dualRailSwapFlip x A B r)
  have hL_act_mode : ∀ r : Fin m,
      L * fermiCre (2 * m) (modesX r) * Lᴴ =
        if r = A then fermiCre (2 * m) (modesY B)
        else if r = B then -fermiCre (2 * m) (modesY A)
        else fermiCre (2 * m) (modesY r) := by
    intro r
    by_cases hrA : r = A
    · subst hrA
      simp only [↓reduceIte, modesX, modesY, dualRailSwapFlip, hAB.symm]
      rcases qubit_eq_zero_or_one (x r) with hx | hx
      · simpa [hx, pairOccMode] using hconj.1
      · simpa [hx, pairOccMode] using hconj.2.1
    · by_cases hrB : r = B
      · subst hrB
        simp only [hrA, ↓reduceIte, modesX, modesY, dualRailSwapFlip]
        rcases qubit_eq_zero_or_one (x r) with hx | hx
        · simpa [hx, pairOccMode] using hconj.2.2.1
        · simpa [hx, pairOccMode] using hconj.2.2.2.1
      · simp only [hrA, hrB, ↓reduceIte, modesX, modesY, dualRailSwapFlip]
        exact hconj.2.2.2.2 r hrA hrB (x r)
  -- Helper: swapping two positions `i < j` in a creation-operator product with a `-1` sign on one
  -- of them yields exact sign `(-1)^k * (-1) * (-1) * (-1)^k = +1`!
  have hswap_prod : ∀ (P M S : List (Fin (2 * m))) (c₁ c₂ : Fin (2 * m)),
      (P.map (fermiCre (2 * m))).prod *
        (fermiCre (2 * m) c₂ * (M.map (fermiCre (2 * m))).prod * (-fermiCre (2 * m) c₁)) *
        (S.map (fermiCre (2 * m))).prod =
      (P.map (fermiCre (2 * m))).prod *
        (fermiCre (2 * m) c₁ * (M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₂) *
        (S.map (fermiCre (2 * m))).prod := by
    intro P M S c₁ c₂
    have hsw : fermiCre (2 * m) c₂ * (-fermiCre (2 * m) c₁) =
        fermiCre (2 * m) c₁ * fermiCre (2 * m) c₂ := by
      have h : fermiCre (2 * m) c₂ * fermiCre (2 * m) c₁ =
          -(fermiCre (2 * m) c₁ * fermiCre (2 * m) c₂) :=
        eq_neg_of_add_eq_zero_left (fermiCre_anticomm (2 * m) c₂ c₁)
      rw [Matrix.mul_neg, h, neg_neg]
    have hmid :
        fermiCre (2 * m) c₂ * (M.map (fermiCre (2 * m))).prod * (-fermiCre (2 * m) c₁) =
        fermiCre (2 * m) c₁ * (M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₂ := by
      calc fermiCre (2 * m) c₂ * (M.map (fermiCre (2 * m))).prod * (-fermiCre (2 * m) c₁)
          = ((-1 : ℂ) ^ M.length • ((M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₂)) *
              (-fermiCre (2 * m) c₁) := by rw [fermiCre_mul_list_comm]
        _ = ((-1 : ℂ) ^ M.length) • ((M.map (fermiCre (2 * m))).prod *
              (fermiCre (2 * m) c₂ * (-fermiCre (2 * m) c₁))) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ M.length) • ((M.map (fermiCre (2 * m))).prod *
              (fermiCre (2 * m) c₁ * fermiCre (2 * m) c₂)) := by rw [hsw]
        _ = (((-1 : ℂ) ^ M.length) • ((M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₁)) *
              fermiCre (2 * m) c₂ := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (((-1 : ℂ) ^ M.length) • (((-1 : ℂ) ^ M.length) •
              (fermiCre (2 * m) c₁ * (M.map (fermiCre (2 * m))).prod))) *
              fermiCre (2 * m) c₂ := by
            rw [fermiCre_mul_list_comm c₁ M, smul_smul]
            have hsq : (-1 : ℂ) ^ M.length * (-1 : ℂ) ^ M.length = 1 := by
              rw [← mul_pow]; norm_num
            rw [hsq, one_smul]
        _ = fermiCre (2 * m) c₁ * (M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₂ := by
            rw [smul_smul]
            have hsq : (-1 : ℂ) ^ M.length * (-1 : ℂ) ^ M.length = 1 := by
              rw [← mul_pow]; norm_num
            rw [hsq, one_smul]
    rw [hmid]
  have hswap_prod_rev : ∀ (P M S : List (Fin (2 * m))) (c₁ c₂ : Fin (2 * m)),
      (P.map (fermiCre (2 * m))).prod *
        ((-fermiCre (2 * m) c₂) * (M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₁) *
        (S.map (fermiCre (2 * m))).prod =
      (P.map (fermiCre (2 * m))).prod *
        (fermiCre (2 * m) c₁ * (M.map (fermiCre (2 * m))).prod * fermiCre (2 * m) c₂) *
        (S.map (fermiCre (2 * m))).prod := by
    intro P M S c₁ c₂
    have h := hswap_prod P M S c₁ c₂
    simpa only [Matrix.neg_mul, Matrix.mul_neg] using h
  -- Rewrite both sides via `dualRailBasisVec_eq_creProd` and reduce to matrix product equality!
  rw [dualRailBasisVec_eq_creProd m x, dualRailBasisVec_eq_creProd m (dualRailSwapFlip x A B)]
  rw [Matrix.mulVec_mulVec]
  have hprod_eq : L * (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesX r)).prod =
      (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesY r)).prod * L := by
    suffices h : L * (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesX r)).prod * Lᴴ =
        (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesY r)).prod by
      have hL'L : Lᴴ * L = 1 := by
        have h' := (Matrix.mem_unitaryGroup_iff').mp (crossSwapL_mem_unitary m A B)
        rwa [Matrix.star_eq_conjTranspose] at h'
      calc L * (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesX r)).prod
          = (L * (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesX r)).prod * Lᴴ) * L := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hL'L, Matrix.mul_one]
        _ = (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesY r)).prod * L := by rw [h]
    rw [hconj_list, List.map_ofFn]
    -- Split `Fin m` at `min A B < max A B` into `P ++ [i] ++ M ++ [j] ++ S`.
    have hsplit_two : ∀ (f : Fin m → Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ)
        (i j : Fin m), i.val < j.val →
        (List.ofFn f).prod =
          ((List.ofFn f).take i.val).prod *
          (f i * (((List.ofFn f).drop (i.val + 1)).take (j.val - i.val - 1)).prod * f j) *
          ((List.ofFn f).drop (j.val + 1)).prod := by
      intro f i j hij
      have h1 : List.ofFn f = (List.ofFn f).take i.val ++ f i :: (List.ofFn f).drop (i.val + 1) := by
        have ht := List.take_append_drop i.val (List.ofFn f)
        have hd : (List.ofFn f).drop i.val = f i :: (List.ofFn f).drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp)]; simp
        rw [← hd]; exact ht.symm
      have h2 : (List.ofFn f).drop (i.val + 1) =
          ((List.ofFn f).drop (i.val + 1)).take (j.val - i.val - 1) ++
          f j :: (List.ofFn f).drop (j.val + 1) := by
        have ht := List.take_append_drop (j.val - i.val - 1) ((List.ofFn f).drop (i.val + 1))
        have hd : ((List.ofFn f).drop (i.val + 1)).drop (j.val - i.val - 1) =
            f j :: (List.ofFn f).drop (j.val + 1) := by
          rw [List.drop_drop, show i.val + 1 + (j.val - i.val - 1) = j.val by omega,
            List.drop_eq_getElem_cons (by simp)]
          simp
        rw [← hd]; exact ht.symm
      conv_lhs => rw [h1, h2]
      simp only [List.prod_append, List.prod_cons, Matrix.mul_assoc]
    let fL : Fin m → Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
      fun r => L * fermiCre (2 * m) (modesX r) * Lᴴ
    let fY : Fin m → Matrix (QubitVec (2 * m)) (QubitVec (2 * m)) ℂ :=
      fun r => fermiCre (2 * m) (modesY r)
    change (List.ofFn fL).prod = (List.ofFn fY).prod
    have hagree : ∀ (r : Fin m), r ≠ A → r ≠ B → fL r = fY r := by
      intro r hrA hrB; dsimp only [fL, fY]; rw [hL_act_mode r]; simp [hrA, hrB]
    have htake_eq : ∀ (k : ℕ), k ≤ min A.val B.val →
        (List.ofFn fL).take k = ((List.ofFn modesY).take k).map (fermiCre (2 * m)) := by
      intro k hk
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        have htk : t < k := by simp [List.length_take] at ht1; omega
        have htm : t < m := by omega
        simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn]
        exact hagree ⟨t, htm⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hmid_eq : ∀ (i j : Fin m), min A.val B.val = i.val → max A.val B.val = j.val →
        ((List.ofFn fL).drop (i.val + 1)).take (j.val - i.val - 1) =
        (((List.ofFn modesY).drop (i.val + 1)).take (j.val - i.val - 1)).map (fermiCre (2 * m)) := by
      intro i j hi hj
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        have htl : t < j.val - i.val - 1 := by simp [List.length_take, List.length_drop] at ht1; omega
        have htm : i.val + 1 + t < m := by omega
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_ofFn]
        exact hagree ⟨i.val + 1 + t, htm⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hdrop_eq : ∀ (k : ℕ), max A.val B.val < k →
        (List.ofFn fL).drop k = ((List.ofFn modesY).drop k).map (fermiCre (2 * m)) := by
      intro k hk
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        have htm : k + t < m := by simp [List.length_drop] at ht1; omega
        simp only [List.getElem_drop, List.getElem_map, List.getElem_ofFn]
        exact hagree ⟨k + t, htm⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hY_take : ∀ k, (List.ofFn fY).take k = ((List.ofFn modesY).take k).map (fermiCre (2 * m)) := by
      intro k; rw [List.map_take, List.map_ofFn]; rfl
    have hY_mid : ∀ i j : Fin m,
        ((List.ofFn fY).drop (i.val + 1)).take (j.val - i.val - 1) =
        (((List.ofFn modesY).drop (i.val + 1)).take (j.val - i.val - 1)).map (fermiCre (2 * m)) := by
      intro i j; rw [List.map_take, List.map_drop, List.map_ofFn]; rfl
    have hY_drop : ∀ k, (List.ofFn fY).drop k = ((List.ofFn modesY).drop k).map (fermiCre (2 * m)) := by
      intro k; rw [List.map_drop, List.map_ofFn]; rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hAB) with hlt | hgt
    · rw [hsplit_two fL A B hlt, hsplit_two fY A B hlt]
      rw [htake_eq A.val (by omega), hmid_eq A B (by omega) (by omega), hdrop_eq (B.val + 1) (by omega),
        hY_take A.val, hY_mid A B, hY_drop (B.val + 1)]
      have hfA : fL A = fermiCre (2 * m) (modesY B) := by dsimp [fL]; rw [hL_act_mode A]; simp
      have hfB : fL B = -fermiCre (2 * m) (modesY A) := by
        dsimp [fL]; rw [hL_act_mode B]; simp [hAB.symm]
      rw [hfA, hfB]
      exact hswap_prod _ _ _ (modesY A) (modesY B)
    · rw [hsplit_two fL B A hgt, hsplit_two fY B A hgt]
      rw [htake_eq B.val (by omega), hmid_eq B A (by omega) (by omega), hdrop_eq (A.val + 1) (by omega),
        hY_take B.val, hY_mid B A, hY_drop (A.val + 1)]
      have hfA : fL A = fermiCre (2 * m) (modesY B) := by dsimp [fL]; rw [hL_act_mode A]; simp
      have hfB : fL B = -fermiCre (2 * m) (modesY A) := by
        dsimp [fL]; rw [hL_act_mode B]; simp [hAB.symm]
      rw [hfA, hfB]
      exact hswap_prod_rev _ _ _ (modesY B) (modesY A)
  change (L * (List.ofFn fun r : Fin m => fermiCre (2 * m) (modesX r)).prod) *ᵥ _ = _
  rw [hprod_eq, ← Matrix.mulVec_mulVec, hLvac]

/-- **Two-Step Clean-Pair Transfer (`app_interior.tex:82`):**
    For any pairwise distinct dual-rail pairs `A, B, C` and any basis state `x` with clean pairs
    `x B = 0` and `x C = 0`, `L_{BC} L_{AB} |x⟩` moves logical bit `x A` to pair `C` and sets
    pairs `A, B` to `1` (`L_{BC} L_{AB} |x_A, 0, 0⟩ = |1, 1, x_A⟩`), with exact sign `+1` across
    arbitrary intervening pairs. -/
theorem dual_rail_swap_transfer (m : ℕ) {A B C : Fin m}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (x : QubitVec m)
    (hxB : x B = 0) (hxC : x C = 0) :
    (crossSwapL m B C * crossSwapL m A B) *ᵥ dualRailBasisVec m x =
      dualRailBasisVec m (fun r => if r = A then 1 else if r = B then 1 else if r = C then x A else x r) := by
  rw [← Matrix.mulVec_mulVec, cross_pair_swap_sign_cancellation m hAB x,
    cross_pair_swap_sign_cancellation m hBC (dualRailSwapFlip x A B)]
  congr 1
  funext r
  dsimp only [dualRailSwapFlip]
  by_cases hrA : r = A
  · subst hrA; simp [hAB, hAC, hxB]
  · by_cases hrB : r = B
    · subst hrB; simp [hrA, hAC.symm, hBC.symm, hxC]
    · by_cases hrC : r = C
      · subst hrC
        simp only [hrA, hrB, hAB.symm, ↓reduceIte]
        have hinv : ∀ b : Qubit, (1 : Qubit) - (1 - b) = b := by decide
        exact hinv (x A)
      · simp [hrA, hrB, hrC]

end InteriorExcitationCircuits

end WUP.ADAPTGradients
