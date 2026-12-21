import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import WUP.Foundations
import WUP.LowerBounds.Core
import WUP.ADAPTGradients.Identities
import WUP.ADAPTGradients.ResidualAmp

/-!
# ADAPT-VQE Product-Formula Pauli Paths & Variance-Promise Lower Bounds
(WUP.ADAPTGradients.Core)

Imports and re-exports WUP.ADAPTGradients.Identities (Sections 0-2) and
WUP.ADAPTGradients.ResidualAmp (Section 3), and proves Sections 4-5 from Appendix L
(app_extensions.tex L.4 and app_extensions.tex:402-464):

4. **Product-formula Pauli path propagation (app_extensions.tex L.4 subsec:derivatives):**
   - product_formula_deriv (eq:grad-product)
   - product_formula_pauli_path_sampling (E[w σ P] = W_j Q_j W_j†, w ≤ r_j ≤ e < 3)
   - pauli_path_bound_small_step, pauli_path_bound_clifford
   - pauli_product_comm_rank_le (
rank(J C_0 J^T) ≤ rank(C_0), -Y flag invariance)
5. **Query & copy lower bounds under variance promise (app_extensions.tex:402-464):**
   - fermionic_variance_family (H = λ_H Z_0, Δ_H = d, 
k = Θ(n^3) doubles)
   - anticomm_contraction_disk, adversary_reflection_commutator_lb (Q = Ω(L√k))
   - pure_state_sub_traceNorm, pure_tensor_sub_traceNorm, copy_overlap_lb (N ≥ L^2 / 36)
   - variance_promise_copy_lb, variance_promise_query_lb
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.LowerBounds
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 4: Product-Formula Derivatives, Pauli Path Propagation & Commutation Rank (`app_extensions.tex` L.4) -/

section ProductFormulaPauliPaths

/-! ### Bitwise Pauli String Multiplication & Anticommuting Sign -/

/-- Single-qubit Pauli multiplication table (without phase). -/
def pauli1Mul : Pauli1 → Pauli1 → Pauli1
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Single-qubit Pauli multiplication phase `ω(p, q) ∈ {±1, ±i}` with `p * q = ω(p, q) • pauli1Mul p q`. -/
def pauli1MulPhase : Pauli1 → Pauli1 → ℂ
  | .X, .Y => Complex.I
  | .Y, .X => -Complex.I
  | .Y, .Z => Complex.I
  | .Z, .Y => -Complex.I
  | .Z, .X => Complex.I
  | .X, .Z => -Complex.I
  | _, _ => 1

lemma pauli1Mat_mul_eq (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q = pauli1MulPhase p q • pauli1Mat (pauli1Mul p q) := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1Mat, pauli1Mul, pauli1MulPhase, Qubit.X, Qubit.Y, Qubit.Z,
      Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli1X_mul (p q : Pauli1) : pauli1X (pauli1Mul p q) = pauli1X p + pauli1X q := by
  cases p <;> cases q <;> decide

lemma pauli1Z_mul (p q : Pauli1) : pauli1Z (pauli1Mul p q) = pauli1Z p + pauli1Z q := by
  cases p <;> cases q <;> decide

/-- Bitwise multi-qubit Pauli string multiplication (without phase). -/
def pauliMul {n : ℕ} (P Q : PauliString n) : PauliString n :=
  fun i => pauli1Mul (P i) (Q i)

/-- Phase factor `ω(P, Q) ∈ {±1, ±i}` with `pauliMat P * pauliMat Q = ω(P, Q) • pauliMat (pauliMul P Q)`. -/
def pauliMulPhase {n : ℕ} (P Q : PauliString n) : ℂ :=
  ∏ i : Fin n, pauli1MulPhase (P i) (Q i)

lemma pauliMat_mul_eq {n : ℕ} (P Q : PauliString n) :
    pauliMat P * pauliMat Q = pauliMulPhase P Q • pauliMat (pauliMul P Q) := by
  ext x z
  rw [pauliMat_mul_apply, Matrix.smul_apply, pauliMat_apply, pauliMulPhase, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := congrFun₂ (pauli1Mat_mul_eq (P i) (Q i)) (x i) (z i)
  simpa [Matrix.smul_apply, smul_eq_mul, pauliMul] using hi

lemma pauliToSympVec_mul {n : ℕ} (P Q : PauliString n) :
    pauliToSympVec (pauliMul P Q) = pauliToSympVec P + pauliToSympVec Q := by
  funext ⟨i, b⟩
  fin_cases b
  · simp [pauliToSympVec, pauliMul, pauli1X_mul]
  · simp [pauliToSympVec, pauliMul, pauli1Z_mul]

lemma pauliSymplectic_mul_left {n : ℕ} (P Q R : PauliString n) :
    pauliSymplectic (pauliMul P Q) R = pauliSymplectic P R + pauliSymplectic Q R := by
  unfold pauliSymplectic pauli1Symplectic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pauliMul, pauli1X_mul, pauli1Z_mul]
  ring

lemma pauliSymplectic_mul_right {n : ℕ} (P Q R : PauliString n) :
    pauliSymplectic P (pauliMul Q R) = pauliSymplectic P Q + pauliSymplectic P R := by
  rw [pauliSymplectic_symm, pauliSymplectic_mul_left, pauliSymplectic_symm Q P,
    pauliSymplectic_symm R P]

lemma pauliSymplectic_eq_dot_sympVec {n : ℕ} (P Q : PauliString n) :
    pauliSymplectic P Q =
      ∑ i : Fin n, (pauliToSympVec P (i, 0) * pauliToSympVec Q (i, 1) +
        pauliToSympVec P (i, 1) * pauliToSympVec Q (i, 0)) := rfl

lemma pauliSymplectic_of_sympVec_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : PauliString n) (Q : ι → PauliString n) (R : PauliString n)
    (hvec : pauliToSympVec R = ∑ i ∈ s, pauliToSympVec (Q i)) :
    pauliSymplectic P R = ∑ i ∈ s, pauliSymplectic P (Q i) := by
  simp only [pauliSymplectic_eq_dot_sympVec, hvec, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_comm

/-- Real sign `∈ {1, -1}` of the Hermitian operator `-i P Q` when `P, Q` anticommute:
    `-i • (pauliMat P * pauliMat Q) = pauliAntiSign P Q • pauliMat (pauliMul P Q)`. -/
def pauliAntiSign {n : ℕ} (P Q : PauliString n) : ℝ :=
  ((-Complex.I) * pauliMulPhase P Q).re

lemma pauliAntiSign_spec {n : ℕ} {P Q : PauliString n} (hanti : pauliSymplectic P Q = 1) :
    (pauliAntiSign P Q = 1 ∨ pauliAntiSign P Q = -1) ∧
    (-Complex.I) • (pauliMat P * pauliMat Q) =
      (pauliAntiSign P Q : ℂ) • pauliMat (pauliMul P Q) := by
  set c : ℂ := (-Complex.I) * pauliMulPhase P Q
  have h1 : (-Complex.I) • (pauliMat P * pauliMat Q) = c • pauliMat (pauliMul P Q) := by
    rw [pauliMat_mul_eq, smul_smul]
  have hsq1 : ((-Complex.I) • (pauliMat P * pauliMat Q)) *
      ((-Complex.I) • (pauliMat P * pauliMat Q)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hII : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    have hQP : pauliMat Q * pauliMat P = -(pauliMat P * pauliMat Q) :=
      pauliMat_anticomm_of_symplectic_one (by rwa [pauliSymplectic_symm])
    have hPQPQ : (pauliMat P * pauliMat Q) * (pauliMat P * pauliMat Q) = -1 := by
      calc (pauliMat P * pauliMat Q) * (pauliMat P * pauliMat Q)
          = pauliMat P * (pauliMat Q * pauliMat P) * pauliMat Q := by simp only [Matrix.mul_assoc]
        _ = pauliMat P * (-(pauliMat P * pauliMat Q)) * pauliMat Q := by rw [hQP]
        _ = -((pauliMat P * pauliMat P) * (pauliMat Q * pauliMat Q)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [pauliMat_sq_one, pauliMat_sq_one, Matrix.mul_one]
    rw [hII, neg_one_smul, hPQPQ, neg_neg]
  have hsq2 : (c • pauliMat (pauliMul P Q)) * (c • pauliMat (pauliMul P Q)) =
      (c ^ 2) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMat_sq_one, sq]
  rw [h1, hsq2] at hsq1
  have hc2 : c ^ 2 = 1 := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using congrFun₂ hsq1 (fun _ => 0) (fun _ => 0)
  rcases sq_eq_one_iff.mp hc2 with hc | hc
  · refine ⟨Or.inl ?_, ?_⟩
    · simp [pauliAntiSign, c, hc]
    · simp only [pauliAntiSign, c, hc, Complex.one_re, Complex.ofReal_one]
      simpa [c, hc] using h1
  · refine ⟨Or.inr ?_, ?_⟩
    · simp [pauliAntiSign, c, hc]
    · simp only [pauliAntiSign, c, hc, Complex.neg_re, Complex.one_re, Complex.ofReal_neg,
        Complex.ofReal_one]
      simpa [c, hc] using h1

/-! ### Ordered Pauli Product Formula & Exact Stepwise Derivative (`eq:grad-product`) -/

/-- Single Pauli rotation `exp(-i (φ / 2) P)`. -/
def pauliRotGate {n : ℕ} (P : PauliString n) (φ : ℝ) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  unitaryEvol (pauliHerm P) (φ / 2)

lemma pauliRotGate_unitary {n : ℕ} (P : PauliString n) (φ : ℝ) :
    pauliRotGate P φ ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
  unitaryEvol_unitary (pauliHerm P) (φ / 2)

/-- Ordered product of `k` Pauli rotations starting at index `lo`:
    `pauliRotProd Q θ h lo k = rot(lo + k - 1) * ... * rot(lo + 1) * rot(lo)`. -/
def pauliRotProd {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (lo : ℕ) :
    ℕ → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0 => 1
  | k + 1 =>
      (if hk : lo + k < M then pauliRotGate (Q ⟨lo + k, hk⟩) (h * θ ⟨lo + k, hk⟩) else 1) *
        pauliRotProd Q θ h lo k

lemma pauliRotProd_unitary {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (lo k : ℕ) : pauliRotProd Q θ h lo k ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
      dsimp only [pauliRotProd]
      split_ifs with hk
      · exact Submonoid.mul_mem _ (pauliRotGate_unitary _ _) ih
      · exact Submonoid.mul_mem _ (Submonoid.one_mem _) ih

lemma pauliRotProd_add {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (lo a b : ℕ) :
    pauliRotProd Q θ h lo (a + b) = pauliRotProd Q θ h (lo + a) b * pauliRotProd Q θ h lo a := by
  induction b with
  | zero => simp [pauliRotProd]
  | succ b ih =>
      rw [← Nat.add_assoc]
      dsimp only [pauliRotProd]
      rw [ih, Matrix.mul_assoc]
      congr 1
      have hidx : lo + (a + b) = lo + a + b := by omega
      simp only [hidx]

lemma pauliRotProd_split {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (j : Fin M) :
    pauliRotProd Q θ h 0 M =
      pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val) *
        pauliRotGate (Q j) (h * θ j) *
        pauliRotProd Q θ h 0 j.val := by
  have hM : pauliRotProd Q θ h 0 M = pauliRotProd Q θ h 0 (j.val + (1 + (M - 1 - j.val))) := by
    congr 1; omega
  rw [hM, pauliRotProd_add, pauliRotProd_add, zero_add]
  have h1 : pauliRotProd Q θ h j.val 1 = pauliRotGate (Q j) (h * θ j) := by
    simp only [pauliRotProd, add_zero, j.isLt, ↓reduceDIte, Matrix.mul_one, Fin.eta]
  rw [h1, Matrix.mul_assoc]

lemma pauliRotProd_congr_update_right {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ)
    (h t : ℝ) (j : Fin M) (k : ℕ) (hk : k ≤ j.val) :
    pauliRotProd Q (Function.update θ j t) h 0 k = pauliRotProd Q θ h 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [pauliRotProd]
      rw [ih (by omega)]
      congr 1
      split_ifs with hlt
      · have hne : (⟨0 + k, hlt⟩ : Fin M) ≠ j := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [Function.update_of_ne hne]
      · rfl

lemma pauliRotProd_congr_update_left {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ)
    (h t : ℝ) (j : Fin M) (k : ℕ) :
    pauliRotProd Q (Function.update θ j t) h (j.val + 1) k = pauliRotProd Q θ h (j.val + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [pauliRotProd]
      rw [ih]
      congr 1
      split_ifs with hlt
      · have hne : (⟨j.val + 1 + k, hlt⟩ : Fin M) ≠ j := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [Function.update_of_ne hne]
      · rfl

/-- Exact derivative of the `R`-step product formula `U(θ) = S(θ)^R U_ref` (`eq:grad-product`)
    with respect to `θ_j`, yielding the common-suffix average over uniform `s ∈ Fin R`
    with conjugated Pauli `D_j = W_j Q_j W_j†` (`app_extensions.tex:267-274`). -/
theorem product_formula_deriv {n M : ℕ}
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → PauliString n) (θ : Fin M → ℝ)
    (T : ℝ) {R : ℕ} (hR : 0 < R)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ρ_ref : MState (QubitVec n)) (j : Fin M) :
    let h : ℝ := T / (R : ℝ)
    let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
      unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
    let hS : ∀ t, S t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _ =>
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary _ _ _ _ _)
    let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => (S t) ^ R * U_ref
    let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (hS t) R) hU_ref
    let ρ₀ : MState (QubitVec n) := unitaryConjState (U (θ j)) (hU (θ j)) ρ_ref
    let W_j : Matrix (QubitVec n) (QubitVec n) ℂ := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let D_j : HermitianMat (QubitVec n) ℂ := unitaryConjHerm W_j (pauliHerm (Q j))
    let V : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      (S (θ j)) ^ (R - 1 - s.val) * unitaryEvol H₀ h
    haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H)
      (T * probExpect (ProbDistribution.uniform (α := Fin R))
        (fun s => gradDir H ρ₀ (unitaryConjHerm (V s) D_j))) (θ j) := by
  intro h S hS U hU ρ₀ W_j D_j V
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let _ : NormedAlgebra ℝ (Matrix (QubitVec n) (QubitVec n) ℂ) :=
    NormedAlgebra.restrictScalars ℝ ℂ (Matrix (QubitVec n) (QubitVec n) ℂ)
  -- Step 1: Differentiate a single Trotter step `S(t)` at `t = θ j`.
  let W_L : Matrix (QubitVec n) (QubitVec n) ℂ := pauliRotProd Q θ h 0 j.val
  have hS_eq : ∀ t : ℝ, S t = unitaryEvol H₀ h * W_j * pauliRotGate (Q j) (h * t) * W_L := by
    intro t
    dsimp only [S, W_j, W_L]
    rw [pauliRotProd_split Q (Function.update θ j t) h j,
      pauliRotProd_congr_update_left, pauliRotProd_congr_update_right Q θ h t j j.val le_rfl,
      Function.update_self]
    simp only [Matrix.mul_assoc]
  have hrot_deriv : HasDerivAt (fun t : ℝ => pauliRotGate (Q j) (h * t))
      ((-Complex.I * ((h / 2 : ℝ) : ℂ)) • (pauliMat (Q j) * pauliRotGate (Q j) (h * θ j))) (θ j) := by
    have hlin : HasDerivAt (fun t : ℝ => h * t / 2) (h / 2) (θ j) := by
      have h1 : HasDerivAt (fun t : ℝ => h * t) h (θ j) := by
        simpa using (hasDerivAt_id (θ j)).const_mul h
      simpa using h1.div_const 2
    have hd := (hasDerivAt_unitaryEvol (pauliHerm (Q j)) (h * θ j / 2)).scomp (θ j) hlin
    refine hd.congr_deriv ?_
    rw [Matrix.smul_mul]
    change (h / 2 : ℝ) • ((-Complex.I) • (pauliMat (Q j) * pauliRotGate (Q j) (h * θ j))) = _
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hS_deriv : HasDerivAt S
      ((-Complex.I * ((h / 2 : ℝ) : ℂ)) •
        ((unitaryEvol H₀ h * D_j.mat * (unitaryEvol H₀ h)ᴴ) * S (θ j))) (θ j) := by
    have hfun : S = fun t => (unitaryEvol H₀ h * W_j) * pauliRotGate (Q j) (h * t) * W_L :=
      funext hS_eq
    rw [hfun]
    have hd := (hrot_deriv.const_mul (unitaryEvol H₀ h * W_j)).mul_const W_L
    refine hd.congr_deriv ?_
    have hW_u' : W_jᴴ * W_j = 1 := by
      have h1 := (Matrix.mem_unitaryGroup_iff').mp (pauliRotProd_unitary Q θ h (j.val + 1) (M - 1 - j.val))
      rwa [Matrix.star_eq_conjTranspose] at h1
    have hH0_u : (unitaryEvol H₀ h)ᴴ * unitaryEvol H₀ h = 1 := by
      have h1 := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H₀ h)
      rwa [Matrix.star_eq_conjTranspose] at h1
    dsimp only
    simp only [D_j, unitaryConjHerm_mat, pauliHerm_mat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc unitaryEvol H₀ h * W_j * (pauliMat (Q j) * pauliRotGate (Q j) (h * θ j)) * W_L
        = unitaryEvol H₀ h * W_j * pauliMat (Q j) * (W_jᴴ * W_j) * pauliRotGate (Q j) (h * θ j) * W_L := by
            rw [hW_u', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = unitaryEvol H₀ h * (W_j * pauliMat (Q j) * W_jᴴ) * ((unitaryEvol H₀ h)ᴴ * unitaryEvol H₀ h) *
            W_j * pauliRotGate (Q j) (h * θ j) * W_L := by
            rw [hH0_u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = unitaryEvol H₀ h * (W_j * pauliMat (Q j) * W_jᴴ) * (unitaryEvol H₀ h)ᴴ *
            (unitaryEvol H₀ h * W_j * pauliRotGate (Q j) (h * θ j) * W_L) := by
            simp only [Matrix.mul_assoc]
  -- Step 2: Differentiate `S(t)^m` for any `m : ℕ` by induction.
  set A₀ : Matrix (QubitVec n) (QubitVec n) ℂ := unitaryEvol H₀ h * D_j.mat * (unitaryEvol H₀ h)ᴴ
  have hpow_deriv : ∀ m : ℕ, HasDerivAt (fun t : ℝ => (S t) ^ m)
      (∑ s : Fin m, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
        (((S (θ j)) ^ (m - 1 - s.val) * A₀ * ((S (θ j)) ^ (m - 1 - s.val))ᴴ) * (S (θ j)) ^ m)) (θ j) := by
    intro m
    induction m with
    | zero =>
        simpa using hasDerivAt_const (θ j) (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
    | succ m ih =>
        have hfun : (fun t : ℝ => (S t) ^ (m + 1)) = fun t => S t * (S t) ^ m :=
          funext fun t => pow_succ' (S t) m
        rw [hfun]
        have hd := hS_deriv.mul ih
        refine hd.congr_deriv ?_
        rw [Fin.sum_univ_castSucc, add_comm]
        have hS_u : (S (θ j))ᴴ * S (θ j) = 1 := by
          have h1 := (Matrix.mem_unitaryGroup_iff').mp (hS (θ j))
          rwa [Matrix.star_eq_conjTranspose] at h1
        have hlast : (-Complex.I * ((h / 2 : ℝ) : ℂ)) • (A₀ * S (θ j)) * S (θ j) ^ m =
            (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
              (((S (θ j)) ^ (m + 1 - 1 - (Fin.last m).val) * A₀ *
                ((S (θ j)) ^ (m + 1 - 1 - (Fin.last m).val))ᴴ) * S (θ j) ^ (m + 1)) := by
          have hz : m + 1 - 1 - (Fin.last m).val = 0 := by simp
          rw [hz, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ']
        have hrest : S (θ j) *
            ∑ s : Fin m, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
              (((S (θ j)) ^ (m - 1 - s.val) * A₀ * ((S (θ j)) ^ (m - 1 - s.val))ᴴ) * S (θ j) ^ m) =
            ∑ s : Fin m, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
              (((S (θ j)) ^ (m + 1 - 1 - s.castSucc.val) * A₀ *
                ((S (θ j)) ^ (m + 1 - 1 - s.castSucc.val))ᴴ) * S (θ j) ^ (m + 1)) := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_smul]
          congr 1
          have hidx : m + 1 - 1 - s.castSucc.val = (m - 1 - s.val) + 1 := by
            simp only [Fin.val_castSucc]; omega
          rw [hidx, pow_succ', Matrix.conjTranspose_mul, pow_succ' (S (θ j)) m]
          calc S (θ j) * (S (θ j) ^ (m - 1 - s.val) * A₀ * (S (θ j) ^ (m - 1 - s.val))ᴴ * S (θ j) ^ m)
              = S (θ j) * S (θ j) ^ (m - 1 - s.val) * A₀ * (S (θ j) ^ (m - 1 - s.val))ᴴ *
                  ((S (θ j))ᴴ * S (θ j)) * S (θ j) ^ m := by
                    rw [hS_u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (S (θ j) * S (θ j) ^ (m - 1 - s.val)) * A₀ *
                  ((S (θ j) ^ (m - 1 - s.val))ᴴ * (S (θ j))ᴴ) * (S (θ j) * S (θ j) ^ m) := by
                    simp only [Matrix.mul_assoc]
        rw [hlast, hrest]
  -- Step 3: Chain with `hasDerivAt_conj_exp_val` and simplify to `T * E_s[g(V_s D_j V_s†)]`.
  set U' := (∑ s : Fin R, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
        (((S (θ j)) ^ (R - 1 - s.val) * A₀ * ((S (θ j)) ^ (R - 1 - s.val))ᴴ) * (S (θ j)) ^ R)) * U_ref
  have hU_deriv : HasDerivAt U U' (θ j) := (hpow_deriv R).mul_const U_ref
  have hE_deriv := hasDerivAt_conj_exp_val hU hU_deriv ρ_ref H
  refine hE_deriv.congr_deriv ?_
  have hre_doub :
      ((H.mat * (U' * ρ_ref.m * (U (θ j))ᴴ + U (θ j) * ρ_ref.m * U'ᴴ)).trace).re =
      2 * ((U' * ρ_ref.m * (U (θ j))ᴴ * H.mat).trace).re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 : (H.mat * (U' * ρ_ref.m * (U (θ j))ᴴ)).trace = (U' * ρ_ref.m * (U (θ j))ᴴ * H.mat).trace :=
      Matrix.trace_mul_comm _ _
    have h2 : (H.mat * (U (θ j) * ρ_ref.m * U'ᴴ)).trace = star ((U' * ρ_ref.m * (U (θ j))ᴴ * H.mat).trace) := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, H.H.eq, ρ_ref.Hermitian.eq, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, h2, Complex.star_def, Complex.conj_re]; ring
  rw [hre_doub]
  have hsum_mat :
      U' * ρ_ref.m * (U (θ j))ᴴ * H.mat =
      ∑ s : Fin R, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
        ((unitaryConjHerm (V s) D_j).mat * ρ₀.m * H.mat) := by
    have hU' : U' = ∑ s : Fin R, (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
        ((((S (θ j)) ^ (R - 1 - s.val) * A₀ * ((S (θ j)) ^ (R - 1 - s.val))ᴴ) * (S (θ j)) ^ R) * U_ref) := by
      dsimp only [U']
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mul]
    rw [hU', Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
    refine congrArg ((-Complex.I * ((h / 2 : ℝ) : ℂ)) • ·) ?_
    have hV_eq : (unitaryConjHerm (V s) D_j).mat =
        (S (θ j)) ^ (R - 1 - s.val) * A₀ * ((S (θ j)) ^ (R - 1 - s.val))ᴴ := by
      simp only [unitaryConjHerm_mat, V, A₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hρ0 : ρ₀.m = U (θ j) * ρ_ref.m * (U (θ j))ᴴ := unitaryConjState_m _ _ _
    rw [hV_eq, hρ0]
    dsimp only [U]
    simp only [Matrix.mul_assoc]
  rw [hsum_mat, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  have hterm : ∀ s : Fin R,
      2 * (((-Complex.I * ((h / 2 : ℝ) : ℂ)) • ((unitaryConjHerm (V s) D_j).mat * ρ₀.m * H.mat)).trace).re =
      h * gradDir H ρ₀ (unitaryConjHerm (V s) D_j) := by
    intro s
    set B := unitaryConjHerm (V s) D_j
    rw [Matrix.trace_smul, smul_eq_mul]
    have hconj_tr : (ρ₀.m * (H.mat * B.mat)).trace = star ((ρ₀.m * (B.mat * H.mat)).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        B.H.eq, H.H.eq, ρ₀.Hermitian.eq]
      exact Matrix.trace_mul_comm ρ₀.m (H.mat * B.mat)
    have hcyc : (B.mat * ρ₀.m * H.mat).trace = (ρ₀.m * (H.mat * B.mat)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm B.mat (ρ₀.m * H.mat), Matrix.mul_assoc]
    rw [hcyc, hconj_tr]
    unfold gradDir
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      hermCommutator_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub,
      Matrix.trace_sub, hconj_tr]
    set ztr := (ρ₀.m * (B.mat * H.mat)).trace
    have h1 : 2 * ((-Complex.I * ((h / 2 : ℝ) : ℂ)) * star ztr).re = -h * ztr.im := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    have h2 : ((Complex.I / 2 : ℂ) * (ztr - star ztr)).re = -ztr.im := by
      have hdiff : ztr - star ztr = (2 * ztr.im : ℝ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [hdiff]
      have hsimp : (Complex.I / 2 : ℂ) * ((2 * ztr.im : ℝ) * Complex.I) = ((-ztr.im : ℝ) : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast; linear_combination (ztr.im : ℂ) * hI2
      rw [hsimp, Complex.ofReal_re]
    rw [h1, h2]; ring
  simp_rw [hterm]
  unfold probExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hunif : (ProbDistribution.uniform (α := Fin R) s : ℝ) = (R : ℝ)⁻¹ := by
    simp [ProbDistribution.uniform]
  rw [hunif]
  dsimp only [h]
  ring

/-! ### Pauli Path Propagation & Randomized Sign Rounding (`app_extensions.tex:278-306`) -/

/-- Set of later anticommuting rotations `ℓ ≻ i`: `i < ℓ` and `{Q_ℓ, Q_i} = 0`. -/
def pauliPathSucc {n M : ℕ} (Q : Fin M → PauliString n) (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter (fun ℓ : Fin M => i.val < ℓ.val ∧ pauliSymplectic (Q ℓ) (Q i) = 1)

/-- Per-rotation branching normalizing constant `p_ℓ = |cos(h θ_ℓ)| + r_ℓ |sin(h θ_ℓ)|`. -/
def pauliPathP {M : ℕ} (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ) (ℓ : Fin M) : ℝ :=
  |Real.cos (h * θ ℓ)| + r ℓ * |Real.sin (h * θ ℓ)|

lemma pauliPathP_ge_one {M : ℕ} (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ) (ℓ : Fin M)
    (hr : 1 ≤ r ℓ) : 1 ≤ pauliPathP θ h r ℓ := by
  unfold pauliPathP
  have hc1 : |Real.cos (h * θ ℓ)| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |Real.sin (h * θ ℓ)| ≤ 1 := Real.abs_sin_le_one _
  have hc2 : Real.cos (h * θ ℓ) ^ 2 ≤ |Real.cos (h * θ ℓ)| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (h * θ ℓ))]
  have hs2 : Real.sin (h * θ ℓ) ^ 2 ≤ |Real.sin (h * θ ℓ)| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (h * θ ℓ))]
  have htrig := Real.sin_sq_add_cos_sq (h * θ ℓ)
  nlinarith [abs_nonneg (Real.sin (h * θ ℓ))]

/-- Path state after propagating `Q_j` through a prefix of rotations in `W_j`. -/
structure PauliPathState (n M : ℕ) where
  pauli : PauliString n
  sign : ℝ
  prob : ℝ
  weight : ℝ
  sineSet : Finset (Fin M)
  unskipped : Finset (Fin M)

/-- Single rotation propagation step (`app_extensions.tex:290-294`):
    commuting rotations are skipped deterministically; anticommuting rotations branch
    between `cos` (`branch = false`) and `sin` (`branch = true`) proportional to `|c_ℓ|, r_ℓ |s_ℓ|`. -/
def pauliPathStep {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (ℓ : Fin M) (branch : Bool) (st : PauliPathState n M) : PauliPathState n M :=
  if pauliSymplectic (Q ℓ) st.pauli = 0 then
    { st with prob := if branch = false then st.prob else 0 }
  else
    let c := Real.cos (h * θ ℓ)
    let s := Real.sin (h * θ ℓ)
    let p := pauliPathP θ h r ℓ
    if branch = false then
      { pauli := st.pauli
        sign := st.sign * (if 0 ≤ c then 1 else -1)
        prob := st.prob * (|c| / p)
        weight := st.weight * p
        sineSet := st.sineSet
        unskipped := insert ℓ st.unskipped }
    else
      { pauli := pauliMul (Q ℓ) st.pauli
        sign := st.sign * (if 0 ≤ s then 1 else -1) * pauliAntiSign (Q ℓ) st.pauli
        prob := st.prob * (r ℓ * |s| / p)
        weight := st.weight * (p / r ℓ)
        sineSet := insert ℓ st.sineSet
        unskipped := insert ℓ st.unskipped }

/-- Evaluate a length-`k` branching path starting from `Q_j` through rotations `j+1, ..., j+k`. -/
def pauliPathEval {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (j : Fin M) : (k : ℕ) → (j.val + 1 + k ≤ M) → (Fin k → Bool) → PauliPathState n M
  | 0, _, _ =>
      { pauli := Q j
        sign := 1
        prob := 1
        weight := 1
        sineSet := ∅
        unskipped := ∅ }
  | k + 1, hk, b =>
      pauliPathStep Q θ h r ⟨j.val + 1 + k, by omega⟩ (b ⟨k, by omega⟩)
        (pauliPathEval Q θ h r j k (by omega) (fun i => b ⟨i.val, by omega⟩))

private lemma zmod2_ne_zero_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))

private lemma finset_prod_subset_le_of_one_le {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) (g : α → ℝ) (hg : ∀ x, 1 ≤ g x) :
    ∏ x ∈ A, g x ≤ ∏ x ∈ B, g x := by
  rw [← Finset.prod_sdiff hAB]
  have h1 : 1 ≤ ∏ x ∈ B \ A, g x := by
    simpa using finset_prod_le_prod_real (B \ A) (fun _ => 1) g (fun _ _ => zero_le_one) (fun x _ => hg x)
  have hA : 0 ≤ ∏ x ∈ A, g x := Finset.prod_nonneg fun x _ => le_trans zero_le_one (hg x)
  nlinarith

private lemma finset_prod_le_prod_biUnion {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (f : ι → Finset α) (U : Finset α) (g : α → ℝ)
    (hsub : U ⊆ S.biUnion f) (hg : ∀ x, 1 ≤ g x) :
    ∏ x ∈ U, g x ≤ ∏ i ∈ S, ∏ x ∈ f i, g x := by
  classical
  have h1 : ∏ x ∈ U, g x ≤ ∏ x ∈ S.biUnion f, g x :=
    finset_prod_subset_le_of_one_le hsub g hg
  have h2 : ∀ T : Finset ι, ∏ x ∈ T.biUnion f, g x ≤ ∏ i ∈ T, ∏ x ∈ f i, g x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
        rw [Finset.biUnion_insert, Finset.prod_insert ha]
        have hunion : f a ∪ T.biUnion f = f a ∪ (T.biUnion f \ f a) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
        have hsdiff : ∏ x ∈ T.biUnion f \ f a, g x ≤ ∏ x ∈ T.biUnion f, g x :=
          finset_prod_subset_le_of_one_le Finset.sdiff_subset g hg
        have hfa_nn : 0 ≤ ∏ x ∈ f a, g x := Finset.prod_nonneg fun x _ => le_trans zero_le_one (hg x)
        exact mul_le_mul_of_nonneg_left (hsdiff.trans ih) hfa_nn
  exact h1.trans (h2 S)

/-- Master inductive invariants for `pauliPathEval` at any prefix length `k` (`j + 1 + k ≤ M`). -/
private lemma pauliPathEval_invariants {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ)
    (h : ℝ) (r : Fin M → ℝ) (hr_lo : ∀ i : Fin M, 1 ≤ r i) (j : Fin M) :
    ∀ (k : ℕ) (hk : j.val + 1 + k ≤ M),
      let ev := pauliPathEval Q θ h r j k hk
      (∀ b, 0 ≤ (ev b).prob) ∧
      (∑ b : Fin k → Bool, (ev b).prob = 1) ∧
      (∀ b, (ev b).sign = 1 ∨ (ev b).sign = -1) ∧
      (∑ b : Fin k → Bool, (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli =
        pauliRotProd Q θ h (j.val + 1) k * pauliMat (Q j) * (pauliRotProd Q θ h (j.val + 1) k)ᴴ) ∧
      (∀ b, (ev b).weight =
        (∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ) / (∏ i ∈ (ev b).sineSet, r i)) ∧
      (∀ b,
        (∀ i ∈ (ev b).sineSet, j.val < i.val ∧ i.val < j.val + 1 + k) ∧
        (∀ ℓ ∈ (ev b).unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + k) ∧
        pauliToSympVec (ev b).pauli = ∑ i ∈ insert j (ev b).sineSet, pauliToSympVec (Q i) ∧
        (∀ ℓ ∈ (ev b).unskipped, ∃ i ∈ insert j (ev b).sineSet, ℓ ∈ pauliPathSucc Q i)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨fun _ => by simp [pauliPathEval], ?_, fun _ => Or.inl rfl, ?_, fun _ => by simp [pauliPathEval], ?_⟩
      · simp [pauliPathEval]
      · simp [pauliPathEval, pauliRotProd]
      · intro b
        refine ⟨by simp [pauliPathEval], by simp [pauliPathEval], by simp [pauliPathEval],
          by simp [pauliPathEval]⟩
  | succ k ih =>
      intro hk
      have hk' : j.val + 1 + k ≤ M := by omega
      rcases ih hk' with ⟨hprob_nn, hprob_sum, hsign, hunb, hwt, hsets⟩
      let ℓ₀ : Fin M := ⟨j.val + 1 + k, by omega⟩
      have hp_ge1 : 1 ≤ pauliPathP θ h r ℓ₀ := pauliPathP_ge_one θ h r ℓ₀ (hr_lo ℓ₀)
      have hp_pos : 0 < pauliPathP θ h r ℓ₀ := lt_of_lt_of_le zero_lt_one hp_ge1
      have hr_pos : 0 < r ℓ₀ := lt_of_lt_of_le zero_lt_one (hr_lo ℓ₀)
      -- Equivalence `(Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool`.
      let eSplit : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p i => if hi : i.val < k then p.1 ⟨i.val, hi⟩ else p.2
          invFun := fun b => (fun i => b ⟨i.val, by omega⟩, b ⟨k, by omega⟩)
          left_inv := fun ⟨b, c⟩ => by
            ext i
            · simp [i.isLt]
            · simp
          right_inv := fun b => by
            funext i
            by_cases hi : i.val < k
            · simp [hi]
            · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
              simp [hik] }
      have heval_split : ∀ (b : Fin k → Bool) (c : Bool),
          pauliPathEval Q θ h r j (k + 1) hk (eSplit (b, c)) =
          pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b) := by
        intro b c
        have hlast : eSplit (b, c) ⟨k, by omega⟩ = c := by
          simp [eSplit]
        have hinit : (fun i : Fin k => eSplit (b, c) ⟨i.val, by omega⟩) = b := by
          funext i; simp [eSplit, i.isLt]
        change pauliPathStep Q θ h r ℓ₀ (eSplit (b, c) ⟨k, by omega⟩)
            (pauliPathEval Q θ h r j k hk' (fun i : Fin k => eSplit (b, c) ⟨i.val, by omega⟩)) =
          pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)
        rw [hlast, hinit]
      -- Property 1: `prob ≥ 0`.
      have h1 : ∀ b, 0 ≤ (pauliPathEval Q θ h r j (k + 1) hk b).prob := by
        intro b
        have hpre := hprob_nn (fun i => b ⟨i.val, by omega⟩)
        dsimp only [pauliPathEval, pauliPathStep]
        split_ifs <;> positivity
      -- Property 2: `∑ prob = 1`.
      have h2 : ∑ b : Fin (k + 1) → Bool, (pauliPathEval Q θ h r j (k + 1) hk b).prob = 1 := by
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        simp_rw [heval_split]
        have hstep_sum : ∀ b : Fin k → Bool,
            ∑ c : Bool, (pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)).prob =
            (pauliPathEval Q θ h r j k hk' b).prob := by
          intro b
          rw [Fintype.sum_bool]
          dsimp only [pauliPathStep]
          by_cases hcomm : pauliSymplectic (Q ℓ₀) (pauliPathEval Q θ h r j k hk' b).pauli = 0
          · simp [hcomm]
          · simp only [hcomm, ↓reduceIte, Bool.true_eq_false]
            have hsum_p : (pauliPathEval Q θ h r j k hk' b).prob *
                  (r ℓ₀ * |Real.sin (h * θ ℓ₀)| / pauliPathP θ h r ℓ₀) +
                (pauliPathEval Q θ h r j k hk' b).prob *
                  (|Real.cos (h * θ ℓ₀)| / pauliPathP θ h r ℓ₀) =
                (pauliPathEval Q θ h r j k hk' b).prob := by
              unfold pauliPathP at hp_pos ⊢
              field_simp [hp_pos.ne']; ring
            exact hsum_p
        simp_rw [hstep_sum]
        exact hprob_sum
      -- Property 3: `sign ∈ {1, -1}`.
      have h3 : ∀ b, (pauliPathEval Q θ h r j (k + 1) hk b).sign = 1 ∨
          (pauliPathEval Q θ h r j (k + 1) hk b).sign = -1 := by
        intro b
        set b' : Fin k → Bool := fun i => b ⟨i.val, by omega⟩
        set st := pauliPathEval Q θ h r j k hk' b'
        have hs_prev : st.sign = 1 ∨ st.sign = -1 := hsign b'
        change (pauliPathStep Q θ h r ℓ₀ (b ⟨k, by omega⟩) st).sign = 1 ∨
          (pauliPathStep Q θ h r ℓ₀ (b ⟨k, by omega⟩) st).sign = -1
        dsimp only [pauliPathStep]
        by_cases hcomm : pauliSymplectic (Q ℓ₀) st.pauli = 0
        · simpa [hcomm] using hs_prev
        · have hanti : pauliSymplectic (Q ℓ₀) st.pauli = 1 := zmod2_ne_zero_eq_one hcomm
          have has := (pauliAntiSign_spec hanti).1
          simp only [hcomm, ↓reduceIte]
          cases b ⟨k, by omega⟩
          · simp only [↓reduceIte]
            by_cases hc : 0 ≤ Real.cos (h * θ ℓ₀) <;> rcases hs_prev with hsp | hsp <;> simp [hc, hsp]
          · simp only [Bool.true_eq_false, ↓reduceIte]
            by_cases hs : 0 ≤ Real.sin (h * θ ℓ₀) <;> rcases hs_prev with hsp | hsp <;>
              rcases has with ha | ha <;> simp [hs, hsp, ha]
      -- Property 4: exact unbiasedness!
      have h4 : ∑ b : Fin (k + 1) → Bool,
            (((pauliPathEval Q θ h r j (k + 1) hk b).prob *
              (pauliPathEval Q θ h r j (k + 1) hk b).weight *
              (pauliPathEval Q θ h r j (k + 1) hk b).sign : ℝ) : ℂ) •
              pauliMat (pauliPathEval Q θ h r j (k + 1) hk b).pauli =
          pauliRotProd Q θ h (j.val + 1) (k + 1) * pauliMat (Q j) *
            (pauliRotProd Q θ h (j.val + 1) (k + 1))ᴴ := by
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        simp_rw [heval_split]
        set G := pauliRotGate (Q ℓ₀) (h * θ ℓ₀)
        have hstep_unb : ∀ b : Fin k → Bool,
            ∑ c : Bool,
              (((pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)).prob *
                (pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)).weight *
                (pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)).sign : ℝ) : ℂ) •
                pauliMat (pauliPathStep Q θ h r ℓ₀ c (pauliPathEval Q θ h r j k hk' b)).pauli =
            G * ((((pauliPathEval Q θ h r j k hk' b).prob *
              (pauliPathEval Q θ h r j k hk' b).weight *
              (pauliPathEval Q θ h r j k hk' b).sign : ℝ) : ℂ) •
              pauliMat (pauliPathEval Q θ h r j k hk' b).pauli) * Gᴴ := by
          intro b
          set st := pauliPathEval Q θ h r j k hk' b
          rw [Fintype.sum_bool, Matrix.mul_smul, Matrix.smul_mul]
          dsimp only [pauliPathStep]
          by_cases hcomm : pauliSymplectic (Q ℓ₀) st.pauli = 0
          · simp only [hcomm, ↓reduceIte, Bool.true_eq_false, zero_mul, Complex.ofReal_zero,
              zero_smul, zero_add]
            rw [show G * pauliMat st.pauli * Gᴴ = pauliMat st.pauli from
              pauli_rot_conj_comm (Q ℓ₀) st.pauli (h * θ ℓ₀ / 2) hcomm]
          · have hanti : pauliSymplectic (Q ℓ₀) st.pauli = 1 := zmod2_ne_zero_eq_one hcomm
            simp only [hcomm, ↓reduceIte, Bool.true_eq_false]
            have hconj := pauli_rot_conj_anticomm (Q ℓ₀) st.pauli (h * θ ℓ₀ / 2) hanti
            have h2a : 2 * (h * θ ℓ₀ / 2) = h * θ ℓ₀ := by ring
            rw [h2a, (pauliAntiSign_spec hanti).2] at hconj
            change _ = ((st.prob * st.weight * st.sign : ℝ) : ℂ) •
              (unitaryEvol (pauliHerm (Q ℓ₀)) (h * θ ℓ₀ / 2) * pauliMat st.pauli *
                (unitaryEvol (pauliHerm (Q ℓ₀)) (h * θ ℓ₀ / 2))ᴴ)
            rw [hconj, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
            have hcsgn : ∀ x : ℝ, |x| * (if 0 ≤ x then (1 : ℝ) else -1) = x := by
              intro x; split_ifs with hx
              · rw [abs_of_nonneg hx, mul_one]
              · rw [abs_of_neg (not_le.mp hx)]; ring
            have hcos_coef :
                (st.prob * (|Real.cos (h * θ ℓ₀)| / pauliPathP θ h r ℓ₀)) *
                  (st.weight * pauliPathP θ h r ℓ₀) *
                  (st.sign * (if 0 ≤ Real.cos (h * θ ℓ₀) then 1 else -1)) =
                st.prob * st.weight * st.sign * Real.cos (h * θ ℓ₀) := by
              have h1 : |Real.cos (h * θ ℓ₀)| * (if 0 ≤ Real.cos (h * θ ℓ₀) then (1 : ℝ) else -1) =
                  Real.cos (h * θ ℓ₀) := hcsgn _
              field_simp [hp_pos.ne']
              linear_combination st.prob * st.weight * st.sign * h1
            have hsin_coef :
                (st.prob * (r ℓ₀ * |Real.sin (h * θ ℓ₀)| / pauliPathP θ h r ℓ₀)) *
                  (st.weight * (pauliPathP θ h r ℓ₀ / r ℓ₀)) *
                  (st.sign * (if 0 ≤ Real.sin (h * θ ℓ₀) then 1 else -1) * pauliAntiSign (Q ℓ₀) st.pauli) =
                st.prob * st.weight * st.sign * (Real.sin (h * θ ℓ₀) * pauliAntiSign (Q ℓ₀) st.pauli) := by
              have h1 : |Real.sin (h * θ ℓ₀)| * (if 0 ≤ Real.sin (h * θ ℓ₀) then (1 : ℝ) else -1) =
                  Real.sin (h * θ ℓ₀) := hcsgn _
              field_simp [hp_pos.ne', hr_pos.ne']
              linear_combination st.prob * st.weight * st.sign * pauliAntiSign (Q ℓ₀) st.pauli * h1
            rw [hcos_coef, hsin_coef]
            congr 1
            · congr 1; push_cast; ring
            · congr 1; push_cast; ring
        simp_rw [hstep_unb]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hunb]
        have hrot_succ : pauliRotProd Q θ h (j.val + 1) (k + 1) =
            G * pauliRotProd Q θ h (j.val + 1) k := by
          dsimp only [pauliRotProd, G, ℓ₀]
          have hlt : j.val + 1 + k < M := by omega
          simp [hlt]
        rw [hrot_succ, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      -- Property 5 & 6: weight formula, index bounds, incidence vector, and anticommuting witness!
      have h56 : (∀ b, (pauliPathEval Q θ h r j (k + 1) hk b).weight =
          (∏ ℓ ∈ (pauliPathEval Q θ h r j (k + 1) hk b).unskipped, pauliPathP θ h r ℓ) /
            (∏ i ∈ (pauliPathEval Q θ h r j (k + 1) hk b).sineSet, r i)) ∧
        (∀ b,
          (∀ i ∈ (pauliPathEval Q θ h r j (k + 1) hk b).sineSet, j.val < i.val ∧ i.val < j.val + 1 + (k + 1)) ∧
          (∀ ℓ ∈ (pauliPathEval Q θ h r j (k + 1) hk b).unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + (k + 1)) ∧
          pauliToSympVec (pauliPathEval Q θ h r j (k + 1) hk b).pauli =
            ∑ i ∈ insert j (pauliPathEval Q θ h r j (k + 1) hk b).sineSet, pauliToSympVec (Q i) ∧
          (∀ ℓ ∈ (pauliPathEval Q θ h r j (k + 1) hk b).unskipped,
            ∃ i ∈ insert j (pauliPathEval Q θ h r j (k + 1) hk b).sineSet, ℓ ∈ pauliPathSucc Q i)) := by
        have hboth : ∀ b : Fin (k + 1) → Bool,
            let st1 := pauliPathEval Q θ h r j (k + 1) hk b
            (st1.weight = (∏ ℓ ∈ st1.unskipped, pauliPathP θ h r ℓ) / (∏ i ∈ st1.sineSet, r i)) ∧
            (∀ i ∈ st1.sineSet, j.val < i.val ∧ i.val < j.val + 1 + (k + 1)) ∧
            (∀ ℓ ∈ st1.unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + (k + 1)) ∧
            pauliToSympVec st1.pauli = ∑ i ∈ insert j st1.sineSet, pauliToSympVec (Q i) ∧
            (∀ ℓ ∈ st1.unskipped, ∃ i ∈ insert j st1.sineSet, ℓ ∈ pauliPathSucc Q i) := by
          intro b
          set b' : Fin k → Bool := fun i => b ⟨i.val, by omega⟩
          set st := pauliPathEval Q θ h r j k hk' b'
          have hwt_prev : st.weight = (∏ ℓ ∈ st.unskipped, pauliPathP θ h r ℓ) / (∏ i ∈ st.sineSet, r i) := hwt b'
          have hsine_b : ∀ i ∈ st.sineSet, j.val < i.val ∧ i.val < j.val + 1 + k := (hsets b').1
          have hunsk_b : ∀ ℓ ∈ st.unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + k := (hsets b').2.1
          have hvec_prev : pauliToSympVec st.pauli = ∑ i ∈ insert j st.sineSet, pauliToSympVec (Q i) := (hsets b').2.2.1
          have hwit_prev : ∀ ℓ ∈ st.unskipped, ∃ i ∈ insert j st.sineSet, ℓ ∈ pauliPathSucc Q i := (hsets b').2.2.2
          have hℓ0_not_sine : ℓ₀ ∉ st.sineSet := fun hm => by
            have := (hsine_b ℓ₀ hm).2; dsimp [ℓ₀] at this; omega
          have hℓ0_not_unsk : ℓ₀ ∉ st.unskipped := fun hm => by
            have := (hunsk_b ℓ₀ hm).2; dsimp [ℓ₀] at this; omega
          have hℓ0_not_ins : ℓ₀ ∉ insert j st.sineSet := by
            rw [Finset.mem_insert]; push Not
            exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [ℓ₀] at this; omega, hℓ0_not_sine⟩
          change let st1 := pauliPathStep Q θ h r ℓ₀ (b ⟨k, by omega⟩) st
            (st1.weight = (∏ ℓ ∈ st1.unskipped, pauliPathP θ h r ℓ) / (∏ i ∈ st1.sineSet, r i)) ∧
            (∀ i ∈ st1.sineSet, j.val < i.val ∧ i.val < j.val + 1 + (k + 1)) ∧
            (∀ ℓ ∈ st1.unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + (k + 1)) ∧
            pauliToSympVec st1.pauli = ∑ i ∈ insert j st1.sineSet, pauliToSympVec (Q i) ∧
            (∀ ℓ ∈ st1.unskipped, ∃ i ∈ insert j st1.sineSet, ℓ ∈ pauliPathSucc Q i)
          dsimp only [pauliPathStep]
          by_cases hcomm : pauliSymplectic (Q ℓ₀) st.pauli = 0
          · simp only [hcomm, ↓reduceIte]
            exact ⟨hwt_prev,
              fun i hi => ⟨(hsine_b i hi).1, by have := (hsine_b i hi).2; omega⟩,
              fun ℓ hℓ => ⟨(hunsk_b ℓ hℓ).1, by have := (hunsk_b ℓ hℓ).2; omega⟩,
              hvec_prev, hwit_prev⟩
          · have hanti : pauliSymplectic (Q ℓ₀) st.pauli = 1 := zmod2_ne_zero_eq_one hcomm
            -- Since `pauliSymplectic (Q ℓ₀) st.pauli = 1`, some `i ∈ insert j st.sineSet` anticommutes with `Q ℓ₀`.
            have hwit_ℓ0 : ∃ i ∈ insert j st.sineSet, ℓ₀ ∈ pauliPathSucc Q i := by
              have hsum1 : ∑ i ∈ insert j st.sineSet, pauliSymplectic (Q ℓ₀) (Q i) = 1 := by
                rw [← pauliSymplectic_of_sympVec_sum (insert j st.sineSet) (Q ℓ₀) Q st.pauli hvec_prev, hanti]
              have hex : ∃ i ∈ insert j st.sineSet, pauliSymplectic (Q ℓ₀) (Q i) ≠ 0 := by
                by_contra hall; push Not at hall
                have h0 : ∑ i ∈ insert j st.sineSet, pauliSymplectic (Q ℓ₀) (Q i) = 0 :=
                  Finset.sum_eq_zero hall
                rw [h0] at hsum1; exact zero_ne_one hsum1
              rcases hex with ⟨i, hi_mem, hi_ne⟩
              refine ⟨i, hi_mem, ?_⟩
              simp only [pauliPathSucc, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, zmod2_ne_zero_eq_one hi_ne⟩
              rcases Finset.mem_insert.mp hi_mem with rfl | his
              · dsimp [ℓ₀]; omega
              · have := (hsine_b i his).2; dsimp [ℓ₀]; omega
            simp only [hcomm, ↓reduceIte]
            cases b ⟨k, by omega⟩
            · simp only [↓reduceIte]
              refine ⟨?_, ?_, ?_, hvec_prev, ?_⟩
              · rw [Finset.prod_insert hℓ0_not_unsk, hwt_prev]; ring
              · intro i hi; exact ⟨(hsine_b i hi).1, by have := (hsine_b i hi).2; omega⟩
              · intro ℓ hℓ
                rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
                · dsimp [ℓ₀]; omega
                · exact ⟨(hunsk_b ℓ hℓ').1, by have := (hunsk_b ℓ hℓ').2; omega⟩
              · intro ℓ hℓ
                rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
                · exact hwit_ℓ0
                · exact hwit_prev ℓ hℓ'
            · simp only [Bool.true_eq_false, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [Finset.prod_insert hℓ0_not_unsk, Finset.prod_insert hℓ0_not_sine, hwt_prev]
                have hprod_ne : ∏ i ∈ st.sineSet, r i ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun i _ => (lt_of_lt_of_le zero_lt_one (hr_lo i)).ne'
                field_simp [hr_pos.ne', hprod_ne]
              · intro i hi
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · dsimp [ℓ₀]; omega
                · exact ⟨(hsine_b i hi').1, by have := (hsine_b i hi').2; omega⟩
              · intro ℓ hℓ
                rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
                · dsimp [ℓ₀]; omega
                · exact ⟨(hunsk_b ℓ hℓ').1, by have := (hunsk_b ℓ hℓ').2; omega⟩
              · rw [pauliToSympVec_mul, hvec_prev, Finset.insert_comm j ℓ₀ st.sineSet,
                  Finset.sum_insert hℓ0_not_ins]
              · intro ℓ hℓ
                have hsub_ins : insert j st.sineSet ⊆ insert j (insert ℓ₀ st.sineSet) := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx')
                rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
                · rcases hwit_ℓ0 with ⟨i, hi, hw⟩; exact ⟨i, hsub_ins hi, hw⟩
                · rcases hwit_prev ℓ hℓ' with ⟨i, hi, hw⟩; exact ⟨i, hsub_ins hi, hw⟩
        exact ⟨fun b => (hboth b).1, fun b => (hboth b).2⟩
      exact ⟨h1, h2, h3, h4, h56.1, h56.2⟩

/-- **Product-Formula Pauli Path Propagation & Sign Rounding (`app_extensions.tex:278-306`):**
    Given Pauli rotations `Q : Fin M → PauliString n`, angles `θ`, step `h`, and weights
    `1 ≤ r_i ≤ e` obeying `∏_{ℓ ≻ i} (|cos(h θ_ℓ)| + r_ℓ |sin(h θ_ℓ)|) ≤ r_i`, for any
    `j : Fin M` with suffix `W_j = ∏_{ℓ = M}^{j+1} e^{-i h θ_ℓ Q_ℓ / 2}`:
    1. The branching path distribution `pathDist` over `Fin (M - 1 - j) → Bool` is a valid
       `ProbDistribution` with exact unbiased Pauli expectation `E[w σ P] = W_j Q_j W_j†`.
    2. Every path weight satisfies `0 ≤ w ≤ r_j ≤ e < 3`.
    3. Multiplying by a `{±1}` coin of conditional mean `w / 3` gives a valid joint distribution
       `jointDist` of signed Pauli strings `Q̃ = ± P` with exact expectation `E[3 Q̃] = W_j Q_j W_j†`.
    4. Every sampled Pauli string `P` has binary incidence vector `J b : Fin M → ZMod 2` with
       `pauliToSympVec P = ∑ i, J b i • pauliToSympVec (Q i)`. -/
theorem product_formula_pauli_path_sampling {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (j : Fin M) :
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let ev := pauliPathEval Q θ h r j (M - 1 - j.val) (by omega)
    ∃ (pathDist : ProbDistribution (Fin (M - 1 - j.val) → Bool))
      (jointDist : ProbDistribution ((Fin (M - 1 - j.val) → Bool) × Bool)),
      (∀ b, (pathDist b : ℝ) = (ev b).prob) ∧
      (∑ b : Fin (M - 1 - j.val) → Bool,
        (((pathDist b : ℝ) * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli =
          W_j * pauliMat (Q j) * W_jᴴ) ∧
      (∀ b, 0 ≤ (ev b).weight ∧ (ev b).weight ≤ r j ∧ r j ≤ Real.exp 1 ∧ Real.exp 1 < 3) ∧
      (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        (((jointDist bc : ℝ) * (3 * (if bc.2 then (ev bc.1).sign else -(ev bc.1).sign)) : ℝ) : ℂ) •
          pauliMat (ev bc.1).pauli =
          W_j * pauliMat (Q j) * W_jᴴ) ∧
      (∀ b, pauliToSympVec (ev b).pauli =
        ∑ i : Fin M, (if i ∈ insert j (ev b).sineSet then (1 : ZMod 2) else 0) • pauliToSympVec (Q i)) := by
  intro W_j ev
  rcases pauliPathEval_invariants Q θ h r hr_lo j (M - 1 - j.val) (by omega) with
    ⟨hprob_nn, hprob_sum, _hsign, hunb, hwt, hsets⟩
  have hexp_lt3 : Real.exp 1 < 3 := by
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
      have := Real.add_one_le_exp (-1 / 8 : ℝ); linarith
    have h2 : Real.exp (1 / 8) ≤ 8 / 7 := by
      rw [show (1 / 8 : ℝ) = -(-1 / 8) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have h3 : Real.exp 1 = Real.exp (1 / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 8).trans_lt (by norm_num)
  -- Weight bound `0 ≤ (ev b).weight ≤ r j ≤ e < 3`.
  have hwt_bound : ∀ b, 0 ≤ (ev b).weight ∧ (ev b).weight ≤ r j ∧ r j ≤ Real.exp 1 ∧ Real.exp 1 < 3 := by
    intro b
    rcases hsets b with ⟨hsine_b, _, _, hwit⟩
    have hnum_nn : 0 ≤ ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ :=
      Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ))
    have hden_pos : 0 < ∏ i ∈ (ev b).sineSet, r i :=
      Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hr_lo i)
    have hsub : (ev b).unskipped ⊆ (insert j (ev b).sineSet).biUnion (pauliPathSucc Q) := by
      intro ℓ hℓ
      rw [Finset.mem_biUnion]
      exact hwit ℓ hℓ
    have hbiU : ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ ≤
        ∏ i ∈ insert j (ev b).sineSet, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ :=
      finset_prod_le_prod_biUnion _ _ _ _ hsub fun ℓ => pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)
    have hprod_r : ∏ i ∈ insert j (ev b).sineSet, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤
        ∏ i ∈ insert j (ev b).sineSet, r i :=
      finset_prod_le_prod_real _ _ _
        (fun i _ => Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)))
        (fun i _ => hr_prod i)
    have hj_not : j ∉ (ev b).sineSet := fun hm => by
      have := (hsine_b j hm).1; omega
    have hprod_split : ∏ i ∈ insert j (ev b).sineSet, r i = r j * ∏ i ∈ (ev b).sineSet, r i :=
      Finset.prod_insert hj_not
    have hle_rj : (ev b).weight ≤ r j := by
      rw [hwt b, div_le_iff₀ hden_pos]
      exact (hbiU.trans hprod_r).trans_eq hprod_split
    exact ⟨by rw [hwt b]; exact div_nonneg hnum_nn hden_pos.le, hle_rj, hr_hi j, hexp_lt3⟩
  -- Construct `pathDist` and `jointDist` as genuine `ProbDistribution` objects.
  let pathDist : ProbDistribution (Fin (M - 1 - j.val) → Bool) :=
    ProbDistribution.mk' (fun b => (ev b).prob) hprob_nn hprob_sum
  have hcoin_nn : ∀ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
      0 ≤ (ev bc.1).prob * (if bc.2 then (1 + (ev bc.1).weight / 3) / 2 else (1 - (ev bc.1).weight / 3) / 2) := by
    rintro ⟨b, c⟩
    rcases hwt_bound b with ⟨hw0, hwr, hre, he3⟩
    have hw3 : (ev b).weight ≤ 3 := by linarith
    refine mul_nonneg (hprob_nn b) ?_
    cases c <;> simp <;> linarith
  let jointDist : ProbDistribution ((Fin (M - 1 - j.val) → Bool) × Bool) :=
    ProbDistribution.mk'
      (fun bc => (ev bc.1).prob *
        (if bc.2 then (1 + (ev bc.1).weight / 3) / 2 else (1 - (ev bc.1).weight / 3) / 2))
      hcoin_nn
      (by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ b, ∑ c : Bool,
            (ev b).prob * (if c then (1 + (ev b).weight / 3) / 2 else (1 - (ev b).weight / 3) / 2) =
            (ev b).prob := by
          intro b; rw [Fintype.sum_bool]; simp; ring
        simp_rw [hinner]
        exact hprob_sum)
  refine ⟨pathDist, jointDist, fun _ => rfl, hunb, hwt_bound, ?_, ?_⟩
  · -- Randomized sign rounding expectation `E[3 Q̃] = E[w σ P] = W_j Q_j W_j†`.
    rw [Fintype.sum_prod_type]
    have hround : ∀ b : Fin (M - 1 - j.val) → Bool,
        ∑ c : Bool,
          (((jointDist (b, c) : ℝ) * (3 * (if c then (ev b).sign else -(ev b).sign)) : ℝ) : ℂ) •
            pauliMat (ev b).pauli =
        (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli := by
      intro b
      rw [Fintype.sum_bool, ← add_smul]
      congr 1
      change ((((ev b).prob * ((1 + (ev b).weight / 3) / 2) * (3 * (ev b).sign) : ℝ) : ℂ) +
        (((ev b).prob * ((1 - (ev b).weight / 3) / 2) * (3 * -(ev b).sign) : ℝ) : ℂ)) = _
      push_cast; ring
    simp_rw [hround]
    exact hunb
  · -- Binary incidence representation over `Fin M`.
    intro b
    rw [(hsets b).2.2.1]
    have hsum : ∑ i : Fin M, (if i ∈ insert j (ev b).sineSet then (1 : ZMod 2) else 0) • pauliToSympVec (Q i) =
        ∑ i ∈ insert j (ev b).sineSet, pauliToSympVec (Q i) := by
      simp_rw [ite_smul, one_smul, zero_smul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    exact hsum.symm

/-- Sufficient condition 1 (`app_extensions.tex:286-287`):
    if `d_R = max_i ∑_{ℓ ≻ i} |sin(h θ_ℓ)| ≤ 1 / e`, then `r_i = e` satisfies the path bound. -/
theorem pauli_path_bound_small_step {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (hdR : ∀ i : Fin M, ∑ ℓ ∈ pauliPathSucc Q i, |Real.sin (h * θ ℓ)| ≤ (Real.exp 1)⁻¹) :
    ∀ i : Fin M,
      ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h (fun _ => Real.exp 1) ℓ ≤ Real.exp 1 := by
  intro i
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpt : ∀ ℓ ∈ pauliPathSucc Q i,
      pauliPathP θ h (fun _ => Real.exp 1) ℓ ≤ Real.exp (Real.exp 1 * |Real.sin (h * θ ℓ)|) := by
    intro ℓ _
    unfold pauliPathP
    have hcos : |Real.cos (h * θ ℓ)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos (h * θ ℓ)| + Real.exp 1 * |Real.sin (h * θ ℓ)|
        ≤ 1 + Real.exp 1 * |Real.sin (h * θ ℓ)| := by linarith
      _ = Real.exp 1 * |Real.sin (h * θ ℓ)| + 1 := by ring
      _ ≤ Real.exp (Real.exp 1 * |Real.sin (h * θ ℓ)|) := Real.add_one_le_exp _
  calc ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h (fun _ => Real.exp 1) ℓ
      ≤ ∏ ℓ ∈ pauliPathSucc Q i, Real.exp (Real.exp 1 * |Real.sin (h * θ ℓ)|) :=
        finset_prod_le_prod_real _ _ _
          (fun ℓ _ => by unfold pauliPathP; positivity)
          hpt
    _ = Real.exp (∑ ℓ ∈ pauliPathSucc Q i, Real.exp 1 * |Real.sin (h * θ ℓ)|) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (Real.exp 1 * ∑ ℓ ∈ pauliPathSucc Q i, |Real.sin (h * θ ℓ)|) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (Real.exp 1 * (Real.exp 1)⁻¹) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdR i) hexp_pos.le)
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ hexp_pos.ne']

/-- Sufficient condition 2 (`app_extensions.tex:287-288`):
    if all rotations are Clifford (`|cos(h θ_ℓ)| = 1 ∨ |sin(h θ_ℓ)| = 1`), then `r_i = 1` works. -/
theorem pauli_path_bound_clifford {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (hClif : ∀ ℓ : Fin M, |Real.cos (h * θ ℓ)| = 1 ∨ |Real.sin (h * θ ℓ)| = 1) :
    ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h (fun _ => 1) ℓ = 1 := by
  intro i
  refine Finset.prod_eq_one fun ℓ _ => ?_
  unfold pauliPathP
  have htrig := Real.sin_sq_add_cos_sq (h * θ ℓ)
  rcases hClif ℓ with hc | hs
  · have hc2 : Real.cos (h * θ ℓ) ^ 2 = 1 := by rw [← sq_abs, hc]; norm_num
    have hs0 : Real.sin (h * θ ℓ) = 0 := by nlinarith
    rw [hc, hs0]; simp
  · have hs2 : Real.sin (h * θ ℓ) ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    have hc0 : Real.cos (h * θ ℓ) = 0 := by nlinarith
    rw [hs, hc0]; simp

/-! ### Commutation Matrix Incidence Factorization, Rank Preservation & Flag Invariance -/

/-- **Pauli Product Commutation Matrix & Flag Invariance (`app_extensions.tex:312-315`):**
    If every Pauli string `R a` (`a : Fin K`) is a product of strings from `Q : Fin M → PauliString n`
    with binary incidence matrix `J : Matrix (Fin K) (Fin M) (ZMod 2)`:
    1. `pauliCommMatrix R = J * pauliCommMatrix Q * Jᵀ`.
    2. `(pauliCommMatrix R).rank ≤ (pauliCommMatrix Q).rank` (hence `≤ 2 d₀` when `rank(C₀) = 2 d₀`).
    3. Prepending any common flag Pauli `p₀` (in particular `-Y`, i.e., `p₀ = .Y`) preserves the
       exact binary commutation matrix and its rank. -/
theorem pauli_product_comm_rank_le {n M K : ℕ}
    (Q : Fin M → PauliString n) (R : Fin K → PauliString n)
    (J : Matrix (Fin K) (Fin M) (ZMod 2))
    (hinc : ∀ a : Fin K, pauliToSympVec (R a) = ∑ i : Fin M, J a i • pauliToSympVec (Q i)) :
    pauliCommMatrix R = J * pauliCommMatrix Q * Jᵀ ∧
    (pauliCommMatrix R).rank ≤ (pauliCommMatrix Q).rank ∧
    (∀ p₀ : Pauli1, pauliCommMatrix (fun a : Fin K => Fin.cons p₀ (R a)) = pauliCommMatrix R) ∧
    (pauliCommMatrix (fun a : Fin K => Fin.cons Pauli1.Y (R a))).rank ≤ (pauliCommMatrix Q).rank := by
  let V_Q : Matrix (Fin M) (Fin n × Fin 2) (ZMod 2) := Matrix.of fun i x => pauliToSympVec (Q i) x
  let V_R : Matrix (Fin K) (Fin n × Fin 2) (ZMod 2) := Matrix.of fun a x => pauliToSympVec (R a) x
  have hVR : V_R = J * V_Q := by
    ext a x
    simp only [V_R, V_Q, Matrix.of_apply, Matrix.mul_apply, hinc a, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hcomm_eq : pauliCommMatrix R = J * pauliCommMatrix Q * Jᵀ := by
    rw [pauliCommMatrix_eq_factor R, pauliCommMatrix_eq_factor Q]
    change V_R * sympFormMatrix n * V_Rᵀ = J * (V_Q * sympFormMatrix n * V_Qᵀ) * Jᵀ
    rw [hVR, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hrank_le : (pauliCommMatrix R).rank ≤ (pauliCommMatrix Q).rank := by
    rw [hcomm_eq]
    calc (J * pauliCommMatrix Q * Jᵀ).rank
        ≤ (J * pauliCommMatrix Q).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (pauliCommMatrix Q).rank := Matrix.rank_mul_le_right _ _
  have hflag : ∀ p₀ : Pauli1,
      pauliCommMatrix (fun a : Fin K => Fin.cons p₀ (R a)) = pauliCommMatrix R := by
    intro p₀
    ext a b
    simp only [pauliCommMatrix, Matrix.of_apply, pauliSymplectic, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hself : pauli1Symplectic p₀ p₀ = 0 := by cases p₀ <;> decide
    rw [hself, zero_add]
  refine ⟨hcomm_eq, hrank_le, hflag, ?_⟩
  rw [hflag .Y]
  exact hrank_le

end ProductFormulaPauliPaths

/-! ## Section 5: Query & Copy Lower Bounds Under a Variance Promise (`app_extensions.tex:402-464`) -/

section VariancePromiseLowerBounds

/-! ### Computational-Basis, Qubit-Sign & Jordan-Wigner Action Helpers -/

/-- Qubit sign `qSign 0 = +1`, `qSign 1 = -1` (eigenvalue of `Z`). -/
def qSign (b : Qubit) : ℝ := if b = 0 then 1 else -1

/-- Flip qubit `j` in a bitstring `s : QubitVec k`. -/
def flipBit {k : ℕ} (s : QubitVec k) (j : Fin k) : QubitVec k :=
  Function.update s j (1 - s j)

lemma qSign_sq (b : Qubit) : qSign b ^ 2 = 1 := by
  fin_cases b <;> norm_num [qSign]

lemma qSign_flip (b : Qubit) : qSign (1 - b) = -qSign b := by
  fin_cases b <;> norm_num [qSign]

lemma flipBit_involutive {k : ℕ} (s : QubitVec k) (j : Fin k) :
    flipBit (flipBit s j) j = s := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [flipBit, Function.update_self]
    have hq : ∀ b : Qubit, 1 - (1 - b) = b := by decide
    exact hq (s i)
  · simp [flipBit, Function.update_of_ne hi]

lemma flipBit_eq_iff {k : ℕ} (s₁ s₂ : QubitVec k) (j : Fin k) :
    flipBit s₁ j = flipBit s₂ j ↔ s₁ = s₂ :=
  ⟨fun h => by rw [← flipBit_involutive s₁ j, ← flipBit_involutive s₂ j, h], fun h => by rw [h]⟩

/-- Computational basis vector `|x⟩` in `α → ℂ`. -/
def basisVec {α : Type*} [DecidableEq α] (x : α) : α → ℂ :=
  fun y => if y = x then 1 else 0

/-- Computational basis ket `|x⟩ : Ket α`. -/
def basisKet {α : Type*} [Fintype α] [DecidableEq α] (x : α) : Ket α :=
  ⟨basisVec x, by
    rw [Finset.sum_eq_single x]
    · simp [basisVec]
    · intro y _ hy; simp [basisVec, hy]
    · simp⟩

lemma vecInner_basisVec {α : Type*} [Fintype α] [DecidableEq α] (x y : α) :
    vecInner (basisVec x) (basisVec y) = if x = y then 1 else 0 := by
  unfold vecInner basisVec
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y <;> simp [h]
  · intro z _ hz; simp [hz]
  · simp

lemma vecNormSq_basisVec {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    vecNormSq (basisVec x) = 1 := by
  have h := vecInner_self_eq_ofReal (basisVec x)
  rw [vecInner_basisVec] at h
  exact Complex.ofReal_injective (by simpa using h.symm)

private lemma qubit_eq_zero_or_one_core (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma singleQubitPauli_Z_mulVec_basis {n : ℕ} (j : Fin n) (x : QubitVec n) :
    pauliMat (singleQubitPauli j .Z) *ᵥ basisVec x = (qSign (x j) : ℂ) • basisVec x := by
  funext y
  simp only [Matrix.mulVec, dotProduct, basisVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, pauliMat_apply]
    by_cases hxy : y = x
    · subst hxy
      rw [Finset.prod_eq_single j]
      · simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, qSign]
        rcases qubit_eq_zero_or_one_core (y j) with h0 | h1
        · simp [h0, Qubit.Z]
        · have h10 : (1 : Qubit) ≠ 0 := by decide
          simp [h1, h10, Qubit.Z]
      · intro i _ hi; simp [singleQubitPauli, hi, pauli1Mat]
      · simp
    · simp only [hxy, ↓reduceIte, mul_zero]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hij : i = j
      · subst hij
        simp only [singleQubitPauli, ↓reduceIte, pauli1Mat]
        rcases qubit_eq_zero_or_one_core (y i) with h1 | h1 <;>
          rcases qubit_eq_zero_or_one_core (x i) with h2 | h2
        · exact (hi (by rw [h1, h2])).elim
        · simp [h1, h2, Qubit.Z]
        · simp [h1, h2, Qubit.Z]
        · exact (hi (by rw [h1, h2])).elim
      · simp [singleQubitPauli, hij, pauli1Mat, hi]
  · intro z _ hz; simp [hz]
  · simp

lemma singleQubitPauli_X_mulVec_basis {n : ℕ} (j : Fin n) (x : QubitVec n) :
    pauliMat (singleQubitPauli j .X) *ᵥ basisVec x = basisVec (flipBit x j) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, basisVec]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, pauliMat_apply]
    by_cases hxy : y = flipBit x j
    · subst hxy
      simp only [↓reduceIte]
      rw [Finset.prod_eq_single j]
      · simp only [singleQubitPauli, ↓reduceIte, pauli1Mat, flipBit, Function.update_self]
        rcases qubit_eq_zero_or_one_core (x j) with h0 | h1
        · simp [h0, Qubit.X]
        · simp [h1, Qubit.X]
      · intro i _ hi
        simp [singleQubitPauli, hi, pauli1Mat, Matrix.one_apply, flipBit]
      · simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin n, y i ≠ flipBit x j i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hij : i = j
      · subst hij
        simp only [singleQubitPauli, ↓reduceIte, pauli1Mat]
        simp only [flipBit, Function.update_self] at hi
        rcases qubit_eq_zero_or_one_core (y i) with h1 | h1 <;>
          rcases qubit_eq_zero_or_one_core (x i) with h2 | h2
        · simp [h1, h2, Qubit.X]
        · rw [h1, h2] at hi; exact (hi (by decide)).elim
        · rw [h1, h2] at hi; exact (hi (by decide)).elim
        · simp [h1, h2, Qubit.X]
      · simp only [flipBit, Function.update_of_ne hij] at hi
        simp [singleQubitPauli, hij, pauli1Mat, hi]
  · intro z _ hz; simp [hz]
  · simp

lemma jwSign_sq_one {n : ℕ} (j : Fin n) (y : QubitVec n) : jwSign j y * jwSign j y = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

lemma jwSign_star {n : ℕ} (j : Fin n) (y : QubitVec n) : star (jwSign j y) = jwSign j y := by
  unfold jwSign
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma jwSign_update_self {n : ℕ} (j : Fin n) (x : QubitVec n) (b : Qubit) :
    jwSign j (Function.update x j b) = jwSign j x := by
  unfold jwSign
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by subst h; omega
    simp [hlt, Function.update_of_ne hne]
  · simp [hlt]

lemma fermiAnn_mulVec_basis (n : ℕ) (j : Fin n) (x : QubitVec n) :
    fermiAnn n j *ᵥ basisVec x =
      if x j = 1 then jwSign j x • basisVec (Function.update x j 0) else 0 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, basisVec]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, fermiAnn_apply]
    have hiff : ((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 0) ↔ y = Function.update x j 0 := by
      constructor
      · rintro ⟨ho, hj⟩
        funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [Function.update_of_ne hi, ho i hi]
      · rintro rfl
        exact ⟨fun i hi => Function.update_of_ne hi _ _, Function.update_self _ _ _⟩
    by_cases hx1 : x j = 1
    · by_cases hy : y = Function.update x j 0
      · subst hy
        simp [hx1, basisVec]
        intro i hi hne
        exact (hne (Function.update_of_ne hi _ _)).elim
      · have hcond : ¬((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 0) := fun hc => hy (hiff.mp hc)
        have hneg : ¬((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 0 ∧ x j = 1) := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp only [hneg, ↓reduceIte]
        simp only [hx1, ↓reduceIte, Pi.smul_apply, smul_eq_mul, basisVec, hy, mul_zero]
    · simp [hx1]
  · intro z _ hz; simp [hz]
  · simp

lemma fermiCre_mulVec_basis (n : ℕ) (j : Fin n) (x : QubitVec n) :
    fermiCre n j *ᵥ basisVec x =
      if x j = 0 then jwSign j x • basisVec (Function.update x j 1) else 0 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, basisVec]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, fermiCre_apply]
    have hiff : ((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 1) ↔ y = Function.update x j 1 := by
      constructor
      · rintro ⟨ho, hj⟩
        funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [Function.update_of_ne hi, ho i hi]
      · rintro rfl
        exact ⟨fun i hi => Function.update_of_ne hi _ _, Function.update_self _ _ _⟩
    by_cases hx0 : x j = 0
    · by_cases hy : y = Function.update x j 1
      · subst hy
        simp [hx0, basisVec]
        intro i hi hne
        exact (hne (Function.update_of_ne hi _ _)).elim
      · have hcond : ¬((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 1) := fun hc => hy (hiff.mp hc)
        have hneg : ¬((∀ i : Fin n, i ≠ j → y i = x i) ∧ y j = 1 ∧ x j = 0) := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp only [hneg, ↓reduceIte]
        simp only [hx0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, basisVec, hy, mul_zero]
    · simp [hx0]
  · intro z _ hz; simp [hz]
  · simp

/-! ### Fermionic Variance Family (`app_extensions.tex:408-427`) -/

/-- Index set of double excitations emptying mode `0` and a second occupied mode `0 < i₂ < n/2`
    into two virtual modes `n/2 ≤ a₁ < a₂ < n`. Its cardinality is `(n/2 - 1) * C(n - n/2, 2)`. -/
def DoubleIdx (n : ℕ) : Type :=
  { t : Fin n × Fin n × Fin n //
    0 < t.1.val ∧ t.1.val < n / 2 ∧ n / 2 ≤ t.2.1.val ∧ t.2.1.val < t.2.2.val }

instance (n : ℕ) : DecidableEq (DoubleIdx n) := by unfold DoubleIdx; infer_instance
instance (n : ℕ) : Fintype (DoubleIdx n) := by unfold DoubleIdx; infer_instance

/-- Exact count `r = (n/2 - 1) * choose (n - n/2) 2 = Θ(n^3)` of doubles emptying mode `0`. -/
lemma card_doubleIdx (n : ℕ) :
    Fintype.card (DoubleIdx n) = (n / 2 - 1) * Nat.choose (n - n / 2) 2 := by
  let S2 := Finset.powersetCard 2 (Finset.univ : Finset (Fin (n - n / 2)))
  let DSub := { t : Fin n × Fin n × Fin n //
    0 < t.1.val ∧ t.1.val < n / 2 ∧ n / 2 ≤ t.2.1.val ∧ t.2.1.val < t.2.2.val }
  let e : DSub ≃ Fin (n / 2 - 1) × { s : Finset (Fin (n - n / 2)) // s ∈ S2 } :=
    { toFun := fun idx =>
        (⟨idx.1.1.val - 1, by have := idx.2; omega⟩,
         ⟨{⟨idx.1.2.1.val - n / 2, by have := idx.2; have := idx.1.2.1.isLt; omega⟩,
           ⟨idx.1.2.2.val - n / 2, by have := idx.2; have := idx.1.2.2.isLt; omega⟩}, by
            simp only [S2, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            rw [Finset.card_pair]
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            have := idx.2
            omega⟩)
      invFun := fun ⟨u, ⟨s, hs⟩⟩ =>
        have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let p₁ := s.min' hne
        let p₂ := s.max' hne
        have hlt : p₁ < p₂ := by
          rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
          have h1 : p₁ = min x y := by
            dsimp only [p₁]
            apply le_antisymm
            · exact le_min (Finset.min'_le _ _ (by simp)) (Finset.min'_le _ _ (by simp))
            · exact Finset.le_min' _ _ _ fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact min_le_left _ _
                · rw [Finset.mem_singleton.mp hz']; exact min_le_right _ _
          have h2 : p₂ = max x y := by
            dsimp only [p₂]
            apply le_antisymm
            · exact Finset.max'_le _ _ _ fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact le_max_left _ _
                · rw [Finset.mem_singleton.mp hz']; exact le_max_right _ _
            · exact max_le (Finset.le_max' _ _ (by simp)) (Finset.le_max' _ _ (by simp))
          rw [h1, h2]
          rcases lt_or_gt_of_ne hxy with h | h
          · rwa [min_eq_left h.le, max_eq_right h.le]
          · rwa [min_eq_right h.le, max_eq_left h.le]
        ⟨(⟨u.val + 1, by have := u.isLt; omega⟩,
          ⟨n / 2 + p₁.val, by have := p₁.isLt; omega⟩,
          ⟨n / 2 + p₂.val, by have := p₂.isLt; omega⟩), by
          refine ⟨by dsimp; omega, by dsimp; have := u.isLt; omega, by dsimp; omega, ?_⟩
          dsimp
          have hval : p₁.val < p₂.val := hlt
          omega⟩
      left_inv := fun idx => by
        apply Subtype.ext
        rcases idx with ⟨⟨i₂, a₁, a₂⟩, h0, hi2, ha1, ha12⟩
        dsimp only at h0 hi2 ha1 ha12
        let p₁ : Fin (n - n / 2) := ⟨a₁.val - n / 2, by have := a₁.isLt; omega⟩
        let p₂ : Fin (n - n / 2) := ⟨a₂.val - n / 2, by have := a₂.isLt; omega⟩
        have hp12 : p₁ < p₂ := by
          change p₁.val < p₂.val; dsimp [p₁, p₂]; omega
        have hmin : ({p₁, p₂} : Finset (Fin (n - n / 2))).min' (by simp) = p₁ := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by simp)
          · exact Finset.le_min' _ _ _ fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact le_rfl
              · exact (Finset.mem_singleton.mp hz').symm ▸ hp12.le
        have hmax : ({p₁, p₂} : Finset (Fin (n - n / 2))).max' (by simp) = p₂ := by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hp12.le
              · exact (Finset.mem_singleton.mp hz').le
          · exact Finset.le_max' _ _ (by simp)
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply Prod.ext
          · apply Fin.ext
            change n / 2 + (({p₁, p₂} : Finset (Fin (n - n / 2))).min' (by simp)).val = a₁.val
            rw [hmin]; dsimp [p₁]; omega
          · apply Fin.ext
            change n / 2 + (({p₁, p₂} : Finset (Fin (n - n / 2))).max' (by simp)).val = a₂.val
            rw [hmax]; dsimp [p₂]; omega
      right_inv := fun p => by
        rcases p with ⟨u, ⟨s, hs⟩⟩
        have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, y, hxy, hs_eq⟩ := Finset.card_eq_two.mp hcard
        have hmin : s.min' hne = min x y := by
          apply le_antisymm
          · exact le_min (Finset.min'_le _ _ (by rw [hs_eq]; simp))
              (Finset.min'_le _ _ (by rw [hs_eq]; simp))
          · exact Finset.le_min' _ _ _ fun w hw => by
              rw [hs_eq] at hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact min_le_left _ _
              · rw [Finset.mem_singleton.mp hw']; exact min_le_right _ _
        have hmax : s.max' hne = max x y := by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun w hw => by
              rw [hs_eq] at hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact le_max_left _ _
              · rw [Finset.mem_singleton.mp hw']; exact le_max_right _ _
          · exact max_le (Finset.le_max' _ _ (by rw [hs_eq]; simp))
              (Finset.le_max' _ _ (by rw [hs_eq]; simp))
        apply Prod.ext
        · apply Fin.ext; dsimp
        · apply Subtype.ext
          ext z
          change z ∈ ({⟨n / 2 + (s.min' hne).val - n / 2, _⟩,
            ⟨n / 2 + (s.max' hne).val - n / 2, _⟩} : Finset (Fin (n - n / 2))) ↔ z ∈ s
          have h1 : (⟨n / 2 + (s.min' hne).val - n / 2, by have := (s.min' hne).isLt; omega⟩ :
              Fin (n - n / 2)) = min x y :=
            Fin.ext (by dsimp only; rw [hmin]; exact Nat.add_sub_cancel_left _ _)
          have h2 : (⟨n / 2 + (s.max' hne).val - n / 2, by have := (s.max' hne).isLt; omega⟩ :
              Fin (n - n / 2)) = max x y :=
            Fin.ext (by dsimp only; rw [hmax]; exact Nat.add_sub_cancel_left _ _)
          simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2]
          rw [hs_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases le_total x y with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
          · rw [min_eq_right hle, max_eq_left hle]; tauto }
  change Fintype.card DSub = _
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  simp [S2]

/-- Reference Hartree-Fock determinant `|D⟩` with modes `0 .. n/2 - 1` occupied. -/
def refDet (n : ℕ) : QubitVec n :=
  fun i => if i.val < n / 2 then 1 else 0

/-- Jordan-Wigner double excitation operator `F_idx = c_{a₁}† c_{a₂}† c_{i₂} c_0` emptying mode `0`. -/
def doubleExcOp (n : ℕ) (hn : 0 < n) (idx : DoubleIdx n) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  fermiCre n idx.1.2.1 * fermiCre n idx.1.2.2 * fermiAnn n idx.1.1 * fermiAnn n ⟨0, hn⟩

/-- Excited Slater determinant bitstring obtained by applying `doubleExcOp n hn idx` to `refDet n`. -/
def doubleDet (n : ℕ) (hn : 0 < n) (idx : DoubleIdx n) : QubitVec n :=
  Function.update
    (Function.update
      (Function.update
        (Function.update (refDet n) ⟨0, hn⟩ 0)
        idx.1.1 0)
      idx.1.2.2 1)
    idx.1.2.1 1

/-- Excited determinant vector `|D_idx⟩ = F_idx |D⟩` (including exact Jordan-Wigner sign). -/
def doubleKetVec (n : ℕ) (hn : 0 < n) (idx : DoubleIdx n) : QubitVec n → ℂ :=
  doubleExcOp n hn idx *ᵥ basisVec (refDet n)

lemma doubleDet_apply (n : ℕ) (hn : 0 < n) (idx : DoubleIdx n) (i : Fin n) :
    doubleDet n hn idx i =
      if i = idx.1.2.1 ∨ i = idx.1.2.2 then 1
      else if i.val = 0 ∨ i = idx.1.1 then 0
      else refDet n i := by
  rcases idx with ⟨⟨i₂, a₁, a₂⟩, h0, hi2, ha1, ha12⟩
  unfold doubleDet
  by_cases h1 : i = a₁
  · subst h1; simp
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = a₂
    · subst h2; simp
    · rw [Function.update_of_ne h2]
      by_cases h3 : i = i₂
      · subst h3; simp [h1, h2]
      · rw [Function.update_of_ne h3]
        by_cases h4 : i = ⟨0, hn⟩
        · subst h4; simp [h1, h2, h3]
        · rw [Function.update_of_ne h4]
          have h0ne : i.val ≠ 0 := fun hv => h4 (Fin.ext hv)
          simp [h1, h2, h3, h0ne]

lemma doubleDet_injective (n : ℕ) (hn : 0 < n) : Function.Injective (doubleDet n hn) := by
  intro idx₁ idx₂ heq
  have heval : ∀ i : Fin n, doubleDet n hn idx₁ i = doubleDet n hn idx₂ i := fun i => congrFun heq i
  rcases idx₁.2 with ⟨h1_0, h1_i2, h1_a1, h1_a12⟩
  rcases idx₂.2 with ⟨h2_0, h2_j2, h2_b1, h2_b12⟩
  have h10 : (1 : Qubit) ≠ 0 := by decide
  have hi2_eq : idx₁.1.1 = idx₂.1.1 := by
    have h := heval idx₁.1.1
    rw [doubleDet_apply, doubleDet_apply] at h
    have hna : ¬(idx₁.1.1 = idx₁.1.2.1 ∨ idx₁.1.1 = idx₁.1.2.2) := by
      rintro (he | he) <;> (have := congrArg Fin.val he; omega)
    have hnb : ¬(idx₁.1.1 = idx₂.1.2.1 ∨ idx₁.1.1 = idx₂.1.2.2) := by
      rintro (he | he) <;> (have := congrArg Fin.val he; omega)
    have h0ne : idx₁.1.1.val ≠ 0 := by omega
    simp only [hna, hnb, h0ne, false_or, ↓reduceIte] at h
    by_contra hne
    simp only [hne, ↓reduceIte, refDet, h1_i2] at h
    exact h10 h.symm
  have ha1_mem : idx₁.1.2.1 = idx₂.1.2.1 ∨ idx₁.1.2.1 = idx₂.1.2.2 := by
    have h := heval idx₁.1.2.1
    rw [doubleDet_apply, doubleDet_apply] at h
    simp only [true_or, ↓reduceIte] at h
    by_contra hnb
    have h0ne : idx₁.1.2.1.val ≠ 0 := by omega
    have hnj : idx₁.1.2.1 ≠ idx₂.1.1 := by intro he; have := congrArg Fin.val he; omega
    have hnotlt : ¬(idx₁.1.2.1.val < n / 2) := by omega
    simp only [hnb, h0ne, hnj, or_self, ↓reduceIte, refDet, hnotlt] at h
    exact h10 h
  have ha2_mem : idx₁.1.2.2 = idx₂.1.2.1 ∨ idx₁.1.2.2 = idx₂.1.2.2 := by
    have h := heval idx₁.1.2.2
    rw [doubleDet_apply, doubleDet_apply] at h
    simp only [or_true, ↓reduceIte] at h
    by_contra hnb
    have h0ne : idx₁.1.2.2.val ≠ 0 := by omega
    have hnj : idx₁.1.2.2 ≠ idx₂.1.1 := by intro he; have := congrArg Fin.val he; omega
    have hnotlt : ¬(idx₁.1.2.2.val < n / 2) := by omega
    simp only [hnb, h0ne, hnj, or_self, ↓reduceIte, refDet, hnotlt] at h
    exact h10 h
  have ha_eq : idx₁.1.2.1 = idx₂.1.2.1 ∧ idx₁.1.2.2 = idx₂.1.2.2 := by
    rcases ha1_mem with h1 | h1 <;> rcases ha2_mem with h2 | h2
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · exact ⟨h1, h2⟩
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  apply Subtype.ext
  apply Prod.ext hi2_eq
  exact Prod.ext ha_eq.1 ha_eq.2

lemma doubleKetVec_eq_sign_basis (n : ℕ) (hn : 4 ≤ n) (idx : DoubleIdx n) :
    ∃ σ : ℂ, σ * σ = 1 ∧ star σ = σ ∧
      doubleKetVec n (by omega) idx = σ • basisVec (doubleDet n (by omega) idx) := by
  have hn0 : 0 < n := by omega
  rcases idx with ⟨⟨i₂, a₁, a₂⟩, h0, hi2, ha1, ha12⟩
  dsimp only at h0 hi2 ha1 ha12
  let x₀ := refDet n
  let x₁ := Function.update x₀ ⟨0, hn0⟩ 0
  let x₂ := Function.update x₁ i₂ 0
  let x₃ := Function.update x₂ a₂ 1
  have hx0_0 : x₀ ⟨0, hn0⟩ = 1 := by simp [x₀, refDet]; omega
  have hx1_i2 : x₁ i₂ = 1 := by
    have hne : i₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [x₁, Function.update_of_ne hne, x₀, refDet, hi2]
  have hx2_a2 : x₂ a₂ = 0 := by
    have hne1 : a₂ ≠ i₂ := fun h => by subst h; omega
    have hne0 : a₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hnotlt : ¬(a₂.val < n / 2) := by omega
    simp [x₂, x₁, Function.update_of_ne hne1, Function.update_of_ne hne0, x₀, refDet, hnotlt]
  have hx3_a1 : x₃ a₁ = 0 := by
    have hne2 : a₁ ≠ a₂ := fun h => by subst h; omega
    have hne1 : a₁ ≠ i₂ := fun h => by subst h; omega
    have hne0 : a₁ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hnotlt : ¬(a₁.val < n / 2) := by omega
    simp [x₃, x₂, x₁, Function.update_of_ne hne2, Function.update_of_ne hne1,
      Function.update_of_ne hne0, x₀, refDet, hnotlt]
  let σ : ℂ := jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀
  refine ⟨σ, ?_, ?_, ?_⟩
  · dsimp only [σ]
    calc (jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀) *
          (jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀)
        = (jwSign a₁ x₃ * jwSign a₁ x₃) * (jwSign a₂ x₂ * jwSign a₂ x₂) *
          (jwSign i₂ x₁ * jwSign i₂ x₁) * (jwSign ⟨0, hn0⟩ x₀ * jwSign ⟨0, hn0⟩ x₀) := by ring
      _ = 1 := by simp [jwSign_sq_one]
  · simp [σ, star_mul, jwSign_star]; ring
  · unfold doubleKetVec doubleExcOp doubleDet
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hst0 : fermiAnn n ⟨0, hn0⟩ *ᵥ basisVec x₀ = jwSign ⟨0, hn0⟩ x₀ • basisVec x₁ := by
      rw [fermiAnn_mulVec_basis]; simp only [hx0_0, ↓reduceIte]; rfl
    have hst1 : fermiAnn n i₂ *ᵥ basisVec x₁ = jwSign i₂ x₁ • basisVec x₂ := by
      rw [fermiAnn_mulVec_basis]; simp only [hx1_i2, ↓reduceIte]; rfl
    have hst2 : fermiCre n a₂ *ᵥ basisVec x₂ = jwSign a₂ x₂ • basisVec x₃ := by
      rw [fermiCre_mulVec_basis]; simp only [hx2_a2, ↓reduceIte]; rfl
    have hst3 : fermiCre n a₁ *ᵥ basisVec x₃ =
        jwSign a₁ x₃ • basisVec (Function.update x₃ a₁ 1) := by
      rw [fermiCre_mulVec_basis]; simp only [hx3_a1, ↓reduceIte]
    change fermiCre n a₁ *ᵥ (fermiCre n a₂ *ᵥ (fermiAnn n i₂ *ᵥ (fermiAnn n ⟨0, hn0⟩ *ᵥ basisVec x₀))) =
      σ • basisVec (Function.update x₃ a₁ 1)
    simp only [hst0, hst1, hst2, hst3, Matrix.mulVec_smul, smul_smul]
    congr 1; dsimp only [σ]; ring

lemma doubleExcOp_actions (n : ℕ) (hn : 4 ≤ n) :
    let hn0 : 0 < n := by omega
    (∀ idx : DoubleIdx n, vecNormSq (doubleKetVec n hn0 idx) = 1) ∧
    (∀ idx₁ idx₂ : DoubleIdx n, idx₁ ≠ idx₂ →
      vecInner (doubleKetVec n hn0 idx₁) (doubleKetVec n hn0 idx₂) = 0) ∧
    (∀ idx : DoubleIdx n, vecInner (basisVec (refDet n)) (doubleKetVec n hn0 idx) = 0) ∧
    (vecInner (basisVec (0 : QubitVec n)) (basisVec (refDet n)) = 0 ∧
      ∀ idx : DoubleIdx n, vecInner (basisVec (0 : QubitVec n)) (doubleKetVec n hn0 idx) = 0) ∧
    (∀ idx₁ idx₂ : DoubleIdx n, doubleExcOp n hn0 idx₁ *ᵥ doubleKetVec n hn0 idx₂ = 0) ∧
    (∀ idx : DoubleIdx n, (doubleExcOp n hn0 idx)ᴴ *ᵥ basisVec (refDet n) = 0) ∧
    (∀ idx₁ idx₂ : DoubleIdx n,
      (doubleExcOp n hn0 idx₁)ᴴ *ᵥ doubleKetVec n hn0 idx₂ =
        if idx₁ = idx₂ then basisVec (refDet n) else 0) := by
  intro hn0
  have h10 : (1 : Qubit) ≠ 0 := by decide
  have href_ne_0 : (0 : QubitVec n) ≠ refDet n := by
    intro h
    have h0 := congrFun h ⟨0, hn0⟩
    simp only [Pi.zero_apply, refDet, show (0 : ℕ) < n / 2 by omega, ↓reduceIte] at h0
    exact h10 h0.symm
  have hdet_ne_ref : ∀ idx : DoubleIdx n, doubleDet n hn0 idx ≠ refDet n := by
    intro idx h
    have h0 := congrFun h ⟨0, hn0⟩
    rw [doubleDet_apply] at h0
    have hna : ¬(⟨0, hn0⟩ = idx.1.2.1 ∨ ⟨0, hn0⟩ = idx.1.2.2) := by
      have := idx.2
      rintro (he | he) <;> (have := congrArg Fin.val he; dsimp at this; omega)
    simp only [hna, true_or, ↓reduceIte, refDet, show (0 : ℕ) < n / 2 by omega] at h0
    exact h10 h0.symm
  have hdet_ne_0 : ∀ idx : DoubleIdx n, (0 : QubitVec n) ≠ doubleDet n hn0 idx := by
    intro idx h
    have ha := congrFun h idx.1.2.1
    rw [doubleDet_apply] at ha
    simp only [Pi.zero_apply, true_or, ↓reduceIte] at ha
    exact h10 ha.symm
  have hnorm : ∀ idx : DoubleIdx n, vecNormSq (doubleKetVec n hn0 idx) = 1 := by
    intro idx
    rcases doubleKetVec_eq_sign_basis n hn idx with ⟨σ, hσ2, hσs, hvec⟩
    have hσn : ‖σ‖ ^ 2 = 1 := by
      have h1 : (‖σ‖ ^ 2 : ℂ) = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          ← Complex.star_def, hσs, hσ2]
      exact Complex.ofReal_injective (by simpa using h1)
    rw [hvec, vecNormSq_smul, hσn, vecNormSq_basisVec, mul_one]
  have horth_dd : ∀ idx₁ idx₂ : DoubleIdx n, idx₁ ≠ idx₂ →
      vecInner (doubleKetVec n hn0 idx₁) (doubleKetVec n hn0 idx₂) = 0 := by
    intro idx₁ idx₂ hne
    rcases doubleKetVec_eq_sign_basis n hn idx₁ with ⟨σ₁, _, _, h1⟩
    rcases doubleKetVec_eq_sign_basis n hn idx₂ with ⟨σ₂, _, _, h2⟩
    rw [h1, h2, vecInner_smul_left, vecInner_smul_right, vecInner_basisVec]
    have hdne : doubleDet n hn0 idx₁ ≠ doubleDet n hn0 idx₂ :=
      fun he => hne (doubleDet_injective n hn0 he)
    simp [hdne]
  have horth_ref : ∀ idx : DoubleIdx n, vecInner (basisVec (refDet n)) (doubleKetVec n hn0 idx) = 0 := by
    intro idx
    rcases doubleKetVec_eq_sign_basis n hn idx with ⟨σ, _, _, hvec⟩
    rw [hvec, vecInner_smul_right, vecInner_basisVec]
    simp [(hdet_ne_ref idx).symm]
  have horth_vac : vecInner (basisVec (0 : QubitVec n)) (basisVec (refDet n)) = 0 ∧
      ∀ idx : DoubleIdx n, vecInner (basisVec (0 : QubitVec n)) (doubleKetVec n hn0 idx) = 0 := by
    refine ⟨by rw [vecInner_basisVec]; simp [href_ne_0], fun idx => ?_⟩
    rcases doubleKetVec_eq_sign_basis n hn idx with ⟨σ, _, _, hvec⟩
    rw [hvec, vecInner_smul_right, vecInner_basisVec]
    simp [hdet_ne_0 idx]
  have hF_kill : ∀ idx₁ idx₂ : DoubleIdx n, doubleExcOp n hn0 idx₁ *ᵥ doubleKetVec n hn0 idx₂ = 0 := by
    intro idx₁ idx₂
    rcases doubleKetVec_eq_sign_basis n hn idx₂ with ⟨σ, _, _, hvec⟩
    rw [hvec, Matrix.mulVec_smul]
    unfold doubleExcOp
    rw [← Matrix.mulVec_mulVec, fermiAnn_mulVec_basis]
    have hbit0 : doubleDet n hn0 idx₂ ⟨0, hn0⟩ ≠ 1 := by
      rw [doubleDet_apply]
      have hna : ¬(⟨0, hn0⟩ = idx₂.1.2.1 ∨ ⟨0, hn0⟩ = idx₂.1.2.2) := by
        have := idx₂.2
        rintro (he | he) <;> (have := congrArg Fin.val he; dsimp at this; omega)
      simp [hna, h10.symm]
    simp [hbit0]
  have hFdag_eq : ∀ idx : DoubleIdx n,
      (doubleExcOp n hn0 idx)ᴴ =
        fermiCre n ⟨0, hn0⟩ * fermiCre n idx.1.1 * fermiAnn n idx.1.2.2 * fermiAnn n idx.1.2.1 := by
    intro idx
    unfold doubleExcOp
    simp only [Matrix.conjTranspose_mul, fermiCre, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hFdag_ref : ∀ idx : DoubleIdx n, (doubleExcOp n hn0 idx)ᴴ *ᵥ basisVec (refDet n) = 0 := by
    intro idx
    rw [hFdag_eq, ← Matrix.mulVec_mulVec, fermiAnn_mulVec_basis]
    have ha1_0 : refDet n idx.1.2.1 ≠ 1 := by
      have := idx.2
      simp [refDet, show ¬(idx.1.2.1.val < n / 2) by omega, h10.symm]
    simp [ha1_0]
  have hFdag_dd : ∀ idx₁ idx₂ : DoubleIdx n,
      (doubleExcOp n hn0 idx₁)ᴴ *ᵥ doubleKetVec n hn0 idx₂ =
        if idx₁ = idx₂ then basisVec (refDet n) else 0 := by
    intro idx₁ idx₂
    by_cases heq : idx₁ = idx₂
    · subst heq
      simp only [↓reduceIte]
      let i₂ := idx₁.1.1
      let a₁ := idx₁.1.2.1
      let a₂ := idx₁.1.2.2
      have h0 : 0 < i₂.val := idx₁.2.1
      have hi2 : i₂.val < n / 2 := idx₁.2.2.1
      have ha1 : n / 2 ≤ a₁.val := idx₁.2.2.2.1
      have ha12 : a₁.val < a₂.val := idx₁.2.2.2.2
      let x₀ := refDet n
      let x₁ := Function.update x₀ ⟨0, hn0⟩ 0
      let x₂ := Function.update x₁ i₂ 0
      let x₃ := Function.update x₂ a₂ 1
      let x₄ := Function.update x₃ a₁ 1
      have hupd_a1 : Function.update x₄ a₁ 0 = x₃ := by
        funext i
        by_cases hi : i = a₁
        · rw [hi]
          have hne2 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; omega
          have hne1 : a₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
          have hne0 : a₁ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [x₃, x₂, x₁, Function.update_of_ne hne2, Function.update_of_ne hne1,
            Function.update_of_ne hne0, x₀, refDet, show ¬(a₁.val < n / 2) by omega]
        · simp [x₄, Function.update_of_ne hi]
      have hupd_a2 : Function.update x₃ a₂ 0 = x₂ := by
        funext i
        by_cases hi : i = a₂
        · rw [hi]
          have hne1 : a₂ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
          have hne0 : a₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [x₂, x₁, Function.update_of_ne hne1, Function.update_of_ne hne0, x₀, refDet,
            show ¬(a₂.val < n / 2) by omega]
        · simp [x₃, Function.update_of_ne hi]
      have hupd_i2 : Function.update x₂ i₂ 1 = x₁ := by
        funext i
        by_cases hi : i = i₂
        · rw [hi]
          have hne0 : i₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [x₁, Function.update_of_ne hne0, x₀, refDet, hi2]
        · simp [x₂, Function.update_of_ne hi]
      have hupd_0 : Function.update x₁ ⟨0, hn0⟩ 1 = x₀ := by
        funext i
        by_cases hi : i = ⟨0, hn0⟩
        · rw [hi]; simp [x₀, refDet, show (0 : ℕ) < n / 2 by omega]
        · simp [x₁, Function.update_of_ne hi]
      have hbit_x0 : x₀ ⟨0, hn0⟩ = 1 := by simp [x₀, refDet]; omega
      have hbit_x1_i2 : x₁ i₂ = 1 := by
        have hne : i₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [x₁, Function.update_of_ne hne, x₀, refDet, hi2]
      have hbit_x2_a2 : x₂ a₂ = 0 := by
        have hne1 : a₂ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
        have hne0 : a₂ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [x₂, x₁, Function.update_of_ne hne1, Function.update_of_ne hne0, x₀, refDet,
          show ¬(a₂.val < n / 2) by omega]
      have hbit_x3_a1 : x₃ a₁ = 0 := by
        have hne2 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; omega
        have hne1 : a₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
        have hne0 : a₁ ≠ ⟨0, hn0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [x₃, x₂, x₁, Function.update_of_ne hne2, Function.update_of_ne hne1,
          Function.update_of_ne hne0, x₀, refDet, show ¬(a₁.val < n / 2) by omega]
      have hbit_x4_a1 : x₄ a₁ = 1 := by simp [x₄]
      have hbit_x3_a2 : x₃ a₂ = 1 := by simp [x₃]
      have hbit_x2_i2 : x₂ i₂ = 0 := by simp [x₂]
      have hbit_x1_0 : x₁ ⟨0, hn0⟩ = 0 := by simp [x₁]
      -- Compute `F_idx |D⟩` explicitly as `(jw4) • basisVec x₄`, then apply `F_idxᴴ` step by step.
      have hst0 : fermiAnn n ⟨0, hn0⟩ *ᵥ basisVec x₀ = jwSign ⟨0, hn0⟩ x₀ • basisVec x₁ := by
        rw [fermiAnn_mulVec_basis]; simp only [hbit_x0, ↓reduceIte]; rfl
      have hst1 : fermiAnn n i₂ *ᵥ basisVec x₁ = jwSign i₂ x₁ • basisVec x₂ := by
        rw [fermiAnn_mulVec_basis]; simp only [hbit_x1_i2, ↓reduceIte]; rfl
      have hst2 : fermiCre n a₂ *ᵥ basisVec x₂ = jwSign a₂ x₂ • basisVec x₃ := by
        rw [fermiCre_mulVec_basis]; simp only [hbit_x2_a2, ↓reduceIte]; rfl
      have hst3 : fermiCre n a₁ *ᵥ basisVec x₃ = jwSign a₁ x₃ • basisVec x₄ := by
        rw [fermiCre_mulVec_basis]; simp only [hbit_x3_a1, ↓reduceIte]; rfl
      have hFvec : doubleKetVec n hn0 idx₁ =
          (jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀) • basisVec x₄ := by
        change (fermiCre n a₁ * fermiCre n a₂ * fermiAnn n i₂ * fermiAnn n ⟨0, hn0⟩) *ᵥ basisVec x₀ = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [hst0, hst1, hst2, hst3, Matrix.mulVec_smul, smul_smul]
        congr 1; ring
      rw [hFvec, hFdag_eq idx₁, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have hrev0 : fermiAnn n a₁ *ᵥ basisVec x₄ = jwSign a₁ x₄ • basisVec x₃ := by
        rw [fermiAnn_mulVec_basis]; simp only [hbit_x4_a1, ↓reduceIte, hupd_a1]
      have hrev1 : fermiAnn n a₂ *ᵥ basisVec x₃ = jwSign a₂ x₃ • basisVec x₂ := by
        rw [fermiAnn_mulVec_basis]; simp only [hbit_x3_a2, ↓reduceIte, hupd_a2]
      have hrev2 : fermiCre n i₂ *ᵥ basisVec x₂ = jwSign i₂ x₂ • basisVec x₁ := by
        rw [fermiCre_mulVec_basis]; simp only [hbit_x2_i2, ↓reduceIte, hupd_i2]
      have hrev3 : fermiCre n ⟨0, hn0⟩ *ᵥ basisVec x₁ = jwSign ⟨0, hn0⟩ x₁ • basisVec x₀ := by
        rw [fermiCre_mulVec_basis]; simp only [hbit_x1_0, ↓reduceIte, hupd_0]
      change (jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀) •
          (fermiCre n ⟨0, hn0⟩ *ᵥ (fermiCre n i₂ *ᵥ (fermiAnn n a₂ *ᵥ (fermiAnn n a₁ *ᵥ basisVec x₄)))) =
        basisVec x₀
      simp only [hrev0, hrev1, hrev2, hrev3, Matrix.mulVec_smul, smul_smul]
      have hs1 : jwSign a₁ x₄ = jwSign a₁ x₃ := jwSign_update_self a₁ x₃ 1
      have hs2 : jwSign a₂ x₃ = jwSign a₂ x₂ := jwSign_update_self a₂ x₂ 1
      have hs3 : jwSign i₂ x₂ = jwSign i₂ x₁ := jwSign_update_self i₂ x₁ 0
      have hs4 : jwSign ⟨0, hn0⟩ x₁ = jwSign ⟨0, hn0⟩ x₀ := jwSign_update_self ⟨0, hn0⟩ x₀ 0
      rw [hs1, hs2, hs3, hs4]
      have hone :
          jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀ *
            (jwSign a₁ x₃ * jwSign a₂ x₂ * jwSign i₂ x₁ * jwSign ⟨0, hn0⟩ x₀) = 1 := by
        calc _ = (jwSign a₁ x₃ * jwSign a₁ x₃) * (jwSign a₂ x₂ * jwSign a₂ x₂) *
              (jwSign i₂ x₁ * jwSign i₂ x₁) * (jwSign ⟨0, hn0⟩ x₀ * jwSign ⟨0, hn0⟩ x₀) := by ring
          _ = 1 := by simp [jwSign_sq_one]
      rw [hone, one_smul]
    · simp only [heq, ↓reduceIte]
      rcases doubleKetVec_eq_sign_basis n hn idx₂ with ⟨σ, _, _, hvec⟩
      rw [hvec, hFdag_eq, Matrix.mulVec_smul]
      rcases idx₁.2 with ⟨h1_0, h1_i2, h1_a1, h1_a12⟩
      rcases idx₂.2 with ⟨h2_0, h2_j2, h2_b1, h2_b12⟩
      by_cases ha1_eq : idx₁.1.2.1 = idx₂.1.2.1 ∨ idx₁.1.2.1 = idx₂.1.2.2
      · by_cases ha2_eq : idx₁.1.2.2 = idx₂.1.2.1 ∨ idx₁.1.2.2 = idx₂.1.2.2
        · -- Then `a₁ = b₁` and `a₂ = b₂`, so `i₂ ≠ j₂`, hence `doubleDet idx₂` has `1` at `i₂` and `fermiCre i₂` kills it!
          have ha_pair : idx₁.1.2.1 = idx₂.1.2.1 ∧ idx₁.1.2.2 = idx₂.1.2.2 := by
            rcases ha1_eq with h1 | h1 <;> rcases ha2_eq with h2 | h2
            · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
            · exact ⟨h1, h2⟩
            · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
            · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
          have hi_ne : idx₁.1.1 ≠ idx₂.1.1 := by
            intro hi; apply heq; apply Subtype.ext; exact Prod.ext hi (Prod.ext ha_pair.1 ha_pair.2)
          set y₀ := doubleDet n hn0 idx₂
          have hy0_a1 : y₀ idx₁.1.2.1 = 1 := by
            dsimp only [y₀]; rw [doubleDet_apply]; simp [ha_pair.1]
          set y₁ := Function.update y₀ idx₁.1.2.1 0
          have hy1_a2 : y₁ idx₁.1.2.2 = 1 := by
            have hne : idx₁.1.2.2 ≠ idx₁.1.2.1 := fun h => by have := congrArg Fin.val h; omega
            dsimp only [y₁, y₀]; rw [Function.update_of_ne hne, doubleDet_apply]; simp [ha_pair.2]
          set y₂ := Function.update y₁ idx₁.1.2.2 0
          have hy2_i2 : y₂ idx₁.1.1 ≠ 0 := by
            have hne2 : idx₁.1.1 ≠ idx₁.1.2.2 := fun h => by have := congrArg Fin.val h; omega
            have hne1 : idx₁.1.1 ≠ idx₁.1.2.1 := fun h => by have := congrArg Fin.val h; omega
            have hne_b : ¬(idx₁.1.1 = idx₂.1.2.1 ∨ idx₁.1.1 = idx₂.1.2.2) := by
              rintro (h | h) <;> (have := congrArg Fin.val h; omega)
            have h0ne : idx₁.1.1.val ≠ 0 := by omega
            dsimp only [y₂, y₁, y₀]
            rw [Function.update_of_ne hne2, Function.update_of_ne hne1, doubleDet_apply]
            simp only [hne_b, h0ne, hi_ne, or_self, ↓reduceIte, refDet, h1_i2]
            exact h10
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hst1 : fermiAnn n idx₁.1.2.1 *ᵥ basisVec y₀ = jwSign idx₁.1.2.1 y₀ • basisVec y₁ := by
            rw [fermiAnn_mulVec_basis]; simp only [hy0_a1, ↓reduceIte]; rfl
          have hst2 : fermiAnn n idx₁.1.2.2 *ᵥ basisVec y₁ = jwSign idx₁.1.2.2 y₁ • basisVec y₂ := by
            rw [fermiAnn_mulVec_basis]; simp only [hy1_a2, ↓reduceIte]; rfl
          have hst3 : fermiCre n idx₁.1.1 *ᵥ basisVec y₂ = 0 := by
            rw [fermiCre_mulVec_basis]; simp [hy2_i2]
          simp only [hst1, hst2, hst3, Matrix.mulVec_smul, smul_zero, Matrix.mulVec_zero]
        · -- `a₂ ∉ {b₁, b₂}`: after `fermiAnn a₁`, bit `a₂` is still `0`, so `fermiAnn a₂` kills it!
          set y₀ := doubleDet n hn0 idx₂
          have hy0_a2 : y₀ idx₁.1.2.2 = 0 := by
            dsimp only [y₀]; rw [doubleDet_apply]
            have h0ne : idx₁.1.2.2.val ≠ 0 := by omega
            have hnj : idx₁.1.2.2 ≠ idx₂.1.1 := fun h => by have := congrArg Fin.val h; omega
            simp [ha2_eq, h0ne, hnj, refDet, show ¬(idx₁.1.2.2.val < n / 2) by omega]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            fermiAnn_mulVec_basis]
          by_cases hy0_a1 : y₀ idx₁.1.2.1 = 1
          · simp only [hy0_a1, ↓reduceIte, Matrix.mulVec_smul, fermiAnn_mulVec_basis]
            have hne : idx₁.1.2.2 ≠ idx₁.1.2.1 := fun h => by have := congrArg Fin.val h; omega
            have hbit : Function.update y₀ idx₁.1.2.1 0 idx₁.1.2.2 ≠ 1 := by
              rw [Function.update_of_ne hne, hy0_a2]; exact h10.symm
            simp [hbit]
          · simp [hy0_a1]
      · -- `a₁ ∉ {b₁, b₂}`: bit `a₁` of `doubleDet idx₂` is `0`, so `fermiAnn a₁` kills it immediately!
        have hy0_a1 : doubleDet n hn0 idx₂ idx₁.1.2.1 ≠ 1 := by
          rw [doubleDet_apply]
          have h0ne : idx₁.1.2.1.val ≠ 0 := by omega
          have hnj : idx₁.1.2.1 ≠ idx₂.1.1 := fun h => by have := congrArg Fin.val h; omega
          simp [ha1_eq, h0ne, hnj, refDet, show ¬(idx₁.1.2.1.val < n / 2) by omega, h10.symm]
        rw [← Matrix.mulVec_mulVec, fermiAnn_mulVec_basis]
        simp [hy0_a1]
  exact ⟨hnorm, horth_dd, horth_ref, horth_vac, hF_kill, hFdag_ref, hFdag_dd⟩

/-- Concrete fermionic variance-family state `|ψ_s⟩` (`app_extensions.tex:415-417`):
    `|ψ_s⟩ = cos θ |D⟩ + sin θ (b⁻¹ ∑_{j < k} qSign(s j) |D_j⟩ + √(1 - k/b²) |D_r⟩)`. -/
def varFamKet (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
    (θ b : ℝ) (hb : 0 < b) (hkb : (k : ℝ) ≤ b ^ 2) (s : QubitVec k) : Ket (QubitVec n) :=
  let hn0 : 0 < n := by omega
  let c₀ : ℂ := (Real.cos θ : ℂ)
  let c_j : Fin k → ℂ := fun j => ((Real.sin θ * qSign (s j) / b : ℝ) : ℂ)
  let c_pad : ℂ := ((Real.sin θ * Real.sqrt (1 - (k : ℝ) / b ^ 2) : ℝ) : ℂ)
  ⟨fun x =>
    c₀ * basisVec (refDet n) x +
    (∑ j : Fin k, c_j j * doubleKetVec n hn0 (idxOf j.castSucc) x) +
    c_pad * doubleKetVec n hn0 (idxOf (Fin.last k)) x, by
    -- Compute `vecNormSq` via orthonormality of `|D⟩` and `|D_j⟩`.
    have hact := doubleExcOp_actions n hn
    have hfun : (fun x =>
        c₀ * basisVec (refDet n) x +
        (∑ j : Fin k, c_j j * doubleKetVec n hn0 (idxOf j.castSucc) x) +
        c_pad * doubleKetVec n hn0 (idxOf (Fin.last k)) x) =
        c₀ • basisVec (refDet n) +
        (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) +
        c_pad • doubleKetVec n hn0 (idxOf (Fin.last k)) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    change vecNormSq (fun x =>
        c₀ * basisVec (refDet n) x +
        (∑ j : Fin k, c_j j * doubleKetVec n hn0 (idxOf j.castSucc) x) +
        c_pad * doubleKetVec n hn0 (idxOf (Fin.last k)) x) = 1
    rw [hfun]
    have horth_sum_pad :
        vecInner (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc))
          (c_pad • doubleKetVec n hn0 (idxOf (Fin.last k))) = 0 := by
      rw [vecInner_smul_right]
      have h1 : vecInner (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc))
          (doubleKetVec n hn0 (idxOf (Fin.last k))) = 0 := by
        unfold vecInner
        simp only [Finset.sum_apply, star_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        change vecInner (c_j j • doubleKetVec n hn0 (idxOf j.castSucc))
          (doubleKetVec n hn0 (idxOf (Fin.last k))) = 0
        rw [vecInner_smul_left, hact.2.1 _ _ (fun h => by
          have := idxOf.injective h
          have hv := congrArg Fin.val this
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega), mul_zero]
      rw [h1, mul_zero]
    have horth_ref_sum :
        vecInner (c₀ • basisVec (refDet n))
          (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) = 0 := by
      rw [vecInner_smul_left]
      have h1 : vecInner (basisVec (refDet n))
          (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) = 0 := by
        unfold vecInner
        simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        change vecInner (basisVec (refDet n)) (c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) = 0
        rw [vecInner_smul_right, hact.2.2.1, mul_zero]
      rw [h1, mul_zero]
    have horth_ref_pad :
        vecInner (c₀ • basisVec (refDet n))
          (c_pad • doubleKetVec n hn0 (idxOf (Fin.last k))) = 0 := by
      rw [vecInner_smul_left, vecInner_smul_right, hact.2.2.1, mul_zero, mul_zero]
    have horth_12 :
        vecInner (c₀ • basisVec (refDet n) + ∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc))
          (c_pad • doubleKetVec n hn0 (idxOf (Fin.last k))) = 0 := by
      rw [vecInner_add_left, horth_ref_pad, horth_sum_pad, add_zero]
    rw [vecNormSq_add_orthog horth_12, vecNormSq_add_orthog horth_ref_sum]
    have hsum_normSq : vecNormSq (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) =
        ∑ j : Fin k, ‖c_j j‖ ^ 2 := by
      have hC : (vecNormSq (∑ j : Fin k, c_j j • doubleKetVec n hn0 (idxOf j.castSucc)) : ℂ) =
          ((∑ j : Fin k, ‖c_j j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← vecInner_self_eq_ofReal, Complex.ofReal_sum]
        unfold vecInner
        simp only [Finset.sum_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        have hswap : ∑ x : QubitVec n, ∑ i : Fin k,
            star ((c_j i • doubleKetVec n hn0 (idxOf i.castSucc)) x) *
              (c_j j₁ • doubleKetVec n hn0 (idxOf j₁.castSucc)) x =
            ∑ i : Fin k, vecInner (c_j i • doubleKetVec n hn0 (idxOf i.castSucc))
              (c_j j₁ • doubleKetVec n hn0 (idxOf j₁.castSucc)) := by
          rw [Finset.sum_comm]; rfl
        rw [hswap, Finset.sum_eq_single j₁]
        · rw [vecInner_smul_left, vecInner_smul_right, vecInner_self_eq_ofReal, hact.1,
            Complex.ofReal_one, mul_one, Complex.star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · intro i _ hi
          rw [vecInner_smul_left, vecInner_smul_right,
            hact.2.1 _ _ (fun h => hi (Fin.castSucc_injective k (idxOf.injective h))),
            mul_zero, mul_zero]
        · simp
      exact Complex.ofReal_injective hC
    rw [hsum_normSq, vecNormSq_smul, vecNormSq_smul, vecNormSq_basisVec, hact.1, mul_one, mul_one]
    have hc0 : ‖c₀‖ ^ 2 = Real.cos θ ^ 2 := by
      dsimp only [c₀]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcj : ∀ j : Fin k, ‖c_j j‖ ^ 2 = Real.sin θ ^ 2 / b ^ 2 := by
      intro j
      simp only [c_j, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [div_pow, mul_pow, qSign_sq, mul_one]
    have hpad : ‖c_pad‖ ^ 2 = Real.sin θ ^ 2 * (1 - (k : ℝ) / b ^ 2) := by
      simp only [c_pad, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have h1 : 0 ≤ 1 - (k : ℝ) / b ^ 2 := by
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hb)]; exact hkb
      rw [Real.sq_sqrt h1]
    simp_rw [hc0, hcj, hpad]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htrig := Real.sin_sq_add_cos_sq θ
    have h1 : (k : ℝ) * (Real.sin θ ^ 2 / b ^ 2) + Real.sin θ ^ 2 * (1 - (k : ℝ) / b ^ 2) =
        Real.sin θ ^ 2 := by ring
    linarith⟩

/-- **Fermionic Variance-Promise Family (`app_extensions.tex:408-427`):**
    On `n ≥ 4` modes with `H = lamH • Z_0`, `r = (n/2 - 1) C(n - n/2, 2)` Jordan-Wigner doubles
    emptying mode `0`, `0 < ε < 2 d`, `0 < d ≤ lamH`, `b = max 1 (d / ε)`, `k + 1 ≤ r`, `k ≤ b^2`,
    `θ = arcsin(d / lamH) / 2`, and `a = sin θ / b`:
    1. Every `|ψ_s⟩` (`s : QubitVec k`) is orthogonal to the vacuum `|0^n⟩`.
    2. Every `|ψ_s⟩` has exact Hamiltonian standard deviation `Δ_H = d`.
    3. Every active double `F_j` (`j : Fin k`) has exact derivative
       `⟨[H, F_j - F_j†]⟩_{ψ_s} = 2 d qSign(s j) / b` (and `gradDir H |ψ_s⟩⟨ψ_s| (i(F_j - F_j†)) = d qSign(s j) / b`),
       with gap `2 d / b > ε`.
    4. Amplitude `a = sin θ / b` satisfies `0 < a ≤ d / (b * lamH) ≤ 1 / L` (for `L = lamH / ε`),
       `2 a^2 ≤ 1`, exact flip vector difference
       `|ψ_{flipBit s j}⟩ - |ψ_s⟩ = (-2 a qSign(s j)) |D_j⟩`,
       and exact flip overlap `⟨ψ_s | ψ_{flipBit s j}⟩ = 1 - 2 a^2`. -/
theorem fermionic_variance_family (n : ℕ) (hn : 4 ≤ n)
    {lamH d ε : ℝ} (hlam : 0 < lamH) (hd : 0 < d) (hd_le : d ≤ lamH)
    (hε : 0 < ε) (hε_lt : ε < 2 * d)
    (k : ℕ) (hk_r : k + 1 ≤ Fintype.card (DoubleIdx n))
    (hk_b : (k : ℝ) ≤ (max 1 (d / ε)) ^ 2) :
    let hn0 : 0 < n := by omega
    let H : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    let a : ℝ := Real.sin θ / b
    Fintype.card (DoubleIdx n) = (n / 2 - 1) * Nat.choose (n - n / 2) 2 ∧
    ∃ idxOf : Fin (k + 1) ↪ DoubleIdx n,
      let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n hn k idxOf θ b hb hk_b s
      (∀ s, vecInner (basisVec (0 : QubitVec n)) (ψ s).vec = 0) ∧
      (∀ s, vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      (ε < 2 * d / b ∧
       ∀ (s : QubitVec k) (j : Fin k),
         let F_j := doubleExcOp n hn0 (idxOf j.castSucc)
         let G_j := F_j - F_jᴴ
         have hCommH : H.mat * G_j - G_j * H.mat ∈ selfAdjoint (Matrix (QubitVec n) (QubitVec n) ℂ) := by
           dsimp only [G_j]
           change (H.mat * (F_j - F_jᴴ) - (F_j - F_jᴴ) * H.mat)ᴴ = _
           simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H.H.eq,
             Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
           abel
         have hIG_H : Complex.I • G_j ∈ selfAdjoint (Matrix (QubitVec n) (QubitVec n) ℂ) := by
           change (Complex.I • G_j)ᴴ = Complex.I • G_j
           ext x y
           simp only [G_j, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
             smul_eq_mul, star_mul, star_sub, Complex.star_def, Complex.conj_I,
             starRingEnd_self_apply]
           ring
         (MState.pure (ψ s)).exp_val ⟨H.mat * G_j - G_j * H.mat, hCommH⟩ =
           2 * d * qSign (s j) / b ∧
         gradDir H (MState.pure (ψ s)) ⟨Complex.I • G_j, hIG_H⟩ =
           d * qSign (s j) / b) ∧
      (0 < a ∧ a ≤ d / (b * lamH) ∧ a ≤ 1 / (lamH / ε) ∧ 2 * a ^ 2 ≤ 1 ∧
       (∀ s j, (ψ (flipBit s j)).vec - (ψ s).vec =
          ((-2 * a * qSign (s j) : ℝ) : ℂ) • doubleKetVec n hn0 (idxOf j.castSucc)) ∧
       (∀ s j, vecInner (ψ s).vec (ψ (flipBit s j)).vec = ((1 - 2 * a ^ 2 : ℝ) : ℂ))) := by
  intro hn0 H b hb θ a
  refine ⟨card_doubleIdx n, ?_⟩
  have hcard_le : Fintype.card (Fin (k + 1)) ≤ Fintype.card (DoubleIdx n) := by
    simpa [Fintype.card_fin] using hk_r
  obtain ⟨idxOf⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  refine ⟨idxOf, ?_⟩
  intro ψ
  have hact := doubleExcOp_actions n hn
  have h10 : (1 : Qubit) ≠ 0 := by decide
  -- Basic angle identities: `0 < θ ≤ π / 4`, `sin(2θ) = d / lamH`, `2 sin θ cos θ = d / lamH`.
  have hd_ratio_pos : 0 < d / lamH := div_pos hd hlam
  have hd_ratio_le : d / lamH ≤ 1 := (div_le_one hlam).mpr hd_le
  have h2θ_pos : 0 < 2 * θ := by
    dsimp only [θ]
    have : 0 < Real.arcsin (d / lamH) := Real.arcsin_pos.mpr hd_ratio_pos
    linarith
  have h2θ_le : 2 * θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have := Real.arcsin_le_pi_div_two (d / lamH)
    linarith
  have hsin2θ : Real.sin (2 * θ) = d / lamH := by
    have harg : 2 * θ = Real.arcsin (d / lamH) := by dsimp only [θ]; ring
    rw [harg, Real.sin_arcsin (by linarith) hd_ratio_le]
  have h2sc : 2 * Real.sin θ * Real.cos θ = d / lamH := by
    rw [← Real.sin_two_mul, hsin2θ]
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosθ_ge_sinθ : Real.sin θ ≤ Real.cos θ := by
    have hdiff : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
    rw [← hdiff]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith)
  -- Action of `H = lamH • Z_0` on `|D⟩` (`-lamH`) and `|D_idx⟩` (`+lamH`).
  have hH_mat : H.mat = (lamH : ℂ) • pauliMat (singleQubitPauli ⟨0, hn0⟩ .Z) := by
    ext x y
    simp only [H, HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
  have hH_ref : H.mat *ᵥ basisVec (refDet n) = (-(lamH : ℂ)) • basisVec (refDet n) := by
    rw [hH_mat, Matrix.smul_mulVec, singleQubitPauli_Z_mulVec_basis, smul_smul]
    have hbit : refDet n ⟨0, hn0⟩ = 1 := by simp [refDet]; omega
    congr 1; simp [hbit, qSign, h10]
  have hH_dd : ∀ idx : DoubleIdx n, H.mat *ᵥ doubleKetVec n hn0 idx = (lamH : ℂ) • doubleKetVec n hn0 idx := by
    intro idx
    rcases doubleKetVec_eq_sign_basis n hn idx with ⟨σ, _, _, hvec⟩
    rw [hvec, Matrix.mulVec_smul, hH_mat, Matrix.smul_mulVec, singleQubitPauli_Z_mulVec_basis, smul_smul, smul_smul]
    have hbit : doubleDet n hn0 idx ⟨0, hn0⟩ = 0 := by
      rw [doubleDet_apply]
      have hna : ¬(⟨0, hn0⟩ = idx.1.2.1 ∨ ⟨0, hn0⟩ = idx.1.2.2) := by
        have := idx.2
        rintro (he | he) <;> (have := congrArg Fin.val he; dsimp at this; omega)
      simp [hna]
    simp only [hbit, qSign, ↓reduceIte, Complex.ofReal_one, mul_one, smul_smul]
    congr 1; ring
  -- Helper: decompose `(ψ s).vec` as `c₀ |D⟩ + |u_s⟩` where `|u_s⟩` lies in the `+lamH` eigenspace.
  let c₀ : ℂ := (Real.cos θ : ℂ)
  let c_j : QubitVec k → Fin k → ℂ := fun s j => ((Real.sin θ * qSign (s j) / b : ℝ) : ℂ)
  let c_pad : ℂ := ((Real.sin θ * Real.sqrt (1 - (k : ℝ) / b ^ 2) : ℝ) : ℂ)
  let u_exc : QubitVec k → QubitVec n → ℂ := fun s =>
    (∑ j : Fin k, c_j s j • doubleKetVec n hn0 (idxOf j.castSucc)) +
    c_pad • doubleKetVec n hn0 (idxOf (Fin.last k))
  have hψ_split : ∀ s, (ψ s).vec = c₀ • basisVec (refDet n) + u_exc s := by
    intro s; funext x; simp [ψ, varFamKet, c₀, c_j, c_pad, u_exc, add_assoc]
  have hu_orth_ref : ∀ s, vecInner (basisVec (refDet n)) (u_exc s) = 0 := by
    intro s
    dsimp only [u_exc]
    rw [vecInner_add_right, vecInner_smul_right, hact.2.2.1, mul_zero, add_zero]
    unfold vecInner
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    change vecInner (basisVec (refDet n)) (c_j s j • doubleKetVec n hn0 (idxOf j.castSucc)) = 0
    rw [vecInner_smul_right, hact.2.2.1, mul_zero]
  have hu_orth_vac : ∀ s, vecInner (basisVec (0 : QubitVec n)) (u_exc s) = 0 := by
    intro s
    dsimp only [u_exc]
    rw [vecInner_add_right, vecInner_smul_right, hact.2.2.2.1.2, mul_zero, add_zero]
    unfold vecInner
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    change vecInner (basisVec (0 : QubitVec n)) (c_j s j • doubleKetVec n hn0 (idxOf j.castSucc)) = 0
    rw [vecInner_smul_right, hact.2.2.2.1.2, mul_zero]
  have hu_normSq : ∀ s, vecNormSq (u_exc s) = Real.sin θ ^ 2 := by
    intro s
    have h1 : vecNormSq (ψ s).vec = 1 := vecNormSq_ket (ψ s)
    rw [hψ_split s, vecNormSq_add_orthog (by rw [vecInner_smul_left, hu_orth_ref, mul_zero]),
      vecNormSq_smul, vecNormSq_basisVec, mul_one] at h1
    have hc0 : ‖c₀‖ ^ 2 = Real.cos θ ^ 2 := by
      dsimp only [c₀]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hc0] at h1
    linarith [Real.sin_sq_add_cos_sq θ]
  have hH_u : ∀ s, H.mat *ᵥ u_exc s = (lamH : ℂ) • u_exc s := by
    intro s
    dsimp only [u_exc]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hH_dd]
    have hsum : H.mat *ᵥ (∑ j : Fin k, c_j s j • doubleKetVec n hn0 (idxOf j.castSucc)) =
        (lamH : ℂ) • ∑ j : Fin k, c_j s j • doubleKetVec n hn0 (idxOf j.castSucc) := by
      have hlin : ∀ (S : Finset (Fin k)) (f : Fin k → QubitVec n → ℂ),
          H.mat *ᵥ (∑ j ∈ S, f j) = ∑ j ∈ S, H.mat *ᵥ f j := by
        intro S f
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.mulVec_add, ih]
      rw [hlin, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hH_dd, smul_comm]
    rw [hsum, smul_add, smul_comm]
  -- Part 1: Vacuum orthogonality.
  have hvac : ∀ s, vecInner (basisVec (0 : QubitVec n)) (ψ s).vec = 0 := by
    intro s
    rw [hψ_split s, vecInner_add_right, vecInner_smul_right, hact.2.2.2.1.1, hu_orth_vac, mul_zero, add_zero]
  -- Part 2: Exact Hamiltonian standard deviation `Δ_H = d`.
  have hvar : ∀ s, vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) = d := by
    intro s
    have hHψ : H.mat *ᵥ (ψ s).vec = (-(lamH : ℂ) * c₀) • basisVec (refDet n) + (lamH : ℂ) • u_exc s := by
      rw [hψ_split s, Matrix.mulVec_add, Matrix.mulVec_smul, hH_ref, hH_u, smul_smul, mul_comm c₀]
    have hE : (MState.pure (ψ s)).exp_val H = lamH * (Real.sin θ ^ 2 - Real.cos θ ^ 2) := by
      rw [pure_exp_val_eq_vecInner_re, hHψ, hψ_split s]
      have hu_r' : vecInner (u_exc s) (basisVec (refDet n)) = 0 := by
        rw [← vecInner_conj, hu_orth_ref, star_zero]
      simp only [vecInner_add_left, vecInner_add_right, vecInner_smul_left, vecInner_smul_right,
        hu_orth_ref, hu_r', vecInner_self_eq_ofReal, vecNormSq_basisVec, hu_normSq,
        Complex.ofReal_one, mul_zero, add_zero, zero_add, mul_one]
      simp only [c₀, Complex.star_def, Complex.conj_ofReal]
      have h1 : (-(lamH : ℂ) * (Real.cos θ : ℂ)) * (Real.cos θ : ℂ) +
          (lamH : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) =
          ((lamH * (Real.sin θ ^ 2 - Real.cos θ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.ofReal_re]
    have hH2 : (H ^ 2).mat = ((lamH ^ 2 : ℝ) : ℂ) • 1 := by
      rw [HermitianMat.mat_pow, sq, hH_mat, Matrix.smul_mul, Matrix.mul_smul, pauliMat_sq_one, smul_smul]
      congr 1; push_cast; ring
    have hE2 : (MState.pure (ψ s)).exp_val (H ^ 2) = lamH ^ 2 := by
      rw [pure_exp_val_eq_vecInner_re, hH2, Matrix.smul_mulVec, Matrix.one_mulVec,
        vecInner_smul_right, vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one,
        mul_one, Complex.ofReal_re]
    have hΔsq := (grad_residual_norm_identity H (ψ s)).1.2
    have hsq : vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) ^ 2 = d ^ 2 := by
      rw [hΔsq, hE2, hE]
      have htrig := Real.sin_sq_add_cos_sq θ
      have h2d : 2 * lamH * Real.sin θ * Real.cos θ = d := by
        have := congrArg (lamH * ·) h2sc
        field_simp [hlam.ne'] at this
        linarith
      have halg : lamH ^ 2 - (lamH * (Real.sin θ ^ 2 - Real.cos θ ^ 2)) ^ 2 =
          (2 * lamH * Real.sin θ * Real.cos θ) ^ 2 := by
        linear_combination -lamH ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * htrig
      rw [halg, h2d]
    have hnn : 0 ≤ vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) :=
      vecNorm_nonneg _
    nlinarith only [hsq, hnn, hd]
  -- Part 3: Exact derivative `⟨[H, F_j - F_j†]⟩_{ψ_s} = 2 d qSign(s j) / b` and `2 d / b > ε`.
  have hgap : ε < 2 * d / b := by
    rw [lt_div_iff₀ hb]
    dsimp only [b]
    rcases le_total 1 (d / ε) with hle | hle
    · rw [max_eq_right hle]
      have : ε * (d / ε) = d := mul_div_cancel₀ d hε.ne'
      linarith
    · rw [max_eq_left hle]; linarith
  have hderiv : ∀ (s : QubitVec k) (j : Fin k),
      let F_j := doubleExcOp n hn0 (idxOf j.castSucc)
      let G_j := F_j - F_jᴴ
      have hCommH : H.mat * G_j - G_j * H.mat ∈ selfAdjoint (Matrix (QubitVec n) (QubitVec n) ℂ) := by
        dsimp only [G_j]
        change (H.mat * (F_j - F_jᴴ) - (F_j - F_jᴴ) * H.mat)ᴴ = _
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H.H.eq,
          Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
        abel
      have hIG_H : Complex.I • G_j ∈ selfAdjoint (Matrix (QubitVec n) (QubitVec n) ℂ) := by
        change (Complex.I • G_j)ᴴ = Complex.I • G_j
        ext x y
        simp only [G_j, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, star_mul, star_sub, Complex.star_def, Complex.conj_I,
          starRingEnd_self_apply]
        ring
      (MState.pure (ψ s)).exp_val ⟨H.mat * G_j - G_j * H.mat, hCommH⟩ =
        2 * d * qSign (s j) / b ∧
      gradDir H (MState.pure (ψ s)) ⟨Complex.I • G_j, hIG_H⟩ =
        d * qSign (s j) / b := by
    intro s j F_j G_j hCommH hIG_H
    -- First compute `F_j |ψ_s⟩ = c₀ |D_j⟩` and `F_jᴴ |ψ_s⟩ = c_j |D⟩`!
    have hF_u : F_j *ᵥ u_exc s = 0 := by
      dsimp only [u_exc]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hact.2.2.2.2.1, smul_zero, add_zero]
      have hlin : ∀ (S : Finset (Fin k)) (f : Fin k → QubitVec n → ℂ),
          F_j *ᵥ (∑ i ∈ S, f i) = ∑ i ∈ S, F_j *ᵥ f i := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.mulVec_add, ih]
      rw [hlin]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mulVec_smul, hact.2.2.2.2.1, smul_zero]
    have hF_ψ : F_j *ᵥ (ψ s).vec = c₀ • doubleKetVec n hn0 (idxOf j.castSucc) := by
      rw [hψ_split s, Matrix.mulVec_add, Matrix.mulVec_smul, hF_u, add_zero]; rfl
    have hFdag_ψ : F_jᴴ *ᵥ (ψ s).vec = c_j s j • basisVec (refDet n) := by
      rw [hψ_split s, Matrix.mulVec_add, Matrix.mulVec_smul, hact.2.2.2.2.2.1, smul_zero, zero_add]
      dsimp only [u_exc]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hact.2.2.2.2.2.2]
      have hne_last : idxOf j.castSucc ≠ idxOf (Fin.last k) := fun h => by
        have hv := congrArg Fin.val (idxOf.injective h)
        simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
      simp only [hne_last, ↓reduceIte, smul_zero, add_zero]
      have hlin : ∀ (S : Finset (Fin k)) (f : Fin k → QubitVec n → ℂ),
          F_jᴴ *ᵥ (∑ i ∈ S, f i) = ∑ i ∈ S, F_jᴴ *ᵥ f i := by
        intro S f; classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.mulVec_add, ih]
      rw [hlin, Finset.sum_eq_single j]
      · rw [Matrix.mulVec_smul, hact.2.2.2.2.2.2]; simp
      · intro i _ hi
        rw [Matrix.mulVec_smul, hact.2.2.2.2.2.2]
        have hne : idxOf j.castSucc ≠ idxOf i.castSucc :=
          fun h => hi (Fin.castSucc_injective k (idxOf.injective h)).symm
        simp [hne]
      · simp
    -- Compute `H (F_j - F_jᴴ) |ψ_s⟩` and `(F_j - F_jᴴ) H |ψ_s⟩`!
    have hHψ : H.mat *ᵥ (ψ s).vec = (-(lamH : ℂ) * c₀) • basisVec (refDet n) + (lamH : ℂ) • u_exc s := by
      rw [hψ_split s, Matrix.mulVec_add, Matrix.mulVec_smul, hH_ref, hH_u, smul_smul, mul_comm c₀]
    have hHF_ψ : (H.mat * F_j) *ᵥ (ψ s).vec = ((lamH : ℂ) * c₀) • doubleKetVec n hn0 (idxOf j.castSucc) := by
      rw [← Matrix.mulVec_mulVec, hF_ψ, Matrix.mulVec_smul, hH_dd, smul_smul, mul_comm c₀]
    have hHFdag_ψ : (H.mat * F_jᴴ) *ᵥ (ψ s).vec = (-(lamH : ℂ) * c_j s j) • basisVec (refDet n) := by
      rw [← Matrix.mulVec_mulVec, hFdag_ψ, Matrix.mulVec_smul, hH_ref, smul_smul, mul_comm (c_j s j)]
    have hFH_ψ : (F_j * H.mat) *ᵥ (ψ s).vec = (-(lamH : ℂ) * c₀) • doubleKetVec n hn0 (idxOf j.castSucc) := by
      rw [← Matrix.mulVec_mulVec, hHψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hF_u, smul_zero, add_zero]; rfl
    have hFdagH_ψ : (F_jᴴ * H.mat) *ᵥ (ψ s).vec = ((lamH : ℂ) * c_j s j) • basisVec (refDet n) := by
      rw [← Matrix.mulVec_mulVec, hHψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hact.2.2.2.2.2.1, smul_zero, zero_add]
      have hFdag_u : F_jᴴ *ᵥ u_exc s = c_j s j • basisVec (refDet n) := by
        have h := hFdag_ψ
        rw [hψ_split s, Matrix.mulVec_add, Matrix.mulVec_smul, hact.2.2.2.2.2.1, smul_zero, zero_add] at h
        exact h
      rw [hFdag_u, smul_smul]
    have hComm_ψ : (H.mat * G_j - G_j * H.mat) *ᵥ (ψ s).vec =
        ((2 * lamH : ℂ) * c₀) • doubleKetVec n hn0 (idxOf j.castSucc) +
        ((2 * lamH : ℂ) * c_j s j) • basisVec (refDet n) := by
      dsimp only [G_j]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        hHF_ψ, hHFdag_ψ, hFH_ψ, hFdagH_ψ]
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    -- Inner products `⟨ψ_s | D⟩ = c₀` and `⟨ψ_s | D_j⟩ = c_j s j`.
    have hin_ref : vecInner (ψ s).vec (basisVec (refDet n)) = c₀ := by
      have hu_r' : vecInner (u_exc s) (basisVec (refDet n)) = 0 := by
        rw [← vecInner_conj, hu_orth_ref, star_zero]
      rw [hψ_split s, vecInner_add_left, vecInner_smul_left, vecInner_basisVec, hu_r']
      simp only [↓reduceIte, mul_one, add_zero, c₀, Complex.star_def, Complex.conj_ofReal]
    have hin_dj : vecInner (ψ s).vec (doubleKetVec n hn0 (idxOf j.castSucc)) = c_j s j := by
      rw [hψ_split s, vecInner_add_left, vecInner_smul_left, hact.2.2.1, mul_zero, zero_add]
      dsimp only [u_exc]
      rw [vecInner_add_left, vecInner_smul_left,
        hact.2.1 _ _ (fun h => by
          have hv := congrArg Fin.val (idxOf.injective h)
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega), mul_zero, add_zero]
      unfold vecInner
      simp only [Finset.sum_apply, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · change vecInner (c_j s j • doubleKetVec n hn0 (idxOf j.castSucc))
          (doubleKetVec n hn0 (idxOf j.castSucc)) = c_j s j
        rw [vecInner_smul_left, vecInner_self_eq_ofReal, hact.1, Complex.ofReal_one, mul_one]
        dsimp only [c_j]; rw [Complex.star_def, Complex.conj_ofReal]
      · intro i _ hi
        change vecInner (c_j s i • doubleKetVec n hn0 (idxOf i.castSucc))
          (doubleKetVec n hn0 (idxOf j.castSucc)) = 0
        rw [vecInner_smul_left,
          hact.2.1 _ _ (fun h => hi (Fin.castSucc_injective k (idxOf.injective h))), mul_zero]
      · simp
    let commH : HermitianMat (QubitVec n) ℂ := ⟨H.mat * G_j - G_j * H.mat, hCommH⟩
    let iGH : HermitianMat (QubitVec n) ℂ := ⟨Complex.I • G_j, hIG_H⟩
    have hexp_comm : (MState.pure (ψ s)).exp_val commH = 2 * d * qSign (s j) / b := by
      rw [pure_exp_val_eq_vecInner_re]
      change (vecInner (ψ s).vec ((H.mat * G_j - G_j * H.mat) *ᵥ (ψ s).vec)).re = _
      rw [hComm_ψ, vecInner_add_right, vecInner_smul_right, vecInner_smul_right, hin_dj, hin_ref]
      have hval : (2 * lamH : ℂ) * c₀ * c_j s j + (2 * lamH : ℂ) * c_j s j * c₀ =
          ((2 * d * qSign (s j) / b : ℝ) : ℂ) := by
        dsimp only [c₀, c_j]
        have h2d : 2 * lamH * Real.sin θ * Real.cos θ = d := by
          have := congrArg (lamH * ·) h2sc
          field_simp [hlam.ne'] at this
          linarith
        have hR : 2 * lamH * Real.cos θ * (Real.sin θ * qSign (s j) / b) +
            2 * lamH * (Real.sin θ * qSign (s j) / b) * Real.cos θ =
            2 * d * qSign (s j) / b := by
          field_simp [hb.ne']
          linear_combination qSign (s j) * h2d
        exact_mod_cast hR
      rw [hval, Complex.ofReal_re]
    have hgrad_eq : gradDir H (MState.pure (ψ s)) iGH = d * qSign (s j) / b := by
      have hrel : hermCommutator iGH H = (1 / 2 : ℝ) • commH := by
        apply HermitianMat.ext_iff.mpr
        rw [hermCommutator_mat, HermitianMat.mat_smul (1 / 2 : ℝ) commH]
        have hR : ((1 / 2 : ℝ) • commH.mat : Matrix (QubitVec n) (QubitVec n) ℂ) =
            ((1 / 2 : ℝ) : ℂ) • (H.mat * G_j - G_j * H.mat) := by
          ext x y; simp only [commH, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; rfl
        rw [hR]
        change (Complex.I / 2 : ℂ) • ((Complex.I • G_j) * H.mat - H.mat * (Complex.I • G_j)) =
          ((1 / 2 : ℝ) : ℂ) • (H.mat * G_j - G_j * H.mat)
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul]
        have hcoef : (Complex.I / 2 : ℂ) * Complex.I = -((1 / 2 : ℝ) : ℂ) := by
          have hI2 := Complex.I_mul_I
          push_cast; linear_combination (1 / 2 : ℂ) * hI2
        rw [hcoef, neg_smul, ← smul_neg, neg_sub]
      unfold gradDir
      rw [hrel, MState.exp_val, real_inner_smul_right, ← MState.exp_val, hexp_comm]
      ring
    exact ⟨hexp_comm, hgrad_eq⟩
  -- Part 4: Amplitude bounds, exact flip difference & exact flip overlap `1 - 2 a^2`.
  have ha_pos : 0 < a := div_pos hsinθ_pos hb
  have hsin_le_d : Real.sin θ ≤ d / lamH := by
    have h1 : Real.sin θ ≤ Real.sin (2 * θ) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], h2θ_le⟩
        (by linarith)
    linarith [hsin2θ]
  have ha_le1 : a ≤ d / (b * lamH) := by
    dsimp only [a]
    calc Real.sin θ / b ≤ (d / lamH) / b := div_le_div_of_nonneg_right hsin_le_d hb.le
      _ = d / (b * lamH) := by field_simp [hb.ne', hlam.ne']
  have ha_le2 : a ≤ 1 / (lamH / ε) := by
    have hd_b : d / b ≤ ε := by
      rw [div_le_iff₀ hb]
      have h1 : d / ε ≤ b := le_max_right _ _
      have := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_div_cancel₀ d hε.ne'] at this
    calc a ≤ d / (b * lamH) := ha_le1
      _ = (d / b) / lamH := by field_simp [hb.ne', hlam.ne']
      _ ≤ ε / lamH := div_le_div_of_nonneg_right hd_b hlam.le
      _ = 1 / (lamH / ε) := by field_simp [hlam.ne', hε.ne']
  have h2a2_le : 2 * a ^ 2 ≤ 1 := by
    have hsin2 : 2 * Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hb1 : 1 ≤ b := le_max_left _ _
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have ha2 : a ^ 2 ≤ Real.sin θ ^ 2 := by
      dsimp only [a]; rw [div_pow]
      exact div_le_self (sq_nonneg _) hb2
    linarith
  have hflip_diff : ∀ s j, (ψ (flipBit s j)).vec - (ψ s).vec =
      ((-2 * a * qSign (s j) : ℝ) : ℂ) • doubleKetVec n hn0 (idxOf j.castSucc) := by
    intro s j
    funext x
    rw [hψ_split (flipBit s j), hψ_split s]
    dsimp only [u_exc]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum_sub :
        (∑ i : Fin k, c_j (flipBit s j) i * doubleKetVec n hn0 (idxOf i.castSucc) x) -
        (∑ i : Fin k, c_j s i * doubleKetVec n hn0 (idxOf i.castSucc) x) =
        ((-2 * a * qSign (s j) : ℝ) : ℂ) * doubleKetVec n hn0 (idxOf j.castSucc) x := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp only [c_j, flipBit, Function.update_self, qSign_flip, a]
        push_cast; ring
      · intro i _ hi
        simp only [c_j, flipBit, Function.update_of_ne hi, sub_self]
      · simp
    linear_combination hsum_sub
  have hflip_overlap : ∀ s j,
      vecInner (ψ s).vec (ψ (flipBit s j)).vec = ((1 - 2 * a ^ 2 : ℝ) : ℂ) := by
    intro s j
    have hrew : (ψ (flipBit s j)).vec =
        (ψ s).vec + ((-2 * a * qSign (s j) : ℝ) : ℂ) • doubleKetVec n hn0 (idxOf j.castSucc) := by
      funext x
      have hx := congrFun (hflip_diff s j) x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination hx
    rw [hrew, vecInner_add_right, vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one,
      vecInner_smul_right]
    -- Compute `vecInner (ψ s).vec (doubleKetVec n hn0 (idxOf j.castSucc)) = (a * qSign (s j) : ℂ)`.
    have hin : vecInner (ψ s).vec (doubleKetVec n hn0 (idxOf j.castSucc)) = ((a * qSign (s j) : ℝ) : ℂ) := by
      rw [hψ_split s, vecInner_add_left, vecInner_smul_left, hact.2.2.1, mul_zero, zero_add]
      dsimp only [u_exc]
      rw [vecInner_add_left, vecInner_smul_left,
        hact.2.1 _ _ (fun h => by
          have hv := congrArg Fin.val (idxOf.injective h)
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega), mul_zero, add_zero]
      unfold vecInner
      simp only [Finset.sum_apply, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · change vecInner (c_j s j • doubleKetVec n hn0 (idxOf j.castSucc))
          (doubleKetVec n hn0 (idxOf j.castSucc)) = _
        rw [vecInner_smul_left, vecInner_self_eq_ofReal, hact.1, Complex.ofReal_one, mul_one]
        simp only [c_j, a, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · intro i _ hi
        change vecInner (c_j s i • doubleKetVec n hn0 (idxOf i.castSucc))
          (doubleKetVec n hn0 (idxOf j.castSucc)) = 0
        rw [vecInner_smul_left,
          hact.2.1 _ _ (fun h => hi (Fin.castSucc_injective k (idxOf.injective h))), mul_zero]
      · simp
    rw [hin]
    have hq2 := qSign_sq (s j)
    have hR : 1 + (-2 * a * qSign (s j)) * (a * qSign (s j)) = 1 - 2 * a ^ 2 := by
      linear_combination (-2 * a ^ 2) * hq2
    exact_mod_cast hR
  exact ⟨hvac, hvar, ⟨hgap, hderiv⟩, ha_pos, ha_le1, ha_le2, h2a2_le, hflip_diff, hflip_overlap⟩

/-! ### Anticommuting Contraction Disk & Belovs Adversary Reflection Lower Bound (`app_extensions.tex:435-464`) -/

/-- **Anticommuting Contraction Disk (`sec:overview`, `app_extensions.tex:441`):**
    For any two anticommuting Hermitian contractions `P, Q` (`P Q + Q P = 0`, `‖P‖ ≤ 1`, `‖Q‖ ≤ 1`)
    and any density state `ρ`, `⟨P⟩_ρ^2 + ⟨Q⟩_ρ^2 ≤ 1`. -/
theorem anticomm_contraction_disk {α : Type} [Fintype α] [DecidableEq α]
    (P Q : HermitianMat α ℂ) (hanti : P.mat * Q.mat + Q.mat * P.mat = 0)
    (hP : ‖P.mat‖ ≤ 1) (hQ : ‖Q.mat‖ ≤ 1) (ρ : MState α) :
    (ρ.exp_val P) ^ 2 + (ρ.exp_val Q) ^ 2 ≤ 1 := by
  set x : ℝ := ρ.exp_val P
  set y : ℝ := ρ.exp_val Q
  let M : HermitianMat α ℂ := x • P + y • Q
  have hM2 : M.matᴴ * M.mat =
      ((x ^ 2 : ℝ) : ℂ) • (P.mat * P.mat) + ((y ^ 2 : ℝ) : ℂ) • (Q.mat * Q.mat) := by
    rw [M.H.eq]
    have hMmat : M.mat = (x : ℂ) • P.mat + (y : ℂ) • Q.mat := by
      ext i j
      simp only [M, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hMmat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hcross : ((x : ℂ) * (y : ℂ)) • (P.mat * Q.mat) + ((y : ℂ) * (x : ℂ)) • (Q.mat * P.mat) = 0 := by
      rw [mul_comm (y : ℂ) (x : ℂ), ← smul_add, hanti, smul_zero]
    have hxy : (x : ℂ) * (x : ℂ) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hyy : (y : ℂ) * (y : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hxy, hyy]
    calc ((x ^ 2 : ℝ) : ℂ) • (P.mat * P.mat) + ((x : ℂ) * (y : ℂ)) • (P.mat * Q.mat) +
          (((y : ℂ) * (x : ℂ)) • (Q.mat * P.mat) + ((y ^ 2 : ℝ) : ℂ) • (Q.mat * Q.mat))
        = ((x ^ 2 : ℝ) : ℂ) • (P.mat * P.mat) +
          (((x : ℂ) * (y : ℂ)) • (P.mat * Q.mat) + ((y : ℂ) * (x : ℂ)) • (Q.mat * P.mat)) +
          ((y ^ 2 : ℝ) : ℂ) • (Q.mat * Q.mat) := by abel
      _ = ((x ^ 2 : ℝ) : ℂ) • (P.mat * P.mat) + ((y ^ 2 : ℝ) : ℂ) • (Q.mat * Q.mat) := by
          rw [hcross, add_zero]
  have hM_norm : ‖M.mat‖ ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M.mat u‖ ^ 2 ≤ (Real.sqrt (x ^ 2 + y ^ 2) * ‖u‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M.mat u‖ ^ 2 = vecNormSq (M.mat *ᵥ u.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      have h2 : ‖u‖ ^ 2 = vecNormSq u.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
      have hquad : vecNormSq (M.mat *ᵥ u.ofLp) =
          x ^ 2 * vecNormSq (P.mat *ᵥ u.ofLp) + y ^ 2 * vecNormSq (Q.mat *ᵥ u.ofLp) := by
        have hC : (vecNormSq (M.mat *ᵥ u.ofLp) : ℂ) =
            ((x ^ 2 * vecNormSq (P.mat *ᵥ u.ofLp) + y ^ 2 * vecNormSq (Q.mat *ᵥ u.ofLp) : ℝ) : ℂ) := by
          rw [← vecInner_self_eq_ofReal, vecInner_mulVec_left, Matrix.mulVec_mulVec, hM2,
            Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vecInner_add_right,
            vecInner_smul_right, vecInner_smul_right, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hP2 : vecInner u.ofLp (P.mat *ᵥ (P.mat *ᵥ u.ofLp)) = (vecNormSq (P.mat *ᵥ u.ofLp) : ℂ) := by
            rw [← vecInner_self_eq_ofReal, vecInner_mulVec_left, P.H.eq]
          have hQ2 : vecInner u.ofLp (Q.mat *ᵥ (Q.mat *ᵥ u.ofLp)) = (vecNormSq (Q.mat *ᵥ u.ofLp) : ℂ) := by
            rw [← vecInner_self_eq_ofReal, vecInner_mulVec_left, Q.H.eq]
          rw [hP2, hQ2]; push_cast; ring
        exact Complex.ofReal_injective hC
      have hPu : vecNormSq (P.mat *ᵥ u.ofLp) ≤ vecNormSq u.ofLp := by
        rw [← vecNorm_sq, ← vecNorm_sq]
        have hle := (vecNorm_mulVec_le P.mat u.ofLp).trans (mul_le_of_le_one_left (vecNorm_nonneg _) hP)
        nlinarith [vecNorm_nonneg (P.mat *ᵥ u.ofLp), vecNorm_nonneg u.ofLp]
      have hQu : vecNormSq (Q.mat *ᵥ u.ofLp) ≤ vecNormSq u.ofLp := by
        rw [← vecNorm_sq, ← vecNorm_sq]
        have hle := (vecNorm_mulVec_le Q.mat u.ofLp).trans (mul_le_of_le_one_left (vecNorm_nonneg _) hQ)
        nlinarith [vecNorm_nonneg (Q.mat *ᵥ u.ofLp), vecNorm_nonneg u.ofLp]
      rw [h1, hquad, mul_pow, Real.sq_sqrt (by positivity), h2]
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M.mat u‖ ≤ Real.sqrt (x ^ 2 + y ^ 2) * ‖u‖ := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M.mat u),
        mul_nonneg (Real.sqrt_nonneg (x ^ 2 + y ^ 2)) (norm_nonneg u)]
    exact hle_n
  have hexp_M : ρ.exp_val M = x ^ 2 + y ^ 2 := by
    dsimp only [M]
    rw [MState.exp_val, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    change x * ρ.exp_val P + y * ρ.exp_val Q = x ^ 2 + y ^ 2
    ring
  have htr_bound : ρ.exp_val M ≤ ‖M.mat‖ := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
    have htn1 : ρ.m.traceNorm = 1 := by
      have h : (ρ.m.traceNorm : ℂ) = (1 : ℂ) := by
        rw [← ρ.tr']; exact ρ.psd.traceNorm_eq_trace
      exact Complex.ofReal_injective h
    calc ((ρ.m * M.mat).trace).re
        ≤ ‖(ρ.m * M.mat).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ (ρ.m * M.mat).traceNorm := Matrix.abs_trace_le_traceNorm (ρ.m * M.mat)
      _ ≤ ρ.m.traceNorm * ‖M.mat‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm ρ.m M.mat
      _ = ‖M.mat‖ := by rw [htn1, one_mul]
  have hr : x ^ 2 + y ^ 2 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    linarith [hexp_M, htr_bound, hM_norm]
  have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hsq : (x ^ 2 + y ^ 2) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (x ^ 2 + y ^ 2)]
  nlinarith

/-- Tensor product of two kets `|u⟩ ⊗ |v⟩ : Ket (α × β)`. -/
def ketTensor {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (u : Ket α) (v : Ket β) : Ket (α × β) :=
  ⟨fun p => u.vec p.1 * v.vec p.2, by
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hu : ∑ x : α, ‖u.vec x‖ ^ 2 = 1 := vecNormSq_ket u
    have hv : ∑ y : β, ‖v.vec y‖ ^ 2 = 1 := vecNormSq_ket v
    rw [hu, hv, mul_one]⟩

/-- Apply a unitary matrix to a ket `U |φ⟩ : Ket α`. -/
def unitaryMulKet {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (φ : Ket α) : Ket α :=
  ⟨U *ᵥ φ.vec, by
    change vecNormSq (U *ᵥ φ.vec) = 1
    rw [vecNormSq_unitary_mulVec hU, vecNormSq_ket]⟩

/-- Uniform superposition `|+^k⟩ = 2^{-k/2} ∑_{s ∈ {0,1}^k} |s⟩` on the hidden register `QubitVec k`. -/
def advPlusKet (k : ℕ) : Ket (QubitVec k) :=
  ⟨fun _ => (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ), by
    have hcard : Fintype.card (QubitVec k) = 2 ^ k := by simp [QubitVec]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'⟩

/-- Adversary progress operator `W = ∑_{j < k} X_j` on the hidden register `QubitVec k`. -/
def advHiddenW (k : ℕ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  ∑ j : Fin k, pauliMat (singleQubitPauli j .X)

/-- Adversary progress operator `W = ∑_{j < k} X_j` bundled as a `HermitianMat`. -/
def advHiddenWHerm (k : ℕ) : HermitianMat (QubitVec k) ℂ :=
  ∑ j : Fin k, pauliHerm (singleQubitPauli j .X)

lemma advHiddenWHerm_mat (k : ℕ) : (advHiddenWHerm k).mat = advHiddenW k := by
  simp [advHiddenWHerm, advHiddenW, HermitianMat.mat_finset_sum]

/-- Adversary state-preparation isometry-up-to-√2 `V |s⟩ = |s⟩ ⊗ (|vac⟩ - |ψ_s⟩)` (`app_extensions.tex:447`). -/
def advIsoV {k : ℕ} {d : Type} [Fintype d] (vac : Ket d) (ψ : QubitVec k → Ket d) :
    Matrix (QubitVec k × d) (QubitVec k) ℂ :=
  Matrix.of fun p s => if p.1 = s then vac.vec p.2 - (ψ s).vec p.2 else 0

/-- State-preparation reflection oracle `𝒰 = I - V V†` mapping `|s⟩|vac⟩ ↦ |s⟩|ψ_s⟩` (`app_extensions.tex:449`). -/
def advOracleU {k : ℕ} {d : Type} [Fintype d] [DecidableEq d] (vac : Ket d) (ψ : QubitVec k → Ket d) :
    Matrix (QubitVec k × d) (QubitVec k × d) ℂ :=
  1 - advIsoV vac ψ * (advIsoV vac ψ)ᴴ

/-- Apply a `Q`-query coherent circuit alternating local unitaries `I_k ⊗ V_t` on `d × w`
    and oracle unitaries `O_t` on `QubitVec k × (d × w)`. -/
def advCircuitUnitary {k : ℕ} {d w : Type} [Fintype d] [DecidableEq d] [Fintype w] [DecidableEq w] :
    (Q : ℕ) →
    (Fin Q → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ) →
    (Fin (Q + 1) → Matrix (d × w) (d × w) ℂ) →
    Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ
  | 0, _, V => (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ V 0
  | Q + 1, O, V =>
      ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ V (Fin.last (Q + 1))) *
        O (Fin.last Q) *
        advCircuitUnitary Q (fun t => O t.castSucc) (fun t => V t.castSucc)

lemma advCircuitUnitary_mem {k : ℕ} {d w : Type} [Fintype d] [DecidableEq d] [Fintype w] [DecidableEq w] :
    ∀ (Q : ℕ)
      (O : Fin Q → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
      (V : Fin (Q + 1) → Matrix (d × w) (d × w) ℂ),
      (∀ t, O t ∈ Matrix.unitaryGroup _ ℂ) →
      (∀ t, V t ∈ Matrix.unitaryGroup _ ℂ) →
      advCircuitUnitary Q O V ∈ Matrix.unitaryGroup (QubitVec k × (d × w)) ℂ
  | 0, _, V, _, hV => by
      dsimp only [advCircuitUnitary]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker (1 : Matrix (QubitVec k) (QubitVec k) ℂ) (V 0),
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h1 := (Matrix.mem_unitaryGroup_iff).mp (hV 0)
      rw [Matrix.star_eq_conjTranspose] at h1
      rw [h1, Matrix.one_kronecker_one]
  | Q + 1, O, V, hO, hV => by
      dsimp only [advCircuitUnitary]
      have hlast : ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ V (Fin.last (Q + 1))) ∈
          Matrix.unitaryGroup (QubitVec k × (d × w)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_kronecker (1 : Matrix (QubitVec k) (QubitVec k) ℂ) (V (Fin.last (Q + 1))),
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have h1 := (Matrix.mem_unitaryGroup_iff).mp (hV (Fin.last (Q + 1)))
        rw [Matrix.star_eq_conjTranspose] at h1
        rw [h1, Matrix.one_kronecker_one]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hlast (hO (Fin.last Q)))
        (advCircuitUnitary_mem Q _ _ (fun t => hO t.castSucc) (fun t => hV t.castSucc))

/-- Controlled / workspace-lifted call to `𝒰 = advOracleU vac ψ` (covers `𝒰 ⊗ I_w`, `𝒰† ⊗ I_w`,
    `ctrl-𝒰`, `ctrl-𝒰†`, and multi-controlled calls via any Boolean predicate `ctrl : w → Bool`). -/
def advControlledOracle {k : ℕ} {d w : Type} [Fintype d] [DecidableEq d] [DecidableEq w]
    (vac : Ket d) (ψ : QubitVec k → Ket d) (ctrl : w → Bool) :
    Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ :=
  Matrix.of fun p q =>
    if p.2.2 = q.2.2 then
      if ctrl p.2.2 then advOracleU vac ψ (p.1, p.2.1) (q.1, q.2.1)
      else if p.1 = q.1 ∧ p.2.1 = q.2.1 then 1 else 0
    else 0

/-- **Adversary Reflection Commutator & Coherent Query Lower Bound (`app_extensions.tex:435-464`):**
    Given a family of pure states `ψ : QubitVec k → Ket d` orthogonal to `vac : Ket d`, with
    orthonormal flip directions `D : Fin k → (d → ℂ)` and amplitude `a > 0` satisfying
    `|ψ_{flipBit s j}⟩ - |ψ_s⟩ = (-2 a qSign(s j)) |D_j⟩`:
    1. `V† V = 2 I`, `𝒰 = I - V V†` is a Hermitian unitary reflection preparing `|s⟩|ψ_s⟩`
       from `|s⟩|vac⟩`.
    2. For `W' = W ⊗ I_d` and `A = W' V - V W`: `[W', 𝒰] = V A† - A V†`, `A† A = (4 a^2 k) I`,
       and `‖[W', 𝒰]‖ ≤ 4 a √(2 k)`.
    3. Every workspace-lifted or controlled/inverse call `advControlledOracle vac ψ ctrl` is
       unitary and satisfies `‖[W ⊗ I_{d × w}, O]‖ ≤ 4 a √(2 k)`.
    4. Any `Q`-query coherent circuit on `QubitVec k × (d × w)` starting from `|+^k⟩ ⊗ |φ₀⟩`
       whose final state has Hermitian readout contractions `B_j` (`‖B_j‖ ≤ 1`) achieving
       `⟨Z_j ⊗ B_j⟩ ≥ 1/3` for all `j : Fin k` obeys
       `(1 - √(8/9)) k ≤ Q * (4 a √(2 k))`; in particular, if `a ≤ 1 / L` (`0 < L`), then
       `((1 - √(8/9)) / (4 √2)) * L * √k ≤ Q`. -/
theorem adversary_reflection_commutator_lb {k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (vac : Ket d) (ψ : QubitVec k → Ket d) (D : Fin k → (d → ℂ)) {a : ℝ} (ha : 0 < a)
    (hvac : ∀ s, vecInner vac.vec (ψ s).vec = 0)
    (hD_norm : ∀ j, vecNormSq (D j) = 1)
    (hD_orth : ∀ i j, i ≠ j → vecInner (D i) (D j) = 0)
    (hflip : ∀ s j, (ψ (flipBit s j)).vec - (ψ s).vec = ((-2 * a * qSign (s j) : ℝ) : ℂ) • D j) :
    let V := advIsoV vac ψ
    let 𝒰 := advOracleU vac ψ
    let W := advHiddenW k
    let W' := W ⊗ₖ (1 : Matrix d d ℂ)
    let A := W' * V - V * W
    (Vᴴ * V = (2 : ℂ) • 1 ∧ 𝒰ᴴ = 𝒰 ∧ 𝒰 ∈ Matrix.unitaryGroup (QubitVec k × d) ℂ ∧
      ∀ s, 𝒰 *ᵥ (ketTensor (basisKet s) vac).vec = (ketTensor (basisKet s) (ψ s)).vec) ∧
    (W' * 𝒰 - 𝒰 * W' = V * Aᴴ - A * Vᴴ ∧
      Aᴴ * A = ((4 * a ^ 2 * (k : ℝ) : ℝ) : ℂ) • 1 ∧
      ‖W' * 𝒰 - 𝒰 * W'‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ))) ∧
    (∀ {w : Type} [Fintype w] [DecidableEq w] (ctrl : w → Bool),
      let O := advControlledOracle vac ψ ctrl
      let W_tot := W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ)
      O ∈ Matrix.unitaryGroup (QubitVec k × (d × w)) ℂ ∧
      ‖W_tot * O - O * W_tot‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ))) ∧
    (∀ {w : Type} [Fintype w] [DecidableEq w] (Q : ℕ) (φ₀ : Ket (d × w))
      (O : Fin Q → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
      (hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ),
      (∀ t, ‖(W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ)) * O t -
          O t * (W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ))‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ))) →
      ∀ (Vloc : Fin (Q + 1) → Matrix (d × w) (d × w) ℂ)
      (hV_u : ∀ t, Vloc t ∈ Matrix.unitaryGroup _ ℂ)
      (B : Fin k → HermitianMat (d × w) ℂ),
      (∀ j, ‖(B j).mat‖ ≤ 1) →
      let Ψ_final := unitaryMulKet (advCircuitUnitary Q O Vloc)
        (advCircuitUnitary_mem Q O Vloc hO_u hV_u) (ketTensor (advPlusKet k) φ₀)
      (∀ j : Fin k, (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val
        ((pauliHerm (singleQubitPauli j .Z)).kronecker (B j))) →
      (1 - Real.sqrt (8 / 9)) * (k : ℝ) ≤ (Q : ℝ) * (4 * a * Real.sqrt (2 * (k : ℝ))) ∧
      ∀ L : ℝ, 0 < L → a ≤ 1 / L →
        ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L * Real.sqrt (k : ℝ) ≤ (Q : ℝ)) := by
  intro V 𝒰 W W' A
  -- Part 1: `Vᴴ V = 2 I`, `𝒰` Hermitian unitary reflection preparing `|s⟩|ψ_s⟩`.
  have hVV : Vᴴ * V = (2 : ℂ) • 1 := by
    ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, advIsoV, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s₁]
    · by_cases h : s₁ = s₂
      · subst h
        simp only [↓reduceIte, mul_one]
        change vecInner (vac.vec - (ψ s₁).vec) (vac.vec - (ψ s₁).vec) = 2
        have hv1 : vecInner vac.vec vac.vec = 1 := by
          rw [vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one]
        have hψ1 : vecInner (ψ s₁).vec (ψ s₁).vec = 1 := by
          rw [vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one]
        have hψv : vecInner (ψ s₁).vec vac.vec = 0 := by
          rw [← vecInner_conj, hvac s₁, star_zero]
        rw [vecInner_sub_left, vecInner_sub_right, vecInner_sub_right, hv1, hψ1, hvac s₁, hψv]
        norm_num
      · simp [h]
    · intro s' _ hs'; refine Finset.sum_eq_zero fun x _ => by simp [hs']
    · simp
  have h𝒰H : 𝒰ᴴ = 𝒰 := by
    dsimp only [𝒰, advOracleU]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have h𝒰_sq : 𝒰 * 𝒰 = 1 := by
    dsimp only [𝒰, advOracleU]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.one_mul]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h𝒰_u : 𝒰 ∈ Matrix.unitaryGroup (QubitVec k × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, h𝒰H, h𝒰_sq]
  have h𝒰_prep : ∀ s, 𝒰 *ᵥ (ketTensor (basisKet s) vac).vec = (ketTensor (basisKet s) (ψ s)).vec := by
    intro s
    have hVdag : Vᴴ *ᵥ (ketTensor (basisKet s) vac).vec = basisVec s := by
      funext s'
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V, advIsoV, Matrix.of_apply,
        ketTensor, basisKet, basisVec, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · by_cases h : s = s'
        · subst h
          simp only [↓reduceIte, one_mul]
          change vecInner (vac.vec - (ψ s).vec) vac.vec = 1
          have hv1 : vecInner vac.vec vac.vec = 1 := by
            rw [vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one]
          have hψv : vecInner (ψ s).vec vac.vec = 0 := by
            rw [← vecInner_conj, hvac s, star_zero]
          rw [vecInner_sub_left, hv1, hψv, sub_zero]
        · simp [h, Ne.symm h]
      · intro s'' _ hs''; refine Finset.sum_eq_zero fun x _ => by simp [hs'']
      · simp
    dsimp only [𝒰, advOracleU]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hVdag]
    funext ⟨s', x⟩
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, advIsoV, Matrix.of_apply,
      ketTensor, basisKet, basisVec]
    rw [Finset.sum_eq_single s]
    · by_cases h : s' = s <;> simp [h]
    · intro s'' _ hs''; simp [hs'']
    · simp
  -- Part 2: Commutator `[W', 𝒰] = V Aᴴ - A Vᴴ`, `Aᴴ A = (4 a^2 k) I`, `‖[W', 𝒰]‖ ≤ 4 a √(2k)`.
  have hWH : Wᴴ = W := by
    have h := (advHiddenWHerm k).H.eq
    rwa [advHiddenWHerm_mat] at h
  have hW'H : W'ᴴ = W' := by
    dsimp only [W']
    rw [Matrix.conjTranspose_kronecker W (1 : Matrix d d ℂ), hWH, Matrix.conjTranspose_one]
  have hcomm_eq : W' * 𝒰 - 𝒰 * W' = V * Aᴴ - A * Vᴴ := by
    dsimp only [𝒰, advOracleU, A]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW'H, hWH,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  -- Explicit entry formula for `W` and `A`.
  have hW_entry : ∀ s' s : QubitVec k, W s' s = ∑ j : Fin k, if s' = flipBit s j then (1 : ℂ) else 0 := by
    intro s' s
    simp only [W, advHiddenW, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmv := congrFun (singleQubitPauli_X_mulVec_basis j s) s'
    simp only [Matrix.mulVec, dotProduct, basisVec] at hmv
    rw [Finset.sum_eq_single s] at hmv
    · simpa using hmv
    · intro z _ hz; simp [hz]
    · simp
  have hA_entry : ∀ (s' : QubitVec k) (x : d) (s : QubitVec k),
      A (s', x) s = ∑ j : Fin k, if s' = flipBit s j then ((-2 * a * qSign (s j) : ℝ) : ℂ) * D j x else 0 := by
    intro s' x s
    dsimp only [A, W', V, advIsoV]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    have hL : ∑ s'' : QubitVec k, ∑ y : d,
        W s' s'' * (if x = y then 1 else 0) * (if s'' = s then vac.vec y - (ψ s).vec y else 0) =
        W s' s * (vac.vec x - (ψ s).vec x) := by
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      · intro s'' _ hs''; refine Finset.sum_eq_zero fun y _ => by simp [hs'']
      · simp
    have hR : ∑ s'' : QubitVec k,
        (if s' = s'' then vac.vec x - (ψ s'').vec x else 0) * W s'' s =
        (vac.vec x - (ψ s').vec x) * W s' s := by
      rw [Finset.sum_eq_single s']
      · simp
      · intro s'' _ hs''; simp [Ne.symm hs'']
      · simp
    rw [hL, hR]
    have hdiff : W s' s * (vac.vec x - (ψ s).vec x) - (vac.vec x - (ψ s').vec x) * W s' s =
        W s' s * ((ψ s').vec x - (ψ s).vec x) := by ring
    rw [hdiff, hW_entry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : s' = flipBit s j
    · subst h
      simp only [↓reduceIte, one_mul]
      have hf := congrFun (hflip s j) x
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hf
    · simp [h]
  have hAA : Aᴴ * A = ((4 * a ^ 2 * (k : ℝ) : ℝ) : ℂ) • 1 := by
    ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_prod_type, hA_entry]
    have hinner : ∀ s' : QubitVec k,
        ∑ x : d,
          star (∑ j₁ : Fin k, if s' = flipBit s₁ j₁ then ((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ) * D j₁ x else 0) *
          (∑ j₂ : Fin k, if s' = flipBit s₂ j₂ then ((-2 * a * qSign (s₂ j₂) : ℝ) : ℂ) * D j₂ x else 0) =
        ∑ j : Fin k,
          if s' = flipBit s₁ j ∧ s' = flipBit s₂ j then ((4 * a ^ 2 : ℝ) : ℂ) else 0 := by
      intro s'
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j₁]
      · by_cases h1 : s' = flipBit s₁ j₁ <;> by_cases h2 : s' = flipBit s₂ j₁
        · have hs_eq : s₁ = s₂ := (flipBit_eq_iff s₁ s₂ j₁).mp (h1.symm.trans h2)
          subst hs_eq; subst h1
          simp only [↓reduceIte, and_self, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hsum_D : ∑ x : d,
              ((starRingEnd ℂ) (D j₁ x) * ((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ)) *
                (((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ) * D j₁ x) =
              (((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ) * ((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ)) *
                vecInner (D j₁) (D j₁) := by
            unfold vecInner; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by simp only [Complex.star_def]; ring
          rw [hsum_D, vecInner_self_eq_ofReal, hD_norm j₁, Complex.ofReal_one, mul_one]
          have hq := qSign_sq (s₁ j₁)
          have hR : (-2 * a * qSign (s₁ j₁)) * (-2 * a * qSign (s₁ j₁)) = 4 * a ^ 2 := by
            linear_combination (4 * a ^ 2) * hq
          exact_mod_cast hR
        · have hne : flipBit s₁ j₁ ≠ flipBit s₂ j₁ := by rwa [← h1]
          subst h1; simp [hne]
        · have hne : flipBit s₂ j₁ ≠ flipBit s₁ j₁ := by rwa [← h2]
          subst h2; simp [hne]
        · simp [h1, h2]
      · intro j₂ _ hj₂
        by_cases h1 : s' = flipBit s₁ j₁ <;> by_cases h2 : s' = flipBit s₂ j₂
        · subst h1
          simp only [↓reduceIte, h2, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hsum_D : ∑ x : d,
              ((starRingEnd ℂ) (D j₁ x) * ((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ)) *
                (((-2 * a * qSign (s₂ j₂) : ℝ) : ℂ) * D j₂ x) =
              (((-2 * a * qSign (s₁ j₁) : ℝ) : ℂ) * ((-2 * a * qSign (s₂ j₂) : ℝ) : ℂ)) *
                vecInner (D j₁) (D j₂) := by
            unfold vecInner; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by simp only [Complex.star_def]; ring
          rw [hsum_D, hD_orth j₁ j₂ (Ne.symm hj₂), mul_zero]
        · have hne : flipBit s₁ j₁ ≠ flipBit s₂ j₂ := by rwa [← h1]
          subst h1; simp [hne]
        · have hne : flipBit s₂ j₂ ≠ flipBit s₁ j₁ := by rwa [← h2]
          subst h2; simp [hne]
        · simp [h1, h2]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hsum_s' : ∀ j : Fin k,
        ∑ s' : QubitVec k, (if s' = flipBit s₁ j ∧ s' = flipBit s₂ j then ((4 * a ^ 2 : ℝ) : ℂ) else 0) =
        if s₁ = s₂ then ((4 * a ^ 2 : ℝ) : ℂ) else 0 := by
      intro j
      rw [Finset.sum_eq_single (flipBit s₁ j)]
      · by_cases h : s₁ = s₂
        · subst h; simp
        · have hne : flipBit s₁ j ≠ flipBit s₂ j := fun he => h ((flipBit_eq_iff s₁ s₂ j).mp he)
          simp [h, hne]
      · intro s' _ hs'; simp [hs']
      · simp
    simp_rw [hsum_s']
    by_cases h : s₁ = s₂
    · simp only [h, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · simp [h]
  -- Helper for rectangular operator norms via `Mᴴ * M = c • 1`.
  have hrect_bound : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
      (M : Matrix α β ℂ) {C : ℝ}, 0 ≤ C → Mᴴ * M = ((C ^ 2 : ℝ) : ℂ) • 1 →
      (∀ u : β → ℂ, vecNorm (M *ᵥ u) ≤ C * vecNorm u) ∧
      (∀ v : α → ℂ, vecNorm (Mᴴ *ᵥ v) ≤ C * vecNorm v) := by
    intro α β _ _ _ M C hC hMM
    have hfwd : ∀ u : β → ℂ, vecNorm (M *ᵥ u) ≤ C * vecNorm u := by
      intro u
      have hsq : vecNormSq (M *ᵥ u) = C ^ 2 * vecNormSq u := by
        have hCeq : (vecNormSq (M *ᵥ u) : ℂ) = ((C ^ 2 * vecNormSq u : ℝ) : ℂ) := by
          rw [← vecInner_self_eq_ofReal, vecInner_mulVec_left, Matrix.mulVec_mulVec, hMM,
            Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_smul_right, vecInner_self_eq_ofReal]
          push_cast; ring
        exact Complex.ofReal_injective hCeq
      rw [vecNorm, hsq, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]; rfl
    have hadj : ∀ v : α → ℂ, vecNorm (Mᴴ *ᵥ v) ≤ C * vecNorm v := by
      intro v
      have hsq : vecNorm (Mᴴ *ᵥ v) ^ 2 ≤ (C * vecNorm v) * vecNorm (Mᴴ *ᵥ v) := by
        have h1 : (vecNorm (Mᴴ *ᵥ v) ^ 2 : ℝ) = ‖vecInner (Mᴴ *ᵥ v) (Mᴴ *ᵥ v)‖ := by
          rw [vecNorm_sq, vecInner_self_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (vecNormSq_nonneg _)]
        rw [h1, vecInner_mulVec_left, Matrix.conjTranspose_conjTranspose]
        calc ‖vecInner v (M *ᵥ (Mᴴ *ᵥ v))‖
            ≤ vecNorm v * vecNorm (M *ᵥ (Mᴴ *ᵥ v)) := norm_vecInner_le _ _
          _ ≤ vecNorm v * (C * vecNorm (Mᴴ *ᵥ v)) :=
              mul_le_mul_of_nonneg_left (hfwd (Mᴴ *ᵥ v)) (vecNorm_nonneg v)
          _ = (C * vecNorm v) * vecNorm (Mᴴ *ᵥ v) := by ring
      by_cases hz : vecNorm (Mᴴ *ᵥ v) = 0
      · rw [hz]; exact mul_nonneg hC (vecNorm_nonneg v)
      · have hpos : 0 < vecNorm (Mᴴ *ᵥ v) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hz)
        nlinarith
    exact ⟨hfwd, hadj⟩
  have hV_bd := hrect_bound V (Real.sqrt_nonneg 2) (by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simpa using hVV)
  have hA_bd := hrect_bound A (by positivity : 0 ≤ 2 * a * Real.sqrt (k : ℝ)) (by
    have hsq : (2 * a * Real.sqrt (k : ℝ)) ^ 2 = 4 * a ^ 2 * (k : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    rw [hsq]; exact hAA)
  have hcomm_vec : ∀ u : QubitVec k × d → ℂ,
      vecNorm ((W' * 𝒰 - 𝒰 * W') *ᵥ u) ≤ (4 * a * Real.sqrt (2 * (k : ℝ))) * vecNorm u := by
    intro u
    rw [hcomm_eq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have htri : vecNorm (V *ᵥ (Aᴴ *ᵥ u) - A *ᵥ (Vᴴ *ᵥ u)) ≤
        vecNorm (V *ᵥ (Aᴴ *ᵥ u)) + vecNorm (A *ᵥ (Vᴴ *ᵥ u)) := by
      let eu : EuclideanSpace ℂ (QubitVec k × d) := WithLp.toLp 2 (V *ᵥ (Aᴴ *ᵥ u))
      let ev : EuclideanSpace ℂ (QubitVec k × d) := WithLp.toLp 2 (A *ᵥ (Vᴴ *ᵥ u))
      have hsub : ‖eu - ev‖ = vecNorm (V *ᵥ (Aᴴ *ᵥ u) - A *ᵥ (Vᴴ *ᵥ u)) := by
        have hsq : ‖eu - ev‖ ^ 2 = vecNorm (V *ᵥ (Aᴴ *ᵥ u) - A *ᵥ (Vᴴ *ᵥ u)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
        nlinarith [norm_nonneg (eu - ev), vecNorm_nonneg (V *ᵥ (Aᴴ *ᵥ u) - A *ᵥ (Vᴴ *ᵥ u))]
      have heu : ‖eu‖ = vecNorm (V *ᵥ (Aᴴ *ᵥ u)) := by
        have hsq : ‖eu‖ ^ 2 = vecNorm (V *ᵥ (Aᴴ *ᵥ u)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
        nlinarith [norm_nonneg eu, vecNorm_nonneg (V *ᵥ (Aᴴ *ᵥ u))]
      have hev : ‖ev‖ = vecNorm (A *ᵥ (Vᴴ *ᵥ u)) := by
        have hsq : ‖ev‖ ^ 2 = vecNorm (A *ᵥ (Vᴴ *ᵥ u)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
        nlinarith [norm_nonneg ev, vecNorm_nonneg (A *ᵥ (Vᴴ *ᵥ u))]
      rw [← hsub, ← heu, ← hev]
      exact norm_sub_le eu ev
    have h1 : vecNorm (V *ᵥ (Aᴴ *ᵥ u)) ≤ Real.sqrt 2 * ((2 * a * Real.sqrt (k : ℝ)) * vecNorm u) :=
      (hV_bd.1 _).trans (mul_le_mul_of_nonneg_left (hA_bd.2 u) (Real.sqrt_nonneg 2))
    have h2 : vecNorm (A *ᵥ (Vᴴ *ᵥ u)) ≤ (2 * a * Real.sqrt (k : ℝ)) * (Real.sqrt 2 * vecNorm u) :=
      (hA_bd.1 _).trans (mul_le_mul_of_nonneg_left (hV_bd.2 u) (by positivity))
    have hsqrt2k : Real.sqrt 2 * Real.sqrt (k : ℝ) = Real.sqrt (2 * (k : ℝ)) :=
      (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (k : ℝ)).symm
    calc vecNorm (V *ᵥ (Aᴴ *ᵥ u) - A *ᵥ (Vᴴ *ᵥ u))
        ≤ vecNorm (V *ᵥ (Aᴴ *ᵥ u)) + vecNorm (A *ᵥ (Vᴴ *ᵥ u)) := htri
      _ ≤ Real.sqrt 2 * ((2 * a * Real.sqrt (k : ℝ)) * vecNorm u) +
          (2 * a * Real.sqrt (k : ℝ)) * (Real.sqrt 2 * vecNorm u) := add_le_add h1 h2
      _ = (4 * a * (Real.sqrt 2 * Real.sqrt (k : ℝ))) * vecNorm u := by ring
      _ = (4 * a * Real.sqrt (2 * (k : ℝ))) * vecNorm u := by rw [hsqrt2k]
  have hcomm_norm : ‖W' * 𝒰 - 𝒰 * W'‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ)) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W' * 𝒰 - 𝒰 * W') u‖ =
        vecNorm ((W' * 𝒰 - 𝒰 * W') *ᵥ u.ofLp) := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W' * 𝒰 - 𝒰 * W') u‖ ^ 2 =
          vecNorm ((W' * 𝒰 - 𝒰 * W') *ᵥ u.ofLp) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (W' * 𝒰 - 𝒰 * W') u),
        vecNorm_nonneg ((W' * 𝒰 - 𝒰 * W') *ᵥ u.ofLp)]
    have h2 : ‖u‖ = vecNorm u.ofLp := by
      have hsq : ‖u‖ ^ 2 = vecNorm u.ofLp ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg u, vecNorm_nonneg u.ofLp]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W' * 𝒰 - 𝒰 * W') u‖ ≤ _
    rw [h1, h2]
    exact hcomm_vec u.ofLp
  -- Part 3: Workspace-lifted & controlled oracle calls `advControlledOracle vac ψ ctrl`.
  have hctrl_prop : ∀ {w : Type} [Fintype w] [DecidableEq w] (ctrl : w → Bool),
      let O := advControlledOracle vac ψ ctrl
      let W_tot := W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ)
      O ∈ Matrix.unitaryGroup (QubitVec k × (d × w)) ℂ ∧
      ‖W_tot * O - O * W_tot‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ)) := by
    intro w _ _ ctrl O W_tot
    have hOH : Oᴴ = O := by
      ext ⟨s₁, x₁, y₁⟩ ⟨s₂, x₂, y₂⟩
      simp only [Matrix.conjTranspose_apply, O, advControlledOracle, Matrix.of_apply]
      by_cases hy : y₁ = y₂
      · subst hy
        simp only [↓reduceIte]
        cases hc : ctrl y₁
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hs : s₁ = s₂ <;> by_cases hx : x₁ = x₂ <;> simp [hs, hx, eq_comm]
        · simp only [↓reduceIte]
          simpa [Matrix.conjTranspose_apply] using congrFun₂ h𝒰H (s₁, x₁) (s₂, x₂)
      · simp [hy, Ne.symm hy]
    have h𝒰_def : advOracleU vac ψ = 𝒰 := rfl
    have hO_sq : O * O = 1 := by
      ext ⟨s₁, x₁, y₁⟩ ⟨s₂, x₂, y₂⟩
      simp only [Matrix.mul_apply, O, advControlledOracle, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, h𝒰_def]
      by_cases hy : y₁ = y₂
      · subst hy
        have hsum_y : ∀ (s : QubitVec k) (x : d),
            ∑ y : w,
              (if y₁ = y then if ctrl y₁ then 𝒰 (s₁, x₁) (s, x) else if s₁ = s ∧ x₁ = x then 1 else 0 else 0) *
              (if y = y₁ then if ctrl y then 𝒰 (s, x) (s₂, x₂) else if s = s₂ ∧ x = x₂ then 1 else 0 else 0) =
            (if ctrl y₁ then 𝒰 (s₁, x₁) (s, x) else if s₁ = s ∧ x₁ = x then 1 else 0) *
            (if ctrl y₁ then 𝒰 (s, x) (s₂, x₂) else if s = s₂ ∧ x = x₂ then 1 else 0) := by
          intro s x
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y _ hy'; simp [Ne.symm hy']
          · simp
        simp_rw [hsum_y]
        cases hc : ctrl y₁
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single s₁]
          · rw [Finset.sum_eq_single x₁]
            · by_cases hs : s₁ = s₂ <;> by_cases hx : x₁ = x₂ <;> simp [hs, hx]
            · intro x _ hx; simp [Ne.symm hx]
            · simp
          · intro s _ hs; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hs]
          · simp
        · simp only [↓reduceIte]
          have hsq_e := congrFun₂ h𝒰_sq (s₁, x₁) (s₂, x₂)
          simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] using hsq_e
      · have hzero : ∀ (s : QubitVec k) (x : d) (y : w),
            (if y₁ = y then if ctrl y₁ then 𝒰 (s₁, x₁) (s, x) else if s₁ = s ∧ x₁ = x then 1 else 0 else 0) *
            (if y = y₂ then if ctrl y then 𝒰 (s, x) (s₂, x₂) else if s = s₂ ∧ x = x₂ then 1 else 0 else 0) = 0 := by
          intro s x y
          by_cases h1 : y₁ = y
          · subst h1; simp [hy]
          · simp [h1]
        have hne_pair : (s₁, x₁, y₁) ≠ (s₂, x₂, y₂) := fun h => hy (congrArg (fun p => p.2.2) h)
        simp only [hzero, Finset.sum_const_zero, hne_pair, ↓reduceIte]
    have hO_u : O ∈ Matrix.unitaryGroup (QubitVec k × (d × w)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hOH, hO_sq]
    have hO_comm : ‖W_tot * O - O * W_tot‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ)) := by
      -- Block-diagonal commutator: each `y : w` block is `if ctrl y then [W', 𝒰] else 0`.
      have hact_slice : ∀ (u : QubitVec k × (d × w) → ℂ) (s : QubitVec k) (x : d) (y : w),
          ((W_tot * O - O * W_tot) *ᵥ u) (s, x, y) =
          if ctrl y then ((W' * 𝒰 - 𝒰 * W') *ᵥ (fun p : QubitVec k × d => u (p.1, p.2, y))) (s, x) else 0 := by
        intro u s x y
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
          W_tot, O, advControlledOracle, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
          Fintype.sum_prod_type, h𝒰_def]
        -- Simplify `(W_tot * O) (s, x, y) (s', x', y')` and `(O * W_tot) (s, x, y) (s', x', y')`.
        have hWO : ∀ (s' : QubitVec k) (x' : d) (y' : w),
            (∑ s'' : QubitVec k, ∑ x'' : d, ∑ y'' : w,
              W s s'' * (if (x, y) = (x'', y'') then 1 else 0) *
              (if y'' = y' then if ctrl y'' then 𝒰 (s'', x'') (s', x') else if s'' = s' ∧ x'' = x' then 1 else 0 else 0)) =
            if y = y' then
              if ctrl y then (W' * 𝒰) (s, x) (s', x')
              else if x = x' then W s s' else 0
            else 0 := by
          intro s' x' y'
          have hxy : ∀ s'' : QubitVec k,
              ∑ x'' : d, ∑ y'' : w,
                W s s'' * (if (x, y) = (x'', y'') then 1 else 0) *
                (if y'' = y' then if ctrl y'' then 𝒰 (s'', x'') (s', x') else if s'' = s' ∧ x'' = x' then 1 else 0 else 0) =
              W s s'' * (if y = y' then if ctrl y then 𝒰 (s'', x) (s', x') else if s'' = s' ∧ x = x' then 1 else 0 else 0) := by
            intro s''
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]
              · simp
              · intro y'' _ hy''; simp [Ne.symm hy'']
              · simp
            · intro x'' _ hx''; refine Finset.sum_eq_zero fun y'' _ => by simp [Ne.symm hx'']
            · simp
          simp_rw [hxy]
          by_cases hy' : y = y'
          · subst hy'
            simp only [↓reduceIte]
            cases hc : ctrl y
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.sum_eq_single s']
              · by_cases hx' : x = x' <;> simp [hx']
              · intro s'' _ hs''; simp [hs'']
              · simp
            · simp only [↓reduceIte]
              simp only [W', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s'' _ => ?_
              rw [Finset.sum_eq_single x]
              · simp
              · intro x'' _ hx''; simp [Ne.symm hx'']
              · simp
          · simp [hy']
        have hOW : ∀ (s' : QubitVec k) (x' : d) (y' : w),
            (∑ s'' : QubitVec k, ∑ x'' : d, ∑ y'' : w,
              (if y = y'' then if ctrl y then 𝒰 (s, x) (s'', x'') else if s = s'' ∧ x = x'' then 1 else 0 else 0) *
              (W s'' s' * (if (x'', y'') = (x', y') then 1 else 0))) =
            if y = y' then
              if ctrl y then (𝒰 * W') (s, x) (s', x')
              else if x = x' then W s s' else 0
            else 0 := by
          intro s' x' y'
          have hxy : ∀ s'' : QubitVec k,
              ∑ x'' : d, ∑ y'' : w,
                (if y = y'' then if ctrl y then 𝒰 (s, x) (s'', x'') else if s = s'' ∧ x = x'' then 1 else 0 else 0) *
                (W s'' s' * (if (x'', y'') = (x', y') then 1 else 0)) =
              (if y = y' then if ctrl y then 𝒰 (s, x) (s'', x') else if s = s'' ∧ x = x' then 1 else 0 else 0) * W s'' s' := by
            intro s''
            rw [Finset.sum_eq_single x']
            · rw [Finset.sum_eq_single y']
              · simp
              · intro y'' _ hy''; simp [hy'']
              · simp
            · intro x'' _ hx''; refine Finset.sum_eq_zero fun y'' _ => by simp [hx'']
            · simp
          simp_rw [hxy]
          by_cases hy' : y = y'
          · subst hy'
            simp only [↓reduceIte]
            cases hc : ctrl y
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.sum_eq_single s]
              · by_cases hx' : x = x' <;> simp [hx']
              · intro s'' _ hs''; simp [Ne.symm hs'']
              · simp
            · simp only [↓reduceIte]
              simp only [W', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s'' _ => ?_
              rw [Finset.sum_eq_single x']
              · simp
              · intro x'' _ hx''; simp [hx'']
              · simp
          · simp [hy']
        simp_rw [hWO, hOW]
        have hsum_y : ∀ (f : QubitVec k → d → ℂ),
            (∑ s' : QubitVec k, ∑ x' : d, ∑ y' : w, (if y = y' then f s' x' else 0) * u (s', x', y')) =
            ∑ s' : QubitVec k, ∑ x' : d, f s' x' * u (s', x', y) := by
          intro f
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [Ne.symm hy']
          · simp
        rw [hsum_y, hsum_y]
        cases ctrl y
        · simp
        · simp [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W_tot * O - O * W_tot) u‖ ^ 2 ≤
          (4 * a * Real.sqrt (2 * (k : ℝ)) * ‖u‖) ^ 2 := by
        have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W_tot * O - O * W_tot) u‖ ^ 2 =
            vecNormSq ((W_tot * O - O * W_tot) *ᵥ u.ofLp) := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        have h2 : ‖u‖ ^ 2 = vecNormSq u.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [h1, mul_pow, h2]
        unfold vecNormSq
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hreord : ∀ g : QubitVec k × (d × w) → ℝ,
            (∑ s : QubitVec k, ∑ p : d × w, g (s, p)) =
            ∑ y : w, ∑ s : QubitVec k, ∑ x : d, g (s, x, y) := by
          intro g
          simp_rw [Fintype.sum_prod_type]
          calc ∑ s, ∑ x, ∑ y, g (s, x, y)
              = ∑ s, ∑ y, ∑ x, g (s, x, y) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y, ∑ s, ∑ x, g (s, x, y) := Finset.sum_comm
        rw [hreord (fun p => ‖((W_tot * O - O * W_tot) *ᵥ u.ofLp) p‖ ^ 2),
          hreord (fun p => ‖u.ofLp p‖ ^ 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hslice : (∑ s : QubitVec k, ∑ x : d, ‖((W_tot * O - O * W_tot) *ᵥ u.ofLp) (s, x, y)‖ ^ 2) ≤
            (4 * a * Real.sqrt (2 * (k : ℝ))) ^ 2 *
              (∑ s : QubitVec k, ∑ x : d, ‖u.ofLp (s, x, y)‖ ^ 2) := by
          simp_rw [hact_slice u.ofLp _ _ y]
          cases ctrl y
          · simp; positivity
          · simp only [↓reduceIte]
            let slice : QubitVec k × d → ℂ := fun p => u.ofLp (p.1, p.2, y)
            have hL : (∑ s : QubitVec k, ∑ x : d, ‖((W' * 𝒰 - 𝒰 * W') *ᵥ slice) (s, x)‖ ^ 2) =
                vecNorm ((W' * 𝒰 - 𝒰 * W') *ᵥ slice) ^ 2 := by
              rw [vecNorm_sq]; unfold vecNormSq; rw [Fintype.sum_prod_type]
            have hR : (∑ s : QubitVec k, ∑ x : d, ‖slice (s, x)‖ ^ 2) = vecNorm slice ^ 2 := by
              rw [vecNorm_sq]; unfold vecNormSq; rw [Fintype.sum_prod_type]
            rw [hL, hR]
            have hv := hcomm_vec slice
            have hnn1 : 0 ≤ vecNorm ((W' * 𝒰 - 𝒰 * W') *ᵥ slice) := vecNorm_nonneg _
            have hnn2 : 0 ≤ (4 * a * Real.sqrt (2 * (k : ℝ))) * vecNorm slice :=
              mul_nonneg (by positivity) (vecNorm_nonneg slice)
            nlinarith only [hv, hnn1, hnn2]
        exact hslice
      have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W_tot * O - O * W_tot) u‖ ≤
          4 * a * Real.sqrt (2 * (k : ℝ)) * ‖u‖ := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_tot * O - O * W_tot) u),
          mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * a * Real.sqrt (2 * (k : ℝ))) (norm_nonneg u)]
      exact hle_n
    exact ⟨hO_u, hO_comm⟩
  -- Part 4: Coherent `Q`-query telescoping lower bound.
  refine ⟨⟨hVV, h𝒰H, h𝒰_u, h𝒰_prep⟩, ⟨hcomm_eq, hAA, hcomm_norm⟩, hctrl_prop, ?_⟩
  intro w _ _ Q φ₀ O hO_u hO_comm Vloc hV_u B hB_norm Ψ_final hsucc
  let W_totH : HermitianMat (QubitVec k × (d × w)) ℂ :=
    (advHiddenWHerm k).kronecker (1 : HermitianMat (d × w) ℂ)
  have hW_tot_mat : W_totH.mat = W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ) := by
    simp [W_totH, W, HermitianMat.kronecker_mat, advHiddenWHerm_mat]
  -- Initial expectation `⟨Ψ_0 | W_tot | Ψ_0⟩ = k`.
  have hinit : (MState.pure (ketTensor (advPlusKet k) φ₀)).exp_val W_totH = (k : ℝ) := by
    rw [pure_exp_val_eq_vecInner_re, hW_tot_mat]
    have hW_plus : W *ᵥ (advPlusKet k).vec = (k : ℂ) • (advPlusKet k).vec := by
      funext s
      simp only [Matrix.mulVec, dotProduct, hW_entry, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin k,
          ∑ s' : QubitVec k, (if s = flipBit s' j then (1 : ℂ) else 0) * (advPlusKet k).vec s' =
          (advPlusKet k).vec s := by
        intro j
        rw [Finset.sum_eq_single (flipBit s j)]
        · simp [flipBit_involutive, advPlusKet]
        · intro s' _ hs'
          have hne : s ≠ flipBit s' j := fun h => hs' (by rw [h, flipBit_involutive])
          simp [hne]
        · simp
      simp_rw [hj]
      simp [Finset.sum_const, Finset.card_univ]
    have hmul_init : (W ⊗ₖ (1 : Matrix (d × w) (d × w) ℂ)) *ᵥ (ketTensor (advPlusKet k) φ₀).vec =
        (k : ℂ) • (ketTensor (advPlusKet k) φ₀).vec := by
      funext ⟨s, z⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, ketTensor,
        Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ s' : QubitVec k,
          ∑ z' : d × w, W s s' * (if z = z' then 1 else 0) * ((advPlusKet k).vec s' * φ₀.vec z') =
          (W s s' * (advPlusKet k).vec s') * φ₀.vec z := by
        intro s'
        rw [Finset.sum_eq_single z]
        · simp; ring
        · intro z' _ hz'; simp [Ne.symm hz']
        · simp
      rw [Finset.sum_congr rfl fun s' _ => hinner s', ← Finset.sum_mul]
      have hWs := congrFun hW_plus s
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hWs
      rw [hWs]; ring
    rw [hmul_init, vecInner_smul_right, vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one,
      mul_one]
    simp
  -- Stepwise change bound for any unitary `U`: `|⟨U φ | W_tot | U φ⟩ - ⟨φ | W_tot | φ⟩| ≤ ‖[W_tot, U]‖`.
  have hstep_bd : ∀ (U : Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
      (hU : U ∈ Matrix.unitaryGroup _ ℂ) (φ : Ket (QubitVec k × (d × w))),
      |(MState.pure (unitaryMulKet U hU φ)).exp_val W_totH - (MState.pure φ).exp_val W_totH| ≤
        ‖W_totH.mat * U - U * W_totH.mat‖ := by
    intro U hU φ
    rw [pure_exp_val_eq_vecInner_re, pure_exp_val_eq_vecInner_re]
    have hdiff : vecInner (unitaryMulKet U hU φ).vec (W_totH.mat *ᵥ (unitaryMulKet U hU φ).vec) -
        vecInner φ.vec (W_totH.mat *ᵥ φ.vec) =
        vecInner (U *ᵥ φ.vec) ((W_totH.mat * U - U * W_totH.mat) *ᵥ φ.vec) := by
      change vecInner (U *ᵥ φ.vec) (W_totH.mat *ᵥ (U *ᵥ φ.vec)) -
          vecInner φ.vec (W_totH.mat *ᵥ φ.vec) = _
      have hU'U : Uᴴ * U = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff').mp hU
        rwa [Matrix.star_eq_conjTranspose] at h
      have h2 : vecInner (U *ᵥ φ.vec) ((U * W_totH.mat) *ᵥ φ.vec) = vecInner φ.vec (W_totH.mat *ᵥ φ.vec) := by
        rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
      rw [Matrix.sub_mulVec, vecInner_sub_right, h2, Matrix.mulVec_mulVec]
    calc |(vecInner (unitaryMulKet U hU φ).vec (W_totH.mat *ᵥ (unitaryMulKet U hU φ).vec)).re -
          (vecInner φ.vec (W_totH.mat *ᵥ φ.vec)).re|
        = |(vecInner (unitaryMulKet U hU φ).vec (W_totH.mat *ᵥ (unitaryMulKet U hU φ).vec) -
            vecInner φ.vec (W_totH.mat *ᵥ φ.vec)).re| := by rw [Complex.sub_re]
      _ = |(vecInner (U *ᵥ φ.vec) ((W_totH.mat * U - U * W_totH.mat) *ᵥ φ.vec)).re| := by rw [hdiff]
      _ ≤ ‖vecInner (U *ᵥ φ.vec) ((W_totH.mat * U - U * W_totH.mat) *ᵥ φ.vec)‖ := Complex.abs_re_le_norm _
      _ ≤ vecNorm (U *ᵥ φ.vec) * vecNorm ((W_totH.mat * U - U * W_totH.mat) *ᵥ φ.vec) :=
          norm_vecInner_le _ _
      _ ≤ 1 * (‖W_totH.mat * U - U * W_totH.mat‖ * 1) := by
          have hnu : vecNorm (U *ᵥ φ.vec) = 1 := by
            rw [vecNorm, vecNormSq_unitary_mulVec hU, vecNormSq_ket, Real.sqrt_one]
          have hnv : vecNorm ((W_totH.mat * U - U * W_totH.mat) *ᵥ φ.vec) ≤
              ‖W_totH.mat * U - U * W_totH.mat‖ * 1 := by
            simpa [vecNorm_ket] using vecNorm_mulVec_le (W_totH.mat * U - U * W_totH.mat) φ.vec
          rw [hnu]; exact mul_le_mul_of_nonneg_left hnv zero_le_one
      _ = ‖W_totH.mat * U - U * W_totH.mat‖ := by ring
  -- Local algorithm unitaries `I_k ⊗ Vloc` commute with `W_totH`.
  have hloc_comm : ∀ U_loc : Matrix (d × w) (d × w) ℂ,
      W_totH.mat * ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_loc) -
        ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_loc) * W_totH.mat = 0 := by
    intro U_loc
    rw [hW_tot_mat, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sub_self]
  -- Telescoping induction on `Q`.
  have htelescope : ∀ (m : ℕ)
      (Om : Fin m → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
      (hOm_u : ∀ t, Om t ∈ Matrix.unitaryGroup _ ℂ)
      (hOm_c : ∀ t, ‖W_totH.mat * Om t - Om t * W_totH.mat‖ ≤ 4 * a * Real.sqrt (2 * (k : ℝ)))
      (Vm : Fin (m + 1) → Matrix (d × w) (d × w) ℂ)
      (hVm_u : ∀ t, Vm t ∈ Matrix.unitaryGroup _ ℂ)
      (φ : Ket (QubitVec k × (d × w))),
      |(MState.pure (unitaryMulKet (advCircuitUnitary m Om Vm)
          (advCircuitUnitary_mem m Om Vm hOm_u hVm_u) φ)).exp_val W_totH -
        (MState.pure φ).exp_val W_totH| ≤ (m : ℝ) * (4 * a * Real.sqrt (2 * (k : ℝ))) := by
    intro m
    induction m with
    | zero =>
        intro Om hOm_u hOm_c Vm hVm_u φ
        have hbd := hstep_bd (advCircuitUnitary 0 Om Vm) (advCircuitUnitary_mem 0 Om Vm hOm_u hVm_u) φ
        dsimp only [advCircuitUnitary] at hbd ⊢
        rw [hloc_comm (Vm 0), norm_zero] at hbd
        simpa using hbd
    | succ m ih =>
        intro Om hOm_u hOm_c Vm hVm_u φ
        let U_prev := advCircuitUnitary m (fun t => Om t.castSucc) (fun t => Vm t.castSucc)
        have hU_prev := advCircuitUnitary_mem m _ _ (fun t => hOm_u t.castSucc) (fun t => hVm_u t.castSucc)
        let φ₁ := unitaryMulKet U_prev hU_prev φ
        let φ₂ := unitaryMulKet (Om (Fin.last m)) (hOm_u (Fin.last m)) φ₁
        let U_last := (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ Vm (Fin.last (m + 1))
        have hU_last : U_last ∈ Matrix.unitaryGroup _ ℂ := by
          dsimp only [U_last]
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_kronecker (1 : Matrix (QubitVec k) (QubitVec k) ℂ) (Vm (Fin.last (m + 1))),
            Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have h1 := (Matrix.mem_unitaryGroup_iff).mp (hVm_u (Fin.last (m + 1)))
          rw [Matrix.star_eq_conjTranspose] at h1
          rw [h1, Matrix.one_kronecker_one]
        have hket_eq : unitaryMulKet (advCircuitUnitary (m + 1) Om Vm)
            (advCircuitUnitary_mem (m + 1) Om Vm hOm_u hVm_u) φ = unitaryMulKet U_last hU_last φ₂ := by
          ext x
          change ((U_last * Om (Fin.last m) * U_prev) *ᵥ φ.vec) x =
            (U_last *ᵥ (Om (Fin.last m) *ᵥ (U_prev *ᵥ φ.vec))) x
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hket_eq]
        have h1 := ih (fun t => Om t.castSucc) (fun t => hOm_u t.castSucc) (fun t => hOm_c t.castSucc)
          (fun t => Vm t.castSucc) (fun t => hVm_u t.castSucc) φ
        have h2 := (hstep_bd (Om (Fin.last m)) (hOm_u (Fin.last m)) φ₁).trans (hOm_c (Fin.last m))
        have h3 : |(MState.pure (unitaryMulKet U_last hU_last φ₂)).exp_val W_totH -
            (MState.pure φ₂).exp_val W_totH| ≤ 0 := by
          have h := hstep_bd U_last hU_last φ₂
          rwa [hloc_comm (Vm (Fin.last (m + 1))), norm_zero] at h
        have htri : |(MState.pure (unitaryMulKet U_last hU_last φ₂)).exp_val W_totH - (MState.pure φ).exp_val W_totH| ≤
            |(MState.pure (unitaryMulKet U_last hU_last φ₂)).exp_val W_totH - (MState.pure φ₂).exp_val W_totH| +
            |(MState.pure φ₂).exp_val W_totH - (MState.pure φ₁).exp_val W_totH| +
            |(MState.pure φ₁).exp_val W_totH - (MState.pure φ).exp_val W_totH| := by
          calc _ = |((MState.pure (unitaryMulKet U_last hU_last φ₂)).exp_val W_totH - (MState.pure φ₂).exp_val W_totH) +
                    (((MState.pure φ₂).exp_val W_totH - (MState.pure φ₁).exp_val W_totH) +
                     ((MState.pure φ₁).exp_val W_totH - (MState.pure φ).exp_val W_totH))| := by
                congr 1; ring
            _ ≤ |(MState.pure (unitaryMulKet U_last hU_last φ₂)).exp_val W_totH - (MState.pure φ₂).exp_val W_totH| +
                |((MState.pure φ₂).exp_val W_totH - (MState.pure φ₁).exp_val W_totH) +
                 ((MState.pure φ₁).exp_val W_totH - (MState.pure φ).exp_val W_totH)| := abs_add_le _ _
            _ ≤ _ := by
                have h23 := abs_add_le
                  ((MState.pure φ₂).exp_val W_totH - (MState.pure φ₁).exp_val W_totH)
                  ((MState.pure φ₁).exp_val W_totH - (MState.pure φ).exp_val W_totH)
                linarith
        push_cast
        linarith
  -- Final expectation upper bound `⟨Ψ_final | W_tot | Ψ_final⟩ ≤ k * √(8/9)` via `anticomm_contraction_disk`.
  have hfinal_le : (MState.pure Ψ_final).exp_val W_totH ≤ (k : ℝ) * Real.sqrt (8 / 9) := by
    have hsplit : W_totH = ∑ j : Fin k, (pauliHerm (singleQubitPauli j .X)).kronecker (1 : HermitianMat (d × w) ℂ) := by
      apply HermitianMat.ext_iff.mpr
      rw [hW_tot_mat, HermitianMat.mat_finset_sum]
      ext ⟨s₁, z₁⟩ ⟨s₂, z₂⟩
      simp only [W, advHiddenW, Matrix.sum_apply, HermitianMat.kronecker_mat, pauliHerm_mat,
        HermitianMat.mat_one, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [hsplit, MState.exp_val, inner_sum]
    have hterm : ∀ j : Fin k,
        ⟪(MState.pure Ψ_final).M, (pauliHerm (singleQubitPauli j .X)).kronecker (1 : HermitianMat (d × w) ℂ)⟫ ≤
        Real.sqrt (8 / 9) := by
      intro j
      let Pj : HermitianMat (QubitVec k × (d × w)) ℂ :=
        (pauliHerm (singleQubitPauli j .X)).kronecker (1 : HermitianMat (d × w) ℂ)
      let Qj : HermitianMat (QubitVec k × (d × w)) ℂ :=
        (pauliHerm (singleQubitPauli j .Z)).kronecker (B j)
      have hanti_XZ : pauliMat (singleQubitPauli j .X) * pauliMat (singleQubitPauli j .Z) =
          -(pauliMat (singleQubitPauli j .Z) * pauliMat (singleQubitPauli j .X)) := by
        apply pauliMat_anticomm_of_symplectic_one
        unfold pauliSymplectic
        rw [Finset.sum_eq_single j]
        · simp [singleQubitPauli, pauli1Symplectic, pauli1X, pauli1Z]
        · intro i _ hi; simp [singleQubitPauli, hi, pauli1Symplectic, pauli1X, pauli1Z]
        · simp
      have hanti : Pj.mat * Qj.mat + Qj.mat * Pj.mat = 0 := by
        simp only [Pj, Qj, HermitianMat.kronecker_mat, pauliHerm_mat, HermitianMat.mat_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        ext ⟨s₁, z₁⟩ ⟨s₂, z₂⟩
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.kroneckerMap_apply, hanti_XZ,
          Matrix.neg_apply]
        ring
      have hPj_norm : ‖Pj.mat‖ ≤ 1 := by
        have hP_u : Pj.mat ∈ Matrix.unitaryGroup _ ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Pj.H.eq]
          simp only [Pj, HermitianMat.kronecker_mat, pauliHerm_mat, HermitianMat.mat_one,
            ← Matrix.mul_kronecker_mul, pauliMat_sq_one, Matrix.one_mul, Matrix.one_kronecker_one]
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Pj.mat u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          change vecNormSq (Pj.mat *ᵥ u.ofLp) = vecNormSq u.ofLp
          exact vecNormSq_unitary_mulVec hP_u u.ofLp
        have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Pj.mat u‖ ≤ ‖u‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) Pj.mat u), norm_nonneg u]
        exact hle_n
      have hQj_norm : ‖Qj.mat‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Qj.mat u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Qj.mat u‖ ^ 2 = vecNormSq (Qj.mat *ᵥ u.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq]; rfl
          have h2 : ‖u‖ ^ 2 = vecNormSq u.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
          rw [h1, h2]
          unfold vecNormSq
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun s _ => ?_
          have hslice : ∀ z : d × w, (Qj.mat *ᵥ u.ofLp) (s, z) =
              (qSign (s j) : ℂ) * ((B j).mat *ᵥ (fun z' => u.ofLp (s, z'))) z := by
            intro z
            simp only [Matrix.mulVec, dotProduct, Qj, HermitianMat.kronecker_mat, pauliHerm_mat,
              Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
            have hZ_ent : ∀ s' : QubitVec k, pauliMat (singleQubitPauli j .Z) s s' =
                if s = s' then (qSign (s j) : ℂ) else 0 := by
              intro s'
              have hmv := congrFun (singleQubitPauli_Z_mulVec_basis j s') s
              simp only [Matrix.mulVec, dotProduct, basisVec, Pi.smul_apply, smul_eq_mul] at hmv
              rw [Finset.sum_eq_single s'] at hmv
              · by_cases hs : s = s'
                · subst hs; simpa using hmv
                · simpa [hs] using hmv
              · intro t _ ht; simp [ht]
              · simp
            simp_rw [hZ_ent]
            rw [Finset.sum_eq_single s]
            · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun z' _ => by ring
            · intro s' _ hs'; refine Finset.sum_eq_zero fun z' _ => by simp [Ne.symm hs']
            · simp
          simp_rw [hslice, norm_mul, mul_pow]
          have hq1 : ‖(qSign (s j) : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, qSign_sq]
          simp_rw [hq1, one_mul]
          change vecNormSq ((B j).mat *ᵥ (fun z' => u.ofLp (s, z'))) ≤ vecNormSq (fun z' => u.ofLp (s, z'))
          rw [← vecNorm_sq, ← vecNorm_sq]
          have hle := (vecNorm_mulVec_le (B j).mat (fun z' => u.ofLp (s, z'))).trans
            (mul_le_of_le_one_left (vecNorm_nonneg (fun z' => u.ofLp (s, z'))) (hB_norm j))
          nlinarith [vecNorm_nonneg ((B j).mat *ᵥ (fun z' => u.ofLp (s, z'))),
            vecNorm_nonneg (fun z' => u.ofLp (s, z'))]
        have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Qj.mat u‖ ≤ ‖u‖ := by
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) Qj.mat u), norm_nonneg u]
        exact hle_n
      have hdisk := anticomm_contraction_disk Pj Qj hanti hPj_norm hQj_norm (MState.pure Ψ_final)
      have hQ_ge : (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val Qj := hsucc j
      have hP_sq : ((MState.pure Ψ_final).exp_val Pj) ^ 2 ≤ 8 / 9 := by nlinarith only [hdisk, hQ_ge]
      have hP_le : (MState.pure Ψ_final).exp_val Pj ≤ Real.sqrt (8 / 9) := by
        have h1 := Real.sqrt_le_sqrt hP_sq
        rw [Real.sqrt_sq_eq_abs] at h1
        exact (le_abs_self _).trans h1
      exact hP_le
    calc ∑ j : Fin k, ⟪(MState.pure Ψ_final).M, (pauliHerm (singleQubitPauli j .X)).kronecker 1⟫
        ≤ ∑ _j : Fin k, Real.sqrt (8 / 9) := Finset.sum_le_sum fun j _ => hterm j
      _ = (k : ℝ) * Real.sqrt (8 / 9) := by simp
  have hdrop : (1 - Real.sqrt (8 / 9)) * (k : ℝ) ≤ (Q : ℝ) * (4 * a * Real.sqrt (2 * (k : ℝ))) := by
    have ht := htelescope Q O hO_u (fun t => by simpa only [hW_tot_mat] using hO_comm t)
      Vloc hV_u (ketTensor (advPlusKet k) φ₀)
    have habs := (abs_le.mp ht).1
    rw [hinit] at habs
    change (1 - Real.sqrt (8 / 9)) * (k : ℝ) ≤ (Q : ℝ) * (4 * a * Real.sqrt (2 * (k : ℝ)))
    linarith [hfinal_le, habs]
  refine ⟨hdrop, ?_⟩
  intro L hL haL
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hsqrt2k : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (k : ℝ)
    rw [hsqrt2k] at hdrop
    have h1 : (1 - Real.sqrt (8 / 9)) * Real.sqrt (k : ℝ) ≤ (Q : ℝ) * (4 * a * Real.sqrt 2) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
      have hmul : (1 - Real.sqrt (8 / 9)) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) ≤
          ((Q : ℝ) * (4 * a * Real.sqrt 2)) * Real.sqrt (k : ℝ) := by
        calc (1 - Real.sqrt (8 / 9)) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)
            = (1 - Real.sqrt (8 / 9)) * (k : ℝ) := by rw [mul_assoc, hsq]
          _ ≤ (Q : ℝ) * (4 * a * (Real.sqrt 2 * Real.sqrt (k : ℝ))) := hdrop
          _ = ((Q : ℝ) * (4 * a * Real.sqrt 2)) * Real.sqrt (k : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hsqrt_k_pos
    have h2 : (Q : ℝ) * (4 * a * Real.sqrt 2) ≤ (Q : ℝ) * (4 * (1 / L) * Real.sqrt 2) := by
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have h4s : 0 ≤ 4 * Real.sqrt 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left haL (mul_nonneg hQ0 h4s)
      linarith
    have h3 : (1 - Real.sqrt (8 / 9)) * Real.sqrt (k : ℝ) ≤ (Q : ℝ) * (4 * Real.sqrt 2 / L) := by
      have : (Q : ℝ) * (4 * (1 / L) * Real.sqrt 2) = (Q : ℝ) * (4 * Real.sqrt 2 / L) := by ring
      linarith
    have hden_pos : 0 < 4 * Real.sqrt 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right h3 hL.le
    have hcancel : (Q : ℝ) * (4 * Real.sqrt 2 / L) * L = (Q : ℝ) * (4 * Real.sqrt 2) := by
      field_simp [hL.ne']
    linarith

/-! ### Exact Pure-State Trace Distance & Unrestricted-Batch Copy Lower Bound (`app_extensions.tex:427-430`) -/

/-- **Exact Pure-State Trace Distance Formula:**
    `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖_1 = 2 √(1 - |⟨ψ|φ⟩|^2)`. -/
theorem pure_state_sub_traceNorm {d : Type} [Fintype d] [DecidableEq d] (ψ φ : Ket d) :
    ((MState.pure ψ).m - (MState.pure φ).m).traceNorm =
      2 * Real.sqrt (1 - ‖vecInner ψ.vec φ.vec‖ ^ 2) := by
  set γ : ℂ := vecInner ψ.vec φ.vec
  have hγ_le : ‖γ‖ ≤ 1 := by
    calc ‖γ‖ ≤ vecNorm ψ.vec * vecNorm φ.vec := norm_vecInner_le _ _
      _ = 1 := by rw [vecNorm_ket, vecNorm_ket, mul_one]
  have hγ_sq_le : ‖γ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg γ]
  by_cases h1 : ‖γ‖ = 1
  · -- Parallel states: `|φ⟩ = γ |ψ⟩`, so `|ψ⟩⟨ψ| = |φ⟩⟨φ|` and trace norm is `0`.
    have hzero_vec : vecNormSq (φ.vec - γ • ψ.vec) = 0 := by
      have hC : (vecNormSq (φ.vec - γ • ψ.vec) : ℂ) = 0 := by
        rw [← vecInner_self_eq_ofReal, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
          vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
          vecInner_self_eq_ofReal, vecInner_self_eq_ofReal, vecNormSq_ket, vecNormSq_ket,
          ← vecInner_conj ψ.vec φ.vec]
        change (1 : ℂ) - γ * star γ - (star γ * γ - star γ * (γ * 1)) = 0
        have hgg : γ * star γ = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
        linear_combination -hgg
      exact Complex.ofReal_injective hC
    have hφ_eq : φ.vec = γ • ψ.vec := sub_eq_zero.mp ((vecNormSq_eq_zero_iff _).mp hzero_vec)
    have hmat_eq : (MState.pure ψ).m - (MState.pure φ).m = 0 := by
      ext x y
      change ψ.vec x * star (ψ.vec y) - φ.vec x * star (φ.vec y) = 0
      rw [hφ_eq]
      simp only [Pi.smul_apply, smul_eq_mul, star_mul]
      have hgg : γ * star γ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
      linear_combination -(ψ.vec x * star (ψ.vec y)) * hgg
    rw [hmat_eq, Matrix.traceNorm_zero, h1]; simp
  · -- Strict overlap `‖γ‖ < 1`: Gram-Schmidt `{e₁, e₂}` + explicit rank-2 eigenbasis + `traceNorm_rank2_orthog`.
    have hγ_lt : ‖γ‖ < 1 := lt_of_le_of_ne hγ_le h1
    set s : ℝ := Real.sqrt (1 - ‖γ‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg γ])
    have hs_sq : s ^ 2 = 1 - ‖γ‖ ^ 2 := Real.sq_sqrt (by linarith)
    let e₁ : d → ℂ := ψ.vec
    let e₂ : d → ℂ := ((s⁻¹ : ℝ) : ℂ) • (φ.vec - γ • ψ.vec)
    have he₁ : vecNormSq e₁ = 1 := vecNormSq_ket ψ
    have he12 : vecInner e₁ e₂ = 0 := by
      dsimp only [e₁, e₂]
      rw [vecInner_smul_right, vecInner_sub_right, vecInner_smul_right, vecInner_self_eq_ofReal,
        vecNormSq_ket, Complex.ofReal_one, mul_one, sub_self, mul_zero]
    have he21 : vecInner e₂ e₁ = 0 := by rw [← vecInner_conj, he12, star_zero]
    have hφ_gs : φ.vec = γ • e₁ + (s : ℂ) • e₂ := by
      dsimp only [e₁, e₂]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      push_cast; field_simp [hsC]; ring
    have he₂ : vecNormSq e₂ = 1 := by
      have h1' : vecNormSq φ.vec = 1 := vecNormSq_ket φ
      rw [hφ_gs, vecNormSq_add_orthog (by rw [vecInner_smul_left, vecInner_smul_right, he12, mul_zero, mul_zero]),
        vecNormSq_smul, vecNormSq_smul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos, hs_sq] at h1'
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      nlinarith
    -- Explicit orthonormal eigenbasis `{v₁, v₂}` of `|ψ⟩⟨ψ| - |φ⟩⟨φ|` with eigenvalues `±s`.
    let c : ℂ := (((Real.sqrt (2 * (1 + s)))⁻¹ : ℝ) : ℂ)
    have hc_pos : 0 < 2 * (1 + s) := by linarith
    have hc_sq : c * star c = ((2 * (1 + s))⁻¹ : ℂ) := by
      dsimp only [c]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
        Real.sq_sqrt hc_pos.le]
      push_cast; rfl
    have hc_norm : ‖c‖ ^ 2 = (2 * (1 + s))⁻¹ := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hc_pos.le]
    let v₁ : d → ℂ := c • (((1 + s : ℝ) : ℂ) • e₁ - star γ • e₂)
    let v₂ : d → ℂ := c • (γ • e₁ + ((1 + s : ℝ) : ℂ) • e₂)
    have hv₁ : vecNormSq v₁ = 1 := by
      have hsub : v₁ = c • (((1 + s : ℝ) : ℂ) • e₁ + (-star γ) • e₂) := by
        funext x; simp only [v₁, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
      have ho : vecInner (((1 + s : ℝ) : ℂ) • e₁) ((-star γ) • e₂) = 0 := by
        rw [vecInner_smul_left, vecInner_smul_right, he12, mul_zero, mul_zero]
      rw [hsub, vecNormSq_smul, vecNormSq_add_orthog ho, vecNormSq_smul, vecNormSq_smul,
        he₁, he₂, mul_one, mul_one, hc_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + s), norm_neg, norm_star]
      have hsum : (1 + s) ^ 2 + ‖γ‖ ^ 2 = 2 * (1 + s) := by nlinarith only [hs_sq]
      rw [hsum]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hv₂ : vecNormSq v₂ = 1 := by
      have ho : vecInner (γ • e₁) (((1 + s : ℝ) : ℂ) • e₂) = 0 := by
        rw [vecInner_smul_left, vecInner_smul_right, he12, mul_zero, mul_zero]
      rw [vecNormSq_smul, vecNormSq_add_orthog ho, vecNormSq_smul, vecNormSq_smul,
        he₁, he₂, mul_one, mul_one, hc_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + s)]
      have hsum : ‖γ‖ ^ 2 + (1 + s) ^ 2 = 2 * (1 + s) := by nlinarith only [hs_sq]
      rw [hsum]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hv12 : vecInner v₁ v₂ = 0 := by
      dsimp only [v₁, v₂]
      simp only [vecInner_smul_left, vecInner_smul_right, vecInner_sub_left, vecInner_add_right,
        vecInner_self_eq_ofReal e₁, vecInner_self_eq_ofReal e₂, he₁, he₂, he12, he21,
        Complex.ofReal_one, mul_zero, mul_one, Complex.star_def,
        Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    have hdiff_eq : (MState.pure ψ).m - (MState.pure φ).m =
        (s • (rankOneHerm v₁ - rankOneHerm v₂)).mat := by
      rw [HermitianMat.mat_smul, HermitianMat.mat_sub, rankOneHerm_mat, rankOneHerm_mat]
      ext x y
      change ψ.vec x * star (ψ.vec y) - φ.vec x * star (φ.vec y) =
        ((s : ℝ) : ℂ) * (v₁ x * star (v₁ y) - v₂ x * star (v₂ y))
      simp only [hφ_gs, v₁, v₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
        starRingEnd_self_apply]
      have h1s : (1 + s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + s : ℝ) ≠ 0)
      have hgg : γ * (starRingEnd ℂ) γ = ((1 - s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact_mod_cast (by linarith [hs_sq] : ‖γ‖ ^ 2 = 1 - s ^ 2)
      have hc' : c * (starRingEnd ℂ) c = ((2 * (1 + s))⁻¹ : ℂ) := hc_sq
      have hfac : (s : ℂ) * ((c * (starRingEnd ℂ) c) *
          (((1 + (s : ℂ)) * e₁ x - (starRingEnd ℂ) γ * e₂ x) * ((1 + (s : ℂ)) * (starRingEnd ℂ) (e₁ y) - γ * (starRingEnd ℂ) (e₂ y)) -
           (γ * e₁ x + (1 + (s : ℂ)) * e₂ x) * ((starRingEnd ℂ) γ * (starRingEnd ℂ) (e₁ y) + (1 + (s : ℂ)) * (starRingEnd ℂ) (e₂ y)))) =
          e₁ x * (starRingEnd ℂ) (e₁ y) -
            (γ * e₁ x + (s : ℂ) * e₂ x) * ((starRingEnd ℂ) γ * (starRingEnd ℂ) (e₁ y) + (s : ℂ) * (starRingEnd ℂ) (e₂ y)) := by
        rw [hc']
        have h2s_ne : (2 * (1 + (s : ℂ))) ≠ 0 := mul_ne_zero two_ne_zero h1s
        push_cast at hgg ⊢
        field_simp [h2s_ne]
        linear_combination ((2 + (s : ℂ)) * e₁ x * (starRingEnd ℂ) (e₁ y) +
          (s : ℂ) * e₂ x * (starRingEnd ℂ) (e₂ y)) * hgg
      dsimp only [e₁] at hfac ⊢
      push_cast at hfac ⊢
      linear_combination -hfac
    rw [hdiff_eq, traceNorm_rank2_orthog hv₁ hv₂ hv12 hs_pos.le]

/-- `N`-copy tensor power of a ket `|ψ⟩^{⊗ N} : Ket (Fin N → d)`. -/
def ketTensorPow {d : Type} [Fintype d] [DecidableEq d] (ψ : Ket d) (N : ℕ) : Ket (Fin N → d) :=
  ⟨fun x => ∏ i : Fin N, ψ.vec (x i), by
    simp_rw [norm_prod, ← Finset.prod_pow]
    have hprod : ∑ x : Fin N → d, ∏ i : Fin N, ‖ψ.vec (x i)‖ ^ 2 =
        ∏ _i : Fin N, ∑ y : d, ‖ψ.vec y‖ ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin N) (y : d) => ‖ψ.vec y‖ ^ 2)).symm
    rw [hprod]
    have hψ : ∑ y : d, ‖ψ.vec y‖ ^ 2 = 1 := vecNormSq_ket ψ
    simp [hψ]⟩

lemma pure_ketTensorPow_eq {d : Type} [Fintype d] [DecidableEq d] (ψ : Ket d) (N : ℕ) :
    MState.pure (ketTensorPow ψ N) = (MState.pure ψ) ⊗ᴹ^ N := by
  ext x y
  change (∏ i : Fin N, ψ.vec (x i)) * star (∏ i : Fin N, ψ.vec (y i)) =
    ∏ i : Fin N, (ψ.vec (x i) * star (ψ.vec (y i)))
  rw [star_prod, Finset.prod_mul_distrib]

/-- Exact `N`-copy pure-state trace distance `‖|ψ⟩⟨ψ|^{⊗ N} - |φ⟩⟨φ|^{⊗ N}‖_1 = 2 √(1 - |⟨ψ|φ⟩|^{2N})`. -/
theorem pure_tensor_sub_traceNorm {d : Type} [Fintype d] [DecidableEq d] (ψ φ : Ket d) (N : ℕ) :
    (((MState.pure ψ) ⊗ᴹ^ N).m - ((MState.pure φ) ⊗ᴹ^ N).m).traceNorm =
      2 * Real.sqrt (1 - ‖vecInner ψ.vec φ.vec‖ ^ (2 * N)) := by
  rw [← pure_ketTensorPow_eq, ← pure_ketTensorPow_eq, pure_state_sub_traceNorm]
  have hin : vecInner (ketTensorPow ψ N).vec (ketTensorPow φ N).vec = (vecInner ψ.vec φ.vec) ^ N := by
    unfold vecInner ketTensorPow
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    have hprod := (Fintype.prod_sum (fun (_ : Fin N) (y : d) => star (ψ.vec y) * φ.vec y)).symm
    simpa [Fintype.piFinset_univ] using hprod
  rw [hin, norm_pow, ← pow_mul, mul_comm N 2]

/-- **Unrestricted-Batch Pure-State Copy Lower Bound (`app_extensions.tex:427-430`):**
    For any two pure states `ψ, φ : Ket d` with real overlap `⟨ψ|φ⟩ = 1 - 2 a^2` (`0 ≤ a ≤ 1 / L`,
    `2 a^2 ≤ 1`, `0 < L`), ANY `AdaptiveBatchProtocol d Out B` (with unrestricted batch size `B`)
    using at most `N` copies on every transcript, and ANY event `E : Out → Prop`:
    1. `|Pr_{P, ψ}[E] - Pr_{P, φ}[E]| ≤ √(1 - (1 - 2 a^2)^{2N}) ≤ 2 a √N`.
    2. If `Pr_{P, ψ}[E] ≥ 2/3` and `Pr_{P, φ}[E] ≤ 1/3`, then `L^2 / 36 ≤ N`. -/
theorem copy_overlap_lb {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [DecidableEq Out]
    {B N : ℕ} (P : AdaptiveBatchProtocol d Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N)
    (ψ φ : Ket d) {a : ℝ} (ha0 : 0 ≤ a) (h2a2 : 2 * a ^ 2 ≤ 1)
    (hoverlap : vecInner ψ.vec φ.vec = ((1 - 2 * a ^ 2 : ℝ) : ℂ))
    (E : Out → Prop) [DecidablePred E] :
    (|probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E -
      probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E| ≤
        Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N)) ∧
     Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N)) ≤ 2 * a * Real.sqrt (N : ℝ)) ∧
    (∀ L : ℝ, 0 < L → a ≤ 1 / L →
     2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E →
     probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E ≤ 1 / 3 →
     L ^ 2 / 36 ≤ (N : ℝ)) := by
  -- Step 1: Express `probEvent (protocolLaw P ρ) E` on transcripts via `transcriptEffect`.
  have hpe_eq : ∀ ρ : MState d,
      probEvent (AdaptiveBatchProtocol.protocolLaw P ρ) E =
        ∑ τ ∈ Finset.univ.filter (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)),
          (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ) τ : ℝ) := by
    intro ρ
    unfold probEvent AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    simp only [probMap_apply]
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun τ : AdaptiveBatchProtocol.Transcript P =>
        E (AdaptiveBatchProtocol.transcriptOut τ)))
      (t := Finset.univ.filter E)
      (g := AdaptiveBatchProtocol.transcriptOut)
      (fun τ hτ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; exact hτ)
      (fun τ => (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ) τ : ℝ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyE : E y := (Finset.mem_filter.mp hy).2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hEq⟩ => hEq, fun hEq => ⟨by rwa [hEq], hEq⟩⟩
  let S := Finset.univ.filter (fun τ : AdaptiveBatchProtocol.Transcript P =>
    E (AdaptiveBatchProtocol.transcriptOut τ))
  let pψ := AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))
  let pφ := AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure φ))
  have hdiff_le : 2 * |probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E -
      probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E| ≤
      (((MState.pure ψ) ⊗ᴹ^ N).m - ((MState.pure φ) ⊗ᴹ^ N).m).traceNorm := by
    rw [hpe_eq (MState.pure ψ), hpe_eq (MState.pure φ)]
    have hcomp : (∑ τ ∈ S, ((pψ τ : ℝ) - (pφ τ : ℝ))) +
        (∑ τ ∈ Sᶜ, ((pψ τ : ℝ) - (pφ τ : ℝ))) = 0 := by
      rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, pψ.normalized, pφ.normalized, sub_self]
    have hcompl_eq : |∑ τ ∈ Sᶜ, ((pψ τ : ℝ) - (pφ τ : ℝ))| = |∑ τ ∈ S, ((pψ τ : ℝ) - (pφ τ : ℝ))| := by
      have : (∑ τ ∈ Sᶜ, ((pψ τ : ℝ) - (pφ τ : ℝ))) = -(∑ τ ∈ S, ((pψ τ : ℝ) - (pφ τ : ℝ))) := by linarith
      rw [this, abs_neg]
    have htv_sum : 2 * |(∑ τ ∈ S, (pψ τ : ℝ)) - (∑ τ ∈ S, (pφ τ : ℝ))| ≤
        ∑ τ : AdaptiveBatchProtocol.Transcript P, |(pψ τ : ℝ) - (pφ τ : ℝ)| := by
      rw [← Finset.sum_sub_distrib]
      calc 2 * |∑ τ ∈ S, ((pψ τ : ℝ) - (pφ τ : ℝ))|
          = |∑ τ ∈ S, ((pψ τ : ℝ) - (pφ τ : ℝ))| + |∑ τ ∈ Sᶜ, ((pψ τ : ℝ) - (pφ τ : ℝ))| := by
            rw [hcompl_eq]; ring
        _ ≤ (∑ τ ∈ S, |(pψ τ : ℝ) - (pφ τ : ℝ)|) + (∑ τ ∈ Sᶜ, |(pψ τ : ℝ) - (pφ τ : ℝ)|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ τ : AdaptiveBatchProtocol.Transcript P, |(pψ τ : ℝ) - (pφ τ : ℝ)| :=
            Finset.sum_add_sum_compl S _
    have hpovm : ∑ τ : AdaptiveBatchProtocol.Transcript P, |(pψ τ : ℝ) - (pφ τ : ℝ)| ≤
        (((MState.pure ψ) ⊗ᴹ^ N).m - ((MState.pure φ) ⊗ᴹ^ N).m).traceNorm := by
      have hterm : ∀ τ : AdaptiveBatchProtocol.Transcript P,
          (pψ τ : ℝ) - (pφ τ : ℝ) =
            ⟪((MState.pure ψ) ⊗ᴹ^ N).M - ((MState.pure φ) ⊗ᴹ^ N).M,
              transcriptEffect P N hle τ⟫ := by
        intro τ
        rw [inner_sub_left, ← transcriptEffect_prob_iid P N hle (MState.pure ψ) τ,
          ← transcriptEffect_prob_iid P N hle (MState.pure φ) τ]
      simp_rw [hterm]
      simpa only [HermitianMat.mat_sub, MState.mat_M] using
        povm_sum_abs_inner_le_traceNorm (((MState.pure ψ) ⊗ᴹ^ N).M - ((MState.pure φ) ⊗ᴹ^ N).M)
          (transcriptEffect P N hle) (transcriptEffect_nonneg P N hle) (transcriptEffect_sum_eq_one P N hle)
    exact htv_sum.trans hpovm
  -- Step 2: Evaluate exact `N`-copy trace norm and bound via Bernoulli's inequality.
  have hnorm_ov : ‖vecInner ψ.vec φ.vec‖ = 1 - 2 * a ^ 2 := by
    rw [hoverlap, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have htv_le : |probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E -
      probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E| ≤
      Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N)) := by
    rw [pure_tensor_sub_traceNorm, hnorm_ov] at hdiff_le
    linarith
  have hbern : Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N)) ≤ 2 * a * Real.sqrt (N : ℝ) := by
    have hpow : 1 - ((2 * N : ℕ) : ℝ) * (2 * a ^ 2) ≤ (1 - 2 * a ^ 2) ^ (2 * N) := by
      have hbern_nat : ∀ m : ℕ, 1 - (m : ℝ) * (2 * a ^ 2) ≤ (1 - 2 * a ^ 2) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ (1 - 2 * a ^ 2) m]
            have h1 : 0 ≤ 1 - 2 * a ^ 2 := by linarith
            have h2 : (1 - (m : ℝ) * (2 * a ^ 2)) * (1 - 2 * a ^ 2) ≤
                (1 - 2 * a ^ 2) ^ m * (1 - 2 * a ^ 2) :=
              mul_le_mul_of_nonneg_right ih h1
            have h3 : 0 ≤ (m : ℝ) * (2 * a ^ 2) ^ 2 := by positivity
            have hexp : (1 - (m : ℝ) * (2 * a ^ 2)) * (1 - 2 * a ^ 2) =
                1 - ((m : ℝ) + 1) * (2 * a ^ 2) + (m : ℝ) * (2 * a ^ 2) ^ 2 := by ring
            push_cast
            linarith
      exact hbern_nat (2 * N)
    have hinside : 1 - (1 - 2 * a ^ 2) ^ (2 * N) ≤ (2 * a * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      push_cast at hpow
      linarith
    calc Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N))
        ≤ Real.sqrt ((2 * a * Real.sqrt (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinside
      _ = 2 * a * Real.sqrt (N : ℝ) := Real.sqrt_sq (by positivity)
  refine ⟨⟨htv_le, hbern⟩, ?_⟩
  intro L hL haL hge hle'
  have hgap : (1 / 3 : ℝ) ≤ 2 * a * Real.sqrt (N : ℝ) := by
    have habs : (1 / 3 : ℝ) ≤ |probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E -
        probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E| := by
      have : (1 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure ψ)) E -
          probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure φ)) E := by linarith
      exact this.trans (le_abs_self _)
    linarith [htv_le, hbern]
  have h1 : (1 / 3 : ℝ) ≤ (2 / L) * Real.sqrt (N : ℝ) := by
    have : 2 * a * Real.sqrt (N : ℝ) ≤ (2 / L) * Real.sqrt (N : ℝ) := by
      have hsq_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have : 2 * a ≤ 2 / L := by linarith [show 2 * (1 / L) = 2 / L by ring]
      nlinarith
    linarith
  have h2 : L / 6 ≤ Real.sqrt (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hL.le
    have hcancel : L * ((2 / L) * Real.sqrt (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
      field_simp [hL.ne']
    linarith
  have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ L / 6) h2
  rw [Real.mul_self_sqrt (Nat.cast_nonneg N)] at hsq
  linarith

/-- **Concrete End-to-End Copy Lower Bound on the Fermionic Variance Family (`app_extensions.tex:427-430`):**
    On `fermionic_variance_family` (`n ≥ 4`, `0 < ε < 2 d`, `0 < d ≤ lamH`, `1 ≤ k`, `k + 1 ≤ r`, `k ≤ b^2`),
    any `AdaptiveBatchProtocol` (with unrestricted batch size `B`) using `≤ N` trial copies that
    estimates every active double derivative `⟨[H, F_j - F_j†]⟩_{ψ_s}` within `ε` with probability
    `≥ 2/3` on every `s : QubitVec k` requires `N ≥ (lamH / ε)^2 / 36`. -/
theorem variance_promise_copy_lb (n : ℕ) (hn : 4 ≤ n)
    {lamH d ε : ℝ} (hlam : 0 < lamH) (hd : 0 < d) (hd_le : d ≤ lamH)
    (hε : 0 < ε) (hε_lt : ε < 2 * d)
    {k : ℕ} (hk_pos : 0 < k) (hk_r : k + 1 ≤ Fintype.card (DoubleIdx n))
    (hk_b : (k : ℝ) ≤ (max 1 (d / ε)) ^ 2) :
    let hn0 : 0 < n := by omega
    let H : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    ∃ idxOf : Fin (k + 1) ↪ DoubleIdx n,
      let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n hn k idxOf θ b hb hk_b s
      let commOp : Fin k → HermitianMat (QubitVec n) ℂ := fun j =>
        let F_j := doubleExcOp n hn0 (idxOf j.castSucc)
        let G_j := F_j - F_jᴴ
        ⟨H.mat * G_j - G_j * H.mat, by
          dsimp only [G_j]
          change (H.mat * (F_j - F_jᴴ) - (F_j - F_jᴴ) * H.mat)ᴴ = _
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H.H.eq,
            Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
          abel⟩
      (∀ s, vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      (∀ s j, (MState.pure (ψ s)).exp_val (commOp j) = 2 * d * qSign (s j) / b) ∧
      ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (est : Out → Fin k → ℝ)
        {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
        (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
        (∀ s : QubitVec k,
          2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
            (fun out => ∀ j : Fin k, |est out j - (MState.pure (ψ s)).exp_val (commOp j)| ≤ ε)) →
        (lamH / ε) ^ 2 / 36 ≤ (N : ℝ) := by
  intro hn0 H b hb θ
  rcases fermionic_variance_family n hn hlam hd hd_le hε hε_lt k hk_r hk_b with
    ⟨_, idxOf, _hvac, hvar, ⟨hgap, hderiv⟩, ha_pos, _ha1, haL, h2a2, _hdiff, hov⟩
  refine ⟨idxOf, hvar, fun s j => (hderiv s j).1, ?_⟩
  intro Out _ _ est B N P hle hacc
  let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n hn k idxOf θ b hb hk_b s
  let commOp : Fin k → HermitianMat (QubitVec n) ℂ := fun j =>
    let F_j := doubleExcOp n hn0 (idxOf j.castSucc)
    let G_j := F_j - F_jᴴ
    ⟨H.mat * G_j - G_j * H.mat, by
      dsimp only [G_j]
      change (H.mat * (F_j - F_jᴴ) - (F_j - F_jᴴ) * H.mat)ᴴ = _
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H.H.eq,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
      abel⟩
  let s₀ : QubitVec k := 0
  let j₀ : Fin k := ⟨0, hk_pos⟩
  let s₁ : QubitVec k := flipBit s₀ j₀
  let E : Out → Prop := fun out => 0 < est out j₀
  have hE_s0 : 2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s₀))) E := by
    refine (hacc s₀).trans (probEvent_mono _ fun out hg => ?_)
    have hj := hg j₀
    rw [(hderiv s₀ j₀).1] at hj
    have hq0 : qSign (s₀ j₀) = 1 := by simp [s₀, qSign]
    rw [hq0, mul_one] at hj
    have habs := (abs_le.mp hj).1
    dsimp only [E]
    linarith [hgap]
  have hE_s1 : probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s₁))) E ≤ 1 / 3 := by
    have hdisj : ∀ out : Out,
        (∀ j : Fin k, |est out j - (MState.pure (ψ s₁)).exp_val (commOp j)| ≤ ε) → ¬ E out := by
      intro out hg hpos
      have hj := hg j₀
      rw [(hderiv s₁ j₀).1] at hj
      have hq1 : qSign (s₁ j₀) = -1 := by simp [s₁, s₀, flipBit, qSign]
      rw [hq1] at hj
      have habs := (abs_le.mp hj).2
      dsimp only [E] at hpos
      have : 2 * d * (-1) / b = -(2 * d / b) := by ring
      linarith [hgap]
    have hle_not : probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s₁)))
        (fun out => ∀ j : Fin k, |est out j - (MState.pure (ψ s₁)).exp_val (commOp j)| ≤ ε) ≤
        probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s₁))) (fun out => ¬ E out) :=
      probEvent_mono _ hdisj
    have hcomp := probEvent_compl (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s₁))) E
    linarith [hacc s₁, hle_not, hcomp]
  exact (copy_overlap_lb P hle (ψ s₀) (ψ s₁) ha_pos.le h2a2 (hov s₀ j₀) E).2
    (lamH / ε) (div_pos hlam hε) haL hE_s0 hE_s1

/-- **Concrete End-to-End Coherent Query Lower Bound on the Fermionic Variance Family (`app_extensions.tex:435-464`):**
    On `fermionic_variance_family`, the exact reflection oracle `𝒰 = advOracleU (basisKet 0) ψ`
    prepares every `|ψ_s⟩` from vacuum `|0^n⟩`, and ANY `Q`-query coherent algorithm using `𝒰`
    (or its inverses/controls) whose readout contractions `B_j` achieve `⟨Z_j ⊗ B_j⟩ ≥ 1/3`
    for all `j : Fin k` requires `Q ≥ ((1 - √(8/9)) / (4 √2)) * (lamH / ε) * √k`. -/
theorem variance_promise_query_lb (n : ℕ) (hn : 4 ≤ n)
    {lamH d ε : ℝ} (hlam : 0 < lamH) (hd : 0 < d) (hd_le : d ≤ lamH)
    (hε : 0 < ε) (hε_lt : ε < 2 * d)
    (k : ℕ) (hk_r : k + 1 ≤ Fintype.card (DoubleIdx n))
    (hk_b : (k : ℝ) ≤ (max 1 (d / ε)) ^ 2) :
    let hn0 : 0 < n := by omega
    let H : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    ∃ idxOf : Fin (k + 1) ↪ DoubleIdx n,
      let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n hn k idxOf θ b hb hk_b s
      let 𝒰 := advOracleU (basisKet (0 : QubitVec n)) ψ
      (∀ s, vecNorm ((H.mat - ((MState.pure (ψ s)).exp_val H : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      (𝒰 ∈ Matrix.unitaryGroup (QubitVec k × QubitVec n) ℂ ∧
        ∀ s, 𝒰 *ᵥ (ketTensor (basisKet s) (basisKet 0)).vec = (ketTensor (basisKet s) (ψ s)).vec) ∧
      ∀ {w : Type} [Fintype w] [DecidableEq w] (Q : ℕ) (φ₀ : Ket (QubitVec n × w))
        (ctrl : Fin Q → w → Bool)
        (Vloc : Fin (Q + 1) → Matrix (QubitVec n × w) (QubitVec n × w) ℂ)
        (hV_u : ∀ t, Vloc t ∈ Matrix.unitaryGroup _ ℂ)
        (B : Fin k → HermitianMat (QubitVec n × w) ℂ),
        (∀ j, ‖(B j).mat‖ ≤ 1) →
        let O : Fin Q → Matrix (QubitVec k × (QubitVec n × w)) (QubitVec k × (QubitVec n × w)) ℂ :=
          fun t => advControlledOracle (basisKet (0 : QubitVec n)) ψ (ctrl t)
        ∃ hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ,
          let Ψ_final := unitaryMulKet (advCircuitUnitary Q O Vloc)
            (advCircuitUnitary_mem Q O Vloc hO_u hV_u) (ketTensor (advPlusKet k) φ₀)
          (∀ j : Fin k, (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val
            ((pauliHerm (singleQubitPauli j .Z)).kronecker (B j))) →
          ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * (lamH / ε) * Real.sqrt (k : ℝ) ≤ (Q : ℝ) := by
  intro hn0 H b hb θ
  rcases fermionic_variance_family n hn hlam hd hd_le hε hε_lt k hk_r hk_b with
    ⟨_, idxOf, hvac, hvar, _, ha_pos, _, haL, _, hdiff, _⟩
  refine ⟨idxOf, hvar, ?_⟩
  let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n hn k idxOf θ b hb hk_b s
  let D : Fin k → (QubitVec n → ℂ) := fun j => doubleKetVec n hn0 (idxOf j.castSucc)
  have hact := doubleExcOp_actions n hn
  have hadv := adversary_reflection_commutator_lb (basisKet (0 : QubitVec n)) ψ D ha_pos
    hvac (fun j => hact.1 _)
    (fun i j hij => hact.2.1 _ _ (fun h => hij (Fin.castSucc_injective k (idxOf.injective h))))
    hdiff
  refine ⟨⟨hadv.1.2.2.1, hadv.1.2.2.2⟩, ?_⟩
  intro w _ _ Q φ₀ ctrl Vloc hV_u B hB_norm O
  have hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ := fun t => (hadv.2.2.1 (ctrl t)).1
  have hO_c : ∀ t, ‖(advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × w) (QubitVec n × w) ℂ)) * O t -
      O t * (advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × w) (QubitVec n × w) ℂ))‖ ≤
      4 * (Real.sin θ / b) * Real.sqrt (2 * (k : ℝ)) :=
    fun t => (hadv.2.2.1 (ctrl t)).2
  refine ⟨hO_u, fun hsucc => ?_⟩
  exact (hadv.2.2.2 Q φ₀ O hO_u hO_c Vloc hV_u B hB_norm hsucc).2 (lamH / ε) (div_pos hlam hε) haL

end VariancePromiseLowerBounds

end WUP.ADAPTGradients

