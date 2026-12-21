import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import QuantumInfo.States.Pure.Qubit
import QuantumInfo.States.Mixed.MState
import QuantumInfo.Measurements.POVM

/-!
# WUP Quantum & Operator Foundations (`WUP.Foundations.Quantum`)

Shared canonical quantum-mechanical and operator-theoretic layer for the Lean 4
formalization of *What Uncertainty Protects*:

1. Multi-qubit basis `QubitVec n`, Pauli strings (`Pauli1`, `PauliString n`,
   `pauli1Mat`, `pauliMat`, `pauliHerm`), binary symplectic form `pauliSymplectic`,
   and commutation matrix `pauliCommMatrix` (with proved even rank `2d ≤ min(2n, M)`).
2. Pauli algebraic & uncertainty theorems (`pauliMat_hermitian`, `pauliMat_sq_one`,
   `pauliMat_trace`, `pauliMat_comm_or_anticomm`, `pauli_anticomm_uncertainty`
   for `eq:sign-anticomm`, and `bell_pauli_tensor_comm`).
3. Concrete Jordan-Wigner Majorana operators `majoranaMat n k` and fermionic
   annihilation/creation operators `fermiAnn n j` with proved canonical
   anticommutation relations (CARs).
4. Unitary time evolution `unitaryEvol H t`, Heisenberg evolution `heis H t A`,
   unitarity, group law, Heisenberg derivative `heis_deriv`, and Duhamel bounds
   `duhamel_unitary_bound` and `duhamel_heis_bound`.
5. Block encodings `zeroBlock U` and `IsBlockEncoding U A α η` (Definition H.4,
   `def:block-encoding`) with norm, scaling, adjoint, and product composition lemmas.
6. Quantum tests `QuantumTest d`, moment operators `R` and `D`, mean/variance,
   loss operator `lossOp` (`eq:loss-operator`), uncertainty floor `minVariance`,
   and proved `test_D_ge_R_sq`, `loss_bias_variance`, and `minVariance_eq_inf_lambdaMin`.
-/

noncomputable section

namespace WUP.Foundations

open BigOperators Matrix
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## 1. Multi-qubit Pauli strings and binary commutation matrix -/

/-- Computational basis index type of `n` qubits (`|QubitVec n| = 2^n`). -/
abbrev QubitVec (n : ℕ) : Type := Fin n → Qubit

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
inductive Pauli1 : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := by intro p; cases p <;> simp

/-- An `n`-qubit Pauli string (without phase). -/
abbrev PauliString (n : ℕ) : Type := Fin n → Pauli1

/-- Standard `2 × 2` complex matrix for each single-qubit Pauli label, matching `Qubit.X/Y/Z`. -/
def pauli1Mat : Pauli1 → Matrix Qubit Qubit ℂ
  | .I => 1
  | .X => (Qubit.X : Matrix Qubit Qubit ℂ)
  | .Y => (Qubit.Y : Matrix Qubit Qubit ℂ)
  | .Z => (Qubit.Z : Matrix Qubit Qubit ℂ)

/-- Binary `X`-bit of a single-qubit Pauli label (`1` for `X, Y`; `0` for `I, Z`). -/
def pauli1X : Pauli1 → ZMod 2
  | .I => 0
  | .X => 1
  | .Y => 1
  | .Z => 0

/-- Binary `Z`-bit of a single-qubit Pauli label (`1` for `Y, Z`; `0` for `I, X`). -/
def pauli1Z : Pauli1 → ZMod 2
  | .I => 0
  | .X => 0
  | .Y => 1
  | .Z => 1

/-- Single-qubit binary symplectic anticommutation bit (`1` iff `p` and `q` anticommute). -/
def pauli1Symplectic (p q : Pauli1) : ZMod 2 :=
  pauli1X p * pauli1Z q + pauli1Z p * pauli1X q

lemma pauli1Mat_hermitian (p : Pauli1) : (pauli1Mat p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Mat, Qubit.X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Mat, Qubit.Y]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Mat, Qubit.Z]

@[simp]
lemma pauli1Mat_sq_one (p : Pauli1) : pauli1Mat p * pauli1Mat p = 1 := by
  cases p
  · simp [pauli1Mat]
  · exact congrArg Subtype.val Qubit.X_sq
  · exact congrArg Subtype.val Qubit.Y_sq
  · exact congrArg Subtype.val Qubit.Z_sq

lemma pauli1Mat_trace (p : Pauli1) :
    (pauli1Mat p).trace = if p = .I then 2 else 0 := by
  cases p <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Fin.sum_univ_two]

lemma pauli1Mat_comm_or_anticomm (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q =
      ((-1 : ℂ) ^ (pauli1Symplectic p q).val) • (pauli1Mat q * pauli1Mat p) := by
  have hXY : (Qubit.X : Matrix Qubit Qubit ℂ) * Qubit.Y = -(Qubit.Y * Qubit.X) := by
    have h : (Qubit.X : Matrix Qubit Qubit ℂ) * Qubit.Y = (-Qubit.Y.val) * Qubit.X :=
      congrArg Subtype.val Qubit.X_Y_anticomm
    simpa only [Matrix.neg_mul] using h
  have hZY : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.Y = -(Qubit.Y * Qubit.Z) := by
    have h : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.Y = (-Qubit.Y.val) * Qubit.Z :=
      congrArg Subtype.val Qubit.Y_Z_anticomm
    simpa only [Matrix.neg_mul] using h
  have hZX : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.X = -(Qubit.X * Qubit.Z) := by
    have h : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.X = (-Qubit.X.val) * Qubit.Z :=
      congrArg Subtype.val Qubit.Z_X_anticomm
    simpa only [Matrix.neg_mul] using h
  have hYX : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.X = -(Qubit.X * Qubit.Y) := by
    rw [hXY, neg_neg]
  have hYZ : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.Z = -(Qubit.Z * Qubit.Y) := by
    rw [hZY, neg_neg]
  have hXZ : (Qubit.X : Matrix Qubit Qubit ℂ) * Qubit.Z = -(Qubit.Z * Qubit.X) := by
    rw [hZX, neg_neg]
  have h2z : (1 + 1 : ZMod 2) = 0 := by decide
  cases p <;> cases q
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hXY]; simp [ZMod.val_one]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hXZ]; simp [ZMod.val_one]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hYX]; simp [ZMod.val_one]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z, h2z]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hYZ]; simp [ZMod.val_one]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hZX]; simp [ZMod.val_one]
  · simp only [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]; rw [hZY]; simp [ZMod.val_one]
  · simp [pauli1Mat, pauli1Symplectic, pauli1X, pauli1Z]

/-- Concrete `2^n × 2^n` matrix of an `n`-qubit Pauli string over `QubitVec n`. -/
def pauliMat {n : ℕ} (P : PauliString n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, pauli1Mat (P i) (x i) (y i)

@[simp]
lemma pauliMat_apply {n : ℕ} (P : PauliString n) (x y : QubitVec n) :
    pauliMat P x y = ∏ i : Fin n, pauli1Mat (P i) (x i) (y i) := rfl

lemma pauliMat_mul_apply {n : ℕ} (P Q : PauliString n) (x z : QubitVec n) :
    (pauliMat P * pauliMat Q) x z =
      ∏ i : Fin n, (pauli1Mat (P i) * pauli1Mat (Q i)) (x i) (z i) := by
  simp only [Matrix.mul_apply, pauliMat_apply]
  have hprod :
      (∏ i : Fin n, ∑ y : Qubit, pauli1Mat (P i) (x i) y * pauli1Mat (Q i) y (z i)) =
        ∑ y : QubitVec n, ∏ i : Fin n, pauli1Mat (P i) (x i) (y i) * pauli1Mat (Q i) (y i) (z i) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin n) (y : Qubit) =>
        pauli1Mat (P i) (x i) y * pauli1Mat (Q i) y (z i)))
  rw [hprod]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Every multi-qubit Pauli string matrix is Hermitian. -/
theorem pauliMat_hermitian {n : ℕ} (P : PauliString n) : (pauliMat P).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, pauliMat_apply, pauliMat_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := congrFun₂ (pauli1Mat_hermitian (P i)) (x i) (y i)
  simpa [Matrix.conjTranspose_apply] using hi

/-- Every multi-qubit Pauli string bundled as a `HermitianMat`. -/
def pauliHerm {n : ℕ} (P : PauliString n) : HermitianMat (QubitVec n) ℂ :=
  ⟨pauliMat P, pauliMat_hermitian P⟩

@[simp]
lemma pauliHerm_mat {n : ℕ} (P : PauliString n) : (pauliHerm P).mat = pauliMat P := rfl

/-- Every multi-qubit Pauli string squares to the identity matrix. -/
@[simp]
theorem pauliMat_sq_one {n : ℕ} (P : PauliString n) :
    pauliMat P * pauliMat P = 1 := by
  ext x z
  rw [pauliMat_mul_apply]
  simp only [pauli1Mat_sq_one, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
    have hex : ∃ i : Fin n, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun hc => (hi hc).elim)

/-- Every multi-qubit Pauli string is unitary. -/
theorem pauliMat_unitary {n : ℕ} (P : PauliString n) :
    pauliMat P ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliMat P * (pauliMat P)ᴴ = 1
  have hH : (pauliMat P)ᴴ = pauliMat P := pauliMat_hermitian P
  rw [hH, pauliMat_sq_one]

/-- Trace of an `n`-qubit Pauli string: `2^n` for `I^{⊗ n}` and `0` otherwise. -/
theorem pauliMat_trace {n : ℕ} (P : PauliString n) :
    (pauliMat P).trace = if P = fun _ => .I then (2 ^ n : ℂ) else 0 := by
  have htr : (pauliMat P).trace = ∏ i : Fin n, (pauli1Mat (P i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, pauliMat_apply]
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin n) (x : Qubit) => pauli1Mat (P i) x x)).symm
  rw [htr]
  by_cases hI : P = fun _ => .I
  · subst hI
    simp [pauli1Mat_trace]
  · rw [ite_eq_right_iff.mpr fun hc => (hI hc).elim]
    have hex : ∃ i : Fin n, P i ≠ .I := by
      by_contra hall
      push Not at hall
      exact hI (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [pauli1Mat_trace, ite_eq_right_iff.mpr fun hc => (hi hc).elim]

/-- Binary symplectic inner product of two `n`-qubit Pauli strings over `ZMod 2`. -/
def pauliSymplectic {n : ℕ} (P Q : PauliString n) : ZMod 2 :=
  ∑ i : Fin n, pauli1Symplectic (P i) (Q i)

lemma pauliSymplectic_self {n : ℕ} (P : PauliString n) : pauliSymplectic P P = 0 := by
  unfold pauliSymplectic pauli1Symplectic
  refine Finset.sum_eq_zero fun i _ => ?_
  cases P i <;> decide

lemma pauliSymplectic_symm {n : ℕ} (P Q : PauliString n) :
    pauliSymplectic P Q = pauliSymplectic Q P := by
  unfold pauliSymplectic pauli1Symplectic
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, (-1 : ℂ) ^ (f i).val = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  have h2z : (1 + 1 : ZMod 2) = 0 := by decide
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    rcases zmod2_eq_zero_or_one (f a) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (∑ i ∈ s, f i) with hy | hy <;>
      rw [hx, hy] <;> simp [ZMod.val_one, h2z]

/-- Two Pauli strings either commute (`pauliSymplectic P Q = 0`) or anticommute
    (`pauliSymplectic P Q = 1`). -/
theorem pauliMat_comm_or_anticomm {n : ℕ} (P Q : PauliString n) :
    pauliMat P * pauliMat Q =
      ((-1 : ℂ) ^ (pauliSymplectic P Q).val) • (pauliMat Q * pauliMat P) := by
  ext x z
  rw [pauliMat_mul_apply, Matrix.smul_apply, pauliMat_mul_apply]
  have hsite : ∀ i : Fin n,
      (pauli1Mat (P i) * pauli1Mat (Q i)) (x i) (z i) =
        ((-1 : ℂ) ^ (pauli1Symplectic (P i) (Q i)).val) *
          (pauli1Mat (Q i) * pauli1Mat (P i)) (x i) (z i) := by
    intro i
    have hi := congrFun₂ (pauli1Mat_comm_or_anticomm (P i) (Q i)) (x i) (z i)
    simpa [Matrix.smul_apply, smul_eq_mul] using hi
  simp_rw [hsite, Finset.prod_mul_distrib, neg_one_pow_zmod2_sum, pauliSymplectic, smul_eq_mul]

lemma pauliMat_comm_of_symplectic_zero {n : ℕ} {P Q : PauliString n}
    (h : pauliSymplectic P Q = 0) :
    pauliMat P * pauliMat Q = pauliMat Q * pauliMat P := by
  rw [pauliMat_comm_or_anticomm, h]
  simp

lemma pauliMat_anticomm_of_symplectic_one {n : ℕ} {P Q : PauliString n}
    (h : pauliSymplectic P Q = 1) :
    pauliMat P * pauliMat Q = -(pauliMat Q * pauliMat P) := by
  rw [pauliMat_comm_or_anticomm, h]
  simp [ZMod.val_one]

/-- Binary commutation matrix `Γ_{ij} = pauliSymplectic (P i) (P j)` over `ZMod 2`. -/
def pauliCommMatrix {n M : ℕ} (P : Fin M → PauliString n) : Matrix (Fin M) (Fin M) (ZMod 2) :=
  Matrix.of fun i j => pauliSymplectic (P i) (P j)

/-- Symplectic encoding of a Pauli string as a `2n`-bit vector over `ZMod 2`. -/
def pauliToSympVec {n : ℕ} (P : PauliString n) : Fin n × Fin 2 → ZMod 2
  | (i, 0) => pauli1X (P i)
  | (i, 1) => pauli1Z (P i)

/-- Standard `2n × 2n` symplectic form matrix `J` on `Fin n × Fin 2` over `ZMod 2`. -/
def sympFormMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (ZMod 2) :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2 ≠ b.2 then 1 else 0

lemma pauliCommMatrix_eq_factor {n M : ℕ} (P : Fin M → PauliString n) :
    let V : Matrix (Fin M) (Fin n × Fin 2) (ZMod 2) := Matrix.of fun i a => pauliToSympVec (P i) a
    pauliCommMatrix P = V * sympFormMatrix n * Vᵀ := by
  intro V
  ext i j
  simp only [pauliCommMatrix, Matrix.of_apply, pauliSymplectic, pauli1Symplectic,
    Matrix.mul_apply, Matrix.transpose_apply, V, sympFormMatrix]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : ∑ x : Fin n × Fin 2,
      pauliToSympVec (P i) x * (if x.1 = k ∧ x.2 ≠ 0 then (1 : ZMod 2) else 0) =
      pauli1Z (P i k) := by
    rw [Fintype.sum_prod_type]
    have hsite : ∀ r : Fin n,
        ∑ b : Fin 2, pauliToSympVec (P i) (r, b) * (if r = k ∧ b ≠ 0 then (1 : ZMod 2) else 0) =
          if r = k then pauli1Z (P i r) else 0 := by
      intro r
      rw [Fin.sum_univ_two]
      by_cases hr : r = k <;> simp [hr, pauliToSympVec]
    simp_rw [hsite]
    simp
  have h1 : ∑ x : Fin n × Fin 2,
      pauliToSympVec (P i) x * (if x.1 = k ∧ x.2 ≠ 1 then (1 : ZMod 2) else 0) =
      pauli1X (P i k) := by
    rw [Fintype.sum_prod_type]
    have hsite : ∀ r : Fin n,
        ∑ b : Fin 2, pauliToSympVec (P i) (r, b) * (if r = k ∧ b ≠ 1 then (1 : ZMod 2) else 0) =
          if r = k then pauli1X (P i r) else 0 := by
      intro r
      rw [Fin.sum_univ_two]
      by_cases hr : r = k <;> simp [hr, pauliToSympVec]
    simp_rw [hsite]
    simp
  simp only [pauliToSympVec] at h0 h1 ⊢
  rw [h0, h1]
  ring

/-- Rank of `pauliCommMatrix P` is bounded by `min (2 * n) M`. -/
theorem pauliCommMatrix_rank_le {n M : ℕ} (P : Fin M → PauliString n) :
    (pauliCommMatrix P).rank ≤ min (2 * n) M := by
  have hM : (pauliCommMatrix P).rank ≤ M := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (pauliCommMatrix P)
  have h2n : (pauliCommMatrix P).rank ≤ 2 * n := by
    let V : Matrix (Fin M) (Fin n × Fin 2) (ZMod 2) := Matrix.of fun i a => pauliToSympVec (P i) a
    have hfac : pauliCommMatrix P = V * sympFormMatrix n * Vᵀ := pauliCommMatrix_eq_factor P
    rw [hfac]
    calc (V * sympFormMatrix n * Vᵀ).rank
        ≤ (V * sympFormMatrix n).rank := Matrix.rank_mul_le_left _ _
      _ ≤ V.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin n × Fin 2) := Matrix.rank_le_card_width V
      _ = 2 * n := by simp [mul_comm]
  exact le_min h2n hM

/-- Every alternating bilinear map `B : V →ₗ[K] Dual K V` on a finite-dimensional space
    has even rank. -/
private theorem even_finrank_range_alternating_aux {K : Type} [Field K] :
    ∀ k : ℕ, ∀ {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : V →ₗ[K] Module.Dual K V),
      (∀ x : V, B x x = 0) → Module.finrank K V = k →
      Even (Module.finrank K (LinearMap.range B)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ _ B halt hdim
    have hskew : ∀ x y : V, B x y = -B y x := by
      intro x y
      have h0 : B (x + y) (x + y) = 0 := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    by_cases hzero : ∀ x y : V, B x y = 0
    · have hB0 : B = 0 := by
        ext x y; exact hzero x y
      rw [hB0, LinearMap.range_zero, finrank_bot]
      exact ⟨0, rfl⟩
    · push Not at hzero
      rcases hzero with ⟨u, v0, huv0⟩
      let v : V := (B u v0)⁻¹ • v0
      have huv : B u v = 1 := by
        simp [v, map_smul, smul_eq_mul, inv_mul_cancel₀ huv0]
      have hvu : B v u = -1 := by
        rw [hskew, huv]
      let φ : V →ₗ[K] K × K := (B u).prod (B v)
      let W : Submodule K V := LinearMap.ker φ
      have hW_mem : ∀ x : V, x ∈ W ↔ B u x = 0 ∧ B v x = 0 := by
        intro x
        simp [W, φ, LinearMap.mem_ker]
      have hφ_surj : LinearMap.range φ = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨a, b⟩ _
        refine ⟨(-b) • u + a • v, ?_⟩
        ext
        · simp [φ, map_add, map_smul, halt u, huv]
        · simp [φ, map_add, map_smul, halt v, hvu]
      have hdim_W : Module.finrank K W + 2 = Module.finrank K V := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_self] at hrn
        linarith
      let B_W : W →ₗ[K] Module.Dual K W :=
        { toFun := fun w => (B w.1).comp W.subtype
          map_add' := fun w₁ w₂ => by ext z; simp
          map_smul' := fun c w => by ext z; simp }
      have hB_W_alt : ∀ w : W, B_W w w = 0 := fun w => halt w.1
      have hker_le : LinearMap.ker B ≤ W := by
        intro x hx
        rw [hW_mem]
        rw [LinearMap.mem_ker] at hx
        constructor
        · rw [hskew, hx]; simp
        · rw [hskew, hx]; simp
      have hker_iff : ∀ w : W, w ∈ LinearMap.ker B_W ↔ w.1 ∈ LinearMap.ker B := by
        intro w
        constructor
        · intro hw
          rw [LinearMap.mem_ker] at hw ⊢
          ext x
          let px : V := x - (B x v) • u + (B x u) • v
          have hpx : px ∈ W := by
            rw [hW_mem]
            constructor
            · simp [px, map_add, map_sub, map_smul, halt u, huv, hskew x u]
            · simp [px, map_add, map_smul, halt v, hvu, hskew x v]
          have hwx : B w.1 px = 0 := by
            have := LinearMap.congr_fun hw ⟨px, hpx⟩
            simpa [B_W] using this
          have hwu : B w.1 u = 0 := by
            rw [hskew, (hW_mem w.1).mp w.2 |>.1, neg_zero]
          have hwv : B w.1 v = 0 := by
            rw [hskew, (hW_mem w.1).mp w.2 |>.2, neg_zero]
          have hdecomp : x = px + (B x v) • u - (B x u) • v := by
            simp only [px]
            abel
          rw [hdecomp]
          simp [map_add, map_sub, map_smul, hwx, hwu, hwv]
        · intro hw
          rw [LinearMap.mem_ker] at hw ⊢
          ext z
          simp [B_W, hw]
      let eKer : LinearMap.ker B_W ≃ₗ[K] LinearMap.ker B :=
        { toFun := fun z => ⟨z.1.1, (hker_iff z.1).mp z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.1, hker_le z.2⟩, (hker_iff ⟨z.1, hker_le z.2⟩).mpr z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hker_eq : Module.finrank K (LinearMap.ker B_W) = Module.finrank K (LinearMap.ker B) :=
        eKer.finrank_eq
      have hrnB := LinearMap.finrank_range_add_finrank_ker B
      have hrnBW := LinearMap.finrank_range_add_finrank_ker B_W
      have hrank_eq : Module.finrank K (LinearMap.range B) =
          Module.finrank K (LinearMap.range B_W) + 2 := by
        omega
      have hW_lt : Module.finrank K W < k := by omega
      have hEvenW := ih (Module.finrank K W) hW_lt B_W hB_W_alt rfl
      rw [hrank_eq]
      rcases hEvenW with ⟨d, hd⟩
      exact ⟨d + 1, by omega⟩

/-- Every symmetric zero-diagonal matrix over `ZMod 2` has even rank. -/
theorem alternating_zmod2_rank_even {M : ℕ} (Γ : Matrix (Fin M) (Fin M) (ZMod 2))
    (hdiag : ∀ i : Fin M, Γ i i = 0) (hsymm : ∀ i j : Fin M, Γ i j = Γ j i) :
    Even Γ.rank := by
  let eDual : (Fin M → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin M → ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun y => y ⬝ᵥ v
          map_add' := fun y₁ y₂ => add_dotProduct y₁ y₂ v
          map_smul' := fun c y => smul_dotProduct c y v }
      map_add' := fun v₁ v₂ => LinearMap.ext fun y => dotProduct_add y v₁ v₂
      map_smul' := fun c v => LinearMap.ext fun y => dotProduct_smul c y v
      invFun := fun f i => f (Pi.single i 1)
      left_inv := fun v => by
        funext i
        simp
      right_inv := fun f => LinearMap.ext fun y => by
        have hy : y = ∑ i : Fin M, y i • Pi.single i (1 : ZMod 2) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hy]
        simp [dotProduct, map_sum, map_smul, smul_eq_mul] }
  let B : (Fin M → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin M → ZMod 2) :=
    eDual.toLinearMap.comp Γ.mulVecLin
  have halt : ∀ x : Fin M → ZMod 2, B x x = 0 := by
    intro x
    change x ⬝ᵥ (Γ *ᵥ x) = 0
    simp only [dotProduct, Matrix.mulVec]
    have hsum :
        ∑ i : Fin M, x i * ∑ j : Fin M, Γ i j * x j =
          ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)), x p.1 * Γ p.1 p.2 * x p.2 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_product']
      rfl
    rw [hsum]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin M × Fin M)) (fun p => p.1 < p.2)
      (fun p => x p.1 * Γ p.1 p.2 * x p.2)
    rw [← hsplit]
    have hrest :
        ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => ¬ p.1 < p.2),
            x p.1 * Γ p.1 p.2 * x p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.2 < p.1),
            x p.1 * Γ p.1 p.2 * x p.2 := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p hp hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
        have heq : p.1 = p.2 := by omega
        rw [heq, hdiag, mul_zero, zero_mul]
    rw [hrest]
    have hbij :
        ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.2 < p.1),
            x p.1 * Γ p.1 p.2 * x p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
            x p.1 * Γ p.1 p.2 * x p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _
        dsimp
        rw [hsymm p.2 p.1]
        ring
    rw [hbij]
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hrange : Module.finrank (ZMod 2) (LinearMap.range B) = Γ.rank := by
    rw [Matrix.rank, show LinearMap.range B =
        Submodule.map eDual.toLinearMap (LinearMap.range Γ.mulVecLin) from
      LinearMap.range_comp _ _]
    exact LinearEquiv.finrank_map_eq eDual (LinearMap.range Γ.mulVecLin)
  rw [← hrange]
  exact even_finrank_range_alternating_aux (Module.finrank (ZMod 2) (Fin M → ZMod 2)) B halt rfl

/-- The `ZMod 2`-rank of `pauliCommMatrix P` is always even. -/
theorem pauliCommMatrix_rank_even {n M : ℕ} (P : Fin M → PauliString n) :
    Even (pauliCommMatrix P).rank :=
  alternating_zmod2_rank_even (pauliCommMatrix P)
    (fun i => pauliSymplectic_self (P i))
    (fun i j => pauliSymplectic_symm (P i) (P j))

/-- Combined rank specification for `pauliCommMatrix P`: rank is `2 * d ≤ min (2 * n) M`. -/
theorem pauliCommMatrix_rank_spec {n M : ℕ} (P : Fin M → PauliString n) :
    ∃ d : ℕ, (pauliCommMatrix P).rank = 2 * d ∧ 2 * d ≤ min (2 * n) M := by
  rcases pauliCommMatrix_rank_even P with ⟨d, hd⟩
  have h2d : (pauliCommMatrix P).rank = 2 * d := by omega
  exact ⟨d, h2d, h2d ▸ pauliCommMatrix_rank_le P⟩

/-! ## 2. Pauli anticommutation uncertainty (`eq:sign-anticomm`) and Bell tensor commutation -/

/-- Square of a real linear combination of pairwise anticommuting Pauli strings is scalar:
    `(∑ c_i P_i)^2 = (∑ c_i^2) I`. -/
theorem pauli_anticomm_sq {n m : ℕ} (P : Fin m → PauliString n)
    (hanti : ∀ i j : Fin m, i ≠ j → pauliSymplectic (P i) (P j) = 1)
    (c : Fin m → ℝ) :
    (∑ i : Fin m, (c i : ℂ) • pauliMat (P i)) * (∑ i : Fin m, (c i : ℂ) • pauliMat (P i)) =
      ((∑ i : Fin m, (c i) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsplit : ∀ i : Fin m,
      ∑ j : Fin m, ((c i : ℂ) * (c j : ℂ)) • (pauliMat (P i) * pauliMat (P j)) =
        ((c i : ℂ) * (c i : ℂ)) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
        ∑ j ∈ Finset.univ.erase i,
          ((c i : ℂ) * (c j : ℂ)) • (pauliMat (P i) * pauliMat (P j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pauliMat_sq_one]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag :
      ∑ i : Fin m, ((c i : ℂ) * (c i : ℂ)) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
        ((∑ i : Fin m, (c i) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring
  have hoff :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          ((c i : ℂ) * (c j : ℂ)) • (pauliMat (P i) * pauliMat (P j)) = 0 := by
    set S := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      ((c i : ℂ) * (c j : ℂ)) • (pauliMat (P i) * pauliMat (P j))
    have hprod :
        S = ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2),
            ((c p.1 : ℂ) * (c p.2 : ℂ)) • (pauliMat (P p.1) * pauliMat (P p.2)) := by
      simp only [S]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx
        simp [Ne.symm hx.1]
      · intro x₁ _ x₂ _ h
        cases x₁; cases x₂; simp_all
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
        simp [Ne.symm hp]
      · intro x _; rfl
    have hneg : S = -S := by
      conv_lhs => rw [hprod]
      conv_rhs => rw [hprod, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Ne.symm hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp [Ne.symm hp], rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp
        rw [pauliMat_anticomm_of_symplectic_one (hanti p.1 p.2 hp), smul_neg, mul_comm (c p.1 : ℂ)]
    have h2 : (2 : ℂ) • S = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hneg]
      simp
    have hne : (2 : ℂ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left hne
  rw [hdiag, hoff, add_zero]

private lemma exp_val_finset_sum {d : Type} [Fintype d] [DecidableEq d]
    {ι : Type*} (s : Finset ι) (f : ι → HermitianMat d ℂ) (ρ : MState d) :
    ρ.exp_val (∑ i ∈ s, f i) = ∑ i ∈ s, ρ.exp_val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ρ.exp_val_add, ih]

open scoped Matrix.Norms.L2Operator in
/-- Anticommutation uncertainty relation (`eq:sign-anticomm`):
    (1) `‖∑ c_i P_i‖^2 = ∑ c_i^2` in L2 operator norm;
    (2) for every `n`-qubit mixed state `ρ`, `∑ ⟨P_i⟩_ρ^2 ≤ 1`. -/
theorem pauli_anticomm_uncertainty {n m : ℕ} (P : Fin m → PauliString n)
    (hanti : ∀ i j : Fin m, i ≠ j → pauliSymplectic (P i) (P j) = 1) :
    (∀ c : Fin m → ℝ,
      ‖∑ i : Fin m, (c i : ℂ) • pauliMat (P i)‖ ^ 2 = ∑ i : Fin m, (c i) ^ 2) ∧
    (∀ ρ : MState (QubitVec n),
      ∑ i : Fin m, (ρ.exp_val (pauliHerm (P i))) ^ 2 ≤ 1) := by
  constructor
  · intro c
    set A : Matrix (QubitVec n) (QubitVec n) ℂ := ∑ i : Fin m, (c i : ℂ) • pauliMat (P i)
    have hAH : Aᴴ = A := by
      simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (pauliMat (P i))ᴴ = pauliMat (P i) from pauliMat_hermitian (P i)]
    have hsq : Aᴴ * A = ((∑ i : Fin m, (c i) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      rw [hAH]
      exact pauli_anticomm_sq P hanti c
    have hnorm_sq : ‖A‖ ^ 2 = ‖Aᴴ * A‖ := by
      rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
    have h1_norm : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ = 1 := by
      have : Nonempty (QubitVec n) := ⟨fun _ => 0⟩
      rw [show (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
        Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
      rw [Pi.norm_def]
      simp [Finset.sup_const Finset.univ_nonempty]
    rw [hnorm_sq, hsq, norm_smul, h1_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (c i))]
  · intro ρ
    let c : Fin m → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    let H : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, c i • pauliHerm (P i)
    have hH_mat : H.mat = ∑ i : Fin m, (c i : ℂ) • pauliMat (P i) := by
      simp [H, HermitianMat.mat_finset_sum]
    have hH2_mat : (H ^ 2).mat = ((∑ i : Fin m, (c i) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      rw [HermitianMat.mat_pow, sq, hH_mat]
      exact pauli_anticomm_sq P hanti c
    have hH2 : H ^ 2 = (∑ i : Fin m, (c i) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) := by
      ext x y
      simpa using congrFun₂ hH2_mat x y
    have hmean : ρ.exp_val H = ∑ i : Fin m, (c i) ^ 2 := by
      simp only [H, exp_val_finset_sum, MState.exp_val_smul, c, sq]
    set S : ℝ := ∑ i : Fin m, (c i) ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
    -- `0 ≤ ρ.exp_val ((H - S • 1)^2) = S - S^2`
    have hshift_nonneg : 0 ≤ (H - S • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2 := by
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      have hHerm := (H - S • (1 : HermitianMat (QubitVec n) ℂ)).H
      nth_rw 1 [← hHerm]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hexpand : (H - S • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2 =
        H ^ 2 - (2 * S) • H + (S ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) := by
      ext x y
      simp only [HermitianMat.mat_pow, HermitianMat.mat_sub, HermitianMat.mat_add,
        HermitianMat.mat_smul, HermitianMat.mat_one, sq, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]
      have hmul : (H.mat - (S : ℂ) • 1) * (H.mat - (S : ℂ) • 1) =
          H.mat * H.mat - ((2 * S : ℝ) : ℂ) • H.mat + ((S ^ 2 : ℝ) : ℂ) • 1 := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hxy := congrFun₂ hmul x y
      simpa only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, sq] using hxy
    have hvar : 0 ≤ ρ.exp_val ((H - S • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) :=
      ρ.exp_val_nonneg hshift_nonneg
    rw [hexpand, ρ.exp_val_add, ρ.exp_val_sub, hH2, ρ.exp_val_smul, ρ.exp_val_smul,
      ρ.exp_val_smul, ρ.exp_val_one, hmean] at hvar
    -- `hvar : 0 ≤ S * 1 - 2 * S * S + S ^ 2 * 1`, i.e., `S^2 ≤ S`
    have hS2 : S ^ 2 ≤ S := by linarith
    by_cases hS0 : S = 0
    · linarith
    · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      nlinarith

/-- Single-qubit Bell tensor identity: `Y ⊗ Y = -(X ⊗ X)(Z ⊗ Z)`. -/
theorem bell_pauli_YY_eq_neg_XX_ZZ :
    ((Qubit.Y : Matrix Qubit Qubit ℂ) ⊗ₖ (Qubit.Y : Matrix Qubit Qubit ℂ)) =
      -(((Qubit.X : Matrix Qubit Qubit ℂ) ⊗ₖ (Qubit.X : Matrix Qubit Qubit ℂ)) *
        ((Qubit.Z : Matrix Qubit Qubit ℂ) ⊗ₖ (Qubit.Z : Matrix Qubit Qubit ℂ))) := by
  have hXZ : (Qubit.X : Matrix Qubit Qubit ℂ) * Qubit.Z = (-Complex.I) • (Qubit.Y : Matrix Qubit Qubit ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_kronecker_mul, hXZ, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  norm_num

/-- Two-copy Bell commutation: for ANY two `n`-qubit Pauli strings `P, Q`,
    `P ⊗ P` and `Q ⊗ Q` commute! -/
theorem bell_pauli_tensor_comm {n : ℕ} (P Q : PauliString n) :
    (pauliMat P ⊗ₖ pauliMat P) * (pauliMat Q ⊗ₖ pauliMat Q) =
      (pauliMat Q ⊗ₖ pauliMat Q) * (pauliMat P ⊗ₖ pauliMat P) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [pauliMat_comm_or_anticomm P Q]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have hsq : ((-1 : ℂ) ^ (pauliSymplectic P Q).val) * ((-1 : ℂ) ^ (pauliSymplectic P Q).val) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsq, one_smul]

/-! ## 3. Concrete Jordan-Wigner Majorana & Fermionic Operators with CARs -/

/-- Jordan-Wigner Pauli string of the `k`-th Majorana operator (`k ∈ Fin (2 * n)`):
    `γ_{2j} = Z_0 ⋯ Z_{j-1} X_j` and `γ_{2j+1} = Z_0 ⋯ Z_{j-1} Y_j`. -/
def majoranaPauli (n : ℕ) (k : Fin (2 * n)) : PauliString n :=
  fun i =>
    if i.val < k.val / 2 then .Z
    else if i.val = k.val / 2 then (if k.val % 2 = 0 then .X else .Y)
    else .I

/-- Concrete `2^n × 2^n` Jordan-Wigner Majorana matrix `γ_k`. -/
def majoranaMat (n : ℕ) (k : Fin (2 * n)) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  pauliMat (majoranaPauli n k)

/-- Majorana operator bundled as a `HermitianMat`. -/
def majoranaHerm (n : ℕ) (k : Fin (2 * n)) : HermitianMat (QubitVec n) ℂ :=
  pauliHerm (majoranaPauli n k)

theorem majoranaMat_hermitian (n : ℕ) (k : Fin (2 * n)) :
    (majoranaMat n k).IsHermitian :=
  pauliMat_hermitian (majoranaPauli n k)

lemma majoranaPauli_symplectic_of_lt {n : ℕ} {a b : Fin (2 * n)} (hab : a.val < b.val) :
    pauliSymplectic (majoranaPauli n a) (majoranaPauli n b) = 1 := by
  unfold pauliSymplectic
  have hja_lt : a.val / 2 < n := by omega
  let ja : Fin n := ⟨a.val / 2, hja_lt⟩
  have hother : ∀ i : Fin n, i ≠ ja →
      pauli1Symplectic (majoranaPauli n a i) (majoranaPauli n b i) = 0 := by
    intro i hi
    have hne : i.val ≠ a.val / 2 := fun h => hi (Fin.ext h)
    unfold majoranaPauli
    by_cases hlt : i.val < a.val / 2
    · have hltb : i.val < b.val / 2 := by omega
      simp [hlt, hltb, pauli1Symplectic, pauli1X, pauli1Z]
    · simp [hlt, hne, pauli1Symplectic, pauli1X, pauli1Z]
  rw [Finset.sum_eq_single ja (fun i _ hi => hother i hi) (by simp)]
  unfold majoranaPauli
  by_cases hsame : a.val / 2 = b.val / 2
  · have ha0 : a.val % 2 = 0 := by omega
    have hb1 : b.val % 2 = 1 := by omega
    simp [ja, hsame, ha0, hb1, pauli1Symplectic, pauli1X, pauli1Z]
  · have hlt : a.val / 2 < b.val / 2 := by omega
    by_cases ha0 : a.val % 2 = 0
    · simp [ja, hlt, ha0, pauli1Symplectic, pauli1X, pauli1Z]
    · simp [ja, hlt, ha0, pauli1Symplectic, pauli1X, pauli1Z]

lemma majoranaPauli_symplectic_of_ne {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    pauliSymplectic (majoranaPauli n a) (majoranaPauli n b) = 1 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact majoranaPauli_symplectic_of_lt hlt
  · rw [pauliSymplectic_symm]
    exact majoranaPauli_symplectic_of_lt hgt

/-- Majorana canonical anticommutation relation: `{γ_a, γ_b} = 2 δ_{ab} I`. -/
theorem majoranaMat_anticomm (n : ℕ) (a b : Fin (2 * n)) :
    majoranaMat n a * majoranaMat n b + majoranaMat n b * majoranaMat n a =
      if a = b then (2 : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) else 0 := by
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, majoranaMat, pauliMat_sq_one, two_smul]
  · simp only [h, ↓reduceIte]
    unfold majoranaMat
    rw [pauliMat_anticomm_of_symplectic_one (majoranaPauli_symplectic_of_ne h)]
    simp

/-- Jordan-Wigner fermionic annihilation operator `a_j = (γ_{2j} + i γ_{2j+1}) / 2`. -/
def fermiAnn (n : ℕ) (j : Fin n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  ((1 / 2 : ℂ)) •
    (majoranaMat n ⟨2 * j.val, by omega⟩ +
      Complex.I • majoranaMat n ⟨2 * j.val + 1, by omega⟩)

/-- Jordan-Wigner fermionic creation operator `a_j† = (γ_{2j} - i γ_{2j+1}) / 2`. -/
def fermiCre (n : ℕ) (j : Fin n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  (fermiAnn n j)ᴴ

lemma fermiCre_eq (n : ℕ) (j : Fin n) :
    fermiCre n j =
      ((1 / 2 : ℂ)) •
        (majoranaMat n ⟨2 * j.val, by omega⟩ -
          Complex.I • majoranaMat n ⟨2 * j.val + 1, by omega⟩) := by
  unfold fermiCre fermiAnn
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Complex.star_def,
    map_div₀, map_one, map_ofNat, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [show (majoranaMat n ⟨2 * j.val, by omega⟩)ᴴ = majoranaMat n ⟨2 * j.val, by omega⟩ from
        majoranaMat_hermitian n _,
      show (majoranaMat n ⟨2 * j.val + 1, by omega⟩)ᴴ = majoranaMat n ⟨2 * j.val + 1, by omega⟩ from
        majoranaMat_hermitian n _]

/-- Fermionic CAR: `{a_i, a_j} = 0`. -/
theorem fermiAnn_anticomm (n : ℕ) (i j : Fin n) :
    fermiAnn n i * fermiAnn n j + fermiAnn n j * fermiAnn n i = 0 := by
  let a0 : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let a1 : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  let b0 : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  let b1 : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
  have h00 := majoranaMat_anticomm n a0 b0
  have h11 := majoranaMat_anticomm n a1 b1
  have h01 := majoranaMat_anticomm n a0 b1
  have h10 := majoranaMat_anticomm n a1 b0
  have hne01 : a0 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [a0, b1] at this; omega
  have hne10 : a1 ≠ b0 := by intro h; have := congrArg Fin.val h; dsimp [a1, b0] at this; omega
  simp only [hne01, ↓reduceIte] at h01
  simp only [hne10, ↓reduceIte] at h10
  have heq_iff : (a0 = b0) ↔ (a1 = b1) := by
    constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;>
      dsimp [a0, a1, b0, b1] at this ⊢ <;> omega
  have h00_eq_11 :
      majoranaMat n a0 * majoranaMat n b0 + majoranaMat n b0 * majoranaMat n a0 =
        majoranaMat n a1 * majoranaMat n b1 + majoranaMat n b1 * majoranaMat n a1 := by
    rw [h00, h11]
    by_cases h : a0 = b0
    · simp [h, heq_iff.mp h]
    · simp [h, mt heq_iff.mpr h]
  unfold fermiAnn
  change ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) *
      ((1 / 2 : ℂ) • (majoranaMat n b0 + Complex.I • majoranaMat n b1)) +
    ((1 / 2 : ℂ) • (majoranaMat n b0 + Complex.I • majoranaMat n b1)) *
      ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) = 0
  have hexp :
      ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) *
          ((1 / 2 : ℂ) • (majoranaMat n b0 + Complex.I • majoranaMat n b1)) +
        ((1 / 2 : ℂ) • (majoranaMat n b0 + Complex.I • majoranaMat n b1)) *
          ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) =
        (1 / 4 : ℂ) •
          ((majoranaMat n a0 * majoranaMat n b0 + majoranaMat n b0 * majoranaMat n a0) -
            (majoranaMat n a1 * majoranaMat n b1 + majoranaMat n b1 * majoranaMat n a1) +
            Complex.I • (majoranaMat n a0 * majoranaMat n b1 + majoranaMat n b1 * majoranaMat n a0) +
            Complex.I • (majoranaMat n a1 * majoranaMat n b0 + majoranaMat n b0 * majoranaMat n a1)) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (majoranaMat n a1 x k * majoranaMat n b1 k y +
        majoranaMat n b1 x k * majoranaMat n a1 k y) * (1 / 4 : ℂ) * hI2
  rw [hexp, h00_eq_11, sub_self, h01, h10]
  simp

/-- Fermionic CAR: `{a_i†, a_j†} = 0`. -/
theorem fermiCre_anticomm (n : ℕ) (i j : Fin n) :
    (fermiAnn n i)ᴴ * (fermiAnn n j)ᴴ + (fermiAnn n j)ᴴ * (fermiAnn n i)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (fermiAnn_anticomm n j i)
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using h

/-- Fermionic CAR: `{a_i, a_j†} = δ_{ij} I`. -/
theorem fermiAnn_cre_anticomm (n : ℕ) (i j : Fin n) :
    fermiAnn n i * (fermiAnn n j)ᴴ + (fermiAnn n j)ᴴ * fermiAnn n i =
      if i = j then (1 : Matrix (QubitVec n) (QubitVec n) ℂ) else 0 := by
  let a0 : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let a1 : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  let b0 : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  let b1 : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
  have h00 := majoranaMat_anticomm n a0 b0
  have h11 := majoranaMat_anticomm n a1 b1
  have h01 := majoranaMat_anticomm n a0 b1
  have h10 := majoranaMat_anticomm n a1 b0
  have hne01 : a0 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [a0, b1] at this; omega
  have hne10 : a1 ≠ b0 := by intro h; have := congrArg Fin.val h; dsimp [a1, b0] at this; omega
  simp only [hne01, ↓reduceIte] at h01
  simp only [hne10, ↓reduceIte] at h10
  have h0_iff : a0 = b0 ↔ i = j := by
    constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;>
      dsimp [a0, b0] at this ⊢ <;> omega
  have h1_iff : a1 = b1 ↔ i = j := by
    constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;>
      dsimp [a1, b1] at this ⊢ <;> omega
  simp only [h0_iff] at h00
  simp only [h1_iff] at h11
  change fermiAnn n i * fermiCre n j + fermiCre n j * fermiAnn n i = _
  rw [fermiCre_eq n j]
  unfold fermiAnn
  change ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) *
      ((1 / 2 : ℂ) • (majoranaMat n b0 - Complex.I • majoranaMat n b1)) +
    ((1 / 2 : ℂ) • (majoranaMat n b0 - Complex.I • majoranaMat n b1)) *
      ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) = _
  have hexp :
      ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) *
          ((1 / 2 : ℂ) • (majoranaMat n b0 - Complex.I • majoranaMat n b1)) +
        ((1 / 2 : ℂ) • (majoranaMat n b0 - Complex.I • majoranaMat n b1)) *
          ((1 / 2 : ℂ) • (majoranaMat n a0 + Complex.I • majoranaMat n a1)) =
        (1 / 4 : ℂ) •
          ((majoranaMat n a0 * majoranaMat n b0 + majoranaMat n b0 * majoranaMat n a0) +
            (majoranaMat n a1 * majoranaMat n b1 + majoranaMat n b1 * majoranaMat n a1) -
            Complex.I • (majoranaMat n a0 * majoranaMat n b1 + majoranaMat n b1 * majoranaMat n a0) +
            Complex.I • (majoranaMat n a1 * majoranaMat n b0 + majoranaMat n b0 * majoranaMat n a1)) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (-(majoranaMat n a1 x k * majoranaMat n b1 k y +
          majoranaMat n b1 x k * majoranaMat n a1 k y)) * (1 / 4 : ℂ) * hI2
  rw [hexp, h00, h11, h01, h10]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, smul_zero, sub_zero, add_zero, ← add_smul, smul_smul]
    norm_num
  · simp [hij]

/-! ## 4. Unitary Time Evolution, Heisenberg Picture & Duhamel Bound -/

/-- Unitary time evolution `U(t) = exp(-i t H)` generated by a Hermitian matrix `H`. -/
def unitaryEvol {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.mat)

/-- Heisenberg-picture evolution `A(t) = U(t)† A U(t)`. -/
def heis {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  (unitaryEvol H t)ᴴ * A * unitaryEvol H t

@[simp]
theorem unitaryEvol_zero {d : Type} [Fintype d] [DecidableEq d] (H : HermitianMat d ℂ) :
    unitaryEvol H 0 = 1 := by
  simp [unitaryEvol]

theorem unitaryEvol_add {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t s : ℝ) :
    unitaryEvol H (t + s) = unitaryEvol H t * unitaryEvol H s := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix d d ℂ)
  unfold unitaryEvol
  have hadd : (-Complex.I * ((t + s : ℝ) : ℂ)) • H.mat =
      (-Complex.I * (t : ℂ)) • H.mat + (-Complex.I * (s : ℂ)) • H.mat := by
    push_cast
    rw [← add_smul]
    congr 1
    ring
  rw [hadd]
  exact NormedSpace.exp_add_of_commute ((Commute.refl H.mat).smul_left _ |>.smul_right _)

theorem unitaryEvol_conjTranspose {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    (unitaryEvol H t)ᴴ = unitaryEvol H (-t) := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  unfold unitaryEvol
  change star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.mat)) = _
  rw [NormedSpace.star_exp]
  congr 1
  rw [star_smul, show star H.mat = H.mat from H.H]
  congr 1
  simp

theorem unitaryEvol_unitary {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol H t ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (unitaryEvol H t)ᴴ * unitaryEvol H t = 1
  rw [unitaryEvol_conjTranspose, ← unitaryEvol_add, neg_add_cancel, unitaryEvol_zero]

lemma unitaryEvol_comm_H {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol H t * H.mat = H.mat * unitaryEvol H t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix d d ℂ)
  unfold unitaryEvol
  exact ((Commute.refl H.mat).smul_left (-Complex.I * (t : ℂ))).exp_left

open scoped Matrix.Norms.L2Operator in
lemma unitary_l2_opNorm_le_one {d : Type} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
  have hmul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [hmul] at hsq
  by_cases hne : Nonempty d
  · have : Nonempty d := hne
    have h1 : ‖(1 : Matrix d d ℂ)‖ = 1 := by
      rw [show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
        Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal, Pi.norm_def]
      simp [Finset.sup_const Finset.univ_nonempty]
    rw [h1] at hsq
    nlinarith [norm_nonneg U]
  · have : IsEmpty d := not_nonempty_iff.mp hne
    have hU0 : U = 0 := by ext i; exact (IsEmpty.false i).elim
    simp [hU0]

open scoped Matrix.Norms.L2Operator in
lemma unitaryEvol_norm_le_one {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    ‖unitaryEvol H t‖ ≤ 1 :=
  unitary_l2_opNorm_le_one (unitaryEvol_unitary H t)

open scoped Matrix.Norms.L2Operator in
theorem hasDerivAt_unitaryEvol {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryEvol H s)
      (((-Complex.I) • H.mat) * unitaryEvol H t) t := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have hfun : (fun s : ℝ => unitaryEvol H s) =
      (fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H.mat))) := by
    funext s
    unfold unitaryEvol
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H.mat) t
  rw [← hfun] at hd
  have hft : NormedSpace.exp (t • ((-Complex.I) • H.mat)) = unitaryEvol H t :=
    (congrFun hfun t).symm
  rw [hft] at hd
  exact hd

open scoped Matrix.Norms.L2Operator in
theorem hasDerivAt_unitaryEvol_conjTranspose {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (unitaryEvol H s)ᴴ)
      ((unitaryEvol H t)ᴴ * (Complex.I • H.mat)) t := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have hfun : (fun s : ℝ => (unitaryEvol H s)ᴴ) =
      (fun s : ℝ => NormedSpace.exp (s • (Complex.I • H.mat))) := by
    funext s
    rw [unitaryEvol_conjTranspose]
    unfold unitaryEvol
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H.mat) t
  rw [← hfun] at hd
  have hft : NormedSpace.exp (t • (Complex.I • H.mat)) = (unitaryEvol H t)ᴴ :=
    (congrFun hfun t).symm
  rw [hft] at hd
  exact hd

@[simp]
theorem heis_zero {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A : Matrix d d ℂ) :
    heis H 0 A = A := by
  simp [heis]

theorem heis_add {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t s : ℝ) (A : Matrix d d ℂ) :
    heis H (t + s) A = heis H s (heis H t A) := by
  unfold heis
  rw [unitaryEvol_add, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Heisenberg equation of motion:
    `d/dt (U(t)† A U(t)) = i [H, A(t)]`. -/
theorem heis_deriv {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (A : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ => heis H s A)
      (Complex.I • (H.mat * heis H t A - heis H t A * H.mat)) t := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  have h1 := hasDerivAt_unitaryEvol_conjTranspose H t
  have h2 := h1.mul_const A
  have h3 := hasDerivAt_unitaryEvol H t
  have h4 : HasDerivAt (fun s : ℝ => heis H s A) _ t := h2.mul h3
  have hcomm_l : (unitaryEvol H t)ᴴ * H.mat = H.mat * (unitaryEvol H t)ᴴ := by
    rw [unitaryEvol_conjTranspose]
    exact unitaryEvol_comm_H H (-t)
  have hcomm_r : unitaryEvol H t * H.mat = H.mat * unitaryEvol H t :=
    unitaryEvol_comm_H H t
  refine h4.congr_deriv ?_
  unfold heis
  simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg]
  rw [hcomm_l, ← hcomm_r]
  simp only [Matrix.mul_assoc, smul_sub]
  abel

open scoped Matrix.Norms.L2Operator in
/-- Duhamel unitary perturbation bound:
    `‖exp(-i t H₁) - exp(-i t H₂)‖ ≤ |t| * ‖H₁ - H₂‖`. -/
theorem duhamel_unitary_bound {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) (t : ℝ) :
    ‖unitaryEvol H₁ t - unitaryEvol H₂ t‖ ≤ |t| * ‖H₁.mat - H₂.mat‖ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let f : ℝ → Matrix d d ℂ := fun s => (unitaryEvol H₁ s)ᴴ * unitaryEvol H₂ s
  let f' : ℝ → Matrix d d ℂ := fun s =>
    Complex.I • ((unitaryEvol H₁ s)ᴴ * (H₁.mat - H₂.mat) * unitaryEvol H₂ s)
  have hf : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose H₁ s
    have h2 := hasDerivAt_unitaryEvol H₂ s
    have h12 : HasDerivAt f _ s := h1.mul h2
    refine h12.congr_deriv ?_
    simp only [f', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_sub]
    abel
  have hbound : ∀ s : ℝ, ‖f' s‖ ≤ ‖H₁.mat - H₂.mat‖ := by
    intro s
    have hu1 : ‖(unitaryEvol H₁ s)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact unitaryEvol_norm_le_one H₁ s
    have hu2 : ‖unitaryEvol H₂ s‖ ≤ 1 := unitaryEvol_norm_le_one H₂ s
    calc ‖f' s‖
        = ‖Complex.I‖ * ‖(unitaryEvol H₁ s)ᴴ * (H₁.mat - H₂.mat) * unitaryEvol H₂ s‖ := by
          simp [f', norm_smul]
      _ = ‖(unitaryEvol H₁ s)ᴴ * (H₁.mat - H₂.mat) * unitaryEvol H₂ s‖ := by simp
      _ ≤ ‖(unitaryEvol H₁ s)ᴴ * (H₁.mat - H₂.mat)‖ * ‖unitaryEvol H₂ s‖ := norm_mul_le _ _
      _ ≤ (‖(unitaryEvol H₁ s)ᴴ‖ * ‖H₁.mat - H₂.mat‖) * ‖unitaryEvol H₂ s‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖H₁.mat - H₂.mat‖) * 1 := by
          gcongr
      _ = ‖H₁.mat - H₂.mat‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Set.univ)
    (fun s _ => (hf s).hasDerivWithinAt)
    (fun s _ => hbound s)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  have hf0 : f 0 = 1 := by simp [f]
  have hdiff : unitaryEvol H₂ t - unitaryEvol H₁ t = unitaryEvol H₁ t * (f t - f 0) := by
    rw [hf0, mul_sub, mul_one]
    simp only [f, ← Matrix.mul_assoc]
    have hu : unitaryEvol H₁ t * (unitaryEvol H₁ t)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H₁ t)
    rw [hu, Matrix.one_mul]
  calc ‖unitaryEvol H₁ t - unitaryEvol H₂ t‖
      = ‖unitaryEvol H₂ t - unitaryEvol H₁ t‖ := norm_sub_rev _ _
    _ = ‖unitaryEvol H₁ t * (f t - f 0)‖ := by rw [hdiff]
    _ ≤ ‖unitaryEvol H₁ t‖ * ‖f t - f 0‖ := norm_mul_le _ _
    _ ≤ 1 * (‖H₁.mat - H₂.mat‖ * ‖t - 0‖) :=
        mul_le_mul (unitaryEvol_norm_le_one H₁ t) hmvt (norm_nonneg _) zero_le_one
    _ = |t| * ‖H₁.mat - H₂.mat‖ := by
        simp [Real.norm_eq_abs, mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- Duhamel Heisenberg perturbation bound:
    `‖U₁(t)† A U₁(t) - U₂(t)† A U₂(t)‖ ≤ 2 |t| ‖H₁ - H₂‖ ‖A‖`. -/
theorem duhamel_heis_bound {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) (t : ℝ) (A : Matrix d d ℂ) :
    ‖heis H₁ t A - heis H₂ t A‖ ≤ 2 * |t| * ‖H₁.mat - H₂.mat‖ * ‖A‖ := by
  unfold heis
  set U₁ := unitaryEvol H₁ t
  set U₂ := unitaryEvol H₂ t
  have hsplit : U₁ᴴ * A * U₁ - U₂ᴴ * A * U₂ =
      (U₁ - U₂)ᴴ * A * U₁ + U₂ᴴ * A * (U₁ - U₂) := by
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub]
    abel
  have h1 : ‖U₁‖ ≤ 1 := unitaryEvol_norm_le_one H₁ t
  have h2 : ‖U₂ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact unitaryEvol_norm_le_one H₂ t
  have hdu := duhamel_unitary_bound H₁ H₂ t
  have hA := norm_nonneg A
  calc ‖U₁ᴴ * A * U₁ - U₂ᴴ * A * U₂‖
      = ‖(U₁ - U₂)ᴴ * A * U₁ + U₂ᴴ * A * (U₁ - U₂)‖ := by rw [hsplit]
    _ ≤ ‖(U₁ - U₂)ᴴ * A * U₁‖ + ‖U₂ᴴ * A * (U₁ - U₂)‖ := norm_add_le _ _
    _ ≤ ‖(U₁ - U₂)ᴴ‖ * ‖A‖ * ‖U₁‖ + ‖U₂ᴴ‖ * ‖A‖ * ‖U₁ - U₂‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖U₁ - U₂‖ * ‖A‖ * ‖U₁‖ + ‖U₂ᴴ‖ * ‖A‖ * ‖U₁ - U₂‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (|t| * ‖H₁.mat - H₂.mat‖) * ‖A‖ * 1 + 1 * ‖A‖ * (|t| * ‖H₁.mat - H₂.mat‖) := by
        gcongr
    _ = 2 * |t| * ‖H₁.mat - H₂.mat‖ * ‖A‖ := by ring

/-! ## 5. Block Encodings (Definition H.4, `def:block-encoding`) -/

/-- The top-left zero block `⟨0^a| U |0^a⟩` of an operator on `a × d`. -/
def zeroBlock {a d : Type*} [Zero a] (U : Matrix (a × d) (a × d) ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => U (0, i) (0, j)

@[simp]
lemma zeroBlock_apply {a d : Type*} [Zero a] (U : Matrix (a × d) (a × d) ℂ) (i j : d) :
    zeroBlock U i j = U (0, i) (0, j) := rfl

@[simp]
lemma zeroBlock_conjTranspose {a d : Type*} [Zero a] (U : Matrix (a × d) (a × d) ℂ) :
    zeroBlock (Uᴴ) = (zeroBlock U)ᴴ := by
  ext i j; rfl

@[simp]
lemma zeroBlock_one {a d : Type*} [Zero a] [DecidableEq a] [DecidableEq d] :
    zeroBlock (1 : Matrix (a × d) (a × d) ℂ) = 1 := by
  ext i j
  simp [zeroBlock, Matrix.one_apply]

@[simp]
lemma zeroBlock_neg {a d : Type*} [Zero a] (U : Matrix (a × d) (a × d) ℂ) :
    zeroBlock (-U) = -zeroBlock U := by
  ext i j; rfl

open scoped Matrix.Norms.L2Operator in
/-- The zero block of any matrix has L2 operator norm at most the full matrix's L2 operator norm. -/
theorem zeroBlock_norm_le {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] (U : Matrix (a × d) (a × d) ℂ) :
    ‖zeroBlock U‖ ≤ ‖U‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun x => ?_
  -- Embed `x : EuclideanSpace ℂ d` into `y : EuclideanSpace ℂ (a × d)` at ancilla `0`
  let y : EuclideanSpace ℂ (a × d) :=
    WithLp.toLp 2 (fun p : a × d => if p.1 = 0 then x.ofLp p.2 else 0)
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, y, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : a)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hle_y : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (zeroBlock U) x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U y‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (zeroBlock U) x‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun b : a => ∑ j : d, ‖(U *ᵥ y.ofLp) (b, j)‖ ^ 2)
        (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Finset.mem_univ (0 : a)))
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      congr 2
      simp only [Matrix.mulVec, dotProduct, zeroBlock_apply, Fintype.sum_prod_type, y]
      rw [Finset.sum_eq_single (0 : a)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (zeroBlock U) x),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U y)]
  calc ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := d) (n := d)).trans LinearMap.toContinuousLinearMap)
          (zeroBlock U) x‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (zeroBlock U) x‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U y‖ := hle_y
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ y
    _ = ‖U‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hy_norm]

open scoped Matrix.Norms.L2Operator in
/-- The zero block of a unitary matrix is a contraction: `‖⟨0| U |0⟩‖ ≤ 1`. -/
theorem zeroBlock_norm_le_one {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × d) ℂ) :
    ‖zeroBlock U‖ ≤ 1 :=
  (zeroBlock_norm_le U).trans (unitary_l2_opNorm_le_one hU)

open scoped Matrix.Norms.L2Operator in
/-- **Definition H.4 (`def:block-encoding`)**: A unitary `U` on `a × d` block-encodes
    `A` at scale `α` and error `η` iff `‖A - α ⟨0| U |0⟩‖ ≤ η`. -/
def IsBlockEncoding {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d]
    (U : Matrix (a × d) (a × d) ℂ) (A : Matrix d d ℂ) (α η : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (a × d) ℂ ∧ ‖A - (α : ℂ) • zeroBlock U‖ ≤ η

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.mono {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ} {A : Matrix d d ℂ}
    {α η η' : ℝ} (h : IsBlockEncoding U A α η) (hle : η ≤ η') :
    IsBlockEncoding U A α η' :=
  ⟨h.1, h.2.trans hle⟩

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.norm_le {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ} {A : Matrix d d ℂ}
    {α η : ℝ} (h : IsBlockEncoding U A α η) (hα : 0 ≤ α) :
    ‖A‖ ≤ α + η := by
  have htri := norm_add_le (A - (α : ℂ) • zeroBlock U) ((α : ℂ) • zeroBlock U)
  rw [sub_add_cancel] at htri
  have hsmul : ‖(α : ℂ) • zeroBlock U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left (zeroBlock_norm_le_one h.1) hα).trans (by simp)
  linarith [h.2]

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.conjTranspose {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ} {A : Matrix d d ℂ}
    {α η : ℝ} (h : IsBlockEncoding U A α η) :
    IsBlockEncoding Uᴴ Aᴴ α η := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change Uᴴ * (Uᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp h.1
  · rw [zeroBlock_conjTranspose]
    have heq : Aᴴ - (α : ℂ) • (zeroBlock U)ᴴ = (A - (α : ℂ) • zeroBlock U)ᴴ := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    rw [heq, Matrix.l2_opNorm_conjTranspose]
    exact h.2

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.smul_nonneg {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ} {A : Matrix d d ℂ}
    {α η c : ℝ} (h : IsBlockEncoding U A α η) (hc : 0 ≤ c) :
    IsBlockEncoding U ((c : ℂ) • A) (c * α) (c * η) := by
  refine ⟨h.1, ?_⟩
  have heq : (c : ℂ) • A - ((c * α : ℝ) : ℂ) • zeroBlock U =
      (c : ℂ) • (A - (α : ℂ) • zeroBlock U) := by
    push_cast
    rw [smul_sub, smul_smul]
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.2 hc

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.neg {a d : Type} [Fintype a] [DecidableEq a] [Zero a]
    [Fintype d] [DecidableEq d] {U : Matrix (a × d) (a × d) ℂ} {A : Matrix d d ℂ}
    {α η : ℝ} (h : IsBlockEncoding U A α η) :
    IsBlockEncoding (-U) (-A) α η := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change (-U) * (-U)ᴴ = 1
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
    exact (Matrix.mem_unitaryGroup_iff).mp h.1
  · rw [zeroBlock_neg]
    have heq : -A - (α : ℂ) • (-zeroBlock U) = -(A - (α : ℂ) • zeroBlock U) := by
      simp [smul_neg, sub_eq_add_neg, add_comm]
    rw [heq, norm_neg]
    exact h.2

/-- Trivial zero-ancilla block encoding of a unitary `U` on `Unit × d`. -/
def unitaryBlockEmbed {d : Type} (U : Matrix d d ℂ) : Matrix (Unit × d) (Unit × d) ℂ :=
  Matrix.of fun p q => U p.2 q.2

open scoped Matrix.Norms.L2Operator in
lemma IsBlockEncoding.of_unitary {d : Type} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    IsBlockEncoding (unitaryBlockEmbed U) U 1 0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨u₁, i⟩ ⟨u₂, j⟩
    have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hij := congrFun₂ hu i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryBlockEmbed,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply] at hij ⊢
    cases u₁; cases u₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hij
  · have hz : zeroBlock (unitaryBlockEmbed U) = U := by ext i j; rfl
    simp [hz]

/-- Standard product of two block-encoding unitaries using independent ancillas `a₁ × a₂`:
    `(U₁ ⊗ I_{a₂}) * (I_{a₁} ⊗ U₂)` on `(a₁ × a₂) × d`. -/
def blockProd {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂] [Fintype a₁] [Fintype a₂]
    [Fintype d] (U₁ : Matrix (a₁ × d) (a₁ × d) ℂ) (U₂ : Matrix (a₂ × d) (a₂ × d) ℂ) :
    Matrix ((a₁ × a₂) × d) ((a₁ × a₂) × d) ℂ :=
  (Matrix.of fun p q => if p.1.2 = q.1.2 then U₁ (p.1.1, p.2) (q.1.1, q.2) else 0) *
  (Matrix.of fun p q => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0)

lemma zeroBlock_blockProd {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂]
    [Zero a₁] [Zero a₂] [Fintype a₁] [Fintype a₂] [Fintype d]
    (U₁ : Matrix (a₁ × d) (a₁ × d) ℂ) (U₂ : Matrix (a₂ × d) (a₂ × d) ℂ) :
    zeroBlock (blockProd U₁ U₂) = zeroBlock U₁ * zeroBlock U₂ := by
  ext i j
  simp only [zeroBlock_apply, blockProd, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : a₁)]
  · rw [Finset.sum_eq_single (0 : a₂)]
    · simp
    · intro b₂ _ hb₂
      simp [Ne.symm hb₂]
    · simp
  · intro b₁ _ hb₁
    refine Finset.sum_eq_zero fun b₂ _ => ?_
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hb₁]
  · simp

lemma blockProd_unitary {a₁ a₂ d : Type} [DecidableEq a₁] [DecidableEq a₂]
    [Fintype a₁] [Fintype a₂] [Fintype d] [DecidableEq d]
    {U₁ : Matrix (a₁ × d) (a₁ × d) ℂ} {U₂ : Matrix (a₂ × d) (a₂ × d) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (a₁ × d) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (a₂ × d) ℂ) :
    blockProd U₁ U₂ ∈ Matrix.unitaryGroup ((a₁ × a₂) × d) ℂ := by
  let L : Matrix ((a₁ × a₂) × d) ((a₁ × a₂) × d) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 then U₁ (p.1.1, p.2) (q.1.1, q.2) else 0
  let R : Matrix ((a₁ × a₂) × d) ((a₁ × a₂) × d) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0
  have hL : L ∈ Matrix.unitaryGroup ((a₁ × a₂) × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change L * Lᴴ = 1
    have h1 : U₁ * U₁ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU₁
    ext ⟨⟨x₁, x₂⟩, i⟩ ⟨⟨y₁, y₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₂ = y₂
    · subst hx
      have hmid :
          ∑ a : a₁, ∑ b : a₂, ∑ k : d,
              (if x₂ = b then U₁ (x₁, i) (a, k) else 0) *
                star (if x₂ = b then U₁ (y₁, j) (a, k) else 0) =
            ∑ a : a₁, ∑ k : d, U₁ (x₁, i) (a, k) * star (U₁ (y₁, j) (a, k)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single x₂]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [hmid]
      have h1ij := congrFun₂ h1 (x₁, i) (y₁, j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq] using h1ij
    · simp only [hx, and_false, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun k _ => ?_
      by_cases hxb : x₂ = b
      · have hyb : y₂ ≠ b := fun h => hx (hxb.trans h.symm)
        simp [hxb, hyb]
      · simp [hxb]
  have hR : R ∈ Matrix.unitaryGroup ((a₁ × a₂) × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change R * Rᴴ = 1
    have h2 : U₂ * U₂ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU₂
    ext ⟨⟨x₁, x₂⟩, i⟩ ⟨⟨y₁, y₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₁ = y₁
    · subst hx
      rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte, true_and]
        have h2ij := congrFun₂ h2 (x₂, i) (y₂, j)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Matrix.one_apply, Prod.mk.injEq] using h2ij
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm ha]
      · simp
    · simp only [hx, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun k _ => ?_
      by_cases hxa : x₁ = a
      · have hya : y₁ ≠ a := fun h => hx (hxa.trans h.symm)
        simp [hxa, hya]
      · simp [hxa]
  exact Submonoid.mul_mem _ hL hR

open scoped Matrix.Norms.L2Operator in
/-- Product composition of block encodings: `blockProd U₁ U₂` encodes `A₁ * A₂`
    at scale `α₁ * α₂` with error `α₁ * η₂ + α₂ * η₁ + η₁ * η₂` (and also `α₁ * η₂ + η₁ * ‖A₂‖`). -/
theorem IsBlockEncoding.prod {a₁ a₂ d : Type}
    [Fintype a₁] [DecidableEq a₁] [Zero a₁]
    [Fintype a₂] [DecidableEq a₂] [Zero a₂]
    [Fintype d] [DecidableEq d]
    {U₁ : Matrix (a₁ × d) (a₁ × d) ℂ} {U₂ : Matrix (a₂ × d) (a₂ × d) ℂ}
    {A₁ A₂ : Matrix d d ℂ} {α₁ η₁ α₂ η₂ : ℝ}
    (h₁ : IsBlockEncoding U₁ A₁ α₁ η₁) (h₂ : IsBlockEncoding U₂ A₂ α₂ η₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    IsBlockEncoding (blockProd U₁ U₂) (A₁ * A₂) (α₁ * α₂) (α₁ * η₂ + α₂ * η₁ + η₁ * η₂) := by
  refine ⟨blockProd_unitary h₁.1 h₂.1, ?_⟩
  rw [zeroBlock_blockProd]
  set B₁ := (α₁ : ℂ) • zeroBlock U₁
  set B₂ := (α₂ : ℂ) • zeroBlock U₂
  have hB₁ : ‖B₁‖ ≤ α₁ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα₁]
    exact (mul_le_mul_of_nonneg_left (zeroBlock_norm_le_one h₁.1) hα₁).trans (by simp)
  have hB₂ : ‖B₂‖ ≤ α₂ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα₂]
    exact (mul_le_mul_of_nonneg_left (zeroBlock_norm_le_one h₂.1) hα₂).trans (by simp)
  have hη₁ : 0 ≤ η₁ := (norm_nonneg _).trans h₁.2
  have hη₂ : 0 ≤ η₂ := (norm_nonneg _).trans h₂.2
  have hsplit : A₁ * A₂ - ((α₁ * α₂ : ℝ) : ℂ) • (zeroBlock U₁ * zeroBlock U₂) =
      B₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ + (A₁ - B₁) * (A₂ - B₂) := by
    have hBB : ((α₁ * α₂ : ℝ) : ℂ) • (zeroBlock U₁ * zeroBlock U₂) = B₁ * B₂ := by
      simp only [B₁, B₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      push_cast
      rw [mul_comm (α₁ : ℂ) (α₂ : ℂ)]
    rw [hBB]
    simp only [mul_sub, sub_mul]
    abel
  calc ‖A₁ * A₂ - ((α₁ * α₂ : ℝ) : ℂ) • (zeroBlock U₁ * zeroBlock U₂)‖
      = ‖B₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ + (A₁ - B₁) * (A₂ - B₂)‖ := by rw [hsplit]
    _ ≤ ‖B₁ * (A₂ - B₂) + (A₁ - B₁) * B₂‖ + ‖(A₁ - B₁) * (A₂ - B₂)‖ := norm_add_le _ _
    _ ≤ ‖B₁ * (A₂ - B₂)‖ + ‖(A₁ - B₁) * B₂‖ + ‖(A₁ - B₁) * (A₂ - B₂)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖B₁‖ * ‖A₂ - B₂‖ + ‖A₁ - B₁‖ * ‖B₂‖ + ‖A₁ - B₁‖ * ‖A₂ - B₂‖ := by
        gcongr <;> exact norm_mul_le _ _
    _ ≤ α₁ * η₂ + η₁ * α₂ + η₁ * η₂ := by
        gcongr
        · exact h₂.2
        · exact h₁.2
        · exact h₁.2
        · exact h₂.2
    _ = α₁ * η₂ + α₂ * η₁ + η₁ * η₂ := by ring

/-! ## 6. Quantum Tests, Loss Operator (`eq:loss-operator`) & Uncertainty Floor -/

/-- A real-valued quantum test on a `d`-dimensional system: a finite POVM paired
    with real outcome values `val : X → ℝ` (`app_measurement.tex` L20–32). -/
structure QuantumTest (d : Type) [Fintype d] [DecidableEq d] where
  X : Type
  instFintype : Fintype X
  instDecidableEq : DecidableEq X
  povm : @POVM X d instFintype _ _
  val : X → ℝ

attribute [instance] QuantumTest.instFintype QuantumTest.instDecidableEq

namespace QuantumTest

variable {d : Type} [Fintype d] [DecidableEq d]

/-- First moment operator `R = ∑_a a E_a`. -/
def R (T : QuantumTest d) : HermitianMat d ℂ :=
  ∑ a : T.X, T.val a • T.povm.mats a

/-- Second moment operator `D = ∑_a a^2 E_a`. -/
def D (T : QuantumTest d) : HermitianMat d ℂ :=
  ∑ a : T.X, (T.val a) ^ 2 • T.povm.mats a

/-- Mean outcome `m_ρ = Tr(ρ R)` on state `ρ`. -/
def testMean (T : QuantumTest d) (ρ : MState d) : ℝ :=
  ρ.exp_val T.R

/-- Outcome variance `Var_ρ(T) = Tr(ρ D) - m_ρ^2` on state `ρ`. -/
def testVar (T : QuantumTest d) (ρ : MState d) : ℝ :=
  ρ.exp_val T.D - (T.testMean ρ) ^ 2

/-- Moment inequality `R^2 ≤ D` (i.e. `D - R^2 = ∑_a (a I - R) E_a (a I - R) ≥ 0`,
    `app_measurement.tex` L24). -/
theorem test_D_ge_R_sq (T : QuantumTest d) : T.R ^ 2 ≤ T.D := by
  rw [HermitianMat.le_iff]
  have hsum_eq :
      (T.D - T.R ^ 2).mat =
        ∑ a : T.X,
          (((T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat)ᴴ *
            (T.povm.mats a).mat *
            ((T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat)) := by
    have hnorm : ∑ a : T.X, (T.povm.mats a).mat = (1 : Matrix d d ℂ) := by
      rw [← HermitianMat.mat_finset_sum, T.povm.normalized, HermitianMat.mat_one]
    have hRmat : ∑ a : T.X, (T.val a : ℂ) • (T.povm.mats a).mat = T.R.mat := by
      simp [R, HermitianMat.mat_finset_sum]
    have hDmat : ∑ a : T.X, ((T.val a : ℂ) ^ 2) • (T.povm.mats a).mat = T.D.mat := by
      simp only [D, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ext i j
      simp [Complex.real_smul]
    have hterm : ∀ a : T.X,
        (((T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat)ᴴ *
            (T.povm.mats a).mat *
            ((T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat)) =
          ((T.val a : ℂ) ^ 2) • (T.povm.mats a).mat -
          ((T.val a : ℂ) • (T.povm.mats a).mat) * T.R.mat -
          T.R.mat * ((T.val a : ℂ) • (T.povm.mats a).mat) +
          T.R.mat * (T.povm.mats a).mat * T.R.mat := by
      intro a
      have hconj : ((T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat)ᴴ =
          (T.val a : ℂ) • (1 : Matrix d d ℂ) - T.R.mat := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
      rw [hconj]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, sq, Matrix.mul_assoc]
      abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hDmat, hRmat, hnorm, Matrix.mul_one]
    rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq]
    abel
  rw [hsum_eq]
  refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun a _ => ?_
  have hEa : (T.povm.mats a).mat.PosSemidef := HermitianMat.zero_le_iff.mp (T.povm.nonneg a)
  exact hEa.conjTranspose_mul_mul_same ((T.val a : ℂ) • 1 - T.R.mat)

lemma povm_measure_eq_exp_val (T : QuantumTest d) (ρ : MState d) (a : T.X) :
    (T.povm.measure ρ a : ℝ) = ρ.exp_val (T.povm.mats a) := by
  change ⟪T.povm.mats a, ρ.M⟫ = ⟪ρ.M, T.povm.mats a⟫
  exact real_inner_comm _ _

lemma testMean_eq_sum (T : QuantumTest d) (ρ : MState d) :
    T.testMean ρ = ∑ a : T.X, (T.povm.measure ρ a : ℝ) * T.val a := by
  unfold testMean R
  rw [exp_val_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MState.exp_val_smul, mul_comm, povm_measure_eq_exp_val]

lemma testVar_eq_sum (T : QuantumTest d) (ρ : MState d) :
    T.testVar ρ = ∑ a : T.X, (T.povm.measure ρ a : ℝ) * (T.val a - T.testMean ρ) ^ 2 := by
  have hp : ∑ a : T.X, (T.povm.measure ρ a : ℝ) = 1 := by
    exact_mod_cast (T.povm.measure ρ).normalized
  have hD : ρ.exp_val T.D = ∑ a : T.X, (T.povm.measure ρ a : ℝ) * (T.val a) ^ 2 := by
    unfold D
    rw [exp_val_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MState.exp_val_smul, mul_comm, povm_measure_eq_exp_val]
  set μ := T.testMean ρ
  have hμ : ∑ a : T.X, (T.povm.measure ρ a : ℝ) * T.val a = μ := (T.testMean_eq_sum ρ).symm
  have hexp : ∀ a : T.X,
      (T.povm.measure ρ a : ℝ) * (T.val a - μ) ^ 2 =
        (T.povm.measure ρ a : ℝ) * (T.val a) ^ 2 -
        2 * μ * ((T.povm.measure ρ a : ℝ) * T.val a) +
        (T.povm.measure ρ a : ℝ) * μ ^ 2 := by
    intro a; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hμ, hp, one_mul, ← hD]
  unfold testVar
  ring

lemma testVar_nonneg (T : QuantumTest d) (ρ : MState d) : 0 ≤ T.testVar ρ := by
  rw [T.testVar_eq_sum]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (T.povm.measure ρ a).zero_le (sq_nonneg _)

end QuantumTest

/-- Total variance `V_ρ = ∑_i Var_ρ(T_i)` across a finite list of quantum tests. -/
def totalVar {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (ρ : MState d) : ℝ :=
  ∑ i : ι, (tests i).testVar ρ

lemma totalVar_nonneg {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (ρ : MState d) :
    0 ≤ totalVar tests ρ :=
  Finset.sum_nonneg fun i _ => (tests i).testVar_nonneg ρ

/-- Quadratic prediction-loss operator `Q(c) = ∑_i (D_i - 2 c_i R_i + c_i^2 I)`
    (`eq:loss-operator`). -/
def lossOp {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (c : ι → ℝ) : HermitianMat d ℂ :=
  ∑ i : ι, ((tests i).D - (2 * c i) • (tests i).R + ((c i) ^ 2) • (1 : HermitianMat d ℂ))

/-- Expected quadratic prediction loss `ℓ_ρ(c) = Tr(ρ Q(c))`. -/
def lossVal {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (ρ : MState d) (c : ι → ℝ) : ℝ :=
  ρ.exp_val (lossOp tests c)

/-- Bias-variance loss identity (`eq:loss-operator`):
    `Tr(ρ Q(c)) = V_ρ + ∑_i (m_{ρ, i} - c_i)^2`. -/
theorem loss_bias_variance {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (ρ : MState d) (c : ι → ℝ) :
    lossVal tests ρ c = totalVar tests ρ + ∑ i : ι, ((tests i).testMean ρ - c i) ^ 2 := by
  unfold lossVal lossOp totalVar
  rw [exp_val_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ρ.exp_val_add, ρ.exp_val_sub, ρ.exp_val_smul, ρ.exp_val_smul, ρ.exp_val_one]
  unfold QuantumTest.testVar QuantumTest.testMean
  ring

/-- Minimum eigenvalue `λ_min(H)` of a Hermitian matrix on a nonempty finite space. -/
def lambdaMin {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty H.H.eigenvalues

lemma lambdaMin_le_eigenvalues {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) (i : d) :
    lambdaMin H ≤ H.H.eigenvalues i :=
  Finset.inf'_le H.H.eigenvalues (Finset.mem_univ i)

lemma lambdaMin_smul_one_le {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) :
    lambdaMin H • (1 : HermitianMat d ℂ) ≤ H := by
  rw [HermitianMat.le_iff]
  have hspec := H.H.spectral_theorem
  set U := (H.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp H.H.eigenvectorUnitary.2
  have hdecomp : (H - lambdaMin H • (1 : HermitianMat d ℂ)).mat =
      U * Matrix.diagonal (fun i => ((H.H.eigenvalues i - lambdaMin H : ℝ) : ℂ)) * Uᴴ := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
    have hH : H.mat = U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * Uᴴ := by
      have h1 : H.mat = U * Matrix.diagonal (fun i => (H.H.eigenvalues i : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
      exact h1
    have hdiag_const :
        (lambdaMin H : ℝ) • (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (lambdaMin H : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    have hI : (lambdaMin H : ℝ) • (1 : Matrix d d ℂ) =
        U * Matrix.diagonal (fun _ => (lambdaMin H : ℂ)) * Uᴴ := by
      have hcomm : U * Matrix.diagonal (fun _ => (lambdaMin H : ℂ)) =
          (lambdaMin H : ℂ) • U := by
        ext i j
        simp [Matrix.mul_diagonal, mul_comm]
      rw [hcomm, Matrix.smul_mul, hUU]
      ext i j
      simp [Complex.real_smul]
    conv_lhs => rw [hH, hI]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdecomp]
  have hdiag : (Matrix.diagonal (fun i => ((H.H.eigenvalues i - lambdaMin H : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (lambdaMin_le_eigenvalues H i)
  exact hdiag.mul_mul_conjTranspose_same U

/-- Rayleigh-Ritz lower bound: `λ_min(H) ≤ Tr(ρ H)` for every mixed state `ρ`. -/
theorem lambdaMin_le_exp_val {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) (ρ : MState d) :
    lambdaMin H ≤ ρ.exp_val H := by
  have h := ρ.exp_val_le_exp_val (lambdaMin_smul_one_le H)
  simpa using h

/-- Rayleigh-Ritz attainment: there is a pure state `ρ` with `Tr(ρ H) = λ_min(H)`. -/
theorem exists_mstate_exp_val_eq_lambdaMin {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) :
    ∃ ρ : MState d, ρ.exp_val H = lambdaMin H := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H.H.eigenvalues
  let v := H.H.eigenvectorBasis i₀
  have hv_norm : ∑ x : d, ‖v.ofLp x‖ ^ 2 = 1 := by
    have h1 := v.norm_sq_eq
    have hunit : ‖v‖ = 1 := H.H.eigenvectorBasis.orthonormal.1 i₀
    rw [hunit, one_pow] at h1
    exact h1.symm
  let ψ : Ket d := ⟨v.ofLp, hv_norm⟩
  refine ⟨MState.pure ψ, ?_⟩
  unfold lambdaMin
  rw [hi₀]
  have hv_eig : H.mat *ᵥ v.ofLp = (H.H.eigenvalues i₀ : ℂ) • v.ofLp := by
    simpa [v] using H.H.mulVec_eigenvectorBasis i₀
  have htr : ((MState.pure ψ).m * H.mat).trace = (H.H.eigenvalues i₀ : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply, ψ]
    have hswap :
        ∑ i : d, ∑ j : d, v.ofLp i * star (v.ofLp j) * H.mat j i =
          ∑ j : d, star (v.ofLp j) * (∑ i : d, H.mat j i * v.ofLp i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    change ∑ i : d, ∑ j : d, v.ofLp i * star (v.ofLp j) * H.mat j i = _
    rw [hswap]
    have hvec : ∀ j : d, ∑ i : d, H.mat j i * v.ofLp i = (H.H.eigenvalues i₀ : ℂ) * v.ofLp j := by
      intro j
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig j
    simp_rw [hvec]
    have hpull :
        ∑ j : d, star (v.ofLp j) * ((H.H.eigenvalues i₀ : ℂ) * v.ofLp j) =
          (H.H.eigenvalues i₀ : ℂ) * ∑ j : d, ((‖v.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show star (v.ofLp j) * ((H.H.eigenvalues i₀ : ℂ) * v.ofLp j) =
          (H.H.eigenvalues i₀ : ℂ) * (v.ofLp j * star (v.ofLp j)) by ring]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpull, ← Complex.ofReal_sum, hv_norm]
    simp
  change RCLike.re (((MState.pure ψ).M.mat * H.mat).trace) = H.H.eigenvalues i₀
  rw [MState.mat_M, htr]
  simp

/-- Rayleigh-Ritz variational characterization: `λ_min(H) = inf_ρ Tr(ρ H)`. -/
theorem lambdaMin_eq_sInf_exp_val {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : HermitianMat d ℂ) :
    lambdaMin H = sInf (Set.range fun ρ : MState d => ρ.exp_val H) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_mstate_exp_val_eq_lambdaMin H
  have hne : (Set.range fun ρ : MState d => ρ.exp_val H).Nonempty := ⟨ρ₀.exp_val H, ρ₀, rfl⟩
  have hbdd : BddBelow (Set.range fun ρ : MState d => ρ.exp_val H) :=
    ⟨lambdaMin H, by rintro _ ⟨ρ, rfl⟩; exact lambdaMin_le_exp_val H ρ⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hne (by rintro _ ⟨ρ, rfl⟩; exact lambdaMin_le_exp_val H ρ)
  · rw [← hρ₀]
    exact csInf_le hbdd ⟨ρ₀, rfl⟩

/-- Uncertainty floor `v = inf_τ V_τ` across all quantum states `τ : MState d`. -/
def minVariance {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) : ℝ :=
  sInf (Set.range (totalVar tests))

lemma minVariance_le_totalVar {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (tests : ι → QuantumTest d) (ρ : MState d) :
    minVariance tests ≤ totalVar tests ρ := by
  have hbdd : BddBelow (Set.range (totalVar tests)) :=
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact totalVar_nonneg tests τ⟩
  exact csInf_le hbdd ⟨ρ, rfl⟩

/-- Minimax uncertainty floor identity (`app_measurement.tex` L32):
    `v = inf_τ V_τ = inf_c λ_min(Q(c))`. -/
theorem minVariance_eq_inf_lambdaMin {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {ι : Type*} [Fintype ι] (tests : ι → QuantumTest d) :
    minVariance tests = sInf (Set.range fun c : ι → ℝ => lambdaMin (lossOp tests c)) := by
  have hne_V : (Set.range (totalVar tests)).Nonempty :=
    ⟨totalVar tests MState.uniform, MState.uniform, rfl⟩
  have hne_L : (Set.range fun c : ι → ℝ => lambdaMin (lossOp tests c)).Nonempty :=
    ⟨lambdaMin (lossOp tests 0), 0, rfl⟩
  have hbdd_V : BddBelow (Set.range (totalVar tests)) :=
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact totalVar_nonneg tests τ⟩
  have hbdd_L : BddBelow (Set.range fun c : ι → ℝ => lambdaMin (lossOp tests c)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    dsimp only
    obtain ⟨τ, hτ⟩ := exists_mstate_exp_val_eq_lambdaMin (lossOp tests c)
    rw [← hτ]
    change 0 ≤ lossVal tests τ c
    rw [loss_bias_variance]
    exact add_nonneg (totalVar_nonneg tests τ) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_L ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_mstate_exp_val_eq_lambdaMin (lossOp tests c)
    calc minVariance tests
        ≤ totalVar tests τ := minVariance_le_totalVar tests τ
      _ ≤ totalVar tests τ + ∑ i : ι, ((tests i).testMean τ - c i) ^ 2 :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ = lossVal tests τ c := (loss_bias_variance tests τ c).symm
      _ = lambdaMin (lossOp tests c) := hτ
  · refine le_csInf hne_V ?_
    rintro _ ⟨τ, rfl⟩
    let c₀ : ι → ℝ := fun i => (tests i).testMean τ
    have hle : lambdaMin (lossOp tests c₀) ≤ totalVar tests τ := by
      calc lambdaMin (lossOp tests c₀)
          ≤ lossVal tests τ c₀ := lambdaMin_le_exp_val (lossOp tests c₀) τ
        _ = totalVar tests τ + ∑ i : ι, ((tests i).testMean τ - c₀ i) ^ 2 :=
            loss_bias_variance tests τ c₀
        _ = totalVar tests τ := by simp [c₀]
    exact (csInf_le hbdd_L ⟨c₀, rfl⟩).trans hle

/-- Fundamental loss-drift inequality (`app_measurement.tex` L34):
    `‖m_τ - m_ω‖^2 ≤ V_ω - v + ℓ_τ(m_ω) - ℓ_ω(m_ω)`. -/
theorem drift_le_var_gap_add_loss_diff {d : Type} [Fintype d] [DecidableEq d]
    {ι : Type*} [Fintype ι] (tests : ι → QuantumTest d) (ω τ : MState d) :
    let b : ι → ℝ := fun i => (tests i).testMean ω
    ∑ i : ι, ((tests i).testMean τ - b i) ^ 2 ≤
      totalVar tests ω - minVariance tests + lossVal tests τ b - lossVal tests ω b := by
  intro b
  have hτ := loss_bias_variance tests τ b
  have hω := loss_bias_variance tests ω b
  have hω0 : ∑ i : ι, ((tests i).testMean ω - b i) ^ 2 = 0 := by simp [b]
  have hv := minVariance_le_totalVar tests τ
  linarith

end WUP.Foundations
