import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Basic
import QuantumInfo.States.Pure.Qubit
import QuantumInfo.States.Mixed.MState
import QuantumInfo.Measurements.POVM
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# WUP Environment Smoke Test

Exercises key Lean 4.35.0 / Mathlib v4.35.0 / QuantumInfo APIs needed for
formalizing *What Uncertainty Protects*:
1. Complex matrices, traces, cyclicity, Kronecker products
2. Hermitian matrices, eigenvalues, positive semidefiniteness
3. L2 operator norm (`Matrix.Norms.L2Operator`) and trace norm
4. Inner products on `EuclideanSpace ℂ n` and `HermitianMat`
5. `Finset` sums, discrete expectation / variance bias-variance identity
6. Real `exp` / `log` inequalities
7. `QuantumInfo` mixed states (`MState`), `POVM`, and single-qubit Paulis (`Qubit.X/Y/Z`)
-/

noncomputable section

namespace WUP.Smoke

open BigOperators Matrix
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-- Trace cyclicity on complex matrices (`Matrix.trace_mul_comm`). -/
theorem trace_mul_comm_complex {n : Type} [Fintype n]
    (A B : Matrix n n ℂ) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

/-- Trace of a Kronecker product factors (`Matrix.trace_kronecker`). -/
theorem trace_kronecker_complex {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

/-- Eigenvalues of a positive semidefinite complex matrix are nonnegative. -/
theorem psd_eigenvalues_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    0 ≤ hA.isHermitian.eigenvalues i :=
  hA.eigenvalues_nonneg i

open scoped Matrix.Norms.L2Operator in
/-- L2 operator norm submultiplicativity on complex matrices (`Matrix.Norms.L2Operator`). -/
theorem l2_op_norm_mul_le {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_mul_le A B

/-- Cauchy-Schwarz in `EuclideanSpace ℂ n`. -/
theorem inner_cauchy_schwarz {n : Type} [Fintype n]
    (u v : EuclideanSpace ℂ n) :
    ‖@inner ℂ _ _ u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm u v

/-- Elementary finite-sum bias-variance identity (Eq. (1) in *What Uncertainty Protects*):
    `∑ p_i (a_i - c)^2 = ∑ p_i (a_i - μ)^2 + (μ - c)^2` when `∑ p_i = 1` and `μ = ∑ p_i a_i`. -/
theorem finite_bias_variance {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (c : ℝ)
    (hp : ∑ i ∈ s, p i = 1) :
    let μ := ∑ i ∈ s, p i * a i
    ∑ i ∈ s, p i * (a i - c) ^ 2 =
      ∑ i ∈ s, p i * (a i - μ) ^ 2 + (μ - c) ^ 2 := by
  intro μ
  have h1 : ∀ i ∈ s, p i * (a i - c) ^ 2 =
      p i * (a i - μ) ^ 2 + 2 * (μ - c) * (p i * a i - p i * μ) + p i * (μ - c) ^ 2 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : ∑ i ∈ s, 2 * (μ - c) * (p i * a i - p i * μ) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    have hμ : ∑ i ∈ s, p i * a i = μ := rfl
    rw [hμ, sub_self, mul_zero]
  have hconst : ∑ i ∈ s, p i * (μ - c) ^ 2 = (μ - c) ^ 2 := by
    rw [← Finset.sum_mul, hp, one_mul]
  rw [hcross, hconst, add_zero]

/-- Elementary real `exp` / `log` inequality: `1 + x ≤ exp x` and `log y ≤ y - 1`. -/
theorem exp_log_bounds (x y : ℝ) (hy : 0 < y) :
    x + 1 ≤ Real.exp x ∧ Real.log y ≤ y - 1 :=
  ⟨Real.add_one_le_exp x, Real.log_le_sub_one_of_pos hy⟩

/-- Discrete `PMF` probabilities are bounded above by `1`. -/
theorem pmf_apply_le_one {α : Type*} (p : PMF α) (a : α) : p a ≤ 1 :=
  PMF.coe_le_one p a

/-- `QuantumInfo` mixed state trace and positivity smoke check. -/
theorem mstate_trace_and_nonneg {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 ≤ ρ.M ∧ ρ.M.trace = 1 :=
  ⟨ρ.nonneg, ρ.tr⟩

/-- `QuantumInfo` POVM probabilities sum to 1 (via `M.measure ρ`). -/
theorem povm_measure_sum_one {X d : Type} [Fintype X] [Fintype d] [DecidableEq d] [DecidableEq X]
    (M : POVM X d) (ρ : MState d) :
    ∑ x : X, (M.measure ρ x : ℝ) = 1 := by
  exact_mod_cast (M.measure ρ).normalized

/-- `QuantumInfo` single-qubit Pauli anticommutation: `X * Z = -(Z * X)`. -/
theorem pauli_XZ_anticomm :
    (Qubit.X : Matrix Qubit Qubit ℂ) * (Qubit.Z : Matrix Qubit Qubit ℂ) =
      -((Qubit.Z : Matrix Qubit Qubit ℂ) * (Qubit.X : Matrix Qubit Qubit ℂ)) := by
  have h := Qubit.Z_X_anticomm
  have h' : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.X = -(Qubit.X * Qubit.Z) := by
    simpa [Matrix.mul_assoc] using congrArg Subtype.val h
  rw [h', neg_neg]

/-- `QuantumInfo` trace norm of zero is zero. -/
theorem trace_norm_zero_smoke {d : Type} [Fintype d] :
    Matrix.traceNorm (0 : Matrix d d ℂ) = 0 :=
  Matrix.traceNorm_zero

end WUP.Smoke
