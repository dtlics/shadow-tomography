import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.CountSketch
import WUP.GeneralTomography.GatesCore
import WUP.PauliTomography.Core
import QuantumInfo.Entropy.SSA

/-!
# Pauli Tomography: Two-Copy Empirical Square (Prop. E.4) & Gate Compilation (App. G.2)

Formalizes Proposition E.4 (`prop:pair-nocap`, `app_full_pair.tex`) and Appendix G.2
(`subsec:pauli-proof`, `app_pauli_gates.tex:39–78`) of *What Uncertainty Protects*
on genuine `pauliMat`, `pauliHerm`, `pauliCommMatrix`, `MState`, `POVM`, `unitaryEvol`,
`weakMeasH`, `hashedSlotHam`, `holevoInfo`, `CliffordTGate`, `evalCliffordTWord`, and
`SolovayKitaevSpec` objects:

1. **Two-copy Pauli test operators (`app_full_pair.tex:16–27`):**
   - `pairTestOp P = (1/4)(P ⊗ I + I ⊗ P)` on `ρ ⊗ᴹ ρ` and `singleTestOp P = (1/2) P` on `ρ`.
   - Proves `‖R_i‖ ≤ 1/2`, exact empirical square `R_i^2 = (1/8)(I + P_i ⊗ P_i)`, exact mean
     `(1/2) Tr(ρ P_i)`, exact second moment `(1 + μ_i^2)/8`, and exact variance `(1 - μ_i^2)/8 ≤ 1/4`.
2. **Two-register central-Pauli sector dephasing Holevo bound (`app_full_pair.tex:28–30`):**
   - Algebraic Pauli word group `pauliWord P v`, central kernel `ker(Γ)` (`rank_{F_2}(Γ) = 2 d`),
     joint sector projectors `Π_s`, two-register dephasing channel `dephaseTwoReg P` preserving
     all `InPairPauliSubalg P` expectations, and exact Holevo bound `≤ 4 d ln 2` (and `≤ 2 d ln 2`
     on one register) via subspace-rank entropy bound + `qMutualInfo_strong_subadditivity`.
3. **Proposition E.4 building blocks (`app_full_pair.tex:6–56`):**
   - Verification Bell comparison charge `bellCharge`, rescaled ratio bias `rescaled_verification_bias_bound`
     (`eq:ratio-charge`), deterministic training/verification sign-agreement voting costs
     (`pair_nocap_deterministic_vote_costs`), wrong-vote & expected-miss bounds (`(m + D)/32` and
     `6 ν e^{-128 ν} ≤ 2^{-100 ν}`), two-copy retry tree copy cap `< 9 N ν^3`, canonical
     `PairNoCapParams` (`exists_pairNoCapParams`, `pairNoCapParams_rank_div`), weighted voting failure
     (`weighted_voting_failure_le`), retry-tree miss-fraction recursion (`pair_nocap_retry_tree_miss_bounds`),
     and coordinatewise median amplification (`pauli_median_amplification`).
4. **Appendix G.2 Pauli Gate Compilation & Finite-Precision Synthesis (`app_pauli_gates.tex:39–78`):**
   - Exact Clifford+`R_z` parity-ladder decomposition of every Pauli rotation, Taylor entry
     approximation, Clifford+T pulse compilation (`first_order_trotter_pauli_bound` + `lem_app_synthesis`)
     for both `weakMeasH` and `hashedSlotHam`, rational field & `psi`-coin bounds, `≤ 2n` live qubit
     budget, and end-to-end `pauli_run_compiled_of_ideal` via `adaptive_record_tv_telescope` and
     `lem_median_amp_coordwise`.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Two-Copy Pauli Test Operators (`app_full_pair.tex:16–27`) -/

section TwoCopyTests

/-- Bundled Kronecker product of Hermitian matrices. -/
def kronH {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) : HermitianMat (d₁ × d₂) ℂ :=
  ⟨A.mat ⊗ₖ B.mat, by
    change (A.mat ⊗ₖ B.mat)ᴴ = A.mat ⊗ₖ B.mat
    rw [Matrix.conjTranspose_kronecker, A.H.eq, B.H.eq]⟩

lemma kronH_mat {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) : (kronH A B).mat = A.mat ⊗ₖ B.mat := rfl

private lemma real_smul_eq_complex_smul {ι κ : Type*} (r : ℝ) (M : Matrix ι κ ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- The trace of a product of two Hermitian matrices is real. -/
lemma trace_mul_herm_im_zero {d : Type*} [Fintype d] {X Y : Matrix d d ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : ((X * Y).trace).im = 0 := by
  have h : star ((X * Y).trace) = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

lemma exp_val_eq_re_trace {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (T : HermitianMat d ℂ) :
    ρ.exp_val T = RCLike.re ((ρ.m * T.mat).trace) := rfl

/-- Expectation of a Kronecker product on a product state factorizes. -/
theorem exp_val_prod_kronH {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ : MState d₁) (σ : MState d₂) (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (ρ ⊗ᴹ σ).exp_val (kronH A B) = ρ.exp_val A * σ.exp_val B := by
  rw [exp_val_eq_re_trace, exp_val_eq_re_trace, exp_val_eq_re_trace]
  have hm : (ρ ⊗ᴹ σ).m = ρ.m ⊗ₖ σ.m := rfl
  rw [kronH_mat, hm, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have h1 : ((ρ.m * A.mat).trace).im = 0 := trace_mul_herm_im_zero ρ.Hermitian A.H
  have h2 : ((σ.m * B.mat).trace).im = 0 := trace_mul_herm_im_zero σ.Hermitian B.H
  simp only [RCLike.re_to_complex, Complex.mul_re, h1, h2, mul_zero, sub_zero]

/-- A Pauli expectation has square at most one. -/
lemma pauli_exp_val_sq_le_one {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    (ρ.exp_val (pauliHerm P)) ^ 2 ≤ 1 := by
  have h := (pauli_anticomm_uncertainty (fun _ : Fin 1 => P)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)).2 ρ
  simpa using h

/-- Single-copy Pauli test operator `R'_i = (1 / 2) P_i` (`app_full_pair.tex:20`). -/
def singleTestOp {n : ℕ} (P : PauliString n) : HermitianMat (QubitVec n) ℂ :=
  (1 / 2 : ℝ) • pauliHerm P

/-- Two-copy Pauli test operator `R_i = (1 / 4) (P_i ⊗ I + I ⊗ P_i)` on `ρ ⊗ᴹ ρ`
    (`app_full_pair.tex:19`). -/
def pairTestOp {n : ℕ} (P : PauliString n) : HermitianMat (QubitVec n × QubitVec n) ℂ :=
  (1 / 4 : ℝ) • (kronH (pauliHerm P) 1 + kronH 1 (pauliHerm P))

lemma singleTestOp_mat {n : ℕ} (P : PauliString n) :
    (singleTestOp P).mat = ((1 / 2 : ℝ) : ℂ) • pauliMat P := by
  rw [singleTestOp, HermitianMat.mat_smul, pauliHerm_mat, real_smul_eq_complex_smul]

lemma pairTestOp_mat {n : ℕ} (P : PauliString n) :
    (pairTestOp P).mat =
      ((1 / 4 : ℝ) : ℂ) • ((pauliMat P ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) +
        ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat P)) := by
  rw [pairTestOp, HermitianMat.mat_smul, HermitianMat.mat_add, kronH_mat, kronH_mat,
    pauliHerm_mat, HermitianMat.mat_one, real_smul_eq_complex_smul]

/-- Exact empirical square identity (`app_full_pair.tex:22`):
    `R_i^2 = (1 / 8) (I ⊗ I + P_i ⊗ P_i)`. -/
theorem pairTestOp_sq_mat {n : ℕ} (P : PauliString n) :
    (pairTestOp P).mat * (pairTestOp P).mat =
      ((1 / 8 : ℝ) : ℂ) • ((1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) +
        (pauliMat P ⊗ₖ pauliMat P)) := by
  set A : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ :=
    pauliMat P ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
  set B : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ :=
    (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat P
  have hAA : A * A = 1 := by
    simp only [A]; rw [← Matrix.mul_kronecker_mul, pauliMat_sq_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hBB : B * B = 1 := by
    simp only [B]; rw [← Matrix.mul_kronecker_mul, pauliMat_sq_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hAB : A * B = pauliMat P ⊗ₖ pauliMat P := by
    simp only [A, B]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hBA : B * A = pauliMat P ⊗ₖ pauliMat P := by
    simp only [A, B]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [pairTestOp_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, hAA, hAB, hBA, hBB]
  have h2 : (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) +
      (pauliMat P ⊗ₖ pauliMat P) + ((pauliMat P ⊗ₖ pauliMat P) + 1) =
      (2 : ℂ) • (1 + (pauliMat P ⊗ₖ pauliMat P)) := by
    rw [two_smul]; abel
  rw [h2, smul_smul]
  congr 1
  push_cast; norm_num

/-- `R_i^2 = (1/8)(I + P_i ⊗ P_i)` as Hermitian matrices. -/
theorem pairTestOp_sq {n : ℕ} (P : PauliString n) :
    pairTestOp P ^ 2 = (1 / 8 : ℝ) • (1 + kronH (pauliHerm P) (pauliHerm P)) := by
  apply Subtype.ext
  change (pairTestOp P ^ 2).mat = ((1 / 8 : ℝ) • (1 + kronH (pauliHerm P) (pauliHerm P))).mat
  rw [HermitianMat.mat_pow, sq, pairTestOp_sq_mat, HermitianMat.mat_smul, HermitianMat.mat_add,
    HermitianMat.mat_one, kronH_mat, pauliHerm_mat, real_smul_eq_complex_smul]

theorem singleTestOp_sq {n : ℕ} (P : PauliString n) :
    singleTestOp P ^ 2 = (1 / 4 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) := by
  apply Subtype.ext
  change (singleTestOp P ^ 2).mat = ((1 / 4 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ)).mat
  rw [HermitianMat.mat_pow, sq, singleTestOp_mat, HermitianMat.mat_smul, HermitianMat.mat_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMat_sq_one, real_smul_eq_complex_smul]
  congr 1; push_cast; norm_num

/-- Kronecker product of unitary matrices is unitary. -/
lemma kronecker_mem_unitary {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    {U : Matrix d₁ d₁ ℂ} {V : Matrix d₂ d₂ ℂ}
    (hU : U ∈ Matrix.unitaryGroup d₁ ℂ) (hV : V ∈ Matrix.unitaryGroup d₂ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (d₁ × d₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  have hU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hV' : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  rw [hU', hV', Matrix.one_kronecker_one]

/-- Operator norm bound `‖R'_i‖ ≤ 1/2`. -/
theorem singleTestOp_opNorm_le {n : ℕ} (P : PauliString n) :
    ‖(singleTestOp P).mat‖ ≤ 1 / 2 := by
  rw [singleTestOp_mat, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hp : ‖pauliMat P‖ ≤ 1 := unitary_l2_opNorm_le_one (pauliMat_unitary P)
  linarith

/-- Operator norm bound `‖R_i‖ ≤ 1/2` (`app_full_pair.tex:19`). -/
theorem pairTestOp_opNorm_le {n : ℕ} (P : PauliString n) :
    ‖(pairTestOp P).mat‖ ≤ 1 / 2 := by
  rw [pairTestOp_mat, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h1 : ‖pauliMat P ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ ≤ 1 :=
    unitary_l2_opNorm_le_one (kronecker_mem_unitary (pauliMat_unitary P) (Submonoid.one_mem _))
  have h2 : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat P‖ ≤ 1 :=
    unitary_l2_opNorm_le_one (kronecker_mem_unitary (Submonoid.one_mem _) (pauliMat_unitary P))
  have htri := norm_add_le (pauliMat P ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
    ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat P)
  linarith

/-- Exact mean of `singleTestOp P`: `Tr(ρ (P/2)) = (1/2) Tr(ρ P)`. -/
theorem singleTestOp_exp_val {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    ρ.exp_val (singleTestOp P) = (1 / 2 : ℝ) * ρ.exp_val (pauliHerm P) := by
  rw [singleTestOp, MState.exp_val_smul]

/-- Exact mean of `pairTestOp P` on `ρ ⊗ᴹ ρ`: `Tr((ρ ⊗ ρ) R_i) = (1/2) Tr(ρ P_i)`
    (`app_full_pair.tex:26`). -/
theorem pairTestOp_exp_val {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    (ρ ⊗ᴹ ρ).exp_val (pairTestOp P) = (1 / 2 : ℝ) * ρ.exp_val (pauliHerm P) := by
  rw [pairTestOp, MState.exp_val_smul, MState.exp_val_add, exp_val_prod_kronH, exp_val_prod_kronH,
    MState.exp_val_one]
  ring

/-- Exact second moment of `pairTestOp P` on `ρ ⊗ᴹ ρ`:
    `Tr((ρ ⊗ ρ) R_i^2) = (1 + Tr(ρ P_i)^2) / 8` (`app_full_pair.tex:22`). -/
theorem pairTestOp_sq_exp_val {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    (ρ ⊗ᴹ ρ).exp_val (pairTestOp P ^ 2) = (1 + (ρ.exp_val (pauliHerm P)) ^ 2) / 8 := by
  rw [pairTestOp_sq, MState.exp_val_smul, MState.exp_val_add, MState.exp_val_one, exp_val_prod_kronH]
  ring

/-- Exact variance of `pairTestOp P` on `ρ ⊗ᴹ ρ`:
    `Var_{ρ ⊗ ρ}(R_i) = (1 - μ_i^2) / 8` (`app_full_pair.tex:26`). -/
theorem pairTestOp_var {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    (ρ ⊗ᴹ ρ).exp_val (pairTestOp P ^ 2) - ((ρ ⊗ᴹ ρ).exp_val (pairTestOp P)) ^ 2 =
      (1 - (ρ.exp_val (pauliHerm P)) ^ 2) / 8 := by
  rw [pairTestOp_sq_exp_val, pairTestOp_exp_val]; ring

theorem singleTestOp_sq_exp_val {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    ρ.exp_val (singleTestOp P ^ 2) = 1 / 4 := by
  rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one]; norm_num

theorem singleTestOp_var {n : ℕ} (ρ : MState (QubitVec n)) (P : PauliString n) :
    ρ.exp_val (singleTestOp P ^ 2) - (ρ.exp_val (singleTestOp P)) ^ 2 =
      (1 - (ρ.exp_val (pauliHerm P)) ^ 2) / 4 := by
  rw [singleTestOp_sq_exp_val, singleTestOp_exp_val]; ring

/-- Total input variance and second-moment bounds on both turns (`app_full_pair.tex:26`):
    the two-copy training turn (`R_i`) and the single-copy verification turn (`R'_i`) have
    identical means `b_i = μ_i / 2`, total input variance `≤ m / 4`, and total second moment `≤ m / 4`. -/
theorem pairTestOp_sum_var_le {n m : ℕ} (ρ : MState (QubitVec n)) (P : Fin m → PauliString n) :
    (∀ i : Fin m, (ρ ⊗ᴹ ρ).exp_val (pairTestOp (P i)) = ρ.exp_val (singleTestOp (P i))) ∧
    (∑ i : Fin m, ((ρ ⊗ᴹ ρ).exp_val (pairTestOp (P i) ^ 2) -
        ((ρ ⊗ᴹ ρ).exp_val (pairTestOp (P i))) ^ 2)) ≤ (m : ℝ) / 4 ∧
    (∑ i : Fin m, (ρ.exp_val (singleTestOp (P i) ^ 2) -
        (ρ.exp_val (singleTestOp (P i))) ^ 2)) ≤ (m : ℝ) / 4 ∧
    (∑ i : Fin m, (ρ ⊗ᴹ ρ).exp_val (pairTestOp (P i) ^ 2)) ≤ (m : ℝ) / 4 ∧
    (∑ i : Fin m, ρ.exp_val (singleTestOp (P i) ^ 2)) ≤ (m : ℝ) / 4 := by
  have hμ := fun i : Fin m => pauli_exp_val_sq_le_one ρ (P i)
  have hconst : ∑ _i : Fin m, (1 / 4 : ℝ) = (m : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨fun i => by rw [pairTestOp_exp_val, singleTestOp_exp_val], ?_, ?_, ?_, ?_⟩
  · rw [← hconst]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pairTestOp_var]; nlinarith [sq_nonneg (ρ.exp_val (pauliHerm (P i)))]
  · rw [← hconst]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [singleTestOp_var]; nlinarith [sq_nonneg (ρ.exp_val (pauliHerm (P i)))]
  · rw [← hconst]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pairTestOp_sq_exp_val]; linarith [hμ i]
  · rw [← hconst]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [singleTestOp_sq_exp_val]

end TwoCopyTests

/-! ## Section 2: Two-Register Central-Pauli Sector Dephasing Holevo Bound (`app_full_pair.tex:28–30`) -/

section CentralPauliDephasing

private def mkHermMat {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : A.IsHermitian) : HermitianMat d ℂ :=
  ⟨A, hA⟩

private lemma mkHermMat_mat {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    (mkHermMat A hA).mat = A := rfl

private lemma kron_isHermitian {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

/-! ### Pauli Group Multiplication and Commutation Algebra (extending `WUP.PauliTomography.Core`) -/

/-- Scalar phase `c ∈ {±1, ±i}` such that `pauli1Mat p * pauli1Mat q = c • pauli1Mat (pauli1Mul p q)`. -/
def pauli1Phase (p q : Pauli1) : ℂ := pauli1MulPhase p q

lemma pauli1Mat_mul_eq_phase (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q = pauli1Phase p q • pauli1Mat (pauli1Mul p q) :=
  pauli1Mat_mul_eq p q

lemma norm_pauli1Phase (p q : Pauli1) : ‖pauli1Phase p q‖ = 1 :=
  pauli1MulPhase_norm p q

lemma pauli1Symplectic_pauli1Mul_left (p q r : Pauli1) :
    pauli1Symplectic (pauli1Mul p q) r = pauli1Symplectic p r + pauli1Symplectic q r := by
  cases p <;> cases q <;> cases r <;> decide

/-- Phase factor `∏_i pauli1Phase (P i) (Q i)` for `pauliMat P * pauliMat Q`. -/
def pauliPhase {n : ℕ} (P Q : PauliString n) : ℂ := pauliMulPhase P Q

lemma norm_pauliPhase {n : ℕ} (P Q : PauliString n) : ‖pauliPhase P Q‖ = 1 :=
  pauliMulPhase_norm P Q

lemma pauliMat_mul_eq_phase {n : ℕ} (P Q : PauliString n) :
    pauliMat P * pauliMat Q = pauliPhase P Q • pauliMat (pauliMul P Q) :=
  pauliMat_mul_eq P Q

lemma pauliMul_one_left {n : ℕ} (P : PauliString n) : pauliMul (fun _ => .I) P = P :=
  pauliMul_id_left P

lemma pauliMul_one_right {n : ℕ} (P : PauliString n) : pauliMul P (fun _ => .I) = P :=
  pauliMul_id_right P

lemma pauliMat_one_str {n : ℕ} : pauliMat (fun _ : Fin n => Pauli1.I) = 1 := by
  ext x y
  rw [pauliMat_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by simp [pauli1Mat]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauli1Mat, hi])

/-- Pauli string generated by exponent vector `v : Fin M → ZMod 2` from list `P : Fin M → PauliString n`. -/
def pauliWord {n : ℕ} : ∀ {M : ℕ}, (Fin M → PauliString n) → (Fin M → ZMod 2) → PauliString n
  | 0, _, _ => fun _ => .I
  | M + 1, P, v =>
      let rest := pauliWord (fun i : Fin M => P i.castSucc) (fun i : Fin M => v i.castSucc)
      if v (Fin.last M) = 1 then pauliMul rest (P (Fin.last M)) else rest

lemma pauliWord_zero {n : ℕ} : ∀ {M : ℕ} (P : Fin M → PauliString n),
    pauliWord P 0 = (fun _ => .I)
  | 0, _ => rfl
  | M + 1, P => by
      dsimp only [pauliWord, Pi.zero_apply]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte]
      exact pauliWord_zero (fun i : Fin M => P i.castSucc)

lemma pauliWord_single {n : ℕ} : ∀ {M : ℕ} (P : Fin M → PauliString n) (j : Fin M),
    pauliWord P (Pi.single j 1) = P j
  | 0, _, j => Fin.elim0 j
  | M + 1, P, j => by
      dsimp only [pauliWord]
      refine Fin.lastCases ?_ ?_ j
      · simp only [Pi.single_eq_same, ↓reduceIte]
        have hzero : (fun i : Fin M => (Pi.single (Fin.last M) (1 : ZMod 2) : Fin (M + 1) → ZMod 2) i.castSucc) = 0 := by
          funext i; exact Pi.single_eq_of_ne (Fin.castSucc_ne_last i) 1
        rw [hzero, pauliWord_zero, pauliMul_one_left]
      · intro j'
        have hne : Fin.last M ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
        rw [Pi.single_eq_of_ne hne 1]
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [h01, ↓reduceIte]
        have hsing : (fun i : Fin M => (Pi.single j'.castSucc (1 : ZMod 2) : Fin (M + 1) → ZMod 2) i.castSucc) = Pi.single j' 1 := by
          funext i
          by_cases h : i = j'
          · subst h; simp
          · have h' : i.castSucc ≠ j'.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
            rw [Pi.single_eq_of_ne h' 1, Pi.single_eq_of_ne h 1]
        rw [hsing]
        exact pauliWord_single (fun i : Fin M => P i.castSucc) j'

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := x.val_lt
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h | h
  · left; exact (ZMod.val_eq_zero x).mp h
  · right; rw [← ZMod.natCast_zmod_val x, h]; rfl

lemma pauliWord_add {n : ℕ} : ∀ {M : ℕ} (P : Fin M → PauliString n) (u v : Fin M → ZMod 2),
    pauliWord P (u + v) = pauliMul (pauliWord P u) (pauliWord P v)
  | 0, _, _, _ => (pauliMul_one_left _).symm
  | M + 1, P, u, v => by
      dsimp only [pauliWord, Pi.add_apply]
      have ih : pauliWord (fun i : Fin M => P i.castSucc) (fun i : Fin M => u i.castSucc + v i.castSucc) =
          pauliMul (pauliWord (fun i : Fin M => P i.castSucc) (fun i : Fin M => u i.castSucc))
            (pauliWord (fun i : Fin M => P i.castSucc) (fun i : Fin M => v i.castSucc)) :=
        pauliWord_add (fun i : Fin M => P i.castSucc)
          (fun i : Fin M => u i.castSucc) (fun i : Fin M => v i.castSucc)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases zmod2_cases (u (Fin.last M)) with hu | hu <;>
        rcases zmod2_cases (v (Fin.last M)) with hv | hv
      · simp only [hu, hv, add_zero, h01, ↓reduceIte]; exact ih
      · simp only [hu, hv, zero_add, h01, ↓reduceIte]; rw [ih, pauliMul_assoc]
      · simp only [hu, hv, add_zero, h01, ↓reduceIte]
        rw [ih, pauliMul_assoc, pauliMul_comm _ (P (Fin.last M)), ← pauliMul_assoc]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [hu, hv, h11, h01, ↓reduceIte]
        rw [ih, pauliMul_assoc, ← pauliMul_assoc (P (Fin.last M)), pauliMul_comm (P (Fin.last M)),
          pauliMul_assoc, pauliMul_self, pauliMul_id_right]

lemma pauliSymplectic_pauliWord_left {n : ℕ} :
    ∀ {M : ℕ} (P : Fin M → PauliString n) (v : Fin M → ZMod 2) (Q : PauliString n),
      pauliSymplectic (pauliWord P v) Q = ∑ i : Fin M, v i * pauliSymplectic (P i) Q
  | 0, _, _, _ => by
      simp [pauliWord, pauliSymplectic, pauli1Symplectic, pauli1X, pauli1Z]
  | M + 1, P, v, Q => by
      dsimp only [pauliWord]
      rw [Fin.sum_univ_castSucc]
      have ih := pauliSymplectic_pauliWord_left (fun i : Fin M => P i.castSucc)
        (fun i : Fin M => v i.castSucc) Q
      rcases zmod2_cases (v (Fin.last M)) with hv | hv
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [hv, h01, ↓reduceIte, zero_mul, add_zero]
        exact ih
      · simp only [hv, ↓reduceIte, one_mul, pauliSymplectic_pauliMul_left, ih]

lemma pauliSymplectic_pauliWord_P {n M : ℕ} (P : Fin M → PauliString n)
    (v : Fin M → ZMod 2) (j : Fin M) :
    pauliSymplectic (pauliWord P v) (P j) = (pauliCommMatrix P).mulVec v j := by
  rw [pauliSymplectic_pauliWord_left]
  simp only [Matrix.mulVec, dotProduct, pauliCommMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pauliSymplectic_symm, mul_comm]

lemma pauliSymplectic_pauliWord_pauliWord {n M : ℕ} (P : Fin M → PauliString n)
    (u v : Fin M → ZMod 2) :
    pauliSymplectic (pauliWord P u) (pauliWord P v) =
      dotProduct u ((pauliCommMatrix P).mulVec v) := by
  rw [pauliSymplectic_pauliWord_left]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pauliSymplectic_symm, pauliSymplectic_pauliWord_P]

/-! ### Joint Sector Projectors for Commuting Hermitian Involutions -/

/-- Joint spectral projector `Π_s = ∏_{a : Fin r} (1/2)(1 + (±1) C_a)` for `r` pairwise commuting
    Hermitian involutions `C_a`. -/
def commutingInvProj {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (r : ℕ), (Fin r → Matrix d d ℂ) → (Fin r → Bool) → Matrix d d ℂ
  | 0, _, _ => 1
  | r + 1, C, s =>
      commutingInvProj r (fun a => C a.castSucc) (fun a => s a.castSucc) *
        (((1 / 2 : ℝ) : ℂ) • (1 + (if s (Fin.last r) then (1 : ℂ) else -1) • C (Fin.last r)))

private lemma inv_half_proj_props {d : Type*} [Fintype d] [DecidableEq d]
    {C : Matrix d d ℂ} (hH : C.IsHermitian) (hsq : C * C = 1) (b : Bool) :
    let E := ((1 / 2 : ℝ) : ℂ) • (1 + (if b then (1 : ℂ) else -1) • C)
    E.IsHermitian ∧
    E * E = E ∧
    C * E = (if b then (1 : ℂ) else -1) • E := by
  intro E
  have h1 : E.IsHermitian := by
    change Eᴴ = E
    dsimp only [E]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH.eq]
    split_ifs <;> simp
  have h3 : C * E = (if b then (1 : ℂ) else -1) • E := by
    dsimp only [E]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsq]
    cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
        ext u v; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : E * E = E := by
    have hE : E * E = ((1 / 2 : ℝ) : ℂ) • (E + (if b then (1 : ℂ) else -1) • (C * E)) := by
      conv_lhs => arg 1; dsimp only [E]
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hE, h3]
    cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul, neg_neg]
        ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  exact ⟨h1, h2, h3⟩

private lemma inv_half_proj_ortho {d : Type*} [Fintype d] [DecidableEq d]
    {C : Matrix d d ℂ} (hsq : C * C = 1) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    (((1 / 2 : ℝ) : ℂ) • (1 + (if b₁ then (1 : ℂ) else -1) • C)) *
      (((1 / 2 : ℝ) : ℂ) • (1 + (if b₂ then (1 : ℂ) else -1) • C)) = 0 := by
  cases b₁ <;> cases b₂
  · exact False.elim (hne rfl)
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul, one_smul]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul, hsq]
    ext u v; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul, one_smul]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_neg, Matrix.one_mul, hsq]
    ext u v; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · exact False.elim (hne rfl)

lemma commutingInvProj_comm_of_comm {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (r : ℕ) (C : Fin r → Matrix d d ℂ) (s : Fin r → Bool) (A : Matrix d d ℂ),
      (∀ a : Fin r, A * C a = C a * A) →
      A * commutingInvProj r C s = commutingInvProj r C s * A
  | 0, _, _, A, _ => by simp [commutingInvProj]
  | r + 1, C, s, A, hcomm => by
      dsimp only [commutingInvProj]
      have ih := commutingInvProj_comm_of_comm r (fun a => C a.castSucc) (fun a => s a.castSucc) A
        (fun a => hcomm a.castSucc)
      have hlast : A * (((1 / 2 : ℝ) : ℂ) • (1 + (if s (Fin.last r) then (1 : ℂ) else -1) • C (Fin.last r))) =
          (((1 / 2 : ℝ) : ℂ) • (1 + (if s (Fin.last r) then (1 : ℂ) else -1) • C (Fin.last r))) * A := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm (Fin.last r)]
      rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, hlast, ← Matrix.mul_assoc]

lemma commutingInvProj_props {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (r : ℕ) (C : Fin r → Matrix d d ℂ),
      (∀ a, (C a).IsHermitian) →
      (∀ a, C a * C a = 1) →
      (∀ a b, C a * C b = C b * C a) →
      (∀ s, (commutingInvProj r C s).IsHermitian) ∧
      (∀ s t, commutingInvProj r C s * commutingInvProj r C t =
        if s = t then commutingInvProj r C s else 0) ∧
      (∑ s : Fin r → Bool, commutingInvProj r C s = 1) ∧
      (∀ s a, C a * commutingInvProj r C s = (if s a then (1 : ℂ) else -1) • commutingInvProj r C s)
  | 0, _, _, _, _ => by
      refine ⟨fun _ => Matrix.isHermitian_one, ?_, ?_, fun _ a => Fin.elim0 a⟩
      · intro s t
        have hst : s = t := funext fun a => Fin.elim0 a
        simp [commutingInvProj, hst]
      · simp [commutingInvProj]
  | r + 1, C, hH, hsq, hcomm => by
      let C' : Fin r → Matrix d d ℂ := fun a => C a.castSucc
      obtain ⟨ihH, ihMul, ihSum, ihEig⟩ := commutingInvProj_props r C'
        (fun a => hH a.castSucc) (fun a => hsq a.castSucc) (fun a b => hcomm a.castSucc b.castSucc)
      have hE_comm_P : ∀ (s : Fin r → Bool) (b : Bool),
          (((1 / 2 : ℝ) : ℂ) • (1 + (if b then (1 : ℂ) else -1) • C (Fin.last r))) *
            commutingInvProj r C' s =
          commutingInvProj r C' s *
            (((1 / 2 : ℝ) : ℂ) • (1 + (if b then (1 : ℂ) else -1) • C (Fin.last r))) := by
        intro s b
        exact commutingInvProj_comm_of_comm r C' s _ fun a => by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm (Fin.last r) a.castSucc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s
        dsimp only [commutingInvProj]
        have ⟨hEH, _, _⟩ := inv_half_proj_props (hH (Fin.last r)) (hsq (Fin.last r)) (s (Fin.last r))
        change (_ * _)ᴴ = _
        rw [Matrix.conjTranspose_mul, hEH.eq, (ihH _).eq, hE_comm_P]
      · intro s t
        dsimp only [commutingInvProj]
        set s' : Fin r → Bool := fun a => s a.castSucc
        set t' : Fin r → Bool := fun a => t a.castSucc
        set Es := ((1 / 2 : ℝ) : ℂ) • (1 + (if s (Fin.last r) then (1 : ℂ) else -1) • C (Fin.last r))
        set Et := ((1 / 2 : ℝ) : ℂ) • (1 + (if t (Fin.last r) then (1 : ℂ) else -1) • C (Fin.last r))
        have hrearr : (commutingInvProj r C' s' * Es) * (commutingInvProj r C' t' * Et) =
            (commutingInvProj r C' s' * commutingInvProj r C' t') * (Es * Et) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Es, hE_comm_P t' (s (Fin.last r)),
            Matrix.mul_assoc, ← Matrix.mul_assoc]
        rw [hrearr, ihMul s' t']
        by_cases hst : s = t
        · subst hst
          have hEsq : Es * Es = Es := (inv_half_proj_props (hH (Fin.last r)) (hsq (Fin.last r)) (s (Fin.last r))).2.1
          have ht' : t' = s' := rfl
          have hEt : Et = Es := rfl
          rw [ht', hEt, hEsq]
          simp only [↓reduceIte]; rfl
        · simp only [hst, ↓reduceIte]
          by_cases hst' : s' = t'
          · have hlast_ne : s (Fin.last r) ≠ t (Fin.last r) := by
              intro hEq; apply hst; funext a
              refine Fin.lastCases hEq (fun j => congrFun hst' j) a
            simp only [hst', ↓reduceIte]
            rw [inv_half_proj_ortho (hsq (Fin.last r)) hlast_ne, Matrix.mul_zero]
          · simp only [hst', ↓reduceIte, Matrix.zero_mul]
      · let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
          { toFun := fun s => (fun a => s a.castSucc, s (Fin.last r))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun s => by
              funext a; refine Fin.lastCases ?_ ?_ a <;> simp [Fin.snoc]
            right_inv := fun ⟨s', b⟩ => Prod.ext (funext fun a => by simp [Fin.snoc]) (by simp [Fin.snoc]) }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hstep : ∀ s' : Fin r → Bool,
            ∑ b : Bool, commutingInvProj (r + 1) C (e.symm (s', b)) = commutingInvProj r C' s' := by
          intro s'
          simp only [Fintype.sum_bool, commutingInvProj, e, Equiv.coe_fn_symm_mk, Fin.snoc_last,
            Fin.snoc_castSucc, ← Matrix.mul_add, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
          have hadd : (((1 / 2 : ℝ) : ℂ) • (1 + C (Fin.last r))) +
              (((1 / 2 : ℝ) : ℂ) • (1 + -C (Fin.last r))) = 1 := by
            ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
            push_cast; ring
          rw [hadd, Matrix.mul_one]
        simp_rw [hstep]
        exact ihSum
      · intro s a
        dsimp only [commutingInvProj]
        refine Fin.lastCases ?_ ?_ a
        · have ⟨_, _, hEeig⟩ := inv_half_proj_props (hH (Fin.last r)) (hsq (Fin.last r)) (s (Fin.last r))
          have hCcomm : C (Fin.last r) * commutingInvProj r C' (fun j => s j.castSucc) =
              commutingInvProj r C' (fun j => s j.castSucc) * C (Fin.last r) :=
            commutingInvProj_comm_of_comm r C' _ _ (fun j => hcomm (Fin.last r) j.castSucc)
          rw [← Matrix.mul_assoc, hCcomm, Matrix.mul_assoc, hEeig, Matrix.mul_smul]
        · intro j
          rw [← Matrix.mul_assoc, ihEig (fun i => s i.castSucc) j, Matrix.smul_mul]

/-! ### Subspace-Rank Von Neumann Entropy Bound -/

/-- If an `MState d` is supported on a subspace `W ≤ EuclideanSpace ℂ d` of dimension `≤ K`
    (`∀ v ∈ Wᗮ, ρ.m *ᵥ v = 0`, `1 ≤ K`), then `Sᵥₙ ρ ≤ Real.log K`. -/
theorem Sᵥₙ_le_log_of_support_dim {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (W : Submodule ℂ (EuclideanSpace ℂ d)) {K : ℕ} (_hK : 1 ≤ K)
    (hdim : Module.finrank ℂ W ≤ K)
    (hsupp : ∀ v : EuclideanSpace ℂ d, v ∈ Wᗮ → ρ.m *ᵥ v.ofLp = 0) :
    Sᵥₙ ρ ≤ Real.log (K : ℝ) := by
  classical
  -- Express `Sᵥₙ ρ = ∑ j, Real.negMulLog (λ_j)` via the spectral theorem
  let eig := ρ.M.H.eigenvalues
  let b := ρ.M.H.eigenvectorBasis
  have heig_nn : ∀ j : d, 0 ≤ eig j :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg
  have hsum_eig : ∑ j : d, eig j = 1 := by
    have h1 := HermitianMat.sum_eigenvalues_eq_trace ρ.M
    rw [h1, ρ.tr]
  have hS_eq : Sᵥₙ ρ = ∑ j : d, Real.negMulLog (eig j) := by
    rw [Sᵥₙ_eq_trace_cfc_negMulLog]
    have hspec := ρ.M.H.spectral_theorem
    set U : Matrix.unitaryGroup d ℂ := ρ.M.H.eigenvectorUnitary
    have hρ : ρ.M = (HermitianMat.diagonal ℂ eig).conj U.val := by
      apply Subtype.ext
      simpa [U, eig, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
    conv_lhs => rw [hρ, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
    have htr_u : ((HermitianMat.diagonal ℂ (Real.negMulLog ∘ eig)).conj U.val).trace =
        (HermitianMat.diagonal ℂ (Real.negMulLog ∘ eig)).trace := by
      change RCLike.re (U.val * Matrix.diagonal _ * U.valᴴ).trace = RCLike.re (Matrix.diagonal _).trace
      congr 1
      have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [htr_u]
    change RCLike.re (Matrix.diagonal (fun j : d => (Real.negMulLog (eig j) : ℂ))).trace = _
    simp [Matrix.trace, Matrix.diag_apply]
  -- Every eigenvector with `eig j > 0` lies in `W`
  let S : Finset d := Finset.univ.filter (fun j => 0 < eig j)
  have hb_mem_W : ∀ j ∈ S, b j ∈ W := by
    intro j hj
    have hj_pos : 0 < eig j := (Finset.mem_filter.mp hj).2
    have hmem : b j ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hmul : ρ.m *ᵥ w.ofLp = 0 := hsupp w hw
      have hev : ρ.m *ᵥ (b j).ofLp = (eig j : ℂ) • (b j).ofLp := by
        simpa [eig, b] using ρ.M.H.mulVec_eigenvectorBasis j
      have hzero : @inner ℂ _ _ w ((eig j : ℂ) • b j) = 0 := by
        have h1 : @inner ℂ _ _ w ((eig j : ℂ) • b j) =
            star w.ofLp ⬝ᵥ (ρ.m *ᵥ (b j).ofLp) := by
          rw [hev, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Pi.star_apply, mul_comm]
        have h2 : star w.ofLp ⬝ᵥ (ρ.m *ᵥ (b j).ofLp) =
            star (ρ.m *ᵥ w.ofLp) ⬝ᵥ (b j).ofLp := by
          conv_lhs => rw [Matrix.dotProduct_mulVec, ← ρ.Hermitian.eq, ← Matrix.star_mulVec]
        rw [h1, h2, hmul, star_zero, zero_dotProduct]
      rw [inner_smul_right] at hzero
      have hne : (eig j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj_pos.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hne
    rwa [Submodule.orthogonal_orthogonal] at hmem
  -- Orthonormal vectors `{b j | j ∈ S}` are linearly independent in `W`, so `S.card ≤ finrank W ≤ K`
  have hS_card_le : S.card ≤ K := by
    let f : S → W := fun j => ⟨b j.1, hb_mem_W j.1 j.2⟩
    have hlin : LinearIndependent ℂ f := by
      rw [linearIndependent_iff']
      intro t g hsum i hi
      have hval : ∑ j ∈ t, g j • b j.1 = 0 := by
        have h := congrArg Subtype.val hsum
        simpa [f] using h
      have hinner : @inner ℂ _ _ (b i.1) (∑ j ∈ t, g j • b j.1) = 0 := by
        rw [hval, inner_zero_right]
      rw [inner_sum] at hinner
      have hterm : ∑ j ∈ t, @inner ℂ _ _ (b i.1) (g j • b j.1) = g i := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i.1]
          simp
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun heq => hji (Subtype.ext heq.symm)
          rw [inner_smul_right, b.orthonormal.2 hne, mul_zero]
        · intro hni; exact False.elim (hni hi)
      rw [hterm] at hinner
      exact hinner
    have hle_fin : Fintype.card S ≤ Module.finrank ℂ W :=
      hlin.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle_fin
    exact hle_fin.trans hdim
  -- `S` is nonempty because `∑ j ∈ S, eig j = 1`
  have hsum_S : ∑ j ∈ S, eig j = 1 := by
    rw [← hsum_eig]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    have hle : eig j ≤ 0 := not_lt.mp (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    exact le_antisymm hle (heig_nn j)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSc : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSc, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  -- Elementary Gibbs inequality: `∑_{j ∈ S} (-λ_j log λ_j) ≤ log S.card ≤ log K`
  have hS_sum : Sᵥₙ ρ = ∑ j ∈ S, Real.negMulLog (eig j) := by
    rw [hS_eq]
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      have hle : eig j ≤ 0 := not_lt.mp (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      have h0 : eig j = 0 := le_antisymm hle (heig_nn j)
      rw [h0]; simp [Real.negMulLog]).symm
  have hgibbs : ∑ j ∈ S, Real.negMulLog (eig j) ≤ Real.log (S.card : ℝ) := by
    have hpt : ∀ j ∈ S,
        Real.negMulLog (eig j) - eig j * Real.log (S.card : ℝ) ≤ (S.card : ℝ)⁻¹ - eig j := by
      intro j hj
      have hj_pos : 0 < eig j := (Finset.mem_filter.mp hj).2
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / ((S.card : ℝ) * eig j) by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog hj_pos.le
      have hrew : Real.log (1 / ((S.card : ℝ) * eig j)) = -Real.log (S.card : ℝ) - Real.log (eig j) := by
        rw [one_div, Real.log_inv, Real.log_mul hS_pos_r.ne' hj_pos.ne']; ring
      have hrhs : eig j * (1 / ((S.card : ℝ) * eig j) - 1) = (S.card : ℝ)⁻¹ - eig j := by
        field_simp [hS_pos_r.ne', hj_pos.ne']
      rw [hrew, hrhs] at hmul
      unfold Real.negMulLog
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_S, one_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos_r.ne',
      hsum_S, sub_self] at hsum_le
    linarith
  have hlog_le : Real.log (S.card : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log hS_pos_r (Nat.cast_le.mpr hS_card_le)
  linarith [hS_sum, hgibbs, hlog_le]

/-! ### Two-Register Pauli Subalgebra, Sector Dephasing, and `4 d ln 2` Holevo Bound -/

/-- `ℂ`-subalgebra generated by `{pauliMat (P i) ⊗ I, I ⊗ pauliMat (P i)}` on two `n`-qubit
    registers (`app_full_pair.tex:28–30`). -/
def InPairPauliSubalg {n M : ℕ} (P : Fin M → PauliString n) :
    Submodule ℂ (Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) :=
  Submodule.span ℂ (Set.range fun uv : (Fin M → ZMod 2) × (Fin M → ZMod 2) =>
    pauliMat (pauliWord P uv.1) ⊗ₖ pauliMat (pauliWord P uv.2))

lemma one_mem_inPairPauliSubalg {n M : ℕ} (P : Fin M → PauliString n) :
    (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) ∈ InPairPauliSubalg P := by
  apply Submodule.subset_span
  refine ⟨(0, 0), ?_⟩
  simp [pauliWord_zero, pauliMat_one_str]

lemma pairTestOp_mem_inPairPauliSubalg {n M : ℕ} (P : Fin M → PauliString n) (i : Fin M) :
    (pairTestOp (P i)).mat ∈ InPairPauliSubalg P := by
  rw [pairTestOp_mat]
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.subset_span
    refine ⟨(Pi.single i 1, 0), ?_⟩
    simp [pauliWord_single, pauliWord_zero, pauliMat_one_str]
  · apply Submodule.subset_span
    refine ⟨(0, Pi.single i 1), ?_⟩
    simp [pauliWord_single, pauliWord_zero, pauliMat_one_str]

lemma pairTestOp_sq_mem_inPairPauliSubalg {n M : ℕ} (P : Fin M → PauliString n) (i : Fin M) :
    (pairTestOp (P i) ^ 2).mat ∈ InPairPauliSubalg P := by
  rw [HermitianMat.mat_pow, sq, pairTestOp_sq_mat]
  apply Submodule.smul_mem
  refine Submodule.add_mem _ (one_mem_inPairPauliSubalg P) ?_
  apply Submodule.subset_span
  refine ⟨(Pi.single i 1, Pi.single i 1), ?_⟩
  simp [pauliWord_single]

lemma inPairPauliSubalg_mul {n M : ℕ} (P : Fin M → PauliString n)
    {A B : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ}
    (hA : A ∈ InPairPauliSubalg P) (hB : B ∈ InPairPauliSubalg P) :
    A * B ∈ InPairPauliSubalg P := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨u₁, u₂⟩, rfl⟩
      induction hB using Submodule.span_induction with
      | mem y hy =>
          rcases hy with ⟨⟨v₁, v₂⟩, rfl⟩
          rw [← Matrix.mul_kronecker_mul, pauliMat_mul_eq_phase, pauliMat_mul_eq_phase,
            Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
            ← pauliWord_add, ← pauliWord_add]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u₁ + v₁, u₂ + v₂), rfl⟩)
      | zero => simp
      | add y z _ _ ihy ihz => rw [Matrix.mul_add]; exact Submodule.add_mem _ ihy ihz
      | smul c y _ ihy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ihy
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c ihx

private def matListProd {d : Type*} [Fintype d] [DecidableEq d] :
    List (Matrix d d ℂ) → Matrix d d ℂ
  | [] => 1
  | A :: As => A * matListProd As

/-- `InPairPauliSubalg P` is closed under unitary time evolution `unitaryEvol H t` for any
    Hermitian generator `H` in `InPairPauliSubalg P`. -/
theorem unitaryEvol_mem_inPairPauliSubalg {n M : ℕ} (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n × QubitVec n) ℂ)
    (hH : H.mat ∈ InPairPauliSubalg P) (t : ℝ) :
    unitaryEvol H t ∈ InPairPauliSubalg P := by
  classical
  let D := QubitVec n × QubitVec n
  let eig : D → ℝ := H.H.eigenvalues
  let U : Matrix D D ℂ := (H.H.eigenvectorUnitary : Matrix D D ℂ)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp H.H.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp H.H.eigenvectorUnitary.2
  have hH_spec : H.mat = U * Matrix.diagonal (fun j : D => (eig j : ℂ)) * Uᴴ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      H.H.spectral_theorem
  have hU_diag_mul : ∀ f g : D → ℂ,
      (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) =
        U * Matrix.diagonal (fun j => f j * g j) * Uᴴ := by
    intro f g
    calc (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
        = U * Matrix.diagonal f * (Uᴴ * U) * Matrix.diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => f j * g j) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
  -- Lagrange spectral projector `L μ` as a finite product of linear factors in `H.mat`
  let S : Finset ℝ := Finset.univ.image eig
  let fac : ℝ → ℝ → Matrix D D ℂ := fun μ ν =>
    (((μ - ν : ℝ) : ℂ)⁻¹) • (H.mat - (ν : ℂ) • (1 : Matrix D D ℂ))
  have hfac_mem : ∀ μ ν : ℝ, fac μ ν ∈ InPairPauliSubalg P := fun μ ν =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hH (Submodule.smul_mem _ _ (one_mem_inPairPauliSubalg P)))
  have hfac_diag : ∀ μ ν : ℝ,
      fac μ ν = U * Matrix.diagonal (fun j : D => (((μ - ν : ℝ) : ℂ)⁻¹) * ((eig j : ℂ) - (ν : ℂ))) * Uᴴ := by
    intro μ ν
    dsimp only [fac]
    have h1 : (1 : Matrix D D ℂ) = U * Matrix.diagonal (fun _ : D => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    rw [hH_spec]
    conv_lhs => rw [h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  let L : ℝ → Matrix D D ℂ := fun μ => matListProd ((S.erase μ).toList.map (fac μ))
  have hL_mem : ∀ μ : ℝ, L μ ∈ InPairPauliSubalg P := fun μ => by
    have hgen : ∀ ls : List ℝ, matListProd (ls.map (fac μ)) ∈ InPairPauliSubalg P := by
      intro ls
      induction ls with
      | nil => exact one_mem_inPairPauliSubalg P
      | cons ν rest ih => exact inPairPauliSubalg_mul P (hfac_mem μ ν) ih
    exact hgen _
  have hL_diag : ∀ μ ∈ S, L μ = U * Matrix.diagonal (fun j : D => if eig j = μ then (1 : ℂ) else 0) * Uᴴ := by
    intro μ hμ
    have hprod_diag : ∀ ls : List ℝ,
        matListProd (ls.map (fac μ)) =
          U * Matrix.diagonal (fun j : D => (ls.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹) * ((eig j : ℂ) - (ν : ℂ))).prod) * Uᴴ := by
      intro ls
      induction ls with
      | nil => simp [matListProd, Matrix.diagonal_one, hUU]
      | cons ν rest ih =>
          simp only [List.map_cons, matListProd, List.prod_cons]
          rw [hfac_diag μ ν, ih, hU_diag_mul]
    rw [show L μ = matListProd ((S.erase μ).toList.map (fac μ)) from rfl, hprod_diag]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      by_cases he : eig a = μ
      · simp only [he, ↓reduceIte]
        refine List.prod_eq_one ?_
        intro z hz
        rw [List.mem_map] at hz
        rcases hz with ⟨ν, hν, rfl⟩
        have hne : ν ≠ μ := (Finset.mem_erase.mp (Finset.mem_toList.mp hν)).1
        have hdiff : ((μ - ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
        rw [Complex.ofReal_sub] at hdiff ⊢
        exact inv_mul_cancel₀ hdiff
      · simp only [he, ↓reduceIte]
        refine List.prod_eq_zero ?_
        rw [List.mem_map]
        refine ⟨eig a, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨he, Finset.mem_image_of_mem eig (Finset.mem_univ a)⟩), ?_⟩
        simp
    · simp [hab]
  -- Define `g(r) = ∑ μ ∈ S, exp(-i r μ) • L μ` and identify `g(t) = unitaryEvol H t` via ODE uniqueness
  let g : ℝ → Matrix D D ℂ := fun r =>
    ∑ μ ∈ S, Complex.exp (-Complex.I * ((r * μ : ℝ) : ℂ)) • L μ
  have hg_mem : ∀ r : ℝ, g r ∈ InPairPauliSubalg P := fun r =>
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (hL_mem μ)
  have hg_diag : ∀ r : ℝ, g r = U * Matrix.diagonal (fun j : D => Complex.exp (-Complex.I * ((r * eig j : ℝ) : ℂ))) * Uᴴ := by
    intro r
    have hsum : g r = U * (∑ μ ∈ S, Complex.exp (-Complex.I * ((r * μ : ℝ) : ℂ)) •
        Matrix.diagonal (fun j : D => if eig j = μ then (1 : ℂ) else 0)) * Uᴴ := by
      dsimp only [g]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [hL_diag μ hμ, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq S (eig a)]
      simp [S]
    · simp [Matrix.sum_apply, Matrix.smul_apply, hab]
  have hg0 : g 0 = 1 := by
    rw [hg_diag 0]
    simp [Matrix.diagonal_one, hUU]
  have hgd : ∀ s : ℝ,
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D)
      let _ : NormedAlgebra ℝ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      HasDerivAt g (((-Complex.I) • H.mat) * g s) s := by
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D)
    let _ : NormedAlgebra ℝ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    have hterm : ∀ μ ∈ S,
        HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * ((r * μ : ℝ) : ℂ)) • L μ)
          (((-Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * ((s * μ : ℝ) : ℂ))) • L μ) s := by
      intro μ _
      have hlin : HasDerivAt (fun r : ℝ => -Complex.I * ((r * μ : ℝ) : ℂ)) (-Complex.I * (μ : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const (μ : ℂ)).const_mul (-Complex.I)
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_) |>.congr_deriv ?_
        · push_cast; ring
        · ring
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * ((r * μ : ℝ) : ℂ)))
          ((-Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * ((s * μ : ℝ) : ℂ))) s :=
        (hlin.cexp).congr_deriv (by ring)
      exact hexp.smul_const (L μ)
    have hsum_d := HasDerivAt.fun_sum hterm
    refine hsum_d.congr_deriv ?_
    have hrhs : ((-Complex.I) • H.mat) * g s =
        U * Matrix.diagonal (fun j : D => (-Complex.I * (eig j : ℂ)) * Complex.exp (-Complex.I * ((s * eig j : ℝ) : ℂ))) * Uᴴ := by
      rw [Matrix.smul_mul, hH_spec, hg_diag s, hU_diag_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext a b
      by_cases hab : a = b
      · subst hab; simp [mul_assoc]
      · simp [hab]
    rw [hrhs]
    have hlhs : ∑ μ ∈ S, ((-Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * ((s * μ : ℝ) : ℂ))) • L μ =
        U * (∑ μ ∈ S, ((-Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * ((s * μ : ℝ) : ℂ))) •
          Matrix.diagonal (fun j : D => if eig j = μ then (1 : ℂ) else 0)) * Uᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [hL_diag μ hμ, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlhs]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq S (eig a)]
      simp [S]
    · simp [Matrix.sum_apply, Matrix.smul_apply, hab]
  have heq : g t = unitaryEvol H t := unitaryEvol_unique_of_hasDerivAt H hg0 hgd t
  rw [← heq]
  exact hg_mem t

/-- Spectral purification `|Ψ_ρ⟩ ∈ Ket (d × d)` of an arbitrary mixed state `ρ : MState d`. -/
def purifyState {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) : Ket (d × d) where
  vec := fun p => ((Real.sqrt (ρ.M.H.eigenvalues p.2) : ℝ) : ℂ) * (ρ.M.H.eigenvectorBasis p.2).ofLp p.1
  normalized' := by
    have heig_nn : ∀ j : d, 0 ≤ ρ.M.H.eigenvalues j :=
      (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ j : d,
        ∑ i : d, ‖((Real.sqrt (ρ.M.H.eigenvalues j) : ℝ) : ℂ) *
            (ρ.M.H.eigenvectorBasis j).ofLp i‖ ^ 2 = ρ.M.H.eigenvalues j := by
      intro j
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (heig_nn j), ← Finset.mul_sum]
      have hnorm : ∑ i : d, ‖(ρ.M.H.eigenvectorBasis j).ofLp i‖ ^ 2 = 1 := by
        have h1 := ρ.M.H.eigenvectorBasis.orthonormal.1 j
        have h2 := EuclideanSpace.norm_sq_eq (ρ.M.H.eigenvectorBasis j)
        rw [h1, one_pow] at h2
        exact h2.symm
      rw [hnorm, mul_one]
    simp_rw [hinner]
    have h1 := HermitianMat.sum_eigenvalues_eq_trace ρ.M
    rw [h1, ρ.tr]

lemma purifyState_traceRight {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (MState.pure (purifyState ρ)).traceRight = ρ := by
  apply MState.ext_m
  ext x y
  have heig_nn : ∀ j : d, 0 ≤ ρ.M.H.eigenvalues j :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg
  change ∑ j : d, (purifyState ρ).vec (x, j) * star ((purifyState ρ).vec (y, j)) = ρ.m x y
  have hspec := ρ.M.H.spectral_theorem
  set U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  have hρ : ρ.m = U * Matrix.diagonal (fun j : d => (ρ.M.H.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
  rw [hρ]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, purifyState]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hU : ∀ z : d, U z j = (ρ.M.H.eigenvectorBasis j).ofLp z := fun z => by
    simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hU x, hU y]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (ρ.M.H.eigenvalues j) : ℝ) : ℂ) *
      ((Real.sqrt (ρ.M.H.eigenvalues j) : ℝ) : ℂ) = (ρ.M.H.eigenvalues j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig_nn j)]
  rw [← hsq]
  ring

/-- Helper: applying `U ⊗ₖ 1` to `purifyState ρ` yields a unit ket whose right partial trace is
    `mstateConj U hU ρ`. -/
def applyLeftToKet {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix d₁ d₁ ℂ) (hU : U ∈ Matrix.unitaryGroup d₁ ℂ) (ψ : Ket (d₁ × d₂)) : Ket (d₁ × d₂) where
  vec := fun p => ∑ k : d₁, U p.1 k * ψ.vec (k, p.2)
  normalized' := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    rw [Fintype.sum_prod_type_right]
    have hper : ∀ j : d₂, ∑ i : d₁, ‖∑ k : d₁, U i k * ψ.vec (k, j)‖ ^ 2 =
        ∑ k : d₁, ‖ψ.vec (k, j)‖ ^ 2 := by
      intro j
      have hre : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (star z * z).re := fun z => by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp_rw [hre, ← Complex.re_sum]
      congr 1
      calc ∑ i : d₁, star (∑ k : d₁, U i k * ψ.vec (k, j)) * (∑ l : d₁, U i l * ψ.vec (l, j))
          = ∑ k : d₁, ∑ l : d₁, star (ψ.vec (k, j)) * ψ.vec (l, j) *
              (∑ i : d₁, star (U i k) * U i l) := by
            simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [star_mul']; ring
        _ = ∑ k : d₁, ∑ l : d₁, star (ψ.vec (k, j)) * ψ.vec (l, j) * (if k = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have hkl := congrFun (congrFun hUU k) l
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hkl
            rw [hkl]
        _ = ∑ k : d₁, star (ψ.vec (k, j)) * ψ.vec (k, j) := by
            refine Finset.sum_congr rfl fun k _ => by simp
    simp_rw [hper]
    simpa [Fintype.sum_prod_type_right] using ψ.normalized'

lemma applyLeftToKet_traceRight {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    (MState.pure (applyLeftToKet U hU (purifyState ρ))).traceRight = mstateConj U hU ρ := by
  apply MState.ext_m
  ext x y
  have htr : (MState.pure (purifyState ρ)).traceRight.m = ρ.m :=
    congrArg MState.m (purifyState_traceRight ρ)
  change ∑ j : d, (∑ k : d, U x k * (purifyState ρ).vec (k, j)) *
      star (∑ l : d, U y l * (purifyState ρ).vec (l, j)) = (U * ρ.m * Uᴴ) x y
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ k : d, ∑ j : d, ∑ l : d,
        U x k * (purifyState ρ).vec (k, j) * star (U y l * (purifyState ρ).vec (l, j))
      = ∑ k : d, ∑ l : d, U x k * (∑ j : d, (purifyState ρ).vec (k, j) * star ((purifyState ρ).vec (l, j))) *
          star (U y l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul']; ring
    _ = ∑ k : d, ∑ l : d, U x k * ρ.m k l * star (U y l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hkl := congrFun (congrFun htr k) l
        exact congrArg (fun z => U x k * z * star (U y l)) hkl
    _ = (U * ρ.m * Uᴴ) x y := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]

/-- Central-Pauli kernel basis and sector projector bundle for a Pauli list `P : Fin M → PauliString n`. -/
def centralKerRank {n M : ℕ} (P : Fin M → PauliString n) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (pauliCommMatrix P).mulVecLin)

/-- Basis of `ker(Γ)` indexed by `Fin (centralKerRank P)`. -/
def centralKerBasis {n M : ℕ} (P : Fin M → PauliString n) :
    Fin (centralKerRank P) → (Fin M → ZMod 2) :=
  fun a => (Module.finBasis (ZMod 2) (LinearMap.ker (pauliCommMatrix P).mulVecLin) a).val

lemma centralKerBasis_mem_ker {n M : ℕ} (P : Fin M → PauliString n) (a : Fin (centralKerRank P)) :
    (pauliCommMatrix P).mulVec (centralKerBasis P a) = 0 :=
  (Module.finBasis (ZMod 2) (LinearMap.ker (pauliCommMatrix P).mulVecLin) a).2

/-- Joint central-Pauli sector projector `Π_s` on one `n`-qubit register. -/
def centralSectorProj {n M : ℕ} (P : Fin M → PauliString n)
    (s : Fin (centralKerRank P) → Bool) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  commutingInvProj (centralKerRank P) (fun a => pauliMat (pauliWord P (centralKerBasis P a))) s

lemma centralSectorProj_props {n M : ℕ} (P : Fin M → PauliString n) :
    (∀ s, (centralSectorProj P s).IsHermitian) ∧
    (∀ s t, centralSectorProj P s * centralSectorProj P t =
      if s = t then centralSectorProj P s else 0) ∧
    (∑ s : Fin (centralKerRank P) → Bool, centralSectorProj P s = 1) ∧
    (∀ s a, pauliMat (pauliWord P (centralKerBasis P a)) * centralSectorProj P s =
      (if s a then (1 : ℂ) else -1) • centralSectorProj P s) := by
  refine commutingInvProj_props (centralKerRank P) _
    (fun a => pauliMat_hermitian _) (fun a => pauliMat_sq_one _) (fun a b => ?_)
  apply pauliMat_comm_of_symplectic_zero
  rw [pauliSymplectic_pauliWord_pauliWord, centralKerBasis_mem_ker P b, dotProduct_zero]

lemma pauliWord_comm_centralSectorProj {n M : ℕ} (P : Fin M → PauliString n)
    (v : Fin M → ZMod 2) (s : Fin (centralKerRank P) → Bool) :
    pauliMat (pauliWord P v) * centralSectorProj P s =
      centralSectorProj P s * pauliMat (pauliWord P v) := by
  refine commutingInvProj_comm_of_comm (centralKerRank P) _ s _ fun a => ?_
  apply pauliMat_comm_of_symplectic_zero
  rw [pauliSymplectic_pauliWord_pauliWord, centralKerBasis_mem_ker P a, dotProduct_zero]

/-- On sector `s`, every central Pauli `pauliMat (pauliWord P k)` (`k ∈ ker Γ`) acts as a scalar. -/
lemma central_pauliWord_mul_sectorProj {n M : ℕ} (P : Fin M → PauliString n)
    {k : Fin M → ZMod 2} (hk : (pauliCommMatrix P).mulVec k = 0)
    (s : Fin (centralKerRank P) → Bool) :
    ∃ c : ℂ, pauliMat (pauliWord P k) * centralSectorProj P s = c • centralSectorProj P s := by
  let bK := Module.finBasis (ZMod 2) (LinearMap.ker (pauliCommMatrix P).mulVecLin)
  have hrep : k = ∑ a : Fin (centralKerRank P), (bK.repr ⟨k, hk⟩ a) • centralKerBasis P a := by
    have h := bK.sum_repr ⟨k, hk⟩
    have hv := congrArg Subtype.val h
    rw [AddSubmonoidClass.coe_finsetSum] at hv
    exact hv.symm
  -- Induct over a Finset `S ⊆ Fin (centralKerRank P)` of basis terms
  suffices hfin : ∀ S : Finset (Fin (centralKerRank P)),
      ∃ c : ℂ, pauliMat (pauliWord P (∑ a ∈ S, (bK.repr ⟨k, hk⟩ a) • centralKerBasis P a)) *
        centralSectorProj P s = c • centralSectorProj P s by
    rw [hrep]; exact hfin Finset.univ
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
      refine ⟨1, ?_⟩
      simp [pauliWord_zero, pauliMat_one_str]
  | insert a S ha ih =>
      rcases ih with ⟨cS, hcS⟩
      rw [Finset.sum_insert ha, pauliWord_add]
      set pa := pauliWord P ((bK.repr ⟨k, hk⟩ a) • centralKerBasis P a)
      set pS := pauliWord P (∑ x ∈ S, (bK.repr ⟨k, hk⟩ x) • centralKerBasis P x)
      have hmul := pauliMat_mul_eq_phase pa pS
      have hphase_ne : pauliPhase pa pS ≠ 0 := by
        intro h0
        have := norm_pauliPhase pa pS
        rw [h0, norm_zero] at this; norm_num at this
      have ha_act : ∃ ca : ℂ, pauliMat pa * centralSectorProj P s = ca • centralSectorProj P s := by
        rcases zmod2_cases (bK.repr ⟨k, hk⟩ a) with h0 | h1
        · refine ⟨1, ?_⟩; simp [pa, h0, pauliWord_zero, pauliMat_one_str]
        · refine ⟨if s a then (1 : ℂ) else -1, ?_⟩
          dsimp only [pa]; rw [h1, one_smul]
          exact (centralSectorProj_props P).2.2.2 s a
      rcases ha_act with ⟨ca, hca⟩
      refine ⟨(pauliPhase pa pS)⁻¹ * (ca * cS), ?_⟩
      have h1 : pauliMat (pauliMul pa pS) =
          (pauliPhase pa pS)⁻¹ • (pauliMat pa * pauliMat pS) := by
        rw [hmul, smul_smul, inv_mul_cancel₀ hphase_ne, one_smul]
      rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hcS, Matrix.mul_smul, hca, smul_smul, smul_smul]
      ring_nf

private lemma kron_sum_right {ι d₁ d₂ : Type*} [Fintype ι] (A : Matrix d₁ d₁ ℂ)
    (B : ι → Matrix d₂ d₂ ℂ) :
    ∑ i : ι, (A ⊗ₖ B i) = A ⊗ₖ (∑ i : ι, B i) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma kron_sum_left {ι d₁ d₂ : Type*} [Fintype ι] (A : ι → Matrix d₁ d₁ ℂ)
    (B : Matrix d₂ d₂ ℂ) :
    ∑ i : ι, (A i ⊗ₖ B) = (∑ i : ι, A i) ⊗ₖ B := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- Two-register joint sector dephasing channel
    `ω ↦ ∑_{s₁, s₂} (Π_{s₁} ⊗ Π_{s₂}) ω (Π_{s₁} ⊗ Π_{s₂})` (`app_full_pair.tex:28–29`). -/
def dephaseTwoReg {n M : ℕ} (P : Fin M → PauliString n)
    (ω : MState (QubitVec n × QubitVec n)) : MState (QubitVec n × QubitVec n) where
  M := mkHermMat
    (∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
      (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m *
        (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2))
    (by
      have hH := (centralSectorProj_props P).1
      change (∑ s, _ )ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        (hH s.1).eq, (hH s.2).eq, ω.Hermitian.eq, Matrix.mul_assoc])
  nonneg := by
    have hH := (centralSectorProj_props P).1
    rw [HermitianMat.zero_le_iff, mkHermMat_mat]
    refine Matrix.posSemidef_sum Finset.univ fun s _ => ?_
    have hPs : (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2)ᴴ =
        centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2 := by
      rw [Matrix.conjTranspose_kronecker, (hH s.1).eq, (hH s.2).eq]
    have hω := HermitianMat.zero_le_iff.mp ω.nonneg
    simpa [hPs, Matrix.mul_assoc] using
      hω.conjTranspose_mul_mul_same (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2)
  tr := by
    have hP := centralSectorProj_props P
    change RCLike.re (∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
      (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m *
        (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2)).trace = 1
    rw [Matrix.trace_sum]
    have hterm : ∀ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
        ((centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m *
          (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2)).trace =
        ((centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m).trace := by
      intro s
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, hP.2.1 s.1 s.1, hP.2.1 s.2 s.2]
      simp
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have hsum1 : ∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
        (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [kron_sum_right, hP.2.2.1, kron_sum_left, hP.2.2.1, Matrix.one_kronecker_one]
    rw [hsum1, Matrix.one_mul]
    exact ω.tr

lemma inPairPauliSubalg_comm_sectorProj {n M : ℕ} (P : Fin M → PauliString n)
    {A : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ}
    (hA : A ∈ InPairPauliSubalg P)
    (s₁ s₂ : Fin (centralKerRank P) → Bool) :
    A * (centralSectorProj P s₁ ⊗ₖ centralSectorProj P s₂) =
      (centralSectorProj P s₁ ⊗ₖ centralSectorProj P s₂) * A := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨u₁, u₂⟩, rfl⟩
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        pauliWord_comm_centralSectorProj P u₁ s₁, pauliWord_comm_centralSectorProj P u₂ s₂]
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | smul c x _ ihx => rw [Matrix.smul_mul, Matrix.mul_smul, ihx]

/-- Dephasing in the joint two-register central-Pauli sectors preserves EVERY expectation in
    `InPairPauliSubalg P` (including all `pairTestOp (P i)` and `(pairTestOp (P i))^2`). -/
theorem dephaseTwoReg_exp_val {n M : ℕ} (P : Fin M → PauliString n)
    (ω : MState (QubitVec n × QubitVec n))
    (A : HermitianMat (QubitVec n × QubitVec n) ℂ)
    (hA : A.mat ∈ InPairPauliSubalg P) :
    (dephaseTwoReg P ω).exp_val A = ω.exp_val A := by
  have hP := centralSectorProj_props P
  rw [exp_val_eq_re_trace, exp_val_eq_re_trace]
  have hm : (dephaseTwoReg P ω).m =
      ∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
        (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m *
          (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) := rfl
  rw [hm]
  congr 1
  rw [Matrix.sum_mul, Matrix.trace_sum]
  have hterm : ∀ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
      ((centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m *
        (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * A.mat).trace =
      ((centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * (ω.m * A.mat)).trace := by
    intro s
    rw [Matrix.mul_assoc ((centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) * ω.m),
      ← inPairPauliSubalg_comm_sectorProj P hA s.1 s.2, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      hP.2.1 s.1 s.1, hP.2.1 s.2 s.2]
    simp [Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have hsum1 : ∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
      (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [kron_sum_right, hP.2.2.1, kron_sum_left, hP.2.2.1, Matrix.one_kronecker_one]
  rw [hsum1, Matrix.one_mul]

/-- **Two-register central-Pauli sector dephasing Holevo bound (`app_full_pair.tex:28–30`):**
    If `rank_{F_2}(pauliCommMatrix P) = 2 * d`, then for ANY initial two-copy state `ω` and ANY
    classical-quantum replay ensemble `χ ↦ U_χ ω U_χ†` with unitaries `U_χ ∈ InPairPauliSubalg P`,
    the dephased two-register replay ensemble `χ ↦ dephaseTwoReg P (mstateConj (U_χ) hU ω)`:
    1. Preserves all `pairTestOp (P i)` and `(pairTestOp (P i))^2` expectations on every branch `χ`,
    2. Has Holevo information `holevoInfo p ρ_dep = qMutualInfo (cqState p ρ_dep) ≤ 4 * d * ln 2`. -/
theorem two_register_central_pauli_dephasing_holevo {n M d : ℕ} {X : Type}
    [Fintype X] [DecidableEq X]
    (P : Fin M → PauliString n)
    (hrank : (pauliCommMatrix P).rank = 2 * d)
    (ω : MState (QubitVec n × QubitVec n))
    (p : ProbDistribution X)
    (U : X → Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)
    (hU : ∀ x : X, U x ∈ Matrix.unitaryGroup (QubitVec n × QubitVec n) ℂ)
    (hAlg : ∀ x : X, U x ∈ InPairPauliSubalg P) :
    let ρ_dep : X → MState (QubitVec n × QubitVec n) :=
      fun x => dephaseTwoReg P (mstateConj (U x) (hU x) ω)
    (∀ x : X, ∀ i : Fin M,
      (ρ_dep x).exp_val (pairTestOp (P i)) = (mstateConj (U x) (hU x) ω).exp_val (pairTestOp (P i)) ∧
      (ρ_dep x).exp_val (pairTestOp (P i) ^ 2) = (mstateConj (U x) (hU x) ω).exp_val (pairTestOp (P i) ^ 2)) ∧
    qMutualInfo (cqState p ρ_dep) = WeakMeasurement.holevoInfo p ρ_dep ∧
    WeakMeasurement.holevoInfo p ρ_dep ≤ 4 * (d : ℝ) * Real.log 2 := by
  intro ρ_dep
  refine ⟨fun x i => ⟨dephaseTwoReg_exp_val P _ _ (pairTestOp_mem_inPairPauliSubalg P i),
      dephaseTwoReg_exp_val P _ _ (pairTestOp_sq_mem_inPairPauliSubalg P i)⟩,
    qMutualInfo_cqState_eq_holevoInfo p ρ_dep, ?_⟩
  -- Abbreviations
  let D := QubitVec n × QubitVec n
  let Sec := (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool)
  let : DecidableEq D := inferInstance
  let : DecidableEq Sec := Classical.decEq Sec
  let : DecidableEq (Sec × D) := inferInstance
  let : DecidableEq (D × (Sec × D)) := inferInstance
  let : DecidableEq (X × (D × (Sec × D))) := inferInstance
  let secP : Sec → Matrix D D ℂ := fun s => centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2
  have hP := centralSectorProj_props P
  have hsecP_H : ∀ s : Sec, (secP s).IsHermitian := fun s => kron_isHermitian (hP.1 s.1) (hP.1 s.2)
  have hsecP_mul : ∀ s t : Sec, secP s * secP t = if s = t then secP s else 0 := fun s t => by
    dsimp only [secP]
    rw [← Matrix.mul_kronecker_mul, hP.2.1 s.1 t.1, hP.2.1 s.2 t.2]
    by_cases hst : s = t
    · subst hst; simp
    · simp only [hst, ↓reduceIte]
      by_cases h1 : s.1 = t.1
      · have h2 : s.2 ≠ t.2 := fun h2 => hst (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
  have hsecP_sum : ∑ s : Sec, secP s = 1 := by
    change ∑ s : (Fin (centralKerRank P) → Bool) × (Fin (centralKerRank P) → Bool),
      (centralSectorProj P s.1 ⊗ₖ centralSectorProj P s.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [kron_sum_right, hP.2.2.1, kron_sum_left, hP.2.2.1, Matrix.one_kronecker_one]
  -- Sector probability distribution `pSec s = Tr(secP s * ω)` (independent of `x`!)
  have hpSec_nn : ∀ s : Sec, 0 ≤ RCLike.re ((secP s * ω.m * secP s).trace) := fun s => by
    have hpsd : (secP s * ω.m * secP s).PosSemidef := by
      have hω := HermitianMat.zero_le_iff.mp ω.nonneg
      simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω.conjTranspose_mul_mul_same (secP s)
    have htr_nn : 0 ≤ (secP s * ω.m * secP s).trace := hpsd.trace_nonneg
    exact Complex.le_def.mp htr_nn |>.1
  have hpSec_sum : ∑ s : Sec, RCLike.re ((secP s * ω.m * secP s).trace) = 1 := by
    have h1 := (dephaseTwoReg P ω).tr
    change RCLike.re (∑ s : Sec, secP s * ω.m * secP s).trace = 1 at h1
    rw [Matrix.trace_sum, map_sum] at h1
    exact h1
  let pSec : ProbDistribution Sec :=
    ProbDistribution.mk' (fun s => RCLike.re ((secP s * ω.m * secP s).trace)) hpSec_nn hpSec_sum
  have hpSec_apply : ∀ s : Sec, (pSec s : ℝ) = RCLike.re ((secP s * ω.m * secP s).trace) := fun _ => rfl
  -- Normalized sector input state `ωSec s` (any dummy state when `pSec s = 0`)
  let dummyState : MState D := ω
  let ωSec : Sec → MState D := fun s =>
    if hs : 0 < (pSec s : ℝ) then
      { M := mkHermMat ((((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s)) (by
          change (_ • _)ᴴ = _
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hsecP_H s).eq, ω.Hermitian.eq, Matrix.mul_assoc])
        nonneg := by
          rw [HermitianMat.zero_le_iff, mkHermMat_mat]
          have hpsd : (secP s * ω.m * secP s).PosSemidef := by
            have hω := HermitianMat.zero_le_iff.mp ω.nonneg
            simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω.conjTranspose_mul_mul_same (secP s)
          exact hpsd.smul (Complex.le_def.mpr ⟨by simp [inv_nonneg.mpr hs.le], by simp⟩)
        tr := by
          change RCLike.re ((((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s)).trace = 1
          rw [Matrix.trace_smul, smul_eq_mul]
          simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have heq : (secP s * ω.m * secP s).trace.re = (pSec s : ℝ) := rfl
          rw [heq, inv_mul_cancel₀ hs.ne'] }
    else dummyState
  have hωSec_mul : ∀ s : Sec, ((pSec s : ℝ) : ℂ) • (ωSec s).m = secP s * ω.m * secP s := by
    intro s
    by_cases hs : 0 < (pSec s : ℝ)
    · dsimp only [ωSec]; simp only [hs, ↓reduceDIte]
      change ((pSec s : ℝ) : ℂ) • ((((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s)) = _
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
    · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
      rw [hp0, Complex.ofReal_zero, zero_smul]
      have hpsd : (secP s * ω.m * secP s).PosSemidef := by
        have hω := HermitianMat.zero_le_iff.mp ω.nonneg
        simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω.conjTranspose_mul_mul_same (secP s)
      have htr0 : (secP s * ω.m * secP s).trace = 0 := by
        apply Complex.ext
        · change (pSec s : ℝ) = 0; exact hp0
        · have him := Complex.le_def.mp hpsd.trace_nonneg |>.2
          simpa using him.symm
      exact (Matrix.PosSemidef.trace_eq_zero_iff hpsd |>.mp htr0).symm
  -- Sector projection invariance of `ωSec s` when `pSec s > 0`
  have hsecP_ωSec : ∀ s : Sec, 0 < (pSec s : ℝ) → secP s * (ωSec s).m * secP s = (ωSec s).m := by
    intro s hs
    have h1 : ((pSec s : ℝ) : ℂ) • (secP s * (ωSec s).m * secP s) = ((pSec s : ℝ) : ℂ) • (ωSec s).m := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hωSec_mul s]
      have hsq : secP s * secP s = secP s := by rw [hsecP_mul s s]; simp
      calc secP s * (secP s * ω.m * secP s) * secP s
          = ((secP s * secP s) * ω.m) * (secP s * secP s) := by simp only [Matrix.mul_assoc]
        _ = secP s * ω.m * secP s := by rw [hsq]
    have hne : ((pSec s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    exact smul_right_injective _ hne h1
  -- Sector-purified ket `(U x ⊗ I) |Ψ_{ωSec s}⟩`
  let ψSec : Sec → Ket (D × D) := fun s => purifyState (ωSec s)
  let ρPurSec : Sec → X → MState (D × D) := fun s x =>
    MState.pure (applyLeftToKet (U x) (hU x) (ψSec s))
  -- KEY STEP 1: For EVERY sector `s` with `pSec s > 0`, `holevoInfo p (ρPurSec s) ≤ 4 * d * log 2`!
  let RSub := LinearMap.range (pauliCommMatrix P).mulVecLin
  have hRSub_card : Fintype.card RSub = 2 ^ (2 * d) := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := RSub)
    have hfin : Module.finrank (ZMod 2) RSub = 2 * d := by
      simpa [RSub, Matrix.rank] using hrank
    rw [hfin, ZMod.card] at hcard
    exact hcard
  let rep : RSub → (Fin M → ZMod 2) := fun w => Classical.choose w.2
  have hrep_spec : ∀ w : RSub, (pauliCommMatrix P).mulVec (rep w) = w.1 :=
    fun w => Classical.choose_spec w.2
  have hholevo_sec : ∀ s : Sec, 0 < (pSec s : ℝ) →
      WeakMeasurement.holevoInfo p (ρPurSec s) ≤ 4 * (d : ℝ) * Real.log 2 := by
    intro s hs
    -- Every pure state in `ρPurSec s` has `Sᵥₙ = 0`
    have hS0 : ∀ x : X, Sᵥₙ (ρPurSec s x) = 0 := fun x => Sᵥₙ_of_pure_zero _
    unfold WeakMeasurement.holevoInfo
    simp_rw [hS0, mul_zero, Finset.sum_const_zero, sub_zero]
    -- Show `mixMState p (ρPurSec s)` is supported on a subspace `W_s` spanned by `|RSub|^2 = 2^(4d)` vectors!
    let genVec : RSub × RSub → EuclideanSpace ℂ (D × D) := fun ww =>
      WithLp.toLp 2 fun q : D × D =>
        ∑ k : D, (pauliMat (pauliWord P (rep ww.1)) ⊗ₖ pauliMat (pauliWord P (rep ww.2))) q.1 k *
          (ψSec s).vec (k, q.2)
    let W : Submodule ℂ (EuclideanSpace ℂ (D × D)) := Submodule.span ℂ (Set.range genVec)
    have hW_dim : Module.finrank ℂ W ≤ 2 ^ (4 * d) := by
      classical
      have h1 : Module.finrank ℂ W ≤ (Finset.image genVec Finset.univ).card := by
        simpa [W, Set.toFinset_range] using finrank_span_le_card (R := ℂ) (Set.range genVec)
      have h2 : (Finset.image genVec Finset.univ).card ≤ Fintype.card (RSub × RSub) :=
        Finset.card_image_le.trans (by simp)
      have hle := h1.trans h2
      rw [Fintype.card_prod, hRSub_card, ← pow_add, show 2 * d + 2 * d = 4 * d by omega] at hle
      exact hle
    -- Crucial fact: `(secP s ⊗ I) |ψSec s⟩ = |ψSec s⟩`
    have hsecP_ψ : ∀ q : D × D, ∑ k : D, secP s q.1 k * (ψSec s).vec (k, q.2) = (ψSec s).vec q := by
      intro q
      -- Since `secP s * (ωSec s).m * secP s = (ωSec s).m`, every eigenvector `b j` with `λ_j > 0` satisfies `secP s *ᵥ b j = b j`
      have hlam_nn := (HermitianMat.zero_le_iff.mp (ωSec s).nonneg).eigenvalues_nonneg q.2
      by_cases h0 : (ωSec s).M.H.eigenvalues q.2 = 0
      · dsimp only [ψSec, purifyState]; rw [h0]; simp
      · have hpos : 0 < (ωSec s).M.H.eigenvalues q.2 := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        set bj := (ωSec s).M.H.eigenvectorBasis q.2
        have hbj_eig : (ωSec s).m *ᵥ bj.ofLp = ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
          simpa [bj] using (ωSec s).M.H.mulVec_eigenvectorBasis q.2
        have hn : star bj.ofLp ⬝ᵥ bj.ofLp = 1 := by
          have hno := (ωSec s).M.H.eigenvectorBasis.orthonormal.1 q.2
          have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) bj
          rw [EuclideanSpace.inner_eq_star_dotProduct, hno] at hi
          rw [dotProduct_comm]; simpa using hi
        -- Compute `‖(1 - secP s) bj‖^2 = ⟨bj, (1 - secP s) bj⟩ = 0` from `secP s * ωSec * secP s = ωSec`
        have hsecPbj : secP s *ᵥ bj.ofLp = bj.ofLp := by
          have hinner_eq : star bj.ofLp ⬝ᵥ (secP s *ᵥ bj.ofLp) = 1 := by
            have h1 : star bj.ofLp ⬝ᵥ ((ωSec s).m *ᵥ bj.ofLp) = ((ωSec s).M.H.eigenvalues q.2 : ℂ) := by
              rw [hbj_eig, dotProduct_smul, smul_eq_mul, hn, mul_one]
            have h2 : star bj.ofLp ⬝ᵥ ((ωSec s).m *ᵥ bj.ofLp) =
                star (secP s *ᵥ bj.ofLp) ⬝ᵥ ((ωSec s).m *ᵥ (secP s *ᵥ bj.ofLp)) := by
              have hst : star bj.ofLp ᵥ* secP s = star (secP s *ᵥ bj.ofLp) := by
                rw [Matrix.star_mulVec, (hsecP_H s).eq]
              conv_lhs => rw [← hsecP_ωSec s hs]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, hst]
            -- Also `secP s` commutes with `(ωSec s).m`, so `ωSec * (secP s bj) = λ_j (secP s bj)`!
            have hcomm_ω : secP s * (ωSec s).m = (ωSec s).m * secP s := by
              calc secP s * (ωSec s).m = secP s * (secP s * (ωSec s).m * secP s) := by rw [hsecP_ωSec s hs]
                _ = (secP s * secP s) * (ωSec s).m * secP s := by simp only [Matrix.mul_assoc]
                _ = secP s * (ωSec s).m * secP s := by simp only [hsecP_mul s s, ↓reduceIte]
                _ = secP s * (ωSec s).m * (secP s * secP s) := by simp only [hsecP_mul s s, ↓reduceIte]
                _ = (secP s * (ωSec s).m * secP s) * secP s := by simp only [Matrix.mul_assoc]
                _ = (ωSec s).m * secP s := by rw [hsecP_ωSec s hs]
            have hsecP_eig : (ωSec s).m *ᵥ (secP s *ᵥ bj.ofLp) =
                ((ωSec s).M.H.eigenvalues q.2 : ℂ) • (secP s *ᵥ bj.ofLp) := by
              rw [Matrix.mulVec_mulVec, ← hcomm_ω, ← Matrix.mulVec_mulVec, hbj_eig, Matrix.mulVec_smul]
            rw [h1, hsecP_eig, dotProduct_smul, smul_eq_mul] at h2
            have hstar : star (secP s *ᵥ bj.ofLp) ⬝ᵥ (secP s *ᵥ bj.ofLp) = star bj.ofLp ⬝ᵥ (secP s *ᵥ bj.ofLp) := by
              rw [Matrix.star_mulVec, (hsecP_H s).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                hsecP_mul s s]
              simp only [↓reduceIte]
            rw [hstar] at h2
            have hne : ((ωSec s).M.H.eigenvalues q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
            exact mul_left_cancel₀ hne (by rw [mul_one]; exact h2.symm)
          -- Hence `‖bj - secP s *ᵥ bj‖^2 = 0`
          have hdiff0 : star (bj.ofLp - secP s *ᵥ bj.ofLp) ⬝ᵥ (bj.ofLp - secP s *ᵥ bj.ofLp) = 0 := by
            have hcross1 : star (secP s *ᵥ bj.ofLp) ⬝ᵥ bj.ofLp = 1 := by
              rw [Matrix.star_mulVec, (hsecP_H s).eq, ← Matrix.dotProduct_mulVec, hinner_eq]
            have hcross2 : star (secP s *ᵥ bj.ofLp) ⬝ᵥ (secP s *ᵥ bj.ofLp) = 1 := by
              rw [Matrix.star_mulVec, (hsecP_H s).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                hsecP_mul s s]
              simp only [↓reduceIte, hinner_eq]
            simp only [star_sub, sub_dotProduct, dotProduct_sub, hn, hinner_eq, hcross1, hcross2]
            ring
          have hnorm0 : ‖WithLp.toLp 2 (bj.ofLp - secP s *ᵥ bj.ofLp)‖ ^ 2 = 0 := by
            have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (bj.ofLp - secP s *ᵥ bj.ofLp))
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hdiff0] at h
            have h0 : (‖WithLp.toLp 2 (bj.ofLp - secP s *ᵥ bj.ofLp)‖ : ℂ) ^ 2 = 0 := h.symm
            rw [← Complex.ofReal_pow] at h0
            exact Complex.ofReal_eq_zero.mp h0
          have hv0 : bj.ofLp - secP s *ᵥ bj.ofLp = 0 := by
            have := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
            exact congrArg WithLp.ofLp this
          exact (sub_eq_zero.mp hv0).symm
        have hq1 := congrFun hsecPbj q.1
        dsimp only [ψSec, purifyState]
        calc ∑ k : D, secP s q.1 k * (((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℝ) : ℂ) * bj.ofLp k)
            = ((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℝ) : ℂ) * (∑ k : D, secP s q.1 k * bj.ofLp k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℝ) : ℂ) * (secP s *ᵥ bj.ofLp) q.1 := rfl
          _ = ((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℝ) : ℂ) * bj.ofLp q.1 := by rw [hq1]
    -- Every `(A ⊗ I) |ψSec s⟩` for `A ∈ InPairPauliSubalg P` lies in `W`!
    have hAlg_mem_W : ∀ A : Matrix D D ℂ, A ∈ InPairPauliSubalg P →
        (WithLp.toLp 2 fun q : D × D => ∑ k : D, A q.1 k * (ψSec s).vec (k, q.2)) ∈ W := by
      intro A hA
      induction hA using Submodule.span_induction with
      | mem B hB =>
          rcases hB with ⟨⟨u₁, u₂⟩, rfl⟩
          -- Decompose `u_i = rep(Γ u_i) + k_i` with `k_i ∈ ker(Γ)`
          let w₁ : RSub := ⟨(pauliCommMatrix P).mulVec u₁, u₁, rfl⟩
          let w₂ : RSub := ⟨(pauliCommMatrix P).mulVec u₂, u₂, rfl⟩
          have hk₁ : (pauliCommMatrix P).mulVec (u₁ + rep w₁) = 0 := by
            rw [Matrix.mulVec_add, hrep_spec w₁]
            funext i; simp only [Pi.add_apply, Pi.zero_apply, w₁]; exact CharTwo.add_self_eq_zero _
          have hk₂ : (pauliCommMatrix P).mulVec (u₂ + rep w₂) = 0 := by
            rw [Matrix.mulVec_add, hrep_spec w₂]
            funext i; simp only [Pi.add_apply, Pi.zero_apply, w₂]; exact CharTwo.add_self_eq_zero _
          obtain ⟨c₁, hc₁⟩ := central_pauliWord_mul_sectorProj P hk₁ s.1
          obtain ⟨c₂, hc₂⟩ := central_pauliWord_mul_sectorProj P hk₂ s.2
          have hu₁ : u₁ = rep w₁ + (u₁ + rep w₁) := by
            funext i; simp only [Pi.add_apply]
            rw [add_comm (u₁ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          have hu₂ : u₂ = rep w₂ + (u₂ + rep w₂) := by
            funext i; simp only [Pi.add_apply]
            rw [add_comm (u₂ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          have hP₁ : ∃ α₁ : ℂ, pauliMat (pauliWord P u₁) * centralSectorProj P s.1 =
              α₁ • (pauliMat (pauliWord P (rep w₁)) * centralSectorProj P s.1) := by
            have hm := pauliMat_mul_eq_phase (pauliWord P (rep w₁)) (pauliWord P (u₁ + rep w₁))
            have hne : pauliPhase (pauliWord P (rep w₁)) (pauliWord P (u₁ + rep w₁)) ≠ 0 := by
              intro h0; have := norm_pauliPhase (pauliWord P (rep w₁)) (pauliWord P (u₁ + rep w₁))
              rw [h0, norm_zero] at this; norm_num at this
            rw [← pauliWord_add, ← hu₁] at hm
            refine ⟨(pauliPhase (pauliWord P (rep w₁)) (pauliWord P (u₁ + rep w₁)))⁻¹ * c₁, ?_⟩
            have hinv : pauliMat (pauliWord P u₁) =
                (pauliPhase (pauliWord P (rep w₁)) (pauliWord P (u₁ + rep w₁)))⁻¹ •
                  (pauliMat (pauliWord P (rep w₁)) * pauliMat (pauliWord P (u₁ + rep w₁))) := by
              rw [hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [hinv, Matrix.smul_mul, Matrix.mul_assoc, hc₁, Matrix.mul_smul, smul_smul]
          have hP₂ : ∃ α₂ : ℂ, pauliMat (pauliWord P u₂) * centralSectorProj P s.2 =
              α₂ • (pauliMat (pauliWord P (rep w₂)) * centralSectorProj P s.2) := by
            have hm := pauliMat_mul_eq_phase (pauliWord P (rep w₂)) (pauliWord P (u₂ + rep w₂))
            have hne : pauliPhase (pauliWord P (rep w₂)) (pauliWord P (u₂ + rep w₂)) ≠ 0 := by
              intro h0; have := norm_pauliPhase (pauliWord P (rep w₂)) (pauliWord P (u₂ + rep w₂))
              rw [h0, norm_zero] at this; norm_num at this
            rw [← pauliWord_add, ← hu₂] at hm
            refine ⟨(pauliPhase (pauliWord P (rep w₂)) (pauliWord P (u₂ + rep w₂)))⁻¹ * c₂, ?_⟩
            have hinv : pauliMat (pauliWord P u₂) =
                (pauliPhase (pauliWord P (rep w₂)) (pauliWord P (u₂ + rep w₂)))⁻¹ •
                  (pauliMat (pauliWord P (rep w₂)) * pauliMat (pauliWord P (u₂ + rep w₂))) := by
              rw [hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [hinv, Matrix.smul_mul, Matrix.mul_assoc, hc₂, Matrix.mul_smul, smul_smul]
          rcases hP₁ with ⟨α₁, hα₁⟩
          rcases hP₂ with ⟨α₂, hα₂⟩
          have hvec_eq : (WithLp.toLp 2 fun q : D × D =>
              ∑ k : D, (pauliMat (pauliWord P u₁) ⊗ₖ pauliMat (pauliWord P u₂)) q.1 k * (ψSec s).vec (k, q.2)) =
              (α₁ * α₂) • genVec (w₁, w₂) := by
            ext q
            change (∑ k : D, (pauliMat (pauliWord P u₁) ⊗ₖ pauliMat (pauliWord P u₂)) q.1 k *
              (ψSec s).vec (k, q.2)) = (α₁ * α₂) * ∑ k : D,
                (pauliMat (pauliWord P (rep w₁)) ⊗ₖ pauliMat (pauliWord P (rep w₂))) q.1 k *
                  (ψSec s).vec (k, q.2)
            have hmat_eq : (pauliMat (pauliWord P u₁) ⊗ₖ pauliMat (pauliWord P u₂)) * secP s =
                (α₁ * α₂) • ((pauliMat (pauliWord P (rep w₁)) ⊗ₖ pauliMat (pauliWord P (rep w₂))) * secP s) := by
              dsimp only [secP]
              rw [← Matrix.mul_kronecker_mul, hα₁, hα₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
                smul_smul, Matrix.mul_kronecker_mul]
            have hstep1 : ∀ M' : Matrix D D ℂ,
                ∑ k : D, M' q.1 k * (ψSec s).vec (k, q.2) =
                ∑ l : D, (M' * secP s) q.1 l * (ψSec s).vec (l, q.2) := by
              intro M'
              conv_lhs =>
                arg 2; ext k
                rw [← hsecP_ψ (k, q.2)]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hstep1 (pauliMat (pauliWord P u₁) ⊗ₖ pauliMat (pauliWord P u₂)), hmat_eq,
              hstep1 (pauliMat (pauliWord P (rep w₁)) ⊗ₖ pauliMat (pauliWord P (rep w₂)))]
            simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hvec_eq]
          exact Submodule.smul_mem W (α₁ * α₂) (Submodule.subset_span ⟨(w₁, w₂), rfl⟩)
      | zero =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (0 : Matrix D D ℂ) q.1 k * (ψSec s).vec (k, q.2)) = 0 := by
            ext q; simp
          rw [this]; exact W.zero_mem
      | add B₁ B₂ _ _ ih₁ ih₂ =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (B₁ + B₂) q.1 k * (ψSec s).vec (k, q.2)) =
              (WithLp.toLp 2 fun q : D × D => ∑ k : D, B₁ q.1 k * (ψSec s).vec (k, q.2)) +
              (WithLp.toLp 2 fun q : D × D => ∑ k : D, B₂ q.1 k * (ψSec s).vec (k, q.2)) := by
            ext q; simp [add_mul, Finset.sum_add_distrib]
          rw [this]; exact W.add_mem ih₁ ih₂
      | smul c B _ ihB =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (c • B) q.1 k * (ψSec s).vec (k, q.2)) =
              c • (WithLp.toLp 2 fun q : D × D => ∑ k : D, B q.1 k * (ψSec s).vec (k, q.2)) := by
            ext q; simp [Finset.mul_sum, mul_assoc]
          rw [this]; exact W.smul_mem c ihB
    -- Now verify `mixMState p (ρPurSec s)` annihilates `Wᗮ`
    have hsupp : ∀ v : EuclideanSpace ℂ (D × D), v ∈ Wᗮ →
        (mixMState p (ρPurSec s)).m *ᵥ v.ofLp = 0 := by
      intro v hv
      ext q
      change ((∑ x : X, ((p x : ℝ) : ℂ) • (MState.pure (applyLeftToKet (U x) (hU x) (ψSec s))).m) *ᵥ v.ofLp) q = 0
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hket_W : WithLp.toLp 2 (applyLeftToKet (U x) (hU x) (ψSec s)).vec ∈ W :=
        hAlg_mem_W (U x) (hAlg x)
      have horth : @inner ℂ _ _ (WithLp.toLp 2 (applyLeftToKet (U x) (hU x) (ψSec s)).vec) v = 0 :=
        (Submodule.mem_orthogonal W v).mp hv _ hket_W
      have hdot : ∑ r : D × D, star ((applyLeftToKet (U x) (hU x) (ψSec s)).vec r) * v.ofLp r = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
      have hmv : ((MState.pure (applyLeftToKet (U x) (hU x) (ψSec s))).m *ᵥ v.ofLp) q = 0 := by
        change ∑ r : D × D, (applyLeftToKet (U x) (hU x) (ψSec s)).vec q *
          star ((applyLeftToKet (U x) (hU x) (ψSec s)).vec r) * v.ofLp r = 0
        have hfac : ∑ r : D × D, (applyLeftToKet (U x) (hU x) (ψSec s)).vec q *
            star ((applyLeftToKet (U x) (hU x) (ψSec s)).vec r) * v.ofLp r =
            (applyLeftToKet (U x) (hU x) (ψSec s)).vec q *
              ∑ r : D × D, star ((applyLeftToKet (U x) (hU x) (ψSec s)).vec r) * v.ofLp r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hfac, hdot, mul_zero]
      rw [hmv, mul_zero]
    have hle := Sᵥₙ_le_log_of_support_dim (mixMState p (ρPurSec s)) W (Nat.one_le_pow _ _ (by norm_num)) hW_dim hsupp
    calc Sᵥₙ (mixMState p (ρPurSec s)) ≤ Real.log ((2 ^ (4 * d) : ℕ) : ℝ) := hle
      _ = Real.log ((2 : ℝ) ^ (4 * d)) := by push_cast; rfl
      _ = ((4 * d : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (4 * d)
      _ = 4 * (d : ℝ) * Real.log 2 := by push_cast; ring
  -- KEY STEP 2: Assemble block-diagonal sector-purified state `ρFull x := cqState pSec (fun s => ρPurSec s x)`
  -- and apply `qMutualInfo_strong_subadditivity` to discard the purification and sector label!
  let ρFull : X → MState (Sec × (D × D)) := fun x => cqState pSec (fun s => ρPurSec s x)
  have hholevo_full : WeakMeasurement.holevoInfo p ρFull ≤ 4 * (d : ℝ) * Real.log 2 := by
    have hmix_eq : mixMState p ρFull = cqState pSec (fun s => mixMState p (ρPurSec s)) := by
      apply MState.ext_m
      ext ⟨s₁, q₁⟩ ⟨s₂, q₂⟩
      change (∑ x : X, ((p x : ℝ) : ℂ) •
        blockDiagGen (fun s : Sec => ((pSec s : ℝ) : ℂ) • (ρPurSec s x).m)) (s₁, q₁) (s₂, q₂) =
        blockDiagGen (fun s : Sec => ((pSec s : ℝ) : ℂ) • (mixMState p (ρPurSec s)).m) (s₁, q₁) (s₂, q₂)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockDiagGen, Matrix.of_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        simp only [↓reduceIte]
        have hmix_m : (mixMState p (ρPurSec s₁)).m q₁ q₂ = ∑ x : X, ((p x : ℝ) : ℂ) * (ρPurSec s₁ x).m q₁ q₂ := by
          change (∑ x : X, ((p x : ℝ) : ℂ) • (ρPurSec s₁ x).m) q₁ q₂ = _
          simp [Matrix.sum_apply, Matrix.smul_apply]
        rw [hmix_m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · simp [hs]
    have hS_mix := cqState_Sᵥₙ pSec (fun s => mixMState p (ρPurSec s))
    have hS_x : ∀ x : X, Sᵥₙ (ρFull x) = ∑ s : Sec, Real.negMulLog (pSec s : ℝ) := fun x => by
      have h1 := cqState_Sᵥₙ pSec (fun s => ρPurSec s x)
      have h0 : ∀ s : Sec, Sᵥₙ (ρPurSec s x) = 0 := fun s => Sᵥₙ_of_pure_zero _
      simp_rw [h0, mul_zero, Finset.sum_const_zero, add_zero] at h1
      exact h1
    unfold WeakMeasurement.holevoInfo
    rw [hmix_eq, hS_mix]
    simp_rw [hS_x, ← Finset.sum_mul, p.normalized, one_mul, add_sub_cancel_left]
    calc ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (mixMState p (ρPurSec s))
        ≤ ∑ s : Sec, (pSec s : ℝ) * (4 * (d : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : 0 < (pSec s : ℝ)
          · have hhs := hholevo_sec s hs
            unfold WeakMeasurement.holevoInfo at hhs
            have h0 : ∀ x : X, Sᵥₙ (ρPurSec s x) = 0 := fun x => Sᵥₙ_of_pure_zero _
            simp_rw [h0, mul_zero, Finset.sum_const_zero, sub_zero] at hhs
            exact mul_le_mul_of_nonneg_left hhs hs.le
          · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
            rw [hp0, zero_mul, zero_mul]
      _ = (∑ s : Sec, (pSec s : ℝ)) * (4 * (d : ℝ) * Real.log 2) := (Finset.sum_mul _ _ _).symm
      _ = 4 * (d : ℝ) * Real.log 2 := by rw [pSec.normalized, one_mul]
  -- Now relate `cqState p ρ_dep` to `cqState p ρFull` by tracing out `(Sec, D_ref)` via SSA!
  -- Reorder `X × (Sec × (D × D))` as `X × (D × (Sec × D))` via an explicit equivalence
  let eDrop : (Sec × (D × D)) ≃ (D × (Sec × D)) :=
    { toFun := fun ⟨s, d₁, d₂⟩ => (d₁, (s, d₂))
      invFun := fun ⟨d₁, s, d₂⟩ => (s, (d₁, d₂))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let ρReord : X → MState (D × (Sec × D)) := fun x => (ρFull x).relabel eDrop.symm
  have htrace_eq : ∀ x : X, (ρReord x).traceRight = ρ_dep x := by
    intro x
    apply MState.ext_m
    ext a b
    change ∑ sr : Sec × D, (ρFull x).m (sr.1, a, sr.2) (sr.1, b, sr.2) = (ρ_dep x).m a b
    rw [Fintype.sum_prod_type]
    have hsec : ∀ s : Sec,
        ∑ r : D, (ρFull x).m (s, a, r) (s, b, r) =
          (secP s * (mstateConj (U x) (hU x) ω).m * secP s) a b := by
      intro s
      have htr_r := congrFun (congrFun (congrArg MState.m (applyLeftToKet_traceRight (U x) (hU x) (ωSec s))) a) b
      have h1 : ∑ r : D, (ρFull x).m (s, a, r) (s, b, r) =
          ((pSec s : ℝ) : ℂ) * (mstateConj (U x) (hU x) (ωSec s)).m a b := by
        change ∑ r : D, blockDiagGen (fun s' : Sec => ((pSec s' : ℝ) : ℂ) • (ρPurSec s' x).m)
          (s, (a, r)) (s, (b, r)) = _
        simp only [blockDiagGen, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        exact congrArg (((pSec s : ℝ) : ℂ) * ·) htr_r
      rw [h1]
      have hcommU : U x * secP s = secP s * U x := inPairPauliSubalg_comm_sectorProj P (hAlg x) s.1 s.2
      have hcommU' : (U x)ᴴ * secP s = secP s * (U x)ᴴ := by
        have h := congrArg Matrix.conjTranspose hcommU
        simpa [Matrix.conjTranspose_mul, (hsecP_H s).eq] using h.symm
      have hmat : ((pSec s : ℝ) : ℂ) • (mstateConj (U x) (hU x) (ωSec s)).m =
          secP s * (mstateConj (U x) (hU x) ω).m * secP s := by
        change ((pSec s : ℝ) : ℂ) • (U x * (ωSec s).m * (U x)ᴴ) = secP s * (U x * ω.m * (U x)ᴴ) * secP s
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hωSec_mul s]
        calc U x * (secP s * ω.m * secP s) * (U x)ᴴ
            = (U x * secP s) * ω.m * (secP s * (U x)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (secP s * U x) * ω.m * ((U x)ᴴ * secP s) := by rw [hcommU, ← hcommU']
          _ = secP s * (U x * ω.m * (U x)ᴴ) * secP s := by simp only [Matrix.mul_assoc]
      exact congrFun (congrFun hmat a) b
    simp_rw [hsec]
    change ∑ s : Sec, (secP s * (mstateConj (U x) (hU x) ω).m * secP s) a b =
      (∑ s : Sec, secP s * (mstateConj (U x) (hU x) ω).m * secP s) a b
    simp [Matrix.sum_apply]
  have hcq_trace : (cqState p ρReord).assoc'.traceRight = cqState p ρ_dep := by
    apply MState.ext_m
    ext ⟨x₁, a⟩ ⟨x₂, b⟩
    change ∑ sr : Sec × D, blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρReord x).m)
      (x₁, (a, sr)) (x₂, (b, sr)) =
      blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ_dep x).m) (x₁, a) (x₂, b)
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [blockDiagGen, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]
      congr 1
      exact congrFun (congrFun (congrArg MState.m (htrace_eq x₁)) a) b
    · simp [blockDiagGen, hx]
  have hcq_reord_mi : qMutualInfo (cqState p ρReord) = WeakMeasurement.holevoInfo p ρFull := by
    rw [qMutualInfo_cqState_eq_holevoInfo]
    unfold WeakMeasurement.holevoInfo
    have hmix_reord : mixMState p ρReord = (mixMState p ρFull).relabel eDrop.symm := by
      apply MState.ext_m; ext u v
      change (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m.submatrix eDrop.symm eDrop.symm) u v =
        (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m) (eDrop.symm u) (eDrop.symm v)
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [hmix_reord, Sᵥₙ_relabel]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ρReord x = (ρFull x).relabel eDrop.symm from rfl, Sᵥₙ_relabel]
  have hssa := qMutualInfo_strong_subadditivity (cqState p ρReord)
  rw [hcq_trace, hcq_reord_mi, qMutualInfo_cqState_eq_holevoInfo] at hssa
  exact hssa.trans hholevo_full

end CentralPauliDephasing

/-! ## Section 3: Proposition E.4 (`prop:pair-nocap`, `app_full_pair.tex`) -/

section PropPairNoCap

/-- Rescaled Bell comparison charge `D_i = max(0, |z - b * m̄|^2 / (η₀^2 a^4) - 1)`
    (`sec_pauli_core.tex:75`, `app_full_pair.tex:42`). -/
def bellCharge (η₀ a b mbar z : ℝ) : ℝ :=
  max 0 ((z - b * mbar) ^ 2 / (η₀ ^ 2 * a ^ 4) - 1)

lemma bellCharge_nonneg (η₀ a b mbar z : ℝ) : 0 ≤ bellCharge η₀ a b mbar z :=
  le_max_left _ _

/-- Exact rescaled verification error bound (`eq:ratio-charge`, `sec_pauli_core.tex:82–86`,
    used in `app_full_pair.tex:43–44`):
    on a pass `|z| ≥ p/2` with pilot accuracy `|p - b^2| ≤ η₀ a^2`, `|b| ≥ a`, and
    readout bias `|h̄ - m̄| ≤ u^2 ≤ (η₀ / 2) a`, we have
    `|(p / z) h̄ - b| ≤ 4 η₀ a √(1 + D)`. -/
theorem rescaled_verification_bias_bound {η₀ a u b p mbar hbar z : ℝ}
    (hη0 : 0 < η₀) (hη_le : η₀ ≤ 1 / 128) (ha : 0 < a)
    (hb : a ≤ |b|) (hpilot : |p - b ^ 2| ≤ η₀ * a ^ 2)
    (hpass : p / 2 ≤ |z|) (hbias : |hbar - mbar| ≤ u ^ 2)
    (hu : 2 * u ^ 2 ≤ η₀ * a) :
    |(p / z) * hbar - b| ≤ 4 * η₀ * a * Real.sqrt (1 + bellCharge η₀ a b mbar z) := by
  have hb_pos : 0 < |b| := lt_of_lt_of_le ha hb
  have hb_ne : b ≠ 0 := abs_pos.mp hb_pos
  have ha2_le_b2 : a ^ 2 ≤ b ^ 2 := by
    have := mul_le_mul hb hb ha.le hb_pos.le
    rw [← sq, ← sq, sq_abs] at this; exact this
  have hp_pos : 0 < p := by
    have h1 := (abs_sub_le_iff.mp hpilot).2
    nlinarith
  have hz_pos : 0 < |z| := lt_of_lt_of_le (by linarith) hpass
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  have hrat_le : |p / z| ≤ 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hz_pos]
    linarith
  -- Insert `(p / z) * mbar` and `p / b`
  have hdecomp : (p / z) * hbar - b =
      (p / z) * (hbar - mbar) + (p - b ^ 2) / b + (p / z) * (b * mbar - z) / b := by
    field_simp [hz_ne, hb_ne]; ring
  have htri : |(p / z) * hbar - b| ≤
      2 * u ^ 2 + (|p - b ^ 2| + 2 * |z - b * mbar|) / |b| := by
    rw [hdecomp]
    have h1 : |(p / z) * (hbar - mbar)| ≤ 2 * u ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hrat_le hbias (abs_nonneg _) (by norm_num)
    have h2 : |(p - b ^ 2) / b| = |p - b ^ 2| / |b| := abs_div _ _
    have h3 : |(p / z) * (b * mbar - z) / b| ≤ 2 * |z - b * mbar| / |b| := by
      rw [abs_div, abs_mul, abs_sub_comm (b * mbar) z]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrat_le (abs_nonneg _)) hb_pos.le
    calc |(p / z) * (hbar - mbar) + (p - b ^ 2) / b + (p / z) * (b * mbar - z) / b|
        ≤ |(p / z) * (hbar - mbar) + (p - b ^ 2) / b| + |(p / z) * (b * mbar - z) / b| := abs_add_le _ _
      _ ≤ |(p / z) * (hbar - mbar)| + |(p - b ^ 2) / b| + |(p / z) * (b * mbar - z) / b| := by
            linarith [abs_add_le ((p / z) * (hbar - mbar)) ((p - b ^ 2) / b)]
      _ ≤ 2 * u ^ 2 + |p - b ^ 2| / |b| + 2 * |z - b * mbar| / |b| := by linarith
      _ = 2 * u ^ 2 + (|p - b ^ 2| + 2 * |z - b * mbar|) / |b| := by ring
  -- Bound `|z - b * mbar| ≤ η₀ * a^2 * √(1 + bellCharge)`
  have hz_err : |z - b * mbar| ≤ η₀ * a ^ 2 * Real.sqrt (1 + bellCharge η₀ a b mbar z) := by
    have hden_pos : 0 < η₀ ^ 2 * a ^ 4 := by positivity
    have hle_sq : (z - b * mbar) ^ 2 ≤ (η₀ * a ^ 2) ^ 2 * (1 + bellCharge η₀ a b mbar z) := by
      have hmax : (z - b * mbar) ^ 2 / (η₀ ^ 2 * a ^ 4) ≤ 1 + bellCharge η₀ a b mbar z := by
        unfold bellCharge; linarith [le_max_right (0 : ℝ) ((z - b * mbar) ^ 2 / (η₀ ^ 2 * a ^ 4) - 1)]
      rw [div_le_iff₀ hden_pos] at hmax
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    exact hsqrt
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + bellCharge η₀ a b mbar z) := by
    have : (1 : ℝ) ≤ 1 + bellCharge η₀ a b mbar z := by linarith [bellCharge_nonneg η₀ a b mbar z]
    simpa using Real.sqrt_le_sqrt this
  have hdiv1 : |p - b ^ 2| / |b| ≤ η₀ * a := by
    rw [div_le_iff₀ hb_pos]
    calc |p - b ^ 2| ≤ η₀ * a ^ 2 := hpilot
      _ = η₀ * a * a := by ring
      _ ≤ η₀ * a * |b| := mul_le_mul_of_nonneg_left hb (by positivity)
  have hdiv2 : 2 * |z - b * mbar| / |b| ≤ 2 * η₀ * a * Real.sqrt (1 + bellCharge η₀ a b mbar z) := by
    rw [div_le_iff₀ hb_pos]
    calc 2 * |z - b * mbar|
        ≤ 2 * (η₀ * a ^ 2 * Real.sqrt (1 + bellCharge η₀ a b mbar z)) := by linarith
      _ = 2 * η₀ * a * Real.sqrt (1 + bellCharge η₀ a b mbar z) * a := by ring
      _ ≤ 2 * η₀ * a * Real.sqrt (1 + bellCharge η₀ a b mbar z) * |b| :=
          mul_le_mul_of_nonneg_left hb (by positivity)
  have hlin : (|p - b ^ 2| + 2 * |z - b * mbar|) / |b| = |p - b ^ 2| / |b| + 2 * |z - b * mbar| / |b| :=
    add_div _ _ _
  nlinarith [hlin]

/-- Deterministic cost lemmas for two-copy training + single-copy verification voting
    (`app_full_pair.tex:41–46`):
    under pilot accuracy `|p - b^2| ≤ η₀ a^2`, `|b| ≥ a`, `η₀ ≤ 1/128`, `2 u^2 ≤ η₀ a`,
    zero new charge `bellCharge = 0`, and accurate final readings `|ĥ_tr - h̄_tr| ≤ a/8`,
    `|ĥ_v - h̄_v| ≤ a/8`:
    1. A comparison miss (`|z| < p/2`) costs at least `a^2 / 9` in squared verification drift `(m̄_v - b)^2`.
    2. On a pass (`|z| ≥ p/2`), the corrected verification reading `(p / z) ĥ_v` has the EXACT sign
       of `b` (strictly nonzero with `((p / z) ĥ_v) * b > 0`).
    3. Hence a wrong vote is impossible (if `sgn(ĥ_tr) = sgn((p/z) ĥ_v)` and nonzero, then `ĥ_tr * b > 0`),
       and any tie or disagreement (`ĥ_tr * b ≤ 0`) costs at least `(7 a / 8)^2 > a^2 / 9` in
       squared training bias `(h̄_tr - b)^2`. -/
theorem pair_nocap_deterministic_vote_costs {η₀ a u b p mv hv htr z hv_hat htr_hat : ℝ}
    (hη0 : 0 < η₀) (hη_le : η₀ ≤ 1 / 128) (ha : 0 < a)
    (hb : a ≤ |b|) (hpilot : |p - b ^ 2| ≤ η₀ * a ^ 2)
    (hbias : |hv - mv| ≤ u ^ 2) (hu : 2 * u ^ 2 ≤ η₀ * a)
    (hD0 : bellCharge η₀ a b mv z = 0)
    (hacc_v : |hv_hat - hv| ≤ a / 8) (hacc_tr : |htr_hat - htr| ≤ a / 8) :
    (|z| < p / 2 → a ^ 2 / 9 ≤ (mv - b) ^ 2) ∧
    (p / 2 ≤ |z| → 0 < ((p / z) * hv_hat) * b) ∧
    (htr_hat * b ≤ 0 → (7 * a / 8) ^ 2 ≤ (htr - b) ^ 2) := by
  have hb_pos : 0 < |b| := lt_of_lt_of_le ha hb
  have ha2_le_b2 : a ^ 2 ≤ b ^ 2 := by
    have := mul_le_mul hb hb ha.le hb_pos.le
    rw [← sq, ← sq, sq_abs] at this; exact this
  -- Zero charge means `|z - b * mv| ≤ η₀ * a^2`
  have hz_acc : |z - b * mv| ≤ η₀ * a ^ 2 := by
    have hmax : (z - b * mv) ^ 2 / (η₀ ^ 2 * a ^ 4) - 1 ≤ 0 := by
      rw [← hD0]; exact le_max_right _ _
    have hden_pos : 0 < η₀ ^ 2 * a ^ 4 := by positivity
    have hle_sq : (z - b * mv) ^ 2 ≤ (η₀ * a ^ 2) ^ 2 := by
      have : (z - b * mv) ^ 2 / (η₀ ^ 2 * a ^ 4) ≤ 1 := by linarith
      rw [div_le_iff₀ hden_pos] at this
      nlinarith
    have hsq := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsq
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Comparison miss `|z| < p / 2` → `(mv - b)^2 ≥ a^2 / 9`
    intro hmiss
    have hp_le : p ≤ b ^ 2 + η₀ * a ^ 2 := by linarith [(abs_sub_le_iff.mp hpilot).1]
    have htri : |b| * |b - mv| ≥ b ^ 2 - |z| - |z - b * mv| := by
      have h1 : b ^ 2 = b * (b - mv) + (b * mv - z) + z := by ring
      have h2 : |b ^ 2| ≤ |b * (b - mv)| + |b * mv - z| + |z| := by
        rw [h1]
        linarith [abs_add_le (b * (b - mv) + (b * mv - z)) z, abs_add_le (b * (b - mv)) (b * mv - z)]
      rw [abs_of_nonneg (sq_nonneg b), abs_mul, abs_sub_comm (b * mv) z] at h2
      linarith
    have hbmv : |b| * |b - mv| ≥ b ^ 2 / 2 - (3 / 2 : ℝ) * η₀ * a ^ 2 := by linarith
    have hge_third : |b| / 3 ≤ |b - mv| := by
      have hmul : |b| * (|b| / 3) ≤ |b| * |b - mv| := by
        have hsqb : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
        nlinarith
      exact le_of_mul_le_mul_left hmul hb_pos
    have ha3 : a / 3 ≤ |mv - b| := by rw [abs_sub_comm]; linarith
    have hsq := mul_le_mul ha3 ha3 (by positivity) (abs_nonneg _)
    rw [← sq, ← sq, sq_abs] at hsq
    linarith
  · -- (2) Pass certifies verification sign: `|(p / z) * hv_hat - b| < |b|` ⇒ `((p/z) * hv_hat) * b > 0`
    intro hpass
    have hp_pos : 0 < p := by nlinarith [(abs_sub_le_iff.mp hpilot).2]
    have hz_pos : 0 < |z| := lt_of_lt_of_le (by linarith) hpass
    have hrat_le : |p / z| ≤ 2 := by
      rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hz_pos]; linarith
    have hres := rescaled_verification_bias_bound hη0 hη_le ha hb hpilot hpass hbias hu
    rw [hD0, add_zero, Real.sqrt_one, mul_one] at hres
    have htot : |(p / z) * hv_hat - b| < |b| := by
      have hsplit : (p / z) * hv_hat - b = ((p / z) * hv - b) + (p / z) * (hv_hat - hv) := by ring
      have h1 : |(p / z) * (hv_hat - hv)| ≤ 2 * (a / 8) := by
        rw [abs_mul]; exact mul_le_mul hrat_le hacc_v (abs_nonneg _) (by norm_num)
      have h2 : |(p / z) * hv_hat - b| ≤ 4 * η₀ * a + 2 * (a / 8) := by
        rw [hsplit]; linarith [abs_add_le ((p / z) * hv - b) ((p / z) * (hv_hat - hv))]
      nlinarith
    rcases lt_or_gt_of_ne (abs_pos.mp hb_pos) with hb_neg | hb_pos'
    · rw [abs_of_neg hb_neg] at htot
      have hv_neg : (p / z) * hv_hat < 0 := by linarith [(abs_sub_lt_iff.mp htot).1]
      exact mul_pos_of_neg_of_neg hv_neg hb_neg
    · rw [abs_of_pos hb_pos'] at htot
      have hv_pos : 0 < (p / z) * hv_hat := by linarith [(abs_sub_lt_iff.mp htot).2]
      exact mul_pos hv_pos hb_pos'
  · -- (3) Wrong or tied training sign costs `≥ (7a / 8)^2` in `(htr - b)^2`
    intro hwrong
    have hdist : |b| ≤ |htr_hat - b| := by
      rcases lt_or_gt_of_ne (abs_pos.mp hb_pos) with hb_neg | hb_pos'
      · have hge : 0 ≤ htr_hat := nonneg_of_mul_nonpos_left hwrong hb_neg
        rw [abs_of_neg hb_neg, abs_of_nonneg (by linarith)]; linarith
      · have hle : htr_hat ≤ 0 := nonpos_of_mul_nonpos_left hwrong hb_pos'
        rw [abs_of_pos hb_pos', abs_of_nonpos (by linarith)]; linarith
    have htr_dist : 7 * a / 8 ≤ |htr - b| := by
      have htri : |htr_hat - b| ≤ |htr_hat - htr| + |htr - b| := by
        have : htr_hat - b = (htr_hat - htr) + (htr - b) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hsq := mul_le_mul htr_dist htr_dist (by positivity) (abs_nonneg _)
    rw [← sq, ← sq, sq_abs] at hsq
    exact hsq

/-- Exact wrong-vote probability inequality (`app_full_pair.tex:50–51`):
    for `ν ≥ 4`, `6 * ν * exp(-128 * ν) ≤ 2 ^ (-100 * ν)`. -/
lemma pair_nocap_wrong_vote_bound {ν : ℕ} (hν : 4 ≤ ν) :
    6 * (ν : ℝ) * Real.exp (-128 * (ν : ℝ)) ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
  have hν_r : (4 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h1 : (2 : ℝ) < Real.exp (7 / 10) := by
      have h10 : (2 : ℝ) ^ 10 < Real.exp 7 := by
        have he : (271 / 100 : ℝ) < Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpow : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
      by_contra hle; push Not at hle
      have h10' : (Real.exp (7 / 10)) ^ 10 ≤ (2 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 10
      rw [← Real.exp_nat_mul] at h10'; norm_num at h10'; linarith
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have h6ν : 6 * (ν : ℝ) ≤ Real.exp (6 * (ν : ℝ)) := by
    have := Real.add_one_le_exp (6 * (ν : ℝ)); linarith
  have hexp_pow : (2 : ℝ) ^ (-(100 * (ν : ℤ))) = Real.exp (-(100 * (ν : ℝ) * Real.log 2)) := by
    rw [zpow_neg, show (100 * (ν : ℤ)) = ((100 * ν : ℕ) : ℤ) by push_cast; ring, zpow_natCast, Real.exp_neg]
    have h1 : (2 : ℝ) ^ (100 * ν) = Real.exp ((100 * (ν : ℝ)) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; ring_nf
    rw [h1]
  rw [hexp_pow]
  calc 6 * (ν : ℝ) * Real.exp (-128 * (ν : ℝ))
      ≤ Real.exp (6 * (ν : ℝ)) * Real.exp (-128 * (ν : ℝ)) :=
        mul_le_mul_of_nonneg_right h6ν (Real.exp_pos _).le
    _ = Real.exp (-122 * (ν : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(100 * (ν : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr (by nlinarith)

/-- Exact two-copy retry-tree copy count (`app_full_pair.tex:51–54`):
    with training costing `3 N` per leaf, interior boundaries costing `2 k V(k) + k^2 N` with
    `2 V(1) ≤ N` and `V(k) = k * V(1)`, initial comparison + starts + final readings costing
    `2 V(ν) + ν N + 5 ν V(ν)`, for every power of two `ν = 2^e ≥ 4` the total copy count is
    at most `N ν^3 (3 + 6 (1 - 1/ν) + 2/ν^2 + 5/(2ν)) < 9 N ν^3`. -/
theorem pair_nocap_retry_copy_bound {N V1 e : ℕ} (hN_pos : 0 < N) (h2V : 2 * V1 ≤ N) (he : 2 ≤ e) :
    let ν := 2 ^ e
    let leaves := ν ^ 3 * (3 * N)
    let interior := ∑ j ∈ Finset.Icc 1 e, (ν / 2 ^ j) ^ 3 * (3 * (2 * (2 ^ j) * ((2 ^ j) * V1) + (2 ^ j) ^ 2 * N))
    let extra := 2 * (ν * V1) + ν * N + 5 * ν * (ν * V1)
    ((leaves + interior + extra : ℕ) : ℝ) ≤
      (N : ℝ) * (ν : ℝ) ^ 3 * (3 + 6 * (1 - 1 / (ν : ℝ)) + 2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ))) ∧
    ((leaves + interior + extra : ℕ) : ℝ) < 9 * (N : ℝ) * (ν : ℝ) ^ 3 := by
  intro ν leaves interior extra
  have hν_pos : 0 < ν := pow_pos (by norm_num) e
  have hν_ge4 : (4 : ℝ) ≤ (ν : ℝ) := by
    have : 4 ≤ ν := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    exact_mod_cast this
  have hν_rpos : (0 : ℝ) < (ν : ℝ) := by linarith
  have h2V_r : 2 * (V1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2V
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Bound interior sum using `∑_{j=1}^e (1 / 2^j) = 1 - 1 / 2^e`
  have hint_le : (interior : ℝ) ≤ 6 * (N : ℝ) * (ν : ℝ) ^ 3 * (1 - 1 / (ν : ℝ)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 e,
        (((ν / 2 ^ j) ^ 3 * (3 * (2 * 2 ^ j * (2 ^ j * V1) + (2 ^ j) ^ 2 * N)) : ℕ) : ℝ) ≤
          6 * (N : ℝ) * (ν : ℝ) ^ 3 * (1 / ((2 : ℝ) ^ j)) := by
      intro j hj
      have hje : j ≤ e := (Finset.mem_Icc.mp hj).2
      have hdiv : 2 ^ j ∣ ν := Nat.pow_dvd_pow 2 hje
      have hq : ((ν / 2 ^ j : ℕ) : ℝ) = (ν : ℝ) / ((2 : ℝ) ^ j) := by
        rw [Nat.cast_div hdiv (by positivity)]; push_cast; rfl
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hinner : ((3 * (2 * 2 ^ j * (2 ^ j * V1) + (2 ^ j) ^ 2 * N) : ℕ) : ℝ) ≤
          6 * ((2 : ℝ) ^ j) ^ 2 * (N : ℝ) := by
        push_cast; nlinarith [sq_nonneg ((2 : ℝ) ^ j)]
      calc (((ν / 2 ^ j) ^ 3 * (3 * (2 * 2 ^ j * (2 ^ j * V1) + (2 ^ j) ^ 2 * N)) : ℕ) : ℝ)
          = ((ν / 2 ^ j : ℕ) : ℝ) ^ 3 * ((3 * (2 * 2 ^ j * (2 ^ j * V1) + (2 ^ j) ^ 2 * N) : ℕ) : ℝ) := by
            push_cast; rfl
        _ ≤ ((ν : ℝ) / (2 : ℝ) ^ j) ^ 3 * (6 * ((2 : ℝ) ^ j) ^ 2 * (N : ℝ)) := by
            rw [hq]; exact mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 6 * (N : ℝ) * (ν : ℝ) ^ 3 * (1 / (2 : ℝ) ^ j) := by field_simp [h2j_pos.ne']
    have hgeom : ∑ j ∈ Finset.Icc 1 e, (1 / ((2 : ℝ) ^ j)) = 1 - 1 / (ν : ℝ) := by
      have hgen : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (1 / ((2 : ℝ) ^ j)) = 1 - 1 / ((2 : ℝ) ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [pow_succ]; field_simp [h2k.ne']; ring
      simpa [ν] using hgen e
    calc (interior : ℝ)
        = ∑ j ∈ Finset.Icc 1 e,
            (((ν / 2 ^ j) ^ 3 * (3 * (2 * 2 ^ j * (2 ^ j * V1) + (2 ^ j) ^ 2 * N)) : ℕ) : ℝ) := by
          dsimp only [interior]; push_cast; rfl
      _ ≤ ∑ j ∈ Finset.Icc 1 e, 6 * (N : ℝ) * (ν : ℝ) ^ 3 * (1 / (2 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = 6 * (N : ℝ) * (ν : ℝ) ^ 3 * ∑ j ∈ Finset.Icc 1 e, (1 / (2 : ℝ) ^ j) :=
          (Finset.mul_sum _ _ _).symm
      _ = 6 * (N : ℝ) * (ν : ℝ) ^ 3 * (1 - 1 / (ν : ℝ)) := by rw [hgeom]
  -- Bound `extra`
  have hextra_le : (extra : ℝ) ≤ (N : ℝ) * (ν : ℝ) ^ 3 * (2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ))) := by
    have h1 : (extra : ℝ) = 2 * (ν : ℝ) * (V1 : ℝ) + (ν : ℝ) * (N : ℝ) + 5 * (ν : ℝ) ^ 2 * (V1 : ℝ) := by
      dsimp only [extra]; push_cast; ring
    rw [h1]
    have h2 : 2 * (ν : ℝ) * (V1 : ℝ) ≤ (ν : ℝ) * (N : ℝ) := by nlinarith
    have h3 : 5 * (ν : ℝ) ^ 2 * (V1 : ℝ) ≤ (5 / 2 : ℝ) * (ν : ℝ) ^ 2 * (N : ℝ) := by nlinarith
    have h4 : (N : ℝ) * (ν : ℝ) ^ 3 * (2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ))) =
        2 * (ν : ℝ) * (N : ℝ) + (5 / 2 : ℝ) * (ν : ℝ) ^ 2 * (N : ℝ) := by
      field_simp [hν_rpos.ne']
    linarith
  have hleaves : (leaves : ℝ) = 3 * (N : ℝ) * (ν : ℝ) ^ 3 := by dsimp only [leaves]; push_cast; ring
  have hsum_bound : ((leaves + interior + extra : ℕ) : ℝ) ≤
      (N : ℝ) * (ν : ℝ) ^ 3 * (3 + 6 * (1 - 1 / (ν : ℝ)) + 2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ))) := by
    push_cast; linarith
  refine ⟨hsum_bound, ?_⟩
  have hcoef_lt : 3 + 6 * (1 - 1 / (ν : ℝ)) + 2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ)) < 9 := by
    have hrew : 3 + 6 * (1 - 1 / (ν : ℝ)) + 2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ)) - 9 =
        (4 - 7 * (ν : ℝ)) / (2 * (ν : ℝ) ^ 2) := by
      field_simp [hν_rpos.ne']; ring
    have hneg : (4 - 7 * (ν : ℝ)) / (2 * (ν : ℝ) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  calc ((leaves + interior + extra : ℕ) : ℝ)
      ≤ (N : ℝ) * (ν : ℝ) ^ 3 * (3 + 6 * (1 - 1 / (ν : ℝ)) + 2 / (ν : ℝ) ^ 2 + 5 / (2 * (ν : ℝ))) := hsum_bound
    _ < (N : ℝ) * (ν : ℝ) ^ 3 * 9 := mul_lt_mul_of_pos_left hcoef_lt (by positivity)
    _ = 9 * (N : ℝ) * (ν : ℝ) ^ 3 := by ring

/-- **Expected miss-count bound for one two-turn attempt (`app_full_pair.tex:48–49`):**
    Given the two-turn drift bound `E[‖h̄_tr - b‖^2 + ‖m̄_v - b‖^2] ≤ a^2 (m + D_in) / 1000`
    (`app_full_pair.tex:33–34`, supplied by `cor:full-path` once `WUP.FeedbackInfo` is imported),
    `pair_nocap_deterministic_vote_costs` (each zero-charge accurate miss costs `≥ a^2 / 9`),
    and per-position bad-comparison/inaccurate-reading tail `≤ 2^{-100} + 4 e^{-128}` gives
    expected total misses `≤ (m + D_in) / 32`. -/
theorem pair_nocap_expected_misses_le {Ω : Type} [Fintype Ω] {m : ℕ}
    (law : ProbDistribution Ω) {η₀ a u : ℝ} (hη0 : 0 < η₀) (hη_le : η₀ ≤ 1 / 128) (ha : 0 < a)
    (hu : 2 * u ^ 2 ≤ η₀ * a)
    (b p : Fin m → ℝ) (hb : ∀ i, a ≤ |b i|) (hpilot : ∀ i, |p i - (b i) ^ 2| ≤ η₀ * a ^ 2)
    (mv hv htr z hv_hat htr_hat : Ω → Fin m → ℝ)
    (hbias : ∀ ω i, |hv ω i - mv ω i| ≤ u ^ 2)
    (D_in : ℝ) (hD_in : 0 ≤ D_in)
    (hdrift : probExpect law (fun ω =>
      (∑ i : Fin m, (htr ω i - b i) ^ 2) + (∑ i : Fin m, (mv ω i - b i) ^ 2)) ≤
      a ^ 2 * ((m : ℝ) + D_in) / 1000)
    (hcharge_tail : ∀ i : Fin m,
      probEvent law (fun ω => 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i)) ≤ (2 : ℝ) ^ (-100 : ℤ))
    (hacc_v_tail : ∀ i : Fin m,
      probEvent law (fun ω => a / 8 < |hv_hat ω i - hv ω i|) ≤ 2 * Real.exp (-128))
    (hacc_tr_tail : ∀ i : Fin m,
      probEvent law (fun ω => a / 8 < |htr_hat ω i - htr ω i|) ≤ 2 * Real.exp (-128)) :
    let isMiss : Ω → Fin m → Prop := fun ω i =>
      |z ω i| < p i / 2 ∨ htr_hat ω i * ((p i / z ω i) * hv_hat ω i) ≤ 0
    probExpect law (fun ω => ∑ i : Fin m, if isMiss ω i then (1 : ℝ) else 0) ≤
      ((m : ℝ) + D_in) / 32 := by
  classical
  intro isMiss
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  -- Split each miss into (zero-charge & accurate) vs (charge > 0 ∨ inaccurate v ∨ inaccurate tr)
  have hpt : ∀ ω : Ω, ∀ i : Fin m,
      (if isMiss ω i then (1 : ℝ) else 0) ≤
        (9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) +
        (if 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i) then (1 : ℝ) else 0) +
        (if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) +
        (if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) := by
    intro ω i
    by_cases hM : isMiss ω i
    · simp only [hM, ↓reduceIte]
      by_cases hD : 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i)
      · simp only [hD, ↓reduceIte]
        have h1 : 0 ≤ (9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) := by positivity
        have h2 : 0 ≤ (if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h3 : 0 ≤ (if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · by_cases hV : a / 8 < |hv_hat ω i - hv ω i|
        · simp only [hD, hV, ↓reduceIte]
          have h1 : 0 ≤ (9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) := by positivity
          have h3 : 0 ≤ (if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · by_cases hT : a / 8 < |htr_hat ω i - htr ω i|
          · simp only [hD, hV, hT, ↓reduceIte]
            have h1 : 0 ≤ (9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) := by positivity
            linarith
          · simp only [hD, hV, hT, ↓reduceIte, add_zero]
            have hD0 : bellCharge η₀ a (b i) (mv ω i) (z ω i) = 0 :=
              le_antisymm (not_lt.mp hD) (bellCharge_nonneg _ _ _ _ _)
            have hdet := pair_nocap_deterministic_vote_costs hη0 hη_le ha (hb i) (hpilot i)
              (hbias ω i) hu hD0 (not_lt.mp hV) (not_lt.mp hT)
            have hcost : a ^ 2 / 9 ≤ (htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2 := by
              by_cases hcomp : |z ω i| < p i / 2
              · have := hdet.1 hcomp; nlinarith [sq_nonneg (htr ω i - b i)]
              · have hge : p i / 2 ≤ |z ω i| := not_lt.mp hcomp
                have hdis : htr_hat ω i * ((p i / z ω i) * hv_hat ω i) ≤ 0 :=
                  hM.resolve_left hcomp
                have hsign : 0 < ((p i / z ω i) * hv_hat ω i) * b i := hdet.2.1 hge
                have htr_b : htr_hat ω i * b i ≤ 0 := by
                  have hv_ne : (p i / z ω i) * hv_hat ω i ≠ 0 := by
                    intro h0; rw [h0, zero_mul] at hsign; linarith
                  have hprod : (htr_hat ω i * b i) * ((p i / z ω i) * hv_hat ω i) ^ 2 ≤ 0 := by
                    have hmul := mul_nonpos_of_nonpos_of_nonneg hdis hsign.le
                    linarith [show (htr_hat ω i * ((p i / z ω i) * hv_hat ω i)) *
                        (((p i / z ω i) * hv_hat ω i) * b i) =
                        (htr_hat ω i * b i) * ((p i / z ω i) * hv_hat ω i) ^ 2 by ring]
                  have hv2_pos : 0 < ((p i / z ω i) * hv_hat ω i) ^ 2 := sq_pos_of_ne_zero hv_ne
                  nlinarith
                have := hdet.2.2 htr_b; nlinarith [sq_nonneg (mv ω i - b i)]
            have hmul := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 9 / a ^ 2 by positivity)
            have h1 : (9 / a ^ 2) * (a ^ 2 / 9) = 1 := by field_simp [ha2_pos.ne']
            linarith
    · simp only [hM, ↓reduceIte]
      have h1 : 0 ≤ (9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) := by positivity
      have h2 : 0 ≤ (if 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ (if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h4 : 0 ≤ (if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
  have hsum_ω : ∀ ω : Ω,
      (∑ i : Fin m, if isMiss ω i then (1 : ℝ) else 0) ≤
      (9 / a ^ 2) * ((∑ i : Fin m, (htr ω i - b i) ^ 2) + (∑ i : Fin m, (mv ω i - b i) ^ 2)) +
      (∑ i : Fin m, if 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i) then (1 : ℝ) else 0) +
      (∑ i : Fin m, if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) +
      (∑ i : Fin m, if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) := by
    intro ω
    calc ∑ i : Fin m, (if isMiss ω i then (1 : ℝ) else 0)
        ≤ ∑ i : Fin m, ((9 / a ^ 2) * ((htr ω i - b i) ^ 2 + (mv ω i - b i) ^ 2) +
            (if 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i) then (1 : ℝ) else 0) +
            (if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) +
            (if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hpt ω i
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Swap `probExpect` and `Finset.sum`
  have hexp_sum : ∀ f : Ω → Fin m → ℝ,
      probExpect law (fun ω => ∑ i : Fin m, f ω i) = ∑ i : Fin m, probExpect law (fun ω => f ω i) := by
    intro f; unfold probExpect
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hE_le := probExpect_mono law hsum_ω
  rw [probExpect_add, probExpect_add, probExpect_add, probExpect_smul,
    hexp_sum, hexp_sum, hexp_sum, hexp_sum] at hE_le
  have h1 : (9 / a ^ 2) * probExpect law (fun ω =>
      (∑ i : Fin m, (htr ω i - b i) ^ 2) + (∑ i : Fin m, (mv ω i - b i) ^ 2)) ≤
      9 * ((m : ℝ) + D_in) / 1000 := by
    calc (9 / a ^ 2) * probExpect law _
        ≤ (9 / a ^ 2) * (a ^ 2 * ((m : ℝ) + D_in) / 1000) :=
          mul_le_mul_of_nonneg_left hdrift (by positivity)
      _ = 9 * ((m : ℝ) + D_in) / 1000 := by field_simp [ha2_pos.ne']
  have h2 : ∑ i : Fin m, probExpect law (fun ω => if 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i) then (1 : ℝ) else 0) ≤
      (m : ℝ) * (2 : ℝ) ^ (-100 : ℤ) := by
    calc ∑ i : Fin m, probExpect law _
        = ∑ i : Fin m, probEvent law (fun ω => 0 < bellCharge η₀ a (b i) (mv ω i) (z ω i)) :=
          Finset.sum_congr rfl fun i _ => (probEvent_eq_expect _ _).symm
      _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ (-100 : ℤ) := Finset.sum_le_sum fun i _ => hcharge_tail i
      _ = (m : ℝ) * (2 : ℝ) ^ (-100 : ℤ) := by simp
  have h3 : ∑ i : Fin m, probExpect law (fun ω => if a / 8 < |hv_hat ω i - hv ω i| then (1 : ℝ) else 0) ≤
      (m : ℝ) * (2 * Real.exp (-128)) := by
    calc ∑ i : Fin m, probExpect law _
        = ∑ i : Fin m, probEvent law (fun ω => a / 8 < |hv_hat ω i - hv ω i|) :=
          Finset.sum_congr rfl fun i _ => (probEvent_eq_expect _ _).symm
      _ ≤ ∑ _i : Fin m, 2 * Real.exp (-128) := Finset.sum_le_sum fun i _ => hacc_v_tail i
      _ = (m : ℝ) * (2 * Real.exp (-128)) := by simp
  have h4 : ∑ i : Fin m, probExpect law (fun ω => if a / 8 < |htr_hat ω i - htr ω i| then (1 : ℝ) else 0) ≤
      (m : ℝ) * (2 * Real.exp (-128)) := by
    calc ∑ i : Fin m, probExpect law _
        = ∑ i : Fin m, probEvent law (fun ω => a / 8 < |htr_hat ω i - htr ω i|) :=
          Finset.sum_congr rfl fun i _ => (probEvent_eq_expect _ _).symm
      _ ≤ ∑ _i : Fin m, 2 * Real.exp (-128) := Finset.sum_le_sum fun i _ => hacc_tr_tail i
      _ = (m : ℝ) * (2 * Real.exp (-128)) := by simp
  have h2_tiny : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 1000 := by norm_num
  have hexp_tiny : 4 * Real.exp (-128) ≤ 1 / 1000 := by
    have h128 : (4000 : ℝ) ≤ Real.exp 128 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 128) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    rw [Real.exp_neg]
    have hinv : (Real.exp 128)⁻¹ ≤ (4000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h128
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm2 : (m : ℝ) * (2 : ℝ) ^ (-100 : ℤ) ≤ (m : ℝ) / 1000 := by
    nlinarith [h2_tiny, hm_nn]
  have hm34 : (m : ℝ) * (2 * Real.exp (-128)) + (m : ℝ) * (2 * Real.exp (-128)) ≤ (m : ℝ) / 1000 := by
    nlinarith [hexp_tiny, hm_nn]
  have hsum_all : (∑ i : Fin m, probExpect law (fun ω => if isMiss ω i then (1 : ℝ) else 0)) ≤
      9 * ((m : ℝ) + D_in) / 1000 + (m : ℝ) * (2 : ℝ) ^ (-100 : ℤ) +
      (m : ℝ) * (2 * Real.exp (-128)) + (m : ℝ) * (2 * Real.exp (-128)) :=
    hE_le.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
  rw [hexp_sum]
  linarith [hsum_all, hm2, hm34, hD_in, hm_nn]

/-- Concrete parameters for one two-copy empirical-square run (`app_full_pair.tex` +
    `sec_pauli_core.tex:16–24, 159–278`):
    - `M₀ = max 2 M`,
    - `J = 4^{jExp}` is the least power of 4 `≥ log₂(2 M₀ + 2)` (hence `4 ≤ J < 4 log₂(2 M₀ + 2)`,
      and `16 ≤ J` whenever `64 < M₀`),
    - `H = 4^{hExp}` is the least power of 4 `≥ max(16, log₂(1 + d))` (`ν = 2^{hExp} = √H ≥ 4`),
    - `a = 2^{-aExp}` is the largest power of 2 `≤ ε / 4` (hence `ε / 8 < a ≤ ε / 4`). -/
structure PairNoCapParams (M d : ℕ) (ε : ℝ) where
  M₀ : ℕ
  hM₀_eq : M₀ = max 2 M
  jExp : ℕ
  hjExp_pos : 1 ≤ jExp
  J : ℕ
  hJ_eq : J = 4 ^ jExp
  hJ_ge : Real.logb 2 (2 * (M₀ : ℝ) + 2) ≤ (J : ℝ)
  hJ_lt : (J : ℝ) < 4 * Real.logb 2 (2 * (M₀ : ℝ) + 2)
  hExp : ℕ
  hhExp_ge2 : 2 ≤ hExp
  H : ℕ
  hH_eq : H = 4 ^ hExp
  hH_ge : max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ))) ≤ (H : ℝ)
  hH_min : ∀ k : ℕ, k < hExp → ((4 ^ k : ℕ) : ℝ) < max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ)))
  hH_le : (H : ℝ) ≤ 64 * paperLog (2 + (d : ℝ))
  ν : ℕ
  hν_eq : ν = 2 ^ hExp
  aExp : ℕ
  a : ℝ
  ha_eq : a = (2 : ℝ) ^ (-(aExp : ℤ))
  ha_pos : 0 < a
  ha_le : a ≤ ε / 4
  ha_ge : ε / 8 < a

/-- Existence of canonical `PairNoCapParams` for every `M ≥ 2`, `d : ℕ`, `0 < ε < 1`. -/
theorem exists_pairNoCapParams {M : ℕ} (_hM : 2 ≤ M) (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Nonempty (PairNoCapParams M d ε) := by
  classical
  let M₀ := max 2 M
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 M
  let tgtJ : ℝ := Real.logb 2 (2 * (M₀ : ℝ) + 2)
  have htgtJ_gt2 : 2 < tgtJ := by
    have h6 : (2 : ℝ) ^ 2 < 2 * (M₀ : ℝ) + 2 := by
      have : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge2
      linarith
    have := Real.logb_lt_logb one_lt_two (by norm_num) h6
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have hexJ : ∃ k : ℕ, tgtJ ≤ ((4 ^ k : ℕ) : ℝ) := by
    refine ⟨Nat.ceil tgtJ, ?_⟩
    have h1 : tgtJ ≤ (Nat.ceil tgtJ : ℝ) := Nat.le_ceil tgtJ
    have h2 : (Nat.ceil tgtJ : ℝ) ≤ ((4 ^ Nat.ceil tgtJ : ℕ) : ℝ) := by
      have hn : Nat.ceil tgtJ ≤ 4 ^ Nat.ceil tgtJ := by
        have h := Nat.lt_two_pow_self (n := Nat.ceil tgtJ)
        have h4 : 2 ^ Nat.ceil tgtJ ≤ 4 ^ Nat.ceil tgtJ := Nat.pow_le_pow_left (by norm_num) _
        omega
      exact_mod_cast hn
    linarith
  let jExp := Nat.find hexJ
  have hjExp_spec : tgtJ ≤ ((4 ^ jExp : ℕ) : ℝ) := Nat.find_spec hexJ
  have hjExp_pos : 1 ≤ jExp := by
    by_contra h0
    have hj0 : jExp = 0 := by omega
    rw [hj0] at hjExp_spec; norm_num at hjExp_spec; linarith
  have hjExp_lt : ((4 ^ jExp : ℕ) : ℝ) < 4 * tgtJ := by
    have hprev : ¬ (tgtJ ≤ ((4 ^ (jExp - 1) : ℕ) : ℝ)) :=
      Nat.find_min hexJ (by omega)
    push Not at hprev
    have hpow : ((4 ^ jExp : ℕ) : ℝ) = 4 * ((4 ^ (jExp - 1) : ℕ) : ℝ) := by
      have : jExp = (jExp - 1) + 1 := by omega
      have hn : (4 ^ jExp : ℕ) = 4 * 4 ^ (jExp - 1) := by
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hn]; push_cast; rfl
    linarith [hpow, hprev]
  -- Choose `hExp` = least `k ≥ 2` with `4^k ≥ max 16 (log_2(1 + d))`
  let tgtH : ℝ := max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ)))
  have hexH : ∃ k : ℕ, tgtH ≤ ((4 ^ k : ℕ) : ℝ) := by
    refine ⟨Nat.ceil tgtH, ?_⟩
    have h1 : tgtH ≤ (Nat.ceil tgtH : ℝ) := Nat.le_ceil tgtH
    have h2 : (Nat.ceil tgtH : ℝ) ≤ ((4 ^ Nat.ceil tgtH : ℕ) : ℝ) := by
      have hn : Nat.ceil tgtH ≤ 4 ^ Nat.ceil tgtH := by
        have h := Nat.lt_two_pow_self (n := Nat.ceil tgtH)
        have h4 : 2 ^ Nat.ceil tgtH ≤ 4 ^ Nat.ceil tgtH := Nat.pow_le_pow_left (by norm_num) _
        omega
      exact_mod_cast hn
    linarith
  let hExp := Nat.find hexH
  have hhExp_spec : tgtH ≤ ((4 ^ hExp : ℕ) : ℝ) := Nat.find_spec hexH
  have hhExp_ge2 : 2 ≤ hExp := by
    by_contra hlt
    have hle1 : hExp ≤ 1 := by omega
    have h4le : (4 ^ hExp : ℕ) ≤ 4 := by
      calc 4 ^ hExp ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
        _ = 4 := by norm_num
    have h4r : ((4 ^ hExp : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h4le
    have h16 : (16 : ℝ) ≤ tgtH := le_max_left _ _
    linarith
  have hhExp_le : ((4 ^ hExp : ℕ) : ℝ) ≤ 64 * paperLog (2 + (d : ℝ)) := by
    have hpl : 1 ≤ paperLog (2 + (d : ℝ)) := paperLog_ge_one _
    have hlog_le : Real.logb 2 (1 + (d : ℝ)) ≤ paperLog (2 + (d : ℝ)) := by
      have h1 : Real.logb 2 (1 + (d : ℝ)) ≤ Real.logb 2 (2 + (d : ℝ)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
      exact h1.trans (logb_two_le_paperLog _)
    have htgt_le : tgtH ≤ 16 * paperLog (2 + (d : ℝ)) :=
      max_le (by linarith) (by linarith)
    have hprev : ¬ (tgtH ≤ ((4 ^ (hExp - 1) : ℕ) : ℝ)) :=
      Nat.find_min hexH (by omega)
    push Not at hprev
    have hpow : ((4 ^ hExp : ℕ) : ℝ) = 4 * ((4 ^ (hExp - 1) : ℕ) : ℝ) := by
      have : hExp = (hExp - 1) + 1 := by omega
      have hn : (4 ^ hExp : ℕ) = 4 * 4 ^ (hExp - 1) := by
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hn]; push_cast; rfl
    linarith [hpow, hprev, htgt_le]
  -- Choose `aExp` = least `k` with `2^(-k) ≤ ε / 4` (i.e. `4 / ε ≤ 2^k`)
  have hexA : ∃ k : ℕ, 4 / ε ≤ ((2 ^ k : ℕ) : ℝ) := by
    refine ⟨Nat.ceil (4 / ε), ?_⟩
    have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / ε) : ℝ) ≤ ((2 ^ Nat.ceil (4 / ε) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil (4 / ε))).le
    linarith
  let aExp := Nat.find hexA
  have haExp_spec : 4 / ε ≤ ((2 ^ aExp : ℕ) : ℝ) := Nat.find_spec hexA
  have haExp_pos : 1 ≤ aExp := by
    by_contra h0
    have ha0 : aExp = 0 := by omega
    rw [ha0] at haExp_spec; norm_num at haExp_spec
    have : 4 / ε > 4 := by rw [gt_iff_lt, lt_div_iff₀ hε0]; linarith
    linarith
  have ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ ε / 4 := by
    rw [zpow_neg, zpow_natCast]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ aExp := by positivity
    rw [← one_div, div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 ≤ ε * (2 : ℝ) ^ aExp := by
      have := (div_le_iff₀ hε0).mp haExp_spec
      push_cast at this; linarith
    linarith
  have ha_ge : ε / 8 < (2 : ℝ) ^ (-(aExp : ℤ)) := by
    have hprev : ¬ (4 / ε ≤ ((2 ^ (aExp - 1) : ℕ) : ℝ)) := Nat.find_min hexA (by omega)
    push Not at hprev
    have hpow : (2 : ℝ) ^ aExp = 2 * (2 : ℝ) ^ (aExp - 1) := by
      have : aExp = (aExp - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ aExp := by positivity
    rw [zpow_neg, zpow_natCast, ← one_div, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) h2pos, hpow]
    have h1 : ε * ((2 ^ (aExp - 1) : ℕ) : ℝ) < 4 := by
      have := (lt_div_iff₀ hε0).mp hprev
      linarith
    push_cast at h1; linarith
  exact ⟨{
    M₀ := M₀, hM₀_eq := rfl
    jExp := jExp, hjExp_pos := hjExp_pos, J := 4 ^ jExp, hJ_eq := rfl
    hJ_ge := hjExp_spec, hJ_lt := hjExp_lt
    hExp := hExp, hhExp_ge2 := hhExp_ge2, H := 4 ^ hExp, hH_eq := rfl
    hH_ge := hhExp_spec, hH_min := fun k hk => not_le.mp (Nat.find_min hexH hk), hH_le := hhExp_le
    ν := 2 ^ hExp, hν_eq := rfl
    aExp := aExp, a := (2 : ℝ) ^ (-(aExp : ℤ)), ha_eq := rfl
    ha_pos := by positivity, ha_le := ha_le, ha_ge := ha_ge }⟩

/-- From `2 d ≤ M` (`pauliCommMatrix_rank_le`) and `M₀ > 64` (the non-direct branch `M₀ > a^{-2}`),
    we automatically have `16 ≤ J`, `H ≤ J`, `ν ∣ J`, `4 ≤ ν`, and `2^(8 J) ≤ (2 M₀ + 2)^32`
    (`sec_pauli_core.tex:20, 269` & `app_pauli_gates.tex:41`). -/
lemma pairNoCapParams_rank_div {M d : ℕ} {ε : ℝ} (p : PairNoCapParams M d ε)
    (h2d : 2 * d ≤ M) :
    (2 : ℝ) ^ (8 * p.J) ≤ (2 * (p.M₀ : ℝ) + 2) ^ 32 ∧
    4 ≤ p.ν ∧
    (64 < p.M₀ → 16 ≤ p.J ∧ p.H ≤ p.J ∧ p.ν ∣ p.J) := by
  have hM₀_ge2 : 2 ≤ p.M₀ := by rw [p.hM₀_eq]; exact le_max_left 2 M
  have h2M_pos : (0 : ℝ) < 2 * (p.M₀ : ℝ) + 2 := by positivity
  have hpoly : (2 : ℝ) ^ (8 * p.J) ≤ (2 * (p.M₀ : ℝ) + 2) ^ 32 := by
    have h1 : (8 * p.J : ℝ) ≤ 32 * Real.logb 2 (2 * (p.M₀ : ℝ) + 2) := by
      have := p.hJ_lt; linarith
    have h2 : (2 : ℝ) ^ (8 * (p.J : ℝ)) ≤ (2 : ℝ) ^ (32 * Real.logb 2 (2 * (p.M₀ : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h1
    have hlhs : (2 : ℝ) ^ (8 * (p.J : ℝ)) = (2 : ℝ) ^ (8 * p.J) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have hrhs : (2 : ℝ) ^ (32 * Real.logb 2 (2 * (p.M₀ : ℝ) + 2)) = (2 * (p.M₀ : ℝ) + 2) ^ 32 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h2M_pos]
      norm_cast
    rw [hlhs, hrhs] at h2
    exact h2
  have hν_ge4 : 4 ≤ p.ν := by
    rw [p.hν_eq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p.hExp := Nat.pow_le_pow_right (by norm_num) p.hhExp_ge2
  refine ⟨hpoly, hν_ge4, ?_⟩
  intro hM64
  have hJ16 : 16 ≤ p.J := by
    have hlog7 : (7 : ℝ) < Real.logb 2 (2 * (p.M₀ : ℝ) + 2) := by
      have h128 : (2 : ℝ) ^ 7 < 2 * (p.M₀ : ℝ) + 2 := by
        have : (65 : ℝ) ≤ (p.M₀ : ℝ) := by exact_mod_cast hM64
        linarith
      have := Real.logb_lt_logb one_lt_two (by norm_num) h128
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    have hj_gt4 : (4 : ℝ) < (p.J : ℝ) := by linarith [p.hJ_ge]
    have hjExp_ge2 : 2 ≤ p.jExp := by
      by_contra hlt
      have hle1 : p.jExp ≤ 1 := by omega
      have hJle4 : p.J ≤ 4 := by
        rw [p.hJ_eq]
        calc 4 ^ p.jExp ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
          _ = 4 := by norm_num
      have : (p.J : ℝ) ≤ 4 := by exact_mod_cast hJle4
      linarith
    rw [p.hJ_eq]
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ p.jExp := Nat.pow_le_pow_right (by norm_num) hjExp_ge2
  have hHJ : p.H ≤ p.J := by
    -- Since `2 * d ≤ M ≤ M₀`, `1 + d ≤ 2 M₀ + 2`, so `max(16, log_2(1 + d)) ≤ J`.
    have hd_le : (1 + (d : ℝ)) ≤ 2 * (p.M₀ : ℝ) + 2 := by
      have : 2 * d ≤ p.M₀ := h2d.trans (by rw [p.hM₀_eq]; exact le_max_right 2 M)
      have : 2 * (d : ℝ) ≤ (p.M₀ : ℝ) := by exact_mod_cast this
      linarith
    have hlog_d : Real.logb 2 (1 + (d : ℝ)) ≤ Real.logb 2 (2 * (p.M₀ : ℝ) + 2) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hd_le
    have hmax_le : max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ))) ≤ (p.J : ℝ) :=
      max_le (by exact_mod_cast hJ16) (hlog_d.trans p.hJ_ge)
    by_cases hle : p.H ≤ p.J
    · exact hle
    · exfalso
      have hlt : p.jExp < p.hExp := by
        by_contra hge; push Not at hge
        apply hle
        rw [p.hH_eq, p.hJ_eq]
        exact Nat.pow_le_pow_right (by norm_num) hge
      have hmin := p.hH_min p.jExp hlt
      rw [← p.hJ_eq] at hmin
      linarith
  have hν_dvd : p.ν ∣ p.J := by
    have hh_le_j : p.hExp ≤ p.jExp := by
      rw [p.hH_eq, p.hJ_eq] at hHJ
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp hHJ
    rw [p.hν_eq, p.hJ_eq, show (4 : ℕ) ^ p.jExp = 2 ^ (2 * p.jExp) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact ⟨hJ16, hHJ, hν_dvd⟩

/-- Weighted-voting majority failure bound (`sec_pauli_core.tex:258–269`, used in `app_full_pair.tex:49–51`):
    for `Q = 2^ν` (`ν ≥ 4`), `ν * T = 16 * J`, and `J ≥ log₂(2 M₀ + 2)`:
    `M₀ * (3 / Q)^T + M₀ * 2^T * Q^(-25 T) ≤ 2^(-8 J)`. -/
theorem weighted_voting_failure_le {M₀ J ν T : ℕ} (hM₀ : 2 ≤ M₀) (hν : 4 ≤ ν)
    (hJ_ge : Real.logb 2 (2 * (M₀ : ℝ) + 2) ≤ (J : ℝ))
    (hνT : ν * T = 16 * J) :
    let Q : ℝ := (2 : ℝ) ^ ν
    (M₀ : ℝ) * (3 / Q) ^ T + (M₀ : ℝ) * (2 : ℝ) ^ T * Q ^ (-(25 * (T : ℤ))) ≤
      (2 : ℝ) ^ (-(8 * (J : ℤ))) := by
  intro Q
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hM₀_le : (M₀ : ℝ) ≤ (2 : ℝ) ^ J / 2 := by
    have h1 : 2 * (M₀ : ℝ) + 2 ≤ (2 : ℝ) ^ (J : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two hJ_ge
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
    rw [Real.rpow_natCast] at h1
    linarith
  have h3_le_Qhalf : (3 : ℝ) / Q ≤ (2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(ν : ℤ) + 4) := by
    have h3 : (3 : ℝ) ≤ 4 := by norm_num
    have hdiv : (3 : ℝ) / Q ≤ 4 / Q := div_le_div_of_nonneg_right h3 hQ_pos.le
    have hrew : (4 : ℝ) / Q = (2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(ν : ℤ) + 4) := by
      dsimp only [Q]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (-(2 : ℤ) + (-(ν : ℤ) + 4)) = 2 - (ν : ℤ) by ring,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      norm_num
    linarith
  -- Direct cleaner bound: `3 ≤ 2^2`, so `3 / 2^ν ≤ 2^(2 - ν) ≤ 2^(-ν/2)` since `ν ≥ 4` ⇒ `2 ≤ ν/2`!
  -- Wait: `(2 - ν) * T = 2 T - ν T = 2 T - 16 J`. Since `ν ≥ 4`, `4 T ≤ ν T = 16 J` ⇒ `T ≤ 4 J`,
  -- so `2 T - 16 J ≤ 8 J - 16 J = -8 J`! Wait: `M₀ ≤ 2^(J - 1)`, so we want `(3 / Q)^T ≤ 2^(-9 J)`!
  -- Check: `3 / 2^ν`: for `ν = 4`, `3 / 16 = 3 * 2^(-4)` and `T = 4 J`, so `(3/16)^(4J) = (81 / 65536)^J ≤ (1 / 512)^J = 2^(-9 J)`!!
  -- YES!! `81 * 512 = 41472 ≤ 65536 = 16^4`!!
  -- In general: for EVERY `ν ≥ 4`, `(3 / 2^ν)^4 = 81 / 2^(4 ν) ≤ 512⁻¹ * 2^(16 - 4 ν)`? Even simpler:
  -- `3^4 = 81 ≤ 128 = 2^7`, so `3 ≤ 2^(7/4)` ⇒ `(3 / 2^ν)^T ≤ (2^(7/4 - ν))^T = 2^((7/4) T - 16 J)`!
  -- Since `4 T ≤ ν T = 16 J`, `T ≤ 4 J`, so `(7/4) T - 16 J ≤ 7 J - 16 J = -9 J`!!
  -- **WHOA!! `81 ≤ 128` ⇒ `3^4 ≤ 2^7` ⇒ `(3 / 2^ν)^T ≤ 2^(-9 J)` FOR ALL `ν ≥ 4`!!**
  have hT_le : T ≤ 4 * J := by
    have : 4 * T ≤ ν * T := Nat.mul_le_mul_right T hν
    omega
  have hterm1 : (M₀ : ℝ) * (3 / Q) ^ T ≤ (2 : ℝ) ^ (-(8 * (J : ℤ))) / 2 := by
    have hpow4 : ((3 / Q) ^ T) ^ 4 ≤ ((2 : ℝ) ^ (-(9 * (J : ℤ)))) ^ 4 := by
      rw [← pow_mul, mul_comm T 4, pow_mul, div_pow]
      have h34 : (3 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 7 := by norm_num
      have h1 : (3 : ℝ) ^ 4 / Q ^ 4 ≤ (2 : ℝ) ^ 7 / Q ^ 4 :=
        div_le_div_of_nonneg_right h34 (by positivity)
      have h2 : ((3 : ℝ) ^ 4 / Q ^ 4) ^ T ≤ ((2 : ℝ) ^ 7 / Q ^ 4) ^ T :=
        pow_le_pow_left₀ (by positivity) h1 T
      have h3 : ((2 : ℝ) ^ 7 / Q ^ 4) ^ T = (2 : ℝ) ^ ((7 * (T : ℤ) - 4 * ((ν * T : ℕ) : ℤ))) := by
        dsimp only [Q]
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← zpow_natCast (2 : ℝ) (7 * T),
          ← zpow_natCast (2 : ℝ) (ν * (4 * T)), ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      rw [h3, hνT] at h2
      have hexp : (7 * (T : ℤ) - 4 * ((16 * J : ℕ) : ℤ)) ≤ -(36 * (J : ℤ)) := by
        have hT' : (T : ℤ) ≤ 4 * (J : ℤ) := by exact_mod_cast hT_le
        push_cast; linarith
      have h4 : (2 : ℝ) ^ (7 * (T : ℤ) - 4 * ((16 * J : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(36 * (J : ℤ))) :=
        zpow_le_zpow_right₀ one_le_two hexp
      have hrhs : ((2 : ℝ) ^ (-(9 * (J : ℤ)))) ^ 4 = (2 : ℝ) ^ (-(36 * (J : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [hrhs]
      exact h2.trans h4
    have hbase : (3 / Q) ^ T ≤ (2 : ℝ) ^ (-(9 * (J : ℤ))) := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    calc (M₀ : ℝ) * (3 / Q) ^ T
        ≤ ((2 : ℝ) ^ J / 2) * (2 : ℝ) ^ (-(9 * (J : ℤ))) :=
          mul_le_mul hM₀_le hbase (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-(8 * (J : ℤ))) / 2 := by
          rw [mul_comm, mul_div_assoc', ← zpow_natCast (2 : ℝ) J, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; ring
  have hterm2 : (M₀ : ℝ) * (2 : ℝ) ^ T * Q ^ (-(25 * (T : ℤ))) ≤ (2 : ℝ) ^ (-(8 * (J : ℤ))) / 2 := by
    have hrew : (2 : ℝ) ^ T * Q ^ (-(25 * (T : ℤ))) = (2 : ℝ) ^ ((T : ℤ) - 25 * ((ν * T : ℕ) : ℤ)) := by
      dsimp only [Q]
      rw [← zpow_natCast (2 : ℝ) ν, ← zpow_mul, ← zpow_natCast (2 : ℝ) T,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    rw [mul_assoc, hrew, hνT]
    have hexp : (T : ℤ) - 25 * ((16 * J : ℕ) : ℤ) ≤ -(9 * (J : ℤ)) := by
      have hT' : (T : ℤ) ≤ 4 * (J : ℤ) := by exact_mod_cast hT_le
      push_cast; linarith
    have hpow : (2 : ℝ) ^ ((T : ℤ) - 25 * ((16 * J : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(9 * (J : ℤ))) :=
      zpow_le_zpow_right₀ one_le_two hexp
    calc (M₀ : ℝ) * (2 : ℝ) ^ ((T : ℤ) - 25 * ((16 * J : ℕ) : ℤ))
        ≤ ((2 : ℝ) ^ J / 2) * (2 : ℝ) ^ (-(9 * (J : ℤ))) :=
          mul_le_mul hM₀_le hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-(8 * (J : ℤ))) / 2 := by
          rw [mul_comm, mul_div_assoc', ← zpow_natCast (2 : ℝ) J, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; ring
  linarith

/-- Helper: median amplification count `b = 2 * k + 1` (`app_pauli_gates.tex:73–77`) for single-run
    failure `≤ 5 * 2^(-8 J)` (`J ≥ 1`), giving amplified failure `< δ` and `b * J ≤ J + 2 F_δ`. -/
theorem pauli_median_amplification {α : Type} [Fintype α] {M J : ℕ} (hJ : 1 ≤ J)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (law : ProbDistribution α) (est : α → Fin M → ℝ) (truth : Fin M → ℝ)
    (hsingle : probEvent law (fun ω => ∃ i : Fin M, ε < |est ω i - truth i|) ≤
      5 * (2 : ℝ) ^ (-(8 * (J : ℤ)))) :
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / J) / 2 + 1
    let b : ℕ := 2 * kMed + 1
    b * J ≥ Fδ ∧
    (b : ℝ) * (J : ℝ) ≤ 3 * (J : ℝ) + (Fδ : ℝ) ∧
    probEvent (probProdPi (fun _ : Fin b => law))
      (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => est (xs r) i) - truth i|) < δ := by
  intro Fδ kMed b
  have hJ_pos : 0 < J := by omega
  have hbJ_ge : Fδ ≤ b * J := by
    have hdiv : Fδ < (Fδ / J + 1) * J := by
      have := Nat.div_add_mod Fδ J
      have hmod := Nat.mod_lt Fδ hJ_pos
      nlinarith
    have hb_ge : Fδ / J + 1 ≤ b := by dsimp only [b, kMed]; omega
    exact le_trans hdiv.le (Nat.mul_le_mul_right J hb_ge)
  have hbJ_le : (b : ℝ) * (J : ℝ) ≤ 3 * (J : ℝ) + (Fδ : ℝ) := by
    have hb_nat : b ≤ Fδ / J + 3 := by dsimp only [b, kMed]; omega
    have hmul : b * J ≤ (Fδ / J) * J + 3 * J := by
      calc b * J ≤ (Fδ / J + 3) * J := Nat.mul_le_mul_right J hb_nat
        _ = (Fδ / J) * J + 3 * J := by ring
    have hdiv_le : (Fδ / J) * J ≤ Fδ := Nat.div_mul_le_self Fδ J
    have hnat : b * J ≤ 3 * J + Fδ := by omega
    exact_mod_cast hnat
  refine ⟨hbJ_ge, hbJ_le, ?_⟩
  -- `5 * 2^(-8 J) ≤ 2^(-4 J)` because `5 ≤ 16 ≤ 2^(4 J)` for `J ≥ 1`
  have h5_le : 5 * (2 : ℝ) ^ (-(8 * (J : ℤ))) ≤ (2 : ℝ) ^ (-(4 * (J : ℤ))) := by
    have h16 : (5 : ℝ) ≤ (2 : ℝ) ^ (4 * J) := by
      have : 16 ≤ 2 ^ (4 * J) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (4 * J) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * J) := by exact_mod_cast this
      linarith
    calc 5 * (2 : ℝ) ^ (-(8 * (J : ℤ)))
        ≤ (2 : ℝ) ^ (4 * J) * (2 : ℝ) ^ (-(8 * (J : ℤ))) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = (2 : ℝ) ^ (-(4 * (J : ℤ))) := by
          rw [← zpow_natCast (2 : ℝ) (4 * J), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
  have hfail_le : probEvent law (fun ω => ∃ i : Fin M, ε < |est ω i - truth i|) ≤
      (2 : ℝ) ^ (-(4 * (J : ℤ))) := hsingle.trans h5_le
  have hmed := lem_median_amp_coordwise kMed M (fun _ : Fin b => law) (fun _ : Fin b => est)
    truth (by positivity) (fun _ => hfail_le)
  -- Bound `2^(2 kMed) * (2^(-4 J))^(kMed + 1) = 2^(b - 1 - 2 J (b + 1)) ≤ 2^(-b J) < δ`
  have hpow_le : (2 : ℝ) ^ (2 * kMed) * ((2 : ℝ) ^ (-(4 * (J : ℤ)))) ^ (kMed + 1) ≤
      (2 : ℝ) ^ (-((b * J : ℕ) : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (2 * kMed), ← zpow_natCast ((2 : ℝ) ^ (-(4 * (J : ℤ)))) (kMed + 1),
      ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    refine zpow_le_zpow_right₀ one_le_two ?_
    dsimp only [b]
    push_cast
    have hJ' : (1 : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJ
    nlinarith
  have hlt_δ : (2 : ℝ) ^ (-((b * J : ℕ) : ℤ)) < δ := by
    have hlog_lt : Real.logb 2 (1 / δ) < (Fδ : ℝ) := by
      dsimp only [Fδ]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (1 / δ))]
    have hlt_exp : Real.logb 2 (1 / δ) < ((b * J : ℕ) : ℝ) := by
      have : (Fδ : ℝ) ≤ ((b * J : ℕ) : ℝ) := by exact_mod_cast hbJ_ge
      linarith
    have hpow_gt : 1 / δ < (2 : ℝ) ^ ((b * J : ℕ) : ℝ) := by
      have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_exp
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos hδ0)] at this
    rw [Real.rpow_natCast] at hpow_gt
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hδ0]
    simpa [one_div] using hpow_gt
  exact lt_of_le_of_lt (hmed.trans hpow_le) hlt_δ

/-- Retry-tree miss-fraction recursion (`sec_pauli_core.tex:197–211`, preserved by `app_full_pair.tex:49`):
    with `f(k) = 4^(-k) / 8`, for every power of two `k ≥ 2`,
    `4 * f(k / 2)^2 + 3 * k^2 * 2^(-100 k) ≤ f(k)`,
    and at `k = ν = 2^{hExp} ≥ 4` (`H = ν^2`, `Q = 2^ν`),
    `f(ν) + (1 + ν) * 2^(-100 ν) + ν * 2^(-H) ≤ Q^(-2)`. -/
theorem pair_nocap_retry_tree_miss_bounds :
    (∀ k : ℕ, 2 ≤ k → 2 ∣ k →
      4 * ((4 : ℝ) ^ (-((k / 2 : ℕ) : ℤ)) / 8) ^ 2 +
        3 * ((k : ℝ) ^ 2) * (2 : ℝ) ^ (-(100 * (k : ℤ))) ≤
      (4 : ℝ) ^ (-(k : ℤ)) / 8) ∧
    (∀ ν : ℕ, 4 ≤ ν →
      (4 : ℝ) ^ (-(ν : ℤ)) / 8 +
        (1 + (ν : ℝ)) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) +
        (ν : ℝ) * (2 : ℝ) ^ (-((ν * ν : ℕ) : ℤ)) ≤
      ((2 : ℝ) ^ ν) ^ (-(2 : ℤ))) := by
  constructor
  · intro k hk2 hdvd
    have hk_eq : 2 * (k / 2) = k := Nat.mul_div_cancel' hdvd
    have h4sq : 4 * ((4 : ℝ) ^ (-((k / 2 : ℕ) : ℤ)) / 8) ^ 2 = (4 : ℝ) ^ (-(k : ℤ)) / 16 := by
      rw [div_pow, ← zpow_natCast ((4 : ℝ) ^ _) 2, ← zpow_mul]
      have hexp : (-((k / 2 : ℕ) : ℤ)) * (2 : ℕ) = -(k : ℤ) := by
        have : ((2 * (k / 2) : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hk_eq
        push_cast at this ⊢; linarith
      rw [hexp]; ring
    rw [h4sq]
    -- Need `3 * k^2 * 2^(-100 k) ≤ 4^(-k) / 16 = 2^(-2 k - 4)`
    have hk2_le : 3 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (98 * k - 4) := by
      have hpow : 3 * k ^ 2 ≤ 2 ^ (98 * k - 4) := by
        have hlt := Nat.lt_two_pow_self (n := 2 * k)
        have h3 : 3 * k ^ 2 ≤ 2 ^ (4 * k + 2) := by
          have hk_le : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
          calc 3 * k ^ 2 ≤ 4 * (2 ^ k) ^ 2 := by nlinarith
            _ = 2 ^ (2 * k + 2) := by rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
            _ ≤ 2 ^ (4 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hpow
    have h1 : 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * (k : ℤ))) ≤ (4 : ℝ) ^ (-(k : ℤ)) / 16 := by
      calc 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * (k : ℤ)))
          ≤ (2 : ℝ) ^ (98 * k - 4) * (2 : ℝ) ^ (-(100 * (k : ℤ))) :=
            mul_le_mul_of_nonneg_right hk2_le (by positivity)
        _ = (2 : ℝ) ^ (-(2 * (k : ℤ) + 4)) := by
            rw [← zpow_natCast (2 : ℝ) (98 * k - 4), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            have hle : 4 ≤ 98 * k := by omega
            have hcast : ((98 * k - 4 : ℕ) : ℤ) = 98 * (k : ℤ) - 4 := by
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [hcast]; ring
        _ = (4 : ℝ) ^ (-(k : ℤ)) / 16 := by
            have h4 : (4 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]; congr 1; ring
            rw [h4, show -(2 * (k : ℤ) + 4) = -(2 * (k : ℤ)) - 4 by ring,
              zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
    linarith
  · intro ν hν
    have hQ : ((2 : ℝ) ^ ν) ^ (-(2 : ℤ)) = (4 : ℝ) ^ (-(ν : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) ν, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_mul]; congr 1; ring
    rw [hQ]
    have h4_eq : (4 : ℝ) ^ (-(ν : ℤ)) = (2 : ℝ) ^ (-(2 * (ν : ℤ))) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]; congr 1; ring
    -- Bound `(1 + ν) * 2^(-100 ν) ≤ 4^(-ν) / 4` and `ν * 2^(-ν^2) ≤ 4^(-ν) / 4`
    have h1 : (1 + (ν : ℝ)) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) ≤ (4 : ℝ) ^ (-(ν : ℤ)) / 4 := by
      have hnat : 1 + ν ≤ 2 ^ (98 * ν - 2) := by
        have hlt := Nat.lt_two_pow_self (n := ν)
        have h2 : 1 + ν ≤ 2 ^ (ν + 1) := by rw [pow_succ]; omega
        exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hr : (1 + (ν : ℝ)) ≤ (2 : ℝ) ^ (98 * ν - 2) := by exact_mod_cast hnat
      calc (1 + (ν : ℝ)) * (2 : ℝ) ^ (-(100 * (ν : ℤ)))
          ≤ (2 : ℝ) ^ (98 * ν - 2) * (2 : ℝ) ^ (-(100 * (ν : ℤ))) :=
            mul_le_mul_of_nonneg_right hr (by positivity)
        _ = (2 : ℝ) ^ (-(2 * (ν : ℤ)) - 2) := by
            rw [← zpow_natCast (2 : ℝ) (98 * ν - 2), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            have hle : 2 ≤ 98 * ν := by omega
            have hcast : ((98 * ν - 2 : ℕ) : ℤ) = 98 * (ν : ℤ) - 2 := by
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [hcast]; ring
        _ = (4 : ℝ) ^ (-(ν : ℤ)) / 4 := by
            rw [h4_eq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (ν : ℝ) * (2 : ℝ) ^ (-((ν * ν : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-(ν : ℤ)) / 4 := by
      have hν2_ge : 2 * ν + 2 + ν ≤ ν * ν := by nlinarith
      have hnat : ν ≤ 2 ^ (ν * ν - (2 * ν + 2)) :=
        (Nat.lt_two_pow_self (n := ν)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hr : (ν : ℝ) ≤ (2 : ℝ) ^ (ν * ν - (2 * ν + 2)) := by exact_mod_cast hnat
      calc (ν : ℝ) * (2 : ℝ) ^ (-((ν * ν : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (ν * ν - (2 * ν + 2)) * (2 : ℝ) ^ (-((ν * ν : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hr (by positivity)
        _ = (2 : ℝ) ^ (-(2 * (ν : ℤ)) - 2) := by
            rw [← zpow_natCast (2 : ℝ) (ν * ν - (2 * ν + 2)), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            have hle : 2 * ν + 2 ≤ ν * ν := by nlinarith
            have hcast : ((ν * ν - (2 * ν + 2) : ℕ) : ℤ) = ((ν * ν : ℕ) : ℤ) - (2 * (ν : ℤ) + 2) := by
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [hcast]; ring
        _ = (4 : ℝ) ^ (-(ν : ℤ)) / 4 := by
            rw [h4_eq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h4pos : 0 ≤ (4 : ℝ) ^ (-(ν : ℤ)) := by positivity
    linarith

end PropPairNoCap

/-! ## Section 4: Appendix G.2 — Pauli Gate Compilation & Finite Precision (`app_pauli_gates.tex:39–78`) -/

section PauliGateCompilation

/-! ### Exact Clifford + `R_z` Parity-Ladder Decomposition of Any Pauli Rotation -/

/-- Single-qubit Z-rotation unitary `R_z(2 θ) = exp(-i θ Z) = diag(e^{-i θ}, e^{i θ})`. -/
def rzMat (θ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * (θ : ℂ)), Complex.exp (Complex.I * (θ : ℂ))]

lemma rzMat_unitary (θ : ℝ) : rzMat θ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rzMat, Matrix.mul_apply, Fin.sum_univ_two,
      ← Complex.exp_conj, ← Complex.exp_add]

/-- Inverse of a single Clifford+T gate (`H† = H`, `T† = Tdag`, `Tdag† = T`, `CNOT† = CNOT`). -/
def cliffordTInvGate {q : ℕ} : CliffordTGate q → CliffordTGate q
  | .H i => .H i
  | .T i => .Tdag i
  | .Tdag i => .T i
  | .CNOT ctrl tgt hne => .CNOT ctrl tgt hne

/-- Inverse of a Clifford+T gate word (`(w.map inv).reverse`). -/
def cliffordTInvWord {q : ℕ} (w : List (CliffordTGate q)) : List (CliffordTGate q) :=
  (w.map cliffordTInvGate).reverse

lemma cliffordTInvWord_length {q : ℕ} (w : List (CliffordTGate q)) :
    (cliffordTInvWord w).length = w.length := by
  simp [cliffordTInvWord]

lemma evalCliffordTWord_append {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) :
    evalCliffordTWord (w₁ ++ w₂) = evalCliffordTWord w₁ * evalCliffordTWord w₂ := by
  induction w₁ with
  | nil => simp [evalCliffordTWord]
  | cons g gs ih => simp [evalCliffordTWord, ih, Matrix.mul_assoc]

private lemma liftSingleQubitGate_conjTranspose {q : ℕ} (i : Fin q) (G : Matrix Qubit Qubit ℂ) :
    (liftSingleQubitGate i G)ᴴ = liftSingleQubitGate i Gᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSingleQubitGate]
  have hiff : (∀ j : Fin q, j ≠ i → y j = x j) ↔ (∀ j : Fin q, j ≠ i → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j : Fin q, j ≠ i → x j = y j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (hiff.mpr h))),
      ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
  · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h (hiff.mp hp))),
      ite_eq_right_iff.mpr (fun hp => False.elim (h hp))]; simp

lemma evalCliffordTGate_inv {q : ℕ} (g : CliffordTGate q) :
    evalCliffordTGate (cliffordTInvGate g) = (evalCliffordTGate g)ᴴ := by
  cases g with
  | H i =>
      dsimp only [cliffordTInvGate, evalCliffordTGate]
      rw [liftSingleQubitGate_conjTranspose]
      congr 1
      ext a b; fin_cases a <;> fin_cases b <;> simp [hadamard1Mat, Matrix.conjTranspose_apply]
  | T i =>
      dsimp only [cliffordTInvGate, evalCliffordTGate]
      rw [liftSingleQubitGate_conjTranspose]
      congr 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
  | Tdag i =>
      dsimp only [cliffordTInvGate, evalCliffordTGate]
      rw [liftSingleQubitGate_conjTranspose]
      congr 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
  | CNOT ctrl tgt hne =>
      dsimp only [cliffordTInvGate, evalCliffordTGate]
      ext x y
      simp only [Matrix.conjTranspose_apply, cnotQubitGate]
      have hbit : ∀ c t : Qubit, (if c = 1 then 1 - (if c = 1 then 1 - t else t) else (if c = 1 then 1 - t else t)) = t := by
        decide
      have hiff : ((∀ j : Fin q, j ≠ tgt → x j = y j) ∧ x tgt = if y ctrl = 1 then 1 - y tgt else y tgt) ↔
          ((∀ j : Fin q, j ≠ tgt → y j = x j) ∧ y tgt = if x ctrl = 1 then 1 - x tgt else x tgt) := by
        constructor
        · rintro ⟨ho, ht⟩
          have hc : x ctrl = y ctrl := ho ctrl hne
          refine ⟨fun j hj => (ho j hj).symm, ?_⟩
          rw [hc, ht, hbit]
        · rintro ⟨ho, ht⟩
          have hc : y ctrl = x ctrl := ho ctrl hne
          refine ⟨fun j hj => (ho j hj).symm, ?_⟩
          rw [hc, ht, hbit]
      by_cases h : (∀ j : Fin q, j ≠ tgt → x j = y j) ∧ x tgt = if y ctrl = 1 then 1 - y tgt else y tgt
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn (hiff.mp h)))]; simp
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h hp)),
          ite_eq_right_iff.mpr (fun hp => False.elim (h (hiff.mpr hp)))]; simp

lemma evalCliffordTWord_inv {q : ℕ} (w : List (CliffordTGate q)) :
    evalCliffordTWord (cliffordTInvWord w) = (evalCliffordTWord w)ᴴ := by
  induction w with
  | nil => simp [cliffordTInvWord, evalCliffordTWord]
  | cons g gs ih =>
      simp only [cliffordTInvWord, List.map_cons, List.reverse_cons, evalCliffordTWord_append,
        evalCliffordTWord, Matrix.mul_one, Matrix.conjTranspose_mul]
      rw [← cliffordTInvWord, ih, evalCliffordTGate_inv]

/-- Single-qubit basis-change unitary mapping `Z ↦ g` (identity on `I, Z`; `H` on `X`; `T^2 H = S H` on `Y`). -/
def pauliBasisGate1 {q : ℕ} (g : Pauli1) (j : Fin q) : List (CliffordTGate q) :=
  match g with
  | .I => []
  | .Z => []
  | .X => [.H j]
  | .Y => [.T j, .T j, .H j]

private def basisMat1 : Pauli1 → Matrix Qubit Qubit ℂ
  | .I => 1
  | .Z => 1
  | .X => hadamard1Mat
  | .Y => tGate1Mat * tGate1Mat * hadamard1Mat

private lemma basisMat1_conj_zMask (g : Pauli1) :
    basisMat1 g * pauli1Mat (if g = .I then .I else .Z) * (basisMat1 g)ᴴ = pauli1Mat g := by
  cases g with
  | I => simp [basisMat1, pauli1Mat]
  | Z => simp [basisMat1, pauli1Mat]
  | X =>
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [basisMat1, pauli1Mat, hadamard1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring_nf
      · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  | Y =>
      have hS : tGate1Mat * tGate1Mat = Matrix.diagonal ![1, Complex.I] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [tGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
        have harg : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑(Real.pi / 2) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      have hSdag : (tGate1Mat * tGate1Mat)ᴴ = Matrix.diagonal ![1, -Complex.I] := by
        rw [hS]
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
      have hHX : hadamard1Mat * (Qubit.Z : Matrix Qubit Qubit ℂ) * hadamard1Matᴴ = Qubit.X := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [hadamard1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two] <;> ring_nf
        · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      change (tGate1Mat * tGate1Mat * hadamard1Mat) * (Qubit.Z : Matrix Qubit Qubit ℂ) *
          (tGate1Mat * tGate1Mat * hadamard1Mat)ᴴ = Qubit.Y
      calc (tGate1Mat * tGate1Mat * hadamard1Mat) * (Qubit.Z : Matrix Qubit Qubit ℂ) *
            (tGate1Mat * tGate1Mat * hadamard1Mat)ᴴ
          = (tGate1Mat * tGate1Mat) * (hadamard1Mat * (Qubit.Z : Matrix Qubit Qubit ℂ) * hadamard1Matᴴ) *
            (tGate1Mat * tGate1Mat)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (tGate1Mat * tGate1Mat) * (Qubit.X : Matrix Qubit Qubit ℂ) * (tGate1Mat * tGate1Mat)ᴴ := by rw [hHX]
        _ = Qubit.Y := by
            rw [hSdag, hS]
            ext a b
            fin_cases a <;> fin_cases b <;>
              simp [Qubit.X, Qubit.Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- Tensor product of `q` single-qubit matrices `G j` on `QubitVec q`. -/
private def prodSingleGates {q : ℕ} (G : Fin q → Matrix Qubit Qubit ℂ) :
    Matrix (QubitVec q) (QubitVec q) ℂ :=
  fun x y => ∏ j : Fin q, G j (x j) (y j)

private lemma prodSingleGates_mul {q : ℕ} (G H : Fin q → Matrix Qubit Qubit ℂ) :
    prodSingleGates G * prodSingleGates H = prodSingleGates (fun j => G j * H j) := by
  ext x y
  simp only [prodSingleGates, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

private lemma prodSingleGates_conjTranspose {q : ℕ} (G : Fin q → Matrix Qubit Qubit ℂ) :
    (prodSingleGates G)ᴴ = prodSingleGates (fun j => (G j)ᴴ) := by
  ext x y
  simp [prodSingleGates, Matrix.conjTranspose_apply]

private lemma liftSingleQubitGate_mul_prod {q : ℕ} (i : Fin q) (A : Matrix Qubit Qubit ℂ)
    (G : Fin q → Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * prodSingleGates G =
      prodSingleGates (Function.update G i (A * G i)) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate, prodSingleGates]
  let f : Qubit → QubitVec q := fun a j => if j = i then a else x j
  have hsum : (∑ z : QubitVec q,
      (if ∀ j : Fin q, j ≠ i → x j = z j then A (x i) (z i) else 0) * ∏ j : Fin q, G j (z j) (y j)) =
      ∑ a : Qubit, A (x i) a * ∏ j : Fin q, G j (f a j) (y j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ j : Fin q, j ≠ i → x j = f a j := fun j hj => by simp [f, hj]
        have hfi : f a i = a := by simp [f]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)), hfi]
      · intro a _ b _ hab
        have := congrFun hab i; simpa [f] using this
    · intro z _ hz
      by_cases hxz : ∀ j : Fin q, j ≠ i → x j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z i, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [f]
        · simp [f, hji, hxz j hji]
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hxz hp))]; simp
  rw [hsum]
  have hterm : ∀ a : Qubit, A (x i) a * ∏ j : Fin q, G j (f a j) (y j) =
      (A (x i) a * G i a (y i)) * ∏ j ∈ Finset.univ.erase i, G j (x j) (y j) := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ (fun j => G j (f a j) (y j)) (Finset.mem_univ i)]
    have hfi : f a i = a := by simp [f]
    have hrest : ∏ j ∈ Finset.univ.erase i, G j (f a j) (y j) =
        ∏ j ∈ Finset.univ.erase i, G j (x j) (y j) :=
      Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
    rw [hfi, hrest]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update G i (A * G i) j (x j) (y j))
    (Finset.mem_univ i)]
  congr 1
  · simp [Matrix.mul_apply]
  · refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- Single-qubit `Z` Pauli string on qubit `p₀`. -/
def singleZ {q : ℕ} (p₀ : Fin q) : PauliString q :=
  fun j => if j = p₀ then .Z else .I

/-- `Z`-only support mask of a Pauli string `P`. -/
def zMask {q : ℕ} (P : PauliString q) : PauliString q :=
  fun j => if P j = .I then .I else .Z

/-- Clifford basis-change word mapping `zMask P` to `P` (`≤ 3 q` gates in `{H, T}`). -/
def pauliBasisWord {q : ℕ} (P : PauliString q) : List (CliffordTGate q) :=
  (List.finRange q).flatMap fun j => pauliBasisGate1 (P j) j

lemma pauliBasisWord_length {q : ℕ} (P : PauliString q) :
    (pauliBasisWord P).length ≤ 3 * q := by
  have h1 : ∀ ls : List (Fin q),
      (ls.flatMap fun j => pauliBasisGate1 (P j) j).length ≤ 3 * ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons j rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hg : (pauliBasisGate1 (P j) j).length ≤ 3 := by cases P j <;> simp [pauliBasisGate1]
        omega
  simpa [pauliBasisWord] using h1 (List.finRange q)

lemma pauliBasisWord_eval {q : ℕ} (P : PauliString q) :
    evalCliffordTWord (pauliBasisWord P) = prodSingleGates (fun j => basisMat1 (P j)) := by
  have hgen : ∀ ls : List (Fin q), ls.Nodup →
      evalCliffordTWord (ls.flatMap fun j => pauliBasisGate1 (P j) j) =
        prodSingleGates (fun j => if j ∈ ls then basisMat1 (P j) else 1) := by
    intro ls hnd
    induction ls with
    | nil =>
        ext x y
        simp only [List.flatMap_nil, evalCliffordTWord, prodSingleGates, List.not_mem_nil,
          ↓reduceIte, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp only [hxy, ↓reduceIte]
          have hex : ∃ j : Fin q, x j ≠ y j := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨j, hj⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte])).symm
    | cons i rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, evalCliffordTWord_append, ih hnd.2]
        let Grest : Fin q → Matrix Qubit Qubit ℂ := fun j => if j ∈ rest then basisMat1 (P j) else 1
        have hGi : Grest i = 1 := by simp [Grest, hnd.1]
        have hstep : evalCliffordTWord (pauliBasisGate1 (P i) i) * prodSingleGates Grest =
            prodSingleGates (Function.update Grest i (basisMat1 (P i) * Grest i)) := by
          cases hPi : P i with
          | I =>
              simp only [pauliBasisGate1, evalCliffordTWord, Matrix.one_mul]
              congr 1; funext j; by_cases hj : j = i
              · subst hj; simp [basisMat1]
              · simp [hj]
          | Z =>
              simp only [pauliBasisGate1, evalCliffordTWord, Matrix.one_mul]
              congr 1; funext j; by_cases hj : j = i
              · subst hj; simp [basisMat1]
              · simp [hj]
          | X =>
              simp only [pauliBasisGate1, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
              exact liftSingleQubitGate_mul_prod i hadamard1Mat Grest
          | Y =>
              simp only [pauliBasisGate1, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
              rw [Matrix.mul_assoc, Matrix.mul_assoc, liftSingleQubitGate_mul_prod,
                liftSingleQubitGate_mul_prod, liftSingleQubitGate_mul_prod]
              congr 1; funext j
              by_cases hj : j = i
              · subst hj; simp [basisMat1, Matrix.mul_assoc]
              · simp [hj]
        rw [show (fun j => if j ∈ rest then basisMat1 (P j) else 1) = Grest from rfl, hstep]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [hGi]
        · simp [Grest, hj]
  have h := hgen (List.finRange q) (List.nodup_finRange q)
  rw [pauliBasisWord, h]
  congr 1; funext j; simp

lemma pauliBasisWord_conj_zMask {q : ℕ} (P : PauliString q) :
    evalCliffordTWord (pauliBasisWord P) * pauliMat (zMask P) * (evalCliffordTWord (pauliBasisWord P))ᴴ =
      pauliMat P := by
  have hz : pauliMat (zMask P) = prodSingleGates (fun j => pauli1Mat (zMask P j)) := by
    ext x y; exact pauliMat_apply (zMask P) x y
  have hP : pauliMat P = prodSingleGates (fun j => pauli1Mat (P j)) := by
    ext x y; exact pauliMat_apply P x y
  rw [pauliBasisWord_eval, hz, hP, prodSingleGates_conjTranspose, prodSingleGates_mul,
    prodSingleGates_mul]
  congr 1; funext j
  exact basisMat1_conj_zMask (P j)

/-- Bit-flip action of `CNOT(ctrl, tgt)` on computational basis vectors `QubitVec q`. -/
private def cnotFlip {q : ℕ} (ctrl tgt : Fin q) (x : QubitVec q) : QubitVec q :=
  fun j => if j = tgt then (if x ctrl = 1 then 1 - x tgt else x tgt) else x j

private lemma cnotFlip_inv {q : ℕ} {ctrl tgt : Fin q} (hne : ctrl ≠ tgt) (x : QubitVec q) :
    cnotFlip ctrl tgt (cnotFlip ctrl tgt x) = x := by
  funext j; dsimp only [cnotFlip]
  by_cases hj : j = tgt
  · subst hj; simp only [hne, ↓reduceIte]
    have hbit : ∀ c t : Qubit, (if c = 1 then 1 - (if c = 1 then 1 - t else t) else (if c = 1 then 1 - t else t)) = t := by
      decide
    exact hbit (x ctrl) (x j)
  · simp [hj]

private lemma cnotQubitGate_conj_diagonal {q : ℕ} {ctrl tgt : Fin q} (hne : ctrl ≠ tgt)
    (f : QubitVec q → ℂ) :
    cnotQubitGate ctrl tgt * Matrix.diagonal f * (cnotQubitGate ctrl tgt)ᴴ =
      Matrix.diagonal (fun x => f (cnotFlip ctrl tgt x)) := by
  have hcnot_eq : ∀ z y : QubitVec q, cnotQubitGate ctrl tgt z y = if z = cnotFlip ctrl tgt y then 1 else 0 := by
    intro z y; dsimp only [cnotQubitGate]
    have hiff : ((∀ j, j ≠ tgt → z j = y j) ∧ z tgt = (if y ctrl = 1 then 1 - y tgt else y tgt)) ↔
        z = cnotFlip ctrl tgt y := by
      constructor
      · rintro ⟨ho, ht⟩; funext j
        by_cases hj : j = tgt
        · subst hj; simpa [cnotFlip] using ht
        · simp [cnotFlip, hj, ho j hj]
      · rintro rfl; exact ⟨fun j hj => by simp [cnotFlip, hj], by simp [cnotFlip]⟩
    simp only [hiff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcnot_eq]
  rw [Finset.sum_eq_single (cnotFlip ctrl tgt y)]
  · rw [cnotFlip_inv hne]
    simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (cnotFlip ctrl tgt y)]
    · rw [Matrix.diagonal_apply_eq, cnotFlip_inv hne]
      by_cases hxy : x = y
      · subst hxy; simp [Matrix.diagonal_apply_eq]
      · simp only [hxy, ↓reduceIte, zero_mul, Matrix.diagonal_apply_ne _ hxy]
    · intro z _ hz; rw [Matrix.diagonal_apply_ne _ hz, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro z _ hz
    have hne' : cnotFlip ctrl tgt z ≠ y := fun h => hz (by rw [← h, cnotFlip_inv hne])
    have hne'' : y ≠ cnotFlip ctrl tgt z := hne'.symm
    simp [hne'']
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- CNOT parity-ladder word collecting parity of `P`'s support onto qubit `p₀` (`≤ q` gates). -/
def cnotLadderWord {q : ℕ} (P : PauliString q) (p₀ : Fin q) : List (CliffordTGate q) :=
  (List.finRange q).flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []

lemma cnotLadderWord_length {q : ℕ} (P : PauliString q) (p₀ : Fin q) :
    (cnotLadderWord P p₀).length ≤ q := by
  have h1 : ∀ ls : List (Fin q),
      (ls.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []).length ≤ ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons j rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  simpa [cnotLadderWord] using h1 (List.finRange q)

private lemma pauliMat_zSet_eq_diagonal {q : ℕ} (S : Finset (Fin q)) :
    pauliMat (fun j : Fin q => if j ∈ S then .Z else .I) =
      Matrix.diagonal (fun x : QubitVec q => ∏ j ∈ S, (-1 : ℂ) ^ (x j).val) := by
  ext x y
  rw [pauliMat_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceIte, pauli1Mat]
      generalize hxj : x j = b
      fin_cases b <;> simp [Qubit.Z]
    · intro j _ hj; simp [hj, pauli1Mat]
  · simp only [Matrix.diagonal_apply_ne _ hxy]
    have hex : ∃ j : Fin q, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hS : j ∈ S
    · simp only [hS, ↓reduceIte, pauli1Mat]
      generalize hxj : x j = a at hj ⊢
      generalize hyj : y j = b at hj ⊢
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.Z]
    · simp [hS, pauli1Mat, hj]

lemma cnotLadderWord_conj_singleZ {q : ℕ} (P : PauliString q) (p₀ : Fin q) (hp₀ : P p₀ ≠ .I) :
    evalCliffordTWord (cnotLadderWord P p₀) * pauliMat (singleZ p₀) *
        (evalCliffordTWord (cnotLadderWord P p₀))ᴴ =
      pauliMat (zMask P) := by
  have hbit_sign : ∀ c t : Qubit,
      (-1 : ℂ) ^ (if c = 1 then 1 - t else t).val = (-1 : ℂ) ^ c.val * (-1 : ℂ) ^ t.val := by
    intro c t; fin_cases c <;> fin_cases t <;> norm_num
  have hgen : ∀ ls : List (Fin q), ls.Nodup →
      let w := ls.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []
      let S : Finset (Fin q) := insert p₀ ((ls.toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I)
      evalCliffordTWord w * Matrix.diagonal (fun x : QubitVec q => (-1 : ℂ) ^ (x p₀).val) *
        (evalCliffordTWord w)ᴴ =
        Matrix.diagonal (fun x : QubitVec q => ∏ j ∈ S, (-1 : ℂ) ^ (x j).val) := by
    intro ls hnd
    induction ls with
    | nil =>
        simp only [List.flatMap_nil, evalCliffordTWord, Matrix.one_mul, Matrix.conjTranspose_one,
          Matrix.mul_one, List.toFinset_nil, Finset.filter_empty]
        congr 1; funext x; simp
    | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2
        dsimp only at ih' ⊢
        rw [List.flatMap_cons]
        by_cases ha : a ≠ p₀ ∧ P a ≠ .I
        · rw [dite_eq_left ha, evalCliffordTWord_append, Matrix.conjTranspose_mul]
          simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
          have hrearr :
              cnotQubitGate a p₀ * evalCliffordTWord (rest.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []) *
                Matrix.diagonal (fun x : QubitVec q => (-1 : ℂ) ^ (x p₀).val) *
                ((evalCliffordTWord (rest.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []))ᴴ *
                  (cnotQubitGate a p₀)ᴴ) =
              cnotQubitGate a p₀ *
                (evalCliffordTWord (rest.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []) *
                  Matrix.diagonal (fun x : QubitVec q => (-1 : ℂ) ^ (x p₀).val) *
                  (evalCliffordTWord (rest.flatMap fun j => if h : j ≠ p₀ ∧ P j ≠ .I then [CliffordTGate.CNOT j p₀ h.1] else []))ᴴ) *
                (cnotQubitGate a p₀)ᴴ := by
            simp only [Matrix.mul_assoc]
          rw [hrearr, ih', cnotQubitGate_conj_diagonal ha.1]
          congr 1; funext x
          set S₀ : Finset (Fin q) := insert p₀ (rest.toFinset.filter fun j => j ≠ p₀ ∧ P j ≠ .I)
          have ha_not_S₀ : a ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, not_or]
            exact ⟨ha.1, fun h => hnd.1 h.1⟩
          have hS_eq : insert p₀ ((a :: rest).toFinset.filter fun j => j ≠ p₀ ∧ P j ≠ .I) = insert a S₀ := by
            ext j; simp only [S₀, List.toFinset_cons, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro (rfl | ⟨rfl | hrest, hj⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hrest, hj⟩)
            · rintro (rfl | rfl | ⟨hrest, hj⟩)
              · exact Or.inr ⟨Or.inl rfl, ha⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hrest, hj⟩
          rw [hS_eq, Finset.prod_insert ha_not_S₀]
          have hp₀_S₀ : p₀ ∈ S₀ := Finset.mem_insert_self _ _
          rw [← Finset.mul_prod_erase S₀ (fun j => (-1 : ℂ) ^ (cnotFlip a p₀ x j).val) hp₀_S₀,
            ← Finset.mul_prod_erase S₀ (fun j => (-1 : ℂ) ^ (x j).val) hp₀_S₀]
          have hrest_eq : ∏ j ∈ S₀.erase p₀, (-1 : ℂ) ^ (cnotFlip a p₀ x j).val =
              ∏ j ∈ S₀.erase p₀, (-1 : ℂ) ^ (x j).val :=
            Finset.prod_congr rfl fun j hj => by simp [cnotFlip, Finset.ne_of_mem_erase hj]
          rw [hrest_eq]
          simp only [cnotFlip, ↓reduceIte, hbit_sign]
          ring
        · rw [dite_eq_right ha, List.nil_append]
          rw [ih']
          congr 1; funext x
          have hS_eq : insert p₀ ((a :: rest).toFinset.filter fun j => j ≠ p₀ ∧ P j ≠ .I) =
              insert p₀ (rest.toFinset.filter fun j => j ≠ p₀ ∧ P j ≠ .I) := by
            ext j; simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro (rfl | ⟨rfl | hrest, hj⟩)
              · exact Or.inl rfl
              · exact False.elim (ha hj)
              · exact Or.inr ⟨hrest, hj⟩
            · rintro (rfl | ⟨hrest, hj⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hrest, hj⟩
          rw [hS_eq]
  have hsingle : pauliMat (singleZ p₀) = Matrix.diagonal (fun x : QubitVec q => (-1 : ℂ) ^ (x p₀).val) := by
    have hs : singleZ p₀ = fun j : Fin q => if j ∈ ({p₀} : Finset (Fin q)) then .Z else .I :=
      funext fun j => by simp [singleZ]
    rw [hs, pauliMat_zSet_eq_diagonal]; simp
  have hmask : pauliMat (zMask P) =
      Matrix.diagonal (fun x : QubitVec q =>
        ∏ j ∈ insert p₀ (((List.finRange q).toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I), (-1 : ℂ) ^ (x j).val) := by
    have hstr : zMask P = fun j : Fin q =>
        if j ∈ insert p₀ (((List.finRange q).toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I) then .Z else .I := by
      funext j
      have hiff : j ∈ insert p₀ (((List.finRange q).toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I) ↔ P j ≠ .I := by
        simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and]
        by_cases hj : j = p₀
        · subst hj; simp [hp₀]
        · simp [hj]
      by_cases hP : P j = .I
      · have hnot : j ∉ insert p₀ (((List.finRange q).toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I) :=
          fun hc => (hiff.mp hc) hP
        simp only [zMask, hP, hnot, ↓reduceIte]
      · have hmem : j ∈ insert p₀ (((List.finRange q).toFinset).filter fun j => j ≠ p₀ ∧ P j ≠ .I) :=
          hiff.mpr hP
        simp only [zMask, hP, hmem, ↓reduceIte]
    rw [hstr, pauliMat_zSet_eq_diagonal]
  rw [hsingle, hmask]
  exact hgen (List.finRange q) (List.nodup_finRange q)

/-- Exact Euler formula for any Pauli rotation:
    `unitaryEvol (θ • pauliHerm P) 1 = cos θ • I - (i sin θ) • pauliMat P`. -/
theorem unitaryEvol_pauliHerm_eq_cos_sin {q : ℕ} (P : PauliString q) (θ : ℝ) :
    unitaryEvol (θ • pauliHerm P) 1 =
      (Real.cos θ : ℂ) • (1 : Matrix (QubitVec q) (QubitVec q) ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • pauliMat P := by
  let g : ℝ → Matrix (QubitVec q) (QubitVec q) ℂ := fun r =>
    (Real.cos (r * θ) : ℂ) • (1 : Matrix (QubitVec q) (QubitVec q) ℂ) -
      (Complex.I * (Real.sin (r * θ) : ℂ)) • pauliMat P
  have hg0 : g 0 = 1 := by simp [g]
  have hgd : ∀ s : ℝ,
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec q)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec q)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec q) (QubitVec q) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      HasDerivAt g (((-Complex.I) • (θ • pauliHerm P).mat) * g s) s := by
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec q)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec q)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec q) (QubitVec q) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    have hlin : HasDerivAt (fun r : ℝ => r * θ) θ s := by simpa using (hasDerivAt_id s).mul_const θ
    have hcos_r : HasDerivAt (fun r : ℝ => Real.cos (r * θ)) (-Real.sin (s * θ) * θ) s :=
      hlin.cos
    have hsin_r : HasDerivAt (fun r : ℝ => Real.sin (r * θ)) (Real.cos (s * θ) * θ) s :=
      hlin.sin
    have hcos_c : HasDerivAt (fun r : ℝ => (Real.cos (r * θ) : ℂ)) ((-Real.sin (s * θ) * θ : ℝ) : ℂ) s :=
      hcos_r.ofReal_comp
    have hsin_c : HasDerivAt (fun r : ℝ => Complex.I * (Real.sin (r * θ) : ℂ))
        (Complex.I * ((Real.cos (s * θ) * θ : ℝ) : ℂ)) s :=
      (hsin_r.ofReal_comp).const_mul Complex.I
    have hsub := (hcos_c.smul_const (1 : Matrix (QubitVec q) (QubitVec q) ℂ)).sub (hsin_c.smul_const (pauliMat P))
    refine hsub.congr_deriv ?_
    have hmat : (θ • pauliHerm P).mat = (θ : ℂ) • pauliMat P := by
      rw [HermitianMat.mat_smul, pauliHerm_mat, real_smul_eq_complex_smul]
    rw [hmat]
    dsimp only [g]
    simp_rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, pauliMat_sq_one P, smul_smul]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h := unitaryEvol_unique_of_hasDerivAt (θ • pauliHerm P) hg0 hgd 1
  simpa [g] using h.symm

/-- **Exact Clifford + `R_z` parity-ladder decomposition of any non-identity Pauli rotation
    (`app_pauli_gates.tex:60–62`):**
    For any Pauli string `P : PauliString q` with support qubit `p₀` (`P p₀ ≠ .I`) and any angle `θ : ℝ`,
    `wC := pauliBasisWord P ++ cnotLadderWord P p₀` has `≤ 4 q` Clifford+T gates and satisfies
    `unitaryEvol (θ • pauliHerm P) 1 = U_C * liftSingleQubitGate p₀ (rzMat θ) * U_C†`. -/
theorem pauli_rotation_exact_clifford_rz {q : ℕ} (P : PauliString q) (p₀ : Fin q) (hp₀ : P p₀ ≠ .I) (θ : ℝ) :
    let wC := pauliBasisWord P ++ cnotLadderWord P p₀
    wC.length ≤ 4 * q ∧
    unitaryEvol (θ • pauliHerm P) 1 =
      evalCliffordTWord wC * liftSingleQubitGate p₀ (rzMat θ) * evalCliffordTWord (cliffordTInvWord wC) := by
  intro wC
  have hlen : wC.length ≤ 4 * q := by
    dsimp only [wC]; rw [List.length_append]
    have h1 := pauliBasisWord_length P
    have h2 := cnotLadderWord_length P p₀
    omega
  refine ⟨hlen, ?_⟩
  have hconjP : evalCliffordTWord wC * pauliMat (singleZ p₀) * (evalCliffordTWord wC)ᴴ = pauliMat P := by
    dsimp only [wC]
    rw [evalCliffordTWord_append, Matrix.conjTranspose_mul]
    calc evalCliffordTWord (pauliBasisWord P) * evalCliffordTWord (cnotLadderWord P p₀) *
          pauliMat (singleZ p₀) *
          ((evalCliffordTWord (cnotLadderWord P p₀))ᴴ * (evalCliffordTWord (pauliBasisWord P))ᴴ)
        = evalCliffordTWord (pauliBasisWord P) *
          (evalCliffordTWord (cnotLadderWord P p₀) * pauliMat (singleZ p₀) *
            (evalCliffordTWord (cnotLadderWord P p₀))ᴴ) *
          (evalCliffordTWord (pauliBasisWord P))ᴴ := by simp only [Matrix.mul_assoc]
      _ = evalCliffordTWord (pauliBasisWord P) * pauliMat (zMask P) *
          (evalCliffordTWord (pauliBasisWord P))ᴴ := by rw [cnotLadderWord_conj_singleZ P p₀ hp₀]
      _ = pauliMat P := pauliBasisWord_conj_zMask P
  have hrz_eq : liftSingleQubitGate p₀ (rzMat θ) =
      (Real.cos θ : ℂ) • (1 : Matrix (QubitVec q) (QubitVec q) ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • pauliMat (singleZ p₀) := by
    have h1 : rzMat θ = (Real.cos θ : ℂ) • (1 : Matrix Qubit Qubit ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • (Qubit.Z : Matrix Qubit Qubit ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [rzMat, Qubit.Z]
      · have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      · rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
    have hsz : pauliMat (singleZ p₀) = liftSingleQubitGate p₀ (Qubit.Z : Matrix Qubit Qubit ℂ) := by
      ext x y
      rw [pauliMat_apply]
      dsimp only [liftSingleQubitGate, singleZ]
      by_cases ho : ∀ j : Fin q, j ≠ p₀ → x j = y j
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ho))]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
        have hrest : ∏ j ∈ Finset.univ.erase p₀, pauli1Mat (if j = p₀ then .Z else .I) (x j) (y j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hne := Finset.ne_of_mem_erase hj
            simp [hne, pauli1Mat, Matrix.one_apply, ho j hne]
        simp only [↓reduceIte, hrest, mul_one]; rfl
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (ho hp))]
        push Not at ho
        rcases ho with ⟨j, hjne, hjxy⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjne, pauli1Mat, hjxy])
    rw [h1, hsz]
    ext x y
    simp only [liftSingleQubitGate, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases ho : ∀ j : Fin q, j ≠ p₀ → x j = y j
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ho)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn ho))]
      by_cases hx : x p₀ = y p₀
      · have hxy : x = y := funext fun j => by
          by_cases hj : j = p₀
          · subst hj; exact hx
          · exact ho j hj
        simp only [hxy, ↓reduceIte]
      · have hxy : x ≠ y := fun h => hx (congrFun h p₀)
        simp only [hx, hxy, ↓reduceIte]
    · have hxy : x ≠ y := fun h => ho fun j _ => congrFun h j
      rw [ite_eq_right_iff.mpr (fun hp => False.elim (ho hp)),
        ite_eq_right_iff.mpr (fun hp => False.elim (ho hp))]
      simp only [hxy, ↓reduceIte, mul_zero, sub_self]
  have hUU : evalCliffordTWord wC * (evalCliffordTWord wC)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (evalCliffordTWord_mem_unitary wC)
  rw [evalCliffordTWord_inv, hrz_eq, unitaryEvol_pauliHerm_eq_cos_sin, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, hconjP]

/-! ### Taylor Entry Approximation & Clifford+T Synthesis of Pauli Rotations -/

/-- Canonical equivalence `QubitVec 1 ≃ Qubit`. -/
private def fin1QubitEquiv : QubitVec 1 ≃ Qubit where
  toFun := fun x => x 0
  invFun := fun b _ => b
  left_inv := fun x => funext fun i => by fin_cases i; rfl
  right_inv := fun _ => rfl

/-- Lift a single-qubit `CliffordTGate 1` word to act on qubit `p₀ : Fin q`. -/
def liftCliffordTWord {q : ℕ} (p₀ : Fin q) : List (CliffordTGate 1) → List (CliffordTGate q)
  | [] => []
  | .H _ :: rest => .H p₀ :: liftCliffordTWord p₀ rest
  | .T _ :: rest => .T p₀ :: liftCliffordTWord p₀ rest
  | .Tdag _ :: rest => .Tdag p₀ :: liftCliffordTWord p₀ rest
  | .CNOT c t hne :: _ => False.elim (hne (Subsingleton.elim c t))

lemma liftCliffordTWord_length {q : ℕ} (p₀ : Fin q) (w : List (CliffordTGate 1)) :
    (liftCliffordTWord p₀ w).length = w.length := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | H _ | T _ | Tdag _ => simp [liftCliffordTWord, ih]
      | CNOT c t hne => exact False.elim (hne (Subsingleton.elim c t))

private lemma liftSingleQubitGate_mul {q : ℕ} (i : Fin q) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * liftSingleQubitGate i B = liftSingleQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate]
  by_cases ho : ∀ j : Fin q, j ≠ i → x j = y j
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ho))]
    let f : Qubit → QubitVec q := fun a j => if j = i then a else x j
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ j, j ≠ i → x j = f a j := fun j hj => by simp [f, hj]
        have h2 : ∀ j, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, ho j hj]
        have hfi : f a i = a := by simp [f]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn h2)), hfi]
      · intro a _ b _ hab; have := congrFun hab i; simpa [f] using this
    · intro z _ hz
      by_cases hxz : ∀ j, j ≠ i → x j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z i, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp [f]
        · simp [f, hj, hxz j hj]
      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hxz hp))]; simp
  · rw [ite_eq_right_iff.mpr (fun hp => False.elim (ho hp))]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j, j ≠ i → x j = z j
    · have hzy : ¬ ∀ j, j ≠ i → z j = y j := fun h => ho fun j hj => (hxz j hj).trans (h j hj)
      rw [ite_eq_right_iff.mpr (fun hp => False.elim (hzy hp))]; simp
    · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hxz hp))]; simp

lemma evalCliffordTWord_lift {q : ℕ} (p₀ : Fin q) (w : List (CliffordTGate 1)) :
    evalCliffordTWord (liftCliffordTWord p₀ w) =
      liftSingleQubitGate p₀ ((evalCliffordTWord w).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm) := by
  induction w with
  | nil =>
      ext x y
      simp only [liftCliffordTWord, evalCliffordTWord, liftSingleQubitGate, Matrix.submatrix_apply,
        Matrix.one_apply]
      by_cases ho : ∀ j : Fin q, j ≠ p₀ → x j = y j
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ho))]
        have hiff : fin1QubitEquiv.symm (x p₀) = fin1QubitEquiv.symm (y p₀) ↔ x = y := by
          constructor
          · intro h; funext j
            by_cases hj : j = p₀
            · subst hj; exact fin1QubitEquiv.symm.injective h
            · exact ho j hj
          · rintro rfl; rfl
        by_cases h : x = y
        · simp only [h, ↓reduceIte]
        · have h' : fin1QubitEquiv.symm (x p₀) ≠ fin1QubitEquiv.symm (y p₀) := fun hc => h (hiff.mp hc)
          simp only [h', h, ↓reduceIte]
      · have hxy : x ≠ y := fun h => ho fun j _ => congrFun h j
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (ho hp))]
        simp only [hxy, ↓reduceIte]
  | cons g gs ih =>
      have hmul_sub : ∀ A B : Matrix (QubitVec 1) (QubitVec 1) ℂ,
          (A * B).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm =
            A.submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm *
            B.submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm := fun A B => by
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact Fintype.sum_equiv fin1QubitEquiv _
          (fun c => A (fin1QubitEquiv.symm a) (fin1QubitEquiv.symm c) * B (fin1QubitEquiv.symm c) (fin1QubitEquiv.symm b))
          (fun z => by rw [Equiv.symm_apply_apply])
      have hgate_sub : ∀ (G : Matrix Qubit Qubit ℂ) (i : Fin 1),
          (liftSingleQubitGate i G).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm = G := fun G i => by
        ext a b; fin_cases i
        simp [liftSingleQubitGate, fin1QubitEquiv]
      cases g with
      | H i =>
          simp only [liftCliffordTWord, evalCliffordTWord, evalCliffordTGate, ih, hmul_sub,
            hgate_sub, liftSingleQubitGate_mul]
      | T i =>
          simp only [liftCliffordTWord, evalCliffordTWord, evalCliffordTGate, ih, hmul_sub,
            hgate_sub, liftSingleQubitGate_mul]
      | Tdag i =>
          simp only [liftCliffordTWord, evalCliffordTWord, evalCliffordTGate, ih, hmul_sub,
            hgate_sub, liftSingleQubitGate_mul]
      | CNOT c t hne => exact False.elim (hne (Subsingleton.elim c t))

/-- Lifting a single-qubit matrix `A` to qubit `i` does not increase its L2 spectral operator norm. -/
lemma liftSingleQubitGate_opNorm_le {q : ℕ} (i : Fin q) (A : Matrix Qubit Qubit ℂ) :
    ‖liftSingleQubitGate i A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    let Rest := {j : Fin q // j ≠ i} → Qubit
    let e : QubitVec q ≃ Rest × Qubit :=
      { toFun := fun z => (fun j => z j.1, z i)
        invFun := fun p j => if h : j = i then p.2 else p.1 ⟨j, h⟩
        left_inv := fun z => funext fun j => by by_cases h : j = i <;> simp [h]
        right_inv := fun ⟨r, b⟩ => Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj]) (by simp) }
    have hnorm_lhs : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) x‖ ^ 2 =
        ∑ r : Rest, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 fun b : Qubit => x.ofLp (e.symm (r, b)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftSingleQubitGate]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        have h1 : ∀ j : Fin q, j ≠ i → e.symm (r, b) j = e.symm (r, b') j := fun j hj => by simp [e, hj]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1))]
        simp [e]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun b' _ => ?_
        have hne : ¬ ∀ j : Fin q, j ≠ i → e.symm (r, b) j = e.symm (r', b') j := by
          intro hall; apply hr'; funext ⟨j, hj⟩
          have := hall j hj; simpa [e, hj] using this.symm
        simp [hne]
      · simp
    have hnorm_x : ‖x‖ ^ 2 =
        ∑ r : Rest, ‖WithLp.toLp 2 (fun b : Qubit => x.ofLp (e.symm (r, b)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ =>
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun b : Qubit => x.ofLp (e.symm (r, b)))).symm
    rw [hnorm_lhs, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 fun b : Qubit => x.ofLp (e.symm (r, b)))‖ ≤
        ‖A‖ * ‖WithLp.toLp 2 (fun b : Qubit => x.ofLp (e.symm (r, b)))‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm _ _
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hA 2
    rwa [mul_pow] at hpow
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) x‖ ≤ ‖A‖ * ‖x‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

/-- Elementary Taylor remainder bound for `exp(i t θ)` proved directly by FTC induction:
    `‖exp(i t θ) - ∑_{k < N} (i t θ)^k / k!‖ ≤ t^N |θ|^N / N!` for `t ≥ 0`. -/
lemma cexp_I_taylor_bound :
    ∀ (N : ℕ) (θ t : ℝ), 0 ≤ t →
      ‖Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range N, (Complex.I * ((t * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
        t ^ N * |θ| ^ N / (N.factorial : ℝ)
  | 0, θ, t, _ => by
      simp [Complex.norm_exp]
  | N + 1, θ, t, ht => by
      let R : ℕ → ℝ → ℂ := fun m r =>
        Complex.exp (Complex.I * ((r * θ : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range m, (Complex.I * ((r * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
      have hR0 : R (N + 1) 0 = 0 := by
        dsimp only [R]
        rw [Finset.sum_range_succ']
        simp
      have hderiv : ∀ s : ℝ, HasDerivAt (R (N + 1)) ((Complex.I * (θ : ℂ)) * R N s) s := by
        intro s
        have hlin : HasDerivAt (fun r : ℝ => Complex.I * ((r * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) s := by
          have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          have h2 := (h1.mul_const (θ : ℂ)).const_mul Complex.I
          refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
          · push_cast; ring
          · ring
        have hexp : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r * θ : ℝ) : ℂ)))
            ((Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ))) s :=
          hlin.cexp.congr_deriv (by ring)
        have hsum_eq : (fun r : ℝ => ∑ k ∈ Finset.range (N + 1), (Complex.I * ((r * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
            fun r : ℝ => (1 : ℂ) + ∑ k ∈ Finset.range N, (Complex.I * ((r * θ : ℝ) : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ) := by
          funext r; rw [Finset.sum_range_succ', add_comm]; simp
        have hterm : ∀ k ∈ Finset.range N,
            HasDerivAt (fun r : ℝ => (Complex.I * ((r * θ : ℝ) : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ))
              ((Complex.I * (θ : ℂ)) * ((Complex.I * ((s * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) s := by
          intro k _
          have hd := (hlin.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℂ)
          refine hd.congr_deriv ?_
          have hfac : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [hfac]; field_simp [hk1, hkf]; push_cast; ring
        have hsum_d : HasDerivAt (fun r : ℝ => ∑ k ∈ Finset.range (N + 1), (Complex.I * ((r * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
            ((Complex.I * (θ : ℂ)) * ∑ k ∈ Finset.range N, (Complex.I * ((s * θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) s := by
          rw [hsum_eq, Finset.mul_sum]
          simpa using (hasDerivAt_const s (1 : ℂ)).fun_add (HasDerivAt.fun_sum hterm)
        have hsub := hexp.sub hsum_d
        refine hsub.congr_deriv ?_
        dsimp only [R]; ring
      have hcont : Continuous (fun s : ℝ => (Complex.I * (θ : ℂ)) * R N s) := by
        refine continuous_const.mul ?_
        have hlin_c : Continuous (fun s : ℝ => Complex.I * ((s * θ : ℝ) : ℂ)) :=
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
        exact (Complex.continuous_exp.comp hlin_c).sub
          (continuous_finsetSum _ fun k _ => (hlin_c.pow k).div_const _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
      rw [hR0, sub_zero] at hftc
      have hbound_int : ∀ s ∈ Set.Ioc 0 t,
          ‖(Complex.I * (θ : ℂ)) * R N s‖ ≤ (|θ| ^ (N + 1) / (N.factorial : ℝ)) * s ^ N := by
        intro s hs
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hih := cexp_I_taylor_bound N θ s hs.1.le
        calc |θ| * ‖R N s‖
            ≤ |θ| * (s ^ N * |θ| ^ N / (N.factorial : ℝ)) := mul_le_mul_of_nonneg_left hih (abs_nonneg θ)
          _ = (|θ| ^ (N + 1) / (N.factorial : ℝ)) * s ^ N := by rw [pow_succ]; ring
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
        (Filter.Eventually.of_forall hbound_int)
        ((continuous_const.mul (continuous_pow N)).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      rw [hftc, intervalIntegral.integral_const_mul, integral_pow] at hnorm_le
      have hval : (|θ| ^ (N + 1) / (N.factorial : ℝ)) * ((t ^ (N + 1) - 0 ^ (N + 1)) / ((N : ℝ) + 1)) =
          t ^ (N + 1) * |θ| ^ (N + 1) / (((N + 1).factorial : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) ^ (N + 1) = 0 := zero_pow (Nat.succ_ne_zero N)
        have hfac : (((N + 1).factorial : ℕ) : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [h0, sub_zero, hfac, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hval] at hnorm_le
      exact hnorm_le

/-- Reduced angle `θ₀ ∈ [0, 2π)` congruent to `θ` mod `2π`, and `b`-bit Taylor approximation of
    `rzMat θ` on `QubitVec 1` using `17 + b` Taylor terms (`app_pauli_gates.tex:62–63`). -/
def rzMatTaylor (θ : ℝ) (b : ℕ) : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  let θ₀ : ℝ := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  let N : ℕ := 17 + b
  let eNeg : ℂ := ∑ k ∈ Finset.range N, (Complex.I * ((-θ₀ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
  let ePos : ℂ := ∑ k ∈ Finset.range N, (Complex.I * ((θ₀ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
  (Matrix.diagonal ![eNeg, ePos]).submatrix fin1QubitEquiv fin1QubitEquiv

lemma rzMatTaylor_approx (θ : ℝ) (b : ℕ) :
    ∀ x y : QubitVec 1,
      ‖rzMatTaylor θ b x y - (rzMat θ).submatrix fin1QubitEquiv fin1QubitEquiv x y‖ ≤
        (2 : ℝ) ^ (-(b : ℝ)) := by
  let θ₀ : ℝ := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hθ₀_nn : 0 ≤ θ₀ := by
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_left hfl h2pi_pos.le
    rw [mul_div_cancel₀ _ h2pi_pos.ne'] at hmul
    dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < 7 := by
    have hfl := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_left hfl h2pi_pos
    rw [mul_div_cancel₀ _ h2pi_pos.ne'] at hmul
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    dsimp only [θ₀]; linarith
  have hθ₀_abs : |θ₀| ≤ 7 := by rw [abs_of_nonneg hθ₀_nn]; linarith
  have hfac_tail : ∀ m : ℕ, (7 : ℝ) ^ (14 + m) / ((14 + m).factorial : ℝ) ≤ 8 * ((1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero =>
        norm_num [Nat.factorial]
    | succ m ih =>
        have h1 : 14 + (m + 1) = (14 + m) + 1 := by omega
        rw [h1, pow_succ, Nat.factorial_succ]
        push_cast
        have hstep : (7 : ℝ) / (14 + (m : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        calc (7 : ℝ) ^ (14 + m) * 7 / ((14 + (m : ℝ) + 1) * ((14 + m).factorial : ℝ))
            = ((7 : ℝ) ^ (14 + m) / ((14 + m).factorial : ℝ)) * (7 / (14 + (m : ℝ) + 1)) := by
                rw [mul_comm (14 + (m : ℝ) + 1), mul_div_mul_comm]
          _ ≤ (8 * (1 / 2 : ℝ) ^ m) * (1 / 2) :=
              mul_le_mul ih hstep (by positivity) (by positivity)
          _ = 8 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have htail_b : (7 : ℝ) ^ (17 + b) / ((17 + b).factorial : ℝ) ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
    have h := hfac_tail (b + 3)
    have h17 : 14 + (b + 3) = 17 + b := by omega
    rw [h17] at h
    have hrhs : 8 * (1 / 2 : ℝ) ^ (b + 3) = (2 : ℝ) ^ (-(b : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, pow_add,
        inv_pow, inv_pow]; norm_num; ring
    linarith
  have hper_pos : Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((θ₀ : ℝ) : ℂ)) := by
    have hdiff : Complex.I * (θ : ℂ) = Complex.I * (θ₀ : ℂ) + (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ₀]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper_neg : Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) := by
    have hdiff : -Complex.I * (θ : ℂ) = Complex.I * ((-θ₀ : ℝ) : ℂ) + (-⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ₀]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  intro x y
  dsimp only [rzMatTaylor, rzMat, Matrix.submatrix_apply]
  generalize hx : fin1QubitEquiv x = a
  generalize hy : fin1QubitEquiv y = c
  fin_cases a <;> fin_cases c
  · simp only [Matrix.diagonal_apply_eq]
    rw [hper_neg, norm_sub_rev]
    have h1 := cexp_I_taylor_bound (17 + b) (-θ₀) 1 zero_le_one
    simp only [one_mul, one_pow, abs_neg] at h1
    exact h1.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hθ₀_abs _) (by positivity)).trans htail_b)
  · simp [Matrix.diagonal]
  · simp [Matrix.diagonal]
  · simp only [Matrix.diagonal_apply_eq]
    rw [hper_pos, norm_sub_rev]
    have h1 := cexp_I_taylor_bound (17 + b) θ₀ 1 zero_le_one
    simp only [one_mul, one_pow] at h1
    exact h1.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hθ₀_abs _) (by positivity)).trans htail_b)

/-- **Clifford+T synthesis of any `q`-qubit Pauli rotation `exp(-i θ P)` (`app_pauli_gates.tex:60–63, 68`):**
    Using the exact Clifford+`R_z` parity ladder (`≤ 4 q` gates each side), Taylor `O(p)`-bit
    entries (`rzMatTaylor`), and `lem_app_synthesis sk 0 1 p hp`, synthesizes `unitaryEvol (θ • pauliHerm P) 1`
    on the **exact same `q` qubits (0 extra ancillas)** to spectral error `≤ 2^(-p)` up to global
    phase, using at most `8 * q + sk.gateCount 1 p` Clifford+T gates. -/
theorem pauli_rotation_cliffordT_synth (sk : SolovayKitaevSpec) {q : ℕ}
    (P : PauliString q) (θ : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (w : List (CliffordTGate q)) (φ : ℝ),
      w.length ≤ 8 * q + sk.gateCount 1 p ∧
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - unitaryEvol (θ • pauliHerm P) 1‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) := by
  by_cases hI : ∀ j : Fin q, P j = .I
  · -- Identity Pauli word: `unitaryEvol (θ • I) 1 = e^{-i θ} I`, pure global phase, 0 gates!
    refine ⟨[], -θ, Nat.zero_le _, ?_⟩
    have hP1 : pauliMat P = 1 := by
      have : P = fun _ => .I := funext hI
      rw [this, pauliMat_one_str]
    rw [evalCliffordTWord, unitaryEvol_pauliHerm_eq_cos_sin, hP1, ← sub_smul]
    have hphase : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      rw [show Complex.I * ((-θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hphase, sub_self, norm_zero]
    positivity
  · push Not at hI
    rcases hI with ⟨p₀, hp₀⟩
    obtain ⟨hlenC, hexact⟩ := pauli_rotation_exact_clifford_rz P p₀ hp₀ θ
    let wC := pauliBasisWord P ++ cnotLadderWord P p₀
    -- Synthesize the single-qubit `rzMat θ` via `lem_app_synthesis sk 0 1 p hp`
    let U1 : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
      (rzMat θ).submatrix fin1QubitEquiv fin1QubitEquiv
    have hU1_unit : U1 ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U1, Matrix.submatrix_apply, Matrix.one_apply]
      have hrz : (rzMat θ)ᴴ * rzMat θ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (rzMat_unitary θ)
      have hxy := congrFun (congrFun hrz (fin1QubitEquiv x)) (fin1QubitEquiv y)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
      rw [Fintype.sum_equiv fin1QubitEquiv _ (fun b => star (rzMat θ b (fin1QubitEquiv x)) * rzMat θ b (fin1QubitEquiv y))
        (fun _ => rfl), hxy]
      have hiff : fin1QubitEquiv x = fin1QubitEquiv y ↔ x = y := fin1QubitEquiv.injective.eq_iff
      by_cases h : x = y <;> simp [hiff, h]
    let U1_hat := rzMatTaylor θ (sk.entryBits (0 + 1) p)
    have happrox : ∀ x y : QubitVec 1, ‖U1_hat x y - U1 x y‖ ≤ (2 : ℝ) ^ (-(sk.entryBits (0 + 1) p : ℝ)) :=
      rzMatTaylor_approx θ (sk.entryBits (0 + 1) p)
    obtain ⟨w1, φ, herr1, hlen1, _, _, _, _⟩ := lem_app_synthesis sk 0 1 p hp U1 U1_hat hU1_unit happrox
    -- Convert `controlledUnitary 0 U1` back to `U1` (identical on `0 + 1 = 1` qubit)
    have hctrl0 : controlledUnitary 0 U1 = U1 := by
      ext x y
      simp only [controlledUnitary, Matrix.of_apply]
      have hvac : ∀ j : Fin 0, x (Fin.castAdd 1 j) = y (Fin.castAdd 1 j) := fun j => Fin.elim0 j
      have hvac1 : ∀ j : Fin 0, x (Fin.castAdd 1 j) = 1 := fun j => Fin.elim0 j
      have hnat : ∀ z : QubitVec (0 + 1), (fun i : Fin 1 => z (Fin.natAdd 0 i)) = z := fun z =>
        funext fun i => by fin_cases i; rfl
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hvac)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hvac1)), hnat x, hnat y]
    rw [hctrl0] at herr1
    -- Assemble full `q`-qubit Clifford+T word `wC ++ liftCliffordTWord p₀ w1 ++ cliffordTInvWord wC`
    let w : List (CliffordTGate q) := wC ++ liftCliffordTWord p₀ w1 ++ cliffordTInvWord wC
    refine ⟨w, φ, ?_, ?_⟩
    · dsimp only [w]
      rw [List.length_append, List.length_append, cliffordTInvWord_length, liftCliffordTWord_length]
      have hlenC' : wC.length ≤ 4 * q := hlenC
      simp only [zero_add] at hlen1
      omega
    · have hw_eval : evalCliffordTWord w =
          evalCliffordTWord wC * liftSingleQubitGate p₀ ((evalCliffordTWord w1).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm) *
            (evalCliffordTWord wC)ᴴ := by
        dsimp only [w]
        rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_lift, evalCliffordTWord_inv]
      have hdiff_eq : Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - unitaryEvol (θ • pauliHerm P) 1 =
          evalCliffordTWord wC *
            liftSingleQubitGate p₀ ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
              fin1QubitEquiv.symm fin1QubitEquiv.symm) *
            (evalCliffordTWord wC)ᴴ := by
        rw [hw_eval, hexact, evalCliffordTWord_inv]
        have hlift_sub :
            Complex.exp (Complex.I * (φ : ℂ)) •
              liftSingleQubitGate p₀ ((evalCliffordTWord w1).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm) -
            liftSingleQubitGate p₀ (rzMat θ) =
            liftSingleQubitGate p₀ ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
              fin1QubitEquiv.symm fin1QubitEquiv.symm) := by
          ext x y
          simp only [Matrix.sub_apply, Matrix.smul_apply, liftSingleQubitGate, Matrix.submatrix_apply, U1,
            Equiv.apply_symm_apply]
          split_ifs <;> simp
        calc Complex.exp (Complex.I * (φ : ℂ)) •
              (evalCliffordTWord wC * liftSingleQubitGate p₀ ((evalCliffordTWord w1).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm) *
                (evalCliffordTWord wC)ᴴ) -
            evalCliffordTWord wC * liftSingleQubitGate p₀ (rzMat θ) * (evalCliffordTWord wC)ᴴ
            = evalCliffordTWord wC *
                (Complex.exp (Complex.I * (φ : ℂ)) •
                  liftSingleQubitGate p₀ ((evalCliffordTWord w1).submatrix fin1QubitEquiv.symm fin1QubitEquiv.symm) -
                liftSingleQubitGate p₀ (rzMat θ)) *
                (evalCliffordTWord wC)ᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by rw [hlift_sub]
      rw [hdiff_eq]
      have hUC_norm : ‖evalCliffordTWord wC‖ ≤ 1 := unitary_l2_opNorm_le_one (evalCliffordTWord_mem_unitary wC)
      have hUCd_norm : ‖(evalCliffordTWord wC)ᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; exact hUC_norm
      have hsub_norm :
          ‖(Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
              fin1QubitEquiv.symm fin1QubitEquiv.symm‖ ≤
            ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1‖ := by
        rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        let v1 : EuclideanSpace ℂ (QubitVec 1) := WithLp.toLp 2 fun z => v.ofLp (fin1QubitEquiv z)
        have hv_norm : ‖v1‖ = ‖v‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv fin1QubitEquiv _ _ (fun _ => rfl)
        have hmv_norm :
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
                fin1QubitEquiv.symm fin1QubitEquiv.symm) v‖ =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1) v1‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          symm
          refine Fintype.sum_equiv fin1QubitEquiv _ _ fun z => ?_
          congr 2
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, v1,
            Equiv.symm_apply_apply]
          exact Fintype.sum_equiv fin1QubitEquiv _ _ (fun w' => by simp)
        change ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
              fin1QubitEquiv.symm fin1QubitEquiv.symm) v‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1)‖ * ‖v‖
        rw [hmv_norm, ← hv_norm]
        exact ContinuousLinearMap.le_opNorm _ v1
      calc ‖evalCliffordTWord wC *
              liftSingleQubitGate p₀ ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
                fin1QubitEquiv.symm fin1QubitEquiv.symm) *
              (evalCliffordTWord wC)ᴴ‖
          ≤ ‖evalCliffordTWord wC *
              liftSingleQubitGate p₀ ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
                fin1QubitEquiv.symm fin1QubitEquiv.symm)‖ * ‖(evalCliffordTWord wC)ᴴ‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖evalCliffordTWord wC‖ *
              ‖liftSingleQubitGate p₀ ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
                fin1QubitEquiv.symm fin1QubitEquiv.symm)‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) hUCd_norm (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖(Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
              fin1QubitEquiv.symm fin1QubitEquiv.symm‖) * 1 := by
            have h1 := liftSingleQubitGate_opNorm_le p₀
              ((Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1).submatrix
                fin1QubitEquiv.symm fin1QubitEquiv.symm)
            exact mul_le_mul_of_nonneg_right (mul_le_mul hUC_norm h1 (norm_nonneg _) zero_le_one) zero_le_one
        _ ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w1 - U1‖ := by linarith
        _ ≤ (2 : ℝ) ^ (-(p : ℝ)) := herr1

/-! ### Exact Pauli-Sum Conversion of `weakMeasH` and `hashedSlotHam` -/

/-- Canonical register-splitting equivalence `QubitVec (a + b) ≃ QubitVec a × QubitVec b`. -/
def splitQubitEquiv (a b : ℕ) : QubitVec (a + b) ≃ QubitVec a × QubitVec b where
  toFun := fun z => (fun i => z (Fin.castAdd b i), fun j => z (Fin.natAdd a j))
  invFun := fun p => Fin.append p.1 p.2
  left_inv := fun z => funext fun idx => by refine Fin.addCases ?_ ?_ idx <;> intro j <;> simp [Fin.append]
  right_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => by simp [Fin.append]) (funext fun j => by simp [Fin.append])

/-- Concatenation of two Pauli strings `P₁ : PauliString a` and `P₂ : PauliString b`. -/
def pauliAppend {a b : ℕ} (P₁ : PauliString a) (P₂ : PauliString b) : PauliString (a + b) :=
  Fin.append P₁ P₂

lemma pauliMat_pauliAppend {a b : ℕ} (P₁ : PauliString a) (P₂ : PauliString b) :
    pauliMat (pauliAppend P₁ P₂) =
      (pauliMat P₁ ⊗ₖ pauliMat P₂).submatrix (splitQubitEquiv a b) (splitQubitEquiv a b) := by
  ext x y
  simp only [pauliMat_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitQubitEquiv,
    Equiv.coe_fn_mk, pauliAppend]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append]
  · refine Finset.prod_congr rfl fun j _ => by simp [Fin.append]

private lemma probeZ_eq_pauliMat_singleZ (M : ℕ) (i : Fin M) :
    probeZ M i = pauliMat (singleZ i) := by
  ext x y
  rw [probeZ_apply, pauliMat_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, pauli1Mat (singleZ i j) (x j) (x j) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [singleZ, Finset.ne_of_mem_erase hj, pauli1Mat]
    rw [hrest, mul_one]
    simp only [singleZ, ↓reduceIte, pauli1Mat]
    generalize hxi : x i = b
    fin_cases b <;> simp [Qubit.Z, qubitSign]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin M, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    by_cases hji : j = i
    · subst hji; simp only [singleZ, ↓reduceIte, pauli1Mat]
      generalize hxj : x j = a at hj ⊢
      generalize hyj : y j = b at hj ⊢
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.Z]
    · simp [singleZ, hji, pauli1Mat, hj]

/-- **Exact Pauli-sum conversion of ordinary single-copy weak-measurement pulse `weakMeasH`**
    (`app_pauli_gates.tex:55–71`):
    reindexed on `QubitVec (M + n)`, `weakMeasH F (fun i => singleTestOp (P i)) u` equals a sum of
    `s_F + M` Pauli words with total absolute coefficient `(∑ r, |c_F r|) + |u| * M / 2`. -/
theorem ordinaryPauliPulse_eq_pauliSum {n M s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P : Fin M → PauliString n) (u : ℝ) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, c_F r • pauliHerm (Q_F r)
    let W : Fin (s_F + M) → PauliString (M + n) :=
      Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r)) (fun i => pauliAppend (singleZ i) (P i))
    let coeff : Fin (s_F + M) → ℝ := Fin.append c_F (fun _ => u / 2)
    (weakMeasH F (fun i => singleTestOp (P i)) u).mat.submatrix (splitQubitEquiv M n) (splitQubitEquiv M n) =
      (∑ j : Fin (s_F + M), coeff j • pauliHerm (W j)).mat ∧
    ∑ j : Fin (s_F + M), |coeff j| = (∑ r : Fin s_F, |c_F r|) + |u| * (M : ℝ) / 2 := by
  intro F W coeff
  constructor
  · have hRHS : (∑ j : Fin (s_F + M), coeff j • pauliHerm (W j)).mat =
        (∑ r : Fin s_F, (c_F r : ℂ) • pauliMat (pauliAppend (fun _ : Fin M => .I) (Q_F r))) +
        (∑ i : Fin M, ((u / 2 : ℝ) : ℂ) • pauliMat (pauliAppend (singleZ i) (P i))) := by
      rw [HermitianMat.mat_finset_sum, Fin.sum_univ_add]
      simp only [W, coeff, Fin.append_left, Fin.append_right, HermitianMat.mat_smul, pauliHerm_mat,
        real_smul_eq_complex_smul]
    have hF : F.mat = ∑ r : Fin s_F, (c_F r : ℂ) • pauliMat (Q_F r) := by
      dsimp only [F]
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, pauliHerm_mat,
        real_smul_eq_complex_smul]
    rw [weakMeasH_eq_sum, hRHS, hF, ← kron_sum_right]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have ha := congrFun (congrFun (pauliMat_pauliAppend (fun _ : Fin M => Pauli1.I) (Q_F r)) x) y
      simp only [pauliMat_one_str, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at ha
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ha]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [probeZ_eq_pauliMat_singleZ, singleTestOp_mat]
      have ha := congrFun (congrFun (pauliMat_pauliAppend (singleZ i) (P i)) x) y
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at ha
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ha]; push_cast; ring
  · simp only [Fin.sum_univ_add, coeff, Fin.append_left, Fin.append_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring

/-- **Exact Pauli-sum conversion of CountSketch hashed pulse `hashedSlotHam`**
    (`app_pauli_gates.tex:55–71`):
    reindexed on `QubitVec (4 * k + n)`, `hashedSlotHam F (fun i => singleTestOp (P i)) lam b g`
    equals a sum of `s_F + M` Pauli words with total absolute coefficient
    `(∑ r, |c_F r|) + |lam| * M / 2`. -/
theorem hashedPauliPulse_eq_pauliSum {n M k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P : Fin M → PauliString n) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, c_F r • pauliHerm (Q_F r)
    let W : Fin (s_F + M) → PauliString (4 * k + n) :=
      Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r)) (fun i => pauliAppend (singleZ (b i)) (P i))
    let coeff : Fin (s_F + M) → ℝ := Fin.append c_F (fun i => lam * qubitSign (g i) / 2)
    (hashedSlotHam F (fun i => singleTestOp (P i)) lam b g).mat.submatrix
        (splitQubitEquiv (4 * k) n) (splitQubitEquiv (4 * k) n) =
      (∑ j : Fin (s_F + M), coeff j • pauliHerm (W j)).mat ∧
    ∑ j : Fin (s_F + M), |coeff j| = (∑ r : Fin s_F, |c_F r|) + |lam| * (M : ℝ) / 2 := by
  intro F W coeff
  constructor
  · have hRHS : (∑ j : Fin (s_F + M), coeff j • pauliHerm (W j)).mat =
        (∑ r : Fin s_F, (c_F r : ℂ) • pauliMat (pauliAppend (fun _ : Fin (4 * k) => .I) (Q_F r))) +
        (∑ i : Fin M, ((lam * qubitSign (g i) / 2 : ℝ) : ℂ) • pauliMat (pauliAppend (singleZ (b i)) (P i))) := by
      rw [HermitianMat.mat_finset_sum, Fin.sum_univ_add]
      simp only [W, coeff, Fin.append_left, Fin.append_right, HermitianMat.mat_smul, pauliHerm_mat,
        real_smul_eq_complex_smul]
    have hF : F.mat = ∑ r : Fin s_F, (c_F r : ℂ) • pauliMat (Q_F r) := by
      dsimp only [F]
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, pauliHerm_mat,
        real_smul_eq_complex_smul]
    rw [hashedSlotHam_eq_sum, hRHS, hF, ← kron_sum_right]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have ha := congrFun (congrFun (pauliMat_pauliAppend (fun _ : Fin (4 * k) => Pauli1.I) (Q_F r)) x) y
      simp only [pauliMat_one_str, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at ha
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ha]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [probeZ_eq_pauliMat_singleZ, singleTestOp_mat]
      have ha := congrFun (congrFun (pauliMat_pauliAppend (singleZ (b i)) (P i)) x) y
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at ha
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ha]; push_cast; ring
  · simp only [Fin.sum_univ_add, coeff, Fin.append_left, Fin.append_right]
    have hsign : ∀ i : Fin M, |lam * qubitSign (g i) / 2| = |lam| / 2 := fun i => by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |qubitSign (g i)| = 1 := by
        generalize hgi : g i = b
        fin_cases b <;> simp [qubitSign]
      rw [this, mul_one]
    simp_rw [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ### Master Pauli-Pulse Clifford+T Compiler (`app_pauli_gates.tex:55–71`) -/

/-- Helper: repeat a Clifford+T gate word `R` times (`evalCliffordTWord (repeatWord R w) = (evalCliffordTWord w)^R`). -/
def repeatCliffordTWord {q : ℕ} : ℕ → List (CliffordTGate q) → List (CliffordTGate q)
  | 0, _ => []
  | R + 1, w => w ++ repeatCliffordTWord R w

lemma repeatCliffordTWord_length {q : ℕ} (R : ℕ) (w : List (CliffordTGate q)) :
    (repeatCliffordTWord R w).length = R * w.length := by
  induction R with
  | zero => simp [repeatCliffordTWord]
  | succ R ih => simp [repeatCliffordTWord, ih, Nat.succ_mul, add_comm]

lemma evalCliffordTWord_repeat {q : ℕ} (R : ℕ) (w : List (CliffordTGate q)) :
    evalCliffordTWord (repeatCliffordTWord R w) = (evalCliffordTWord w) ^ R := by
  induction R with
  | zero => simp [repeatCliffordTWord, evalCliffordTWord]
  | succ R ih => rw [repeatCliffordTWord, evalCliffordTWord_append, ih, pow_succ']

/-- Helper: finite ordered product of unitary approximations up to global phase accumulates errors additively. -/
private lemma matFinProd_cliffordT_approx {q : ℕ} :
    ∀ (s : ℕ) (U : Fin s → Matrix (QubitVec q) (QubitVec q) ℂ)
      (w : Fin s → List (CliffordTGate q)) (φ : Fin s → ℝ) (ε : ℝ),
      (∀ j, U j ∈ Matrix.unitaryGroup (QubitVec q) ℂ) →
      (∀ j, ‖Complex.exp (Complex.I * (φ j : ℂ)) • evalCliffordTWord (w j) - U j‖ ≤ ε) →
      ∃ (w_tot : List (CliffordTGate q)) (φ_tot : ℝ),
        w_tot.length = ∑ j : Fin s, (w j).length ∧
        ‖Complex.exp (Complex.I * (φ_tot : ℂ)) • evalCliffordTWord w_tot - BlockEncoding.matFinProd s U‖ ≤
          (s : ℝ) * ε
  | 0, _, _, _, _, _, _ => ⟨[], 0, by simp, by simp [evalCliffordTWord, BlockEncoding.matFinProd]⟩
  | s + 1, U, w, φ, ε, hU, herr => by
      obtain ⟨w_rest, φ_rest, hlen_r, herr_r⟩ := matFinProd_cliffordT_approx s
        (fun j => U j.castSucc) (fun j => w j.castSucc) (fun j => φ j.castSucc) ε
        (fun j => hU j.castSucc) (fun j => herr j.castSucc)
      refine ⟨w (Fin.last s) ++ w_rest, φ (Fin.last s) + φ_rest, ?_, ?_⟩
      · rw [List.length_append, hlen_r, Fin.sum_univ_castSucc, add_comm]
      · rw [evalCliffordTWord_append]
        dsimp only [BlockEncoding.matFinProd]
        have hphase : Complex.exp (Complex.I * ((φ (Fin.last s) + φ_rest : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ (Fin.last s) : ℂ)) * Complex.exp (Complex.I * (φ_rest : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hsplit :
            Complex.exp (Complex.I * ((φ (Fin.last s) + φ_rest : ℝ) : ℂ)) •
              (evalCliffordTWord (w (Fin.last s)) * evalCliffordTWord w_rest) -
            U (Fin.last s) * BlockEncoding.matFinProd s (fun j => U j.castSucc) =
            (Complex.exp (Complex.I * (φ (Fin.last s) : ℂ)) • evalCliffordTWord (w (Fin.last s)) - U (Fin.last s)) *
              (Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest) +
            U (Fin.last s) *
              (Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest -
                BlockEncoding.matFinProd s (fun j => U j.castSucc)) := by
          rw [hphase, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
        rw [hsplit]
        have hnorm1 : ‖Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest‖ ≤ 1 := by
          rw [norm_smul]
          have hre : (Complex.I * (φ_rest : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
          exact unitary_l2_opNorm_le_one (evalCliffordTWord_mem_unitary w_rest)
        have hnorm2 : ‖U (Fin.last s)‖ ≤ 1 := unitary_l2_opNorm_le_one (hU (Fin.last s))
        calc ‖_ + _‖
            ≤ ‖(Complex.exp (Complex.I * (φ (Fin.last s) : ℂ)) • evalCliffordTWord (w (Fin.last s)) - U (Fin.last s)) *
                (Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest)‖ +
              ‖U (Fin.last s) *
                (Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest -
                  BlockEncoding.matFinProd s (fun j => U j.castSucc))‖ :=
              norm_add_le _ _
          _ ≤ ‖Complex.exp (Complex.I * (φ (Fin.last s) : ℂ)) • evalCliffordTWord (w (Fin.last s)) - U (Fin.last s)‖ *
                ‖Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest‖ +
              ‖U (Fin.last s)‖ *
                ‖Complex.exp (Complex.I * (φ_rest : ℂ)) • evalCliffordTWord w_rest -
                  BlockEncoding.matFinProd s (fun j => U j.castSucc)‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ ≤ ε * 1 + 1 * ((s : ℝ) * ε) :=
              add_le_add (mul_le_mul (herr (Fin.last s)) hnorm1 (norm_nonneg _) (le_trans (norm_nonneg _) (herr (Fin.last s))))
                (mul_le_mul hnorm2 herr_r (norm_nonneg _) zero_le_one)
          _ = ((s + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- **Master Pauli-Pulse Clifford+T Compiler (`app_pauli_gates.tex:55–71`):**
    For any `q`-qubit Pauli-sum Hamiltonian `H = ∑_{j : Fin s'} c_j P_j` (`s' ≥ 1`) with total
    absolute coefficient `D = ∑_j |c_j|`, target pulse error budget `α > 0`, and `SolovayKitaevSpec`
    `sk`, choose:
    - `R = max 1 ⌈max D (D^2 / α)⌉` first-order Trotter slices,
    - `p = max 1 ⌈log₂(2 R s' / α)⌉` synthesis bit precision.
    Then there exists a genuine Clifford+T gate word `w_pulse : List (CliffordTGate q)` using
    **0 extra ancillas** and a global phase `φ : ℝ` such that:
    1. Spectral error up to global phase is at most `α`:
       `‖e^{i φ} evalCliffordTWord w_pulse - unitaryEvol H 1‖ ≤ α`.
    2. Gate count is `w_pulse.length ≤ R * s' * (8 * q + sk.gateCount 1 p)` (explicitly `poly(q, s', D, 1/α)`),
       and synthesis deterministic bit operations are `R * s' * sk.bitOps 1 p ≤ poly(s', D, 1/α)`.
    3. On EVERY mixed state `ρ : MState (QubitVec q)` and EVERY `POVM Y (QubitVec q)`,
       the compiled measurement distribution is within total variation `≤ α` of the ideal pulse! -/
theorem compile_pauli_pulse_cliffordT (sk : SolovayKitaevSpec) {q s' : ℕ} (hs' : 1 ≤ s')
    (P : Fin s' → PauliString q) (c : Fin s' → ℝ) {α : ℝ} (hα : 0 < α) :
    let H : HermitianMat (QubitVec q) ℂ := ∑ j : Fin s', c j • pauliHerm (P j)
    let D : ℝ := ∑ j : Fin s', |c j|
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α)))
    ∃ (w_pulse : List (CliffordTGate q)) (φ : ℝ),
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_pulse - unitaryEvol H 1‖ ≤ α ∧
      w_pulse.length ≤ R * s' * (8 * q + sk.gateCount 1 p) ∧
      (w_pulse.length : ℝ) ≤ (R : ℝ) * (s' : ℝ) *
        (8 * (q : ℝ) + sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
      ((R * s' * sk.bitOps 1 p : ℕ) : ℝ) ≤ (R : ℝ) * (s' : ℝ) *
        (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (QubitVec q)) (ρ : MState (QubitVec q)),
        tvDist (M.measure (mstateConj (evalCliffordTWord w_pulse) (evalCliffordTWord_mem_unitary w_pulse) ρ))
               (M.measure (mstateConj (unitaryEvol H 1) (unitaryEvol_unitary H 1) ρ)) ≤ α := by
  intro H D R p
  have hR1 : 1 ≤ R := le_max_left _ _
  have hp1 : 1 ≤ p := le_max_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr (by omega)
  -- (1) First-order Trotter error `D^2 / (2 R) ≤ α / 2`
  have hD2_le : D ^ 2 / (2 * (R : ℝ)) ≤ α / 2 := by
    have hR_ge : D ^ 2 / α ≤ (R : ℝ) := by
      have h1 : D ^ 2 / α ≤ max D (D ^ 2 / α) := le_max_right _ _
      have h2 : max D (D ^ 2 / α) ≤ (Nat.ceil (max D (D ^ 2 / α)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max D (D ^ 2 / α)) : ℝ) ≤ (R : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (max D (D ^ 2 / α))))
      linarith
    have hmul : D ^ 2 ≤ (R : ℝ) * α := (div_le_iff₀ hα).mp hR_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htrot := (first_order_trotter_pauli_bound hR1 P c).trans hD2_le
  -- (2) Synthesis error per factor: `2^(-p) ≤ α / (2 R s')`
  have h2p_le : (2 : ℝ) ^ (-(p : ℝ)) ≤ α / (2 * (R : ℝ) * (s' : ℝ)) := by
    have hp_ge : Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α) ≤ (p : ℝ) := by
      have h1 : Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α) ≤
          (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α)) : ℝ) ≤ (p : ℝ) := by
        dsimp only [p]
        exact_mod_cast le_max_right 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s' : ℝ) / α)))
      linarith
    have hpow : 2 * (R : ℝ) * (s' : ℝ) / α ≤ (2 : ℝ) ^ (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two hp_ge
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := (div_le_iff₀ hα).mp hpow
    linarith
  -- Synthesize each per-slice Pauli rotation `unitaryEvol ((c j / R) • pauliHerm (P j)) 1`
  have hsynth : ∀ j : Fin s',
      ∃ (w : List (CliffordTGate q)) (φ : ℝ),
        w.length ≤ 8 * q + sk.gateCount 1 p ∧
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
          unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ))‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
    intro j
    have heq : unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)) =
        unitaryEvol ((c j / (R : ℝ)) • pauliHerm (P j)) 1 := by
      unfold unitaryEvol; congr 1
      ext a b
      simp only [Matrix.smul_apply, HermitianMat.mat_smul, pauliHerm_mat, Complex.real_smul,
        Complex.ofReal_one, Complex.ofReal_div, mul_one, smul_eq_mul]
      ring
    rw [heq]
    exact pauli_rotation_cliffordT_synth sk (P j) (c j / (R : ℝ)) hp1
  choose w_fac φ_fac hlen_fac herr_fac using hsynth
  -- Assemble single-slice word `w_slice` and repeat `R` times
  obtain ⟨w_slice, φ_slice, hlen_slice, herr_slice⟩ := matFinProd_cliffordT_approx s'
    (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ))) w_fac φ_fac ((2 : ℝ) ^ (-(p : ℝ)))
    (fun j => unitaryEvol_unitary _ _) herr_fac
  let w_pulse : List (CliffordTGate q) := repeatCliffordTWord R w_slice
  let φ_pulse : ℝ := (R : ℝ) * φ_slice
  have hslice_err_le :
      ‖(Complex.exp (Complex.I * (φ_slice : ℂ)) • evalCliffordTWord w_slice) ^ R -
        (BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))) ^ R‖ ≤ α / 2 := by
    have hU_sl : Complex.exp (Complex.I * (φ_slice : ℂ)) • evalCliffordTWord w_slice ∈
        Matrix.unitaryGroup (QubitVec q) ℂ := by
      have hw_u : (evalCliffordTWord w_slice)ᴴ * evalCliffordTWord w_slice = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w_slice)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw_u]
      have h1 : star (Complex.exp (Complex.I * (φ_slice : ℂ))) * Complex.exp (Complex.I * (φ_slice : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf; simp
      rw [h1, one_smul]
    have hV_sl : BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ))) ∈
        Matrix.unitaryGroup (QubitVec q) ℂ :=
      BlockEncoding.matFinProd_unitary _ (fun j => unitaryEvol_unitary _ _)
    calc ‖_ ^ R - _ ^ R‖
        ≤ (R : ℝ) * ‖Complex.exp (Complex.I * (φ_slice : ℂ)) • evalCliffordTWord w_slice -
            BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))‖ :=
          unitary_pow_sub_norm_le hU_sl hV_sl R
      _ ≤ (R : ℝ) * ((s' : ℝ) * (2 : ℝ) ^ (-(p : ℝ))) := mul_le_mul_of_nonneg_left herr_slice hR_pos.le
      _ ≤ (R : ℝ) * ((s' : ℝ) * (α / (2 * (R : ℝ) * (s' : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2p_le hs'_pos.le) hR_pos.le
      _ = α / 2 := by field_simp [hR_pos.ne', hs'_pos.ne']
  have hpow_phase : (Complex.exp (Complex.I * (φ_slice : ℂ)) • evalCliffordTWord w_slice) ^ R =
      Complex.exp (Complex.I * (φ_pulse : ℂ)) • evalCliffordTWord w_pulse := by
    rw [smul_pow, ← Complex.exp_nat_mul, evalCliffordTWord_repeat]
    congr 2; dsimp only [φ_pulse]; push_cast; ring
  have hspec_err : ‖Complex.exp (Complex.I * (φ_pulse : ℂ)) • evalCliffordTWord w_pulse - unitaryEvol H 1‖ ≤ α := by
    have hrew : Complex.exp (Complex.I * (φ_pulse : ℂ)) • evalCliffordTWord w_pulse - unitaryEvol H 1 =
        (Complex.exp (Complex.I * (φ_pulse : ℂ)) • evalCliffordTWord w_pulse -
          (BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))) ^ R) +
        ((BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))) ^ R - unitaryEvol H 1) := by
      abel
    rw [hrew]
    calc ‖_ + _‖
        ≤ ‖Complex.exp (Complex.I * (φ_pulse : ℂ)) • evalCliffordTWord w_pulse -
            (BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))) ^ R‖ +
          ‖(BlockEncoding.matFinProd s' (fun j => unitaryEvol (c j • pauliHerm (P j)) (1 / (R : ℝ)))) ^ R - unitaryEvol H 1‖ :=
          norm_add_le _ _
      _ ≤ α / 2 + α / 2 := by
          rw [← hpow_phase, norm_sub_rev (BlockEncoding.matFinProd _ _ ^ R)]
          exact add_le_add hslice_err_le htrot
      _ = α := by ring
  have hw_len : w_pulse.length ≤ R * s' * (8 * q + sk.gateCount 1 p) := by
    dsimp only [w_pulse]
    rw [repeatCliffordTWord_length, hlen_slice, mul_assoc]
    refine Nat.mul_le_mul_left R ?_
    calc ∑ j : Fin s', (w_fac j).length
        ≤ ∑ _j : Fin s', (8 * q + sk.gateCount 1 p) := Finset.sum_le_sum fun j _ => hlen_fac j
      _ = s' * (8 * q + sk.gateCount 1 p) := by simp
  have hgc_poly : (sk.gateCount 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg := by
    simpa using sk.gateCount_poly 1 p hp1
  have hbo_poly : (sk.bitOps 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg := by
    simpa using sk.bitOps_poly 1 p hp1
  refine ⟨w_pulse, φ_pulse, hspec_err, hw_len, ?_, ?_, ?_⟩
  · calc (w_pulse.length : ℝ)
        ≤ ((R * s' * (8 * q + sk.gateCount 1 p) : ℕ) : ℝ) := by exact_mod_cast hw_len
      _ = (R : ℝ) * (s' : ℝ) * (8 * (q : ℝ) + (sk.gateCount 1 p : ℝ)) := by push_cast; ring
      _ ≤ (R : ℝ) * (s' : ℝ) * (8 * (q : ℝ) + sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc ((R * s' * sk.bitOps 1 p : ℕ) : ℝ)
        = (R : ℝ) * (s' : ℝ) * (sk.bitOps 1 p : ℝ) := by push_cast; ring
      _ ≤ (R : ℝ) * (s' : ℝ) * (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left hbo_poly (by positivity)
  · intro Y _ M ρ
    exact (povm_tvDist_le_opNorm_up_to_phase M (evalCliffordTWord_mem_unitary w_pulse)
      (unitaryEvol_unitary H 1) φ_pulse ρ).trans hspec_err

/-! ### Rational Field Bounds, `psi`-Coin & Stopping Rounding, Live Qubit Budget (`≤ 2 n`), and Compiled Run -/

/-- **Rescaled replay field bound (`app_pauli_gates.tex:46–50`):**
    Even on pilot failure, the pass guard `|p_i / z_i| ≤ 2` bounds every rescaled readout
    `|y_{k, i}| ≤ 2 √L / u_k`, so the total Pauli-sum coefficient accumulated over `K` steps is
    bounded by `∑_k (2 √L / u_k) * m`. -/
lemma pauli_field_poly_bound {K m : ℕ} {L : ℝ} (_hL : 0 ≤ L)
    (u : Fin K → ℝ) (_hu : ∀ k, 0 < u k)
    (p z h_hat : Fin K → Fin m → ℝ)
    (hguard : ∀ k i, |p k i / z k i| ≤ 2)
    (hhat_le : ∀ k i, |h_hat k i| ≤ Real.sqrt L / u k) :
    ∀ k i, |(p k i / z k i) * h_hat k i| ≤ 2 * Real.sqrt L / u k ∧
      ∑ k : Fin K, ∑ i : Fin m, |(p k i / z k i) * h_hat k i| ≤
        (m : ℝ) * ∑ k : Fin K, 2 * Real.sqrt L / u k := by
  have hpt : ∀ k i, |(p k i / z k i) * h_hat k i| ≤ 2 * Real.sqrt L / u k := by
    intro k i
    rw [abs_mul]
    calc |p k i / z k i| * |h_hat k i|
        ≤ 2 * (Real.sqrt L / u k) := mul_le_mul (hguard k i) (hhat_le k i) (abs_nonneg _) (by norm_num)
      _ = 2 * Real.sqrt L / u k := by ring
  intro k i
  refine ⟨hpt k i, ?_⟩
  calc ∑ k' : Fin K, ∑ i' : Fin m, |(p k' i' / z k' i') * h_hat k' i'|
      ≤ ∑ k' : Fin K, ∑ _i' : Fin m, (2 * Real.sqrt L / u k') :=
        Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun i' _ => hpt k' i'
    _ = ∑ k' : Fin K, (m : ℝ) * (2 * Real.sqrt L / u k') := by simp
    _ = (m : ℝ) * ∑ k' : Fin K, 2 * Real.sqrt L / u k' := (Finset.mul_sum _ _ _).symm

/-- **`psi`-coin rational precision & `p`-bit cumulative rounding (`app_pauli_gates.tex:51–53`):**
    By `psi_recurrence_bounds k`, every `psi`-coin probability `(1 + (2/3) ψ_k(j)) / 2` lies in
    `[0, 1]` with rational denominator dividing `6 * k!`; rounding its binary outcome distribution
    to `p` bits via `roundCumProbDist` costs at most `2 * 2^(-p)` in total variation. -/
theorem psi_coin_rounding_poly (k j p : ℕ) :
    (psiCoinProbRat k j).den ∣ 6 * Nat.factorial k ∧
    let q : ℝ := (psiCoinProbRat k j : ℝ)
    ∃ (coinDist : ProbDistribution (Fin 2)),
      (coinDist 0 : ℝ) = q ∧
      tvDist (roundCumProbDist coinDist p) coinDist ≤ 2 * (2 : ℝ) ^ (-(p : ℝ)) := by
  have hpsi := (psi_recurrence_bounds k).2.2.2.2.2 j
  refine ⟨hpsi.2.2, ?_⟩
  intro q
  have hq0 : 0 ≤ q := by dsimp only [q]; exact_mod_cast hpsi.1
  have hq1 : q ≤ 1 := by dsimp only [q]; exact_mod_cast hpsi.2.1
  let coinDist : ProbDistribution (Fin 2) :=
    ProbDistribution.mk' ![q, 1 - q]
      (fun a => by fin_cases a <;> simp [hq0, hq1])
      (by simp [Fin.sum_univ_two])
  refine ⟨coinDist, rfl, ?_⟩
  simpa using roundCumProbDist_tvDist_le coinDist p

/-- **Stopping-time rounding TV bound for any Pauli-sum Hamiltonian (`app_pauli_gates.tex:11–12, 65–66`):**
    Rounding a stopping fraction `t` to `t_hat` within `2^(-p)` under `H = ∑_j c_j P_j` changes
    every POVM outcome distribution on every mixed state by at most `(∑_j |c_j|) * 2^(-p)`. -/
theorem pauli_stopping_rounding_tv {q s' : ℕ} {Y : Type} [Fintype Y]
    (P : Fin s' → PauliString q) (c : Fin s' → ℝ)
    {t t_hat : ℝ} {p : ℕ} (hround : |t_hat - t| ≤ (2 : ℝ) ^ (-(p : ℝ)))
    (M : POVM Y (QubitVec q)) (ρ : MState (QubitVec q)) :
    let H : HermitianMat (QubitVec q) ℂ := ∑ j : Fin s', c j • pauliHerm (P j)
    tvDist (M.measure (mstateConj (unitaryEvol H t_hat) (unitaryEvol_unitary H t_hat) ρ))
           (M.measure (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ)) ≤
      (∑ j : Fin s', |c j|) * (2 : ℝ) ^ (-(p : ℝ)) := by
  intro H
  have hnorm : ‖H.mat‖ ≤ ∑ j : Fin s', |c j| := by
    dsimp only [H]
    rw [HermitianMat.mat_finset_sum]
    calc ‖∑ j : Fin s', (c j • pauliHerm (P j)).mat‖
        ≤ ∑ j : Fin s', ‖(c j • pauliHerm (P j)).mat‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin s', |c j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs]
          have hp : ‖(pauliHerm (P j)).mat‖ ≤ 1 := unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
          calc |c j| * ‖(pauliHerm (P j)).mat‖ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
            _ = |c j| := mul_one _
  exact (stopping_rounding_tvDist_le H hround M ρ).trans (mul_le_mul_of_nonneg_right hnorm (by positivity))

/-- **Numeric CountSketch bin-width parameter helper (`app_pauli_gates.tex:70–71`):**
    For every `n ≥ 4`, choosing `k = 2^e` as the largest power of two with `4 * k ≤ n` yields
    `1 ≤ k`, `(n : ℝ) / 8 < (k : ℝ)` (`4 k = Θ(n)`), `4 * k + n ≤ 2 * n`, and
    `max (4 * k + n) (n + n) = 2 * n`. -/
theorem pauli_countsketch_width_le_two_n {n : ℕ} (hn : 4 ≤ n) :
    ∃ (e k : ℕ),
      k = 2 ^ e ∧
      1 ≤ k ∧
      (n : ℝ) / 8 < (k : ℝ) ∧
      4 * k ≤ n ∧
      4 * k + n ≤ 2 * n ∧
      max (4 * k + n) (n + n) = 2 * n := by
  have hex : ∃ m : ℕ, n / 4 < 2 ^ m := ⟨n / 4, Nat.lt_two_pow_self⟩
  let m := Nat.find hex
  have hm_spec : n / 4 < 2 ^ m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec; omega
  let e := m - 1
  have he_le : 2 ^ e ≤ n / 4 := by
    have hmin : ¬ (n / 4 < 2 ^ e) := Nat.find_min hex (by omega)
    omega
  have hm_eq : m = e + 1 := by omega
  have h4k_le : 4 * (2 ^ e) ≤ n := by omega
  have hk_ge1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by norm_num)
  have hk_gt : (n : ℝ) / 8 < ((2 ^ e : ℕ) : ℝ) := by
    have hlt_nat : n < 8 * (2 ^ e) := by
      have h2m : 2 ^ m = 2 * 2 ^ e := by rw [hm_eq, pow_succ, mul_comm]
      omega
    have hlt_r : (n : ℝ) < 8 * ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    linarith
  exact ⟨e, 2 ^ e, rfl, hk_ge1, hk_gt, h4k_le, by omega, by omega⟩

/-- **Register-linked `≤ 2 n` live-qubit Clifford+T compilation of hashed CountSketch readout
    (`app_pauli_gates.tex:55–71, 76`):**
    For `n ≥ 4`, choosing `k = 2^e` via `pauli_countsketch_width_le_two_n`:
    1. Every single-copy CountSketch hashed pulse `hashedSlotHam F (fun i => singleTestOp (P i)) lam b g`
       on `QubitVec (4 * k) × QubitVec n` (equivalenced via `splitQubitEquiv (4 * k) n` to
       `QubitVec (4 * k + n)`) compiles with **0 extra ancillas** to an explicit Clifford+T word
       `w_pulse : List (CliffordTGate (4 * k + n))` acting on **`4 * k + n ≤ 2 * n` live qubits**,
       achieving spectral and POVM total-variation error `≤ α` with explicit `poly` gate count and
       classical bit-op bounds.
    2. Simultaneously, every two-copy Pauli test `pairTestOp (P i)` acts on `QubitVec n × QubitVec n`
       (equivalenced via `splitQubitEquiv n n` to `QubitVec (n + n)` of width `n + n = 2 * n`),
       so both stages stay within `max (4 * k + n) (n + n) = 2 * n` live qubits. -/
theorem pauli_compiled_readout_live_qubits_le_two_n (sk : SolovayKitaevSpec)
    {n M s_F : ℕ} (hn : 4 ≤ n) (hM : 1 ≤ M)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P : Fin M → PauliString n) (lam : ℝ) {α : ℝ} (hα : 0 < α) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, c_F r • pauliHerm (Q_F r)
    let D : ℝ := (∑ r : Fin s_F, |c_F r|) + |lam| * (M : ℝ) / 2
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((s_F + M : ℕ) : ℝ) / α)))
    ∃ (e k : ℕ),
      k = 2 ^ e ∧ 1 ≤ k ∧ (n : ℝ) / 8 < (k : ℝ) ∧
      4 * k + n ≤ 2 * n ∧ max (4 * k + n) (n + n) = 2 * n ∧
      ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
        let W : Fin (s_F + M) → PauliString (4 * k + n) :=
          Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r)) (fun i => pauliAppend (singleZ (b i)) (P i))
        let coeff : Fin (s_F + M) → ℝ := Fin.append c_F (fun i => lam * qubitSign (g i) / 2)
        let H_cs : HermitianMat (QubitVec (4 * k + n)) ℂ := ∑ j : Fin (s_F + M), coeff j • pauliHerm (W j)
        H_cs.mat = (hashedSlotHam F (fun i => singleTestOp (P i)) lam b g).mat.submatrix
            (splitQubitEquiv (4 * k) n) (splitQubitEquiv (4 * k) n) ∧
        ∃ (w_pulse : List (CliffordTGate (4 * k + n))) (φ : ℝ),
          ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_pulse - unitaryEvol H_cs 1‖ ≤ α ∧
          w_pulse.length ≤ R * (s_F + M) * (8 * (4 * k + n) + sk.gateCount 1 p) ∧
          ((R * (s_F + M) * sk.bitOps 1 p : ℕ) : ℝ) ≤ (R : ℝ) * ((s_F + M : ℕ) : ℝ) *
            (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
          ∀ (Y : Type) [Fintype Y] (M_out : POVM Y (QubitVec (4 * k + n)))
            (ρ : MState (QubitVec (4 * k + n))),
            tvDist
              (M_out.measure (mstateConj (evalCliffordTWord w_pulse) (evalCliffordTWord_mem_unitary w_pulse) ρ))
              (M_out.measure (mstateConj (unitaryEvol H_cs 1) (unitaryEvol_unitary H_cs 1) ρ)) ≤ α := by
  intro F D R p
  obtain ⟨e, k, hk_eq, hk1, hk_gt, _, h4kn, hmax⟩ := pauli_countsketch_width_le_two_n hn
  refine ⟨e, k, hk_eq, hk1, hk_gt, h4kn, hmax, fun b g => ?_⟩
  intro W coeff H_cs
  have hhash := hashedPauliPulse_eq_pauliSum Q_F c_F P lam b g
  have hD_eq : ∑ j : Fin (s_F + M), |coeff j| = D := hhash.2
  have hcomp := compile_pauli_pulse_cliffordT sk (by omega : 1 ≤ s_F + M) W coeff hα
  rw [hD_eq] at hcomp
  obtain ⟨w_pulse, φ, hspec, hlen, _, hbo, htv⟩ := hcomp
  exact ⟨hhash.1.symm, w_pulse, φ, hspec, hlen, hbo, htv⟩

/-- **End-to-end Appendix G.2 compiled Pauli run & median amplification (`app_pauli_gates.tex:39–78`):**
    Given ANY ideal single-run `S`-step adaptive record law `pathLaw S K_ideal` whose list estimator
    fails with probability `≤ 4 * 2^(-8 J)` (`prop:pauli-run`, `app_pauli_gates.tex:73`), `J ≥ 1`
    with `2^(8 J) ≤ (2 M₀ + 2)^32` (`pairNoCapParams_rank_div`), `δ ∈ (0, 1/2)`, and
    compiled finite-precision step kernels `K_real` whose per-step error (Clifford+T pulse compilation
    `ε_vec` + `p`-bit cumulative rounding `D_out * 2^(-p)` + `p`-bit stopping rounding `H_norm * 2^(-p)`)
    sums over all `S` steps to at most `2^(-8 J)`:
    1. Full compiled record TV distance is `≤ 2^(-8 J)` (`adaptive_record_tv_telescope`).
    2. Compiled single-run list failure probability is `≤ 5 * 2^(-8 J) < 2^(-4 J)`.
    3. Taking `b = 2 * ((F_δ / J) / 2 + 1) + 1` independent compiled runs (`F_δ = 1 + ⌈log₂(1/δ)⌉`),
       the coordinatewise median estimator fails on the `M`-Pauli list with probability `< δ`!
    4. Copy factor obeys `b * J ≤ 3 * J + F_δ`, and the TV precision budget `2^(8 J) ≤ (2 M₀ + 2)^32`
       is inverse-polynomial in `M₀`. -/
theorem pauli_run_compiled_of_ideal {α : Type} [Fintype α] [DecidableEq α]
    {M M₀ J S p : ℕ} (hJ : 1 ≤ J)
    (hJ_poly : (2 : ℝ) ^ (8 * J) ≤ (2 * (M₀ : ℝ) + 2) ^ 32)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (K_real K_ideal : (k : Fin S) → (Fin k.val → α) → ProbDistribution α)
    (ε_vec H_norm : Fin S → ℝ) (D_out : Fin S → ℕ)
    (hstep : ∀ (k : Fin S) (h : Fin k.val → α),
      tvDist (K_real k h) (K_ideal k h) ≤
        ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)))
    (hbudget : ∑ k : Fin S, (ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) ≤
      (2 : ℝ) ^ (-(8 * (J : ℤ))))
    (est : (Fin S → α) → Fin M → ℝ) (truth : Fin M → ℝ)
    (hideal : probEvent (pathLaw S K_ideal) (fun rec => ∃ i : Fin M, ε < |est rec i - truth i|) ≤
      4 * (2 : ℝ) ^ (-(8 * (J : ℤ)))) :
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / J) / 2 + 1
    let b : ℕ := 2 * kMed + 1
    -- (1) Full compiled record TV bound
    tvDist (pathLaw S K_real) (pathLaw S K_ideal) ≤ (2 : ℝ) ^ (-(8 * (J : ℤ))) ∧
    -- (2) Compiled single-run failure `≤ 5 * 2^(-8 J) < 2^(-4 J)`
    probEvent (pathLaw S K_real) (fun rec => ∃ i : Fin M, ε < |est rec i - truth i|) ≤
      5 * (2 : ℝ) ^ (-(8 * (J : ℤ))) ∧
    -- (3) Amplified coordinatewise median failure `< δ`
    probEvent (probProdPi (fun _ : Fin b => pathLaw S K_real))
      (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => est (xs r) i) - truth i|) < δ ∧
    -- (4) Amplified copy multiplier `b * J ≤ 3 * J + F_δ` and inverse-poly TV budget
    (b : ℝ) * (J : ℝ) ≤ 3 * (J : ℝ) + (Fδ : ℝ) ∧
    (2 : ℝ) ^ (8 * J) ≤ (2 * (M₀ : ℝ) + 2) ^ 32 := by
  classical
  intro Fδ kMed b
  have htel := (adaptive_record_tv_telescope S p K_real K_ideal ε_vec H_norm D_out hstep
    (fun rec => rec)).1
  have htv : tvDist (pathLaw S K_real) (pathLaw S K_ideal) ≤ (2 : ℝ) ^ (-(8 * (J : ℤ))) :=
    htel.trans hbudget
  -- Event probability shifts by at most `tvDist`
  have hdiff : probEvent (pathLaw S K_real) (fun rec => ∃ i : Fin M, ε < |est rec i - truth i|) -
      probEvent (pathLaw S K_ideal) (fun rec => ∃ i : Fin M, ε < |est rec i - truth i|) ≤
      tvDist (pathLaw S K_real) (pathLaw S K_ideal) := by
    let E : (Fin S → α) → Prop := fun rec => ∃ i : Fin M, ε < |est rec i - truth i|
    have hsum0 : ∑ x : Fin S → α, (((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, (pathLaw S K_real).normalized, (pathLaw S K_ideal).normalized, sub_self]
    have hpt : ∀ x : Fin S → α,
        2 * (if E x then ((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ) else 0) ≤
          (((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ)) +
          |((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ)| := fun x => by
      by_cases hE : E x
      · simp only [hE, ↓reduceIte]; linarith [le_abs_self (((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ))]
      · simp only [hE, ↓reduceIte, mul_zero]; linarith [neg_abs_le (((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ))]
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S → α))) fun x _ => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum0, zero_add] at hsum_le
    have hdiff_eq : probEvent (pathLaw S K_real) E - probEvent (pathLaw S K_ideal) E =
        ∑ x : Fin S → α, (if E x then ((pathLaw S K_real) x : ℝ) - ((pathLaw S K_ideal) x : ℝ) else 0) := by
      unfold probEvent
      simp only [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    change probEvent (pathLaw S K_real) E - probEvent (pathLaw S K_ideal) E ≤ _
    rw [hdiff_eq]
    unfold tvDist
    linarith
  have hreal_fail : probEvent (pathLaw S K_real) (fun rec => ∃ i : Fin M, ε < |est rec i - truth i|) ≤
      5 * (2 : ℝ) ^ (-(8 * (J : ℤ))) := by
    linarith
  have hamp := pauli_median_amplification hJ hδ0 hδ1 (pathLaw S K_real) est truth hreal_fail
  exact ⟨htv, hreal_fail, hamp.2.2, hamp.2.1, hJ_poly⟩

end PauliGateCompilation

end WUP.PauliTomography

