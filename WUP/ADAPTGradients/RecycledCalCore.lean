import WUP.Foundations
import WUP.Foundations.CompiledProtocol
import WUP.Foundations.RAMBitModel
import WUP.Foundations.SolovayKitaev
import WUP.ADAPTGradients.ResidualAmp
import WUP.ADAPTGradients.Extensions
import WUP.ADAPTGradients.CompiledStage1
import WUP.ADAPTGradients.CompiledRuns

/-!
# 1-Qubit Recycled Semiclassical QPE, Allowed Oracle Circuits & Regression R5
(`WUP.ADAPTGradients.RecycledCalCore`)

Closes **Item 09** and **Regression Test R5** from the v26 coverage-repair specification:

1. **Allowed Black-Box Oracle Circuit Model (`GradOracleStep`, `GradOracleProg`):**
   - Explicitly models the exact oracle primitives permitted by Corollary L.1
     (`app_extensions.tex:78–84, 167–174`): uncontrolled `U`, `U†`, `U_H`, `U_H†`,
     flag-controlled `ctrl-U_H`, classically selected inverse suffix `V_s†`, and known
     oracle-independent unitaries (`H`, `Z`, `P(φ)`, controlled zero-test reflections
     `ctrl(R_0)` and `ctrl(R_P)`).
   - **ONE** program list derives **BOTH** exact unitary/state semantics AND exact oracle
     query counts (`oracleCalls`), gate counts (`gateOps`), and live-qubit width.
   - Explicitly constructs and verifies:
     - `prepWProg` (`[callU, callUH]`, exact `2` initial oracle calls preparing `|0⟩ ⊗ |w⟩`),
     - `ctrlReflUProg` (`2` calls), `ctrlReflPProg` (`0` calls), `ctrlReflPiProg` (`2` calls),
     - `ctrlReflWProg` (`4` calls), `ctrlGroverProg` (`6` calls = exact `ctrl-G`),
     - `stage2CopyPrepProg r s` (`6 * r + 3` calls including `U`, `ctrl-U_H`, `r` full
       `ctrl-G` rounds, AND `callInvSuffix s`!), followed by ancilla disposal
       (`partialTraceAncilla`), producing exact `ampSuffixState` on independent per-copy draws.

2. **1-Qubit Recycled Semiclassical QPE (`GN96`, `app_extensions.tex:205`):**
   - Uses **EXACTLY 1** recycled control/phase qubit sequentially measured and reset across
     `m_bits` rounds (`liveQubits = 1 + a_H + n ≤ 2 * (n + 1) + a_H`, NEVER `m_bits`
     simultaneous phase qubits!).
   - Pays `prepWProg` (`2` initial state-preparation calls) on **EVERY** executed repetition:
     `stage1OracleCalls = (2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1))`.
   - Proves **exact equality** of the ideal 1-qubit recycled joint calibration distribution
     with standard `m`-qubit QPE (`recycledIdealQpeCalDist_eq_qpeCalDist`), and proves
     the uniform Solovay–Kitaev 1-qubit phase-compilation TV bound
     `tvDist (recycledCompiledQpeCalDist ...) (qpeCalDist ...) ≤ (2 * k_med + 1) * m_bits * 2^(-p_qft)`.

3. **Unified `RecycledTwoStageProtocol` & Acceptance Checks (`R5`, Early Exit, Zero Residual,
   Highest Amplification, Nontrivial Suffixes, Schedule Agreement):**
   - Enforces `runStage1 = true ↔ 0 < stage1OracleCalls` and `runStage1 = true ↔ 0 < stage1LiveQubits`.
   - Uses the paper's full query metric `actualOracleCalls` (including Stage 1 initial prep,
     all reflections, Stage 2 prep, AND selected inverse suffix `V_s†`) in the joint event.
   - Proves **Regression R5** (`n = 1, a_H = 0, L = 1, A = 2` → old simultaneous width `15 > 4`,
     new recycled Stage 1 width `2 ≤ 4`, Stage 2 pair width `≤ 4`, joint peak width across BOTH
     stages `≤ 2 * (1 + 1) + 0 = 4`) plus early-exit, zero-residual, highest-amplification,
     and nontrivial-suffix acceptance theorems.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Allowed Black-Box Oracle Circuit Model (`GradOracleStep`, `GradOracleProg`) -/

section AllowedOracleModel

/-- Standard computational-basis all-zero ket `|0^k⟩` on `QubitVec k`. -/
def zeroQubitKet (k : ℕ) : Ket (QubitVec k) :=
  ⟨fun x => if x = 0 then 1 else 0, by
    rw [Finset.sum_eq_single (0 : QubitVec k)]
    · simp
    · intro x _ hx; simp [hx]
    · simp⟩

lemma zeroQubitKet_vec (k : ℕ) (x : QubitVec k) :
    (zeroQubitKet k).vec x = if x = 0 then 1 else 0 := rfl

/-- Standard all-zero basis vector `|0⟩ ⊗ |0^{a_H}, 0^n⟩` on `Qubit × (QubitVec a_H × QubitVec n)`. -/
def zeroRegKet (n a_H : ℕ) : Ket (Qubit × (QubitVec a_H × QubitVec n)) :=
  ⟨fun p => if p = (0, (0, 0)) then 1 else 0, by
    rw [Finset.sum_eq_single ((0 : Qubit), ((0 : QubitVec a_H), (0 : QubitVec n)))]
    · simp
    · intro p _ hp; simp [hp]
    · simp⟩

lemma zeroRegKet_vec (n a_H : ℕ) (p : Qubit × (QubitVec a_H × QubitVec n)) :
    (zeroRegKet n a_H).vec p = if p = (0, (0, 0)) then 1 else 0 := rfl

/-- Flag-controlled matrix `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ M` on `Qubit × α`. -/
def ctrlOnFlag {α : Type} [DecidableEq α] (M : Matrix α α ℂ) :
    Matrix (Qubit × α) (Qubit × α) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 1 then M p.2 q.2 else if p.2 = q.2 then 1 else 0
    else 0

lemma ctrlOnFlag_one {α : Type} [DecidableEq α] :
    ctrlOnFlag (1 : Matrix α α ℂ) = 1 := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [ctrlOnFlag, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b₁ = b₂
  · subst hb; by_cases h1 : b₁ = 1 <;> by_cases hx : x₁ = x₂ <;> simp [h1, hx]
  · simp [hb]

lemma ctrlOnFlag_mul {α : Type} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    ctrlOnFlag A * ctrlOnFlag B = ctrlOnFlag (A * B) := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ctrlOnFlag, Matrix.of_apply]
  rw [Finset.sum_eq_single b₁]
  · simp only [↓reduceIte]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte]
      by_cases h1 : b₁ = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
    · simp only [hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hb]
  · simp

lemma ctrlOnFlag_pow {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : ∀ k : ℕ, ctrlOnFlag A ^ k = ctrlOnFlag (A ^ k)
  | 0 => by simp [ctrlOnFlag_one]
  | k + 1 => by rw [pow_succ, pow_succ, ctrlOnFlag_pow A k, ctrlOnFlag_mul]

lemma ctrlOnFlag_conjTranspose {α : Type} [DecidableEq α] (A : Matrix α α ℂ) :
    (ctrlOnFlag A)ᴴ = ctrlOnFlag Aᴴ := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [ctrlOnFlag, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte]
    by_cases h1 : b₁ = 1
    · simp [h1]
    · by_cases hx : x₁ = x₂ <;> simp [h1, hx, eq_comm]
  · simp [hb, Ne.symm hb]

lemma ctrlOnFlag_mem_unitary {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A ∈ Matrix.unitaryGroup α ℂ) :
    ctrlOnFlag A ∈ Matrix.unitaryGroup (Qubit × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  rw [ctrlOnFlag_conjTranspose, ctrlOnFlag_mul, hA, ctrlOnFlag_one]

/-- Key uncontrolled conjugation identity:
    `(I_2 ⊗ A) * ctrlOnFlag R * (I_2 ⊗ Aᴴ) = ctrlOnFlag (A * R * Aᴴ)` when `A` is unitary. -/
lemma ctrlOnFlag_conj_uncontrolled {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A ∈ Matrix.unitaryGroup α ℂ) (R : Matrix α α ℂ) :
    ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ A) * ctrlOnFlag R *
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Aᴴ) =
      ctrlOnFlag (A * R * Aᴴ) := by
  have hAAh : A * Aᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hA
    rwa [Matrix.star_eq_conjTranspose] at h
  have hI_eq : ∀ (B : Matrix α α ℂ),
      (1 : Matrix Qubit Qubit ℂ) ⊗ₖ B =
        Matrix.of fun p q : Qubit × α => if p.1 = q.1 then B p.2 q.2 else 0 := fun B => by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hb : b₁ = b₂ <;> simp [hb]
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  rw [hI_eq A, hI_eq Aᴴ]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ctrlOnFlag]
  rw [Finset.sum_eq_single b₂]
  · simp only [↓reduceIte]
    have hinner : ∀ x : α,
        (∑ b : Qubit, ∑ y : α,
          (if b₁ = b then A x₁ y else 0) *
            (if b = b₂ then if b = 1 then R y x else if y = x then 1 else 0 else 0)) =
        if b₁ = b₂ then
          if b₁ = 1 then (A * R) x₁ x else A x₁ x
        else 0 := fun x => by
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte]
          by_cases h1 : b₁ = 1
          · simp [h1, Matrix.mul_apply]
          · simp only [h1, ↓reduceIte]
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hy; simp [hy]
            · simp
        · simp [hb]
      · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb]
      · simp
    simp_rw [hinner]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte]
      by_cases h1 : b₁ = 1
      · simp [h1, Matrix.mul_apply]
      · simp only [h1, ↓reduceIte]
        change (A * Aᴴ) x₁ x₂ = if x₁ = x₂ then 1 else 0
        rw [hAAh, Matrix.one_apply]
    · simp [hb]
  · intro b _ hb; refine Finset.sum_eq_zero fun x _ => by simp [hb]
  · simp

/-- Known reflection around `|0^{a_H}, 0^n⟩`: `R_0 = I - 2 |0^{a_H}, 0^n⟩⟨0^{a_H}, 0^n|`. -/
def reflAllZeroMat (a_H n : ℕ) :
    Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
  Matrix.diagonal fun p => if p = (0, 0) then (-1 : ℂ) else 1

lemma reflAllZeroMat_eq_sub_rankOne (a_H n : ℕ) :
    reflAllZeroMat a_H n =
      (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) -
        (2 : ℂ) • rankOneMat (cleanStateVec (a := QubitVec a_H) (zeroQubitKet n))
                             (cleanStateVec (a := QubitVec a_H) (zeroQubitKet n)) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [reflAllZeroMat, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, rankOneMat, Matrix.of_apply, cleanStateVec, zeroQubitKet_vec]
  by_cases ha1 : a₁ = 0 <;> by_cases hx1 : x₁ = 0 <;>
    by_cases ha2 : a₂ = 0 <;> by_cases hx2 : x₂ = 0 <;>
    simp [ha1, hx1, ha2, hx2, Prod.mk.injEq, eq_comm]; norm_num

lemma reflAllZeroMat_mem_unitary (a_H n : ℕ) :
    reflAllZeroMat a_H n ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, reflAllZeroMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hpq : p = q
  · subst hpq; split_ifs <;> simp
  · simp [hpq]

/-- Known reflection around the clean ancilla block `|0^{a_H}⟩⟨0^{a_H}| ⊗ I_n`: `R_P = I - 2 P`. -/
def reflCleanBlockMat (a_H n : ℕ) :
    Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
  Matrix.diagonal fun p => if p.1 = 0 then (-1 : ℂ) else 1

lemma reflCleanBlockMat_eq_sub_cleanBlockProj (a_H n : ℕ) :
    reflCleanBlockMat a_H n =
      (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) -
        (2 : ℂ) • cleanBlockProj (QubitVec a_H) (QubitVec n) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [reflCleanBlockMat, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, cleanBlockProj, Matrix.of_apply, Prod.mk.injEq]
  by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> by_cases hx : x₁ = x₂ <;>
    simp [ha1, ha2, hx, eq_comm]; norm_num

lemma reflCleanBlockMat_mem_unitary (a_H n : ℕ) :
    reflCleanBlockMat a_H n ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, reflCleanBlockMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hpq : p = q
  · subst hpq; split_ifs <;> simp
  · simp [hpq]

/-- Single-qubit phase gate `P(φ) = diag(1, exp(i φ))`. -/
def phase1Mat (φ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun b : Qubit => if b = 1 then Complex.exp ((φ : ℂ) * Complex.I) else 1

lemma phase1Mat_mem_unitary (φ : ℝ) : phase1Mat φ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phase1Mat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    split_ifs
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    · simp
  · simp [hab]

/-- Single-qubit `Z` matrix `diag(1, -1)`. -/
def pauliZ1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun b : Qubit => if b = 1 then (-1 : ℂ) else 1

lemma pauliZ1Mat_mem_unitary : pauliZ1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZ1Mat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hab : a = b
  · subst hab; split_ifs <;> simp
  · simp [hab]

lemma hadamard1Mat_mem_unitary : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  have h : liftSingleQubitGate (0 : Fin 1) hadamard1Mat = evalCliffordTGate (CliffordTGate.H (0 : Fin 1)) := rfl
  have hu : evalCliffordTGate (CliffordTGate.H (0 : Fin 1)) ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
    evalCliffordTGate_mem_unitary _
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu ⊢
  ext a b
  have heq := congrFun₂ hu (fun _ => a) (fun _ => b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ← h,
    liftSingleQubitGate] at heq ⊢
  have hsum : ∑ x : QubitVec 1,
      (if ∀ k : Fin 1, k ≠ 0 → a = x k then hadamard1Mat a (x 0) else 0) *
        star (if ∀ k : Fin 1, k ≠ 0 → b = x k then hadamard1Mat b (x 0) else 0) =
      ∑ c : Qubit, hadamard1Mat a c * star (hadamard1Mat b c) := by
    let e1 : Qubit ≃ QubitVec 1 :=
      { toFun := fun c _ => c
        invFun := fun v => v 0
        left_inv := fun _ => rfl
        right_inv := fun v => funext fun i => by fin_cases i; rfl }
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [e1]
  rw [hsum] at heq
  have hiff : ((fun _ : Fin 1 => a) = (fun _ : Fin 1 => b)) ↔ a = b :=
    ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
  simpa [hiff] using heq

/-- Lift any single-qubit unitary `G` onto the flag/control qubit of
    `Qubit × (QubitVec a_H × QubitVec n)`. -/
def liftFlagGate {n a_H : ℕ} (G : Matrix Qubit Qubit ℂ) :
    Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
  G ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)

lemma liftFlagGate_mem_unitary {n a_H : ℕ} {G : Matrix Qubit Qubit ℂ}
    (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) :
    liftFlagGate (n := n) (a_H := a_H) G ∈
      Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hG ⊢
  unfold liftFlagGate
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hG, Matrix.one_mul, Matrix.one_kronecker_one]

/-- **Allowed Black-Box Oracle Instruction Set (`GradOracleStep n a_H ι`)** on the
    `(1 + a_H + n)`-qubit register `Qubit × (QubitVec a_H × QubitVec n)`:
    matches `app_extensions.tex:78–84, 167–174` verbatim — ONLY uncontrolled `U`, `U†`,
    `U_H`, `U_H†`, flag-controlled `ctrl-U_H`, classically chosen inverse suffix `V_s†`,
    and known oracle-independent unitaries. NEVER controlled unknown `U`! -/
inductive GradOracleStep (n a_H : ℕ) (ι : Type) : Type
  /-- Known oracle-independent unitary (e.g. `H`, `Z`, `P(φ)`, `ctrl(R_0)`, `ctrl(R_P)`). -/
  | knownUnitary (gateCost : ℕ)
      (W : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ)
      (hW : W ∈ Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ)
  /-- Uncontrolled trial-state preparation oracle `I_2 ⊗ I_{a_H} ⊗ U` (`1` oracle call). -/
  | callU
  /-- Uncontrolled trial-state inverse oracle `I_2 ⊗ I_{a_H} ⊗ U†` (`1` oracle call). -/
  | callUAdj
  /-- Uncontrolled block-encoding oracle `I_2 ⊗ U_H` (`1` oracle call). -/
  | callUH
  /-- Uncontrolled block-encoding inverse oracle `I_2 ⊗ U_H†` (`1` oracle call). -/
  | callUHAdj
  /-- Flag-controlled block-encoding oracle `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U_H` (`1` oracle call). -/
  | callCtrlUH
  /-- Classically selected inverse suffix oracle `I_2 ⊗ I_{a_H} ⊗ V_s†` (`1` oracle call). -/
  | callInvSuffix (s : ι)

namespace GradOracleStep

/-- Whether a step invokes any black-box oracle (`U`, `U†`, `U_H`, `U_H†`, `ctrl-U_H`, `V_s†`). -/
def isOracleCall {n a_H : ℕ} {ι : Type} : GradOracleStep n a_H ι → Bool
  | .knownUnitary _ _ _ => false
  | .callU => true
  | .callUAdj => true
  | .callUH => true
  | .callUHAdj => true
  | .callCtrlUH => true
  | .callInvSuffix _ => true

/-- Elementary gate count outside oracle calls. -/
def gateOps {n a_H : ℕ} {ι : Type} : GradOracleStep n a_H ι → ℕ
  | .knownUnitary g _ _ => g
  | _ => 0

/-- Exact unitary semantics of a single `GradOracleStep`. -/
def toUnitary {n a_H : ℕ} {ι : Type} (step : GradOracleStep n a_H ι)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
  match step with
  | .knownUnitary _ W _ => W
  | .callU => (1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U)
  | .callUAdj => (1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ Uᴴ)
  | .callUH => (1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_H
  | .callUHAdj => (1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_Hᴴ
  | .callCtrlUH => ctrlOnFlag U_H
  | .callInvSuffix s =>
      (1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ (V_suf s)ᴴ)

private lemma kronecker_mem_unitary {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

private lemma adj_mem_unitary {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A ∈ Matrix.unitaryGroup α ℂ) :
    Aᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h := (Matrix.mem_unitaryGroup_iff').mp hA
  rwa [Matrix.star_eq_conjTranspose] at h

lemma toUnitary_mem {n a_H : ℕ} {ι : Type} (step : GradOracleStep n a_H ι)
    {U : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ}
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    {V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ}
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    step.toUnitary U U_H V_suf ∈
      Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ := by
  have h1Q : (1 : Matrix Qubit Qubit ℂ) ∈ Matrix.unitaryGroup Qubit ℂ :=
    Submonoid.one_mem _
  have h1a : (1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ∈
      Matrix.unitaryGroup (QubitVec a_H) ℂ := Submonoid.one_mem _
  cases step with
  | knownUnitary _ W hW => exact hW
  | callU => exact kronecker_mem_unitary h1Q (kronecker_mem_unitary h1a hU)
  | callUAdj => exact kronecker_mem_unitary h1Q (kronecker_mem_unitary h1a (adj_mem_unitary hU))
  | callUH => exact kronecker_mem_unitary h1Q hU_H
  | callUHAdj => exact kronecker_mem_unitary h1Q (adj_mem_unitary hU_H)
  | callCtrlUH => exact ctrlOnFlag_mem_unitary hU_H
  | callInvSuffix s =>
      exact kronecker_mem_unitary h1Q (kronecker_mem_unitary h1a (adj_mem_unitary (hV_suf s)))

end GradOracleStep

/-- Exact oracle-call count of an allowed-oracle program `prog : List (GradOracleStep n a_H ι)`. -/
def gradProgOracleCalls {n a_H : ℕ} {ι : Type} (prog : List (GradOracleStep n a_H ι)) : ℕ :=
  (prog.filter GradOracleStep.isOracleCall).length

/-- Exact non-oracle gate count of an allowed-oracle program. -/
def gradProgGateOps {n a_H : ℕ} {ι : Type} (prog : List (GradOracleStep n a_H ι)) : ℕ :=
  (prog.map GradOracleStep.gateOps).sum

/-- Exact unitary semantics of an allowed-oracle program executed in list order
    (`head` applied first, `last` applied last). -/
def gradProgEval {n a_H : ℕ} {ι : Type} :
    List (GradOracleStep n a_H ι) →
    Matrix (QubitVec n) (QubitVec n) ℂ →
    Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ →
    (ι → Matrix (QubitVec n) (QubitVec n) ℂ) →
    Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ
  | [], _, _, _ => 1
  | s :: rest, U, U_H, V_suf =>
      gradProgEval rest U U_H V_suf * s.toUnitary U U_H V_suf

lemma gradProgOracleCalls_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (GradOracleStep n a_H ι)) :
    gradProgOracleCalls (p₁ ++ p₂) = gradProgOracleCalls p₁ + gradProgOracleCalls p₂ := by
  simp [gradProgOracleCalls, List.filter_append, List.length_append]

lemma gradProgGateOps_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (GradOracleStep n a_H ι)) :
    gradProgGateOps (p₁ ++ p₂) = gradProgGateOps p₁ + gradProgGateOps p₂ := by
  simp [gradProgGateOps, List.map_append, List.sum_append]

lemma gradProgEval_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (GradOracleStep n a_H ι))
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    gradProgEval (p₁ ++ p₂) U U_H V_suf =
      gradProgEval p₂ U U_H V_suf * gradProgEval p₁ U U_H V_suf := by
  induction p₁ with
  | nil => simp [gradProgEval]
  | cons s rest ih => simp [gradProgEval, ih, Matrix.mul_assoc]

lemma gradProgEval_mem_unitary {n a_H : ℕ} {ι : Type}
    (prog : List (GradOracleStep n a_H ι))
    {U : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ}
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    {V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ}
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    gradProgEval prog U U_H V_suf ∈
      Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ := by
  induction prog with
  | nil => exact Submonoid.one_mem _
  | cons s rest ih =>
      exact Submonoid.mul_mem _ ih (s.toUnitary_mem hU hU_H hV_suf)

/-! ### Explicit Allowed-Oracle Sub-Programs: Preparation, Reflections, Grover, Flagged Copy & Disposal -/

/-- Initial state preparation program `[callU, callUH]` preparing `|0⟩ ⊗ |w⟩`
    from `|0⟩ ⊗ |0^{a_H}, 0^n⟩` in **exactly 2 oracle calls**. -/
def prepWProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  [.callU, .callUH]

lemma prepWProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (prepWProg n a_H ι) = 2 := rfl

lemma prepWProg_gateOps (n a_H : ℕ) (ι : Type) :
    gradProgGateOps (prepWProg n a_H ι) = 0 := rfl

lemma cleanStateVec_unitaryMulKet_zero {n a_H : ℕ}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U) *ᵥ
        cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) =
      cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n)) := by
  funext ⟨a, x⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    cleanStateVec, unitaryMulKet, zeroQubitKet_vec, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : QubitVec a_H)]
  · by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, one_mul]
    · simp [ha]
  · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [hb]
  · simp

lemma prepWProg_eval_zeroRegKet {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) (p : Qubit × (QubitVec a_H × QubitVec n)) :
    (gradProgEval (prepWProg n a_H ι) U U_H V_suf *ᵥ (zeroRegKet n a_H).vec) p =
      if p.1 = 0 then
        (U_H *ᵥ cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n))) p.2
      else 0 := by
  rcases p with ⟨b, z⟩
  have h1 : (gradProgEval (prepWProg n a_H ι) U U_H V_suf) =
      (1 : Matrix Qubit Qubit ℂ) ⊗ₖ (U_H * ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U)) := by
    simp [prepWProg, gradProgEval, GradOracleStep.toUnitary, ← Matrix.mul_kronecker_mul]
  rw [h1]
  have hzero_vec : (zeroRegKet n a_H).vec = fun q : Qubit × (QubitVec a_H × QubitVec n) =>
      if q.1 = 0 then cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) q.2 else 0 := by
    funext ⟨b', ⟨a, x⟩⟩
    simp only [zeroRegKet_vec, cleanStateVec, zeroQubitKet_vec, Prod.mk.injEq]
    by_cases hb : b' = 0 <;> by_cases ha : a = 0 <;> by_cases hx : x = 0 <;>
      simp [hb, ha, hx]
  rw [hzero_vec]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Qubit)]
  · simp only [↓reduceIte]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, one_mul]
      change ((U_H * ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U)) *ᵥ
        cleanStateVec (a := QubitVec a_H) (zeroQubitKet n)) z = _
      rw [← Matrix.mulVec_mulVec, cleanStateVec_unitaryMulKet_zero U hU]
      rfl
    · simp [hb]
  · intro b' _ hb'; refine Finset.sum_eq_zero fun z' _ => by simp [hb']
  · simp

/-- Flag-controlled reflection `ctrl(I - 2 |u⟩⟨u|) = (I ⊗ U) ctrl(R_0) (I ⊗ U†)`
    built from **2 uncontrolled oracle calls** (`callUAdj`, `callU`) + 1 known zero-test. -/
def ctrlReflUProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  [ .callUAdj,
    .knownUnitary (4 * (n + a_H + 1)) (ctrlOnFlag (reflAllZeroMat a_H n))
      (ctrlOnFlag_mem_unitary (reflAllZeroMat_mem_unitary a_H n)),
    .callU ]

lemma ctrlReflUProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (ctrlReflUProg n a_H ι) = 2 := rfl

lemma ctrlReflUProg_gateOps (n a_H : ℕ) (ι : Type) :
    gradProgGateOps (ctrlReflUProg n a_H ι) = 4 * (n + a_H + 1) := by
  simp [ctrlReflUProg, gradProgGateOps, GradOracleStep.gateOps]

private lemma unitary_conj_rankOne {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : α → ℂ) :
    A * rankOneMat v v * Aᴴ = rankOneMat (A *ᵥ v) (A *ᵥ v) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneMat, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma ctrlReflUProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    gradProgEval (ctrlReflUProg n a_H ι) U U_H V_suf =
      ctrlOnFlag ((1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) -
        (2 : ℂ) • rankOneMat
          (cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n)))
          (cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n)))) := by
  let Utilde : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    (1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U
  have hUtilde : Utilde ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
    dsimp only [Utilde]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hU, Matrix.one_kronecker_one]
  have hUtilde_adj : Utildeᴴ = (1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ Uᴴ := by
    dsimp only [Utilde]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hUtilde_mul_adj : Utilde * Utildeᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hUtilde
    rwa [Matrix.star_eq_conjTranspose] at h
  simp only [ctrlReflUProg, gradProgEval, GradOracleStep.toUnitary, Matrix.one_mul]
  rw [← hUtilde_adj]
  change ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Utilde) * ctrlOnFlag (reflAllZeroMat a_H n) *
      ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Utildeᴴ) = _
  rw [ctrlOnFlag_conj_uncontrolled hUtilde, reflAllZeroMat_eq_sub_rankOne]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUtilde_mul_adj, Matrix.mul_smul,
    Matrix.smul_mul, unitary_conj_rankOne, cleanStateVec_unitaryMulKet_zero U hU]

/-- Flag-controlled reflection `ctrl(I - 2 P)` around the clean ancilla block
    (**0 oracle calls**, purely known controlled zero-test on `a_H` ancillas!). -/
def ctrlReflPProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  [ .knownUnitary (2 * (a_H + 1)) (ctrlOnFlag (reflCleanBlockMat a_H n))
      (ctrlOnFlag_mem_unitary (reflCleanBlockMat_mem_unitary a_H n)) ]

lemma ctrlReflPProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (ctrlReflPProg n a_H ι) = 0 := rfl

lemma ctrlReflPProg_gateOps (n a_H : ℕ) (ι : Type) :
    gradProgGateOps (ctrlReflPProg n a_H ι) = 2 * (a_H + 1) := by
  simp [ctrlReflPProg, gradProgGateOps, GradOracleStep.gateOps]

lemma ctrlReflPProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    gradProgEval (ctrlReflPProg n a_H ι) U U_H V_suf =
      ctrlOnFlag ((1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) -
        (2 : ℂ) • cleanBlockProj (QubitVec a_H) (QubitVec n)) := by
  simp [ctrlReflPProg, gradProgEval, GradOracleStep.toUnitary,
    reflCleanBlockMat_eq_sub_cleanBlockProj]

/-- Flag-controlled residual reflection `ctrl(I - 2 Π) = ctrl(I - 2 P) · ctrl(I - 2 |u⟩⟨u|)`
    built from **exactly 2 oracle calls**. -/
def ctrlReflPiProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  ctrlReflUProg n a_H ι ++ ctrlReflPProg n a_H ι

lemma ctrlReflPiProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (ctrlReflPiProg n a_H ι) = 2 := by
  rw [ctrlReflPiProg, gradProgOracleCalls_append, ctrlReflUProg_oracleCalls,
    ctrlReflPProg_oracleCalls]

lemma ctrlReflPiProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    gradProgEval (ctrlReflPiProg n a_H ι) U U_H V_suf =
      ctrlOnFlag ((1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) -
        (2 : ℂ) • residualProj (QubitVec a_H) (QubitVec n) (unitaryMulKet U hU (zeroQubitKet n))) := by
  rw [ctrlReflPiProg, gradProgEval_append, ctrlReflPProg_eval, ctrlReflUProg_eval U hU,
    ctrlOnFlag_mul, ← groverResidualOp_refl_factor]

/-- Flag-controlled reflection `ctrl(2 |w⟩⟨w| - I) = (Z_flag ⊗ I)(I ⊗ U_H U) ctrl(R_0) (I ⊗ U† U_H†)`
    built from **exactly 4 uncontrolled oracle calls** (`callUHAdj`, `callUAdj`, `callU`, `callUH`)
    plus controlled zero-test and `Z` on the flag qubit (`app_extensions.tex:171–173`). -/
def ctrlReflWProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  [ .callUHAdj,
    .callUAdj,
    .knownUnitary (4 * (n + a_H + 1)) (ctrlOnFlag (reflAllZeroMat a_H n))
      (ctrlOnFlag_mem_unitary (reflAllZeroMat_mem_unitary a_H n)),
    .callU,
    .callUH,
    .knownUnitary 1 (liftFlagGate pauliZ1Mat) (liftFlagGate_mem_unitary pauliZ1Mat_mem_unitary) ]

lemma ctrlReflWProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (ctrlReflWProg n a_H ι) = 4 := rfl

lemma ctrlReflWProg_gateOps (n a_H : ℕ) (ι : Type) :
    gradProgGateOps (ctrlReflWProg n a_H ι) = 4 * (n + a_H + 1) + 1 := by
  simp [ctrlReflWProg, gradProgGateOps, GradOracleStep.gateOps]

private lemma liftFlagZ_mul_ctrlOnFlag {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (pauliZ1Mat ⊗ₖ (1 : Matrix α α ℂ)) * ctrlOnFlag A = ctrlOnFlag (-A) := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pauliZ1Mat,
    Matrix.diagonal_apply, Matrix.one_apply, ctrlOnFlag, Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single b₁]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single x₁]
    · simp only [↓reduceIte, mul_one]
      by_cases hb : b₁ = b₂
      · subst hb; by_cases h1 : b₁ = 1 <;> simp [h1]
      · simp [hb]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hb]
  · simp

lemma ctrlReflWProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n))
    gradProgEval (ctrlReflWProg n a_H ι) U U_H V_suf =
      ctrlOnFlag ((2 : ℂ) • rankOneMat w w - 1) := by
  intro w
  let Utilde : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    (1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U
  let B : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ := U_H * Utilde
  have hUtilde : Utilde ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
    dsimp only [Utilde]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hU, Matrix.one_kronecker_one]
  have hB : B ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ :=
    Submonoid.mul_mem _ hU_H hUtilde
  have hB_adj : Bᴴ = ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ Uᴴ) * U_Hᴴ := by
    dsimp only [B, Utilde]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hBBh : B * Bᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hB
    rwa [Matrix.star_eq_conjTranspose] at h
  have hBw : B *ᵥ cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) = w := by
    dsimp only [B, Utilde, w]
    rw [← Matrix.mulVec_mulVec, cleanStateVec_unitaryMulKet_zero U hU]
  simp only [ctrlReflWProg, gradProgEval, GradOracleStep.toUnitary, Matrix.one_mul]
  have hL : (1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_H * ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Utilde) =
      (1 : Matrix Qubit Qubit ℂ) ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hR : ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ Uᴴ)) *
      ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_Hᴴ) =
      (1 : Matrix Qubit Qubit ℂ) ⊗ₖ Bᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hB_adj]
  have hassoc :
      liftFlagGate pauliZ1Mat * ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_H) *
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Utilde) * ctrlOnFlag (reflAllZeroMat a_H n) *
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ Uᴴ)) *
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ U_Hᴴ) =
      liftFlagGate pauliZ1Mat *
        (((1 : Matrix Qubit Qubit ℂ) ⊗ₖ B) * ctrlOnFlag (reflAllZeroMat a_H n) *
          ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ Bᴴ)) := by
    rw [← hL, ← hR]; simp only [Matrix.mul_assoc]
  rw [hassoc, ctrlOnFlag_conj_uncontrolled hB, reflAllZeroMat_eq_sub_rankOne]
  unfold liftFlagGate
  rw [liftFlagZ_mul_ctrlOnFlag]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBBh, Matrix.mul_smul,
    Matrix.smul_mul, unitary_conj_rankOne, hBw, neg_sub]

/-- **Flag-Controlled Grover Residual Iterate `ctrlGroverProg`** (`ctrl(G)`):
    built from `ctrlReflPiProg ++ ctrlReflWProg` in **EXACTLY 6 uncontrolled oracle calls**
    (`U†, U` for `I - 2|u⟩⟨u|`, `0` for `I - 2P`, `U_H†, U†, U, U_H` for `2|w⟩⟨w| - I`)
    and `≤ 12 * (n + a_H + 1)` non-oracle gates (ZERO controlled unknown `U`!). -/
def ctrlGroverProg (n a_H : ℕ) (ι : Type) : List (GradOracleStep n a_H ι) :=
  ctrlReflPiProg n a_H ι ++ ctrlReflWProg n a_H ι

lemma ctrlGroverProg_oracleCalls (n a_H : ℕ) (ι : Type) :
    gradProgOracleCalls (ctrlGroverProg n a_H ι) = 6 := by
  rw [ctrlGroverProg, gradProgOracleCalls_append, ctrlReflPiProg_oracleCalls,
    ctrlReflWProg_oracleCalls]

lemma ctrlGroverProg_gateOps_le (n a_H : ℕ) (ι : Type) :
    gradProgGateOps (ctrlGroverProg n a_H ι) ≤ 12 * (n + a_H + 1) := by
  rw [ctrlGroverProg, ctrlReflPiProg, gradProgGateOps_append, gradProgGateOps_append,
    ctrlReflUProg_gateOps, ctrlReflPProg_gateOps, ctrlReflWProg_gateOps]
  omega

theorem ctrlGroverProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    gradProgEval (ctrlGroverProg n a_H ι) U U_H V_suf =
      ctrlOnFlag (groverResidualOp U_H (unitaryMulKet U hU (zeroQubitKet n))) := by
  rw [ctrlGroverProg, gradProgEval_append, ctrlReflWProg_eval U hU U_H hU_H,
    ctrlReflPiProg_eval U hU, ctrlOnFlag_mul]
  rfl

/-- `k`-fold power `ctrl(G^k)` in the allowed oracle model (`6 * k` oracle calls). -/
def ctrlGroverPowProg (n a_H : ℕ) (ι : Type) : ℕ → List (GradOracleStep n a_H ι)
  | 0 => []
  | k + 1 => ctrlGroverProg n a_H ι ++ ctrlGroverPowProg n a_H ι k

lemma ctrlGroverPowProg_oracleCalls (n a_H : ℕ) (ι : Type) : ∀ k : ℕ,
    gradProgOracleCalls (ctrlGroverPowProg n a_H ι k) = 6 * k
  | 0 => rfl
  | k + 1 => by
      rw [ctrlGroverPowProg, gradProgOracleCalls_append, ctrlGroverProg_oracleCalls,
        ctrlGroverPowProg_oracleCalls n a_H ι k]
      ring

lemma ctrlGroverPowProg_gateOps_le (n a_H : ℕ) (ι : Type) : ∀ k : ℕ,
    gradProgGateOps (ctrlGroverPowProg n a_H ι k) ≤ 12 * k * (n + a_H + 1)
  | 0 => by simp [ctrlGroverPowProg, gradProgGateOps]
  | k + 1 => by
      rw [ctrlGroverPowProg, gradProgGateOps_append]
      have h1 := ctrlGroverProg_gateOps_le n a_H ι
      have h2 := ctrlGroverPowProg_gateOps_le n a_H ι k
      calc _ ≤ 12 * (n + a_H + 1) + 12 * k * (n + a_H + 1) := Nat.add_le_add h1 h2
        _ = 12 * (k + 1) * (n + a_H + 1) := by ring

theorem ctrlGroverPowProg_eval {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) : ∀ k : ℕ,
    gradProgEval (ctrlGroverPowProg n a_H ι k) U U_H V_suf =
      ctrlOnFlag ((groverResidualOp U_H (unitaryMulKet U hU (zeroQubitKet n))) ^ k)
  | 0 => by simp [ctrlGroverPowProg, gradProgEval, ctrlOnFlag_one]
  | k + 1 => by
      rw [ctrlGroverPowProg, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf k,
        ctrlGroverProg_eval U hU U_H hU_H V_suf, ctrlOnFlag_mul, pow_succ]

/-! ### Stage 2 Copy-Preparation Program (`stage2CopyPrepProg r s`) + Disposal (`partialTraceAncilla`) -/

/-- **Stage 2 single-copy preparation program (`stage2CopyPrepProg r s`):**
    starting from `|0⟩ ⊗ |0^{a_H}, 0^n⟩`, prepares `(I_2 ⊗ I_{a_H} ⊗ V_s†)|Φ_r⟩` using ONLY
    allowed oracle calls:
    - `H` on flag qubit (`0` oracle calls),
    - uncontrolled `callU` (`1` call),
    - flag-controlled `callCtrlUH` (`1` call),
    - `r` rounds of `ctrlGroverProg` (`6 * r` calls),
    - classically selected inverse suffix `callInvSuffix s` (`1` call).
    Total: **EXACTLY `6 * r + 3 = 3 * (2 * r + 1)` oracle calls** on `1 + a_H + n` qubits! -/
def stage2CopyPrepProg (n a_H : ℕ) {ι : Type} (r : ℕ) (s : ι) :
    List (GradOracleStep n a_H ι) :=
  [ .knownUnitary 1 (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary),
    .callU,
    .callCtrlUH ] ++
  ctrlGroverPowProg n a_H ι r ++
  [ .callInvSuffix s ]

lemma stage2CopyPrepProg_oracleCalls (n a_H : ℕ) {ι : Type} (r : ℕ) (s : ι) :
    gradProgOracleCalls (stage2CopyPrepProg n a_H r s) = 6 * r + 3 := by
  rw [stage2CopyPrepProg, gradProgOracleCalls_append, gradProgOracleCalls_append,
    ctrlGroverPowProg_oracleCalls]
  change 2 + 6 * r + 1 = 6 * r + 3
  omega

lemma stage2CopyPrepProg_gateOps_le (n a_H : ℕ) {ι : Type} (r : ℕ) (s : ι) :
    gradProgGateOps (stage2CopyPrepProg n a_H r s) ≤ 1 + 12 * r * (n + a_H + 1) := by
  rw [stage2CopyPrepProg, gradProgGateOps_append, gradProgGateOps_append]
  have h1 : gradProgGateOps ([GradOracleStep.knownUnitary (n := n) (a_H := a_H) (ι := ι) 1
      (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary),
      .callU, .callCtrlUH]) = 1 := by
    simp [gradProgGateOps, GradOracleStep.gateOps]
  have h2 := ctrlGroverPowProg_gateOps_le n a_H ι r
  have h3 : gradProgGateOps ([GradOracleStep.callInvSuffix (n := n) (a_H := a_H) s]) = 0 := by
    simp [gradProgGateOps, GradOracleStep.gateOps]
  omega

/-- Pure ket prepared by `stage2CopyPrepProg n a_H r s` on `|0, 0^{a_H}, 0^n⟩`. -/
def stage2CopyPrepKet {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (s : ι) : Ket (Qubit × (QubitVec a_H × QubitVec n)) :=
  unitaryMulKet (gradProgEval (stage2CopyPrepProg n a_H r s) U U_H V_suf)
    (gradProgEval_mem_unitary _ hU hU_H hV_suf) (zeroRegKet n a_H)

/-- **Exact Stage 2 Ket Semantics:**
    Executing `stage2CopyPrepProg n a_H r s` on `|0, 0^{a_H}, 0^n⟩` produces the EXACT vector
    `(I_2 ⊗ I_{a_H} ⊗ V_s†) |Φ_r⟩` where `|Φ_r⟩ = residualFlagAmpKet U_H hU_H (U|0^n⟩) r`! -/
theorem stage2CopyPrepKet_vec {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (s : ι) :
    (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s).vec =
      ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ
        ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ (V_suf s)ᴴ)) *ᵥ
        (residualFlagAmpKet U_H hU_H (unitaryMulKet U hU (zeroQubitKet n)) r).vec := by
  let ψ := unitaryMulKet U hU (zeroQubitKet n)
  let u := cleanStateVec (a := QubitVec a_H) ψ
  let w := U_H *ᵥ u
  let G := groverResidualOp U_H ψ
  -- Step 1: evaluate the prefix `[H, callU, callCtrlUH] ++ ctrlGroverPowProg r` on `|0, 0, 0⟩`.
  have hprefix :
      gradProgEval ([.knownUnitary 1 (liftFlagGate hadamard1Mat)
          (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary),
          .callU, .callCtrlUH] ++ ctrlGroverPowProg n a_H ι r) U U_H V_suf *ᵥ
        (zeroRegKet n a_H).vec =
      (residualFlagAmpKet U_H hU_H ψ r).vec := by
    rw [gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf r]
    simp only [gradProgEval, GradOracleStep.toUnitary, Matrix.one_mul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    -- Apply `H` on flag qubit to `|0, 0, 0⟩`:
    have hH : liftFlagGate (n := n) (a_H := a_H) hadamard1Mat *ᵥ (zeroRegKet n a_H).vec =
        fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) q.2 := by
      funext ⟨b, ⟨a, x⟩⟩
      simp only [liftFlagGate, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, zeroRegKet_vec, cleanStateVec, zeroQubitKet_vec, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single (0 : QubitVec a_H)]
        · rw [Finset.sum_eq_single (0 : QubitVec n)]
          · have hh : hadamard1Mat b 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
              fin_cases b <;> simp [hadamard1Mat]
            by_cases ha : a = 0 <;> by_cases hx : x = 0 <;> simp [ha, hx, hh, Prod.mk.injEq]
          · intro y _ hy; simp [hy]
          · simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun y _ => by simp [ha']
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun y _ => by simp [hb']
      · simp
    rw [hH]
    -- Apply `I_2 ⊗ I_{a_H} ⊗ U`:
    have hUstep :
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U)) *ᵥ
          (fun q : Qubit × (QubitVec a_H × QubitVec n) =>
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) q.2) =
        fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u q.2 := by
      funext ⟨b, z⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, one_mul]
        have hpull : (∑ a' : QubitVec a_H, ∑ y : QubitVec n,
            ((if z.1 = a' then (1 : ℂ) else 0) * U z.2 y) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * cleanStateVec (a := QubitVec a_H) (zeroQubitKet n) (a', y))) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U) *ᵥ
                cleanStateVec (a := QubitVec a_H) (zeroQubitKet n)) z := by
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hpull, cleanStateVec_unitaryMulKet_zero U hU]
      · intro b' _ hb'; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb']
      · simp
    rw [hUstep]
    -- Helper: action of `ctrlOnFlag M` on a flag-tagged vector.
    have hctrl_act : ∀ (M : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
        (v₀ v₁ : QubitVec a_H × QubitVec n → ℂ),
        ctrlOnFlag M *ᵥ (fun q : Qubit × (QubitVec a_H × QubitVec n) => if q.1 = 0 then v₀ q.2 else v₁ q.2) =
        fun q => if q.1 = 0 then v₀ q.2 else (M *ᵥ v₁) q.2 := by
      intro M v₀ v₁
      funext ⟨b, z⟩
      simp only [Matrix.mulVec, dotProduct, ctrlOnFlag, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        fin_cases b
        · simp only [Fin.zero_eta, show (0 : Qubit) ≠ 1 by decide, ↓reduceIte]
          rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hz'; simp [Ne.symm hz']
          · simp
        · simp only [Fin.mk_one, show (1 : Qubit) ≠ 0 by decide, ↓reduceIte]
      · intro b' _ hb'; refine Finset.sum_eq_zero fun z' _ => by simp [Ne.symm hb']
      · simp
    have hconst_if : (fun q : Qubit × (QubitVec a_H × QubitVec n) =>
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u q.2) =
        fun q => if q.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u q.2
                 else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u q.2 := by
      funext q; split_ifs <;> rfl
    rw [hconst_if, hctrl_act U_H (fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u z)
        (fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u z),
      hctrl_act (G ^ r) (fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u z)
        (U_H *ᵥ fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u z)]
    funext ⟨b, z⟩
    have hsm : ∀ (M : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
        (v : QubitVec a_H × QubitVec n → ℂ),
        M *ᵥ (fun y => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v y) =
          fun y => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (M *ᵥ v) y := fun M v => by
      have := Matrix.mulVec_smul M (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) v
      exact this
    rw [hsm U_H u, hsm (G ^ r) w]
    rfl
  -- Step 2: apply trailing `[callInvSuffix s]`.
  dsimp only [stage2CopyPrepKet, unitaryMulKet]
  rw [stage2CopyPrepProg, gradProgEval_append, ← Matrix.mulVec_mulVec, hprefix]
  simp [gradProgEval, GradOracleStep.toUnitary]
  rfl

/-- **Disposal (`partialTraceAncilla`) commutes with the inverse suffix `V_s†`:**
    executing `stage2CopyPrepProg r s` and discarding the `a_H` work qubits produces the EXACT
    `(n + 1)`-qubit flagged state `(I_2 ⊗ V_s†) Tr_{a_H}(|Φ_r⟩⟨Φ_r|) (I_2 ⊗ V_s)`! -/
theorem stage2CopyPrep_disposed_eq {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (s : ι) :
    let hI_Vd : ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) ∈
        Matrix.unitaryGroup (Qubit × QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hV := (Matrix.mem_unitaryGroup_iff').mp (hV_suf s)
      rw [Matrix.star_eq_conjTranspose] at hV
      rw [hV, Matrix.one_kronecker_one]
    partialTraceAncilla (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s)) =
      unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) hI_Vd
        (partialTraceAncilla (MState.pure
          (residualFlagAmpKet U_H hU_H (unitaryMulKet U hU (zeroQubitKet n)) r))) := by
  intro hI_Vd
  apply MState.ext_m
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  change (partialTraceAncillaMat (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s))) (b₁, x₁) (b₂, x₂) =
    (unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) hI_Vd
      (partialTraceAncilla (MState.pure
        (residualFlagAmpKet U_H hU_H (unitaryMulKet U hU (zeroQubitKet n)) r)))).m (b₁, x₁) (b₂, x₂)
  set Φ := residualFlagAmpKet U_H hU_H (unitaryMulKet U hU (zeroQubitKet n)) r
  have hket_apply : ∀ (b : Qubit) (a : QubitVec a_H) (x : QubitVec n),
      (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s).vec (b, (a, x)) =
        ∑ y : QubitVec n, (V_suf s)ᴴ x y * Φ.vec (b, (a, y)) := by
    intro b a x
    rw [stage2CopyPrepKet_vec]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro a' _ ha'; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm ha']
      · simp
    · intro b' _ hb'; refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb']
    · simp
  -- Evaluate LHS
  have hLHS : partialTraceAncillaMat (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s))
        (b₁, x₁) (b₂, x₂) =
      ∑ a : QubitVec a_H, ∑ y₁ : QubitVec n, ∑ y₂ : QubitVec n,
        (V_suf s)ᴴ x₁ y₁ * (Φ.vec (b₁, (a, y₁)) * star (Φ.vec (b₂, (a, y₂)))) *
          star ((V_suf s)ᴴ x₂ y₂) := by
    unfold partialTraceAncillaMat
    refine Finset.sum_congr rfl fun a _ => ?_
    change (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s).vec (b₁, (a, x₁)) *
        star ((stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s).vec (b₂, (a, x₂))) = _
    rw [hket_apply, hket_apply]
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
  -- Evaluate RHS
  have hRHS : (unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) hI_Vd
        (partialTraceAncilla (MState.pure Φ))).m (b₁, x₁) (b₂, x₂) =
      ∑ y₁ : QubitVec n, ∑ y₂ : QubitVec n, ∑ a : QubitVec a_H,
        (V_suf s)ᴴ x₁ y₁ * (Φ.vec (b₁, (a, y₁)) * star (Φ.vec (b₂, (a, y₂)))) *
          star ((V_suf s)ᴴ x₂ y₂) := by
    rw [unitaryConjState_m]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, one_mul]
      have hinner : ∀ y₂ : QubitVec n,
          (∑ b' : Qubit, ∑ y₁ : QubitVec n,
            ((if b₁ = b' then (1 : ℂ) else 0) * (V_suf s)ᴴ x₁ y₁) *
              (partialTraceAncilla (MState.pure Φ)).m (b', y₁) (b₂, y₂)) =
          ∑ y₁ : QubitVec n, (V_suf s)ᴴ x₁ y₁ *
            (∑ a : QubitVec a_H, Φ.vec (b₁, (a, y₁)) * star (Φ.vec (b₂, (a, y₂)))) := fun y₂ => by
        rw [Finset.sum_eq_single b₁]
        · simp only [↓reduceIte, one_mul]
          refine Finset.sum_congr rfl fun y₁ _ => rfl
        · intro b' _ hb'; refine Finset.sum_eq_zero fun y₁ _ => by simp [Ne.symm hb']
        · simp
      change ∑ y₂ : QubitVec n,
          (∑ b' : Qubit, ∑ y₁ : QubitVec n,
            ((if b₁ = b' then (1 : ℂ) else 0) * (V_suf s)ᴴ x₁ y₁) *
              (partialTraceAncilla (MState.pure Φ)).m (b', y₁) (b₂, y₂)) *
            star ((V_suf s)ᴴ x₂ y₂) = _
      simp_rw [hinner, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.conjTranspose_apply]
    · intro b' _ hb'; refine Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hb']
    · simp
  rw [hLHS, hRHS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

/-- **Exact Stage 2 Operational Mixture Identity:**
    Drawing an independent suffix `s ~ p_suf` per copy, executing `stage2CopyPrepProg n a_H r s`,
    discarding the `a_H` ancillas (`partialTraceAncilla`), and lifting the flag qubit produces
    the EXACT state `ampSuffixState U_H hU_H p_suf V_suf hV_suf r (U |0^n⟩)`! -/
theorem stage2CopyPrep_mix_eq_ampSuffixState {n a_H : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) :
    liftFlagState (mixMState p_suf fun s =>
        partialTraceAncilla (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf r s))) =
      ampSuffixState U_H hU_H p_suf V_suf hV_suf r (unitaryMulKet U hU (zeroQubitKet n)) := by
  unfold ampSuffixState
  congr 1
  apply MState.ext_m
  ext p q
  simp only [mixMState, MState.m, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [stage2CopyPrep_disposed_eq U hU U_H hU_H V_suf hV_suf r s]

end AllowedOracleModel

/-! ## Section 2: 1-Qubit Recycled Semiclassical QPE (`GN96`, `app_extensions.tex:205`) -/

section RecycledQPE

/-- Canonical 1-qubit equivalence `Qubit ≃ QubitVec 1`. -/
def qubitEquivVec1 : Qubit ≃ QubitVec 1 where
  toFun b _ := b
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i => by fin_cases i; rfl

/-- Embed a `QubitVec 1` matrix onto `Qubit`. -/
def matOfVec1 (A : Matrix (QubitVec 1) (QubitVec 1) ℂ) : Matrix Qubit Qubit ℂ :=
  fun a b => A (qubitEquivVec1 a) (qubitEquivVec1 b)

/-- Lift a `Qubit` matrix onto `QubitVec 1`. -/
def vec1OfMat (A : Matrix Qubit Qubit ℂ) : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  fun x y => A (x 0) (y 0)

lemma vec1OfMat_mem_unitary {A : Matrix Qubit Qubit ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit ℂ) :
    vec1OfMat A ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vec1OfMat, Matrix.one_apply]
  rw [← Equiv.sum_comp qubitEquivVec1]
  have h1 := congrFun₂ hA (x 0) (y 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
  have hiff : x = y ↔ x 0 = y 0 :=
    ⟨fun h => by rw [h], fun h => funext fun i => by fin_cases i; exact h⟩
  simpa [qubitEquivVec1, hiff] using h1

lemma matOfVec1_mem_unitary {A : Matrix (QubitVec 1) (QubitVec 1) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (QubitVec 1) ℂ) :
    matOfVec1 A ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  ext a b
  have h1 := congrFun₂ hA (qubitEquivVec1 a) (qubitEquivVec1 b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matOfVec1, Matrix.one_apply] at h1 ⊢
  rw [← Equiv.sum_comp qubitEquivVec1] at h1
  have hiff : qubitEquivVec1 a = qubitEquivVec1 b ↔ a = b := qubitEquivVec1.injective.eq_iff
  simpa [hiff] using h1

lemma matOfVec1_l2_opNorm_le (A : Matrix (QubitVec 1) (QubitVec 1) ℂ) :
    ‖matOfVec1 A‖ ≤ ‖A‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matOfVec1 A)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let v1 : EuclideanSpace ℂ (QubitVec 1) := WithLp.toLp 2 (fun x => v.ofLp (x 0))
  have hv1 : ‖v1‖ = ‖v‖ := by
    have hsq : ‖v1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp qubitEquivVec1]
      rfl
    nlinarith [norm_nonneg v1, norm_nonneg v]
  have hmv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matOfVec1 A) v‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v1‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matOfVec1 A) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp qubitEquivVec1]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matOfVec1]
      rw [← Equiv.sum_comp qubitEquivVec1]
      rfl
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (matOfVec1 A) v),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A v1)]
  rw [hmv, ← hv1]
  exact ContinuousLinearMap.le_opNorm _ v1

/-- Solovay–Kitaev synthesized 1-qubit Clifford+T word for `phase1Mat φ` (ZERO extra ancillas!). -/
def compiledPhase1Word (sk : SolovayKitaevSpec) (φ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    List (CliffordTGate 1) :=
  Classical.choose (sk.synth_approx 1 p (vec1OfMat (phase1Mat φ)) (vec1OfMat (phase1Mat φ))
    (vec1OfMat_mem_unitary (phase1Mat_mem_unitary φ)) hp (fun _ _ => by simp))

/-- Single-qubit unitary evaluated from `compiledPhase1Word`. -/
def compiledPhase1Mat (sk : SolovayKitaevSpec) (φ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    Matrix Qubit Qubit ℂ :=
  matOfVec1 (evalCliffordTWord (compiledPhase1Word sk φ p hp))

lemma compiledPhase1Mat_mem_unitary (sk : SolovayKitaevSpec) (φ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    compiledPhase1Mat sk φ p hp ∈ Matrix.unitaryGroup Qubit ℂ :=
  matOfVec1_mem_unitary (evalCliffordTWord_mem_unitary _)

lemma compiledPhase1Word_spec (sk : SolovayKitaevSpec) (φ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    (compiledPhase1Word sk φ p hp).length ≤ sk.gateCount 1 p ∧
    ∃ γ : ℝ, ‖Complex.exp (Complex.I * (γ : ℂ)) • compiledPhase1Mat sk φ p hp - phase1Mat φ‖ ≤
      (2 : ℝ) ^ (-(p : ℝ)) := by
  have hs := Classical.choose_spec (sk.synth_approx 1 p (vec1OfMat (phase1Mat φ))
    (vec1OfMat (phase1Mat φ)) (vec1OfMat_mem_unitary (phase1Mat_mem_unitary φ)) hp
    (fun _ _ => by simp))
  rcases hs with ⟨γ, hlen, herr⟩
  refine ⟨hlen, γ, ?_⟩
  have hrew : Complex.exp (Complex.I * (γ : ℂ)) • compiledPhase1Mat sk φ p hp - phase1Mat φ =
      matOfVec1 (Complex.exp (Complex.I * (γ : ℂ)) • evalCliffordTWord (compiledPhase1Word sk φ p hp) -
        vec1OfMat (phase1Mat φ)) := by
    ext a b
    simp [compiledPhase1Mat, matOfVec1, vec1OfMat, qubitEquivVec1]
  rw [hrew]
  exact (matOfVec1_l2_opNorm_le _).trans herr

/-- Classical feedback phase angle for round `s` of 1-qubit recycled Griffiths–Niu QPE
    given previously measured bits `hist : QubitVec s`:
    `φ_s(hist) = -2π · bitVal(hist) / 2^(s + 1)`. -/
def recycledFeedbackAngle (s : ℕ) (hist : QubitVec s) : ℝ :=
  -(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ))

/-- **Allowed-oracle program for round `s` (`0 ≤ s < m`) of 1-qubit recycled QPE:**
    applies `H`, `ctrl(G^{2^(m-1-s)})`, single-qubit feedback phase `P_mat`, and `H`
    on the **SINGLE** recycled phase qubit + `(a_H + n)` register!
    Total live width: **`1 + a_H + n`** (independent of `m`!). -/
def recycledQpeRoundProg (n a_H : ℕ) (ι : Type) (m s : ℕ)
    (P_mat : Matrix Qubit Qubit ℂ) (hP : P_mat ∈ Matrix.unitaryGroup Qubit ℂ)
    (phaseGateCost : ℕ) : List (GradOracleStep n a_H ι) :=
  [ .knownUnitary 1 (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary) ] ++
  ctrlGroverPowProg n a_H ι (2 ^ (m - 1 - s)) ++
  [ .knownUnitary phaseGateCost (liftFlagGate P_mat) (liftFlagGate_mem_unitary hP),
    .knownUnitary 1 (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary) ]

lemma recycledQpeRoundProg_oracleCalls (n a_H : ℕ) (ι : Type) (m s : ℕ)
    (P_mat : Matrix Qubit Qubit ℂ) (hP : P_mat ∈ Matrix.unitaryGroup Qubit ℂ)
    (phaseGateCost : ℕ) :
    gradProgOracleCalls (recycledQpeRoundProg n a_H ι m s P_mat hP phaseGateCost) =
      6 * 2 ^ (m - 1 - s) := by
  rw [recycledQpeRoundProg, gradProgOracleCalls_append, gradProgOracleCalls_append,
    ctrlGroverPowProg_oracleCalls]
  change 0 + 6 * 2 ^ (m - 1 - s) + 0 = 6 * 2 ^ (m - 1 - s)
  omega

lemma recycledQpeRoundProg_gateOps_le (n a_H : ℕ) (ι : Type) (m s : ℕ)
    (P_mat : Matrix Qubit Qubit ℂ) (hP : P_mat ∈ Matrix.unitaryGroup Qubit ℂ)
    (phaseGateCost : ℕ) :
    gradProgGateOps (recycledQpeRoundProg n a_H ι m s P_mat hP phaseGateCost) ≤
      2 + phaseGateCost + 12 * 2 ^ (m - 1 - s) * (n + a_H + 1) := by
  rw [recycledQpeRoundProg, gradProgGateOps_append, gradProgGateOps_append]
  have h1 : gradProgGateOps ([GradOracleStep.knownUnitary (n := n) (a_H := a_H) (ι := ι) 1
      (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary)]) = 1 := by
    simp [gradProgGateOps, GradOracleStep.gateOps]
  have h2 := ctrlGroverPowProg_gateOps_le n a_H ι (2 ^ (m - 1 - s))
  have h3 : gradProgGateOps ([GradOracleStep.knownUnitary (n := n) (a_H := a_H) (ι := ι)
      phaseGateCost (liftFlagGate P_mat) (liftFlagGate_mem_unitary hP),
      .knownUnitary 1 (liftFlagGate hadamard1Mat) (liftFlagGate_mem_unitary hadamard1Mat_mem_unitary)]) =
      phaseGateCost + 1 := by
    simp [gradProgGateOps, GradOracleStep.gateOps]
  omega

/-- Exact geometric sum `∑ s : Fin m, 2 ^ (m - 1 - s.val) = 2 ^ m - 1`. -/
lemma sum_two_pow_rev (m : ℕ) :
    ∑ s : Fin m, 2 ^ (m - 1 - s.val) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
      have htail : ∀ j : Fin m, m + 1 - 1 - j.succ.val = m - 1 - j.val := fun j => by
        simp only [Fin.val_succ]; omega
      simp_rw [h0, htail]
      rw [ih]
      have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ']
      omega

/-- Exact oracle-call count of **ONE full `m`-bit recycled QPE repetition**:
    initial state preparation `prepWProg` (`2` calls) PLUS all `m` rounds (`6 * (2^m - 1)` calls)
    = **`2 + 6 * (2^m - 1)`**! -/
theorem recycledQpeSingleRun_oracleCalls (n a_H : ℕ) (ι : Type) (m : ℕ)
    (P_of : Fin m → Matrix Qubit Qubit ℂ)
    (hP_of : ∀ s, P_of s ∈ Matrix.unitaryGroup Qubit ℂ)
    (cost_of : Fin m → ℕ) :
    gradProgOracleCalls (prepWProg n a_H ι) +
      ∑ s : Fin m, gradProgOracleCalls (recycledQpeRoundProg n a_H ι m s.val (P_of s) (hP_of s) (cost_of s)) =
    2 + 6 * (2 ^ m - 1) := by
  rw [prepWProg_oracleCalls]
  simp_rw [recycledQpeRoundProg_oracleCalls, ← Finset.mul_sum, sum_two_pow_rev]

/-- Single measure-and-reset Kraus transition on the target register `QubitVec a_H × QubitVec n`:
    prepare the recycled phase qubit in `|0⟩`, apply `U_round`, measure the recycled qubit
    obtaining `b : Qubit`, and reset it to `|0⟩`. -/
def recycledKrausApply {n a_H : ℕ}
    (U_round : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ)
    (b : Qubit) (v : QubitVec a_H × QubitVec n → ℂ) : QubitVec a_H × QubitVec n → ℂ :=
  fun z => (U_round *ᵥ (fun q : Qubit × (QubitVec a_H × QubitVec n) => if q.1 = 0 then v q.2 else 0)) (b, z)

/-- Unitary conservation of probability across the two measurement outcomes `b ∈ {0, 1}`. -/
lemma recycledKrausApply_normSq_sum {n a_H : ℕ}
    {U_round : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ}
    (hU : U_round ∈ Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ)
    (v : QubitVec a_H × QubitVec n → ℂ) :
    ∑ b : Qubit, vecNormSq (recycledKrausApply U_round b v) = vecNormSq v := by
  have h1 : ∑ b : Qubit, vecNormSq (recycledKrausApply U_round b v) =
      vecNormSq (U_round *ᵥ (fun q : Qubit × (QubitVec a_H × QubitVec n) =>
        if q.1 = 0 then v q.2 else 0)) := by
    unfold vecNormSq recycledKrausApply
    rw [Fintype.sum_prod_type]
  rw [h1, vecNormSq_unitary_mulVec hU]
  unfold vecNormSq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
  · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun z _ => by simp [hb]
  · simp

/-- Recursive unnormalized target state after `s` sequential measure-and-reset rounds
    recording bit history `hist : QubitVec s`, driven by the EXACT allowed-oracle program
    `prepWProg` (at `s = 0`) and `recycledQpeRoundProg` (at each round `0 ≤ j < s`). -/
def recycledQpeStateVec {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (phaseOf : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ)
    (hphaseOf : ∀ s hist, phaseOf s hist ∈ Matrix.unitaryGroup Qubit ℂ) :
    (s : ℕ) → QubitVec s → (QubitVec a_H × QubitVec n → ℂ)
  | 0, _ => fun z => (gradProgEval (prepWProg n a_H ι) U U_H V_suf *ᵥ (zeroRegKet n a_H).vec) (0, z)
  | s + 1, hist =>
      let prevHist : QubitVec s := fun i => hist i.castSucc
      let prevVec := recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf s prevHist
      let U_round := gradProgEval
        (recycledQpeRoundProg n a_H ι m s (phaseOf s prevHist) (hphaseOf s prevHist) 0) U U_H V_suf
      recycledKrausApply U_round (hist (Fin.last s)) prevVec

/-- Exact probability normalization across all `2^s` measurement trajectories `hist : QubitVec s`. -/
lemma recycledQpeStateVec_sum_normSq {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (phaseOf : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ)
    (hphaseOf : ∀ s hist, phaseOf s hist ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∀ s : ℕ, ∑ hist : QubitVec s,
        vecNormSq (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf s hist) = 1
  | 0 => by
      have huniq : (Finset.univ : Finset (QubitVec 0)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      have hv : recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf 0 Fin.elim0 =
          U_H *ᵥ cleanStateVec (a := QubitVec a_H) (unitaryMulKet U hU (zeroQubitKet n)) := by
        funext z
        simp only [recycledQpeStateVec, prepWProg_eval_zeroRegKet U hU U_H V_suf, ↓reduceIte]
      rw [hv, vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq]
  | s + 1 => by
      let eSnoc : QubitVec s × Qubit ≃ QubitVec (s + 1) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Qubit) p.1 p.2
          invFun := fun h => (fun i => h i.castSucc, h (Fin.last s))
          left_inv := fun ⟨h, b⟩ => Prod.ext (funext fun i => by simp) (by simp)
          right_inv := fun h => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      have hinner : ∀ h : QubitVec s,
          ∑ b : Qubit, vecNormSq (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf (s + 1) (eSnoc (h, b))) =
          vecNormSq (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf s h) := by
        intro h
        have hstep : ∀ b : Qubit,
            recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf (s + 1) (eSnoc (h, b)) =
              recycledKrausApply
                (gradProgEval (recycledQpeRoundProg n a_H ι m s (phaseOf s h) (hphaseOf s h) 0) U U_H V_suf)
                b (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf s h) := fun b => by
          simp only [recycledQpeStateVec, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
        simp_rw [hstep]
        exact recycledKrausApply_normSq_sum (gradProgEval_mem_unitary _ hU hU_H hV_suf) _
      simp_rw [hinner]
      exact recycledQpeStateVec_sum_normSq m U hU U_H hU_H V_suf hV_suf phaseOf hphaseOf s

/-- Single-run 1-qubit recycled QPE output distribution on `Fin (2 ^ m)`, derived directly
    from the sequential measure-and-reset trajectories of `recycledQpeStateVec`. -/
def recycledSingleQpeDist {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (phaseOf : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ)
    (hphaseOf : ∀ s hist, phaseOf s hist ∈ Matrix.unitaryGroup Qubit ℂ) :
    ProbDistribution (Fin (2 ^ m)) :=
  ProbDistribution.mk'
    (fun y => vecNormSq (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf m ((finTwoPowEquiv m).symm y)))
    (fun _ => vecNormSq_nonneg _)
    (by
      rw [Equiv.sum_comp (finTwoPowEquiv m).symm
        (fun hist => vecNormSq (recycledQpeStateVec m U U_H V_suf phaseOf hphaseOf m hist))]
      exact recycledQpeStateVec_sum_normSq m U hU U_H hU_H V_suf hV_suf phaseOf hphaseOf m)

/-- Ideal 1-qubit recycled QPE distribution (using exact feedback phase `phase1Mat (recycledFeedbackAngle s hist)`). -/
def recycledIdealSingleQpeDist {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 ^ m)) :=
  recycledSingleQpeDist m U hU U_H hU_H V_suf hV_suf
    (fun s hist => phase1Mat (recycledFeedbackAngle s hist))
    (fun s hist => phase1Mat_mem_unitary (recycledFeedbackAngle s hist))

/-- Solovay–Kitaev compiled 1-qubit recycled QPE distribution (1-qubit SK feedback phase gates,
    ZERO extra ancillas, total live width `1 + a_H + n`). -/
def recycledCompiledSingleQpeDist (sk : SolovayKitaevSpec) {n a_H : ℕ} {ι : Type}
    (m p_qft : ℕ) (hp_qft : 1 ≤ p_qft)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 ^ m)) :=
  recycledSingleQpeDist m U hU U_H hU_H V_suf hV_suf
    (fun s hist => compiledPhase1Mat sk (recycledFeedbackAngle s hist) p_qft hp_qft)
    (fun s hist => compiledPhase1Mat_mem_unitary sk (recycledFeedbackAngle s hist) p_qft hp_qft)

/-- Joint distribution of all `2 * k_med + 1` independent 1-qubit recycled QPE repetitions (ideal). -/
def recycledIdealQpeCalDist {n a_H : ℕ} {ι : Type} (m k_med : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 * k_med + 1) → Fin (2 ^ m)) :=
  probProdPi (fun _ : Fin (2 * k_med + 1) =>
    recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf)

/-- Joint distribution of all `2 * k_med + 1` independent 1-qubit recycled QPE repetitions (SK compiled). -/
def recycledCompiledQpeCalDist (sk : SolovayKitaevSpec) {n a_H : ℕ} {ι : Type}
    (m k_med p_qft : ℕ) (hp_qft : 1 ≤ p_qft)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 * k_med + 1) → Fin (2 ^ m)) :=
  probProdPi (fun _ : Fin (2 * k_med + 1) =>
    recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf)

/-! ### Exact Griffiths–Niu Equivalence Theorem (`recycledIdealQpeCalDist = qpeCalDist`) -/

private lemma recycledRound_kraus_ideal {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (m s : ℕ) (φ : ℝ) (b : Qubit) (v : QubitVec a_H × QubitVec n → ℂ) :
    let G := groverResidualOp U_H (unitaryMulKet U hU (zeroQubitKet n))
    let U_round := gradProgEval
      (recycledQpeRoundProg n a_H ι m s (phase1Mat φ) (phase1Mat_mem_unitary φ) 0) U U_H V_suf
    recycledKrausApply U_round b v =
      (1 / 2 : ℂ) • (v + ((if b = 1 then (-1 : ℂ) else 1) * Complex.exp ((φ : ℂ) * Complex.I)) •
        ((G ^ (2 ^ (m - 1 - s))) *ᵥ v)) := by
  intro G U_round
  have hU_eq : U_round =
      liftFlagGate hadamard1Mat * liftFlagGate (phase1Mat φ) *
        ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat := by
    dsimp only [U_round, recycledQpeRoundProg]
    rw [gradProgEval_append, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf]
    simp [gradProgEval, GradOracleStep.toUnitary, Matrix.mul_assoc]
    rfl
  funext z
  unfold recycledKrausApply
  rw [hU_eq]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- Step 1: `liftFlagGate H` on `|0⟩ ⊗ v`:
  have h1 : liftFlagGate (n := n) (a_H := a_H) hadamard1Mat *ᵥ
      (fun q : Qubit × (QubitVec a_H × QubitVec n) => if q.1 = 0 then v q.2 else 0) =
      fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v q.2 := by
    funext ⟨c, y⟩
    simp only [liftFlagGate, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single y]
      · have hh : hadamard1Mat c 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          fin_cases c <;> simp [hadamard1Mat]
        simp [hh]
      · intro y' _ hy'; simp [Ne.symm hy']
      · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun y' _ => by simp [hc']
    · simp
  rw [h1]
  -- Step 2: `ctrlOnFlag (G^p)` on `(|0⟩ + |1⟩)/√2 ⊗ v`:
  have h2 : ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) *ᵥ
      (fun q : Qubit × (QubitVec a_H × QubitVec n) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v q.2) =
      fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if q.1 = 1 then ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) q.2 else v q.2) := by
    funext ⟨c, y⟩
    simp only [Matrix.mulVec, dotProduct, ctrlOnFlag, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      by_cases hc : c = 1
      · simp only [hc, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => by ring
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [Ne.symm hy']
        · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hc']
    · simp
  rw [h2]
  -- Step 3: `liftFlagGate (phase1Mat φ)`:
  have h3 : liftFlagGate (n := n) (a_H := a_H) (phase1Mat φ) *ᵥ
      (fun q : Qubit × (QubitVec a_H × QubitVec n) =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if q.1 = 1 then ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) q.2 else v q.2)) =
      fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if q.1 = 1 then Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) q.2
         else v q.2) := by
    funext ⟨c, y⟩
    simp only [liftFlagGate, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      phase1Mat, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, mul_one]
        by_cases hc : c = 1 <;> simp [hc]; ring
      · intro y' _ hy'; simp [Ne.symm hy']
      · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hc']
    · simp
  rw [h3]
  -- Step 4: final `liftFlagGate H` evaluated at `(b, z)`:
  change ∑ q : Qubit × (QubitVec a_H × QubitVec n),
      (hadamard1Mat b q.1 * if z = q.2 then (1 : ℂ) else 0) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          if q.1 = 1 then Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) q.2
          else v q.2) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  dsimp only
  have hinner : ∀ c : Qubit,
      (∑ y : QubitVec a_H × QubitVec n,
        (hadamard1Mat b c * if z = y then (1 : ℂ) else 0) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            if c = 1 then Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) y
            else v y)) =
      hadamard1Mat b c * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if c = 1 then Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) z
         else v z) := fun c => by
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte, mul_one]; ring
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  rw [hinner 0, hinner 1]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h01 : (0 : Qubit) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hh00 : hadamard1Mat 0 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamard1Mat]
  have hh01 : hadamard1Mat 0 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamard1Mat]
  have hh10 : hadamard1Mat 1 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamard1Mat]
  have hh11 : hadamard1Mat 1 1 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamard1Mat]
  fin_cases b
  · simp only [Fin.zero_eta, h01, ↓reduceIte, hh00, hh01]
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v z +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) z) =
        (1 / 2 : ℂ) * (v z + 1 * Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) z) := by
      rw [hs2]; ring
    exact hmul
  · simp only [Fin.mk_one, ↓reduceIte, hh10, hh11]
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v z +
        (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) z) =
        (1 / 2 : ℂ) * (v z + (-1) * Complex.exp ((φ : ℂ) * Complex.I) * ((G ^ (2 ^ (m - 1 - s))) *ᵥ v) z) := by
      have : (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = -(1 / 2 : ℂ) := by
        rw [neg_mul, hs2]
      rw [hs2, this]; ring
    exact hmul

/-- **Core Griffiths–Niu Product Induction:**
    After `s ≤ m` sequential measure-and-reset rounds on 1 recycled phase qubit, the unnormalized
    target vector for trajectory `hist : QubitVec s` equals the exact partial Fourier sum. -/
private lemma recycledQpeStateVec_ideal_eq {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    ∀ (s : ℕ) (_hs : s ≤ m) (hist : QubitVec s),
      let ψ := unitaryMulKet U hU (zeroQubitKet n)
      let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
      let G := groverResidualOp U_H ψ
      recycledQpeStateVec m U U_H V_suf
          (fun j h => phase1Mat (recycledFeedbackAngle j h))
          (fun j h => phase1Mat_mem_unitary (recycledFeedbackAngle j h)) s hist =
        fun z => (((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ x : Fin (2 ^ s),
            Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal hist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
              ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) z := by
  intro s
  induction s with
  | zero =>
      intro _ hist ψ w G
      funext z
      have huniq : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by decide⟩} := by
        ext x; simp [Fin.ext_iff]
      rw [huniq, Finset.sum_singleton]
      simp only [recycledQpeStateVec, prepWProg_eval_zeroRegKet U hU U_H V_suf, ↓reduceIte,
        pow_zero, inv_one, Complex.ofReal_one, one_mul, Nat.cast_zero, mul_zero, zero_mul,
        zero_div, neg_zero, Complex.ofReal_zero, Complex.exp_zero, Matrix.one_mulVec]
      rfl
  | succ s ih =>
      intro hs hist ψ w G
      let prevHist : QubitVec s := fun i => hist i.castSucc
      let b : Qubit := hist (Fin.last s)
      have hrec : recycledQpeStateVec m U U_H V_suf
            (fun j h => phase1Mat (recycledFeedbackAngle j h))
            (fun j h => phase1Mat_mem_unitary (recycledFeedbackAngle j h)) (s + 1) hist =
          recycledKrausApply
            (gradProgEval (recycledQpeRoundProg n a_H ι m s
              (phase1Mat (recycledFeedbackAngle s prevHist))
              (phase1Mat_mem_unitary (recycledFeedbackAngle s prevHist)) 0) U U_H V_suf)
            b (recycledQpeStateVec m U U_H V_suf
                (fun j h => phase1Mat (recycledFeedbackAngle j h))
                (fun j h => phase1Mat_mem_unitary (recycledFeedbackAngle j h)) s prevHist) := rfl
      rw [hrec, recycledRound_kraus_ideal U hU U_H hU_H V_suf m s (recycledFeedbackAngle s prevHist) b]
      rw [ih (by omega) prevHist]
      -- Combine the two `Fin (2^s)` sums (`2*x` and `2*x + 1`) into `Fin (2^(s+1))`.
      have hbit_eq : bitVal hist = bitVal prevHist + 2 ^ s * b.val := bitVal_snoc hist
      have hp_eq : 2 ^ (m - s) = 2 * 2 ^ (m - 1 - s) := by
        have hsub : m - s = (m - 1 - s) + 1 := by omega
        rw [hsub, pow_succ']
      have hp_eq' : m - (s + 1) = m - 1 - s := by omega
      have hsign_phase :
          (if b = 1 then (-1 : ℂ) else 1) * Complex.exp ((recycledFeedbackAngle s prevHist : ℂ) * Complex.I) =
          Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) := by
        unfold recycledFeedbackAngle
        have hsplit : (-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) =
            -(2 * Real.pi * (bitVal prevHist : ℝ) / (2 ^ (s + 1) : ℝ)) + (-(Real.pi * (b.val : ℝ))) := by
          rw [hbit_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp; ring
        rw [hsplit, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
        congr 1
        have hb_cases : b = 0 ∨ b = 1 := by
          rcases b with ⟨v, hv⟩
          interval_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hb_cases with hb | hb <;> rw [hb]
        · simp
        · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
      have hphase_even : ∀ x : Fin (2 ^ s),
          Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) =
          Complex.exp ((-(2 * Real.pi * ((2 * x.val : ℕ) : ℝ) * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) := by
        intro x
        have hdiff : (-(2 * Real.pi * ((2 * x.val : ℕ) : ℝ) * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I =
            (-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I +
            ((-(x.val * b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hbit_eq]; push_cast; rw [pow_succ]; field_simp; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hphase_odd : ∀ x : Fin (2 ^ s),
          Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
            Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) =
          Complex.exp ((-(2 * Real.pi * ((2 * x.val + 1 : ℕ) : ℝ) * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) := by
        intro x
        rw [hphase_even x, ← Complex.exp_add]
        congr 1; push_cast; ring
      -- Pull `G ^ (2 ^ (m - 1 - s))` inside the sum by linearity.
      have hG_lin : ∀ z,
          ((G ^ (2 ^ (m - 1 - s))) *ᵥ
            (fun y => (((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ x : Fin (2 ^ s),
                Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                  ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) y)) z =
          (((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ x : Fin (2 ^ s),
              Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                ((G ^ ((2 * x.val + 1) * 2 ^ (m - (s + 1)))) *ᵥ w) z := by
        intro z
        change ∑ y, (G ^ (2 ^ (m - 1 - s))) z y *
            ((((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ x : Fin (2 ^ s),
                Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                  ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) y) = _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpow_add : (2 * x.val + 1) * 2 ^ (m - (s + 1)) =
            2 ^ (m - 1 - s) + x.val * 2 ^ (m - s) := by
          rw [hp_eq, hp_eq']; ring
        rw [hpow_add, pow_add]
        have hmv : ((G ^ (2 ^ (m - 1 - s)) * G ^ (x.val * 2 ^ (m - s))) *ᵥ w) z =
            ∑ y, (G ^ (2 ^ (m - 1 - s))) z y * ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) y := by
          rw [← Matrix.mulVec_mulVec]; rfl
        rw [hmv, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      funext z
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [hsign_phase, hG_lin z]
      -- Bijection `Fin (2^s) × Fin 2 ≃ Fin (2^(s+1))` via `(x, c) ↦ 2 * x + c`.
      let ePar : Fin (2 ^ s) × Qubit ≃ Fin (2 ^ (s + 1)) :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by
            have hx := p.1.isLt; have hc := p.2.isLt; rw [pow_succ']; omega⟩
          invFun := fun k => (⟨k.val / 2, by have hk : k.val < 2 * 2 ^ s := (by simpa [pow_succ'] using k.isLt); omega⟩,
                              ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨x, c⟩ => by
            have hc := c.isLt
            apply Prod.ext <;> exact Fin.ext (by dsimp only; omega)
          right_inv := fun k => Fin.ext (by dsimp only; omega) }
      rw [← Equiv.sum_comp ePar, Fintype.sum_prod_type]
      have hhalf : (1 / 2 : ℂ) * (((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) = (((2 ^ (s + 1) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [pow_succ]; push_cast; field_simp
      calc (1 / 2 : ℂ) *
            ((((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
              (∑ x : Fin (2 ^ s),
                Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                  ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) z) +
             Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
              ((((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
                ∑ x : Fin (2 ^ s),
                  Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                    ((G ^ ((2 * x.val + 1) * 2 ^ (m - (s + 1)))) *ᵥ w) z))
          = (((2 ^ (s + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ x : Fin (2 ^ s),
                (Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                  ((G ^ (x.val * 2 ^ (m - s))) *ᵥ w) z +
                 (Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
                  Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I)) *
                  ((G ^ ((2 * x.val + 1) * 2 ^ (m - (s + 1)))) *ᵥ w) z) := by
            have hpull : Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
                ((((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
                  ∑ x : Fin (2 ^ s),
                    Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I) *
                      ((G ^ ((2 * x.val + 1) * 2 ^ (m - (s + 1)))) *ᵥ w) z) =
                (((2 ^ s : ℝ)⁻¹ : ℝ) : ℂ) *
                  ∑ x : Fin (2 ^ s),
                    (Complex.exp ((-(2 * Real.pi * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
                      Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (bitVal prevHist : ℝ) / (2 ^ s : ℝ)) : ℝ) * Complex.I)) *
                      ((G ^ ((2 * x.val + 1) * 2 ^ (m - (s + 1)))) *ᵥ w) z := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hpull, ← hhalf, Finset.sum_add_distrib]
            ring
        _ = (((2 ^ (s + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ x : Fin (2 ^ s), ∑ c : Qubit,
                Complex.exp ((-(2 * Real.pi * ((ePar (x, c)).val : ℝ) * (bitVal hist : ℝ) / (2 ^ (s + 1) : ℝ)) : ℝ) * Complex.I) *
                  ((G ^ ((ePar (x, c)).val * 2 ^ (m - (s + 1)))) *ᵥ w) z := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fin.sum_univ_two]
            have hev_pow : x.val * 2 ^ (m - s) = (2 * x.val) * 2 ^ (m - (s + 1)) := by
              rw [hp_eq, hp_eq']; ring
            dsimp only [ePar, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
            simp only [add_zero]
            rw [hphase_odd x, hphase_even x, hev_pow]

/-- **Theorem (Griffiths–Niu 1996 Exact Single-Run Equivalence):**
    The 1-qubit recycled semiclassical QPE distribution (`recycledIdealSingleQpeDist`, live width
    `1 + a_H + n`) is **EXACTLY EQUAL** to the standard `m`-qubit simultaneous QPE distribution! -/
theorem recycledIdealSingleQpeDist_eq_qpe {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let G := groverResidualOp U_H ψ
    let hG := groverResidualOp_unitary hU_H ψ
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
    let hw : vecNormSq w = 1 := by rw [vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq]
    recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf =
      (qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).measure
        (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m))) := by
  intro ψ G hG w hw
  ext y
  change vecNormSq (recycledQpeStateVec m U U_H V_suf
      (fun j h => phase1Mat (recycledFeedbackAngle j h))
      (fun j h => phase1Mat_mem_unitary (recycledFeedbackAngle j h)) m ((finTwoPowEquiv m).symm y)) =
    ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).measure
      (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m))) y : ℝ)
  have hvec := recycledQpeStateVec_ideal_eq m U hU U_H hU_H V_suf m le_rfl ((finTwoPowEquiv m).symm y)
  have hbit : bitVal ((finTwoPowEquiv m).symm y) = y.val :=
    congrArg Fin.val ((finTwoPowEquiv m).apply_symm_apply y)
  -- Express RHS as `vecNormSq` of the `y`-slice of `qpeState`.
  have hmeas : ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).measure
      (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m))) y : ℝ) =
      ∑ z : QubitVec a_H × QubitVec n,
        ‖(qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m)).vec (y, z)‖ ^ 2 := by
    change (⟪(qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y,
        (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m))).M⟫ : ℝ) = _
    rw [real_inner_comm, ← MState.exp_val, pure_exp_val_eq_vecInner_re]
    set qψ := qpeState G hG w hw (2 ^ m) (Nat.two_pow_pos m)
    have hval : vecInner qψ.vec (((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat *ᵥ qψ.vec) =
        ((∑ z : QubitVec a_H × QubitVec n, ‖qψ.vec (y, z)‖ ^ 2 : ℝ) : ℂ) := by
      unfold vecInner
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hmv : (((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat *ᵥ qψ.vec) (y, z) =
            qψ.vec (y, z) := by
          simp only [Matrix.mulVec, dotProduct, qpePhasePOVM]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single z]
            · change (if y = y ∧ y = y ∧ z = z then (1 : ℂ) else 0) * qψ.vec (y, z) = _
              simp
            · intro z' _ hz'
              change (if y = y ∧ y = y ∧ z = z' then (1 : ℂ) else 0) * qψ.vec (y, z') = 0
              simp [Ne.symm hz']
            · simp
          · intro y' _ hy'
            refine Finset.sum_eq_zero fun z' _ => ?_
            change (if y = y ∧ y' = y ∧ z = z' then (1 : ℂ) else 0) * qψ.vec (y', z') = 0
            simp [hy']
          · simp
        rw [hmv, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z _ => ?_
        have hmv : (((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat *ᵥ qψ.vec) (y', z) = 0 := by
          simp only [Matrix.mulVec, dotProduct, qpePhasePOVM]
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun z' _ => by
            change (if y' = y ∧ y'' = y ∧ z = z' then (1 : ℂ) else 0) * qψ.vec (y'', z') = 0
            simp [hy']
        rw [hmv, mul_zero]
      · simp
    rw [hval, Complex.ofReal_re]
  rw [hmeas, hvec]
  unfold vecNormSq
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  dsimp only [qpeState]
  rw [hbit, Nat.sub_self, pow_zero]
  simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- **Theorem (Exact Joint Calibration-Record Equivalence):**
    The joint distribution of ALL `2 * k_med + 1` calibration records produced by the 1-qubit
    recycled Griffiths–Niu protocol (`recycledIdealQpeCalDist`) is **IDENTICAL** to `qpeCalDist`! -/
theorem recycledIdealQpeCalDist_eq_qpeCalDist {n a_H : ℕ} {ι : Type} (m k_med : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    recycledIdealQpeCalDist m k_med U hU U_H hU_H V_suf hV_suf =
      qpeCalDist U_H hU_H m k_med (unitaryMulKet U hU (zeroQubitKet n)) := by
  unfold recycledIdealQpeCalDist qpeCalDist
  congr 1
  funext _
  exact recycledIdealSingleQpeDist_eq_qpe m U hU U_H hU_H V_suf hV_suf

/-! ### Uniform Solovay–Kitaev 1-Qubit Phase-Compilation TV Bound (`≤ (2 * k_med + 1) * m * 2^(-p_qft)`) -/

/-- Trajectory L2 perturbation bound for sequential measure-and-reset circuits when each round's
    1-qubit phase gate is approximated up to a history-dependent global phase within `ε_step`. -/
private lemma recycledQpe_phaseAdjusted_l2_le {n a_H : ℕ} {ι : Type} (m : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (phaseA phaseB : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ)
    (hA : ∀ s hist, phaseA s hist ∈ Matrix.unitaryGroup Qubit ℂ)
    (hB : ∀ s hist, phaseB s hist ∈ Matrix.unitaryGroup Qubit ℂ)
    (γ_of : (s : ℕ) → QubitVec s → ℝ)
    {ε_step : ℝ} (hε0 : 0 ≤ ε_step)
    (happrox : ∀ s hist,
      ‖Complex.exp (Complex.I * (γ_of s hist : ℂ)) • phaseA s hist - phaseB s hist‖ ≤ ε_step) :
    ∀ s : ℕ,
      ∃ (θ : QubitVec s → ℝ),
        Real.sqrt (∑ hist : QubitVec s,
          vecNormSq (Complex.exp (Complex.I * (θ hist : ℂ)) •
            recycledQpeStateVec m U U_H V_suf phaseA hA s hist -
            recycledQpeStateVec m U U_H V_suf phaseB hB s hist)) ≤ (s : ℝ) * ε_step := by
  intro s
  induction s with
  | zero =>
      refine ⟨fun _ => 0, ?_⟩
      simp [recycledQpeStateVec, vecNormSq]
  | succ s ih =>
      rcases ih with ⟨θ_prev, hθ_prev⟩
      refine ⟨fun hist => θ_prev (fun i => hist i.castSucc) + γ_of s (fun i => hist i.castSucc), ?_⟩
      let eSnoc : QubitVec s × Qubit ≃ QubitVec (s + 1) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Qubit) p.1 p.2
          invFun := fun h => (fun i => h i.castSucc, h (Fin.last s))
          left_inv := fun ⟨h, b⟩ => Prod.ext (funext fun i => by simp) (by simp)
          right_inv := fun h => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i }
      -- For each fixed history `h : QubitVec s`, let `a h` and `b h` be the two L2 error terms:
      let UA : QubitVec s → Matrix (Qubit × (QubitVec a_H × QubitVec n))
          (Qubit × (QubitVec a_H × QubitVec n)) ℂ := fun h =>
        gradProgEval (recycledQpeRoundProg n a_H ι m s (phaseA s h) (hA s h) 0) U U_H V_suf
      let UB : QubitVec s → Matrix (Qubit × (QubitVec a_H × QubitVec n))
          (Qubit × (QubitVec a_H × QubitVec n)) ℂ := fun h =>
        gradProgEval (recycledQpeRoundProg n a_H ι m s (phaseB s h) (hB s h) 0) U U_H V_suf
      let vA : QubitVec s → (QubitVec a_H × QubitVec n → ℂ) := fun h =>
        recycledQpeStateVec m U U_H V_suf phaseA hA s h
      let vB : QubitVec s → (QubitVec a_H × QubitVec n → ℂ) := fun h =>
        recycledQpeStateVec m U U_H V_suf phaseB hB s h
      -- Operator norm difference between phase-adjusted `UA h` and `UB h` is `≤ ε_step`.
      have hU_diff : ∀ h : QubitVec s,
          ‖Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h‖ ≤ ε_step := by
        intro h
        let G := groverResidualOp U_H (unitaryMulKet U hU (zeroQubitKet n))
        have hUA_eq : UA h =
            liftFlagGate hadamard1Mat * liftFlagGate (phaseA s h) *
              ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat := by
          dsimp only [UA, recycledQpeRoundProg]
          rw [gradProgEval_append, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf]
          simp [gradProgEval, GradOracleStep.toUnitary, Matrix.mul_assoc]
          rfl
        have hUB_eq : UB h =
            liftFlagGate hadamard1Mat * liftFlagGate (phaseB s h) *
              ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat := by
          dsimp only [UB, recycledQpeRoundProg]
          rw [gradProgEval_append, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf]
          simp [gradProgEval, GradOracleStep.toUnitary, Matrix.mul_assoc]
          rfl
        have hfact : Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h =
            liftFlagGate hadamard1Mat *
              ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)) *
              (ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat) := by
          rw [hUA_eq, hUB_eq]
          have hk : (Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
              (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) =
              Complex.exp (Complex.I * (γ_of s h : ℂ)) • liftFlagGate (phaseA s h) -
                liftFlagGate (phaseB s h) := by
            ext ⟨b₁, z₁⟩ ⟨b₂, z₂⟩
            simp [liftFlagGate, Matrix.kroneckerMap_apply, sub_mul, mul_assoc]
          rw [hk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.mul_assoc]
        rw [hfact]
        have hH_u : liftFlagGate (n := n) (a_H := a_H) hadamard1Mat ∈
            Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
          liftFlagGate_mem_unitary hadamard1Mat_mem_unitary
        have hR_u : ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat ∈
            Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
          Submonoid.mul_mem _
            (ctrlOnFlag_mem_unitary (Submonoid.pow_mem _ (groverResidualOp_unitary hU_H _) _)) hH_u
        calc ‖liftFlagGate hadamard1Mat * _ * _‖
            ≤ ‖liftFlagGate hadamard1Mat * _‖ * ‖ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ (‖liftFlagGate hadamard1Mat‖ * ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖) * 1 :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hR_u)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖) * 1 := by
              have h1 := unitary_l2_opNorm_le_one hH_u
              gcongr
          _ = ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖ := by ring
          _ ≤ ‖Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h‖ :=
              kronecker_one_l2_opNorm_le _
          _ ≤ ε_step := happrox s h
      -- Express total L2 norm as EuclideanSpace norm on `QubitVec s × (Qubit × (QubitVec a_H × QubitVec n))`
      -- and apply Minkowski triangle inequality `‖X + Y‖ ≤ ‖X‖ + ‖Y‖`!
      let pad0 : (QubitVec a_H × QubitVec n → ℂ) → (Qubit × (QubitVec a_H × QubitVec n) → ℂ) :=
        fun v q => if q.1 = 0 then v q.2 else 0
      have hpad_normSq : ∀ v, vecNormSq (pad0 v) = vecNormSq v := fun v => by
        unfold vecNormSq pad0
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
        · simp
        · intro b _ hb; refine Finset.sum_eq_zero fun z _ => by simp [hb]
        · simp
      let X : EuclideanSpace ℂ (QubitVec s × (Qubit × (QubitVec a_H × QubitVec n))) :=
        WithLp.toLp 2 fun p =>
          ((Complex.exp (Complex.I * (γ_of s p.1 : ℂ)) • UA p.1) *ᵥ
            pad0 (Complex.exp (Complex.I * (θ_prev p.1 : ℂ)) • vA p.1 - vB p.1)) p.2
      let Y : EuclideanSpace ℂ (QubitVec s × (Qubit × (QubitVec a_H × QubitVec n))) :=
        WithLp.toLp 2 fun p =>
          ((Complex.exp (Complex.I * (γ_of s p.1 : ℂ)) • UA p.1 - UB p.1) *ᵥ pad0 (vB p.1)) p.2
      have hXY_eq : ∑ hist : QubitVec (s + 1),
            vecNormSq (Complex.exp (Complex.I * ((θ_prev (fun i => hist i.castSucc) +
                γ_of s (fun i => hist i.castSucc) : ℝ) : ℂ)) •
              recycledQpeStateVec m U U_H V_suf phaseA hA (s + 1) hist -
              recycledQpeStateVec m U U_H V_suf phaseB hB (s + 1) hist) =
          ‖X + Y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eSnoc, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold vecNormSq
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 2
        have hstepA : recycledQpeStateVec m U U_H V_suf phaseA hA (s + 1) (eSnoc (h, b)) z =
            (UA h *ᵥ pad0 (vA h)) (b, z) := by
          simp only [recycledQpeStateVec, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
          rfl
        have hstepB : recycledQpeStateVec m U U_H V_suf phaseB hB (s + 1) (eSnoc (h, b)) z =
            (UB h *ᵥ pad0 (vB h)) (b, z) := by
          simp only [recycledQpeStateVec, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
          rfl
        have hprev_eq : (fun i : Fin s => eSnoc (h, b) i.castSucc) = h := funext fun i => by simp [eSnoc]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hprev_eq, hstepA, hstepB]
        change Complex.exp (Complex.I * ((θ_prev h + γ_of s h : ℝ) : ℂ)) * (UA h *ᵥ pad0 (vA h)) (b, z) -
            (UB h *ᵥ pad0 (vB h)) (b, z) =
          ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h) *ᵥ
            pad0 (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h)) (b, z) +
          ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) *ᵥ pad0 (vB h)) (b, z)
        have hpad_lin : pad0 (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h) =
            Complex.exp (Complex.I * (θ_prev h : ℂ)) • pad0 (vA h) - pad0 (vB h) := by
          funext ⟨c, y⟩; simp only [pad0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hpad_lin, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hexp : Complex.exp (Complex.I * ((θ_prev h + γ_of s h : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (γ_of s h : ℂ)) * Complex.exp (Complex.I * (θ_prev h : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      -- Norm of `X` equals `Real.sqrt (∑ h, vecNormSq (e^{i θ_prev h} vA h - vB h)) ≤ s * ε_step`.
      have hX_norm : ‖X‖ ≤ (s : ℝ) * ε_step := by
        have hXsq : ‖X‖ ^ 2 = ∑ h : QubitVec s,
            vecNormSq (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h) := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hUA_u : UA h ∈ Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
            gradProgEval_mem_unitary _ hU hU_H hV_suf
          have hph_u : Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h ∈
              Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hUA_u ⊢
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
              ← Complex.exp_add, show Complex.I * (γ_of s h : ℂ) + -Complex.I * (γ_of s h : ℂ) = 0 by ring,
              Complex.exp_zero, one_smul, hUA_u]
          change vecNormSq ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h) *ᵥ
            pad0 (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h)) = _
          rw [vecNormSq_unitary_mulVec hph_u, hpad_normSq]
        rw [← Real.sqrt_sq (norm_nonneg X), hXsq]
        exact hθ_prev
      -- Norm of `Y` is `≤ ε_step * √(∑ h, vecNormSq (vB h)) = ε_step`.
      have hY_norm : ‖Y‖ ≤ ε_step := by
        have hYsq : ‖Y‖ ^ 2 ≤ ε_step ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          calc ∑ h : QubitVec s, ∑ q : Qubit × (QubitVec a_H × QubitVec n), ‖Y.ofLp (h, q)‖ ^ 2
              ≤ ∑ h : QubitVec s, ε_step ^ 2 * vecNormSq (vB h) := by
                refine Finset.sum_le_sum fun h _ => ?_
                change vecNormSq ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) *ᵥ pad0 (vB h)) ≤ _
                have hmv := vecNorm_mulVec_le (Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) (pad0 (vB h))
                have hmv2 : vecNorm ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) *ᵥ pad0 (vB h)) ≤
                    ε_step * vecNorm (pad0 (vB h)) :=
                  hmv.trans (mul_le_mul_of_nonneg_right (hU_diff h) (vecNorm_nonneg _))
                have hsq2 := pow_le_pow_left₀ (vecNorm_nonneg _) hmv2 2
                rw [vecNorm_sq, mul_pow, vecNorm_sq, hpad_normSq] at hsq2
                exact hsq2
            _ = ε_step ^ 2 * ∑ h : QubitVec s, vecNormSq (vB h) := (Finset.mul_sum _ _ _).symm
            _ = ε_step ^ 2 := by
                rw [recycledQpeStateVec_sum_normSq m U hU U_H hU_H V_suf hV_suf phaseB hB s, mul_one]
        nlinarith [norm_nonneg Y, hε0]
      rw [hXY_eq, Real.sqrt_sq (norm_nonneg (X + Y))]
      calc ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
        _ ≤ (s : ℝ) * ε_step + ε_step := add_le_add hX_norm hY_norm
        _ = ((s + 1 : ℕ) : ℝ) * ε_step := by push_cast; ring

/-- TV distance of two Born-rule distributions `p(y) = ‖a_y‖²` and `q(y) = ‖b_y‖²`
    is bounded by the joint L2 vector distance `√(∑ y, ‖a_y - b_y‖²)`. -/
private lemma tvDist_born_vecNormSq_le {α β : Type} [Fintype α] [Fintype β]
    (a b : α → (β → ℂ))
    (ha : ∑ y : α, vecNormSq (a y) = 1) (hb : ∑ y : α, vecNormSq (b y) = 1)
    (p q : ProbDistribution α)
    (hp : ∀ y, (p y : ℝ) = vecNormSq (a y)) (hq : ∀ y, (q y : ℝ) = vecNormSq (b y)) :
    tvDist p q ≤ Real.sqrt (∑ y : α, vecNormSq (a y - b y)) := by
  unfold tvDist
  have hterm : ∀ y : α, |(p y : ℝ) - (q y : ℝ)| ≤
      vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) := by
    intro y
    rw [hp y, hq y, ← vecNorm_sq (a y), ← vecNorm_sq (b y),
      show vecNorm (a y) ^ 2 - vecNorm (b y) ^ 2 =
        (vecNorm (a y) - vecNorm (b y)) * (vecNorm (a y) + vecNorm (b y)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    -- Reverse triangle inequality for `vecNorm`: `|vecNorm u - vecNorm v| ≤ vecNorm (u - v)`.
    let eu : EuclideanSpace ℂ β := WithLp.toLp 2 (a y)
    let ev : EuclideanSpace ℂ β := WithLp.toLp 2 (b y)
    have hnu : ‖eu‖ = vecNorm (a y) := by
      have hsq : ‖eu‖ ^ 2 = vecNorm (a y) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg eu, vecNorm_nonneg (a y)]
    have hnv : ‖ev‖ = vecNorm (b y) := by
      have hsq : ‖ev‖ ^ 2 = vecNorm (b y) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg ev, vecNorm_nonneg (b y)]
    have hnd : ‖eu - ev‖ = vecNorm (a y - b y) := by
      have hsq : ‖eu - ev‖ ^ 2 = vecNorm (a y - b y) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg (eu - ev), vecNorm_nonneg (a y - b y)]
    rw [← hnu, ← hnv, ← hnd]
    exact abs_norm_sub_norm_le eu ev
  have hsum_le : ∑ y : α, |(p y : ℝ) - (q y : ℝ)| ≤
      ∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) :=
    Finset.sum_le_sum fun y _ => hterm y
  -- Cauchy-Schwarz: `(∑ c_y d_y)^2 ≤ (∑ c_y^2)(∑ d_y^2)` with `∑ (‖a_y‖ + ‖b_y‖)^2 ≤ 4`.
  have hcs : (∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y))) ^ 2 ≤
      (∑ y : α, vecNormSq (a y - b y)) * (∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : α => vecNorm (a y - b y)) (fun y : α => vecNorm (a y) + vecNorm (b y))
    simpa only [vecNorm_sq] using h
  have hsum2 : ∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2 ≤ 4 := by
    calc ∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2
        ≤ ∑ y : α, (2 * vecNormSq (a y) + 2 * vecNormSq (b y)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← vecNorm_sq (a y), ← vecNorm_sq (b y)]
          nlinarith [sq_nonneg (vecNorm (a y) - vecNorm (b y))]
      _ = 2 * (∑ y : α, vecNormSq (a y)) + 2 * (∑ y : α, vecNormSq (b y)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [ha, hb]; norm_num
  have hprod_le : (∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y))) ^ 2 ≤
      4 * (∑ y : α, vecNormSq (a y - b y)) := by
    calc _ ≤ (∑ y : α, vecNormSq (a y - b y)) * (∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2) := hcs
      _ ≤ (∑ y : α, vecNormSq (a y - b y)) * 4 :=
          mul_le_mul_of_nonneg_left hsum2 (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)
      _ = 4 * (∑ y : α, vecNormSq (a y - b y)) := by ring
  have hS_nn : 0 ≤ ∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (vecNorm_nonneg _) (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
  have hS_le : ∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) ≤
      2 * Real.sqrt (∑ y : α, vecNormSq (a y - b y)) := by
    have hsq : (2 * Real.sqrt (∑ y : α, vecNormSq (a y - b y))) ^ 2 =
        4 * (∑ y : α, vecNormSq (a y - b y)) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)]; ring
    nlinarith [Real.sqrt_nonneg (∑ y : α, vecNormSq (a y - b y))]
  linarith

/-- **Theorem (Uniform Compiled 1-Qubit Recycled QPE Single-Run TV Bound):**
    For EVERY `U`, `U_H`, `m`, and `p_qft ≥ 1`, the SK-compiled 1-qubit recycled QPE distribution
    lies within TV distance `m * 2^(-p_qft)` of the ideal QPE distribution! -/
theorem tvDist_recycledCompiledSingleQpeDist_le (sk : SolovayKitaevSpec) {n a_H : ℕ} {ι : Type}
    (m p_qft : ℕ) (hp_qft : 1 ≤ p_qft)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tvDist (recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf)
           (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf) ≤
      (m : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
  let phaseA : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ :=
    fun s h => compiledPhase1Mat sk (recycledFeedbackAngle s h) p_qft hp_qft
  let hA : ∀ s h, phaseA s h ∈ Matrix.unitaryGroup Qubit ℂ :=
    fun s h => compiledPhase1Mat_mem_unitary sk (recycledFeedbackAngle s h) p_qft hp_qft
  let phaseB : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ :=
    fun s h => phase1Mat (recycledFeedbackAngle s h)
  let hB : ∀ s h, phaseB s h ∈ Matrix.unitaryGroup Qubit ℂ :=
    fun s h => phase1Mat_mem_unitary (recycledFeedbackAngle s h)
  have hex_γ : ∀ s (h : QubitVec s), ∃ γ : ℝ,
      ‖Complex.exp (Complex.I * (γ : ℂ)) • phaseA s h - phaseB s h‖ ≤ (2 : ℝ) ^ (-(p_qft : ℝ)) :=
    fun s h => (compiledPhase1Word_spec sk (recycledFeedbackAngle s h) p_qft hp_qft).2
  choose γ_of hγ_of using hex_γ
  obtain ⟨θ, hθ⟩ := recycledQpe_phaseAdjusted_l2_le m U hU U_H hU_H V_suf hV_suf
    phaseA phaseB hA hB γ_of (by positivity) hγ_of m
  let a : Fin (2 ^ m) → (QubitVec a_H × QubitVec n → ℂ) := fun y =>
    let hist := (finTwoPowEquiv m).symm y
    Complex.exp (Complex.I * (θ hist : ℂ)) •
      recycledQpeStateVec m U U_H V_suf phaseA hA m hist
  let b : Fin (2 ^ m) → (QubitVec a_H × QubitVec n → ℂ) := fun y =>
    recycledQpeStateVec m U U_H V_suf phaseB hB m ((finTwoPowEquiv m).symm y)
  have ha_eq : ∀ y, vecNormSq (a y) =
      (recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf y : ℝ) := by
    intro y
    change vecNormSq (Complex.exp (Complex.I * (θ ((finTwoPowEquiv m).symm y) : ℂ)) • _) = _
    rw [vecNormSq_smul, Complex.norm_exp_I_mul_ofReal, one_pow, one_mul]
    rfl
  have hb_eq : ∀ y, vecNormSq (b y) =
      (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf y : ℝ) := fun _ => rfl
  have htv := tvDist_born_vecNormSq_le a b
    (by simp_rw [ha_eq]; exact (recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf).normalized)
    (by simp_rw [hb_eq]; exact (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf).normalized)
    (recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf)
    (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf)
    (fun y => (ha_eq y).symm) (fun y => (hb_eq y).symm)
  refine htv.trans ?_
  have hsum_eq : ∑ y : Fin (2 ^ m), vecNormSq (a y - b y) =
      ∑ hist : QubitVec m,
        vecNormSq (Complex.exp (Complex.I * (θ hist : ℂ)) •
          recycledQpeStateVec m U U_H V_suf phaseA hA m hist -
          recycledQpeStateVec m U U_H V_suf phaseB hB m hist) := by
    exact Equiv.sum_comp (finTwoPowEquiv m).symm
      (fun hist => vecNormSq (Complex.exp (Complex.I * (θ hist : ℂ)) •
        recycledQpeStateVec m U U_H V_suf phaseA hA m hist -
        recycledQpeStateVec m U U_H V_suf phaseB hB m hist))
  rw [hsum_eq]
  exact hθ

/-- **Theorem (Uniform Compiled 1-Qubit Recycled Stage 1 Joint Calibration TV Bound):**
    Across ALL `2 * k_med + 1` independent repetitions, the compiled 1-qubit recycled calibration
    record distribution lies within TV distance `(2 * k_med + 1) * m * 2^(-p_qft)` of `qpeCalDist`! -/
theorem tvDist_recycledCompiledQpeCalDist_le (sk : SolovayKitaevSpec) {n a_H : ℕ} {ι : Type}
    (m k_med p_qft : ℕ) (hp_qft : 1 ≤ p_qft)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tvDist (recycledCompiledQpeCalDist sk m k_med p_qft hp_qft U hU U_H hU_H V_suf hV_suf)
           (qpeCalDist U_H hU_H m k_med (unitaryMulKet U hU (zeroQubitKet n))) ≤
      (((2 * k_med + 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
  rw [← recycledIdealQpeCalDist_eq_qpeCalDist m k_med U hU U_H hU_H V_suf hV_suf]
  unfold recycledCompiledQpeCalDist recycledIdealQpeCalDist
  refine (tvDist_probProdPi_le _ _).trans ?_
  calc ∑ _i : Fin (2 * k_med + 1),
          tvDist (recycledCompiledSingleQpeDist sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf)
                 (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf)
      ≤ ∑ _i : Fin (2 * k_med + 1), ((m : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ))) :=
        Finset.sum_le_sum fun _ _ =>
          tvDist_recycledCompiledSingleQpeDist_le sk m p_qft hp_qft U hU U_H hU_H V_suf hV_suf
    _ = (((2 * k_med + 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

end RecycledQPE

/-! ## Section 3: Unified Operational Two-Stage Protocol (`RecycledTwoStageProtocol`) & Regression R5 -/

section RecycledTwoStageAndR5

/-- **Operational Two-Stage Recycled-Calibration Gradient Protocol (`RecycledTwoStageProtocol`):**
    ONE single protocol structure deriving BOTH exact operational output distributions AND
    exact oracle calls, gates, classical RAM work, and live qubits across Stage 1 and Stage 2:
    - **Stage 1:** When `runStage1 = true`, executes `2 * k_med + 1` sequential repetitions of
      1-qubit recycled Griffiths–Niu QPE (`recycledCompiledQpeCalDist`) on `1 + a_H + n` live
      qubits, explicitly charging `prepWProg` (`2` initial oracle calls) on EVERY repetition plus
      `6 * (2 ^ m_bits - 1)` `ctrl-G` calls per repetition. When `runStage1 = false`, executes
      ZERO Stage 1 circuits, ZERO oracle calls, ZERO live qubits, and emits a fixed dummy record
      (structurally enforcing `runStage1 = true ↔ 0 < stage1OracleCalls ↔ 0 < stage1LiveQubits`).
    - **Stage 2:** For each Stage 1 calibration record `runs`, prepares every Stage 2 copy via
      `stage2CopyPrepProg n a_H (rOf runs) s` (`6 * rOf runs + 3` oracle calls, including `U`,
      `ctrl-U_H`, `r` full `ctrl-G` iterations, AND the selected inverse suffix `V_s†`) with
      independent `s ~ p_suf` per copy followed by ancilla disposal (`partialTraceAncilla`),
      and runs `stage2CostedOf runs`.
    - **Full Query Metric (`actualOracleCalls τ`):** sums Stage 1 oracle calls + Stage 2
      per-copy oracle calls (INCLUDING `V_s†`) + Stage 2 tomography oracle calls! -/
structure RecycledTwoStageProtocol (sk : SolovayKitaevSpec) (n a_H : ℕ) (Out : Type) : Type 1 where
  m_bits : ℕ
  k_med : ℕ
  p_qft : ℕ
  hp_qft : 1 ≤ p_qft
  runStage1 : Bool
  hrunStage1_false : runStage1 = false → m_bits = 0 ∧ k_med = 0
  stage1BitOps : ℕ
  rOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  batchOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  prepBitOpsPerCopyOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  stage2CostedOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) →
    CostedBatchProtocol (QubitVec (n + 1)) Out (batchOf runs)

namespace RecycledTwoStageProtocol

variable {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}

abbrev CalRuns (P : RecycledTwoStageProtocol sk n a_H Out) : Type :=
  Fin (2 * P.k_med + 1) → Fin (2 ^ P.m_bits)

abbrev Transcript (P : RecycledTwoStageProtocol sk n a_H Out) : Type :=
  Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript

instance instFintypeTranscript (P : RecycledTwoStageProtocol sk n a_H Out) :
    Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

instance instDecidableEqTranscript (P : RecycledTwoStageProtocol sk n a_H Out) :
    DecidableEq P.Transcript :=
  inferInstanceAs (DecidableEq (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

/-- Exact Stage 1 oracle calls derived from `prepWProg` (`2` calls on EVERY repetition)
    plus `recycledQpeRoundProg` (`6 * (2^m_bits - 1)` calls per repetition). -/
def stage1OracleCalls (P : RecycledTwoStageProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then (2 * P.k_med + 1) * (2 + 6 * (2 ^ P.m_bits - 1)) else 0

/-- Exact Stage 1 initial-preparation oracle calls paid across all executed repetitions (`2` per rep). -/
def stage1InitialPrepCalls (P : RecycledTwoStageProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then 2 * (2 * P.k_med + 1) else 0

/-- Exact Stage 1 non-oracle Clifford+T gate count (1-qubit SK phase gates + controlled reflections). -/
def stage1Gates (P : RecycledTwoStageProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then
    (2 * P.k_med + 1) *
      (P.m_bits * (2 + sk.gateCount 1 P.p_qft) + 12 * (2 ^ P.m_bits - 1) * (n + a_H + 1))
  else 0

/-- **Stage 1 simultaneously live qubits:**
    ONLY `1` recycled control/phase qubit + `a_H` work qubits + `n` data qubits (`= 1 + a_H + n`)!
    NEVER `m_bits` simultaneous phase qubits! -/
def stage1LiveQubits (P : RecycledTwoStageProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then 1 + a_H + n else 0

/-- Exact Stage 2 per-copy oracle calls derived directly from `stage2CopyPrepProg`:
    `1 (U) + 1 (ctrl-U_H) + 6 * r (r copies of ctrl-G) + 1 (V_s†) = 6 * r + 3`. -/
def prepOraclesPerCopyOf (P : RecycledTwoStageProtocol sk n a_H Out) (runs : P.CalRuns) : ℕ :=
  6 * P.rOf runs + 3

/-- Stage 2 per-copy non-oracle gate bound from `stage2CopyPrepProg_gateOps_le`. -/
def prepGatesPerCopyOf (P : RecycledTwoStageProtocol sk n a_H Out) (runs : P.CalRuns) : ℕ :=
  1 + 12 * P.rOf runs * (n + a_H + 1)

/-- **Paper's Full Executed Oracle Query Count along Transcript `τ`:**
    includes Stage 1 initial prep (`2` per rep) + Stage 1 reflections (`6 * (2^m - 1)` per rep)
    + Stage 2 copy preparation (`6 * r + 3` per copy, INCLUDING selected inverse suffix `V_s†`!)
    + Stage 2 tomography oracle calls (`transcriptOracleCalls`). -/
def actualOracleCalls (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1OracleCalls +
    P.prepOraclesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptOracleCalls τ.2

/-- Total executed non-oracle quantum gates along transcript `τ`. -/
def actualGates (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1Gates +
    P.prepGatesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptGates τ.2

/-- Total executed classical bit/RAM operations along transcript `τ`. -/
def actualBitOps (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1BitOps +
    P.prepBitOpsPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptBitOps τ.2

/-- Total executed work (`actualGates + actualOracleCalls + actualBitOps`) along transcript `τ`. -/
def actualWork (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.actualGates τ + P.actualOracleCalls τ + P.actualBitOps τ

/-- Stage 2 batch size along transcript `τ`. -/
def batchSize (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.batchOf τ.1

/-- Stage 2 simultaneously live qubits along transcript `τ` (tomography peak qubits + `a_H`
    recycled workspace for preparing the next copy after disposing previous workspaces). -/
def stage2LiveQubits (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  (P.stage2CostedOf τ.1).transcriptPeakQubits τ.2 + a_H

/-- **Joint peak simultaneously live qubits across BOTH Stage 1 AND Stage 2.** -/
def peakLiveQubits (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  max P.stage1LiveQubits (P.stage2LiveQubits τ)

/-- Classical output emitted along transcript `τ`. -/
def output (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript) : Out :=
  (P.stage2CostedOf τ.1).transcriptOut τ.2

/-- Stage 1 operational distribution: branches on `P.runStage1` so `runStage1 = false` executes
    ZERO quantum queries and emits a constant record! -/
def stage1Law {ι : Type} (P : RecycledTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.CalRuns :=
  if P.runStage1 then
    recycledCompiledQpeCalDist sk P.m_bits P.k_med P.p_qft P.hp_qft U hU U_H hU_H V_suf hV_suf
  else
    ProbDistribution.constant (fun _ => ⟨0, Nat.two_pow_pos P.m_bits⟩)

/-- **Operational Born-Rule Transcript Distribution (`runLaw`)** derived from the EXACT SAME
    `GradOracleStep` programs (`prepWProg`, `recycledQpeRoundProg`, `stage2CopyPrepProg` +
    `partialTraceAncilla`) as `actualOracleCalls` and `peakLiveQubits`! -/
def runLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : RecycledTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.Transcript :=
  probBindSigma
    (P.stage1Law U hU U_H hU_H V_suf hV_suf)
    (fun runs =>
      let copyState : MState (QubitVec (n + 1)) :=
        liftFlagState (mixMState p_suf fun s =>
          partialTraceAncilla (MState.pure
            (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf (P.rOf runs) s)))
      (P.stage2CostedOf runs).transcriptLaw (AdaptiveBatchProtocol.iidSupply copyState))

/-- Ideal-Stage-1 comparison law (exact QPE in Stage 1, same Stage 2 `CostedBatchProtocol` on
    `ampSuffixState`). -/
def idealLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : RecycledTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.Transcript :=
  probBindSigma
    (if P.runStage1 then qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n))
     else ProbDistribution.constant (fun _ => ⟨0, Nat.two_pow_pos P.m_bits⟩))
    (fun runs =>
      (P.stage2CostedOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs)
            (unitaryMulKet U hU (zeroQubitKet n)))))

/-! ### Structural Agreement, Initial-Prep Accounting, Joint Peak Width & Uniform TV Discharge -/

/-- `runStage1` ALWAYS agrees with whether Stage 1 oracle calls are executed! -/
theorem runStage1_iff_stage1OracleCalls_pos (P : RecycledTwoStageProtocol sk n a_H Out) :
    P.runStage1 = true ↔ 0 < P.stage1OracleCalls := by
  unfold stage1OracleCalls
  cases P.runStage1
  · simp
  · simp only [↓reduceIte, true_iff]
    have h1 : 1 ≤ 2 * P.k_med + 1 := by omega
    have h2 : 2 ≤ 2 + 6 * (2 ^ P.m_bits - 1) := by omega
    exact Nat.mul_pos h1 (by omega)

/-- `runStage1` ALWAYS agrees with whether Stage 1 live qubits are allocated! -/
theorem runStage1_iff_stage1LiveQubits_pos (P : RecycledTwoStageProtocol sk n a_H Out) :
    P.runStage1 = true ↔ 0 < P.stage1LiveQubits := by
  unfold stage1LiveQubits
  cases P.runStage1 <;> simp

/-- Initial state preparation (`2` calls per repetition) is explicitly charged on EVERY repetition. -/
theorem stage1OracleCalls_eq_init_add_grover (P : RecycledTwoStageProtocol sk n a_H Out) :
    P.stage1OracleCalls =
      P.stage1InitialPrepCalls +
        if P.runStage1 then 6 * (2 * P.k_med + 1) * (2 ^ P.m_bits - 1) else 0 := by
  unfold stage1OracleCalls stage1InitialPrepCalls
  cases P.runStage1
  · simp
  · simp only [↓reduceIte]; ring

/-- Stage 1 recycled live width ALWAYS obeys `stage1LiveQubits ≤ 2 * (n + 1) + a_H`! -/
theorem stage1LiveQubits_le_pair_cap (P : RecycledTwoStageProtocol sk n a_H Out) :
    P.stage1LiveQubits ≤ 2 * (n + 1) + a_H := by
  unfold stage1LiveQubits
  cases P.runStage1
  · simp
  · simp; omega

/-- **Joint Stage 1 + Stage 2 Peak-Width Theorem:**
    Whenever Stage 2 tomography uses at most `2 * (n + 1)` live qubits, the peak live width
    across **BOTH** Stage 1 AND Stage 2 is at most `2 * (n + 1) + a_H`! -/
theorem peakLiveQubits_le_pair_cap (P : RecycledTwoStageProtocol sk n a_H Out) (τ : P.Transcript)
    (h2 : (P.stage2CostedOf τ.1).transcriptPeakQubits τ.2 ≤ 2 * (n + 1)) :
    P.peakLiveQubits τ ≤ 2 * (n + 1) + a_H := by
  unfold peakLiveQubits stage2LiveQubits
  exact max_le P.stage1LiveQubits_le_pair_cap (by omega)

/-- Exact zero-query early-return protocol (`runStage1 = false`, 0 oracle calls, 0 gates). -/
def constZero (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out) (bitOps0 : ℕ) :
    RecycledTwoStageProtocol sk n a_H Out where
  m_bits := 0
  k_med := 0
  p_qft := 1
  hp_qft := le_rfl
  runStage1 := false
  hrunStage1_false := fun _ => ⟨rfl, rfl⟩
  stage1BitOps := bitOps0
  rOf := fun _ => 0
  batchOf := fun _ => 0
  prepBitOpsPerCopyOf := fun _ => 0
  stage2CostedOf := fun _ => .halt z₀ 0 0

lemma constZero_actualOracleCalls (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type}
    (z₀ : Out) (bitOps0 : ℕ) (τ : (constZero sk n a_H z₀ bitOps0).Transcript) :
    (constZero sk n a_H z₀ bitOps0).actualOracleCalls τ = 0 := by
  rcases τ with ⟨_, t⟩; cases t; rfl

lemma constZero_peakLiveQubits (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type}
    (z₀ : Out) (bitOps0 : ℕ) (τ : (constZero sk n a_H z₀ bitOps0).Transcript) :
    (constZero sk n a_H z₀ bitOps0).peakLiveQubits τ = a_H := by
  rcases τ with ⟨_, t⟩; cases t
  simp [peakLiveQubits, stage1LiveQubits, stage2LiveQubits, constZero,
    CostedBatchProtocol.transcriptPeakQubits]

lemma constZero_output (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type}
    (z₀ : Out) (bitOps0 : ℕ) (τ : (constZero sk n a_H z₀ bitOps0).Transcript) :
    (constZero sk n a_H z₀ bitOps0).output τ = z₀ := by
  rcases τ with ⟨_, t⟩; cases t; rfl

/-- **Uniform TV Discharge for `RecycledTwoStageProtocol`:**
    Because Stage 2 uses exact `stage2CopyPrepProg` + `partialTraceAncilla` (`= ampSuffixState`
    identically!) and Stage 1 uses 1-qubit SK recycled QPE (`≤ (2 * k_med + 1) * m_bits * 2^(-p_qft)`),
    `tvDist (P.runLaw ...) (P.idealLaw ...) ≤ (2 * k_med + 1) * m_bits * 2^(-p_qft)` uniformly! -/
theorem tvDist_runLaw_idealLaw_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : RecycledTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tvDist (P.runLaw U hU U_H hU_H p_suf V_suf hV_suf)
           (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) ≤
      if P.runStage1 then (((2 * P.k_med + 1) * P.m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) else 0 := by
  have hst2_eq : ∀ runs : P.CalRuns,
      (liftFlagState (mixMState p_suf fun s =>
        partialTraceAncilla (MState.pure
          (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf (P.rOf runs) s)))) =
      ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n)) :=
    fun runs => stage2CopyPrep_mix_eq_ampSuffixState U hU U_H hU_H p_suf V_suf hV_suf (P.rOf runs)
  have hbound : tvDist (P.runLaw U hU U_H hU_H p_suf V_suf hV_suf)
      (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) ≤
      (if P.runStage1 then (((2 * P.k_med + 1) * P.m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) else 0) + 0 := by
    unfold runLaw idealLaw
    refine WUP.Foundations.tvDist_probBindSigma_le_add
      (p₁ := P.stage1Law U hU U_H hU_H V_suf hV_suf)
      (p₂ := if P.runStage1 then qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n))
             else ProbDistribution.constant (fun _ => ⟨0, Nat.two_pow_pos P.m_bits⟩))
      (K₁ := fun runs =>
        let copyState : MState (QubitVec (n + 1)) :=
          liftFlagState (mixMState p_suf fun s =>
            partialTraceAncilla (MState.pure
              (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf (P.rOf runs) s)))
        (P.stage2CostedOf runs).transcriptLaw (AdaptiveBatchProtocol.iidSupply copyState))
      (K₂ := fun runs =>
        (P.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply
            (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs)
              (unitaryMulKet U hU (zeroQubitKet n)))))
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ (fun runs => ?_)
    · unfold stage1Law
      cases hr : P.runStage1
      · simp [tvDist]
      · simp only [↓reduceIte]
        exact tvDist_recycledCompiledQpeCalDist_le sk P.m_bits P.k_med P.p_qft P.hp_qft
          U hU U_H hU_H V_suf hV_suf
    · rw [hst2_eq runs]
      simp [tvDist]
  linarith

end RecycledTwoStageProtocol

/-! ### Regression R5 & Item 09 Concrete Acceptance Tests -/

/-- Single-qubit Pauli `Z` as a `HermitianMat (QubitVec 1) ℂ` (`‖Z‖ ≤ 1`, `Z` unitary). -/
def pauliZ1QubitHerm : HermitianMat (QubitVec 1) ℂ :=
  pauliHerm (fun _ : Fin 1 => Pauli1.Z)

/-- Zero-ancilla exact block encoding of `Z` on `QubitVec 0 × QubitVec 1`. -/
def pauliZ1ZeroAncBE : Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ :=
  unitaryZeroAncBlockEnc pauliZ1QubitHerm.mat

lemma pauliZ1ZeroAncBE_isBlockEncoding :
    IsBlockEncoding pauliZ1ZeroAncBE (((1⁻¹ : ℝ) : ℂ) • pauliZ1QubitHerm.mat) 1 0 := by
  have hsq : pauliZ1QubitHerm.mat * pauliZ1QubitHerm.mat = 1 := by
    change pauliMat (fun _ : Fin 1 => Pauli1.Z) * pauliMat (fun _ : Fin 1 => Pauli1.Z) = 1
    exact pauliMat_sq_one _
  simpa only [pauliZ1ZeroAncBE, inv_one, Complex.ofReal_one, one_smul] using
    unitaryZeroAncBlockEnc_isBlockEncoding pauliZ1QubitHerm hsq

/-- **Concrete Regression Theorem R5 (`n = 1, a_H = 0, H = U_H = Z, λ = β = 1, T = ε = 1/2, δ = 1/4`):**
    1. Reproduces R5's exact failure numbers for the old simultaneous-QPE design:
       `L = 1`, `A = 2`, `m_bits = Nat.clog 2 (Nat.ceil (8192 * 2)) = 14`, old Stage 1 width
       `1 + 0 + 14 = 15 > 4 = 2 * (1 + 1) + 0`.
    2. Instantiates our 1-qubit recycled `RecycledTwoStageProtocol` at these exact parameters
       (with `M = 2` Pauli list `(X, Z)`, tied row `[1/2, 1/2]` of norm `1`, identity suffixes):
       - `runStage1 = true` agrees with `0 < stage1OracleCalls` and `0 < stage1LiveQubits`;
       - **Recycled Stage 1 width = `2 ≤ 4`** (replacing 15 qubits!);
       - **Stage 2 pair width ≤ `4`**;
       - **Joint peak width over BOTH stages: `∀ τ, peakLiveQubits τ ≤ 2 * (1 + 1) + 0 = 4`**;
       - Initial state preparation (`2 * (2 * k_med + 1) = 18` calls for `k_med = 4`) is
         explicitly charged inside `stage1OracleCalls = 9 * (2 + 6 * (2^14 - 1)) = 884694`! -/
theorem regression_R5_pair_width_cap :
    let n : ℕ := 1
    let a_H : ℕ := 0
    let lamH : ℝ := 1
    let β : ℝ := 1
    let T : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    let L : ℝ := lamH * T / ε
    let A : ℝ := 2 * β * L
    let m_bits : ℕ := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med : ℕ := Nat.clog 2 (Nat.ceil (4 / δ))
    L = 1 ∧ A = 2 ∧ m_bits = 14 ∧ k_med = 4 ∧
    (n + a_H + m_bits = 15 ∧ 2 * (n + 1) + a_H = 4 ∧ 4 < 15) ∧
    ∃ P : RecycledTwoStageProtocol solovayKitaevInstance n a_H (Fin 1 → ℝ),
      P.runStage1 = true ∧
      P.m_bits = 14 ∧
      P.k_med = 4 ∧
      P.stage1LiveQubits = 2 ∧
      P.stage1InitialPrepCalls = 18 ∧
      P.stage1OracleCalls = 18 + 6 * 9 * (2 ^ 14 - 1) ∧
      (∀ τ : P.Transcript,
        P.batchSize τ ≤ 2 ∧
        P.stage2LiveQubits τ ≤ 4 ∧
        P.peakLiveQubits τ ≤ 2 * (n + 1) + a_H) := by
  intro n a_H lamH β T ε δ L A m_bits k_med
  have hL : L = 1 := by dsimp only [L, lamH, T, ε]; norm_num
  have hA : A = 2 := by dsimp only [A, β]; rw [hL]; norm_num
  have hm : m_bits = 14 := by
    dsimp only [m_bits]; rw [hA]
    have h1 : (8192 * (2 : ℝ)) = ((2 ^ 14 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; norm_num
    rw [h1, Nat.ceil_natCast, Nat.clog_pow 2 14 (by norm_num)]
  have hk : k_med = 4 := by
    dsimp only [k_med, δ]
    have h1 : (4 / (1 / 4 : ℝ)) = ((2 ^ 4 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; norm_num
    rw [h1, Nat.ceil_natCast, Nat.clog_pow 2 4 (by norm_num)]
  let P_list : Fin 2 → PauliString 2 := ![fun i => if i = 0 then .Y else .X, fun i => if i = 0 then .Y else .Z]
  let w := pauliTomoCompiledFullOracle solovayKitaevInstance
  rcases w.estimateCompiledFull 2 2 le_rfl P_list (1 / 4) (1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨B_t, rawProt, hB_le, _, hpk_le, _, _⟩
  let mappedProt : CostedBatchProtocol (QubitVec 2) (Fin 1 → ℝ) B_t :=
    CostedBatchProtocol.costedMap (fun est _ => (1 / 2) * est 0 + (1 / 2) * est 1) 64 0 rawProt
  let P_rec : RecycledTwoStageProtocol solovayKitaevInstance 1 0 (Fin 1 → ℝ) :=
    { m_bits := 14
      k_med := 4
      p_qft := 20
      hp_qft := by omega
      runStage1 := true
      hrunStage1_false := fun h => Bool.noConfusion h
      stage1BitOps := 0
      rOf := fun _ => 1
      batchOf := fun _ => B_t
      prepBitOpsPerCopyOf := fun _ => 1
      stage2CostedOf := fun _ => mappedProt }
  refine ⟨hL, hA, hm, hk, ⟨by rw [hm]; rfl, rfl, by decide⟩, P_rec, rfl, rfl, rfl, rfl, rfl,
    ?_, fun τ => ?_⟩
  · unfold RecycledTwoStageProtocol.stage1OracleCalls
    dsimp only [P_rec]
    simp only [↓reduceIte]
    generalize (2 ^ 14 - 1) = x
    ring
  have hpk : mappedProt.transcriptPeakQubits τ.2 ≤ 4 := by
    have h := CostedBatchProtocol.costedMap_transcriptPeakQubits_le
      (fun est (_ : Fin 1) => (1 / 2) * est 0 + (1 / 2) * est 1) 64 0 rawProt hpk_le τ.2
    simpa using h
  refine ⟨hB_le, ?_, ?_⟩
  · change mappedProt.transcriptPeakQubits τ.2 + 0 ≤ 4; omega
  · exact P_rec.peakLiveQubits_le_pair_cap τ hpk

/-- **Item 09 Acceptance Check 1 — Early Exit (`A ≤ 1`):**
    `runStage1 = false`, `0` Stage 1 oracle calls, `0` total oracle calls, `peakLiveQubits ≤ 4`,
    and exact output `0`! -/
theorem acceptance_item09_early_exit :
    let P0 := RecycledTwoStageProtocol.constZero solovayKitaevInstance 1 0 (fun _ : Fin 1 => (0 : ℝ)) 32
    P0.runStage1 = false ∧
    P0.stage1OracleCalls = 0 ∧
    P0.stage1LiveQubits = 0 ∧
    (∀ τ : P0.Transcript,
      P0.actualOracleCalls τ = 0 ∧
      P0.peakLiveQubits τ ≤ 4 ∧
      P0.output τ 0 = 0) := by
  intro P0
  refine ⟨rfl, rfl, rfl, fun τ => ⟨?_, ?_, ?_⟩⟩
  · exact RecycledTwoStageProtocol.constZero_actualOracleCalls _ 1 0 _ 32 τ
  · rw [RecycledTwoStageProtocol.constZero_peakLiveQubits]; omega
  · exact congrFun (RecycledTwoStageProtocol.constZero_output _ 1 0 _ 32 τ) 0

/-- **Item 09 Acceptance Check 2 — Zero Residual (`Δ_H = 0`, `H = Z`, `U = I`, `ψ = |0⟩`):**
    1. Residual norm `Δ_H = 0`, so every directional derivative vanishes;
    2. Our 1-qubit recycled Griffiths–Niu QPE puts exact probability `1` on outcome `0`
       (`recycledIdealSingleQpeDist m 1 ... 0 = 1`), triggering early stop with 0 Stage 2 copies! -/
theorem acceptance_item09_zero_residual (m : ℕ) :
    let U : Matrix (QubitVec 1) (QubitVec 1) ℂ := 1
    let hU : U ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := Submonoid.one_mem _
    let ψ := unitaryMulKet U hU (zeroQubitKet 1)
    let E := (MState.pure ψ).exp_val pauliZ1QubitHerm
    let Δ := vecNorm ((pauliZ1QubitHerm.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    Δ = 0 ∧
    (recycledIdealSingleQpeDist m U hU pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1
      (fun _ : Fin 1 => (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ)) (fun _ => Submonoid.one_mem _)
      ⟨0, Nat.two_pow_pos m⟩ : ℝ) = 1 := by
  intro U hU ψ E Δ
  have hψ_eq : ψ = zeroQubitKet 1 := by
    apply Ket.ext; intro x; simp [ψ, unitaryMulKet, U]
  have hZ0 : pauliZ1QubitHerm.mat *ᵥ ψ.vec = ψ.vec := by
    rw [hψ_eq]
    funext x
    simp only [pauliZ1QubitHerm, pauliHerm_mat, pauliMat, Matrix.mulVec, dotProduct,
      zeroQubitKet_vec]
    rw [Finset.sum_eq_single (0 : QubitVec 1)]
    · by_cases hx : x = 0
      · subst hx; simp [pauli1Mat, Qubit.Z]
      · have hx1 : x 0 = 1 := by
          have hne : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i; exact h0)
          generalize hb : x 0 = b at hne ⊢
          fin_cases b <;> simp_all
        simp [hx, hx1, pauli1Mat, Qubit.Z]
    · intro y _ hy; simp [hy]
    · simp
  have hE1 : E = 1 := by
    dsimp only [E]
    rw [pure_exp_val_eq_vecInner_re, hZ0, vecInner_self_eq_ofReal, vecNormSq_ket, Complex.ofReal_one,
      Complex.one_re]
  have hΔ0 : Δ = 0 := by
    dsimp only [Δ]
    rw [hE1, Complex.ofReal_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hZ0, sub_self]
    simp [vecNorm, vecNormSq]
  refine ⟨hΔ0, ?_⟩
  rw [recycledIdealSingleQpeDist_eq_qpe]
  -- For `Δ = 0`, `G^x w = w` for all `x`, so QPE Fejér kernel puts probability 1 on `y = 0`!
  have hAA := grover_residual_aa_identity pauliZ1QubitHerm (by norm_num : (0 : ℝ) < 1)
    pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding ψ
  have hPw0 : vecNorm (residualProj (QubitVec 0) (QubitVec 1) ψ *ᵥ
      (pauliZ1ZeroAncBE *ᵥ cleanStateVec (a := QubitVec 0) ψ)) = 0 := by
    have h1 := hAA.2.1.2.1
    rw [div_one] at h1
    exact h1.trans hΔ0
  set w := pauliZ1ZeroAncBE *ᵥ cleanStateVec (a := QubitVec 0) ψ
  have hw : vecNormSq w = 1 := by
    rw [vecNormSq_unitary_mulVec pauliZ1ZeroAncBE_isBlockEncoding.1, cleanStateVec_normSq]
  have hrot := grover_2d_rotation_and_eigen w hw (residualProj (QubitVec 0) (QubitVec 1) ψ)
    (residualProj_herm ψ) (residualProj_sq ψ)
  have hpow : ∀ x : ℕ,
      (groverResidualOp pauliZ1ZeroAncBE ψ ^ x) *ᵥ w =
        Complex.exp ((2 * Real.pi * (x : ℝ) * (0 : ℝ) : ℝ) * Complex.I) • w +
        Complex.exp (-(2 * Real.pi * (x : ℝ) * (0 : ℝ) : ℝ) * Complex.I) • (0 : QubitVec 0 × QubitVec 1 → ℂ) := by
    intro x
    simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      smul_zero, add_zero]
    exact (hrot.2.1 x).2.1 hPw0
  have hborn := qpe_born_eq_fejer (groverResidualOp pauliZ1ZeroAncBE ψ)
    (groverResidualOp_unitary pauliZ1ZeroAncBE_isBlockEncoding.1 ψ)
    w hw (2 ^ m) (Nat.two_pow_pos m) 0 w 0 (vecInner_zero_right w) hpow ⟨0, Nat.two_pow_pos m⟩
  rw [hborn, hw, show vecNormSq (0 : QubitVec 0 × QubitVec 1 → ℂ) = 0 by simp [vecNormSq],
    zero_mul, add_zero, one_mul]
  unfold fejerKernel
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  have hpos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos m).ne'
  rw [div_self hpos, one_pow]

/-- **Item 09 Acceptance Check 3 — Highest Amplification Power & Nontrivial Suffixes:**
    At `A = 4`, maximum odd amplification power `k = 11 < 3 * 4` (`r = 5`), with nontrivial
    1-qubit suffixes `V_0 = I, V_1 = Z` (`V_1 ≠ 1`), `stage2CopyPrepProg 1 0 5 s` uses
    EXACTLY `6 * 5 + 3 = 33` oracle calls (explicitly including `callInvSuffix s`) and prepares
    the exact nontrivial suffix-conjugated state `(I_2 ⊗ V_s†) σ_5 (I_2 ⊗ V_s)`! -/
theorem acceptance_item09_highest_amp_and_nontrivial_suffix :
    let V_suf : Fin 2 → Matrix (QubitVec 1) (QubitVec 1) ℂ :=
      ![1, pauliZ1QubitHerm.mat]
    have hV_suf : ∀ s : Fin 2, V_suf s ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := fun s => by
      fin_cases s
      · exact Submonoid.one_mem _
      · exact pauliMat_unitary _
    V_suf 1 ≠ 1 ∧
    (2 * 5 + 1 < 3 * 4) ∧
    (∀ s : Fin 2, gradProgOracleCalls (stage2CopyPrepProg 1 0 5 s) = 33) ∧
    (∀ (U : Matrix (QubitVec 1) (QubitVec 1) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec 1) ℂ) (s : Fin 2),
      (stage2CopyPrepKet U hU pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1 V_suf hV_suf 5 s).vec =
        ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ ((1 : Matrix (QubitVec 0) (QubitVec 0) ℂ) ⊗ₖ (V_suf s)ᴴ)) *ᵥ
          (residualFlagAmpKet pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1
            (unitaryMulKet U hU (zeroQubitKet 1)) 5).vec) := by
  intro V_suf hV_suf
  refine ⟨?_, by omega, fun s => stage2CopyPrepProg_oracleCalls 1 0 5 s,
    fun U hU s => stage2CopyPrepKet_vec U hU pauliZ1ZeroAncBE pauliZ1ZeroAncBE_isBlockEncoding.1 V_suf hV_suf 5 s⟩
  intro h1
  have hent := congrFun₂ h1 (fun _ : Fin 1 => (1 : Qubit)) (fun _ : Fin 1 => (1 : Qubit))
  simp [V_suf, pauliZ1QubitHerm, pauliHerm_mat, pauliMat, pauli1Mat, Qubit.Z] at hent
  norm_num at hent

end RecycledTwoStageAndR5

end WUP.ADAPTGradients
