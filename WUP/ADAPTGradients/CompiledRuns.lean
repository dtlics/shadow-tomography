import WUP.Foundations
import WUP.Foundations.CompiledProtocol
import WUP.GeneralTomography.GatesCore
import WUP.GeneralTomography.CompiledMain
import WUP.PauliTomography.CompiledRuntime
import WUP.ADAPTGradients.ResidualAmp
import WUP.ADAPTGradients.Extensions
import WUP.ADAPTGradients.CompiledStage1

/-!
# Concrete Compiled Corollary L.1 Gradient Runs & Executed Runtime (`WUP.ADAPTGradients.CompiledRuns`)

Closes **Gap 4 (Corollary L.1 Concrete Compiled Gradient Runs & Actual Executed Work,
`app_extensions.tex:189–260`)** with **ZERO undischarged TV hypotheses** and **ZERO disconnected
`workOps` existentials**:

1. **`CostedBatchProtocol`-Backed Compiled Tomography Interfaces:**
   - `PauliTomoCompiledFullOracle sk` (Pauli pair-query `CostedBatchProtocol` with actual
     `transcriptCopies`, `transcriptPeakQubits ≤ 2 * n`, `transcriptWork ≤ poly(n, M, 1/ε, log(1/δ))`,
     and unconditional Born-rule accuracy `≥ 1 - δ` for every `ρ`).
   - `GeneralTomoCompiledFullOracle sk` (General retained-batch and fresh-batch
     `CostedBatchProtocol`s with actual `transcriptCopies`, `transcriptPeakQubits`,
     `transcriptWork ≤ poly(n, M, S, 1/ε, log(1/δ))`, and unconditional Born-rule accuracy `≥ 1 - δ`
     for every `ρ`).
2. **`CompiledTwoStageGradProtocol sk n a_H Out`:**
   Concrete two-stage compiled gradient protocol tying together:
   - **Stage 1 (`compiledQpeCalDist`):** actual Born-rule computational-basis measurement of the
     `SolovayKitaevSpec`-compiled inverse QFT (`compiledInvQFTWord sk m_bits p_qft hp_qft`) on the
     controlled-Grover state across `2 * k_med + 1` runs, charging actual executed
     `stage1Gates` (literally including `(compiledInvQFTWord ...).length`), `stage1OracleCalls`,
     `stage1BitOps`, and `stage1LiveQubits = m_bits + a_H + n`.
   - **Stage 2 (`stage2CostedOf` on `compiledAmpSuffixState`):** for each Stage 1 outcome `runs`,
     runs a concrete compiled `CostedBatchProtocol (QubitVec (n + 1)) Out (batchOf runs)` (with
     tied-gradient combination bit-ops charged via `CostedBatchProtocol.costedMap`) on i.i.d. copies
     of the `pSufBitsOf runs`-bit rounded dyadic suffix-amplified state `compiledAmpSuffixState`.
   - **Exact Executed Transcript Work (`actualWork τ`):** sums `actualGates τ + actualOracleCalls τ +
     actualBitOps τ` across Stage 1 QPE, Stage 2 state-prep & suffix sampling, Stage 2 compiled
     tomography `transcriptWork τ.2`, and Stage 2 classical tied-gradient combination.
3. **Uniform TV Discharge (`compiledRunLaw_tvDist_le`):**
   Proves `tvDist (P.compiledRunLaw ... ψ) (P.idealStage1AndStateLaw ... ψ) ≤ ε₁ + ε₂` uniformly
   for EVERY `ψ : Ket (QubitVec n)` via `WUP.Foundations.tvDist_probBindSigma_le_add`,
   `tvDist_compiledQpeCalDist_le`, and `compiledAmpSuffixState_protocol_tvDist_le`.
4. **Full Compiled Corollary L.1 Drivers (ZERO undischarged TV hypotheses, ZERO disconnected `workOps`):**
   - Parametric (`_of_tomo`): `cor_adapt_uccsd_compiled_full_of_tomo`,
     `cor_adapt_uccsd_compiled_general_fresh_full_of_tomo`,
     `cor_adapt_uccsd_compiled_general_retained_full_of_tomo`,
     `cor_adapt_uccsd_compiled_general_full_of_tomo`.
   - **Unconditional Headlines (under `SolovayKitaevSpec` ONLY — ZERO tomography oracles!):**
     - `pauliTomoCompiledFullOracle`, **`cor_adapt_uccsd_compiled_full`** (Pauli pair-query branch,
       wired from `WUP.PauliTomography.pauliTomoCompiledFullWitness`).
     - `generalTomoCompiledFullOracle`, `cor_adapt_uccsd_compiled_general_fresh_full`,
       `cor_adapt_uccsd_compiled_general_retained_full`, **`cor_adapt_uccsd_compiled_general_full`**
       (General fresh-batch & retained-batch branches, wired from
       `WUP.GeneralTomography.thm_general_tomo_compiled_full_witness`).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: `CostedBatchProtocol`-Backed Compiled Tomography Interfaces -/

section CompiledFullInterfaces

/-- Upgraded Main Theorem 1 compiled interface backed by a genuine `CostedBatchProtocol`,
    carrying actual per-transcript executed `transcriptWork`, `transcriptPeakQubits ≤ 2 * n`,
    and unconditional Born-rule accuracy `≥ 1 - δ` for every `ρ` (zero TV hypotheses). -/
structure PauliTomoCompiledFullOracle (sk : SolovayKitaevSpec) : Type 1 where
  constC : ℝ
  constC_pos : 0 < constC
  polyDeg : ℕ
  timeConst : ℝ
  timeConst_pos : 0 < timeConst
  estimateCompiledFull :
    ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      let d₀ : ℕ := (pauliCommMatrix P).rank / 2
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        B ≤ 2 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)

/-- Upgraded Main Theorem 2 compiled interface backed by genuine `CostedBatchProtocol`s for BOTH
    retained-batch and fresh-batch branches, carrying actual per-transcript executed
    `transcriptWork`, `transcriptPeakQubits`, and unconditional Born-rule accuracy `≥ 1 - δ`
    for every `ρ` (zero TV hypotheses). -/
structure GeneralTomoCompiledFullOracle (sk : SolovayKitaevSpec) : Type 1 where
  constC : ℝ
  constC_pos : 0 < constC
  polyDeg : ℕ
  timeConst : ℝ
  timeConst_pos : 0 < timeConst
  estimateRetainedCompiledFull :
    ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)
  estimateFreshCompiledFull :
    ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptPeakQubits τ : ℝ) ≤
            constC * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            timeConst * ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)

end CompiledFullInterfaces

/-! ## Section 2: Concrete Compiled Two-Stage Gradient Protocol & Uniform TV Discharge -/

section CompiledTwoStageProtocol

/-- Concrete compiled two-stage residual-amplified gradient protocol:
    - Stage 1 runs the `SolovayKitaevSpec`-compiled inverse QFT (`compiledInvQFTWord`) on the
      controlled-Grover QPE register across `2 * k_med + 1` runs (`compiledQpeCalDist`),
      or skips Stage 1 entirely (`runStage1 = false`) for zero-query early returns.
    - Stage 2 executes a genuine compiled `CostedBatchProtocol` (`stage2CostedOf runs`) on i.i.d.
      copies of the `pSufBitsOf runs`-bit rounded dyadic suffix-amplified state
      (`compiledAmpSuffixState`).
    - Every executed quantum gate, oracle call, classical bit-operation, and live qubit is
      accounted structurally along every transcript `τ` (`actualWork τ`, `totalQueries τ`,
      `stage1LiveQubits`, `stage2LiveQubits τ`, `peakLiveQubits τ`). -/
structure CompiledTwoStageGradProtocol (sk : SolovayKitaevSpec) (n a_H : ℕ) (Out : Type) : Type 1 where
  m_bits : ℕ
  k_med : ℕ
  p_qft : ℕ
  hp_qft : 1 ≤ p_qft
  runStage1 : Bool
  stage1BitOps : ℕ
  rOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  pSufBitsOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  batchOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  prepBitOpsPerCopyOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  stage2CostedOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) →
    CostedBatchProtocol (QubitVec (n + 1)) Out (batchOf runs)

namespace CompiledTwoStageGradProtocol

variable {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}

abbrev CalRuns (P : CompiledTwoStageGradProtocol sk n a_H Out) : Type :=
  Fin (2 * P.k_med + 1) → Fin (2 ^ P.m_bits)

abbrev Transcript (P : CompiledTwoStageGradProtocol sk n a_H Out) : Type :=
  Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript

instance instFintypeTranscript (P : CompiledTwoStageGradProtocol sk n a_H Out) :
    Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

instance instDecidableEqTranscript (P : CompiledTwoStageGradProtocol sk n a_H Out) :
    DecidableEq P.Transcript :=
  inferInstanceAs (DecidableEq (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

/-- Stage 1 controlled-Grover oracle queries (`U_H`, `U_H†`, `U_ψ`, `U_ψ†`). -/
def calQueries (P : CompiledTwoStageGradProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then 4 * ((2 * P.k_med + 1) * (2 ^ P.m_bits - 1)) else 0

/-- Stage 1 executed Clifford+T gates across all `2 * k_med + 1` QPE runs, directly charging
    `(compiledInvQFTWord sk P.m_bits P.p_qft P.hp_qft).length` plus initial Hadamards and
    controlled-reflection gates on `n + a_H + 1` qubits. -/
def stage1Gates (P : CompiledTwoStageGradProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then
    (2 * P.k_med + 1) *
      (P.m_bits + (compiledInvQFTWord sk P.m_bits P.p_qft P.hp_qft).length +
        4 * (2 ^ P.m_bits - 1) * (n + a_H + 1))
  else 0

/-- Stage 1 executed oracle calls (= `calQueries`). -/
def stage1OracleCalls (P : CompiledTwoStageGradProtocol sk n a_H Out) : ℕ :=
  P.calQueries

/-- Stage 1 simultaneously live qubits (`m_bits` QPE phase qubits + `a_H` ancillas + `n` system). -/
def stage1LiveQubits (P : CompiledTwoStageGradProtocol sk n a_H Out) : ℕ :=
  if P.runStage1 then P.m_bits + a_H + n else 0

/-- Stage 2 per-copy state-preparation quantum gates (`1` flag gate + `2 * r + 1` Grover
    reflection/control rounds on `n + a_H + 1` qubits). -/
def prepGatesPerCopyOf (P : CompiledTwoStageGradProtocol sk n a_H Out) (runs : P.CalRuns) : ℕ :=
  1 + 4 * (2 * P.rOf runs + 1) * (n + a_H + 1)

/-- Stage 2 per-copy state-preparation oracle calls (`4 * (2 * r + 1)` calls to `U_H`/`U_ψ`
    plus `1` suffix unitary `V_suf s` call). -/
def prepOraclesPerCopyOf (P : CompiledTwoStageGradProtocol sk n a_H Out) (runs : P.CalRuns) : ℕ :=
  4 * (2 * P.rOf runs + 1) + 1

/-- Total `U_H`/`U_ψ` coherent queries along transcript `τ` (matching `TwoStageGradProtocol.totalQueries`). -/
def totalQueries (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.calQueries + 4 * (2 * P.rOf τ.1 + 1) * (P.stage2CostedOf τ.1).transcriptCopies τ.2

/-- Total executed quantum gates along transcript `τ` (Stage 1 + Stage 2 state prep + Stage 2 tomo). -/
def actualGates (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1Gates + P.prepGatesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptGates τ.2

/-- Total executed oracle/block-encoding calls along transcript `τ`. -/
def actualOracleCalls (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1OracleCalls + P.prepOraclesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptOracleCalls τ.2

/-- Total executed classical bit-operations along transcript `τ` (Stage 1 SK + median + Stage 2
    suffix-CDF sampling + Stage 2 tomography & tied-gradient post-processing). -/
def actualBitOps (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1BitOps + P.prepBitOpsPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptBitOps τ.2

/-- Total executed work (`actualGates + actualOracleCalls + actualBitOps`) along transcript `τ`. -/
def actualWork (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.actualGates τ + P.actualOracleCalls τ + P.actualBitOps τ

lemma actualWork_eq (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) :
    P.actualWork τ =
      (P.stage1Gates + P.stage1OracleCalls + P.stage1BitOps) +
      (P.prepGatesPerCopyOf τ.1 + P.prepOraclesPerCopyOf τ.1 + P.prepBitOpsPerCopyOf τ.1) *
        (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
      (P.stage2CostedOf τ.1).transcriptWork τ.2 := by
  unfold actualWork actualGates actualOracleCalls actualBitOps CostedBatchProtocol.transcriptWork
  ring

/-- Stage 2 batch size executed along transcript `τ`. -/
def batchSize (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.batchOf τ.1

/-- Stage 2 peak simultaneously live qubits along transcript `τ` (tomography peak qubits + `a_H`
    block-encoding ancillas for amplified-suffix preparation). -/
def stage2LiveQubits (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  (P.stage2CostedOf τ.1).transcriptPeakQubits τ.2 + a_H

/-- Peak simultaneously live qubits across Stage 1 and Stage 2 along transcript `τ`. -/
def peakLiveQubits (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : ℕ :=
  max P.stage1LiveQubits (P.stage2LiveQubits τ)

/-- Classical gradient output emitted along transcript `τ`. -/
def output (P : CompiledTwoStageGradProtocol sk n a_H Out) (τ : P.Transcript) : Out :=
  (P.stage2CostedOf τ.1).transcriptOut τ.2

/-- Exact Born-rule transcript distribution of the **compiled** two-stage execution on trial state `ψ`,
    running `compiledQpeCalDist` (Clifford+T inverse QFT) in Stage 1 and the compiled
    `CostedBatchProtocol` `stage2CostedOf runs` on i.i.d. copies of the finite-precision dyadic
    amplified suffix state `compiledAmpSuffixState` in Stage 2. -/
def compiledRunLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : CompiledTwoStageGradProtocol sk n a_H Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) : ProbDistribution P.Transcript :=
  probBindSigma
    (compiledQpeCalDist sk U_H hU_H P.m_bits P.k_med P.p_qft P.hp_qft ψ)
    (fun runs => (P.stage2CostedOf runs).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply
        (compiledAmpSuffixState U_H hU_H p_suf (P.pSufBitsOf runs) V_suf hV_suf (P.rOf runs) ψ)))

/-- Intermediate hybrid distribution with exact Stage 1 QPE (`qpeCalDist`) and exact suffix state
    (`ampSuffixState`), executing the same compiled Stage 2 `CostedBatchProtocol`. -/
def idealStage1AndStateLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : CompiledTwoStageGradProtocol sk n a_H Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) : ProbDistribution P.Transcript :=
  probBindSigma
    (qpeCalDist U_H hU_H P.m_bits P.k_med ψ)
    (fun runs => (P.stage2CostedOf runs).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply
        (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) ψ)))

/-- Exact erasure to `TwoStageGradProtocol`. -/
def toTwoStageGradProtocol (P : CompiledTwoStageGradProtocol sk n a_H Out) :
    TwoStageGradProtocol n Out where
  m_bits := P.m_bits
  k_med := P.k_med
  rOf := P.rOf
  batchOf := P.batchOf
  liveQubitsOf := fun _ => P.stage1LiveQubits
  protOf := fun runs => (P.stage2CostedOf runs).toProtocol

/-- Zero-query, zero-work early-return compiled protocol emitting constant output `z₀`. -/
def constZero (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out) :
    CompiledTwoStageGradProtocol sk n a_H Out where
  m_bits := 0
  k_med := 0
  p_qft := 1
  hp_qft := le_rfl
  runStage1 := false
  stage1BitOps := 0
  rOf := fun _ => 0
  pSufBitsOf := fun _ => 1
  batchOf := fun _ => 0
  prepBitOpsPerCopyOf := fun _ => 0
  stage2CostedOf := fun _ => .halt z₀ 0 0

lemma constZero_totalQueries (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out)
    (τ : (constZero sk n a_H z₀).Transcript) :
    (constZero sk n a_H z₀).totalQueries τ = 0 := by
  rcases τ with ⟨_, t⟩
  cases t
  rfl

lemma constZero_actualWork (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out)
    (τ : (constZero sk n a_H z₀).Transcript) :
    (constZero sk n a_H z₀).actualWork τ = 0 := by
  rcases τ with ⟨_, t⟩
  cases t
  rfl

lemma constZero_stage1LiveQubits (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out) :
    (constZero sk n a_H z₀).stage1LiveQubits = 0 := rfl

lemma constZero_stage2LiveQubits (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out)
    (τ : (constZero sk n a_H z₀).Transcript) :
    (constZero sk n a_H z₀).stage2LiveQubits τ = a_H := by
  rcases τ with ⟨_, t⟩
  cases t
  simp [stage2LiveQubits, constZero, CostedBatchProtocol.transcriptPeakQubits]

lemma constZero_batchSize (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out)
    (τ : (constZero sk n a_H z₀).Transcript) :
    (constZero sk n a_H z₀).batchSize τ = 0 := rfl

lemma constZero_output (sk : SolovayKitaevSpec) (n a_H : ℕ) {Out : Type} (z₀ : Out)
    (τ : (constZero sk n a_H z₀).Transcript) :
    (constZero sk n a_H z₀).output τ = z₀ := by
  rcases τ with ⟨_, t⟩
  cases t
  rfl

/-- **Uniform Compiled-vs-Ideal Two-Stage TV Discharge (`compiledRunLaw_tvDist_le`):**
    Uniformly for EVERY pure trial state `ψ : Ket (QubitVec n)`, the total variation distance
    between the genuine compiled Born-rule transcript distribution `P.compiledRunLaw ... ψ` and
    `P.idealStage1AndStateLaw ... ψ` is bounded by `ε₁ + ε₂`, combining Stage 1 Clifford+T
    inverse-QFT compilation (`tvDist_compiledQpeCalDist_le`) and Stage 2 finite-precision suffix
    rounding (`compiledAmpSuffixState_protocol_tvDist_le`) via `tvDist_probBindSigma_le_add`! -/
theorem compiledRunLaw_tvDist_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : CompiledTwoStageGradProtocol sk n a_H Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n))
    (Ncap : P.CalRuns → ℕ)
    (hcap : ∀ runs (t : (P.stage2CostedOf runs).Transcript),
      (P.stage2CostedOf runs).transcriptCopies t ≤ Ncap runs)
    {ε₁ ε₂ : ℝ}
    (hε₁ : (((2 * P.k_med + 1) * P.m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) ≤ ε₁)
    (hε₂ : ∀ runs, (Ncap runs : ℝ) * (Fintype.card ι : ℝ) *
      (2 : ℝ) ^ (-(P.pSufBitsOf runs : ℝ)) ≤ ε₂) :
    tvDist (P.compiledRunLaw U_H hU_H p_suf V_suf hV_suf ψ)
           (P.idealStage1AndStateLaw U_H hU_H p_suf V_suf hV_suf ψ) ≤ ε₁ + ε₂ :=
  WUP.Foundations.tvDist_probBindSigma_le_add (fun _ _ => rfl) (fun _ _ => rfl)
    ((tvDist_compiledQpeCalDist_le sk U_H hU_H P.m_bits P.k_med P.p_qft P.hp_qft ψ).trans hε₁)
    (fun runs =>
      (compiledAmpSuffixState_protocol_tvDist_le U_H hU_H p_suf (P.pSufBitsOf runs)
        V_suf hV_suf (P.rOf runs) ψ (P.stage2CostedOf runs).toProtocol (hcap runs)).trans
        (hε₂ runs))

end CompiledTwoStageGradProtocol

end CompiledTwoStageProtocol

/-! ## Section 3: Shared Precision, Stage 1/2 Work & Clipping Helpers -/

section CompiledRunsHelpers

private lemma card_pos_of_probDist {ι : Type} [Fintype ι] (p : ProbDistribution ι) :
    1 ≤ Fintype.card ι := by
  by_contra h
  have h0 : Fintype.card ι = 0 := by omega
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
  have hn := p.normalized
  simp at hn

private lemma clog_ceil_le {x : ℝ} (hx : 0 < x) :
    ((Nat.clog 2 (Nat.ceil x) : ℕ) : ℝ) ≤ paperLog x + 1 := by
  by_cases h1 : Nat.ceil x ≤ 1
  · have h0 : Nat.clog 2 (Nat.ceil x) = 0 := Nat.clog_of_right_le_one h1 _
    rw [h0, Nat.cast_zero]
    linarith [paperLog_ge_one x]
  · push Not at h1
    set c := Nat.clog 2 (Nat.ceil x)
    have hc_pos : 1 ≤ c := Nat.clog_pos (by norm_num) h1
    have hlt_nat : 2 ^ (c - 1) < Nat.ceil x := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have hle_sub : 2 ^ (c - 1) ≤ Nat.ceil x - 1 := by omega
    have hlt_real : (2 : ℝ) ^ (c - 1) < x := by
      have hcast : ((2 ^ (c - 1) : ℕ) : ℝ) ≤ ((Nat.ceil x - 1 : ℕ) : ℝ) := by exact_mod_cast hle_sub
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
      linarith
    have hlog_lt : ((c - 1 : ℕ) : ℝ) < Real.logb 2 x := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (c - 1) := by positivity
      have hlogb_pow : Real.logb 2 ((2 : ℝ) ^ (c - 1)) = ((c - 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      rw [← hlogb_pow]
      exact Real.logb_lt_logb (by norm_num) hpow_pos hlt_real
    have hlog_le_pl : Real.logb 2 x ≤ paperLog x := le_max_right 1 _
    have hc_eq : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]; ring
    linarith

private lemma rpow_neg_le_inv_of_clog_ceil {x : ℝ} {p : ℕ}
    (hp : Nat.clog 2 (Nat.ceil x) ≤ p) :
    x * (2 : ℝ) ^ (-(p : ℝ)) ≤ 1 := by
  have hx_le : x ≤ (2 : ℝ) ^ p := by
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : Nat.ceil x ≤ 2 ^ Nat.clog 2 (Nat.ceil x) := Nat.le_pow_clog (by norm_num) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil x) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    have h23 : (Nat.ceil x : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (h2.trans h3)
    exact h1.trans h23
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  calc x * ((2 : ℝ) ^ p)⁻¹ = x / (2 : ℝ) ^ p := by rw [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ p / (2 : ℝ) ^ p := div_le_div_of_nonneg_right hx_le hpow_pos.le
    _ = 1 := div_self hpow_pos.ne'

private lemma paperLog_two_pow (k : ℕ) (hk : 1 ≤ k) : paperLog ((2 : ℝ) ^ k) = (k : ℝ) := by
  unfold paperLog
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact max_eq_right (by exact_mod_cast hk)

private lemma add_le_one_add_bd {a b c₁ c₂ C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (ha : a ≤ c₁ * x) (hb : b ≤ c₂ * C * x) {K : ℝ} (h1 : c₁ ≤ K) (h2 : c₂ ≤ K) :
    a + b ≤ K * (1 + C) * x := by
  have h1' : c₁ * x ≤ K * x := mul_le_mul_of_nonneg_right h1 hx
  have h2' : c₂ * C * x ≤ K * C * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hC) hx
  nlinarith only [ha, hb, h1', h2']

private lemma le_one_add_bd {a c₁ C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (ha : a ≤ c₁ * x) {K : ℝ} (h1 : c₁ ≤ K) (hK : 0 ≤ K) :
    a ≤ K * (1 + C) * x := by
  have h1' : c₁ * x ≤ K * x := mul_le_mul_of_nonneg_right h1 hx
  have hKC : 0 ≤ K * C * x := mul_nonneg (mul_nonneg hK hC) hx
  nlinarith only [ha, h1', hKC]

private lemma runs_stage2_tied_clip_err_le {M : ℕ} {β_row m raw : Fin M → ℝ}
    {β T ε τ η f_tilde f_true : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ : 1 ≤ β) (hτ_eq : τ = ε / (2 * β * T))
    (hβ_row : ∑ j : Fin M, |β_row j| ≤ β)
    (hft0 : 0 ≤ f_tilde) (hft_η : f_tilde * η ≤ τ / 4) (hft_err : |f_tilde - f_true| ≤ τ / 16)
    (hm_le1 : ∀ j : Fin M, |m j| ≤ 1)
    (hraw_err : ∀ j : Fin M, |raw j - m j| ≤ η) :
    |∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
      ∑ j : Fin M, β_row j * (T * f_true * m j)| ≤ ε / 2 := by
  have hdiff : ∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
        ∑ j : Fin M, β_row j * (T * f_true * m j) =
      ∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  have hcoord : ∀ j : Fin M,
      |f_tilde * max (-1) (min 1 (raw j)) - f_true * m j| ≤ (5 / 16 : ℝ) * τ := by
    intro j
    have hm_err : |max (-1) (min 1 (raw j)) - m j| ≤ η :=
      (abs_clip_sub_le (hm_le1 j)).trans (hraw_err j)
    have hsplit : f_tilde * max (-1) (min 1 (raw j)) - f_true * m j =
        f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j := by ring
    rw [hsplit]
    calc |f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j|
        ≤ |f_tilde * (max (-1) (min 1 (raw j)) - m j)| + |(f_tilde - f_true) * m j| := abs_add_le _ _
      _ = f_tilde * |max (-1) (min 1 (raw j)) - m j| + |f_tilde - f_true| * |m j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hft0]
      _ ≤ f_tilde * η + (τ / 16) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hm_err hft0)
            (mul_le_mul hft_err (hm_le1 j) (abs_nonneg _) (by rw [hτ_eq]; positivity))
      _ ≤ τ / 4 + τ / 16 := by linarith only [hft_η]
      _ = (5 / 16 : ℝ) * τ := by ring
  calc |∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))|
      ≤ ∑ j : Fin M, |β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_row j| * (T * ((5 / 16 : ℝ) * τ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord j) hT.le) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_row j|) * (T * ((5 / 16 : ℝ) * τ)) := by rw [← Finset.sum_mul]
    _ ≤ β * (T * ((5 / 16 : ℝ) * τ)) := mul_le_mul_of_nonneg_right hβ_row (by rw [hτ_eq]; positivity)
    _ = (5 / 32 : ℝ) * ε := by
        rw [hτ_eq]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]; ring
    _ ≤ ε / 2 := by linarith only [hε]

/-- Stage 1 QPE query bound `4 * (2 * k_med + 1) * (2^m_bits - 1) ≤ 1441792 * β * L * paperLog(M / δ)`. -/
private lemma runs_cal_queries_bd {M : ℕ} {A β L δ : ℝ}
    (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hA_le : 1 < A) (hA_eq : A = 2 * β * L) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    ((4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      1441792 * β * L * paperLog ((M : ℝ) / δ) := by
  intro m_bits k_med
  have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
  have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    paperLog_mono (by positivity) (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
  have hM_le : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 16384 * A := by
    have hm_gt1 : 1 < Nat.ceil (8192 * A) := by
      have h2 : (2 : ℝ) ≤ 8192 * A := by linarith
      have h2c : (2 : ℕ) ≤ Nat.ceil (8192 * A) := by exact_mod_cast h2.trans (Nat.le_ceil _)
      omega
    have hc_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) hm_gt1
    have hlt : 2 ^ (m_bits - 1) < Nat.ceil (8192 * A) :=
      Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm_gt1
    have hpow : 2 ^ m_bits = 2 * 2 ^ (m_bits - 1) := by
      conv_lhs => rw [show m_bits = (m_bits - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have h2m : 2 ^ m_bits ≤ 2 * (Nat.ceil (8192 * A) - 1) := by omega
    have hM_cast : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2m
    have hsub1 : ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) = (Nat.ceil (8192 * A) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hceil : (Nat.ceil (8192 * A) : ℝ) < 8192 * A + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ m_bits) 1
    linarith
  rw [Nat.cast_mul, Nat.cast_mul]
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
  calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((2 ^ m_bits - 1 : ℕ) : ℝ))
      ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by gcongr
    _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
        have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
        gcongr
    _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring

/-- Comprehensive Stage 1 compiled QPE bounds (precision `p_qft`, TV error `≤ δ / 16`, and
    actual executed `stage1Gates + stage1OracleCalls + stage1BitOps ≤ poly(S_base)`). -/
private lemma runs_stage1_compiled_bounds (sk : SolovayKitaevSpec)
    {n a_H : ℕ} {A β L δ S_base : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hA_le : 1 < A) (hA_eq : A = 2 * β * L)
    (hS_ge5 : 5 ≤ S_base)
    (hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base)
    (hβL_S : β * L ≤ S_base)
    (hδ_S : paperLog (1 / δ) ≤ S_base) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
    let hp_qft : 1 ≤ p_qft := le_max_left _ _
    let stage1Gates := (2 * k_med + 1) *
      (m_bits + (compiledInvQFTWord sk m_bits p_qft hp_qft).length +
        4 * (2 ^ m_bits - 1) * (n + a_H + 1))
    let stage1OracleCalls := 4 * ((2 * k_med + 1) * (2 ^ m_bits - 1))
    let stage1BitOps := m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft
    (m_bits : ℝ) ≤ 5 * S_base ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base ∧
    (p_qft : ℝ) ≤ 8 * S_base ∧
    (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ δ / 16 ∧
    ((stage1Gates + stage1OracleCalls + stage1BitOps : ℕ) : ℝ) ≤
      5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
  intro m_bits k_med p_qft hp_qft stage1Gates stage1OracleCalls stage1BitOps
  have hS1 : 1 ≤ S_base := by linarith
  have hS0 : 0 ≤ S_base := by linarith
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
  -- 1. `m_bits ≤ 5 * S_base`
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := by
    have h1 : (m_bits : ℝ) ≤ paperLog (8192 * A) + 1 := clog_ceil_le (by positivity)
    have h2 : paperLog (8192 * A) ≤ paperLog 8192 + paperLog A :=
      paperLog_mul_le (by norm_num) hA_le.le
    have h8192 : paperLog (8192 : ℝ) = 13 := by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num]
      exact paperLog_two_pow 13 (by omega)
    have hA_pl : paperLog A ≤ A := paperLog_le_self hA_le.le
    linarith [hA_eq, hβL_S, hS_ge5]
  -- 2. `2 * k_med + 1 ≤ 11 * S_base`
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := by
    have h1 := two_mul_clog_ceil_four_div_le hδ0 hδ1
    linarith
  -- 3. `p_qft ≤ 8 * S_base`
  have hprod_bd : (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) ≤ 276 * S_base ^ 3 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hm2 : (m_bits : ℝ) ^ 2 ≤ (5 * S_base) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_bd 2
    have hmul : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ^ 2 ≤ 11 * S_base * (5 * S_base) ^ 2 :=
      mul_le_mul hkmed_bd hm2 (sq_nonneg _) (by positivity)
    have h1S3 : (1 : ℝ) ≤ S_base ^ 3 := one_le_pow₀ hS1
    linarith only [hmul, h1S3, show 11 * S_base * (5 * S_base) ^ 2 = 275 * S_base ^ 3 by ring]
  have hp_qft_bd : (p_qft : ℝ) ≤ 8 * S_base := by
    dsimp only [p_qft]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) ?_
    have harg_pos : 0 < 16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ := by positivity
    have h1 : ((Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)) : ℕ) : ℝ) ≤
        paperLog (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ) + 1 :=
      clog_ceil_le harg_pos
    have harg_le : 16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ ≤
        4416 * S_base ^ 3 * (1 / δ) := by
      have hdiv : 16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ =
          (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ)) * (1 / δ) := by ring
      rw [hdiv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    have hpl_mono : paperLog (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ) ≤
        paperLog (4416 * S_base ^ 3 * (1 / δ)) := paperLog_mono harg_pos harg_le
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
    have hS3 : (1 : ℝ) ≤ S_base ^ 3 := one_le_pow₀ hS1
    have hpl1 : paperLog (4416 * S_base ^ 3 * (1 / δ)) ≤
        paperLog (4416 * S_base ^ 3) + paperLog (1 / δ) :=
      paperLog_mul_le (by linarith only [hS3]) h1δ
    have hpl2 : paperLog (4416 * S_base ^ 3) ≤ paperLog 4416 + paperLog (S_base ^ 3) :=
      paperLog_mul_le (by norm_num) hS3
    have hpl4416 : paperLog (4416 : ℝ) ≤ 13 := by
      calc paperLog (4416 : ℝ) ≤ paperLog ((2 : ℝ) ^ 13) := paperLog_mono (by norm_num) (by norm_num)
        _ = 13 := paperLog_two_pow 13 (by omega)
    have hplS3 : paperLog (S_base ^ 3) ≤ 3 * S_base := by
      have hp3 := paperLog_pow_le hS1 3
      have hmax : max (1 : ℝ) (3 : ℕ) = 3 := by norm_num
      rw [hmax] at hp3
      have hls := paperLog_le_self hS1
      linarith only [hp3, hls]
    linarith only [h1, hpl_mono, hpl1, hpl2, hpl4416, hplS3, hδ_S, hS_ge5]
  -- 4. Stage 1 TV error `≤ δ / 16`
  have htv_qft : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ δ / 16 := by
    have hinv := rpow_neg_le_inv_of_clog_ceil
      (x := 16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ) (le_max_right 1 _)
    have hle_plus1 : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) ≤
        (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hrpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_qft : ℝ)) := by positivity
    have hstep : 16 * (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) / δ * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hrpow_nn) hinv
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hmulδ := mul_le_mul_of_nonneg_left hstep hδ0.le
    have hsimp : δ * (16 * (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) / δ * (2 : ℝ) ^ (-(p_qft : ℝ))) =
        16 * ((((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ))) := by
      field_simp [hδ0.ne']
    linarith
  -- 5. Stage 1 executed work bound
  have hsk_g : (sk.gateCount 2 p_qft : ℝ) ≤ sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.gateCount_poly 2 p_qft hp_qft
    have h22 : ((2 : ℝ) ^ (2 : ℕ)) = 4 := by norm_num
    rw [h22] at h1
    have hpow : (p_qft : ℝ) ^ sk.polyDeg ≤ (8 * S_base) ^ sk.polyDeg :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hp_qft_bd _
    have hmul : (4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg ≤ (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      calc (4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg
          ≤ (4 : ℝ) ^ sk.polyDeg * (8 * S_base) ^ sk.polyDeg :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (4 * (8 * S_base)) ^ sk.polyDeg := (mul_pow _ _ _).symm
        _ = (32 * S_base) ^ sk.polyDeg := by ring
        _ = (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := mul_pow _ _ _
    calc (sk.gateCount 2 p_qft : ℝ)
        ≤ sk.constC * ((4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg) := by
          simpa only [mul_assoc] using h1
      _ ≤ sk.constC * ((32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left hmul sk.constC_pos.le
      _ = sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by ring
  have hsk_b : (sk.bitOps 2 p_qft : ℝ) ≤ sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
    have h1 := sk.bitOps_poly 2 p_qft hp_qft
    have h22 : ((2 : ℝ) ^ (2 : ℕ)) = 4 := by norm_num
    rw [h22] at h1
    have hpow : (p_qft : ℝ) ^ sk.polyDeg ≤ (8 * S_base) ^ sk.polyDeg :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hp_qft_bd _
    have hmul : (4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg ≤ (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by
      calc (4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg
          ≤ (4 : ℝ) ^ sk.polyDeg * (8 * S_base) ^ sk.polyDeg :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (4 * (8 * S_base)) ^ sk.polyDeg := (mul_pow _ _ _).symm
        _ = (32 * S_base) ^ sk.polyDeg := by ring
        _ = (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := mul_pow _ _ _
    calc (sk.bitOps 2 p_qft : ℝ)
        ≤ sk.constC * ((4 : ℝ) ^ sk.polyDeg * (p_qft : ℝ) ^ sk.polyDeg) := by
          simpa only [mul_assoc] using h1
      _ ≤ sk.constC * ((32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left hmul sk.constC_pos.le
      _ = sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg := by ring
  have hcal_S2 : (stage1OracleCalls : ℝ) ≤ 1441792 * S_base ^ 2 := by
    have hM_le : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 16384 * A := by
      have hm_gt1 : 1 < Nat.ceil (8192 * A) := by
        have h2 : (2 : ℝ) ≤ 8192 * A := by linarith
        have h2c : (2 : ℕ) ≤ Nat.ceil (8192 * A) := by exact_mod_cast h2.trans (Nat.le_ceil _)
        omega
      have hc_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) hm_gt1
      have hlt : 2 ^ (m_bits - 1) < Nat.ceil (8192 * A) :=
        Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm_gt1
      have hpow : 2 ^ m_bits = 2 * 2 ^ (m_bits - 1) := by
        conv_lhs => rw [show m_bits = (m_bits - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      have h2m : 2 ^ m_bits ≤ 2 * (Nat.ceil (8192 * A) - 1) := by omega
      have hM_cast : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2m
      have hsub1 : ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) = (Nat.ceil (8192 * A) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hceil : (Nat.ceil (8192 * A) : ℝ) < 8192 * A + 1 := Nat.ceil_lt_add_one (by linarith)
      have h1 : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (2 ^ m_bits) 1
      linarith
    dsimp only [stage1OracleCalls]
    rw [Nat.cast_mul, Nat.cast_mul]
    calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((2 ^ m_bits - 1 : ℕ) : ℝ))
        ≤ 4 * ((11 * S_base) * (16384 * A)) := by
          gcongr
      _ = 1441792 * S_base * (β * L) := by rw [hA_eq]; ring
      _ ≤ 1441792 * S_base * S_base := by gcongr
      _ = 1441792 * S_base ^ 2 := by ring
  have hpow_mono : ∀ r : ℕ, r ≤ sk.polyDeg + 3 →
      S_base ^ r ≤ (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := fun r hr => by
    have h1 : S_base ^ r ≤ S_base ^ (sk.polyDeg + 3) := pow_le_pow_right₀ hS1 hr
    have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    exact h1.trans (le_mul_of_one_le_left (pow_nonneg hS0 _) h32)
  have h1sk : (1 : ℝ) ≤ 1 + sk.constC := by linarith [sk.constC_pos]
  have hbase_nn : 0 ≤ (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by positivity
  have hS_pow_sk : S_base ^ sk.polyDeg * S_base ^ 3 = S_base ^ (sk.polyDeg + 3) := by
    rw [← pow_add]
  have hS_pow_sk2 : S_base ^ sk.polyDeg * S_base ^ 2 ≤ S_base ^ (sk.polyDeg + 3) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by omega)
  have hqft_len : ((compiledInvQFTWord sk m_bits p_qft hp_qft).length : ℝ) ≤
      4 * (m_bits : ℝ) + (m_bits : ℝ) ^ 2 * (sk.gateCount 2 p_qft : ℝ) := by
    have h := (compiledInvQFTWord_spec sk m_bits p_qft hp_qft).1
    exact_mod_cast h
  have hgates_bd : (stage1Gates : ℝ) ≤
      (2883859 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    have hsplit : (stage1Gates : ℝ) =
        ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) + ((compiledInvQFTWord sk m_bits p_qft hp_qft).length : ℝ)) +
        (stage1OracleCalls : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) := by
      dsimp only [stage1Gates, stage1OracleCalls]
      push_cast; ring
    rw [hsplit]
    have hm2 : (m_bits : ℝ) ^ 2 ≤ 25 * S_base ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_bd 2
      linarith only [h, show (5 * S_base) ^ 2 = 25 * S_base ^ 2 by ring]
    have hterm1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((m_bits : ℝ) + ((compiledInvQFTWord sk m_bits p_qft hp_qft).length : ℝ)) ≤
        (275 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hinner : (m_bits : ℝ) + ((compiledInvQFTWord sk m_bits p_qft hp_qft).length : ℝ) ≤
          25 * S_base + 25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 2) := by
        have hmul : (m_bits : ℝ) ^ 2 * (sk.gateCount 2 p_qft : ℝ) ≤
            (25 * S_base ^ 2) * (sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) :=
          mul_le_mul hm2 hsk_g (Nat.cast_nonneg _) (by positivity)
        have hrew : (25 * S_base ^ 2) * (sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
            25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 2) := by
          rw [pow_add]; ring
        linarith
      have hmul2 : ((2 * k_med + 1 : ℕ) : ℝ) *
            ((m_bits : ℝ) + ((compiledInvQFTWord sk m_bits p_qft hp_qft).length : ℝ)) ≤
          (11 * S_base) * (25 * S_base + 25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 2)) :=
        mul_le_mul hkmed_bd hinner (by positivity) (by positivity)
      have hexp : (11 * S_base) * (25 * S_base + 25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 2)) =
          275 * S_base ^ 2 + 275 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        rw [show S_base ^ (sk.polyDeg + 3) = S_base * S_base ^ (sk.polyDeg + 2) by
          rw [show sk.polyDeg + 3 = (sk.polyDeg + 2) + 1 by omega, pow_succ]; ring]
        ring
      have hS2 := hpow_mono 2 (by omega)
      linarith only [hmul2, hexp, hS2,
        show (275 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
          275 * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) +
          275 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) by ring]
    have hterm2 : (stage1OracleCalls : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤
        2883584 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hna1 : ((n + a_H : ℕ) : ℝ) + 1 ≤ 2 * S_base := by linarith only [hna_S, hS1]
      have hmul : (stage1OracleCalls : ℝ) * (((n + a_H : ℕ) : ℝ) + 1) ≤
          (1441792 * S_base ^ 2) * (2 * S_base) :=
        mul_le_mul hcal_S2 hna1 (by positivity) (by positivity)
      have hS3 := hpow_mono 3 (by omega)
      linarith only [hmul, hS3, show (1441792 * S_base ^ 2) * (2 * S_base) = 2883584 * S_base ^ 3 by ring]
    linarith only [hterm1, hterm2,
      show (275 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        2883584 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        (2883859 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) by ring]
  have hbits_bd : (stage1BitOps : ℝ) ≤
      (283 + 25 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    dsimp only [stage1BitOps]
    push_cast
    have hm2 : (m_bits : ℝ) ^ 2 ≤ 25 * S_base ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_bd 2
      linarith only [h, show (5 * S_base) ^ 2 = 25 * S_base ^ 2 by ring]
    have hb1 : (m_bits : ℝ) ^ 2 * (sk.bitOps 2 p_qft : ℝ) ≤
        25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hmul : (m_bits : ℝ) ^ 2 * (sk.bitOps 2 p_qft : ℝ) ≤
          (25 * S_base ^ 2) * (sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) :=
        mul_le_mul hm2 hsk_b (Nat.cast_nonneg _) (by positivity)
      have hrew : (25 * S_base ^ 2) * (sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ sk.polyDeg) =
          25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * (S_base ^ sk.polyDeg * S_base ^ 2) := by ring
      rw [hrew] at hmul
      have hcoef_nn : 0 ≤ 25 * sk.constC * (32 : ℝ) ^ sk.polyDeg :=
        mul_nonneg (mul_nonneg (by norm_num) sk.constC_pos.le) (by positivity)
      exact hmul.trans (mul_le_mul_of_nonneg_left hS_pow_sk2 hcoef_nn)
    have hb2 : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ^ 2 ≤
        275 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hmul : ((2 * k_med + 1 : ℕ) : ℝ) * (m_bits : ℝ) ^ 2 ≤ (11 * S_base) * (25 * S_base ^ 2) :=
        mul_le_mul hkmed_bd hm2 (sq_nonneg _) (by positivity)
      have hS3 := hpow_mono 3 (by omega)
      linarith only [hmul, hS3, show (11 * S_base) * (25 * S_base ^ 2) = 275 * S_base ^ 3 by ring]
    have hb3 : (p_qft : ℝ) ≤ 8 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      have hS1' : S_base ≤ (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
        simpa using hpow_mono 1 (by omega)
      linarith only [hp_qft_bd, hS1']
    have hb2' : (2 * (k_med : ℝ) + 1) * (m_bits : ℝ) ^ 2 ≤
        275 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hb2
    linarith only [hb1, hb2', hb3,
      show 25 * sk.constC * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        275 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        8 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        (283 + 25 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) by ring]
  have horac_bd : (stage1OracleCalls : ℝ) ≤
      1441792 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    have hS2 := hpow_mono 2 (by omega)
    linarith only [hcal_S2, hS2]
  have htot : ((stage1Gates + stage1OracleCalls + stage1BitOps : ℕ) : ℝ) ≤
      5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) := by
    rw [Nat.cast_add, Nat.cast_add]
    have hskC : 0 ≤ sk.constC := sk.constC_pos.le
    have hsk_term : 0 ≤ sk.constC * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) :=
      mul_nonneg hskC hbase_nn
    linarith only [hgates_bd, horac_bd, hbits_bd, hbase_nn, hsk_term,
      show (2883859 + 275 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        1441792 * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) +
        (283 + 25 * sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        4325934 * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) +
        300 * (sk.constC * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3))) by ring,
      show 5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) =
        5000000 * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3)) +
        5000000 * (sk.constC * ((32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3))) by ring]
  exact ⟨hm_bd, hkmed_bd, hp_qft_bd, htv_qft, htot⟩

/-- Comprehensive Stage 2 suffix-sampling precision & per-copy state-preparation bounds:
    proves `p_suf_bits` delivers TV error `≤ δ / 16` uniformly over every `ψ`, AND bounds
    `prepBitOpsPerCopy := Nat.clog 2 (max 2 |ι|) * p_suf_bits ≤ 32 * (1 + C_t) * S_base ^ 2`! -/
private lemma runs_stage2_suf_bits_bounds {ι : Type} [Fintype ι]
    (p_suf : ProbDistribution ι)
    {K_N C_t δ S_base : ℝ} {q_N : ℕ}
    (hKN_lo : 1 ≤ K_N) (hKN_hi : K_N ≤ 393216) (hC0 : 0 < C_t)
    (hqN : q_N ≤ 8) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hS_ge5 : 5 ≤ S_base)
    (hδ_S : paperLog (1 / δ) ≤ S_base)
    (hι_S : paperLog (Fintype.card ι : ℝ) ≤ S_base) :
    let N_cap_all : ℕ := Nat.ceil (K_N * C_t * S_base ^ q_N)
    let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
      (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
    let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
    (N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ δ / 16 ∧
    (prepBitOps : ℝ) ≤ 32 * (1 + C_t) * S_base ^ 2 := by
  intro N_cap_all p_suf_bits prepBitOps
  have hcard1 : 1 ≤ Fintype.card ι := card_pos_of_probDist p_suf
  have hcard1R : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard1
  have hS1 : 1 ≤ S_base := by linarith
  have hS0 : 0 ≤ S_base := by linarith
  -- 1. TV error `≤ δ / 16`
  have htv_suf : (N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ δ / 16 := by
    have hinv := rpow_neg_le_inv_of_clog_ceil
      (x := 16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ) (le_max_right 1 _)
    have hle1 : (N_cap_all : ℝ) ≤ ((N_cap_all + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hrpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_suf_bits : ℝ)) := by positivity
    have hstep : 16 * (N_cap_all : ℝ) * (Fintype.card ι : ℝ) / δ * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hrpow_nn) hinv
      exact div_le_div_of_nonneg_right (by gcongr) hδ0.le
    have hmulδ := mul_le_mul_of_nonneg_left hstep hδ0.le
    have hsimp : δ * (16 * (N_cap_all : ℝ) * (Fintype.card ι : ℝ) / δ * (2 : ℝ) ^ (-(p_suf_bits : ℝ))) =
        16 * ((N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ))) := by
      field_simp [hδ0.ne']
    linarith
  -- 2. `p_suf_bits ≤ 16 * (1 + C_t) * S_base`
  have hp_suf_bd : (p_suf_bits : ℝ) ≤ 16 * (1 + C_t) * S_base := by
    dsimp only [p_suf_bits]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by nlinarith only [hC0, hS_ge5]) ?_
    have hx_pos : 0 < 16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ := by positivity
    have h1 := clog_ceil_le hx_pos
    have hN_le : ((N_cap_all + 1 : ℕ) : ℝ) ≤ 393218 * (1 + C_t) * S_base ^ q_N := by
      have hceil : (N_cap_all : ℝ) < K_N * C_t * S_base ^ q_N + 1 := Nat.ceil_lt_add_one (by positivity)
      have hSq : (1 : ℝ) ≤ S_base ^ q_N := one_le_pow₀ hS1
      have hKCS : K_N * C_t * S_base ^ q_N ≤ 393216 * (1 + C_t) * S_base ^ q_N := by
        have hKC : K_N * C_t ≤ 393216 * (1 + C_t) := by nlinarith only [hKN_hi, hC0]
        exact mul_le_mul_of_nonneg_right hKC (by positivity)
      have h1_le : (1 : ℝ) ≤ (1 + C_t) * S_base ^ q_N := one_le_mul_of_one_le_of_one_le (by linarith) hSq
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hceil, hKCS, h1_le]
    have harg_le : 16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ ≤
        6291488 * (1 + C_t) * S_base ^ q_N * (Fintype.card ι : ℝ) * (1 / δ) := by
      rw [div_eq_mul_one_div]
      have hmul : 16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) ≤
          16 * (393218 * (1 + C_t) * S_base ^ q_N) * (Fintype.card ι : ℝ) := by gcongr
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 1 / δ)
      linarith only [hmul2, show 16 * (393218 * (1 + C_t) * S_base ^ q_N) * (Fintype.card ι : ℝ) * (1 / δ) =
        6291488 * (1 + C_t) * S_base ^ q_N * (Fintype.card ι : ℝ) * (1 / δ) by ring]
    have hpl_m := paperLog_mono hx_pos harg_le
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
    have hSq : (1 : ℝ) ≤ S_base ^ q_N := one_le_pow₀ hS1
    have h1C : (1 : ℝ) ≤ 1 + C_t := by linarith
    have hp1 : paperLog (6291488 * (1 + C_t) * S_base ^ q_N * (Fintype.card ι : ℝ) * (1 / δ)) ≤
        paperLog (6291488 * (1 + C_t) * S_base ^ q_N * (Fintype.card ι : ℝ)) + paperLog (1 / δ) :=
      paperLog_mul_le (by
        have ha : (1 : ℝ) ≤ 6291488 * (1 + C_t) := by linarith only [hC0]
        have hb : (1 : ℝ) ≤ 6291488 * (1 + C_t) * S_base ^ q_N := one_le_mul_of_one_le_of_one_le ha hSq
        exact one_le_mul_of_one_le_of_one_le hb hcard1R) h1δ
    have hp2 : paperLog (6291488 * (1 + C_t) * S_base ^ q_N * (Fintype.card ι : ℝ)) ≤
        paperLog (6291488 * (1 + C_t) * S_base ^ q_N) + paperLog (Fintype.card ι : ℝ) :=
      paperLog_mul_le (one_le_mul_of_one_le_of_one_le (by linarith only [hC0]) hSq) hcard1R
    have hp3 : paperLog (6291488 * (1 + C_t) * S_base ^ q_N) ≤
        paperLog (6291488 * (1 + C_t)) + paperLog (S_base ^ q_N) :=
      paperLog_mul_le (by linarith only [hC0]) hSq
    have hp4 : paperLog (6291488 * (1 + C_t)) ≤ paperLog 6291488 + paperLog (1 + C_t) :=
      paperLog_mul_le (by norm_num) h1C
    have hp_const : paperLog (6291488 : ℝ) ≤ 23 := by
      calc paperLog (6291488 : ℝ) ≤ paperLog ((2 : ℝ) ^ 23) := paperLog_mono (by norm_num) (by norm_num)
        _ = 23 := paperLog_two_pow 23 (by omega)
    have hp_C : paperLog (1 + C_t) ≤ 1 + C_t := paperLog_le_self h1C
    have hp_Sq : paperLog (S_base ^ q_N) ≤ 8 * S_base := by
      have hpw := paperLog_pow_le hS1 q_N
      have hmax : max (1 : ℝ) (q_N : ℝ) ≤ 8 := max_le (by norm_num) (by exact_mod_cast hqN)
      have hls : paperLog S_base ≤ S_base := paperLog_le_self hS1
      have hpl_nn : 0 ≤ paperLog S_base := (paperLog_pos _).le
      calc paperLog (S_base ^ q_N) ≤ max 1 (q_N : ℝ) * paperLog S_base := hpw
        _ ≤ 8 * S_base := mul_le_mul hmax hls hpl_nn (by norm_num)
    have hsum : (23 : ℝ) + (1 + C_t) + 8 * S_base + S_base + S_base + 1 ≤ 16 * (1 + C_t) * S_base := by
      nlinarith only [hC0, hS_ge5]
    linarith only [h1, hpl_m, hp1, hp2, hp3, hp4, hp_const, hp_C, hp_Sq, hδ_S, hι_S, hsum]
  -- 3. `Nat.clog 2 (max 2 |ι|) ≤ 2 * S_base`
  have hlogι_bd : ((Nat.clog 2 (max 2 (Fintype.card ι)) : ℕ) : ℝ) ≤ 2 * S_base := by
    have hceil_eq : Nat.ceil ((max 2 (Fintype.card ι) : ℕ) : ℝ) = max 2 (Fintype.card ι) := Nat.ceil_natCast _
    have h1 : ((Nat.clog 2 (max 2 (Fintype.card ι)) : ℕ) : ℝ) ≤
        paperLog ((max 2 (Fintype.card ι) : ℕ) : ℝ) + 1 := by
      simpa only [hceil_eq] using clog_ceil_le (x := ((max 2 (Fintype.card ι) : ℕ) : ℝ)) (by positivity)
    have hpl : paperLog ((max 2 (Fintype.card ι) : ℕ) : ℝ) ≤ paperLog (Fintype.card ι : ℝ) := by
      by_cases h2 : Fintype.card ι ≤ 2
      · have hmax : max 2 (Fintype.card ι) = 2 := Nat.max_eq_left h2
        rw [hmax, Nat.cast_ofNat]
        have hp2 : paperLog (2 : ℝ) = 1 := by
          simpa using paperLog_two_pow 1 le_rfl
        rw [hp2]; exact paperLog_ge_one _
      · have hmax : max 2 (Fintype.card ι) = Fintype.card ι := Nat.max_eq_right (by omega)
        rw [hmax]
    linarith
  have hprep_bd : (prepBitOps : ℝ) ≤ 32 * (1 + C_t) * S_base ^ 2 := by
    dsimp only [prepBitOps]
    rw [Nat.cast_mul]
    have hmul := mul_le_mul hlogι_bd hp_suf_bd (Nat.cast_nonneg _) (by positivity)
    linarith only [hmul, show 2 * S_base * (16 * (1 + C_t) * S_base) = 32 * (1 + C_t) * S_base ^ 2 by ring]
  exact ⟨htv_suf, hprep_bd⟩

/-- Shared final executed-work assembler combining:
    1. Stage 1 executed work (`≤ 5000000 * (1 + sk.constC) * 32^sk.polyDeg * S^(sk.polyDeg + 3)`),
    2. Stage 2 state-prep & suffix-sampling work (`≤ K_prep * (1 + C_t)^2 * S^q_prep`),
    3. Stage 2 tomography `transcriptWork` (`≤ T_t * 32^D_work * S^D_work`), and
    4. Stage 2 tied-gradient post-processing bit-ops (`≤ 32 * S^3`),
    into `K_tot * (1 + C_t + T_t)^2 * (1 + sk.constC) * 32^D_work * S^D_work`. -/
private lemma runs_actualWork_assemble
    {w1 w_prep w_tomo w_post q_prep D_work sk_deg : ℕ}
    {S_base C_t T_t sk_C K_prep K_tot : ℝ}
    (hS1 : 1 ≤ S_base) (hC0 : 0 ≤ C_t) (hT0 : 0 ≤ T_t) (hSK0 : 0 ≤ sk_C)
    (hD_sk : sk_deg + 3 ≤ D_work) (hD_prep : q_prep ≤ D_work)
    (hKtot : 5000033 + K_prep ≤ K_tot) (hKprep0 : 0 ≤ K_prep)
    (hw1 : (w1 : ℝ) ≤ 5000000 * (1 + sk_C) * (32 : ℝ) ^ sk_deg * S_base ^ (sk_deg + 3))
    (hw_prep : (w_prep : ℝ) ≤ K_prep * (1 + C_t) ^ 2 * S_base ^ q_prep)
    (hw_tomo : (w_tomo : ℝ) ≤ T_t * (32 : ℝ) ^ D_work * S_base ^ D_work)
    (hw_post : (w_post : ℝ) ≤ 32 * S_base ^ 3) :
    ((w1 + w_prep + (w_tomo + w_post) : ℕ) : ℝ) ≤
      K_tot * (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work := by
  have hS0 : 0 ≤ S_base := by linarith
  set B : ℝ := (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work
  have hB0 : 0 ≤ B := by positivity
  have h1CT : (1 : ℝ) ≤ (1 + C_t + T_t) ^ 2 := one_le_pow₀ (by linarith)
  have h1SK : (1 : ℝ) ≤ 1 + sk_C := by linarith
  have h32D : (1 : ℝ) ≤ (32 : ℝ) ^ D_work := one_le_pow₀ (by norm_num)
  have h32_sk : (32 : ℝ) ^ sk_deg ≤ (32 : ℝ) ^ D_work := pow_le_pow_right₀ (by norm_num) (by omega)
  have hS_sk : S_base ^ (sk_deg + 3) ≤ S_base ^ D_work := pow_le_pow_right₀ hS1 hD_sk
  have hS_prep : S_base ^ q_prep ≤ S_base ^ D_work := pow_le_pow_right₀ hS1 hD_prep
  have hS_3 : S_base ^ 3 ≤ S_base ^ D_work := pow_le_pow_right₀ hS1 (by omega)
  have hb1 : (w1 : ℝ) ≤ 5000000 * B := by
    refine hw1.trans ?_
    have h32S : (32 : ℝ) ^ sk_deg * S_base ^ (sk_deg + 3) ≤ (32 : ℝ) ^ D_work * S_base ^ D_work :=
      mul_le_mul h32_sk hS_sk (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h32S (show 0 ≤ 5000000 * (1 + sk_C) by positivity)
    have h2 : (1 + sk_C) * ((32 : ℝ) ^ D_work * S_base ^ D_work) ≤ B := by
      dsimp only [B]
      have hmul := le_mul_of_one_le_left
        (show 0 ≤ (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work by positivity) h1CT
      linarith only [hmul, show (1 + C_t + T_t) ^ 2 * ((1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work) =
        (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work by ring]
    linarith only [h1, h2, show 5000000 * (1 + sk_C) * ((32 : ℝ) ^ D_work * S_base ^ D_work) =
      5000000 * ((1 + sk_C) * ((32 : ℝ) ^ D_work * S_base ^ D_work)) by ring]
  have hb2 : (w_prep : ℝ) ≤ K_prep * B := by
    refine hw_prep.trans ?_
    have hC2 : (1 + C_t) ^ 2 ≤ (1 + C_t + T_t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmul1 : (1 + C_t) ^ 2 * S_base ^ q_prep ≤ (1 + C_t + T_t) ^ 2 * S_base ^ D_work :=
      mul_le_mul hC2 hS_prep (by positivity) (by positivity)
    have hmul2 : (1 + C_t + T_t) ^ 2 * S_base ^ D_work ≤ B := by
      dsimp only [B]
      have h132 : (1 : ℝ) ≤ (1 + sk_C) * (32 : ℝ) ^ D_work := one_le_mul_of_one_le_of_one_le h1SK h32D
      have hle := le_mul_of_one_le_right (show 0 ≤ (1 + C_t + T_t) ^ 2 * S_base ^ D_work by positivity) h132
      linarith only [hle, show (1 + C_t + T_t) ^ 2 * S_base ^ D_work * ((1 + sk_C) * (32 : ℝ) ^ D_work) =
        (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work by ring]
    have hle := hmul1.trans hmul2
    have hfin := mul_le_mul_of_nonneg_left hle hKprep0
    linarith only [hfin, show K_prep * ((1 + C_t) ^ 2 * S_base ^ q_prep) =
      K_prep * (1 + C_t) ^ 2 * S_base ^ q_prep by ring]
  have hb3 : (w_tomo : ℝ) ≤ 1 * B := by
    refine hw_tomo.trans ?_
    have hT_le : T_t ≤ (1 + C_t + T_t) ^ 2 * (1 + sk_C) := by
      have h1 : T_t ≤ (1 + C_t + T_t) ^ 2 := by nlinarith only [hC0, hT0]
      exact h1.trans (le_mul_of_one_le_right (by positivity) h1SK)
    have hfin := mul_le_mul_of_nonneg_right hT_le (show 0 ≤ (32 : ℝ) ^ D_work * S_base ^ D_work by positivity)
    dsimp only [B]; linarith only [hfin,
      show T_t * ((32 : ℝ) ^ D_work * S_base ^ D_work) = T_t * (32 : ℝ) ^ D_work * S_base ^ D_work by ring,
      show (1 + C_t + T_t) ^ 2 * (1 + sk_C) * ((32 : ℝ) ^ D_work * S_base ^ D_work) =
        (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work by ring]
  have hb4 : (w_post : ℝ) ≤ 32 * B := by
    refine hw_post.trans ?_
    have h1 : S_base ^ 3 ≤ B := by
      dsimp only [B]
      have h1f : (1 : ℝ) ≤ (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1CT h1SK) h32D
      exact hS_3.trans (le_mul_of_one_le_left (pow_nonneg hS0 _) h1f)
    linarith only [h1]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  have hsum : (5000033 + K_prep) * B ≤ K_tot * B := mul_le_mul_of_nonneg_right hKtot hB0
  dsimp only [B] at hsum hb1 hb2 hb3 hb4
  linarith only [hb1, hb2, hb3, hb4, hsum]

/-- Shared `S_base` component inequalities (works for both Pauli with `extra = 0` and General
    with `extra = S_Q`), avoiding repeated `let`-unfolding inside `stage2` proofs. -/
private lemma runs_sbase_parts {n a_H M B_tied : ℕ} {ι : Type} [Fintype ι]
    (hM : 2 ≤ M) {extra β L δ S_base : ℝ}
    (hextra : 0 ≤ extra) (hβL0 : 0 ≤ β * L) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hS_eq : S_base = ((n + a_H : ℕ) : ℝ) + extra + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)) :
    5 ≤ S_base ∧
    ((n + a_H : ℕ) : ℝ) ≤ S_base ∧
    extra ≤ S_base ∧
    (M : ℝ) ≤ S_base ∧
    (B_tied : ℝ) ≤ S_base ∧
    1 + β * L ≤ S_base ∧
    paperLog (1 / δ) ≤ S_base ∧
    paperLog (Fintype.card ι : ℝ) ≤ S_base ∧
    paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base := by
  have hna : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hBt : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
  have h1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
  have h2 : 1 ≤ paperLog (Fintype.card ι : ℝ) := paperLog_ge_one _
  have hlogMδ : paperLog ((M : ℝ) / δ) ≤ S_base := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM2]
    have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith only [hδ1])
    have hmul : paperLog ((M : ℝ) / δ) ≤ paperLog (M : ℝ) + paperLog (1 / δ) := by
      rw [div_eq_mul_one_div]; exact paperLog_mul_le hM1 h1δ
    have hlogM : paperLog (M : ℝ) ≤ (M : ℝ) := paperLog_le_self hM1
    linarith only [hS_eq, hna, hextra, hBt, hβL0, h2, hmul, hlogM]
  have hlog4Mδ : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base := by
    have hMδ1 : (1 : ℝ) ≤ (M : ℝ) / δ := (one_le_div hδ0).mpr (by linarith only [hM2, hδ1])
    rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
    exact (paperLog_four_mul_le hMδ1).trans (by linarith only [hlogMδ])
  exact ⟨by linarith only [hS_eq, hna, hextra, hM2, hBt, hβL0, h1, h2],
    by linarith only [hS_eq, hextra, hM2, hBt, hβL0, h1, h2],
    by linarith only [hS_eq, hna, hM2, hBt, hβL0, h1, h2],
    by linarith only [hS_eq, hna, hextra, hBt, hβL0, h1, h2],
    by linarith only [hS_eq, hna, hextra, hM2, hβL0, h1, h2],
    by linarith only [hS_eq, hna, hextra, hM2, hBt, h1, h2],
    by linarith only [hS_eq, hna, hextra, hM2, hBt, hβL0, h2],
    by linarith only [hS_eq, hna, hextra, hM2, hBt, hβL0, h1],
    hlog4Mδ⟩

/-- Shared Stage 2 tomography polynomial-work bound (`hwkt_raw`), with zero `let`s in scope. -/
private lemma runs_tomo_work_poly_le {n a_H M polyDeg D_work w_tomo : ℕ}
    {extra η δ T_t S_base : ℝ}
    (hS1 : 1 ≤ S_base) (hT0 : 0 ≤ T_t) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hη0 : 0 < η) (hD_le : polyDeg ≤ D_work)
    (hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base)
    (hextra_nn : 0 ≤ extra) (hextra_S : extra ≤ S_base)
    (hη_worst : η⁻¹ ≤ 16 * S_base) (hδ_S : paperLog (1 / δ) ≤ S_base)
    (hwk_bd : (w_tomo : ℝ) ≤
      T_t * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + extra + η⁻¹ + paperLog (1 / (δ / 4))) ^ polyDeg) :
    (w_tomo : ℝ) ≤ T_t * (32 : ℝ) ^ D_work * S_base ^ D_work := by
  have hlog4δ : paperLog (1 / (δ / 4)) ≤ 3 * paperLog (1 / δ) := by
    have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith only [hδ1])
    rw [show 1 / (δ / 4) = 4 * (1 / δ) by field_simp [hδ0.ne']]
    exact paperLog_four_mul_le h1δ
  have hn_le : (n : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n a_H
  have harg : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + extra + η⁻¹ + paperLog (1 / (δ / 4)) ≤ 32 * S_base := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hn_le, hna_S, hM_S, hextra_S, hη_worst, hlog4δ, hδ_S, hS1]
  have harg_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) + (M : ℝ) + extra + η⁻¹ + paperLog (1 / (δ / 4)) := by
    have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ η⁻¹ := inv_nonneg.mpr hη0.le
    have h4 : 0 ≤ paperLog (1 / (δ / 4)) := (paperLog_pos _).le
    linarith only [h1, h2, hextra_nn, h3, h4]
  have hpow : (((n + 1 : ℕ) : ℝ) + (M : ℝ) + extra + η⁻¹ + paperLog (1 / (δ / 4))) ^ polyDeg ≤
      (32 * S_base) ^ D_work :=
    (pow_le_pow_left₀ harg_nn harg _).trans (pow_le_pow_right₀ (by linarith only [hS1]) hD_le)
  rw [mul_pow] at hpow
  calc (w_tomo : ℝ)
      ≤ T_t * _ := hwk_bd
    _ ≤ T_t * ((32 : ℝ) ^ D_work * S_base ^ D_work) := mul_le_mul_of_nonneg_left hpow hT0
    _ = T_t * (32 : ℝ) ^ D_work * S_base ^ D_work := by rw [mul_assoc]

/-- Shared Stage 2 prep + post + total work bound, completely free of outer `let` bindings. -/
private lemma runs_stage2_total_work_le
    {n a_H M B_tied m_bits k_med r prepBitOps w1 n_copies w_tomo q_N D_work sk_deg : ℕ}
    {S_base C_t T_t sk_C K_N K_prep K_tot : ℝ}
    (hS_ge5 : 5 ≤ S_base) (hC0 : 0 ≤ C_t) (hT0 : 0 ≤ T_t) (hSK0 : 0 ≤ sk_C)
    (hKN0 : 0 ≤ K_N) (hKprep_ge : 106 * K_N ≤ K_prep)
    (hKtot : 5000033 + K_prep ≤ K_tot)
    (hD_sk : sk_deg + 3 ≤ D_work) (hD_prep : q_N + 2 ≤ D_work)
    (hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base) (hM_S : (M : ℝ) ≤ S_base) (hBt_S : (B_tied : ℝ) ≤ S_base)
    (hm_bd : (m_bits : ℝ) ≤ 5 * S_base) (hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base)
    (h4k_S : 4 * (2 * (r : ℝ) + 1) ≤ 24 * S_base)
    (hprep_bit_bd : (prepBitOps : ℝ) ≤ 32 * (1 + C_t) * S_base ^ 2)
    (hNt_S : (n_copies : ℝ) ≤ K_N * C_t * S_base ^ q_N)
    (hw1 : (w1 : ℝ) ≤ 5000000 * (1 + sk_C) * (32 : ℝ) ^ sk_deg * S_base ^ (sk_deg + 3))
    (hw_tomo : (w_tomo : ℝ) ≤ T_t * (32 : ℝ) ^ D_work * S_base ^ D_work) :
    ((w1 + ((1 + 4 * (2 * r + 1) * (n + a_H + 1)) + (4 * (2 * r + 1) + 1) + prepBitOps) * n_copies +
      (w_tomo + B_tied * M * (m_bits + k_med + 16)) : ℕ) : ℝ) ≤
      K_tot * (1 + C_t + T_t) ^ 2 * (1 + sk_C) * (32 : ℝ) ^ D_work * S_base ^ D_work := by
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge5]
  have hS0 : 0 ≤ S_base := by linarith only [hS_ge5]
  have hpost_bd : ((B_tied * M * (m_bits + k_med + 16) : ℕ) : ℝ) ≤ 32 * S_base ^ 3 := by
    have hk2 : (k_med : ℝ) ≤ 11 * S_base := by
      have h1 : (k_med : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k_med ≤ 2 * k_med + 1 by omega)
      linarith only [h1, hkmed_bd]
    have hmk : (m_bits : ℝ) + (k_med : ℝ) + 16 ≤ 32 * S_base := by
      linarith only [hm_bd, hk2, hS_ge5]
    have hmul1 : (B_tied : ℝ) * (M : ℝ) ≤ S_base * S_base :=
      mul_le_mul hBt_S hM_S (Nat.cast_nonneg _) hS0
    have hmul2 := mul_le_mul hmul1 hmk (by positivity) (by positivity)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hmul2, show S_base * S_base * (32 * S_base) = 32 * S_base ^ 3 by ring]
  have hprep_per : (((1 + 4 * (2 * r + 1) * (n + a_H + 1)) + (4 * (2 * r + 1) + 1) + prepBitOps : ℕ) : ℝ) ≤
      106 * (1 + C_t) * S_base ^ 2 := by
    have hna1 : (n : ℝ) + (a_H : ℝ) + 1 ≤ 2 * S_base := by
      have hcast : (n : ℝ) + (a_H : ℝ) = ((n + a_H : ℕ) : ℝ) := by push_cast; ring
      linarith only [hcast, hna_S, hS1]
    have hmul1 : 4 * (2 * (r : ℝ) + 1) * ((n : ℝ) + (a_H : ℝ) + 1) ≤ 48 * S_base ^ 2 := by
      have h := mul_le_mul h4k_S hna1 (by positivity) (by positivity)
      linarith only [h, show (24 * S_base) * (2 * S_base) = 48 * S_base ^ 2 by ring]
    have h1S2 : (1 : ℝ) ≤ S_base ^ 2 := one_le_pow₀ hS1
    have hS1S2 : S_base ≤ S_base ^ 2 := by simpa using pow_le_pow_right₀ hS1 (show 1 ≤ 2 by omega)
    have hCS2 : 0 ≤ C_t * S_base ^ 2 := mul_nonneg hC0 (sq_nonneg _)
    push_cast
    linarith only [hmul1, h4k_S, h1S2, hS1S2, hprep_bit_bd, hCS2,
      show 106 * (1 + C_t) * S_base ^ 2 = 106 * S_base ^ 2 + 106 * (C_t * S_base ^ 2) by ring,
      show 32 * (1 + C_t) * S_base ^ 2 = 32 * S_base ^ 2 + 32 * (C_t * S_base ^ 2) by ring]
  have hprep_tot : ((((1 + 4 * (2 * r + 1) * (n + a_H + 1)) + (4 * (2 * r + 1) + 1) + prepBitOps) *
        n_copies : ℕ) : ℝ) ≤ K_prep * (1 + C_t) ^ 2 * S_base ^ (q_N + 2) := by
    rw [Nat.cast_mul]
    have hprep_nn : 0 ≤ 106 * (1 + C_t) * S_base ^ 2 := by positivity
    have hmul := mul_le_mul hprep_per hNt_S (Nat.cast_nonneg _) hprep_nn
    have h1 : (106 * (1 + C_t) * S_base ^ 2) * (K_N * C_t * S_base ^ q_N) ≤
        (106 * (1 + C_t) * S_base ^ 2) * (K_N * (1 + C_t) * S_base ^ q_N) := by
      gcongr; linarith only [hC0]
    have h2 : (106 * (1 + C_t) * S_base ^ 2) * (K_N * (1 + C_t) * S_base ^ q_N) =
        (106 * K_N) * ((1 + C_t) ^ 2 * S_base ^ (q_N + 2)) := by
      rw [pow_add]; ring
    have h3 : (106 * K_N) * ((1 + C_t) ^ 2 * S_base ^ (q_N + 2)) ≤
        K_prep * ((1 + C_t) ^ 2 * S_base ^ (q_N + 2)) :=
      mul_le_mul_of_nonneg_right hKprep_ge (by positivity)
    exact (hmul.trans (h1.trans (h2.le.trans h3))).trans_eq (by rw [mul_assoc])
  exact runs_actualWork_assemble (q_prep := q_N + 2) (D_work := D_work) (sk_deg := sk_deg)
    (K_prep := K_prep) (K_tot := K_tot)
    hS1 hC0 hT0 hSK0 hD_sk hD_prep hKtot (by nlinarith only [hKN0, hKprep_ge])
    hw1 hprep_tot hw_tomo hpost_bd

end CompiledRunsHelpers

/-! ## Section 4: Full Compiled Corollary L.1 — Pauli Pair-Query Branch -/

section CompiledPauliFull

/-- Per-calibration-outcome Stage 2 compiled Pauli `CostedBatchProtocol` family (`1 < A`),
    charging exact executed Stage 1 + Stage 2 state-prep + tomography + post-processing work! -/
private lemma compiled_pauli_full_stage2 (sk : SolovayKitaevSpec)
    (ptomo : PauliTomoCompiledFullOracle sk)
    {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι]
    (hM : 2 ≤ M)
    (p_suf : ProbDistribution ι)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (P : Fin M → PauliString n) (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
    let hp_qft : 1 ≤ p_qft := le_max_left _ _
    let N_cap_all : ℕ := Nat.ceil (393216 * ptomo.constC * S_base ^ 6)
    let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
      (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
    let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
    let stage1Work : ℕ :=
      (2 * k_med + 1) * (m_bits + (compiledInvQFTWord sk m_bits p_qft hp_qft).length +
        4 * (2 ^ m_bits - 1) * (n + a_H + 1)) +
      4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) +
      (m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft)
    let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
    ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        B_r ≤ 2 ∧
        (∀ t : prot_r.Transcript, prot_r.transcriptPeakQubits t ≤ 2 * (n + 1)) ∧
        (∀ t : prot_r.Transcript, prot_r.transcriptCopies t ≤ N_cap_all) ∧
        (∀ t : prot_r.Transcript,
          ((stage1Work + ((1 + 4 * (2 * r_r + 1) * (n + a_H + 1)) + (4 * (2 * r_r + 1) + 1) + prepBitOps) *
              prot_r.transcriptCopies t + prot_r.transcriptWork t : ℕ) : ℝ) ≤
            C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (prot_r.transcriptCopies t : ℝ) ≤
              ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (δ / 4))) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (pauliHerm (liftedP i))| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j)))))) →
            1 - δ / 4 ≤ probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t))) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ (∀ t : prot_r.Transcript, prot_r.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) →
            probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t)) = 1) := by
  intro L τ_thr A d₀ D_work C_work S_base m_bits k_med p_qft hp_qft N_cap_all p_suf_bits
    prepBitOps stage1Work CalType t_hat liftedP runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hε.ne', hT.ne', hβ0]
  have hS_eq : S_base = ((n + a_H : ℕ) : ℝ) + 0 + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ) := by dsimp only [S_base]; ring
  rcases runs_sbase_parts (n := n) (a_H := a_H) (B_tied := B_tied) (ι := ι)
      hM le_rfl (by positivity) hδ0 hδ1 hS_eq with
    ⟨hS_ge5, hna_S, _, hM_S, hBt_S, h1βL_S, hδ_S, hι_S, hlog4Mδ_S⟩
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge5]
  have hβL_S : β * L ≤ S_base := by linarith only [h1βL_S]
  have hstg1 := runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S
  have hsuf := runs_stage2_suf_bits_bounds p_suf (K_N := 393216) (C_t := ptomo.constC) (q_N := 6)
    (by norm_num) le_rfl ptomo.constC_pos (by omega) hδ0 hδ1 hS_ge5 hδ_S hι_S
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hstg1.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hstg1.2.1
  have hw1_bd : (stage1Work : ℝ) ≤
      5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) :=
    hstg1.2.2.2.2
  have hprep_bit_bd : (prepBitOps : ℝ) ≤ 32 * (1 + ptomo.constC) * S_base ^ 2 := hsuf.2
  have hd0_eq : (pauliCommMatrix liftedP).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedP, d₀]; rw [hcomm]
  have hd0_le_M : d₀ ≤ M := by
    have hrank_le : (pauliCommMatrix P).rank ≤ M := by
      unfold Matrix.rank; exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    exact (Nat.div_le_self _ 2).trans hrank_le
  have hlogd_S : paperLog (2 + (d₀ : ℝ)) ≤ 2 * S_base := by
    have hd0_nn : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
    have h1 : paperLog (2 + (d₀ : ℝ)) ≤ 2 + (d₀ : ℝ) := paperLog_le_self (by linarith only [hd0_nn])
    have h2 : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd0_le_M
    linarith only [h1, h2, hM_S, hS_ge5]
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hyR])]; linarith only [hyR]
    rcases ptomo.estimateCompiledFull (n + 1) M hM liftedP η (δ / 4) hη0 hη1
        (by linarith only [hδ0]) (by linarith only [hδ1]) with
      ⟨B_t, rawProt, hBt_bd, hNt_bd, hlq_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j))))
    let postBitOps : ℕ := B_tied * M * (m_bits + k_med + 16)
    let mappedProt : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_t :=
      CostedBatchProtocol.costedMap postProc postBitOps 0 rawProt
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv]; rw [hA_eq] at hy_worst; linarith only [hy_worst]
      linarith only [h1, h1βL_S]
    have h4k_S : 4 * (2 * (r : ℝ) + 1) ≤ 24 * S_base := by
      have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      rw [hA_eq] at hk_lt_3A; linarith only [hcast, hk_lt_3A, hβL_S]
    have hNt_S_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptCopies t₀ : ℝ) ≤ 393216 * ptomo.constC * S_base ^ 6 := by
      intro t₀
      have h0 := hNt_bd t₀; rw [hd0_eq] at h0
      have hC0 := ptomo.constC_pos.le
      have hS0 : 0 ≤ S_base := by linarith only [hS1]
      have hpow4 : η⁻¹ ^ 4 ≤ (16 * S_base) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 4
      have h1 : ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (δ / 4)) ≤
          ptomo.constC * (16 * S_base) ^ 4 * (2 * S_base) * (3 * S_base) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow4 hC0) hlogd_S (paperLog_pos _).le
            (mul_nonneg hC0 (pow_nonneg (by linarith only [hS0]) 4)))
          hlog4Mδ_S (paperLog_pos _).le
          (mul_nonneg (mul_nonneg hC0 (pow_nonneg (by linarith only [hS0]) 4)) (by linarith only [hS0]))
      have h2 : ptomo.constC * (16 * S_base) ^ 4 * (2 * S_base) * (3 * S_base) =
          393216 * ptomo.constC * S_base ^ 6 := by generalize S_base = S; ring
      exact (h0.trans h1).trans_eq h2
    have hN_cap_raw : ∀ t₀ : rawProt.Transcript, rawProt.transcriptCopies t₀ ≤ N_cap_all := fun t₀ => by
      have h1 : (rawProt.transcriptCopies t₀ : ℝ) ≤ (N_cap_all : ℝ) :=
        (hNt_S_raw t₀).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hwkt_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptWork t₀ : ℝ) ≤ ptomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := fun t₀ =>
      runs_tomo_work_poly_le (extra := 0) hS1 ptomo.timeConst_pos.le hδ0 hδ1 hη0 (le_max_left _ _)
        hna_S hM_S le_rfl (by linarith only [hS1]) hη_worst hδ_S
        (by simpa only [add_zero] using hwk_bd t₀)
    refine ⟨r, B_t, mappedProt, hBt_bd,
      fun t => by
        have h := CostedBatchProtocol.costedMap_transcriptPeakQubits_le postProc postBitOps 0 rawProt hlq_bd t
        simpa using h,
      fun t => CostedBatchProtocol.costedMap_transcriptCopies_le postProc postBitOps 0 rawProt hN_cap_raw t,
      ?_, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro t
      set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
      have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
        have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
        omega
      have hwk_eq : mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + postBitOps := by
        have h := CostedBatchProtocol.costedBind_transcriptWork rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + (0 + 0 + postBitOps) at h
        omega
      rw [hcp_eq, hwk_eq]
      exact runs_stage2_total_work_le (q_N := 6) (D_work := D_work) (sk_deg := sk.polyDeg)
        (K_N := 393216) (K_prep := 42000000) (K_tot := 50000000)
        hS_ge5 ptomo.constC_pos.le ptomo.timeConst_pos.le sk.constC_pos.le
        (by norm_num) (by norm_num) (by norm_num)
        (le_trans (by omega) (le_max_right _ _))
        (le_trans (by omega) (le_max_right _ _))
        hna_S hM_S hBt_S hm_bd hkmed_bd h4k_S hprep_bit_bd (hNt_S_raw t₀) hw1_bd (hwkt_raw t₀)
    · intro _
      refine ⟨rfl, fun t => ?_, fun ρ E _ hE => ?_⟩
      · set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
        have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
          have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
            (fun a => .halt (postProc a) postBitOps 0) t
          change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
          omega
        rw [hcp_eq]; have h := hNt_bd t₀; rwa [hd0_eq] at h
      · rw [CostedBatchProtocol.costedMap_probEvent_out]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, .halt (fun _ => 0) 0 0, Nat.zero_le _,
      fun t => by cases t; exact Nat.zero_le _,
      fun t => by cases t; exact Nat.zero_le _,
      ?_, fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, fun t => by cases t; rfl, fun ρ E _ hE => ?_⟩⟩
    · intro t
      cases t
      have hzero_tr : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptCopies PUnit.unit = 0 := rfl
      have hzero_wk : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptWork PUnit.unit = 0 := rfl
      rw [hzero_tr, hzero_wk, Nat.mul_zero, Nat.add_zero]
      have h0 : ((stage1Work + 0 + (0 + 0) : ℕ) : ℝ) ≤ C_work * S_base ^ D_work :=
        runs_actualWork_assemble (q_prep := 8) (D_work := D_work) (sk_deg := sk.polyDeg)
          (K_prep := 42000000) (K_tot := 50000000)
          hS1 ptomo.constC_pos.le ptomo.timeConst_pos.le sk.constC_pos.le
          (le_trans (by omega) (le_max_right _ _))
          (le_trans (by omega) (le_max_right _ _))
          (by norm_num) (by norm_num)
          hw1_bd (by rw [Nat.cast_zero]; positivity)
          (by rw [Nat.cast_zero]; have := ptomo.timeConst_pos.le; positivity)
          (by rw [Nat.cast_zero]; positivity)
      simpa only [Nat.add_zero] using h0
    · unfold probEvent
      have hfilt : Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => hE
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)),
        (ProbDistribution.constant PUnit.unit x : ℝ) = 1
      rw [hfilt, Fintype.sum_unique]
      simp [ProbDistribution.constant]

/-- **Full Compiled Corollary L.1 — Pauli Pair-Query Branch (`cor_adapt_uccsd_compiled_full_of_tomo`,
    `app_extensions.tex:98–99, 189–260`):**
    **ZERO undischarged TV hypotheses** and **ZERO disconnected `workOps` existentials**!
    Constructs ONE state-independent `CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ)`
    before seeing `ψ`, such that:
    1. Along EVERY transcript `τ` (even on Stage 1 calibration failure):
       - `batchSize τ ≤ 2`,
       - `stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L))`,
       - `stage2LiveQubits τ ≤ 2 * (n + 1) + a_H`,
       - actual executed `actualWork τ ≤ C_work * S_base ^ D_work`.
    2. For EVERY pure trial state `ψ : Ket (QubitVec n)`, its ACTUAL compiled Born-rule transcript
       distribution `P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ` achieves
       probability `≥ 1 - δ` of simultaneously satisfying:
       - `totalQueries τ ≤ O(β^5 * L * x^3 * paperLog (2 + d₀) * paperLog (M / δ))`,
       - `actualWork τ ≤ C_work * S_base ^ D_work`,
       - `∀ b, |output τ b - target b| ≤ ε / 2`! -/
theorem cor_adapt_uccsd_compiled_full_of_tomo (sk : SolovayKitaevSpec)
    (ptomo : PauliTomoCompiledFullOracle sk)
    {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_comp : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_comp.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_comp.Transcript,
        P_comp.batchSize τ ≤ 2 ∧
        P_comp.stage2LiveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_comp.output τ b - target b| ≤ ε / 2)) := by
  intro L d₀ D_work C_work S_base
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hS_ge5 : 5 ≤ S_base := by
    dsimp only [S_base]
    have hna : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hBt : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have hβL : 0 ≤ β * L := by positivity
    have h1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have h2 : 1 ≤ paperLog (Fintype.card ι : ℝ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := ptomo.constC_pos; have := ptomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
      CompiledTwoStageGradProtocol.constZero sk n a_H (fun _ => 0)
    have hwk0 : ∀ τ : P0.Transcript, (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
      rw [CompiledTwoStageGradProtocol.constZero_actualWork, Nat.cast_zero]
      have hS0 : 0 ≤ S_base := by linarith
      positivity
    refine ⟨P0, by rw [CompiledTwoStageGradProtocol.constZero_stage1LiveQubits]; exact Nat.zero_le _,
      fun τ => ⟨by rw [CompiledTwoStageGradProtocol.constZero_batchSize]; exact Nat.zero_le _,
        by rw [CompiledTwoStageGradProtocol.constZero_stage2LiveQubits]; omega,
        hwk0 τ⟩,
      fun ψ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr :=
      (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
        paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
      (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [CompiledTwoStageGradProtocol.constZero_totalQueries,
        CompiledTwoStageGradProtocol.constZero_output, Nat.cast_zero]
      have hC := ptomo.constC_pos; have hd_pos := paperLog_pos (2 + (d₀ : ℝ))
      have hM_pos := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by positivity, hwk0 τ, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
            p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ).normalized
    change 1 - δ ≤ probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
  let hp_qft : 1 ≤ p_qft := le_max_left _ _
  let N_cap_all : ℕ := Nat.ceil (393216 * ptomo.constC * S_base ^ 6)
  let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
    (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
  let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
  let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    runs_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  have hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ β * L := (by positivity); linarith
  have hβL_S : β * L ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; linarith
  have hδ_S : paperLog (1 / δ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; have : 0 ≤ β * L := (by positivity); linarith
  have hι_S : paperLog (Fintype.card ι : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; have : 0 ≤ β * L := (by positivity); linarith
  have htv_qft : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ δ / 16 :=
    (runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S).2.2.2.1
  have htv_suf : (N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ δ / 16 :=
    (runs_stage2_suf_bits_bounds p_suf (K_N := 393216) (C_t := ptomo.constC) (q_N := 6)
      (by norm_num) le_rfl ptomo.constC_pos (by omega) hδ0 hδ1 hS_ge5 hδ_S hι_S).1
  choose rOf batchOf protOf hB_of hlq_of hcap_of hwk_of hbig_of hsmall_of using
    compiled_pauli_full_stage2 sk ptomo (a_H := a_H) hM p_suf hlam hT hβ hε hδ0 hδ1 P β_mat hA_le
  let P_comp : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
    { m_bits := m_bits
      k_med := k_med
      p_qft := p_qft
      hp_qft := hp_qft
      runStage1 := true
      stage1BitOps := m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft
      rOf := rOf
      pSufBitsOf := fun _ => p_suf_bits
      batchOf := batchOf
      prepBitOpsPerCopyOf := fun _ => prepBitOps
      stage2CostedOf := protOf }
  have hwk_all : ∀ τ : P_comp.Transcript, (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
    rw [CompiledTwoStageGradProtocol.actualWork_eq]
    exact hwk_of τ.1 τ.2
  have hm_eq : m_bits = Nat.clog 2 (Nat.ceil (16384 * β * L)) := by
    dsimp only [m_bits]; rw [hA_eq]; congr 2; ring
  refine ⟨P_comp, ?_, fun τ => ⟨hB_of τ.1, ?_, hwk_all τ⟩, fun ψ => ?_⟩
  · change m_bits + a_H + n ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L))
    rw [hm_eq]; omega
  · change (protOf τ.1).transcriptPeakQubits τ.2 + a_H ≤ 2 * (n + 1) + a_H
    have h := hlq_of τ.1 τ.2; omega
  · intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
    have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
    have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
    have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
    have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
    let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
    let QBound : ℝ := (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
      paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)
    have hcal_dom : (P_comp.calQueries : ℝ) ≤ 1441792 * β ^ 5 * L * x ^ 3 *
        paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
      have hx_ge1 : 1 ≤ x := le_max_left _ _
      have hmul1 : 1 ≤ β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ hx_ge1))
          (paperLog_ge_one _)
      have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
      have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
      calc (P_comp.calQueries : ℝ)
          ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
        _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
        _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul1 hbase
        _ = 1441792 * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
    let Good : P_comp.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
    let GoodEv : P_comp.Transcript → Prop := fun τ =>
      (P_comp.totalQueries τ : ℝ) ≤ QBound ∧
      (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P_comp.output τ b - target b| ≤ ε / 2
    let Bad : P_comp.Transcript → Prop := fun τ => ¬ GoodEv τ
    have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_comp.m_bits P_comp.k_med ψ)
        (fun runs => ¬ Good runs) ≤ δ / 4 := by
      refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
      have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
      exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
    have hcond_fail : ∀ runs : P_comp.CalRuns, Good runs →
        probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
      intro runs hgood
      have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
      have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      by_cases hbig : 1 / 4 < A * t_hat runs
      · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
        let k : ℕ := 2 * r + 1
        let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
        let y : ℕ := Nat.ceil (f_tilde / τ_thr)
        let η : ℝ := 1 / (4 * (y : ℝ))
        rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hacc_r⟩
        have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
        rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
        have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
        have hη0 : 0 < η := by
          dsimp only [η]
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          positivity
        have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
        have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
          have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
            rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
          rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
          exact paperLog_four_mul_le hMδ_ge1
        have hx_ge1 : 1 ≤ x := le_max_left _ _
        have hQ_all : ∀ tr : (P_comp.stage2CostedOf runs).Transcript,
            (P_comp.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
          have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
          have hC0 := ptomo.constC_pos.le
          have hlogd0_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
          have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
          have hNt' : ((P_comp.stage2CostedOf runs).transcriptCopies tr : ℝ) ≤
              ptomo.constC * (24 * β * x) ^ 4 * paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ)) :=
            (hN_tr tr).trans (mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 4) hC0) hlogd0_nn)
              hlog_4 hlog4_nn (by positivity))
          have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
          have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
          have htomo_q : ((4 * (2 * P_comp.rOf runs + 1) * (P_comp.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤
              23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
            change ((4 * (2 * rOf runs + 1) * (protOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ _
            rw [hr_eq, Nat.cast_mul]
            have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
            have hsimp : 24 * β * (L / x) * (ptomo.constC * (24 * β * x) ^ 4 *
                  paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ))) =
                23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 *
                  paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
              have hx0 : x ≠ 0 := by linarith only [hx_ge1]
              field_simp [hx0]; ring
            linarith only [h1, hsimp]
          change ((P_comp.calQueries + 4 * (2 * P_comp.rOf runs + 1) *
            (P_comp.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ QBound
          rw [Nat.cast_add]
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := add_le_one_add_bd hC0 hcore
            (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
            (K := 25500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
        have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
            (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
              (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
          intro D
          rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
          have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
          have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
          have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
          unfold calibRatio; rw [hsin_t]
          change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
            (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
          field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
        have hcommon := grad_common_suffix_identity H (MState.pure ψ)
          (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
          (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
        have hmean : ∀ j : Fin M,
            T * probExpect p_suf (fun s =>
              gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))) =
            T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j)))) := by
          intro j
          rw [hcommon (pauliHerm (P j))]
          rw [← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))), liftFlagHerm_negY_pauli (P j)]
          change T * (lamH * calibRatio k t) * ρ_tomo.exp_val (-(pauliHerm (liftedP j))) = _
          rw [MState.exp_val, MState.exp_val, inner_neg_right]
        have hsucc : 1 - δ / 4 ≤ probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ = ρ_tomo := by
            dsimp only [P_comp, ρ_tomo]; rw [hr_eq]
          rw [hstate]
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have hacc' : 1 - δ / 4 ≤ probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply ρ_tomo))
              (fun tr => E_est ((P_comp.stage2CostedOf runs).transcriptOut tr)) := by
            refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
            have htarg_eq : target b =
                ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j))))) := by
              dsimp only [target]; simp_rw [hmean]
            rw [htarg_eq]
            have hft_η : f_tilde * η ≤ τ_thr / 4 := by
              dsimp only [η]
              have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
              linarith only [hft_le_yt]
            exact runs_stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
              (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
              (fun j => by
                rw [abs_neg]
                exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans (by
                  rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (liftedP j))))
              (fun j => by
                have h1 : -(raw j) - -(ρ_tomo.exp_val (pauliHerm (liftedP j))) =
                    -(raw j - ρ_tomo.exp_val (pauliHerm (liftedP j))) := by ring
                rw [h1, abs_neg]; exact hraw j)
          exact hacc'.trans (probEvent_mono _ fun tr htr => by
            rw [not_not]; exact ⟨hQ_all tr, hwk_all ⟨runs, tr⟩, htr⟩)
        have hcompl := probEvent_compl ((P_comp.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl]
      · push Not at hbig
        rcases hsmall_of runs hbig with ⟨_, hcp0, hout0⟩
        have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
        have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
        have hQ_all : ∀ tr : (P_comp.stage2CostedOf runs).Transcript,
            (P_comp.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hzero_tr : P_comp.totalQueries ⟨runs, tr⟩ = P_comp.calQueries := by
            dsimp only [CompiledTwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
          rw [hzero_tr]
          have hC0 := ptomo.constC_pos.le
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hlogd0 : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
          have hx_ge1 : 1 ≤ x := le_max_left _ _
          have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := le_one_add_bd hC0 hcore (by simpa [mul_assoc] using hcal_dom)
            (K := 25500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        have hsucc : 1 ≤ probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have h0_ok : E_est (fun _ => 0) := fun b => by
            dsimp only [E_est]
            rw [zero_sub, abs_neg]
            calc |target b|
                ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
                  p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
              _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
              _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
          have h1 := hout0 (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ) E_est h0_ok
          calc (1 : ℝ)
              = probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
                  (fun tr => E_est ((P_comp.stage2CostedOf runs).transcriptOut tr)) := h1.symm
            _ ≤ probEvent ((P_comp.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
                  (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                    rw [not_not]; exact ⟨hQ_all tr, hwk_all ⟨runs, tr⟩, htr⟩
        have hcompl := probEvent_compl ((P_comp.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_comp.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl, hδ0]
    have hbad_le : probEvent (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤
        δ / 4 + δ / 4 :=
      probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
    have hcompl := probEvent_compl (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
    have hnn : probEvent (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
        probEvent (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
    have hideal : 1 - δ / 2 ≤ probEvent (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      rw [← hnn, hcompl]; linarith only [hbad_le]
    -- DISCHARGE THE TV BOUND UNIFORMLY OVER `ψ`!
    have htv : tvDist (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
        (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 16 + δ / 16 :=
      P_comp.compiledRunLaw_tvDist_le U_H hBE_H.1 p_suf V_suf hV_suf ψ
        (fun _ => N_cap_all) hcap_of htv_qft (fun _ => htv_suf)
    have hdiff := abs_event_diff_le_tvDist
      (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
      (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
    have hlo : probEvent (P_comp.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv -
        probEvent (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv ≤ δ / 8 :=
      (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans (by linarith only [htv])))
    linarith only [hideal, hlo, hδ0]

end CompiledPauliFull

/-! ## Section 5: Full Compiled Corollary L.1 — General Fresh & Retained Branches -/

section CompiledGeneralFull

/-- Per-calibration-outcome Stage 2 compiled General fresh-batch `CostedBatchProtocol` family (`1 < A`). -/
private lemma compiled_general_fresh_full_stage2 (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledFullOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (p_suf : ProbDistribution ι)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
    let hp_qft : 1 ≤ p_qft := le_max_left _ _
    let N_cap_all : ℕ := Nat.ceil (768 * gtomo.constC * S_base ^ 8)
    let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
      (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
    let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
    let stage1Work : ℕ :=
      (2 * k_med + 1) * (m_bits + (compiledInvQFTWord sk m_bits p_qft hp_qft).length +
        4 * (2 ^ m_bits - 1) * (n + a_H + 1)) +
      4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) +
      (m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft)
    let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
    ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (∀ t : prot_r.Transcript, prot_r.transcriptCopies t ≤ N_cap_all) ∧
        (∀ t : prot_r.Transcript,
          ((stage1Work + ((1 + 4 * (2 * r_r + 1) * (n + a_H + 1)) + (4 * (2 * r_r + 1) + 1) + prepBitOps) *
              prot_r.transcriptCopies t + prot_r.transcriptWork t : ℕ) : ℝ) ≤
            C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (∀ t : prot_r.Transcript,
            (prot_r.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / (δ / 4))) ∧
          (∀ t : prot_r.Transcript,
            (prot_r.transcriptPeakQubits t : ℝ) ≤
              gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t))) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧
          (∀ t : prot_r.Transcript, prot_r.transcriptCopies t = 0) ∧
          (∀ t : prot_r.Transcript, prot_r.transcriptPeakQubits t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) →
            probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t)) = 1) := by
  intro L τ_thr A D_work C_work S_base m_bits k_med p_qft hp_qft N_cap_all p_suf_bits
    prepBitOps stage1Work CalType t_hat liftedObs runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hε.ne', hT.ne', hβ0]
  have hS_eq : S_base = ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ) := rfl
  rcases runs_sbase_parts (n := n) (a_H := a_H) (B_tied := B_tied) (ι := ι)
      hM (Nat.cast_nonneg _) (by positivity) hδ0 hδ1 hS_eq with
    ⟨hS_ge5, hna_S, hSQ_S, hM_S, hBt_S, h1βL_S, hδ_S, hι_S, hlog4Mδ_S⟩
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge5]
  have hS0 : 0 ≤ S_base := by linarith only [hS_ge5]
  have hβL_S : β * L ≤ S_base := by linarith only [h1βL_S]
  have hstg1 := runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S
  have hsuf := runs_stage2_suf_bits_bounds p_suf (K_N := 768) (C_t := gtomo.constC) (q_N := 8)
    (by norm_num) (by norm_num) gtomo.constC_pos le_rfl hδ0 hδ1 hS_ge5 hδ_S hι_S
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hstg1.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hstg1.2.1
  have hw1_bd : (stage1Work : ℝ) ≤
      5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) :=
    hstg1.2.2.2.2
  have hprep_bit_bd : (prepBitOps : ℝ) ≤ 32 * (1 + gtomo.constC) * S_base ^ 2 := hsuf.2
  have hlogM_S : paperLog (M : ℝ) ≤ S_base :=
    (paperLog_le_self (by exact_mod_cast (show 1 ≤ M by omega))).trans hM_S
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hyR])]; linarith only [hyR]
    rcases gtomo.estimateFreshCompiledFull (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
        η (δ / 4) hη0 hη1 (by linarith only [hδ0]) (by linarith only [hδ1]) with
      ⟨B_t, rawProt, hBt_bd, hNt_bd, hlq_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
    let postBitOps : ℕ := B_tied * M * (m_bits + k_med + 16)
    let mappedProt : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_t :=
      CostedBatchProtocol.costedMap postProc postBitOps 0 rawProt
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv]; rw [hA_eq] at hy_worst; linarith only [hy_worst]
      linarith only [h1, h1βL_S]
    have h4k_S : 4 * (2 * (r : ℝ) + 1) ≤ 24 * S_base := by
      have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      rw [hA_eq] at hk_lt_3A; linarith only [hcast, hk_lt_3A, hβL_S]
    have hNt_S_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptCopies t₀ : ℝ) ≤ 768 * gtomo.constC * S_base ^ 8 := by
      intro t₀
      have hC0 := gtomo.constC_pos.le
      have hpow2 : η⁻¹ ^ 2 ≤ (16 * S_base) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 2
      have hpow5 : (paperLog (M : ℝ)) ^ 5 ≤ S_base ^ 5 := pow_le_pow_left₀ (paperLog_pos _).le hlogM_S 5
      have h1 := (hNt_bd t₀).trans (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hC0) hpow5 (pow_nonneg (paperLog_pos _).le 5)
          (mul_nonneg hC0 (sq_nonneg _)))
        hlog4Mδ_S (paperLog_pos _).le (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (pow_nonneg hS0 5)))
      have h2 : gtomo.constC * (16 * S_base) ^ 2 * S_base ^ 5 * (3 * S_base) =
          768 * gtomo.constC * S_base ^ 8 := by generalize S_base = S; ring
      exact h1.trans_eq h2
    have hN_cap_raw : ∀ t₀ : rawProt.Transcript, rawProt.transcriptCopies t₀ ≤ N_cap_all := fun t₀ => by
      have h1 : (rawProt.transcriptCopies t₀ : ℝ) ≤ (N_cap_all : ℝ) :=
        (hNt_S_raw t₀).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hwkt_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptWork t₀ : ℝ) ≤ gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := fun t₀ =>
      runs_tomo_work_poly_le (extra := (S_Q : ℝ)) hS1 gtomo.timeConst_pos.le hδ0 hδ1 hη0 (le_max_left _ _)
        hna_S hM_S (Nat.cast_nonneg _) hSQ_S hη_worst hδ_S (hwk_bd t₀)
    refine ⟨r, B_t, mappedProt,
      fun t => CostedBatchProtocol.costedMap_transcriptCopies_le postProc postBitOps 0 rawProt hN_cap_raw t,
      ?_, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro t
      set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
      have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
        have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
        omega
      have hwk_eq : mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + postBitOps := by
        have h := CostedBatchProtocol.costedBind_transcriptWork rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + (0 + 0 + postBitOps) at h
        omega
      rw [hcp_eq, hwk_eq]
      exact runs_stage2_total_work_le (q_N := 8) (D_work := D_work) (sk_deg := sk.polyDeg)
        (K_N := 768) (K_prep := 82000) (K_tot := 6000000)
        hS_ge5 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le
        (by norm_num) (by norm_num) (by norm_num)
        (le_trans (by omega) (le_max_right _ _))
        (le_trans (by omega) (le_max_right _ _))
        hna_S hM_S hBt_S hm_bd hkmed_bd h4k_S hprep_bit_bd (hNt_S_raw t₀) hw1_bd (hwkt_raw t₀)
    · intro _
      refine ⟨rfl, hBt_bd, fun t => ?_, fun t => ?_, fun ρ E _ hE => ?_⟩
      · set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
        have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
          have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
            (fun a => .halt (postProc a) postBitOps 0) t
          change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
          omega
        rw [hcp_eq]; exact hNt_bd t₀
      · set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
        have hlq_eq : mappedProt.transcriptPeakQubits t = rawProt.transcriptPeakQubits t₀ := by
          have h := CostedBatchProtocol.costedBind_transcriptPeakQubits rawProt
            (fun a => .halt (postProc a) postBitOps 0) t
          change mappedProt.transcriptPeakQubits t = max (rawProt.transcriptPeakQubits t₀) 0 at h
          simpa using h
        rw [hlq_eq]; exact hlq_bd t₀
      · rw [CostedBatchProtocol.costedMap_probEvent_out]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, .halt (fun _ => 0) 0 0,
      fun t => by cases t; exact Nat.zero_le _,
      ?_, fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, rfl, fun t => by cases t; rfl, fun t => by cases t; rfl, fun ρ E _ hE => ?_⟩⟩
    · intro t
      cases t
      have hzero_tr : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptCopies PUnit.unit = 0 := rfl
      have hzero_wk : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptWork PUnit.unit = 0 := rfl
      rw [hzero_tr, hzero_wk, Nat.mul_zero, Nat.add_zero]
      have h0 : ((stage1Work + 0 + (0 + 0) : ℕ) : ℝ) ≤ C_work * S_base ^ D_work :=
        runs_actualWork_assemble (q_prep := 10) (D_work := D_work) (sk_deg := sk.polyDeg)
          (K_prep := 82000) (K_tot := 6000000)
          hS1 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le
          (le_trans (by omega) (le_max_right _ _))
          (le_trans (by omega) (le_max_right _ _))
          (by norm_num) (by norm_num)
          hw1_bd (by rw [Nat.cast_zero]; positivity)
          (by rw [Nat.cast_zero]; have := gtomo.timeConst_pos.le; positivity)
          (by rw [Nat.cast_zero]; positivity)
      simpa only [Nat.add_zero] using h0
    · unfold probEvent
      have hfilt : Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => hE
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)),
        (ProbDistribution.constant PUnit.unit x : ℝ) = 1
      rw [hfilt, Fintype.sum_unique]
      simp [ProbDistribution.constant]

/-- Per-calibration-outcome Stage 2 compiled General retained-batch `CostedBatchProtocol` family (`1 < A`). -/
private lemma compiled_general_retained_full_stage2 (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledFullOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (p_suf : ProbDistribution ι)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
    let hp_qft : 1 ≤ p_qft := le_max_left _ _
    let N_cap_all : ℕ := Nat.ceil (768 * gtomo.constC * S_base ^ 8)
    let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
      (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
    let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
    let stage1Work : ℕ :=
      (2 * k_med + 1) * (m_bits + (compiledInvQFTWord sk m_bits p_qft hp_qft).length +
        4 * (2 ^ m_bits - 1) * (n + a_H + 1)) +
      4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) +
      (m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft)
    let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
    ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (∀ t : prot_r.Transcript, prot_r.transcriptCopies t ≤ N_cap_all) ∧
        (∀ t : prot_r.Transcript,
          ((stage1Work + ((1 + 4 * (2 * r_r + 1) * (n + a_H + 1)) + (4 * (2 * r_r + 1) + 1) + prepBitOps) *
              prot_r.transcriptCopies t + prot_r.transcriptWork t : ℕ) : ℝ) ≤
            C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (∀ t : prot_r.Transcript,
            (prot_r.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 4))) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t))) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧
          (∀ t : prot_r.Transcript, prot_r.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) →
            probEvent (prot_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (prot_r.transcriptOut t)) = 1) := by
  intro L τ_thr A D_work C_work S_base m_bits k_med p_qft hp_qft N_cap_all p_suf_bits
    prepBitOps stage1Work CalType t_hat liftedObs runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hε.ne', hT.ne', hβ0]
  have hS_eq : S_base = ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ) := rfl
  rcases runs_sbase_parts (n := n) (a_H := a_H) (B_tied := B_tied) (ι := ι)
      hM (Nat.cast_nonneg _) (by positivity) hδ0 hδ1 hS_eq with
    ⟨hS_ge5, hna_S, hSQ_S, hM_S, hBt_S, h1βL_S, hδ_S, hι_S, hlog4Mδ_S⟩
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge5]
  have hS0 : 0 ≤ S_base := by linarith only [hS_ge5]
  have hβL_S : β * L ≤ S_base := by linarith only [h1βL_S]
  have hstg1 := runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S
  have hsuf := runs_stage2_suf_bits_bounds p_suf (K_N := 768) (C_t := gtomo.constC) (q_N := 8)
    (by norm_num) (by norm_num) gtomo.constC_pos le_rfl hδ0 hδ1 hS_ge5 hδ_S hι_S
  have hm_bd : (m_bits : ℝ) ≤ 5 * S_base := hstg1.1
  have hkmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * S_base := hstg1.2.1
  have hw1_bd : (stage1Work : ℝ) ≤
      5000000 * (1 + sk.constC) * (32 : ℝ) ^ sk.polyDeg * S_base ^ (sk.polyDeg + 3) :=
    hstg1.2.2.2.2
  have hprep_bit_bd : (prepBitOps : ℝ) ≤ 32 * (1 + gtomo.constC) * S_base ^ 2 := hsuf.2
  have hlogM_S : paperLog (M : ℝ) ≤ S_base :=
    (paperLog_le_self (by exact_mod_cast (show 1 ≤ M by omega))).trans hM_S
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hyR])]; linarith only [hyR]
    rcases gtomo.estimateRetainedCompiledFull (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
        η (δ / 4) hη0 hη1 (by linarith only [hδ0]) (by linarith only [hδ1]) with
      ⟨B_t, rawProt, hBt_bd, hNt_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
    let postBitOps : ℕ := B_tied * M * (m_bits + k_med + 16)
    let mappedProt : CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_t :=
      CostedBatchProtocol.costedMap postProc postBitOps 0 rawProt
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv]; rw [hA_eq] at hy_worst; linarith only [hy_worst]
      linarith only [h1, h1βL_S]
    have h4k_S : 4 * (2 * (r : ℝ) + 1) ≤ 24 * S_base := by
      have hcast : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
      rw [hA_eq] at hk_lt_3A; linarith only [hcast, hk_lt_3A, hβL_S]
    have hNt_S_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptCopies t₀ : ℝ) ≤ 768 * gtomo.constC * S_base ^ 8 := by
      intro t₀
      have hC0 := gtomo.constC_pos.le
      have hpow2 : η⁻¹ ^ 2 ≤ (16 * S_base) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 2
      have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ S_base ^ 5 :=
        (pow_le_pow_left₀ (paperLog_pos _).le hlogM_S 4).trans (pow_le_pow_right₀ hS1 (by omega))
      have h1 := (hNt_bd t₀).trans (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hC0) hpow4 (pow_nonneg (paperLog_pos _).le 4)
          (mul_nonneg hC0 (sq_nonneg _)))
        hlog4Mδ_S (paperLog_pos _).le (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (pow_nonneg hS0 5)))
      have h2 : gtomo.constC * (16 * S_base) ^ 2 * S_base ^ 5 * (3 * S_base) =
          768 * gtomo.constC * S_base ^ 8 := by generalize S_base = S; ring
      exact h1.trans_eq h2
    have hN_cap_raw : ∀ t₀ : rawProt.Transcript, rawProt.transcriptCopies t₀ ≤ N_cap_all := fun t₀ => by
      have h1 : (rawProt.transcriptCopies t₀ : ℝ) ≤ (N_cap_all : ℝ) :=
        (hNt_S_raw t₀).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hwkt_raw : ∀ t₀ : rawProt.Transcript,
        (rawProt.transcriptWork t₀ : ℝ) ≤ gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := fun t₀ =>
      runs_tomo_work_poly_le (extra := (S_Q : ℝ)) hS1 gtomo.timeConst_pos.le hδ0 hδ1 hη0 (le_max_left _ _)
        hna_S hM_S (Nat.cast_nonneg _) hSQ_S hη_worst hδ_S (hwk_bd t₀)
    refine ⟨r, B_t, mappedProt,
      fun t => CostedBatchProtocol.costedMap_transcriptCopies_le postProc postBitOps 0 rawProt hN_cap_raw t,
      ?_, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro t
      set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
      have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
        have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
        omega
      have hwk_eq : mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + postBitOps := by
        have h := CostedBatchProtocol.costedBind_transcriptWork rawProt
          (fun a => .halt (postProc a) postBitOps 0) t
        change mappedProt.transcriptWork t = rawProt.transcriptWork t₀ + (0 + 0 + postBitOps) at h
        omega
      rw [hcp_eq, hwk_eq]
      exact runs_stage2_total_work_le (q_N := 8) (D_work := D_work) (sk_deg := sk.polyDeg)
        (K_N := 768) (K_prep := 82000) (K_tot := 6000000)
        hS_ge5 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le
        (by norm_num) (by norm_num) (by norm_num)
        (le_trans (by omega) (le_max_right _ _))
        (le_trans (by omega) (le_max_right _ _))
        hna_S hM_S hBt_S hm_bd hkmed_bd h4k_S hprep_bit_bd (hNt_S_raw t₀) hw1_bd (hwkt_raw t₀)
    · intro _
      refine ⟨rfl, hBt_bd, fun t => ?_, fun ρ E _ hE => ?_⟩
      · set t₀ : rawProt.Transcript := (CostedBatchProtocol.costedBindTranscriptEquiv rawProt _ t).1
        have hcp_eq : mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ := by
          have h := CostedBatchProtocol.costedBind_transcriptCopies rawProt
            (fun a => .halt (postProc a) postBitOps 0) t
          change mappedProt.transcriptCopies t = rawProt.transcriptCopies t₀ + 0 at h
          omega
        rw [hcp_eq]; exact hNt_bd t₀
      · rw [CostedBatchProtocol.costedMap_probEvent_out]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, .halt (fun _ => 0) 0 0,
      fun t => by cases t; exact Nat.zero_le _,
      ?_, fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, rfl, fun t => by cases t; rfl, fun ρ E _ hE => ?_⟩⟩
    · intro t
      cases t
      have hzero_tr : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptCopies PUnit.unit = 0 := rfl
      have hzero_wk : (CostedBatchProtocol.halt (fun _ : Fin B_tied => (0 : ℝ)) 0 0 :
          CostedBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) 0).transcriptWork PUnit.unit = 0 := rfl
      rw [hzero_tr, hzero_wk, Nat.mul_zero, Nat.add_zero]
      have h0 : ((stage1Work + 0 + (0 + 0) : ℕ) : ℝ) ≤ C_work * S_base ^ D_work :=
        runs_actualWork_assemble (q_prep := 10) (D_work := D_work) (sk_deg := sk.polyDeg)
          (K_prep := 82000) (K_tot := 6000000)
          hS1 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le
          (le_trans (by omega) (le_max_right _ _))
          (le_trans (by omega) (le_max_right _ _))
          (by norm_num) (by norm_num)
          hw1_bd (by rw [Nat.cast_zero]; positivity)
          (by rw [Nat.cast_zero]; have := gtomo.timeConst_pos.le; positivity)
          (by rw [Nat.cast_zero]; positivity)
      simpa only [Nat.add_zero] using h0
    · unfold probEvent
      have hfilt : Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => hE
      change ∑ x ∈ Finset.univ.filter (fun _ : PUnit => E (fun _ => 0)),
        (ProbDistribution.constant PUnit.unit x : ℝ) = 1
      rw [hfilt, Fintype.sum_unique]
      simp [ProbDistribution.constant]

/-- **Full Compiled Corollary L.1 — General Fresh-Batch Branch (`cor_adapt_uccsd_compiled_general_fresh_full_of_tomo`):**
    ZERO undischarged TV hypotheses and ZERO disconnected `workOps` existentials! -/
theorem cor_adapt_uccsd_compiled_general_fresh_full_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledFullOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_fresh : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2)) := by
  intro L D_work C_work S_base
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hS_ge5 : 5 ≤ S_base := by
    dsimp only [S_base]
    have hna : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hBt : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have hβL : 0 ≤ β * L := by positivity
    have h1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have h2 : 1 ≤ paperLog (Fintype.card ι : ℝ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := gtomo.constC_pos; have := gtomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
      CompiledTwoStageGradProtocol.constZero sk n a_H (fun _ => 0)
    have hwk0 : ∀ τ : P0.Transcript, (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
      rw [CompiledTwoStageGradProtocol.constZero_actualWork, Nat.cast_zero]
      have hS0 : 0 ≤ S_base := by linarith only [hS_ge5]
      positivity
    refine ⟨P0, by rw [CompiledTwoStageGradProtocol.constZero_stage1LiveQubits]; exact Nat.zero_le _,
      hwk0, fun ψ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr :=
      (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (P0.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
        ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [CompiledTwoStageGradProtocol.constZero_totalQueries,
        CompiledTwoStageGradProtocol.constZero_batchSize,
        CompiledTwoStageGradProtocol.constZero_stage2LiveQubits,
        CompiledTwoStageGradProtocol.constZero_output]
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity, ?_, hwk0 τ, fun b => ?_⟩
      · have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
        have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg _
        have hterm : 0 ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
        have h1 : (a_H : ℝ) ≤ (S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          linarith only [hSQ0, hterm]
        exact h1.trans (le_mul_of_one_le_left (by linarith only [hSQ0, haH0, hterm]) (by linarith only [hC]))
      · rw [zero_sub, abs_neg]
        calc |target b|
            ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
          _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
          _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ).normalized
    change 1 - δ ≤ probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
  let hp_qft : 1 ≤ p_qft := le_max_left _ _
  let N_cap_all : ℕ := Nat.ceil (768 * gtomo.constC * S_base ^ 8)
  let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
    (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
  let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
  let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    runs_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  have hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; have : 0 ≤ β * L := (by positivity); linarith
  have hβL_S : β * L ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; linarith
  have hδ_S : paperLog (1 / δ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ β * L := (by positivity); linarith
  have hι_S : paperLog (Fintype.card ι : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ β * L := (by positivity); linarith
  have htv_qft : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ δ / 16 :=
    (runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S).2.2.2.1
  have htv_suf : (N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ δ / 16 :=
    (runs_stage2_suf_bits_bounds p_suf (K_N := 768) (C_t := gtomo.constC) (q_N := 8)
      (by norm_num) (by norm_num) gtomo.constC_pos le_rfl hδ0 hδ1 hS_ge5 hδ_S hι_S).1
  choose rOf batchOf protOf hcap_of hwk_of hbig_of hsmall_of using
    compiled_general_fresh_full_stage2 sk gtomo (a_H := a_H) hM hSQ p_suf hlam hT hβ hε hδ0 hδ1
      Q hQ U_Q hBE_Q β_mat hA_le
  let P_fresh : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
    { m_bits := m_bits
      k_med := k_med
      p_qft := p_qft
      hp_qft := hp_qft
      runStage1 := true
      stage1BitOps := m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft
      rOf := rOf
      pSufBitsOf := fun _ => p_suf_bits
      batchOf := batchOf
      prepBitOpsPerCopyOf := fun _ => prepBitOps
      stage2CostedOf := protOf }
  have hwk_all : ∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
    rw [CompiledTwoStageGradProtocol.actualWork_eq]
    exact hwk_of τ.1 τ.2
  have hm_eq : m_bits = Nat.clog 2 (Nat.ceil (16384 * β * L)) := by
    dsimp only [m_bits]; rw [hA_eq]; congr 2; ring
  refine ⟨P_fresh, ?_, hwk_all, fun ψ => ?_⟩
  · change m_bits + a_H + n ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L))
    rw [hm_eq]; omega
  · intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _; have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
    have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
    have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
    have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
    let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
    let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)
    let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2
    let LQBound : ℝ := (576 * (1 + gtomo.constC)) *
      ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hcal_dom : (P_fresh.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
      have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1)
          (one_le_pow₀ hlogM_ge1)
      have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
      have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
      calc (P_fresh.calQueries : ℝ)
          ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
        _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
        _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 5) :=
            mul_le_mul_of_nonneg_left hmul1 hbase
        _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by ring
    let Good : P_fresh.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
    let GoodEv : P_fresh.Transcript → Prop := fun τ =>
      (P_fresh.totalQueries τ : ℝ) ≤ QBound ∧ (P_fresh.batchSize τ : ℝ) ≤ BBound ∧
      (P_fresh.stage2LiveQubits τ : ℝ) ≤ LQBound ∧ (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2
    let Bad : P_fresh.Transcript → Prop := fun τ => ¬ GoodEv τ
    have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_fresh.m_bits P_fresh.k_med ψ)
        (fun runs => ¬ Good runs) ≤ δ / 4 := by
      refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
      have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
      exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
    have hcond_fail : ∀ runs : P_fresh.CalRuns, Good runs →
        probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
      intro runs hgood
      have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
      have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      by_cases hbig : 1 / 4 < A * t_hat runs
      · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
        let k : ℕ := 2 * r + 1
        let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
        let y : ℕ := Nat.ceil (f_tilde / τ_thr)
        let η : ℝ := 1 / (4 * (y : ℝ))
        rcases hbig_of runs hbig with ⟨hr_eq, hBt_bd, hN_tr, hlq_tr, hacc_r⟩
        have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
        rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
        have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
        have hη0 : 0 < η := by
          dsimp only [η]
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          positivity
        have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
        have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
        have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
        have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
          have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
          linarith only [h1, show (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 by ring]
        have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
          have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
            rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
          rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
          exact paperLog_four_mul_le hMδ_ge1
        have hC0 := gtomo.constC_pos.le
        have hlogM2 : 0 ≤ (paperLog (M : ℝ)) ^ 2 := pow_nonneg (paperLog_pos _).le 2
        have hlogM5 : 0 ≤ (paperLog (M : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
        have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
        have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
          dsimp only [BBound]
          calc (batchOf runs : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := hBt_bd
            _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM2
            _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by ring
        have hLQ_all : ∀ tr : (P_fresh.stage2CostedOf runs).Transcript,
            (P_fresh.stage2LiveQubits ⟨runs, tr⟩ : ℝ) ≤ LQBound := by
          intro tr
          dsimp only [LQBound, CompiledTwoStageGradProtocol.stage2LiveQubits]
          rw [Nat.cast_add]
          have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
          have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
          have hn10 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hterm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
          have hstep1 : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ≤
              gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hn10) hlogM2
            have hcm := mul_le_mul_of_nonneg_left (show (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
              (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 by linarith only [hmul]) hC0
            linarith only [hcm]
          have hlq_bd' : ((protOf runs).transcriptPeakQubits tr : ℝ) ≤
              gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := hlq_tr tr
          have hC_SQ : gtomo.constC * (S_Q : ℝ) ≤ 576 * (1 + gtomo.constC) * (S_Q : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC0]) hSQ0
          have hC_aH : (a_H : ℝ) ≤ 576 * (1 + gtomo.constC) * (a_H : ℝ) :=
            le_mul_of_one_le_left haH0 (by linarith only [hC0])
          have hC_n : gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) ≤
              576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
            rw [show gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) =
                (576 * gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right (by linarith only [hC0]) hterm
          have h1_rhs : (576 * (1 + gtomo.constC)) *
                ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) =
              576 * (1 + gtomo.constC) * (S_Q : ℝ) + 576 * (1 + gtomo.constC) * (a_H : ℝ) +
                576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ring
          have h1_lhs : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) =
              gtomo.constC * (S_Q : ℝ) + (a_H : ℝ) +
                gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) := by ring
          linarith only [hlq_bd', hstep1, hC_SQ, hC_aH, hC_n, h1_lhs, h1_rhs]
        have hQ_all : ∀ tr : (P_fresh.stage2CostedOf runs).Transcript,
            (P_fresh.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hNt' := (hN_tr tr).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM5) hlog_4 hlog4_nn (by positivity))
          have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
          have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
          have htomo_q : ((4 * (2 * P_fresh.rOf runs + 1) * (P_fresh.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
            change ((4 * (2 * rOf runs + 1) * (protOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ _
            rw [hr_eq, Nat.cast_mul]
            have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
            have hx0 : x ≠ 0 := by linarith only [hx_ge1]
            linarith only [h1, show 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
                (paperLog (M : ℝ)) ^ 5 * (3 * paperLog ((M : ℝ) / δ))) =
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) by
              field_simp [hx0]; ring]
          change ((P_fresh.calQueries + 4 * (2 * P_fresh.rOf runs + 1) *
            (P_fresh.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ QBound
          rw [Nat.cast_add]
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := add_le_one_add_bd hC0 hcore
            (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
            (K := 1500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
        have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
            (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
              (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
          intro D
          rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
          have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
          have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
          have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
          unfold calibRatio; rw [hsin_t]
          change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
            (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
          field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
        have hcommon := grad_common_suffix_identity H (MState.pure ψ)
          (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
          (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
        have hmean : ∀ j : Fin M,
            T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
            T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
          rw [hcommon (Q j), ← liftFlagState_exp_val _ (negYFlagOp (Q j))]
          rfl
        have hsucc : 1 - δ / 4 ≤ probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ = ρ_tomo := by
            dsimp only [P_fresh, ρ_tomo]; rw [hr_eq]
          rw [hstate]
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have hacc' : 1 - δ / 4 ≤ probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply ρ_tomo))
              (fun tr => E_est ((P_fresh.stage2CostedOf runs).transcriptOut tr)) := by
            refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
            have htarg_eq : target b =
                ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) := by
              dsimp only [target]; simp_rw [hmean]
            rw [htarg_eq]
            have hft_η : f_tilde * η ≤ τ_thr / 4 := by
              dsimp only [η]
              have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
              linarith only [hft_le_yt]
            exact runs_stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
              (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
              (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j)) hraw
          exact hacc'.trans (probEvent_mono _ fun tr htr => by
            rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_all tr, hwk_all ⟨runs, tr⟩, htr⟩)
        have hcompl := probEvent_compl ((P_fresh.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl]
      · push Not at hbig
        rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hlq0, hout0⟩
        have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
        have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
        have hQ_all : ∀ tr : (P_fresh.stage2CostedOf runs).Transcript,
            (P_fresh.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hzero_tr : P_fresh.totalQueries ⟨runs, tr⟩ = P_fresh.calQueries := by
            dsimp only [CompiledTwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
          rw [hzero_tr]
          have hC0 := gtomo.constC_pos.le
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := le_one_add_bd hC0 hcore (by simpa [mul_assoc] using hcal_dom)
            (K := 1500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
          rw [hB0, Nat.cast_zero]; dsimp only [BBound]; have := gtomo.constC_pos; positivity
        have hLQ_all : ∀ tr : (P_fresh.stage2CostedOf runs).Transcript,
            (P_fresh.stage2LiveQubits ⟨runs, tr⟩ : ℝ) ≤ LQBound := by
          intro tr
          change (((protOf runs).transcriptPeakQubits tr + a_H : ℕ) : ℝ) ≤ _
          rw [hlq0 tr, Nat.zero_add]
          dsimp only [LQBound]
          have hC0 := gtomo.constC_pos.le
          have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
          have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg _
          have hterm : 0 ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
          have h1 : (a_H : ℝ) ≤ (S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
            linarith only [hSQ0, hterm]
          exact h1.trans (le_mul_of_one_le_left (by linarith only [hSQ0, haH0, hterm]) (by linarith only [hC0]))
        have hsucc : 1 ≤ probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have h0_ok : E_est (fun _ => 0) := fun b => by
            dsimp only [E_est]
            rw [zero_sub, abs_neg]
            calc |target b|
                ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
              _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
              _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
          have h1 := hout0 (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ) E_est h0_ok
          calc (1 : ℝ)
              = probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
                  (fun tr => E_est ((P_fresh.stage2CostedOf runs).transcriptOut tr)) := h1.symm
            _ ≤ probEvent ((P_fresh.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
                  (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                    rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_all tr, hwk_all ⟨runs, tr⟩, htr⟩
        have hcompl := probEvent_compl ((P_fresh.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl, hδ0]
    have hbad_le : probEvent (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤
        δ / 4 + δ / 4 :=
      probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
    have hcompl := probEvent_compl (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
    have hnn : probEvent (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
        probEvent (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
    have hideal : 1 - δ / 2 ≤ probEvent (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      rw [← hnn, hcompl]; linarith only [hbad_le]
    have htv : tvDist (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
        (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 16 + δ / 16 :=
      P_fresh.compiledRunLaw_tvDist_le U_H hBE_H.1 p_suf V_suf hV_suf ψ
        (fun _ => N_cap_all) hcap_of htv_qft (fun _ => htv_suf)
    have hdiff := abs_event_diff_le_tvDist
      (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
      (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
    have hlo : probEvent (P_fresh.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv -
        probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv ≤ δ / 8 :=
      (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans (by linarith only [htv])))
    linarith only [hideal, hlo, hδ0]

/-- **Full Compiled Corollary L.1 — General Retained-Batch Branch (`cor_adapt_uccsd_compiled_general_retained_full_of_tomo`):**
    ZERO undischarged TV hypotheses and ZERO disconnected `workOps` existentials! -/
theorem cor_adapt_uccsd_compiled_general_retained_full_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledFullOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_ret : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2)) := by
  intro L D_work C_work S_base
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hS_ge5 : 5 ≤ S_base := by
    dsimp only [S_base]
    have hna : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hBt : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have hβL : 0 ≤ β * L := by positivity
    have h1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have h2 : 1 ≤ paperLog (Fintype.card ι : ℝ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := gtomo.constC_pos; have := gtomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
      CompiledTwoStageGradProtocol.constZero sk n a_H (fun _ => 0)
    have hwk0 : ∀ τ : P0.Transcript, (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
      rw [CompiledTwoStageGradProtocol.constZero_actualWork, Nat.cast_zero]
      have hS0 : 0 ≤ S_base := by linarith only [hS_ge5]
      positivity
    refine ⟨P0, by rw [CompiledTwoStageGradProtocol.constZero_stage1LiveQubits]; exact Nat.zero_le _,
      hwk0, fun ψ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr :=
      (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      (P0.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [CompiledTwoStageGradProtocol.constZero_totalQueries,
        CompiledTwoStageGradProtocol.constZero_batchSize,
        CompiledTwoStageGradProtocol.constZero_output]
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity, hwk0 τ, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ).normalized
    change 1 - δ ≤ probEvent (P0.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let p_qft := max 1 (Nat.clog 2 (Nat.ceil (16 * (((2 * k_med + 1) * m_bits ^ 2 + 1 : ℕ) : ℝ) / δ)))
  let hp_qft : 1 ≤ p_qft := le_max_left _ _
  let N_cap_all : ℕ := Nat.ceil (768 * gtomo.constC * S_base ^ 8)
  let p_suf_bits : ℕ := max 1 (Nat.clog 2 (Nat.ceil
    (16 * ((N_cap_all + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) / δ)))
  let prepBitOps : ℕ := Nat.clog 2 (max 2 (Fintype.card ι)) * p_suf_bits
  let CalType := Fin (2 * k_med + 1) → Fin (2 ^ m_bits)
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    runs_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  have hna_S : ((n + a_H : ℕ) : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; have : 0 ≤ β * L := (by positivity); linarith
  have hβL_S : β * L ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _; linarith
  have hδ_S : paperLog (1 / δ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (Fintype.card ι : ℝ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ β * L := (by positivity); linarith
  have hι_S : paperLog (Fintype.card ι : ℝ) ≤ S_base := by
    dsimp only [S_base]; have := (paperLog_pos (1 / δ)).le
    have : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (B_tied : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ β * L := (by positivity); linarith
  have htv_qft : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ δ / 16 :=
    (runs_stage1_compiled_bounds sk hδ0 hδ1 hA_le hA_eq hS_ge5 hna_S hβL_S hδ_S).2.2.2.1
  have htv_suf : (N_cap_all : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_suf_bits : ℝ)) ≤ δ / 16 :=
    (runs_stage2_suf_bits_bounds p_suf (K_N := 768) (C_t := gtomo.constC) (q_N := 8)
      (by norm_num) (by norm_num) gtomo.constC_pos le_rfl hδ0 hδ1 hS_ge5 hδ_S hι_S).1
  choose rOf batchOf protOf hcap_of hwk_of hbig_of hsmall_of using
    compiled_general_retained_full_stage2 sk gtomo (a_H := a_H) hM hSQ p_suf hlam hT hβ hε hδ0 hδ1
      Q hQ U_Q hBE_Q β_mat hA_le
  let P_ret : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ) :=
    { m_bits := m_bits
      k_med := k_med
      p_qft := p_qft
      hp_qft := hp_qft
      runStage1 := true
      stage1BitOps := m_bits ^ 2 * sk.bitOps 2 p_qft + (2 * k_med + 1) * m_bits ^ 2 + p_qft
      rOf := rOf
      pSufBitsOf := fun _ => p_suf_bits
      batchOf := batchOf
      prepBitOpsPerCopyOf := fun _ => prepBitOps
      stage2CostedOf := protOf }
  have hwk_all : ∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := fun τ => by
    rw [CompiledTwoStageGradProtocol.actualWork_eq]
    exact hwk_of τ.1 τ.2
  have hm_eq : m_bits = Nat.clog 2 (Nat.ceil (16384 * β * L)) := by
    dsimp only [m_bits]; rw [hA_eq]; congr 2; ring
  refine ⟨P_ret, ?_, hwk_all, fun ψ => ?_⟩
  · change m_bits + a_H + n ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L))
    rw [hm_eq]; omega
  · intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _; have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
    have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
    have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
    have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
    let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
    let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)
    let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hcal_dom : (P_ret.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
        (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
      have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1)
          (one_le_pow₀ hlogM_ge1)
      have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
      have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
      calc (P_ret.calQueries : ℝ)
          ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
        _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
        _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left hmul1 hbase
        _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by ring
    let Good : P_ret.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
    let GoodEv : P_ret.Transcript → Prop := fun τ =>
      (P_ret.totalQueries τ : ℝ) ≤ QBound ∧ (P_ret.batchSize τ : ℝ) ≤ BBound ∧
      (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
      ∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2
    let Bad : P_ret.Transcript → Prop := fun τ => ¬ GoodEv τ
    have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_ret.m_bits P_ret.k_med ψ)
        (fun runs => ¬ Good runs) ≤ δ / 4 := by
      refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
      have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
      exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
    have hcond_fail : ∀ runs : P_ret.CalRuns, Good runs →
        probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
      intro runs hgood
      have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
      have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      by_cases hbig : 1 / 4 < A * t_hat runs
      · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
        let k : ℕ := 2 * r + 1
        let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
        let y : ℕ := Nat.ceil (f_tilde / τ_thr)
        let η : ℝ := 1 / (4 * (y : ℝ))
        rcases hbig_of runs hbig with ⟨hr_eq, hBt_bd, hN_tr, hacc_r⟩
        have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
        rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
        have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
        have hη0 : 0 < η := by
          dsimp only [η]
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          positivity
        have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
        have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
        have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
        have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
          have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
          linarith only [h1, show (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 by ring]
        have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
          have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
            rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
          rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
          exact paperLog_four_mul_le hMδ_ge1
        have hC0 := gtomo.constC_pos.le
        have hlogM4 : 0 ≤ (paperLog (M : ℝ)) ^ 4 := pow_nonneg (paperLog_pos _).le 4
        have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
        have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
          dsimp only [BBound]
          calc (batchOf runs : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := hBt_bd
            _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 4 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4
            _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 := by ring
        have hQ_all : ∀ tr : (P_ret.stage2CostedOf runs).Transcript,
            (P_ret.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hNt' := (hN_tr tr).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4) hlog_4 hlog4_nn (by positivity))
          have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
          have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
          have htomo_q : ((4 * (2 * P_ret.rOf runs + 1) * (P_ret.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
            change ((4 * (2 * rOf runs + 1) * (protOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ _
            rw [hr_eq, Nat.cast_mul]
            have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
            have hx0 : x ≠ 0 := by linarith only [hx_ge1]
            linarith only [h1, show 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
                (paperLog (M : ℝ)) ^ 4 * (3 * paperLog ((M : ℝ) / δ))) =
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) by
              field_simp [hx0]; ring]
          change ((P_ret.calQueries + 4 * (2 * P_ret.rOf runs + 1) *
            (P_ret.stage2CostedOf runs).transcriptCopies tr : ℕ) : ℝ) ≤ QBound
          rw [Nat.cast_add]
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := add_le_one_add_bd hC0 hcore
            (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
            (K := 1500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
        have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
            (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
              (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
          intro D
          rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
          have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
          have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
          have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
          unfold calibRatio; rw [hsin_t]
          change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
            (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
          field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
        have hcommon := grad_common_suffix_identity H (MState.pure ψ)
          (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
          (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
        have hmean : ∀ j : Fin M,
            T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
            T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
          rw [hcommon (Q j), ← liftFlagState_exp_val _ (negYFlagOp (Q j))]
          rfl
        have hsucc : 1 - δ / 4 ≤ probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ = ρ_tomo := by
            dsimp only [P_ret, ρ_tomo]; rw [hr_eq]
          rw [hstate]
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have hacc' : 1 - δ / 4 ≤ probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply ρ_tomo))
              (fun tr => E_est ((P_ret.stage2CostedOf runs).transcriptOut tr)) := by
            refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
            have htarg_eq : target b =
                ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) := by
              dsimp only [target]; simp_rw [hmean]
            rw [htarg_eq]
            have hft_η : f_tilde * η ≤ τ_thr / 4 := by
              dsimp only [η]
              have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
              linarith only [hft_le_yt]
            exact runs_stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
              (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
              (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j)) hraw
          exact hacc'.trans (probEvent_mono _ fun tr htr => by
            rw [not_not]; exact ⟨hQ_all tr, hB_tot, hwk_all ⟨runs, tr⟩, htr⟩)
        have hcompl := probEvent_compl ((P_ret.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl]
      · push Not at hbig
        rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hout0⟩
        have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
        have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
        have hQ_all : ∀ tr : (P_ret.stage2CostedOf runs).Transcript,
            (P_ret.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hzero_tr : P_ret.totalQueries ⟨runs, tr⟩ = P_ret.calQueries := by
            dsimp only [CompiledTwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
          rw [hzero_tr]
          have hC0 := gtomo.constC_pos.le
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := le_one_add_bd hC0 hcore (by simpa [mul_assoc] using hcal_dom)
            (K := 1500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
          rw [hB0, Nat.cast_zero]; dsimp only [BBound]; have := gtomo.constC_pos; positivity
        have hsucc : 1 ≤ probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have h0_ok : E_est (fun _ => 0) := fun b => by
            dsimp only [E_est]
            rw [zero_sub, abs_neg]
            calc |target b|
                ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
              _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
              _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
          have h1 := hout0 (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ) E_est h0_ok
          calc (1 : ℝ)
              = probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
                  (fun tr => E_est ((P_ret.stage2CostedOf runs).transcriptOut tr)) := h1.symm
            _ ≤ probEvent ((P_ret.stage2CostedOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
                  (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                    rw [not_not]; exact ⟨hQ_all tr, hB_tot, hwk_all ⟨runs, tr⟩, htr⟩
        have hcompl := probEvent_compl ((P_ret.stage2CostedOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl, hδ0]
    have hbad_le : probEvent (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤
        δ / 4 + δ / 4 :=
      probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
    have hcompl := probEvent_compl (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
    have hnn : probEvent (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
        probEvent (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
    have hideal : 1 - δ / 2 ≤ probEvent (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      rw [← hnn, hcompl]; linarith only [hbad_le]
    have htv : tvDist (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
        (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 16 + δ / 16 :=
      P_ret.compiledRunLaw_tvDist_le U_H hBE_H.1 p_suf V_suf hV_suf ψ
        (fun _ => N_cap_all) hcap_of htv_qft (fun _ => htv_suf)
    have hdiff := abs_event_diff_le_tvDist
      (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ)
      (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
    have hlo : probEvent (P_ret.idealStage1AndStateLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv -
        probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv ≤ δ / 8 :=
      (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans (by linarith only [htv])))
    linarith only [hideal, hlo, hδ0]

/-- **Full Compiled Corollary L.1 — Combined General Fresh & Retained Branches
    (`cor_adapt_uccsd_compiled_general_full_of_tomo`, `app_extensions.tex:98–99, 189–260`):**
    **ZERO undischarged TV hypotheses** and **ZERO disconnected `workOps` existentials**!
    Produces state-independent `CompiledTwoStageGradProtocol`s for BOTH the fresh-batch and
    retained-batch branches with actual executed `actualWork τ ≤ C_work * S_base ^ D_work` along
    every transcript and unconditional Born-rule accuracy `≥ 1 - δ` for every pure state `ψ`! -/
theorem cor_adapt_uccsd_compiled_general_full_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledFullOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    (∃ P_fresh : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2))) ∧
    (∃ P_ret : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2))) :=
  ⟨cor_adapt_uccsd_compiled_general_fresh_full_of_tomo sk gtomo hM hSQ H hlam U_H hBE_H
      Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1,
   cor_adapt_uccsd_compiled_general_retained_full_of_tomo sk gtomo hM hSQ H hlam U_H hBE_H
      Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1⟩

end CompiledGeneralFull

/-! ## Section 6: Unconditional Compiled Corollary L.1 Headlines (Zero Tomography Oracles) -/

section UnconditionalCompiledHeadlines

/-- Concrete `PauliTomoCompiledFullOracle sk` instantiated unconditionally from Main Theorem 1 —
    Full Executed Compiled Runtime (`WUP.PauliTomography.pauliTomoCompiledFullWitness sk`). -/
def pauliTomoCompiledFullOracle (sk : SolovayKitaevSpec) : PauliTomoCompiledFullOracle sk :=
  let w := WUP.PauliTomography.pauliTomoCompiledFullWitness sk
  { constC := w.constC
    constC_pos := w.constC_pos
    polyDeg := w.polyDeg
    timeConst := w.timeConst
    timeConst_pos := w.timeConst_pos
    estimateCompiledFull := fun _ _ hM P ε δ hε0 hε1 hδ0 hδ1 =>
      ⟨2, w.proto hM P ε δ hε0 hε1 hδ0 hδ1, le_rfl,
       w.copies_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.peakQubits_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.work_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.accuracy_ge hM P ε δ hε0 hε1 hδ0 hδ1⟩ }

/-- **Unconditional Full Compiled Corollary L.1 — Pauli Pair-Query Branch (`cor_adapt_uccsd_compiled_full`,
    `app_extensions.tex:98–99, 189–260`):**
    Under `SolovayKitaevSpec` ONLY (**ZERO tomography oracles**, **ZERO undischarged TV hypotheses**,
    **ZERO disconnected `workOps` existentials**!), constructs ONE state-independent
    `CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ)` before seeing `ψ`, such that:
    1. Along EVERY transcript `τ` (even on Stage 1 calibration failure):
       - `batchSize τ ≤ 2`,
       - `stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L))`,
       - `stage2LiveQubits τ ≤ 2 * (n + 1) + a_H`,
       - actual executed `actualWork τ ≤ C_work * S_base ^ D_work`.
    2. For EVERY pure trial state `ψ : Ket (QubitVec n)`, its ACTUAL compiled Born-rule transcript
       distribution `P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ` achieves
       probability `≥ 1 - δ` of simultaneously satisfying:
       - `totalQueries τ ≤ O(β^5 * L * x^3 * paperLog (2 + d₀) * paperLog (M / δ))`,
       - `actualWork τ ≤ C_work * S_base ^ D_work`,
       - `∀ b, |output τ b - target b| ≤ ε / 2`! -/
theorem cor_adapt_uccsd_compiled_full (sk : SolovayKitaevSpec)
    {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let ptomo := pauliTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_comp : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_comp.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_comp.Transcript,
        P_comp.batchSize τ ≤ 2 ∧
        P_comp.stage2LiveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_comp.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_compiled_full_of_tomo sk (pauliTomoCompiledFullOracle sk) hM H hlam U_H hBE_H P
    p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- Concrete `GeneralTomoCompiledFullOracle sk` instantiated unconditionally from Main Theorem 2 —
    Full Executed Compiled Runtime (`WUP.GeneralTomography.thm_general_tomo_compiled_full_witness sk`). -/
def generalTomoCompiledFullOracle (sk : SolovayKitaevSpec) : GeneralTomoCompiledFullOracle sk where
  constC := WUP.GeneralTomography.generalTomoFullConst
  constC_pos := WUP.GeneralTomography.generalTomoFullConst_pos
  polyDeg := WUP.GeneralTomography.generalTomoFullPolyDeg sk
  timeConst := WUP.GeneralTomography.generalTomoFullTimeConst sk
  timeConst_pos := WUP.GeneralTomography.generalTomoFullTimeConst_pos sk
  estimateRetainedCompiledFull := (WUP.GeneralTomography.thm_general_tomo_compiled_full_witness sk).1
  estimateFreshCompiledFull := (WUP.GeneralTomography.thm_general_tomo_compiled_full_witness sk).2

/-- **Unconditional Full Compiled Corollary L.1 — General Fresh-Batch Branch
    (`cor_adapt_uccsd_compiled_general_fresh_full`, `app_extensions.tex:98–99, 189–260`):**
    Under `SolovayKitaevSpec` ONLY (**ZERO tomography oracles**, **ZERO undischarged TV hypotheses**,
    **ZERO disconnected `workOps` existentials**!). -/
theorem cor_adapt_uccsd_compiled_general_fresh_full (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := generalTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_fresh : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_compiled_general_fresh_full_of_tomo sk (generalTomoCompiledFullOracle sk)
    hM hSQ H hlam U_H hBE_H Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Unconditional Full Compiled Corollary L.1 — General Retained-Batch Branch
    (`cor_adapt_uccsd_compiled_general_retained_full`, `app_extensions.tex:98–99, 189–260`):**
    Under `SolovayKitaevSpec` ONLY (**ZERO tomography oracles**, **ZERO undischarged TV hypotheses**,
    **ZERO disconnected `workOps` existentials**!). -/
theorem cor_adapt_uccsd_compiled_general_retained_full (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := generalTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    ∃ P_ret : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_compiled_general_retained_full_of_tomo sk (generalTomoCompiledFullOracle sk)
    hM hSQ H hlam U_H hBE_H Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Unconditional Full Compiled Corollary L.1 — Combined General Fresh & Retained Branches
    (`cor_adapt_uccsd_compiled_general_full`, `app_extensions.tex:98–99, 189–260`):**
    Under `SolovayKitaevSpec` ONLY (**ZERO tomography oracles**, **ZERO undischarged TV hypotheses**,
    **ZERO disconnected `workOps` existentials**!), constructs state-independent
    `CompiledTwoStageGradProtocol`s for BOTH the fresh-batch (with explicit live-qubit bound) and
    retained-batch branches with actual executed `actualWork τ ≤ C_work * S_base ^ D_work` along
    every transcript and unconditional Born-rule simultaneous accuracy `≥ 1 - δ` for EVERY `ψ`! -/
theorem cor_adapt_uccsd_compiled_general_full (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := generalTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    (∃ P_fresh : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_fresh.Transcript, (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2))) ∧
    (∃ P_ret : CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      (∀ τ : P_ret.Transcript, (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2))) :=
  cor_adapt_uccsd_compiled_general_full_of_tomo sk (generalTomoCompiledFullOracle sk)
    hM hSQ H hlam U_H hBE_H Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

end UnconditionalCompiledHeadlines

end WUP.ADAPTGradients
