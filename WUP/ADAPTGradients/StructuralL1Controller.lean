import WUP.ADAPTGradients.StructuralL1Core
import WUP.Foundations.StructuralCostModel
import WUP.PauliTomography.ExactRealization

/-!
# Computable `FiniteSynthSpec` Stage 1, `RealizedOracleProtocol` Bridge, Zero-HOAS `SRamProg` Controller & `StructuralTwoStageProtocol`
(`WUP.ADAPTGradients.StructuralL1Controller`)

Supporting controller & structural-protocol module for `WUP.ADAPTGradients.StructuralL1` (closing
**`GRAD` + `D5`**):

1. **Section 1 (100% Computable — Zero `noncomputable`):**
   - Computable Kitaev feedback phase dyadic matrix `feedbackPhaseDyadicMat` using `ramApproxPi` +
     `ramApproxSin` + quarter-turn symmetry + nearest-integer rounding `roundDivPow` (zero exact
     real `sin`/`cos`, zero `Classical.choose`), driving `sCompiledPhase1Word fsk` for ANY
     `fsk : FiniteSynthSpec` (including `unconditionalFiniteSynthSpec`!).
   - Structural Stage 1 round program `sRecycledQpeRoundProg` (`List (StructuralGradOracleStep n a_H ι)`,
     ZERO opaque `.knownUnitary`!).
   - Strict `RealizedOracleProtocol` bridge (`GradOracleId`, `sGradProgToOracleGates`) into
     `WUP.Foundations.StructuralCostModel`.
   - Zero-HOAS `SRamProg` controller library (18 registers, `sramMaxCoins = 0` on post-processing,
     `sramMaxCoins = m_grid` on direct zero-table time sampler):
     - `sramDyadicTimeGridProg`: zero-table uniform dyadic time draw wrapping `sramUnifDyadicDraw`,
     - `sramClipRawArrayProg`: sign-magnitude integer negation & clamp `[-rawDen, rawDen]`,
     - `sramScaleTiedRowProg` & `sramClipScaleTiedAllProg`: cleared-denominator dot product via
       `sramRatLinearComb`, exact scaling (`sramSignedMul` + `sramSignedShiftL`), and ONE final
       `sramSignedDiv` — completely replacing `encodeRawForClip` exact real `Int.floor`!
   - Computable exact integer median `peelingMedianInt` for Stage 2 General tomography
     (`Fin (2 * k_med + 1) → Fin J → PeelingSigns M` → `Fin M → ℤ`, denominator `2 ^ (2 * J)`).
2. **Section 2 (Exact Functional Specs, `RealizedOracleProtocol` Proofs, & Discrete Output Bridges):**
   - `feedbackPhaseDyadicMat_approx` (`≤ 2^(-b_ent)` entrywise), `sCompiledPhase1Word_spec`,
     `sRecycledQpeRoundProg_spec`, `tvDist_sRecycledCompiledQpeCalDist_le`.
   - Exact `evalOracleWord` / `oracleCallCount` / `oracleGateCount` equalities and
     `gradStage1RoundRealizedOracle` / `gradStage2PrepRealizedOracle` width bounds (`≤ 2*(n+1) + a_H`).
   - Exact functional specifications & polynomial `sramWorstBitOps` bounds for `sramRatLinearComb_spec`,
     `sramClipRawArrayProg_spec`, `sramScaleTiedRowProg_spec`, `sramClipScaleTiedAllProg_spec`,
     with error `≤ 1 / 2^(2 * s_out)` and work bound `sramClipScaleTiedAllProg_worstBitOps_le`.
   - Discrete-output exactness bridges for BOTH Stage 2 General (`peelingMedianInt_spec`) AND
     Stage 2 Pair (`compiledPauliMainCosted_out_exact_rat`, zero `encodeRawForClip` rounding!).
3. **Section 3 (`StructuralTwoStageProtocol`):**
   - Parametric over `fsk : FiniteSynthSpec` (ZERO `SolovayKitaevSpec` premise!), supports BOTH
     continuous evolution (`isAppend = false`, `6 * r + 3` per copy) AND discrete appending
     (`isAppend = true`, `6 * r + 2` per copy), derives ALL Stage 1 & Stage 2 unitaries, oracle
     calls, structural Clifford+T gate counts, classical bit-ops, and live-qubit widths from ONE
     protocol, with `tvDist_runLaw_idealLaw_le` and `constZero`.
-/

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography WUP.PauliTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1 (100% Computable): `FiniteSynthSpec` Stage 1, Oracle Bridge & Zero-HOAS `SRamProg` -/

section ComputableStructuralController

/-! ### 1A. Computable Kitaev Feedback Phase (`feedbackPhaseDyadicMat`, `sCompiledPhase1Word`) -/

/-- Fixed-point working precision for `feedbackPhaseDyadicMat` (`S = 2 * b + 24 ≥ 24`). -/
def feedbackTrigPrec (b : ℕ) : ℕ := 2 * b + 24

/-- Nearest-integer Euclidean division by `2 ^ k`: `round(z / 2 ^ k) = (2 * z + 2 ^ k) / 2 ^ (k + 1)`.
    Satisfies `|roundDivPow z k - z / 2 ^ k| ≤ 1 / 2` for ALL `z : ℤ` (positive or negative). -/
def roundDivPow (z : ℤ) (k : ℕ) : ℤ :=
  (2 * z + ((2 ^ k : ℕ) : ℤ)) / ((2 ^ (k + 1) : ℕ) : ℤ)

/-- Computable `b`-bit dyadic coordinates `(re, im)` of `exp(-i * π * j / 2 ^ s)` for `0 ≤ j < 2 ^ s`,
    computed strictly from `ramApproxPi` and `ramApproxSin` via quarter-turn symmetry into `[0, π/2]`
    and nearest-integer rounding `roundDivPow` (ZERO exact real `sin`/`cos`!). -/
def feedbackSinCosInt (s j b : ℕ) : ℤ × ℤ :=
  if s = 0 then
    (((2 ^ b : ℕ) : ℤ), 0)
  else
    let S := feedbackTrigPrec b
    let h := 2 ^ (s - 1)
    let kSin := if j ≤ h then j else 2 * h - j
    let kCos := if j ≤ h then h - j else j - h
    let piNat := wordToNat (ramApproxPi S S).val
    let xSin := natToWord (S + 4) ((piNat * kSin) / 2 ^ s)
    let xCos := natToWord (S + 4) ((piNat * kCos) / 2 ^ s)
    let sRaw := intWordToInt (ramApproxSin S S xSin).val
    let cRaw0 := intWordToInt (ramApproxSin S S xCos).val
    let cRaw := if j ≤ h then cRaw0 else -cRaw0
    (roundDivPow cRaw (b + 24), roundDivPow (-sRaw) (b + 24))

/-- Computable `b`-bit `DyadicMat 1` for the Kitaev feedback phase gate
    `phase1Mat (recycledFeedbackAngle s hist) = diag(1, exp(-i * π * bitVal hist / 2^s))`. -/
def feedbackPhaseDyadicMat (s : ℕ) (hist : QubitVec s) (b : ℕ) : DyadicMat 1 :=
  fun x y =>
    if x 0 = 0 ∧ y 0 = 0 then (((2 ^ b : ℕ) : ℤ), 0)
    else if x 0 = 1 ∧ y 0 = 1 then feedbackSinCosInt s (bitVal hist) b
    else (0, 0)

/-- Classical bit-operation budget for preparing `feedbackPhaseDyadicMat s hist b` (`ramApproxPi` +
    2 argument multiply-shifts + 2 `ramApproxSin` + 2 `roundDivPow`). -/
def feedbackPhasePrepBitOps (s b : ℕ) : ℕ :=
  let S := feedbackTrigPrec b
  (ramApproxPi S S).cost.totalOps +
    2 * (48 * (S + s + 16) ^ 2) +
    2 * (100 * (S + 1) * (sinWordWidth S S) ^ 2) +
    16 * (S + 8)

/-- Computable 1-qubit Clifford+T word synthesized by `fsk : FiniteSynthSpec` for the Kitaev
    feedback phase gate at round `s` with history `hist` (ZERO `Classical.choose`!). -/
def sCompiledPhase1Word (fsk : FiniteSynthSpec) (s : ℕ) (hist : QubitVec s) (p : ℕ) :
    List (CliffordTGate 1) :=
  fsk.synth 1 p (feedbackPhaseDyadicMat s hist (fsk.entryBits 1 p))

/-- Wire embedding of the single recycled flag qubit (`wire 0`) into `Fin (stage1Qubits n a_H)`. -/
def flagWireEmbed (n a_H : ℕ) : Fin 1 ↪ Fin (stage1Qubits n a_H) where
  toFun _ := ⟨0, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩
  inj' a b _ := Fin.ext (by omega)

/-- Embed any 1-qubit Clifford+T word onto the recycled flag qubit (`wire 0`) of `stage1Qubits n a_H`. -/
def liftFlagWord (n a_H : ℕ) (w : List (CliffordTGate 1)) : List (CliffordTGate (stage1Qubits n a_H)) :=
  embedCliffordTWord (flagWireEmbed n a_H) w

/-- **Structural Allowed-Oracle Program for Round `s` of 1-Qubit Recycled QPE:**
    applies `H`, `ctrl(G^{2^(m-1-s)})`, synthesized 1-qubit feedback phase `phaseWord`, and `H`
    strictly via `StructuralGradOracleStep` (ZERO opaque `.knownUnitary`, ALL reflections are actual
    Barenco dirty-ancilla Clifford+T words!). -/
def sRecycledQpeRoundProg (n a_H : ℕ) (ι : Type) (m s : ℕ) (phaseWord : List (CliffordTGate 1)) :
    List (StructuralGradOracleStep n a_H ι) :=
  [.cliffordT (flagHWord n a_H)] ++
  sCtrlGroverPowProg n a_H ι (2 ^ (m - 1 - s)) ++
  [.cliffordT (liftFlagWord n a_H phaseWord), .cliffordT (flagHWord n a_H)]

/-! ### 1B. Strict `RealizedOracleProtocol` Bridge (`StructuralCostModel`) -/

/-- Black-box oracle identifier type for Corollary L.1 at register width `q`. -/
inductive GradOracleId (n a_H : ℕ) (ι : Type) : ℕ → Type where
  | callU         : GradOracleId n a_H ι (stage1Qubits n a_H)
  | callUAdj      : GradOracleId n a_H ι (stage1Qubits n a_H)
  | callUH        : GradOracleId n a_H ι (stage1Qubits n a_H)
  | callUHAdj     : GradOracleId n a_H ι (stage1Qubits n a_H)
  | callCtrlUH    : GradOracleId n a_H ι (stage1Qubits n a_H)
  | callInvSuffix : ι → GradOracleId n a_H ι (stage1Qubits n a_H)

/-- Convert one `StructuralGradOracleStep` into `List (RealizedOracleGate ...)`.
    Note: `evalOracleWord` applies head-first (matching `sGradProgEval`), whereas
    `evalCliffordTWord` applies tail-first, so Clifford+T words are reversed (`w.reverse.map .ct`). -/
def sGradStepToOracleGates {n a_H : ℕ} {ι : Type} :
    StructuralGradOracleStep n a_H ι →
      List (RealizedOracleGate (stage1Qubits n a_H) (GradOracleId n a_H ι (stage1Qubits n a_H)))
  | .callU           => [.oracle .callU]
  | .callUAdj        => [.oracle .callUAdj]
  | .callUH          => [.oracle .callUH]
  | .callUHAdj       => [.oracle .callUHAdj]
  | .callCtrlUH      => [.oracle .callCtrlUH]
  | .callInvSuffix s => [.oracle (.callInvSuffix s)]
  | .cliffordT w     => w.reverse.map RealizedOracleGate.ct

/-- Convert any `List (StructuralGradOracleStep n a_H ι)` into a `RealizedOracleGate` word. -/
def sGradProgToOracleGates {n a_H : ℕ} {ι : Type} (prog : List (StructuralGradOracleStep n a_H ι)) :
    List (RealizedOracleGate (stage1Qubits n a_H) (GradOracleId n a_H ι (stage1Qubits n a_H))) :=
  prog.flatMap sGradStepToOracleGates

/-- Transport an oracle gate list across an equality of register widths. -/
def castOracleGates {q₁ q₂ : ℕ} {O : ℕ → Type} (h : q₁ = q₂) :
    List (RealizedOracleGate q₁ (O q₁)) → List (RealizedOracleGate q₂ (O q₂)) :=
  h ▸ id

/-- Build a `RealizedOracleStep 0 0 (GradOracleId n a_H ι)` from any structural gradient oracle program
    (`k = 0` supplied state copies, `q_anc = stage1Qubits n a_H` live qubits!). -/
def gradRealizedOracleStep {n a_H : ℕ} {ι : Type} (prog : List (StructuralGradOracleStep n a_H ι)) :
    RealizedOracleStep 0 0 (GradOracleId n a_H ι) where
  k := 0
  hk := le_rfl
  q_anc := stage1Qubits n a_H
  circuit := castOracleGates (Nat.zero_add (stage1Qubits n a_H)).symm (sGradProgToOracleGates prog)

/-- Single-step `RealizedOracleProtocol` executing `prog` and measuring on `stage1Qubits n a_H` qubits. -/
def gradRealizedOracleSingleProto {n a_H : ℕ} {ι : Type}
    (prog : List (StructuralGradOracleStep n a_H ι)) (R M_mem W : ℕ) :
    RealizedOracleProtocol 0 0 (GradOracleId n a_H ι) R M_mem W :=
  .qMeasureOracle (gradRealizedOracleStep prog) 0 .halt

/-! ### 1C. Zero-HOAS `SRamProg` Classical Controller (Zero-Table Sampler + Cleared-Denominator Tied Output) -/

/-- **Zero-HOAS `SRamProg` Direct Zero-Table Uniform Dyadic Time Grid Sampler:**
    wraps `sramUnifDyadicDraw` on `m_grid` fair coins (`0` memory reads, `0` memory writes,
    exact uniform distribution on `Fin (2 ^ m_grid)`). -/
def sramDyadicTimeGridProg (m_grid : ℕ) : SRamProg 2 1 (max 1 m_grid) :=
  sramUnifDyadicDraw m_grid ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Exact bit-op cost of one zero-table dyadic time draw (`sramWorstBitOps`). -/
def sramDyadicTimeGridBitOps (m_grid : ℕ) : ℕ :=
  sramWorstBitOps (sramDyadicTimeGridProg m_grid)

/-- Integer clamping to `[-D, +D]`. -/
def clampInt (D : ℕ) (z : ℤ) : ℤ :=
  max (-(D : ℤ)) (min (D : ℤ) z)

/-- Memory size for the zero-HOAS `SRamProg` clipped & scaled tied-row post-processor:
    - `[0, M)`: `rawS[j]`,
    - `[M, 2*M)`: `rawM[j]`,
    - `[2*M, 3*M)`: `clipS[j]`,
    - `[3*M, 4*M)`: `clipM[j]`,
    - `[4*M + 2*b*M, 4*M + (2*b+1)*M)`: `betaS[b, j]`,
    - `[4*M + (2*b+1)*M, 4*M + (2*b+2)*M)`: `betaM[b, j]`,
    - `[4*M + 2*B_tied*M, 4*M + 2*B_tied*M + B_tied)`: `outS[b]`,
    - `[4*M + 2*B_tied*M + B_tied, 4*M + 2*B_tied*M + 2*B_tied)`: `outM[b]`. -/
def tiedPostMemSize (M B_tied : ℕ) : ℕ :=
  4 * M + 2 * B_tied * M + 2 * B_tied + 16

/-- Initial `SRamState 18 (tiedPostMemSize M B_tied) W` loaded with discrete integer numerators
    `rawNum : Fin M → ℤ` and tied coefficient numerators `betaNum : Fin B_tied → Fin M → ℤ`. -/
def tiedPostInitState (M B_tied W : ℕ) (rawNum : Fin M → ℤ)
    (betaNum : Fin B_tied → Fin M → ℤ) : SRamState 18 (tiedPostMemSize M B_tied) W :=
  sramInitState 18 (tiedPostMemSize M B_tied) W fun addr =>
    let a := addr.val
    if h1 : a < M then
      (intToSRamSigned W (rawNum ⟨a, h1⟩)).1
    else if h2 : a < 2 * M then
      (intToSRamSigned W (rawNum ⟨a - M, by omega⟩)).2
    else if h3 : 4 * M ≤ a ∧ a < 4 * M + 2 * B_tied * M then
      if hM : 0 < M then
        let off := a - 4 * M
        let row := off / (2 * M)
        let rem := off % (2 * M)
        if hrow : row < B_tied then
          if hrem : rem < M then
            (intToSRamSigned W (betaNum ⟨row, hrow⟩ ⟨rem, hrem⟩)).1
          else
            (intToSRamSigned W (betaNum ⟨row, hrow⟩ ⟨rem - M, by
              have hlt : rem < 2 * M := Nat.mod_lt _ (by omega); omega⟩)).2
        else sramZero W
      else sramZero W
    else sramZero W

/-- **Zero-HOAS `SRamProg` Pass 1 (`sramClipRawArrayProg`):**
    for each `j < M`, reads `(rawS[j], rawM[j])`, clamps magnitude to `min rawDen mag`,
    optionally negates sign (`negFlag = true` on Pauli branch), normalizes `-0` to `+0`, and stores
    `(clipS[j], clipM[j])` into `[2*M, 4*M)`. `0` coins, `O(M * (W + clog M_mem))` bitOps. -/
def sramClipRawArrayProg {M_mem W : ℕ} (M rawDen : ℕ) (negFlag : Bool) : SRamProg 18 M_mem W :=
  let rIdx  : Fin 18 := ⟨0, by decide⟩
  let rOne  : Fin 18 := ⟨1, by decide⟩
  let rAddr : Fin 18 := ⟨2, by decide⟩
  let rS    : Fin 18 := ⟨3, by decide⟩
  let rM    : Fin 18 := ⟨4, by decide⟩
  let rDen  : Fin 18 := ⟨5, by decide⟩
  let rCmp  : Fin 18 := ⟨6, by decide⟩
  let rZero : Fin 18 := ⟨7, by decide⟩
  let rDS   : Fin 18 := ⟨8, by decide⟩
  let rDM   : Fin 18 := ⟨9, by decide⟩
  SRamProg.seqList [
    .instr (.loadConst rIdx (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rDen (sramWrap W rawDen)),
    .repeatN M (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W 0)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rS rAddr),
      .instr (.loadConst rAddr (sramWrap W M)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rM rAddr),
      -- Clamp magnitude to `min rawDen rM`
      .instr (.cmpLt rCmp rDen rM),
      .ifNz rCmp (.instr (.mov rM rDen)) .nop,
      -- Optional sign flip (`negFlag`) + zero-sign normalization
      (if negFlag then
        sramSignedNeg rS rM rDS rDM rZero rOne
      else
        SRamProg.seqList [
          .instr (.mov rDM rM),
          .ifNz rM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W)))
        ]),
      .instr (.loadConst rAddr (sramWrap W (2 * M))),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.storeMem rAddr rDS),
      .instr (.loadConst rAddr (sramWrap W (3 * M))),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.storeMem rAddr rDM),
      .instr (.addMod rIdx rIdx rOne)
    ])
  ]

/-- **Zero-HOAS `SRamProg` Pass 2 for Row `b` (`sramScaleTiedRowProg`):**
    1. Computes exact signed integer dot product `S_b = ∑_{j < M} betaNum[b, j] * clip[j]` via
       `sramRatLinearComb`;
    2. Multiplies by `TNum`, multiplies by `fNum`, shifts left by `2 * s_out`;
    3. Performs ONE exact Euclidean division by `denProd = 2^p_beta * TDen * fDen * rawDen`;
    4. Stores `(outS[b], outM[b])` in memory! ZERO `encodeRawForClip` exact real `Int.floor`! -/
def sramScaleTiedRowProg {M_mem W : ℕ} (M cSBase cMBase xSBase xMBase outSAddr outMAddr : ℕ)
    (TNum fNum s_out denProd : ℕ) : SRamProg 18 M_mem W :=
  let rIdx  : Fin 18 := ⟨0, by decide⟩
  let rOne  : Fin 18 := ⟨1, by decide⟩
  let rAddr : Fin 18 := ⟨2, by decide⟩
  let rCS   : Fin 18 := ⟨3, by decide⟩
  let rCM   : Fin 18 := ⟨4, by decide⟩
  let rXS   : Fin 18 := ⟨5, by decide⟩
  let rXM   : Fin 18 := ⟨6, by decide⟩
  let rPS   : Fin 18 := ⟨7, by decide⟩
  let rPM   : Fin 18 := ⟨8, by decide⟩
  let rAccS : Fin 18 := ⟨9, by decide⟩
  let rAccM : Fin 18 := ⟨10, by decide⟩
  let rNS   : Fin 18 := ⟨11, by decide⟩
  let rNM   : Fin 18 := ⟨12, by decide⟩
  let rCmp  : Fin 18 := ⟨13, by decide⟩
  let rOpS  : Fin 18 := ⟨14, by decide⟩
  let rOpM  : Fin 18 := ⟨15, by decide⟩
  let rRem  : Fin 18 := ⟨16, by decide⟩
  SRamProg.seqList [
    sramRatLinearComb M cSBase cMBase xSBase xMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp,
    -- Multiply by `TNum` into `(rNS, rNM)`
    .instr (.loadConst rOpS (sramZero W)),
    .instr (.loadConst rOpM (sramWrap W TNum)),
    sramSignedMul rAccS rAccM rOpS rOpM rNS rNM,
    -- Multiply by `fNum` into `(rAccS, rAccM)`
    .instr (.loadConst rOpM (sramWrap W fNum)),
    sramSignedMul rNS rNM rOpS rOpM rAccS rAccM,
    -- Shift left by `2 * s_out` into `(rNS, rNM)`
    sramSignedShiftL (2 * s_out) rAccS rAccM rNS rNM,
    -- Divide by `denProd` into `(rAccS, rAccM)`
    .instr (.loadConst rOpM (sramWrap W denProd)),
    sramSignedDiv rNS rNM rOpS rOpM rAccS rAccM rRem rOne,
    -- Store `(rAccS, rAccM)` at `(outSAddr, outMAddr)`
    .instr (.loadConst rAddr (sramWrap W outSAddr)),
    .instr (.storeMem rAddr rAccS),
    .instr (.loadConst rAddr (sramWrap W outMAddr)),
    .instr (.storeMem rAddr rAccM)
  ]

/-- **Complete Zero-HOAS `SRamProg` Tied-Row Post-Processor (`sramClipScaleTiedAllProg`):**
    clips all `M` discrete integer estimates to `[-rawDen, rawDen]` (with optional negation), then
    evaluates all `B_tied` cleared-denominator scaled tied row sums! -/
def sramClipScaleTiedAllProg (M B_tied W rawDen : ℕ) (negFlag : Bool)
    (TNum fNum s_out denProd : ℕ) : SRamProg 18 (tiedPostMemSize M B_tied) W :=
  .seq (sramClipRawArrayProg M rawDen negFlag)
    (SRamProg.seqList ((List.finRange B_tied).map fun b =>
      sramScaleTiedRowProg M
        (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M)
        (2 * M) (3 * M)
        (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
        TNum fNum s_out denProd))

/-- Extract signed integer output for row `b` after executing `sramClipScaleTiedAllProg`. -/
def sramClipScaleTiedOutInt (M B_tied W rawDen : ℕ) (negFlag : Bool)
    (TNum fNum s_out denProd : ℕ) (rawNum : Fin M → ℤ)
    (betaNum : Fin B_tied → Fin M → ℤ) (b : Fin B_tied) : ℤ :=
  let prog := sramClipScaleTiedAllProg M B_tied W rawDen negFlag TNum fNum s_out denProd
  let st' := sramFinalState prog (fun _ => false) (tiedPostInitState M B_tied W rawNum betaNum)
  sramSignedVal
    (st'.mem ⟨4 * M + 2 * B_tied * M + b.val, by unfold tiedPostMemSize; omega⟩)
    (st'.mem ⟨4 * M + 2 * B_tied * M + B_tied + b.val, by unfold tiedPostMemSize; omega⟩)

/-- Guaranteed non-overflow word width for `sramClipScaleTiedAllProg`. -/
def tiedPostWordWidth (M B_tied w_in p_beta W_f s_out rawDen : ℕ) : ℕ :=
  4 * w_in + p_beta + W_f + 2 * s_out + Nat.clog 2 (max 2 M) +
    Nat.clog 2 (max 2 B_tied) + Nat.clog 2 (max 2 rawDen) + 40

/-- Dyadic output precision `s_out` for `sramClipScaleTiedAllProg`: guarantees `1 / 2^(2*s_out) ≤ ε/8`. -/
def tiedPostOutPrec {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  let num := 8 * wordToNat inp.eps_w.den
  let den := max 1 (wordToNat inp.eps_w.num)
  Nat.clog 2 (max 2 ((num + den - 1) / den))

/-! ### 1D. Computable Exact Integer Median for Stage 2 General Peeling Outputs -/

/-- Computable odd-run median of `2 * k_med + 1` integers via `List.mergeSort`. -/
def intMedian {k_med : ℕ} (xs : Fin (2 * k_med + 1) → ℤ) : ℤ :=
  ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).getD k_med 0

/-- Computable exact `(2 * J)`-bit dyadic integer output for Stage 2 General tomography
    (`Fin (2 * k_med + 1) → Fin J → PeelingSigns M` → `Fin M → ℤ`, denominator `2 ^ (2 * J)`). -/
def peelingMedianInt {M : ℕ} (J k_med : ℕ)
    (traj : Fin (2 * k_med + 1) → Fin J → PeelingSigns M) (i : Fin M) : ℤ :=
  intMedian (fun r => peelingMidInt J (traj r) i)

/-- Bit-operation cost of running `M` instances of `sramMedian` on `(2*k_med+1)` shifted
    `(2*J+2)`-bit integer midpoints (using `SRamProg`). -/
def peelingMedianSRamBitOps (M J k_med : ℕ) : ℕ :=
  let W := 2 * J + Nat.clog 2 (max 2 (2 * k_med + 1)) + 8
  let M_mem := 2 * k_med + 2
  M * sramWorstBitOps (sramMedian (R := 8) (M_mem := M_mem) (W := W) k_med 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩)

end ComputableStructuralController

/-! ## Section 2: Exact Functional Specifications, Oracle Bridge & Discrete Output Bridges -/

noncomputable section

section StructuralControllerSpecs

/-! ### 2A. Kitaev Feedback Phase Dyadic Matrix & `FiniteSynthSpec` Proofs -/

private lemma abs_roundDivPow_sub_le (z : ℤ) (k : ℕ) :
    |(roundDivPow z k : ℝ) - (z : ℝ) / (2 : ℝ) ^ k| ≤ 1 / 2 := by
  unfold roundDivPow
  set d : ℤ := ((2 ^ k : ℕ) : ℤ)
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  have h2d_eq : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * d := by
    dsimp only [d]; rw [pow_succ']; push_cast; ring
  rw [h2d_eq]
  have hdm := Int.emod_add_mul_ediv (2 * z + d) (2 * d)
  have hr0 : 0 ≤ (2 * z + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have hrlt : (2 * z + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
  set q : ℤ := (2 * z + d) / (2 * d)
  set r : ℤ := (2 * z + d) % (2 * d)
  have hdR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hd_cast : (d : ℝ) = (2 : ℝ) ^ k := by dsimp only [d]; push_cast; rfl
  have hdmR : 2 * (2 : ℝ) ^ k * (q : ℝ) + (r : ℝ) = 2 * (z : ℝ) + (2 : ℝ) ^ k := by
    have h1 : ((r + 2 * d * q : ℤ) : ℝ) = ((2 * z + d : ℤ) : ℝ) := by exact_mod_cast hdm
    push_cast at h1; rw [hd_cast] at h1; linarith
  have hdiff : (q : ℝ) - (z : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k - (r : ℝ)) / (2 * (2 : ℝ) ^ k) := by
    field_simp [hdR.ne']; linarith
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ k)]
  have hr0R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr2R : (r : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : (r : ℝ) ≤ (2 * d : ℤ) := by exact_mod_cast hrlt.le
    push_cast at h1; rw [hd_cast] at h1; linarith
  have habs : |(2 : ℝ) ^ k - (r : ℝ)| ≤ (2 : ℝ) ^ k := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma two_pow_ge_16_mul_trig_err : ∀ b : ℕ,
    16 * (66 * (2 * b + 24) + 22) ≤ 2 ^ (b + 24)
  | 0 => by norm_num
  | b + 1 => by
      have ih := two_pow_ge_16_mul_trig_err b
      have hpow : 2 ^ (b + 1 + 24) = 2 * 2 ^ (b + 24) := by
        rw [show b + 1 + 24 = (b + 24) + 1 by omega, pow_succ']
      have hbase : 16 * 132 ≤ 2 ^ (b + 24) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 24 ≤ b + 24 by omega))
      rw [hpow]; linarith

private lemma feedback_trig_sin_err (b s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ 2 ^ (s - 1)) :
    let S := feedbackTrigPrec b
    let piNat := wordToNat (ramApproxPi S S).val
    let xW := natToWord (S + 4) ((piNat * k) / 2 ^ s)
    |(intWordToInt (ramApproxSin S S xW).val : ℝ) / (2 : ℝ) ^ S -
      Real.sin (Real.pi * (k : ℝ) / (2 : ℝ) ^ s)| ≤ 1 / (16 * (2 : ℝ) ^ b) := by
  intro S piNat xW
  have hS_ge24 : 24 ≤ S := by dsimp only [S, feedbackTrigPrec]; omega
  have h2SR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h2sR : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hpi := ramApproxPi_spec S (by omega)
  have hpi_le4 : piNat ≤ 4 * 2 ^ S := hpi.1
  have h2k_le : 2 * k ≤ 2 ^ s := by
    have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      calc 2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (s - 1) := pow_succ' 2 (s - 1)
    omega
  have hx_le2 : (piNat * k) / 2 ^ s ≤ 2 * 2 ^ S := by
    have hmul : piNat * k ≤ (2 * 2 ^ S) * 2 ^ s := by
      have h1 : piNat * k ≤ (4 * 2 ^ S) * k := Nat.mul_le_mul_right k hpi_le4
      have h2 : (4 * 2 ^ S) * k = (2 * 2 ^ S) * (2 * k) := by ring
      have h3 : (2 * 2 ^ S) * (2 * k) ≤ (2 * 2 ^ S) * 2 ^ s := Nat.mul_le_mul_left _ h2k_le
      omega
    exact Nat.div_le_of_le_mul (hmul.trans_eq (mul_comm _ _))
  have hx_lt : (piNat * k) / 2 ^ s < 2 ^ (S + 4) := by
    have hpow : 2 ^ (S + 4) = 16 * 2 ^ S := by rw [pow_add]; ring
    have := Nat.two_pow_pos S; omega
  have hxW_val : wordToNat xW = (piNat * k) / 2 ^ s := wordToNat_natToWord_of_lt hx_lt
  have hxW_le3 : wordToNat xW ≤ 3 * 2 ^ S := by rw [hxW_val]; omega
  have hsin_spec := ramApproxSin_spec S S (by omega) le_rfl xW hxW_le3
  -- Bound argument error `|xW / 2^S - π * k / 2^s| ≤ (60 * S + 21) / 2^S`
  have harg_err : |(wordToNat xW : ℝ) / (2 : ℝ) ^ S - Real.pi * (k : ℝ) / (2 : ℝ) ^ s| ≤
      (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S := by
    rw [hxW_val]
    have hdm := Nat.div_add_mod (piNat * k) (2 ^ s)
    have hmod_lt : (piNat * k) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have hdmR : (2 : ℝ) ^ s * (((piNat * k) / 2 ^ s : ℕ) : ℝ) + (((piNat * k) % 2 ^ s : ℕ) : ℝ) =
        (piNat : ℝ) * (k : ℝ) := by exact_mod_cast hdm
    have htrunc : |(((piNat * k) / 2 ^ s : ℕ) : ℝ) / (2 : ℝ) ^ S -
        ((piNat : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) / (2 : ℝ) ^ s)| ≤ 1 / (2 : ℝ) ^ S := by
      have hsub : ((piNat : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) / (2 : ℝ) ^ s) -
          (((piNat * k) / 2 ^ s : ℕ) : ℝ) / (2 : ℝ) ^ S =
          (((piNat * k) % 2 ^ s : ℕ) : ℝ) / ((2 : ℝ) ^ S * (2 : ℝ) ^ s) := by
        field_simp [h2SR.ne', h2sR.ne']; linarith
      rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
      have hltR : (((piNat * k) % 2 ^ s : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hmod_lt.le
      calc _ ≤ (2 : ℝ) ^ s / ((2 : ℝ) ^ S * (2 : ℝ) ^ s) := div_le_div_of_nonneg_right hltR (by positivity)
        _ = 1 / (2 : ℝ) ^ S := by field_simp [h2sR.ne']
    have hpi_mul : |((piNat : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) / (2 : ℝ) ^ s) -
        Real.pi * (k : ℝ) / (2 : ℝ) ^ s| ≤ (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := by
      rw [mul_div_assoc, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / (2 : ℝ) ^ s)]
      have hk_le1 : (k : ℝ) / (2 : ℝ) ^ s ≤ 1 := by
        rw [div_le_one h2sR]; exact_mod_cast (show k ≤ 2 ^ s by omega)
      calc |(piNat : ℝ) / (2 : ℝ) ^ S - Real.pi| * ((k : ℝ) / (2 : ℝ) ^ s)
          ≤ ((60 * (S : ℝ) + 20) / (2 : ℝ) ^ S) * 1 :=
            mul_le_mul hpi.2 hk_le1 (by positivity) (by positivity)
        _ = (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S := mul_one _
    have htri := abs_sub_le ((((piNat * k) / 2 ^ s : ℕ) : ℝ) / (2 : ℝ) ^ S)
      (((piNat : ℝ) / (2 : ℝ) ^ S) * ((k : ℝ) / (2 : ℝ) ^ s)) (Real.pi * (k : ℝ) / (2 : ℝ) ^ s)
    linarith [show (60 * (S : ℝ) + 20) / (2 : ℝ) ^ S + 1 / (2 : ℝ) ^ S = (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S by ring]
  have hlip := Real.abs_sin_sub_sin_le ((wordToNat xW : ℝ) / (2 : ℝ) ^ S) (Real.pi * (k : ℝ) / (2 : ℝ) ^ s)
  have htri := abs_sub_le ((intWordToInt (ramApproxSin S S xW).val : ℝ) / (2 : ℝ) ^ S)
    (Real.sin ((wordToNat xW : ℝ) / (2 : ℝ) ^ S)) (Real.sin (Real.pi * (k : ℝ) / (2 : ℝ) ^ s))
  have hsum : (6 * (S : ℝ) + 1) / (2 : ℝ) ^ S + (60 * (S : ℝ) + 21) / (2 : ℝ) ^ S ≤ 1 / (16 * (2 : ℝ) ^ b) := by
    rw [← add_div, div_le_div_iff₀ h2SR (by positivity)]
    have hnat : 16 * (66 * S + 22) ≤ 2 ^ (b + 24) := two_pow_ge_16_mul_trig_err b
    have hR : 16 * (66 * (S : ℝ) + 22) ≤ (2 : ℝ) ^ (b + 24) := by
      have h0 : ((16 * (66 * S + 22) : ℕ) : ℝ) ≤ ((2 ^ (b + 24) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at h0; exact h0
    have hS_add : S = b + (b + 24) := by dsimp only [S, feedbackTrigPrec]; omega
    have hpow : (2 : ℝ) ^ S = (2 : ℝ) ^ b * (2 : ℝ) ^ (b + 24) := by rw [hS_add, pow_add]
    rw [hpow, show (6 * (S : ℝ) + 1 + (60 * (S : ℝ) + 21)) * (16 * (2 : ℝ) ^ b) =
        (2 : ℝ) ^ b * (16 * (66 * (S : ℝ) + 22)) by ring, one_mul]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  linarith

/-- **Exact Entrywise Approximation Bound for Computable `feedbackPhaseDyadicMat`:**
    For EVERY round `s`, history `hist : QubitVec s`, and precision `b`, every entry of
    `decodeDyadicMat b (feedbackPhaseDyadicMat s hist b)` is within `2 ^ (-b)` of
    `vec1OfMat (phase1Mat (recycledFeedbackAngle s hist))`! -/
theorem feedbackPhaseDyadicMat_approx (s : ℕ) (hist : QubitVec s) (b : ℕ) :
    ∀ x y : QubitVec 1,
      ‖decodeDyadicMat b (feedbackPhaseDyadicMat s hist b) x y -
        vec1OfMat (phase1Mat (recycledFeedbackAngle s hist)) x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  intro x y
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpow : (2 : ℝ) ^ (-(b : ℝ)) = 1 / (2 : ℝ) ^ b := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by generalize x 0 = v; fin_cases v <;> simp
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by generalize y 0 = v; fin_cases v <;> simp
  rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0
  · -- `(0, 0)`: exact `1 - 1 = 0`
    simp only [decodeDyadicMat, feedbackPhaseDyadicMat, hx0, hy0, and_self, ↓reduceIte,
      vec1OfMat, phase1Mat, Matrix.diagonal_apply_eq, show (0 : Qubit) ≠ 1 by decide]
    rw [decodeDyadicEntry_one, sub_self, norm_zero]; positivity
  · -- `(0, 1)`: exact `0 - 0 = 0`
    have hne : (0 : Qubit) ≠ 1 := by decide
    simp only [decodeDyadicMat, feedbackPhaseDyadicMat, hx0, hy0, hne, hne.symm, and_false,
      false_and, ↓reduceIte, vec1OfMat, phase1Mat, Matrix.diagonal_apply_ne _ hne]
    rw [decodeDyadicEntry_zero, sub_self, norm_zero]; positivity
  · -- `(1, 0)`: exact `0 - 0 = 0`
    have hne : (1 : Qubit) ≠ 0 := by decide
    simp only [decodeDyadicMat, feedbackPhaseDyadicMat, hx0, hy0, hne, hne.symm, and_false,
      false_and, ↓reduceIte, vec1OfMat, phase1Mat, Matrix.diagonal_apply_ne _ hne]
    rw [decodeDyadicEntry_zero, sub_self, norm_zero]; positivity
  · -- `(1, 1)`: `exp(-i * π * j / 2^s) = cos θ - i sin θ`
    have hne : (1 : Qubit) ≠ 0 := by decide
    simp only [decodeDyadicMat, feedbackPhaseDyadicMat, hx0, hy0, hne, and_self,
      ↓reduceIte, vec1OfMat, phase1Mat, Matrix.diagonal_apply_eq]
    by_cases hs : s = 0
    · subst hs
      have hj0 : bitVal hist = 0 := by
        have := bitVal_lt hist; simp only [pow_zero] at this; omega
      have hφ0 : recycledFeedbackAngle 0 hist = 0 := by
        unfold recycledFeedbackAngle; rw [hj0]; simp
      simp only [feedbackSinCosInt, ↓reduceIte, hφ0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [decodeDyadicEntry_one, sub_self, norm_zero]; positivity
    · have hs1 : 1 ≤ s := by omega
      set j := bitVal hist
      have hj_lt : j < 2 ^ s := bitVal_lt hist
      set h := 2 ^ (s - 1)
      have h2h : 2 * h = 2 ^ s := by
        dsimp only [h]; rw [← pow_succ']; congr 1; omega
      set θ : ℝ := Real.pi * (j : ℝ) / (2 : ℝ) ^ s
      have hφ_eq : recycledFeedbackAngle s hist = -θ := by
        unfold recycledFeedbackAngle
        have hpowS : ((2 ^ (s + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ s := by rw [pow_succ']; push_cast; ring
        dsimp only [θ, j]
        rw [show (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s by rw [pow_succ']]
        field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
      have hexp : Complex.exp ((recycledFeedbackAngle s hist : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) + Complex.I * ((-Real.sin θ : ℝ) : ℂ) := by
        rw [hφ_eq, Complex.ofReal_neg, Complex.exp_mul_I]
        have hc : Complex.cos (-(θ : ℂ)) = (Real.cos θ : ℂ) := by
          rw [Complex.cos_neg, Complex.ofReal_cos]
        have hs_c : Complex.sin (-(θ : ℂ)) = -((Real.sin θ : ℝ) : ℂ) := by
          rw [Complex.sin_neg, Complex.ofReal_sin]
        rw [hc, hs_c, Complex.ofReal_neg]; ring
      rw [hexp]
      set S := feedbackTrigPrec b
      set kSin := if j ≤ h then j else 2 * h - j
      set kCos := if j ≤ h then h - j else j - h
      have hkSin_le : kSin ≤ h := by dsimp only [kSin]; split_ifs <;> omega
      have hkCos_le : kCos ≤ h := by dsimp only [kCos]; split_ifs <;> omega
      set piNat := wordToNat (ramApproxPi S S).val
      set xSin := natToWord (S + 4) ((piNat * kSin) / 2 ^ s)
      set xCos := natToWord (S + 4) ((piNat * kCos) / 2 ^ s)
      set sRaw := intWordToInt (ramApproxSin S S xSin).val
      set cRaw0 := intWordToInt (ramApproxSin S S xCos).val
      set cRaw := if j ≤ h then cRaw0 else -cRaw0
      have hsc_def : feedbackSinCosInt s j b = (roundDivPow cRaw (b + 24), roundDivPow (-sRaw) (b + 24)) := by
        unfold feedbackSinCosInt; simp only [hs, ↓reduceIte]; rfl
      rw [hsc_def]
      -- Verify exact quarter-turn trig identities for `cos θ` and `sin θ`
      have hsin_id : Real.sin (Real.pi * (kSin : ℝ) / (2 : ℝ) ^ s) = Real.sin θ := by
        dsimp only [kSin, θ]
        split_ifs with hjh
        · rfl
        · have hsub : Real.pi * ((2 * h - j : ℕ) : ℝ) / (2 : ℝ) ^ s = Real.pi - Real.pi * (j : ℝ) / (2 : ℝ) ^ s := by
            have h1 : ((2 * h - j : ℕ) : ℝ) = (2 : ℝ) ^ s - (j : ℝ) := by
              rw [Nat.cast_sub (by omega : j ≤ 2 * h)]; rw [h2h]; push_cast; rfl
            rw [h1]; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
          rw [hsub, Real.sin_pi_sub]
      have hcos_id : (if j ≤ h then Real.sin (Real.pi * (kCos : ℝ) / (2 : ℝ) ^ s)
          else -Real.sin (Real.pi * (kCos : ℝ) / (2 : ℝ) ^ s)) = Real.cos θ := by
        dsimp only [kCos, θ]
        have hhR : (h : ℝ) = (2 : ℝ) ^ s / 2 := by
          have : (2 : ℝ) * (h : ℝ) = (2 : ℝ) ^ s := by exact_mod_cast h2h
          linarith
        split_ifs with hjh
        · have hsub : Real.pi * ((h - j : ℕ) : ℝ) / (2 : ℝ) ^ s = Real.pi / 2 - Real.pi * (j : ℝ) / (2 : ℝ) ^ s := by
            rw [Nat.cast_sub hjh, hhR]; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
          rw [hsub, Real.sin_pi_div_two_sub]
        · have hsub : Real.pi * ((j - h : ℕ) : ℝ) / (2 : ℝ) ^ s = Real.pi * (j : ℝ) / (2 : ℝ) ^ s - Real.pi / 2 := by
            rw [Nat.cast_sub (by omega : h ≤ j), hhR]; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
          rw [hsub, ← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
      have hsRaw_err : |((-sRaw : ℤ) : ℝ) / (2 : ℝ) ^ S - (-Real.sin θ)| ≤ 1 / (16 * (2 : ℝ) ^ b) := by
        have h1 := feedback_trig_sin_err b s kSin hs1 hkSin_le
        rw [hsin_id] at h1
        rw [Int.cast_neg, neg_div, sub_neg_eq_add, show -((sRaw : ℝ) / (2 : ℝ) ^ S) + Real.sin θ =
            -((sRaw : ℝ) / (2 : ℝ) ^ S - Real.sin θ) by ring, abs_neg]
        exact h1
      have hcRaw_err : |(cRaw : ℝ) / (2 : ℝ) ^ S - Real.cos θ| ≤ 1 / (16 * (2 : ℝ) ^ b) := by
        have h1 := feedback_trig_sin_err b s kCos hs1 hkCos_le
        rw [← hcos_id]
        dsimp only [cRaw]
        split_ifs with hjh
        · exact h1
        · rw [Int.cast_neg, neg_div, sub_neg_eq_add, show -((cRaw0 : ℝ) / (2 : ℝ) ^ S) +
              Real.sin (Real.pi * (kCos : ℝ) / (2 : ℝ) ^ s) =
              -((cRaw0 : ℝ) / (2 : ℝ) ^ S - Real.sin (Real.pi * (kCos : ℝ) / (2 : ℝ) ^ s)) by ring, abs_neg]
          exact h1
      -- Combine nearest-integer rounding `≤ (1/2)/2^b` + trig error `≤ (1/16)/2^b` → `≤ (9/16)/2^b` per coord
      have hcoord : ∀ (z : ℤ) (v : ℝ), |(z : ℝ) / (2 : ℝ) ^ S - v| ≤ 1 / (16 * (2 : ℝ) ^ b) →
          |(roundDivPow z (b + 24) : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - v| ≤ 9 / (16 * (2 : ℝ) ^ b) := fun z v hz => by
        rw [hpow]
        have hr := abs_roundDivPow_sub_le z (b + 24)
        have hpowS : (2 : ℝ) ^ S = (2 : ℝ) ^ b * (2 : ℝ) ^ (b + 24) := by
          rw [← pow_add]; congr 1; dsimp only [S, feedbackTrigPrec]; omega
        have hr_sc : |(roundDivPow z (b + 24) : ℝ) * (1 / (2 : ℝ) ^ b) - (z : ℝ) / (2 : ℝ) ^ S| ≤
            1 / (2 * (2 : ℝ) ^ b) := by
          have heq : (roundDivPow z (b + 24) : ℝ) * (1 / (2 : ℝ) ^ b) - (z : ℝ) / (2 : ℝ) ^ S =
              ((roundDivPow z (b + 24) : ℝ) - (z : ℝ) / (2 : ℝ) ^ (b + 24)) * (1 / (2 : ℝ) ^ b) := by
            rw [hpowS]; field_simp [h2b_pos.ne', show (2 : ℝ) ^ (b + 24) ≠ 0 by positivity]
          rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ b)]
          calc _ ≤ (1 / 2) * (1 / (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_right hr (by positivity)
            _ = 1 / (2 * (2 : ℝ) ^ b) := by ring
        have htri := abs_sub_le ((roundDivPow z (b + 24) : ℝ) * (1 / (2 : ℝ) ^ b)) ((z : ℝ) / (2 : ℝ) ^ S) v
        have hadd : 1 / (2 * (2 : ℝ) ^ b) + 1 / (16 * (2 : ℝ) ^ b) = 9 / (16 * (2 : ℝ) ^ b) := by
          field_simp [h2b_pos.ne']; ring
        linarith
      have hre := hcoord cRaw (Real.cos θ) hcRaw_err
      have him := hcoord (-sRaw) (-Real.sin θ) hsRaw_err
      -- Complex norm `≤ √((9/16)^2 + (9/16)^2) / 2^b < 1 / 2^b`
      set dr := (roundDivPow cRaw (b + 24) : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - Real.cos θ
      set di := (roundDivPow (-sRaw) (b + 24) : ℝ) * (2 : ℝ) ^ (-(b : ℝ)) - (-Real.sin θ)
      have hdiff_c : decodeDyadicEntry b (roundDivPow cRaw (b + 24), roundDivPow (-sRaw) (b + 24)) -
          ((Real.cos θ : ℂ) + Complex.I * ((-Real.sin θ : ℝ) : ℂ)) = (dr : ℂ) + Complex.I * (di : ℂ) := by
        dsimp only [decodeDyadicEntry, dr, di]
        push_cast
        ring
      rw [hdiff_c, hpow]
      have hsq : ‖(dr : ℂ) + Complex.I * (di : ℂ)‖ ^ 2 ≤ (1 / (2 : ℝ) ^ b) ^ 2 := by
        have hnsq : ‖(dr : ℂ) + Complex.I * (di : ℂ)‖ ^ 2 = dr ^ 2 + di ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, one_mul, zero_add]
          ring
        rw [hnsq]
        have hdr2 : dr ^ 2 ≤ (9 / (16 * (2 : ℝ) ^ b)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
        have hdi2 : di ^ 2 ≤ (9 / (16 * (2 : ℝ) ^ b)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
        have h162 : (9 / (16 * (2 : ℝ) ^ b)) ^ 2 + (9 / (16 * (2 : ℝ) ^ b)) ^ 2 ≤ (1 / (2 : ℝ) ^ b) ^ 2 := by
          have : (9 / (16 * (2 : ℝ) ^ b)) ^ 2 + (9 / (16 * (2 : ℝ) ^ b)) ^ 2 =
              (162 / 256) * (1 / (2 : ℝ) ^ b) ^ 2 := by ring
          rw [this]; nlinarith [show (0 : ℝ) < (1 / (2 : ℝ) ^ b) ^ 2 by positivity]
        linarith
      nlinarith [norm_nonneg ((dr : ℂ) + Complex.I * (di : ℂ)), show (0 : ℝ) < 1 / (2 : ℝ) ^ b by positivity]

/-- Unitary matrix of `sCompiledPhase1Word fsk s hist p` on `Qubit`. -/
def sCompiledPhase1Mat (fsk : FiniteSynthSpec) (s : ℕ) (hist : QubitVec s) (p : ℕ) :
    Matrix Qubit Qubit ℂ :=
  matOfVec1 (evalCliffordTWord (sCompiledPhase1Word fsk s hist p))

lemma sCompiledPhase1Mat_mem_unitary (fsk : FiniteSynthSpec) (s : ℕ) (hist : QubitVec s) (p : ℕ) :
    sCompiledPhase1Mat fsk s hist p ∈ Matrix.unitaryGroup Qubit ℂ :=
  matOfVec1_mem_unitary (evalCliffordTWord_mem_unitary _)

/-- **Exact `FiniteSynthSpec` Specification for `sCompiledPhase1Word` (ZERO `Classical.choose`!):** -/
theorem sCompiledPhase1Word_spec (fsk : FiniteSynthSpec) (s : ℕ) (hist : QubitVec s)
    (p : ℕ) (hp : 1 ≤ p) :
    (sCompiledPhase1Word fsk s hist p).length ≤ fsk.gateCount 1 p ∧
    fsk.synthSteps 1 p (feedbackPhaseDyadicMat s hist (fsk.entryBits 1 p)) ≤ fsk.bitOps 1 p ∧
    ∃ γ : ℝ, ‖Complex.exp (Complex.I * (γ : ℂ)) • sCompiledPhase1Mat fsk s hist p -
      phase1Mat (recycledFeedbackAngle s hist)‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  refine ⟨fsk.synth_length_le 1 p _ hp, fsk.synth_steps_le 1 p _ hp, ?_⟩
  obtain ⟨γ, hγ⟩ := fsk.synth_uniform_approx 1 p
    (feedbackPhaseDyadicMat s hist (fsk.entryBits 1 p)) hp
    (vec1OfMat (phase1Mat (recycledFeedbackAngle s hist)))
    (vec1OfMat_mem_unitary (phase1Mat_mem_unitary _))
    (feedbackPhaseDyadicMat_approx s hist (fsk.entryBits 1 p))
  refine ⟨γ, ?_⟩
  have hrew : Complex.exp (Complex.I * (γ : ℂ)) • sCompiledPhase1Mat fsk s hist p -
        phase1Mat (recycledFeedbackAngle s hist) =
      matOfVec1 (Complex.exp (Complex.I * (γ : ℂ)) • evalCliffordTWord (sCompiledPhase1Word fsk s hist p) -
        vec1OfMat (phase1Mat (recycledFeedbackAngle s hist))) := by
    ext a b; simp [sCompiledPhase1Mat, matOfVec1, vec1OfMat, qubitEquivVec1]
  rw [hrew]
  exact (matOfVec1_l2_opNorm_le _).trans hγ

/-- Polynomial bound on `feedbackPhasePrepBitOps s b` (`≤ 2^19 * (b + s + 25)^3`). -/
lemma feedbackPhasePrepBitOps_le (s b : ℕ) :
    feedbackPhasePrepBitOps s b ≤ 2 ^ 19 * (b + s + 25) ^ 3 := by
  unfold feedbackPhasePrepBitOps
  set S := feedbackTrigPrec b
  have hpi := ramApproxPi_totalOps_le S S
  have hS_le : S ≤ 2 * (b + s + 25) := by dsimp only [S, feedbackTrigPrec]; omega
  have htw_le : trigWordWidth S S ≤ 8 * (b + s + 25) := by unfold trigWordWidth; omega
  have hsw_le : sinWordWidth S S ≤ 8 * (b + s + 25) := by unfold sinWordWidth; omega
  have hSs_le : S + s + 16 ≤ 4 * (b + s + 25) := by omega
  have hN : 1 ≤ b + s + 25 := by omega
  set X := b + s + 25
  have hX1 : X ≤ X ^ 3 := by
    have : 1 ≤ X ^ 2 := by nlinarith
    nlinarith
  have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have h1 : (ramApproxPi S S).cost.totalOps ≤ 400 * (3 * X) * (8 * X) ^ 2 := by
    have hS1 : S + 1 ≤ 3 * X := by omega
    have hsq : (trigWordWidth S S) ^ 2 ≤ (8 * X) ^ 2 := Nat.pow_le_pow_left htw_le 2
    exact hpi.trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hS1) hsq)
  have h2 : 2 * (48 * (S + s + 16) ^ 2) ≤ 96 * (4 * X) ^ 2 := by
    have := Nat.pow_le_pow_left hSs_le 2; omega
  have h3 : 2 * (100 * (S + 1) * (sinWordWidth S S) ^ 2) ≤ 200 * (3 * X) * (8 * X) ^ 2 := by
    have hS1 : S + 1 ≤ 3 * X := by omega
    have hsq : (sinWordWidth S S) ^ 2 ≤ (8 * X) ^ 2 := Nat.pow_le_pow_left hsw_le 2
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hS1) hsq
    have heq : 2 * (100 * (3 * X) * (8 * X) ^ 2) = 200 * (3 * X) * (8 * X) ^ 2 := by ring
    omega
  have h4 : 16 * (S + 8) ≤ 48 * X := by omega
  have h1' : 400 * (3 * X) * (8 * X) ^ 2 = 76800 * X ^ 3 := by ring
  have h2' : 96 * (4 * X) ^ 2 = 1536 * X ^ 2 := by ring
  have h3' : 200 * (3 * X) * (8 * X) ^ 2 = 38400 * X ^ 3 := by ring
  have h219 : 2 ^ 19 = 524288 := by norm_num
  dsimp only
  omega

/-- Exact unitary equality for `liftFlagWord n a_H w` on `stage1Qubits n a_H`. -/
lemma evalCliffordTWord_liftFlagWord (n a_H : ℕ) (w : List (CliffordTGate 1)) :
    evalCliffordTWord (liftFlagWord n a_H w) =
      liftStage1Mat (liftFlagGate (matOfVec1 (evalCliffordTWord w))) := by
  rw [liftFlagWord, evalCliffordTWord_embed]
  ext x y
  simp only [embedMat, liftStage1Mat, liftFlagGate, matOfVec1, Matrix.kroneckerMap_apply,
    Matrix.one_apply, stage1WireEquiv, Equiv.coe_fn_symm_mk, qubitEquivVec1, Equiv.coe_fn_mk]
  have hrange : ∀ j : Fin (stage1Qubits n a_H),
      j ∉ Set.range (flagWireEmbed n a_H) ↔ j ≠ ⟨0, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩ := by
    intro j; constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · intro h ⟨i, hi⟩; exact h hi.symm
  have hiff : (∀ j : Fin (stage1Qubits n a_H), j ∉ Set.range (flagWireEmbed n a_H) → x j = y j) ↔
      (((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
        (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) =
       ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
        (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) ∧
       (fun s : Fin (stage1ExtraScratch n a_H) =>
          x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) =
       (fun s : Fin (stage1ExtraScratch n a_H) =>
          y ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩)) := by
    constructor
    · intro h
      refine ⟨Prod.ext
          (funext fun i => h _ ((hrange _).mpr (by intro e; have := congrArg Fin.val e; dsimp at this; omega)))
          (funext fun j => h _ ((hrange _).mpr (by intro e; have := congrArg Fin.val e; dsimp at this; omega))),
        funext fun s => h _ ((hrange _).mpr (by intro e; have := congrArg Fin.val e; dsimp at this; omega))⟩
    · rintro ⟨h1, h2⟩ j hj
      have hjne : j.val ≠ 0 := fun e => (hrange j).mp hj (Fin.ext e)
      by_cases hlt1 : j.val < 1 + a_H
      · have := congrFun (congrArg Prod.fst h1) ⟨j.val - 1, by omega⟩
        dsimp only at this
        have hidx : (⟨1 + (j.val - 1), by have := stage1Qubits_ge_reg n a_H; omega⟩ : Fin (stage1Qubits n a_H)) = j :=
          by ext; dsimp; omega
        rwa [hidx] at this
      · by_cases hlt2 : j.val < 1 + a_H + n
        · have := congrFun (congrArg Prod.snd h1) ⟨j.val - (1 + a_H), by omega⟩
          dsimp only at this
          have hidx : (⟨1 + a_H + (j.val - (1 + a_H)), by have := stage1Qubits_ge_reg n a_H; omega⟩ :
              Fin (stage1Qubits n a_H)) = j := by ext; dsimp; omega
          rwa [hidx] at this
        · have := congrFun h2 ⟨j.val - (1 + a_H + n), by have := j.isLt; unfold stage1ExtraScratch; omega⟩
          dsimp only at this
          have hidx : (⟨1 + a_H + n + (j.val - (1 + a_H + n)), by have := stage1Qubits_eq_add_scratch n a_H; omega⟩ :
              Fin (stage1Qubits n a_H)) = j := by ext; dsimp; omega
          rwa [hidx] at this
  by_cases ho : ∀ j : Fin (stage1Qubits n a_H), j ∉ Set.range (flagWireEmbed n a_H) → x j = y j
  · rcases hiff.mp ho with ⟨h1, h2⟩
    rw [ite_eq_left ho]
    simp only [h1, h2, ↓reduceIte, mul_one]
    rfl
  · rw [ite_eq_right ho]
    by_cases h1 : ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
        (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) =
       ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
        (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩))
    · have h2 : (fun s : Fin (stage1ExtraScratch n a_H) =>
            x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) ≠
          (fun s : Fin (stage1ExtraScratch n a_H) =>
            y ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) :=
        fun h => ho (hiff.mpr ⟨h1, h⟩)
      simp [h1, h2]
    · simp [h1]

/-- **Structural Stage 1 Round Specification (`sRecycledQpeRoundProg_spec`):**
    Exact `6 * 2^(m - 1 - s)` oracle calls, structural Clifford+T gate count
    `≤ 2 + phaseWord.length + 2^(m-1-s) * (400*(1+a_H+n) + 60)` (ZERO opaque `.knownUnitary`!),
    and exact unitary equality with `recycledQpeRoundProg`! -/
theorem sRecycledQpeRoundProg_spec (n a_H : ℕ) (ι : Type) (m s : ℕ)
    (phaseWord : List (CliffordTGate 1))
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    sGradProgOracleCalls (sRecycledQpeRoundProg n a_H ι m s phaseWord) = 6 * 2 ^ (m - 1 - s) ∧
    sGradProgGateCount (sRecycledQpeRoundProg n a_H ι m s phaseWord) ≤
      2 + phaseWord.length + 2 ^ (m - 1 - s) * (400 * (1 + a_H + n) + 60) ∧
    sGradProgEval (sRecycledQpeRoundProg n a_H ι m s phaseWord) U U_H V_suf =
      liftStage1Mat (gradProgEval (recycledQpeRoundProg n a_H ι m s
        (matOfVec1 (evalCliffordTWord phaseWord))
        (matOfVec1_mem_unitary (evalCliffordTWord_mem_unitary phaseWord)) 0) U U_H V_suf) := by
  have hp := sCtrlGroverPowProg_spec n a_H ι U U_H V_suf (2 ^ (m - 1 - s))
  refine ⟨?_, ?_, ?_⟩
  · rw [sRecycledQpeRoundProg, sGradProgOracleCalls_append, sGradProgOracleCalls_append, hp.1]
    change 0 + 6 * 2 ^ (m - 1 - s) + 0 = 6 * 2 ^ (m - 1 - s); omega
  · rw [sRecycledQpeRoundProg, sGradProgGateCount_append, sGradProgGateCount_append]
    have hg1 : sGradProgGateCount ([StructuralGradOracleStep.cliffordT (flagHWord n a_H)] :
        List (StructuralGradOracleStep n a_H ι)) = 1 := by
      simp [sGradProgGateCount, StructuralGradOracleStep.gateCount, flagHWord]
    have hg3 : sGradProgGateCount ([StructuralGradOracleStep.cliffordT (liftFlagWord n a_H phaseWord),
        .cliffordT (flagHWord n a_H)] : List (StructuralGradOracleStep n a_H ι)) = phaseWord.length + 1 := by
      simp [sGradProgGateCount, StructuralGradOracleStep.gateCount, liftFlagWord, embedCliffordTWord_length,
        flagHWord]
    rw [hg1, hg3]; omega
  · rw [sRecycledQpeRoundProg, recycledQpeRoundProg, sGradProgEval_append, sGradProgEval_append,
      gradProgEval_append, gradProgEval_append, hp.2.2]
    simp only [sGradProgEval, gradProgEval, List.foldl_cons, List.foldl_nil,
      StructuralGradOracleStep.toUnitary, GradOracleStep.toUnitary,
      evalCliffordTWord_flagHWord, evalCliffordTWord_liftFlagWord,
      liftStage1Mat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- **Structural `FiniteSynthSpec`-Compiled 1-Qubit Recycled QPE Single-Run Distribution**
    (ZERO `SolovayKitaevSpec`, ZERO `Classical.choose`!). -/
def sRecycledCompiledSingleQpeDist (fsk : FiniteSynthSpec) {n a_H : ℕ} {ι : Type}
    (m p_qft : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 ^ m)) :=
  recycledSingleQpeDist m U hU U_H hU_H V_suf hV_suf
    (fun s hist => sCompiledPhase1Mat fsk s hist p_qft)
    (fun s hist => sCompiledPhase1Mat_mem_unitary fsk s hist p_qft)

/-- **Structural `FiniteSynthSpec`-Compiled Joint Calibration Distribution (`2 * k_med + 1` reps):** -/
def sRecycledCompiledQpeCalDist (fsk : FiniteSynthSpec) {n a_H : ℕ} {ι : Type}
    (m k_med p_qft : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution (Fin (2 * k_med + 1) → Fin (2 ^ m)) :=
  probProdPi (fun _ : Fin (2 * k_med + 1) =>
    sRecycledCompiledSingleQpeDist fsk m p_qft U hU U_H hU_H V_suf hV_suf)

private lemma sRecycledQpe_phaseAdjusted_l2_le {n a_H : ℕ} {ι : Type} (m : ℕ)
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
  | zero => exact ⟨fun _ => 0, by simp [recycledQpeStateVec, vecNormSq]⟩
  | succ s ih =>
      rcases ih with ⟨θ_prev, hθ_prev⟩
      refine ⟨fun hist => θ_prev (fun i => hist i.castSucc) + γ_of s (fun i => hist i.castSucc), ?_⟩
      let eSnoc : QubitVec s × Qubit ≃ QubitVec (s + 1) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Qubit) p.1 p.2
          invFun := fun h => (fun i => h i.castSucc, h (Fin.last s))
          left_inv := fun ⟨h, b⟩ => Prod.ext (funext fun i => by simp) (by simp)
          right_inv := fun h => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i }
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
      have hU_diff : ∀ h : QubitVec s,
          ‖Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h‖ ≤ ε_step := by
        intro h
        let G := groverResidualOp U_H (unitaryMulKet U hU (zeroQubitKet n))
        have hUA_eq : UA h =
            liftFlagGate hadamard1Mat * liftFlagGate (phaseA s h) *
              ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat := by
          dsimp only [UA, recycledQpeRoundProg]
          rw [gradProgEval_append, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf]
          simp [gradProgEval, GradOracleStep.toUnitary, Matrix.mul_assoc]; rfl
        have hUB_eq : UB h =
            liftFlagGate hadamard1Mat * liftFlagGate (phaseB s h) *
              ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat := by
          dsimp only [UB, recycledQpeRoundProg]
          rw [gradProgEval_append, gradProgEval_append, ctrlGroverPowProg_eval U hU U_H hU_H V_suf]
          simp [gradProgEval, GradOracleStep.toUnitary, Matrix.mul_assoc]; rfl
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
            ext ⟨b₁, z₁⟩ ⟨b₂, z₂⟩; simp [liftFlagGate, Matrix.kroneckerMap_apply, sub_mul, mul_assoc]
          rw [hk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.mul_assoc]
        rw [hfact]
        have hunit_le : ∀ {α : Type} [Fintype α] [DecidableEq α] {M : Matrix α α ℂ},
            M ∈ Matrix.unitaryGroup α ℂ → ‖M‖ ≤ 1 := by
          intro α _ _ M hM
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          rw [one_mul]
          have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 = vecNormSq (M *ᵥ v.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq]; rfl
          have hR : ‖v‖ ^ 2 = vecNormSq v.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
          rw [vecNormSq_unitary_mulVec hM, ← hR] at hL
          change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ≤ ‖v‖
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M v), norm_nonneg v]
        have hH_u : liftFlagGate (n := n) (a_H := a_H) hadamard1Mat ∈
            Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
          liftFlagGate_mem_unitary hadamard1Mat_mem_unitary
        have hR_u : ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat ∈
            Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ :=
          Submonoid.mul_mem _
            (ctrlOnFlag_mem_unitary (Submonoid.pow_mem _ (groverResidualOp_unitary hU_H _) _)) hH_u
        have hkron : ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
              (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖ ≤
            ‖Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h‖ := by
          set D := Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v => ?_
          have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ)) v‖ ^ 2 ≤
              (‖D‖ * ‖v‖) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
              Fintype.sum_prod_type, Finset.sum_comm]
            have hR_rew : ‖D‖ ^ 2 * ∑ x : Qubit, ∑ y : QubitVec a_H × QubitVec n, ‖v.ofLp (x, y)‖ ^ 2 =
                ∑ y : QubitVec a_H × QubitVec n, ‖D‖ ^ 2 * ∑ x : Qubit, ‖v.ofLp (x, y)‖ ^ 2 := by
              rw [Finset.sum_comm, Finset.mul_sum]
            rw [hR_rew]
            refine Finset.sum_le_sum fun z _ => ?_
            let vz : EuclideanSpace ℂ Qubit := WithLp.toLp 2 (fun b => v.ofLp (b, z))
            have hcol : ∀ b : Qubit,
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (D ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ)) v).ofLp (b, z) =
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) D vz).ofLp b := fun b => by
              simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
                Matrix.one_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b' _ => ?_
              rw [Finset.sum_eq_single z.1]
              · rw [Finset.sum_eq_single z.2]
                · simp [vz]
                · intro y' _ hy'; simp [show z ≠ (z.1, y') from fun h => hy' (congrArg Prod.snd h).symm]
                · simp
              · intro x' _ hx'
                refine Finset.sum_eq_zero fun y' _ => by simp [show z ≠ (x', y') from fun h => hx' (congrArg Prod.fst h).symm]
              · simp
            simp_rw [hcol]
            have hL : ∑ b : Qubit, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D vz).ofLp b‖ ^ 2 =
                ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D vz‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
            have hR : ∑ b : Qubit, ‖v.ofLp (b, z)‖ ^ 2 = ‖vz‖ ^ 2 := (EuclideanSpace.norm_sq_eq vz).symm
            rw [hL, hR, ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ vz) 2
          change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ)) v‖ ≤ ‖D‖ * ‖v‖
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (D ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ)) v),
            mul_nonneg (norm_nonneg D) (norm_nonneg v)]
        calc ‖liftFlagGate hadamard1Mat * _ * _‖
            ≤ ‖liftFlagGate hadamard1Mat * _‖ * ‖ctrlOnFlag (G ^ (2 ^ (m - 1 - s))) * liftFlagGate hadamard1Mat‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ (‖liftFlagGate hadamard1Mat‖ * ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖) * 1 :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) (hunit_le hR_u)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖) * 1 := by
              have h1 := hunit_le hH_u; gcongr
          _ = ‖(Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h) ⊗ₖ
                (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)‖ := by ring
          _ ≤ ‖Complex.exp (Complex.I * (γ_of s h : ℂ)) • phaseA s h - phaseB s h‖ := hkron
          _ ≤ ε_step := happrox s h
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
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eSnoc, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold vecNormSq
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 2
        have hstepA : recycledQpeStateVec m U U_H V_suf phaseA hA (s + 1) (eSnoc (h, b)) z =
            (UA h *ᵥ pad0 (vA h)) (b, z) := by
          simp only [recycledQpeStateVec, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]; rfl
        have hstepB : recycledQpeStateVec m U U_H V_suf phaseB hB (s + 1) (eSnoc (h, b)) z =
            (UB h *ᵥ pad0 (vB h)) (b, z) := by
          simp only [recycledQpeStateVec, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]; rfl
        have hprev_eq : (fun i : Fin s => eSnoc (h, b) i.castSucc) = h := funext fun i => by simp [eSnoc]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hprev_eq, hstepA, hstepB]
        change Complex.exp (Complex.I * ((θ_prev h + γ_of s h : ℝ) : ℂ)) * (UA h *ᵥ pad0 (vA h)) (b, z) -
            (UB h *ᵥ pad0 (vB h)) (b, z) =
          ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h) *ᵥ
            pad0 (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h)) (b, z) +
          ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) *ᵥ pad0 (vB h)) (b, z)
        have hpad_lin : pad0 (Complex.exp (Complex.I * (θ_prev h : ℂ)) • vA h - vB h) =
            Complex.exp (Complex.I * (θ_prev h : ℂ)) • pad0 (vA h) - pad0 (vB h) := by
          funext ⟨c, y⟩; simp only [pad0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        rw [hpad_lin, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hexp : Complex.exp (Complex.I * ((θ_prev h + γ_of s h : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (γ_of s h : ℂ)) * Complex.exp (Complex.I * (θ_prev h : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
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
        rw [← Real.sqrt_sq (norm_nonneg X), hXsq]; exact hθ_prev
      have hY_norm : ‖Y‖ ≤ ε_step := by
        have hYsq : ‖Y‖ ^ 2 ≤ ε_step ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          calc ∑ h : QubitVec s, ∑ q : Qubit × (QubitVec a_H × QubitVec n), ‖Y.ofLp (h, q)‖ ^ 2
              ≤ ∑ h : QubitVec s, ε_step ^ 2 * vecNormSq (vB h) := by
                refine Finset.sum_le_sum fun h _ => ?_
                change vecNormSq ((Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) *ᵥ pad0 (vB h)) ≤ _
                have hmv := vecNorm_mulVec_le (Complex.exp (Complex.I * (γ_of s h : ℂ)) • UA h - UB h) (pad0 (vB h))
                have hmv2 := hmv.trans (mul_le_mul_of_nonneg_right (hU_diff h) (vecNorm_nonneg _))
                have hsq2 := pow_le_pow_left₀ (vecNorm_nonneg _) hmv2 2
                rw [vecNorm_sq, mul_pow, vecNorm_sq, hpad_normSq] at hsq2; exact hsq2
            _ = ε_step ^ 2 * ∑ h : QubitVec s, vecNormSq (vB h) := (Finset.mul_sum _ _ _).symm
            _ = ε_step ^ 2 := by
                rw [recycledQpeStateVec_sum_normSq m U hU U_H hU_H V_suf hV_suf phaseB hB s, mul_one]
        nlinarith [norm_nonneg Y, hε0]
      rw [hXY_eq, Real.sqrt_sq (norm_nonneg (X + Y))]
      calc ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le X Y
        _ ≤ (s : ℝ) * ε_step + ε_step := add_le_add hX_norm hY_norm
        _ = ((s + 1 : ℕ) : ℝ) * ε_step := by push_cast; ring

private lemma sTvDist_born_vecNormSq_le {α β : Type} [Fintype α] [Fintype β]
    (a b : α → (β → ℂ))
    (ha : ∑ y : α, vecNormSq (a y) = 1) (hb : ∑ y : α, vecNormSq (b y) = 1)
    (p q : ProbDistribution α)
    (hp : ∀ y, (p y : ℝ) = vecNormSq (a y)) (hq : ∀ y, (q y : ℝ) = vecNormSq (b y)) :
    tvDist p q ≤ Real.sqrt (∑ y : α, vecNormSq (a y - b y)) := by
  unfold tvDist
  have hterm : ∀ y : α, |(p y : ℝ) - (q y : ℝ)| ≤
      vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) := fun y => by
    rw [hp y, hq y, ← vecNorm_sq (a y), ← vecNorm_sq (b y),
      show vecNorm (a y) ^ 2 - vecNorm (b y) ^ 2 =
        (vecNorm (a y) - vecNorm (b y)) * (vecNorm (a y) + vecNorm (b y)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    let eu : EuclideanSpace ℂ β := WithLp.toLp 2 (a y)
    let ev : EuclideanSpace ℂ β := WithLp.toLp 2 (b y)
    have hnu : ‖eu‖ = vecNorm (a y) := by
      have hsq : ‖eu‖ ^ 2 = vecNorm (a y) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg eu, vecNorm_nonneg (a y)]
    have hnv : ‖ev‖ = vecNorm (b y) := by
      have hsq : ‖ev‖ ^ 2 = vecNorm (b y) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg ev, vecNorm_nonneg (b y)]
    have hnd : ‖eu - ev‖ = vecNorm (a y - b y) := by
      have hsq : ‖eu - ev‖ ^ 2 = vecNorm (a y - b y) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, vecNorm_sq]; rfl
      nlinarith [norm_nonneg (eu - ev), vecNorm_nonneg (a y - b y)]
    rw [← hnu, ← hnv, ← hnd]; exact abs_norm_sub_norm_le eu ev
  have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm y
  have hcs : (∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y))) ^ 2 ≤
      (∑ y : α, vecNormSq (a y - b y)) * (∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2) := by
    simpa only [vecNorm_sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : α => vecNorm (a y - b y)) (fun y : α => vecNorm (a y) + vecNorm (b y))
  have hsum2 : ∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2 ≤ 4 := by
    calc ∑ y : α, (vecNorm (a y) + vecNorm (b y)) ^ 2
        ≤ ∑ y : α, (2 * vecNormSq (a y) + 2 * vecNormSq (b y)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← vecNorm_sq (a y), ← vecNorm_sq (b y)]; nlinarith [sq_nonneg (vecNorm (a y) - vecNorm (b y))]
      _ = 2 * (∑ y : α, vecNormSq (a y)) + 2 * (∑ y : α, vecNormSq (b y)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [ha, hb]; norm_num
  have hprod_le : (∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y))) ^ 2 ≤
      4 * (∑ y : α, vecNormSq (a y - b y)) := by
    calc _ ≤ (∑ y : α, vecNormSq (a y - b y)) * 4 :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum2 (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _))
      _ = 4 * (∑ y : α, vecNormSq (a y - b y)) := by ring
  have hS_le : ∑ y : α, vecNorm (a y - b y) * (vecNorm (a y) + vecNorm (b y)) ≤
      2 * Real.sqrt (∑ y : α, vecNormSq (a y - b y)) := by
    have hsq : (2 * Real.sqrt (∑ y : α, vecNormSq (a y - b y))) ^ 2 =
        4 * (∑ y : α, vecNormSq (a y - b y)) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)]; ring
    nlinarith [Real.sqrt_nonneg (∑ y : α, vecNormSq (a y - b y))]
  linarith

/-- **Uniform `FiniteSynthSpec` Stage 1 Joint Calibration TV Bound (`tvDist_sRecycledCompiledQpeCalDist_le`):** -/
theorem tvDist_sRecycledCompiledQpeCalDist_le (fsk : FiniteSynthSpec) {n a_H : ℕ} {ι : Type}
    (m k_med p_qft : ℕ) (hp_qft : 1 ≤ p_qft)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tvDist (sRecycledCompiledQpeCalDist fsk m k_med p_qft U hU U_H hU_H V_suf hV_suf)
           (qpeCalDist U_H hU_H m k_med (unitaryMulKet U hU (zeroQubitKet n))) ≤
      (((2 * k_med + 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
  have hsingle : tvDist (sRecycledCompiledSingleQpeDist fsk m p_qft U hU U_H hU_H V_suf hV_suf)
      (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf) ≤ (m : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
    let phaseA : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ := fun s h => sCompiledPhase1Mat fsk s h p_qft
    let hA : ∀ s h, phaseA s h ∈ Matrix.unitaryGroup Qubit ℂ := fun s h => sCompiledPhase1Mat_mem_unitary fsk s h p_qft
    let phaseB : (s : ℕ) → QubitVec s → Matrix Qubit Qubit ℂ := fun s h => phase1Mat (recycledFeedbackAngle s h)
    let hB : ∀ s h, phaseB s h ∈ Matrix.unitaryGroup Qubit ℂ := fun s h => phase1Mat_mem_unitary _
    have hex_γ : ∀ s (h : QubitVec s), ∃ γ : ℝ,
        ‖Complex.exp (Complex.I * (γ : ℂ)) • phaseA s h - phaseB s h‖ ≤ (2 : ℝ) ^ (-(p_qft : ℝ)) :=
      fun s h => (sCompiledPhase1Word_spec fsk s h p_qft hp_qft).2.2
    choose γ_of hγ_of using hex_γ
    obtain ⟨θ, hθ⟩ := sRecycledQpe_phaseAdjusted_l2_le m U hU U_H hU_H V_suf hV_suf
      phaseA phaseB hA hB γ_of (by positivity) hγ_of m
    let a : Fin (2 ^ m) → (QubitVec a_H × QubitVec n → ℂ) := fun y =>
      let hist := (finTwoPowEquiv m).symm y
      Complex.exp (Complex.I * (θ hist : ℂ)) • recycledQpeStateVec m U U_H V_suf phaseA hA m hist
    let b : Fin (2 ^ m) → (QubitVec a_H × QubitVec n → ℂ) := fun y =>
      recycledQpeStateVec m U U_H V_suf phaseB hB m ((finTwoPowEquiv m).symm y)
    have ha_eq : ∀ y, vecNormSq (a y) = (sRecycledCompiledSingleQpeDist fsk m p_qft U hU U_H hU_H V_suf hV_suf y : ℝ) := by
      intro y; change vecNormSq (Complex.exp (Complex.I * (θ ((finTwoPowEquiv m).symm y) : ℂ)) • _) = _
      rw [vecNormSq_smul, Complex.norm_exp_I_mul_ofReal, one_pow, one_mul]; rfl
    have hb_eq : ∀ y, vecNormSq (b y) = (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf y : ℝ) := fun _ => rfl
    have htv := sTvDist_born_vecNormSq_le a b
      (by simp_rw [ha_eq]; exact (sRecycledCompiledSingleQpeDist fsk m p_qft U hU U_H hU_H V_suf hV_suf).normalized)
      (by simp_rw [hb_eq]; exact (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf).normalized)
      _ _ (fun y => (ha_eq y).symm) (fun y => (hb_eq y).symm)
    refine htv.trans ?_
    have hsum_eq : ∑ y : Fin (2 ^ m), vecNormSq (a y - b y) =
        ∑ hist : QubitVec m,
          vecNormSq (Complex.exp (Complex.I * (θ hist : ℂ)) •
            recycledQpeStateVec m U U_H V_suf phaseA hA m hist -
            recycledQpeStateVec m U U_H V_suf phaseB hB m hist) :=
      Equiv.sum_comp (finTwoPowEquiv m).symm (fun hist =>
        vecNormSq (Complex.exp (Complex.I * (θ hist : ℂ)) •
          recycledQpeStateVec m U U_H V_suf phaseA hA m hist -
          recycledQpeStateVec m U U_H V_suf phaseB hB m hist))
    rw [hsum_eq]; exact hθ
  rw [← recycledIdealQpeCalDist_eq_qpeCalDist m k_med U hU U_H hU_H V_suf hV_suf]
  unfold sRecycledCompiledQpeCalDist recycledIdealQpeCalDist
  refine (tvDist_probProdPi_le _ _).trans ?_
  calc ∑ _i : Fin (2 * k_med + 1),
          tvDist (sRecycledCompiledSingleQpeDist fsk m p_qft U hU U_H hU_H V_suf hV_suf)
                 (recycledIdealSingleQpeDist m U hU U_H hU_H V_suf hV_suf)
      ≤ ∑ _i : Fin (2 * k_med + 1), ((m : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ))) := Finset.sum_le_sum fun _ _ => hsingle
    _ = (((2 * k_med + 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by simp [Finset.sum_const]; ring

/-! ### 2B. Strict `RealizedOracleProtocol` Bridge Lemmas (`StructuralCostModel`) -/

/-- Oracle semantics `GradOracleId n a_H ι q → Matrix (QubitVec q) (QubitVec q) ℂ`. -/
def gradOracleInterp {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    ∀ q : ℕ, GradOracleId n a_H ι q → Matrix (QubitVec q) (QubitVec q) ℂ
  | _, .callU => liftStage1Mat ((GradOracleStep.callU : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | _, .callUAdj => liftStage1Mat ((GradOracleStep.callUAdj : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | _, .callUH => liftStage1Mat ((GradOracleStep.callUH : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | _, .callUHAdj => liftStage1Mat ((GradOracleStep.callUHAdj : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | _, .callCtrlUH => liftStage1Mat ((GradOracleStep.callCtrlUH : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | _, .callInvSuffix s => liftStage1Mat ((GradOracleStep.callInvSuffix s : GradOracleStep n a_H ι).toUnitary U U_H V_suf)

private lemma liftStage1Mat_mem_unitary {n a_H : ℕ}
    {M : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubit × (QubitVec a_H × QubitVec n)) ℂ) :
    liftStage1Mat M ∈ Matrix.unitaryGroup (QubitVec (stage1Qubits n a_H)) ℂ := by
  have hMM : M * Mᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hM; rwa [Matrix.star_eq_conjTranspose] at this
  have hconj : (liftStage1Mat M)ᴴ = liftStage1Mat Mᴴ := by
    funext x y
    simp only [liftStage1Mat, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : ((stage1WireEquiv n a_H).symm y).2 = ((stage1WireEquiv n a_H).symm x).2
    · rw [ite_eq_left h, ite_eq_left h.symm]; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hconj, ← liftStage1Mat_mul, hMM, liftStage1Mat_one]

lemma gradOracleInterp_mem_unitary {n a_H : ℕ} {ι : Type}
    {U : Matrix (QubitVec n) (QubitVec n) ℂ} (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ}
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    {V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ}
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ∀ q (id : GradOracleId n a_H ι q),
      gradOracleInterp U U_H V_suf q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ
  | _, .callU => liftStage1Mat_mem_unitary ((GradOracleStep.callU : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)
  | _, .callUAdj => liftStage1Mat_mem_unitary ((GradOracleStep.callUAdj : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)
  | _, .callUH => liftStage1Mat_mem_unitary ((GradOracleStep.callUH : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)
  | _, .callUHAdj => liftStage1Mat_mem_unitary ((GradOracleStep.callUHAdj : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)
  | _, .callCtrlUH => liftStage1Mat_mem_unitary ((GradOracleStep.callCtrlUH : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)
  | _, .callInvSuffix s => liftStage1Mat_mem_unitary ((GradOracleStep.callInvSuffix s : GradOracleStep n a_H ι).toUnitary_mem hU hU_H hV_suf)

private lemma evalOracleWord_append {q : ℕ} {O_id : Type}
    (interp : O_id → Matrix (QubitVec q) (QubitVec q) ℂ) :
    ∀ (w₁ w₂ : List (RealizedOracleGate q O_id)),
      evalOracleWord interp (w₁ ++ w₂) = evalOracleWord interp w₂ * evalOracleWord interp w₁
  | [], w₂ => by simp [evalOracleWord]
  | .ct g :: rest, w₂ => by simp [evalOracleWord, evalOracleWord_append interp rest w₂, Matrix.mul_assoc]
  | .oracle id :: rest, w₂ => by simp [evalOracleWord, evalOracleWord_append interp rest w₂, Matrix.mul_assoc]

private lemma evalOracleWord_ct_reverse {q : ℕ} {O_id : Type}
    (interp : O_id → Matrix (QubitVec q) (QubitVec q) ℂ) :
    ∀ w : List (CliffordTGate q),
      evalOracleWord interp (w.reverse.map RealizedOracleGate.ct) = evalCliffordTWord w
  | [] => rfl
  | g :: gs => by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        evalOracleWord_append, evalOracleWord_ct_reverse interp gs, evalCliffordTWord]
      simp [evalOracleWord]

private lemma oracleGateCount_append {q : ℕ} {O_id : Type} :
    ∀ (w₁ w₂ : List (RealizedOracleGate q O_id)),
      oracleGateCount (w₁ ++ w₂) = oracleGateCount w₁ + oracleGateCount w₂
  | [], _ => by simp [oracleGateCount]
  | .ct _ :: rest, w₂ => by simp [oracleGateCount, oracleGateCount_append rest w₂]; omega
  | .oracle _ :: rest, w₂ => by simp [oracleGateCount, oracleGateCount_append rest w₂]

private lemma oracleCallCount_append {q : ℕ} {O_id : Type} :
    ∀ (w₁ w₂ : List (RealizedOracleGate q O_id)),
      oracleCallCount (w₁ ++ w₂) = oracleCallCount w₁ + oracleCallCount w₂
  | [], _ => by simp [oracleCallCount]
  | .ct _ :: rest, w₂ => by simp [oracleCallCount, oracleCallCount_append rest w₂]
  | .oracle _ :: rest, w₂ => by simp [oracleCallCount, oracleCallCount_append rest w₂]; omega

private lemma oracleGateCount_map_ct {q : ℕ} {O_id : Type} :
    ∀ w : List (CliffordTGate q), oracleGateCount (w.map (RealizedOracleGate.ct (O_id := O_id))) = w.length
  | [] => rfl
  | _ :: rest => by simp [oracleGateCount, oracleGateCount_map_ct rest]; omega

private lemma oracleCallCount_map_ct {q : ℕ} {O_id : Type} :
    ∀ w : List (CliffordTGate q), oracleCallCount (w.map (RealizedOracleGate.ct (O_id := O_id))) = 0
  | [] => rfl
  | _ :: rest => by simp [oracleCallCount, oracleCallCount_map_ct rest]

/-- **Exact `RealizedOracleProtocol` Bridge Theorem (`sGradProgToOracleGates_spec`):**
    Converting ANY `List (StructuralGradOracleStep n a_H ι)` into `RealizedOracleGate` preserves
    unitary semantics, oracle call count, AND Clifford+T gate count IDENTICALLY! -/
theorem sGradProgToOracleGates_spec {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    ∀ prog : List (StructuralGradOracleStep n a_H ι),
      evalOracleWord (gradOracleInterp U U_H V_suf (stage1Qubits n a_H)) (sGradProgToOracleGates prog) =
        sGradProgEval prog U U_H V_suf ∧
      oracleCallCount (sGradProgToOracleGates prog) = sGradProgOracleCalls prog ∧
      oracleGateCount (sGradProgToOracleGates prog) = sGradProgGateCount prog
  | [] => ⟨rfl, rfl, rfl⟩
  | step :: rest => by
      have ih := sGradProgToOracleGates_spec U U_H V_suf rest
      have hflat : sGradProgToOracleGates (step :: rest) =
          sGradStepToOracleGates step ++ sGradProgToOracleGates rest := rfl
      have hstep :
          evalOracleWord (gradOracleInterp U U_H V_suf (stage1Qubits n a_H)) (sGradStepToOracleGates step) =
            step.toUnitary U U_H V_suf ∧
          oracleCallCount (sGradStepToOracleGates step) = step.oracleCalls ∧
          oracleGateCount (sGradStepToOracleGates step) = step.gateCount := by
        cases step with
        | callU => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | callUAdj => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | callUH => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | callUHAdj => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | callCtrlUH => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | callInvSuffix s => exact ⟨by simp [sGradStepToOracleGates, evalOracleWord, gradOracleInterp, StructuralGradOracleStep.toUnitary], rfl, rfl⟩
        | cliffordT w =>
            refine ⟨evalOracleWord_ct_reverse _ w,
              oracleCallCount_map_ct w.reverse,
              (oracleGateCount_map_ct w.reverse).trans (List.length_reverse)⟩
      rw [hflat, evalOracleWord_append, oracleCallCount_append, oracleGateCount_append,
        hstep.1, hstep.2.1, hstep.2.2, ih.1, ih.2.1, ih.2.2]
      refine ⟨?_, rfl, rfl⟩
      have hcons : step :: rest = [step] ++ rest := rfl
      rw [hcons, sGradProgEval_append]
      simp [sGradProgEval]

private lemma oracleCallCount_castOracleGates {q₁ q₂ : ℕ} {O : ℕ → Type} (h : q₁ = q₂)
    (w : List (RealizedOracleGate q₁ (O q₁))) :
    oracleCallCount (castOracleGates h w) = oracleCallCount w := by
  subst h; rfl

private lemma oracleGateCount_castOracleGates {q₁ q₂ : ℕ} {O : ℕ → Type} (h : q₁ = q₂)
    (w : List (RealizedOracleGate q₁ (O q₁))) :
    oracleGateCount (castOracleGates h w) = oracleGateCount w := by
  subst h; rfl

/-- **Structural `RealizedOracleProtocol` Width, Gate & Oracle Certification (`gradRealizedOracleSingleProto_spec`):**
    Any structural gradient oracle step compiled to `RealizedOracleProtocol` has exact
    `worstPeakQubits = stage1Qubits n a_H ≤ 2 * (n + 1) + a_H`, exact `worstOracleCalls`, and exact
    `worstGates`! -/
theorem gradRealizedOracleSingleProto_spec {n a_H : ℕ} {ι : Type}
    (prog : List (StructuralGradOracleStep n a_H ι)) (R M_mem W : ℕ) :
    let P := gradRealizedOracleSingleProto prog R M_mem W
    P.worstPeakQubits = stage1Qubits n a_H ∧
    P.worstPeakQubits ≤ 2 * (n + 1) + a_H ∧
    P.worstOracleCalls = sGradProgOracleCalls prog ∧
    P.worstGates = sGradProgGateCount prog := by
  have hsp := sGradProgToOracleGates_spec (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
    (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (fun _ : ι => (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) prog
  refine ⟨by simp [gradRealizedOracleSingleProto, gradRealizedOracleStep,
      RealizedOracleProtocol.worstPeakQubits, RealizedOracleStep.stepLiveQubits],
    by simp [gradRealizedOracleSingleProto, gradRealizedOracleStep,
      RealizedOracleProtocol.worstPeakQubits, RealizedOracleStep.stepLiveQubits]; exact stage1Qubits_le_pair_cap n a_H,
    by simp [gradRealizedOracleSingleProto, gradRealizedOracleStep,
      RealizedOracleProtocol.worstOracleCalls, RealizedOracleStep.stepOracleCount,
      oracleCallCount_castOracleGates, hsp.2.1],
    by simp [gradRealizedOracleSingleProto, gradRealizedOracleStep,
      RealizedOracleProtocol.worstGates, RealizedOracleStep.stepGateCount,
      oracleGateCount_castOracleGates, hsp.2.2]⟩

/-! ### 2C. Zero-HOAS `SRamProg` Controller Specifications & Error Bounds -/

theorem sramDyadicTimeGridProg_spec (m_grid : ℕ) :
    sramMaxCoins (sramDyadicTimeGridProg m_grid) = m_grid ∧
    sramDyadicTimeGridBitOps m_grid ≤ (8 * m_grid + 4) * max 1 m_grid + m_grid ∧
    ∀ st : SRamState 2 1 (max 1 m_grid),
      sramOutDistWith m_grid (sramDyadicTimeGridProg m_grid) st
        (fun s => (⟨(s.regs ⟨0, by decide⟩).val % 2 ^ m_grid, Nat.mod_lt _ (Nat.two_pow_pos m_grid)⟩ : Fin (2 ^ m_grid))) =
      ramUnifFinDist (2 ^ m_grid) (Nat.two_pow_pos m_grid) := by
  refine ⟨sramUnifDyadicDraw_maxCoins m_grid _ _, ?_, fun st =>
    sramUnifDyadicDraw_dist (le_max_right 1 m_grid) (by decide) st⟩
  have h1 := sramUnifDyadicDraw_worstBitOps (R := 2) (M_mem := 1) (W := max 1 m_grid) m_grid ⟨0, by decide⟩ ⟨1, by decide⟩
  have hw : sramWordWidth (max 1 m_grid) = max 1 m_grid := by unfold sramWordWidth; omega
  rw [hw] at h1; exact h1

private lemma sramFinalState_seq {R M_mem W : ℕ} (p q : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (.seq p q) coins st = sramFinalState q coins (sramFinalState p coins st) := by
  simp [sramFinalState, execSRam_seq]

private lemma sramFinalState_seqList_cons {R M_mem W : ℕ} (p : SRamProg R M_mem W)
    (ps : List (SRamProg R M_mem W)) (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (SRamProg.seqList (p :: ps)) coins st =
      sramFinalState (SRamProg.seqList ps) coins (sramFinalState p coins st) := by
  cases ps with
  | nil => simp [SRamProg.seqList, sramFinalState]
  | cons q qs => simp [SRamProg.seqList, sramFinalState_seq]

private lemma sramFinalState_seqList_append {R M_mem W : ℕ}
    (ps qs : List (SRamProg R M_mem W)) (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    sramFinalState (SRamProg.seqList (ps ++ qs)) coins st =
      sramFinalState (SRamProg.seqList qs) coins (sramFinalState (SRamProg.seqList ps) coins st) := by
  induction ps generalizing st with
  | nil => simp [SRamProg.seqList, sramFinalState]
  | cons p ps ih => simp only [List.cons_append, sramFinalState_seqList_cons, ih]

private def sramInstrPreservesReg {R M_mem W : ℕ} (r : Fin R) : SRamInstr R M_mem W → Prop
  | .loadConst dst _ => r ≠ dst
  | .mov dst _ => r ≠ dst
  | .loadMem dst _ => r ≠ dst
  | .storeMem _ _ => True
  | .addMod dst _ _ => r ≠ dst
  | .subMod dst _ _ => r ≠ dst
  | .mulLo dst _ _ => r ≠ dst
  | .mulHi dst _ _ => r ≠ dst
  | .divMod qDst rDst _ _ => r ≠ qDst ∧ r ≠ rDst
  | .sqrtWord dst _ => r ≠ dst
  | .cmpLt dst _ _ => r ≠ dst
  | .cmpEq dst _ _ => r ≠ dst
  | .bitAnd dst _ _ => r ≠ dst
  | .bitOr dst _ _ => r ≠ dst
  | .bitXor dst _ _ => r ≠ dst
  | .bitNot dst _ => r ≠ dst
  | .shl dst _ _ => r ≠ dst
  | .shr dst _ _ => r ≠ dst
  | .shlReg dst _ _ => r ≠ dst
  | .shrReg dst _ _ => r ≠ dst
  | .drawCoin dst => r ≠ dst

private def sramProgPreservesReg {R M_mem W : ℕ} (r : Fin R) : SRamProg R M_mem W → Prop
  | .nop => True
  | .instr ins => sramInstrPreservesReg r ins
  | .seq p q => sramProgPreservesReg r p ∧ sramProgPreservesReg r q
  | .ifNz _ p q => sramProgPreservesReg r p ∧ sramProgPreservesReg r q
  | .repeatN _ p => sramProgPreservesReg r p
  | .whileNz _ _ p => sramProgPreservesReg r p

private lemma sramFinalState_reg_of_preserves {R M_mem W : ℕ} {r : Fin R}
    (coins : ℕ → Bool) : ∀ (p : SRamProg R M_mem W) (st : SRamState R M_mem W),
    sramProgPreservesReg r p → (sramFinalState p coins st).regs r = st.regs r
  | .nop, _, _ => rfl
  | .instr ins, st, h => by
      cases ins with
      | divMod qDst rDst a b =>
          simp only [sramProgPreservesReg, sramInstrPreservesReg] at h
          simp [sramFinalState, execSRam_instr, execSRamInstr, SRamState.setReg,
            Function.update_of_ne h.1, Function.update_of_ne h.2]
      | storeMem _ _ =>
          simp only [sramFinalState, execSRam_instr, execSRamInstr, SRamState.writeMemNat, SRamState.setMem]
          split_ifs <;> rfl
      | loadConst _ _ | mov _ _ | loadMem _ _ | addMod _ _ _ | subMod _ _ _ | mulLo _ _ _
      | mulHi _ _ _ | sqrtWord _ _ | cmpLt _ _ _ | cmpEq _ _ _ | bitAnd _ _ _ | bitOr _ _ _
      | bitXor _ _ _ | bitNot _ _ | shl _ _ _ | shr _ _ _ | shlReg _ _ _ | shrReg _ _ _
      | drawCoin _ =>
          simp only [sramProgPreservesReg, sramInstrPreservesReg] at h
          simp [sramFinalState, execSRam_instr, execSRamInstr, SRamState.setReg,
            Function.update_of_ne h]
  | .seq p q, st, ⟨hp, hq⟩ => by
      rw [sramFinalState_seq, sramFinalState_reg_of_preserves coins q _ hq,
        sramFinalState_reg_of_preserves coins p _ hp]
  | .ifNz c p q, st, ⟨hp, hq⟩ => by
      dsimp only [sramFinalState, execSRam]
      split_ifs
      · exact sramFinalState_reg_of_preserves coins p st hp
      · exact sramFinalState_reg_of_preserves coins q st hq
  | .repeatN k p, st, hp => by
      induction k generalizing st with
      | zero => rfl
      | succ k ih =>
          change (sramFinalState (.repeatN k p) coins (sramFinalState p coins st)).regs r = st.regs r
          exact (ih (sramFinalState p coins st) hp).trans (sramFinalState_reg_of_preserves coins p st hp)
  | .whileNz fuel c p, st, hp => by
      induction fuel generalizing st with
      | zero => rfl
      | succ fuel ih =>
          unfold sramFinalState
          rw [execSRam_whileNz_succ]
          split_ifs
          · exact (ih (sramFinalState p coins st) hp).trans (sramFinalState_reg_of_preserves coins p st hp)
          · rfl

private lemma sramFinalState_loadArr {R M_mem W : ℕ} (hM : 0 < M_mem)
    (base : ℕ) (rAddr rIdx rDst : Fin R) (hAI : rAddr ≠ rIdx) (_hDA : rDst ≠ rAddr)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hb : base < 2 ^ W) (hsum : base + (st.regs rIdx).val < 2 ^ W)
    (hsumM : base + (st.regs rIdx).val < M_mem) :
    let p : SRamProg R M_mem W := SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W base)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rDst rAddr)
    ]
    let st' := sramFinalState p coins st
    st'.regs rDst = st.mem ⟨base + (st.regs rIdx).val, hsumM⟩ ∧
    (∀ r : Fin R, r ≠ rAddr → r ≠ rDst → st'.regs r = st.regs r) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  intro p st'
  have h1 : st'.regs rDst = st.mem ⟨base + (st.regs rIdx).val, hsumM⟩ := by
    simp [st', p, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
      SRamState.setReg, SRamState.readMemNat, hM, Function.update_of_ne hAI.symm,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hsumM]
  have h2 : ∀ r : Fin R, r ≠ rAddr → r ≠ rDst → st'.regs r = st.regs r := fun r hr1 hr2 =>
    sramFinalState_reg_of_preserves coins p st (by
      simp [p, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg, hr1, hr2])
  exact ⟨h1, h2, rfl, rfl⟩

/-- Exact functional specification of `sramRatLinearComb` from `WUP.Foundations.StructuralCostModel`. -/
theorem sramRatLinearComb_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    (M cSBase cMBase xSBase xMBase : ℕ)
    (hMem : cSBase + M ≤ M_mem ∧ cMBase + M ≤ M_mem ∧ xSBase + M ≤ M_mem ∧ xMBase + M ≤ M_mem)
    (hMLt : M_mem < 2 ^ W)
    {rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R}
    (hD : [rIdx, rOne, rAddr, rCS, rCM, rXS, rXM, rPS, rPM, rAccS, rAccM, rNS, rNM, rCmp].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hCS : ∀ i : Fin M, (st.mem ⟨cSBase + i.val, by omega⟩).val ≤ 1)
    (hXS : ∀ i : Fin M, (st.mem ⟨xSBase + i.val, by omega⟩).val ≤ 1)
    (hSumLt : ∑ i : Fin M, (st.mem ⟨cMBase + i.val, by omega⟩).val *
        (st.mem ⟨xMBase + i.val, by omega⟩).val < 2 ^ W) :
    let st' := sramFinalState (sramRatLinearComb M cSBase cMBase xSBase xMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) coins st
    sramSignedVal (st'.regs rAccS) (st'.regs rAccM) =
      ∑ i : Fin M,
        sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
        sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩) ∧
    (st'.regs rAccS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hne : ∀ (a b : Fin 14), a ≠ b →
      ([rIdx, rOne, rAddr, rCS, rCM, rXS, rXM, rPS, rPM, rAccS, rAccM, rNS, rNM, rCmp][a.val]'(by simp)) ≠
      ([rIdx, rOne, rAddr, rCS, rCM, rXS, rXM, rPS, rPM, rAccS, rAccM, rNS, rNM, rCmp][b.val]'(by simp)) := by
    intro a b hab h
    exact hab (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hD)
      (a₁ := ⟨a.val, by simp⟩) (a₂ := ⟨b.val, by simp⟩) h)))
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hW)
  by_cases hM0 : M = 0
  · subst hM0
    have hAcc : rAccS ≠ rAccM := hne 9 10 (by decide)
    simp [sramRatLinearComb, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
      execSRamInstr, execSRam_repeatN_zero, SRamState.setReg, Function.update_of_ne hAcc, sramSignedVal]
  · have hMmem_pos : 0 < M_mem := by omega
    let body : SRamProg R M_mem W := SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W cSBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rCS rAddr),
      .instr (.loadConst rAddr (sramWrap W cMBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rCM rAddr),
      .instr (.loadConst rAddr (sramWrap W xSBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rXS rAddr),
      .instr (.loadConst rAddr (sramWrap W xMBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rXM rAddr),
      sramSignedMul rCS rCM rXS rXM rPS rPM,
      sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp,
      .instr (.mov rAccS rNS),
      .instr (.mov rAccM rNM),
      .instr (.addMod rIdx rIdx rOne)
    ]
    have hloop : ∀ (k : ℕ) (hk : k ≤ M) (s : SRamState R M_mem W),
        (s.regs rIdx).val = M - k → (s.regs rOne).val = 1 →
        (s.regs rAccS).val ≤ 1 →
        (s.regs rAccM).val ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - k),
          (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val →
        sramSignedVal (s.regs rAccS) (s.regs rAccM) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - k),
            sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
            sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩) →
        s.mem = st.mem →
        let s' := (execSRam (.repeatN k body) coins s).1
        sramSignedVal (s'.regs rAccS) (s'.regs rAccM) =
          ∑ i : Fin M,
            sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
            sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩) ∧
        (s'.regs rAccS).val ≤ 1 ∧ s'.mem = st.mem ∧ s'.coinIdx = s.coinIdx := by
      intro k
      induction k with
      | zero =>
          intro _ s _ _ hAS _ hval hmem
          simp only [execSRam_repeatN_zero, Nat.sub_zero] at hval ⊢
          have hfilt : Finset.univ.filter (fun i : Fin M => i.val < M) = Finset.univ := by ext i; simp
          rw [hfilt] at hval
          exact ⟨hval, hAS, hmem, trivial⟩
      | succ k ih =>
          intro hk s hIdx hOne hAS hAM hval hmem
          rw [execSRam_repeatN_succ]; dsimp only
          set idx : Fin M := ⟨M - (k + 1), by omega⟩
          -- Decompose `body` into: load4 -> signedMul -> signedAdd -> mov/inc
          let pLoad : SRamProg R M_mem W := SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W cSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCS rAddr),
            .instr (.loadConst rAddr (sramWrap W cMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCM rAddr),
            .instr (.loadConst rAddr (sramWrap W xSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXS rAddr),
            .instr (.loadConst rAddr (sramWrap W xMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXM rAddr)
          ]
          let pTail : SRamProg R M_mem W := SRamProg.seqList [
            .instr (.mov rAccS rNS), .instr (.mov rAccM rNM), .instr (.addMod rIdx rIdx rOne)
          ]
          have hbody_def : body = SRamProg.seqList (
              ([.instr (.loadConst rAddr (sramWrap W cSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCS rAddr),
                .instr (.loadConst rAddr (sramWrap W cMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCM rAddr),
                .instr (.loadConst rAddr (sramWrap W xSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXS rAddr),
                .instr (.loadConst rAddr (sramWrap W xMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXM rAddr)] ++
               [sramSignedMul rCS rCM rXS rXM rPS rPM,
                sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp]) ++
              [.instr (.mov rAccS rNS), .instr (.mov rAccM rNM), .instr (.addMod rIdx rIdx rOne)]) := rfl
          have hbody_eq : (execSRam body coins s).1 =
              sramFinalState pTail coins
                (sramFinalState (sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp) coins
                  (sramFinalState (sramSignedMul rCS rCM rXS rXM rPS rPM) coins
                    (sramFinalState pLoad coins s))) := by
            change sramFinalState body coins s = _
            rw [hbody_def, sramFinalState_seqList_append, sramFinalState_seqList_append,
              sramFinalState_seqList_cons, sramFinalState_seqList_cons]
            rfl
          let s1 := sramFinalState pLoad coins s
          have hcs_lt : cSBase < 2 ^ W := by omega
          have hcm_lt : cMBase < 2 ^ W := by omega
          have hxs_lt : xSBase < 2 ^ W := by omega
          have hxm_lt : xMBase < 2 ^ W := by omega
          have hcs_idx_lt : cSBase + idx.val < M_mem := by dsimp only [idx]; omega
          have hcm_idx_lt : cMBase + idx.val < M_mem := by dsimp only [idx]; omega
          have hxs_idx_lt : xSBase + idx.val < M_mem := by dsimp only [idx]; omega
          have hxm_idx_lt : xMBase + idx.val < M_mem := by dsimp only [idx]; omega
          have hs1 : s1.regs rCS = st.mem ⟨cSBase + idx.val, hcs_idx_lt⟩ ∧
              s1.regs rCM = st.mem ⟨cMBase + idx.val, hcm_idx_lt⟩ ∧
              s1.regs rXS = st.mem ⟨xSBase + idx.val, hxs_idx_lt⟩ ∧
              s1.regs rXM = st.mem ⟨xMBase + idx.val, hxm_idx_lt⟩ ∧
              s1.regs rAccS = s.regs rAccS ∧ s1.regs rAccM = s.regs rAccM ∧
              s1.regs rIdx = s.regs rIdx ∧ s1.regs rOne = s.regs rOne ∧
              s1.mem = st.mem ∧ s1.coinIdx = s.coinIdx := by
            let pA : SRamProg R M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W cSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCS rAddr)]
            let pB : SRamProg R M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W cMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCM rAddr)]
            let pC : SRamProg R M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W xSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXS rAddr)]
            let pD : SRamProg R M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W xMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXM rAddr)]
            have hpL_def : pLoad = SRamProg.seqList (
                ([.instr (.loadConst rAddr (sramWrap W cSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCS rAddr)] ++
                 [.instr (.loadConst rAddr (sramWrap W cMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rCM rAddr)]) ++
                ([.instr (.loadConst rAddr (sramWrap W xSBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXS rAddr)] ++
                 [.instr (.loadConst rAddr (sramWrap W xMBase)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rXM rAddr)])) := rfl
            let sa := sramFinalState pA coins s
            let sb := sramFinalState pB coins sa
            let sc := sramFinalState pC coins sb
            let sd := sramFinalState pD coins sc
            have hs1_eq : s1 = sd := by
              change sramFinalState pLoad coins s = sd
              rw [hpL_def, sramFinalState_seqList_append, sramFinalState_seqList_append, sramFinalState_seqList_append]
            have hA := sramFinalState_loadArr hMmem_pos cSBase rAddr rIdx rCS (hne 2 0 (by decide)) (hne 3 2 (by decide))
              coins s hcs_lt (by omega) (by omega)
            have hIdxA : sa.regs rIdx = s.regs rIdx := hA.2.1 rIdx (hne 0 2 (by decide)) (hne 0 3 (by decide))
            have hB := sramFinalState_loadArr hMmem_pos cMBase rAddr rIdx rCM (hne 2 0 (by decide)) (hne 4 2 (by decide))
              coins sa hcm_lt (by rw [hIdxA]; omega) (by rw [hIdxA]; omega)
            have hIdxB : sb.regs rIdx = s.regs rIdx := (hB.2.1 rIdx (hne 0 2 (by decide)) (hne 0 4 (by decide))).trans hIdxA
            have hC := sramFinalState_loadArr hMmem_pos xSBase rAddr rIdx rXS (hne 2 0 (by decide)) (hne 5 2 (by decide))
              coins sb hxs_lt (by rw [hIdxB]; omega) (by rw [hIdxB]; omega)
            have hIdxC : sc.regs rIdx = s.regs rIdx := (hC.2.1 rIdx (hne 0 2 (by decide)) (hne 0 5 (by decide))).trans hIdxB
            have hD := sramFinalState_loadArr hMmem_pos xMBase rAddr rIdx rXM (hne 2 0 (by decide)) (hne 6 2 (by decide))
              coins sc hxm_lt (by rw [hIdxC]; omega) (by rw [hIdxC]; omega)
            have hpres_all : ∀ r : Fin R, r ≠ rAddr → r ≠ rCS → r ≠ rCM → r ≠ rXS → r ≠ rXM → sd.regs r = s.regs r :=
              fun r ha h3 h4 h5 h6 =>
                (hD.2.1 r ha h6).trans ((hC.2.1 r ha h5).trans ((hB.2.1 r ha h4).trans (hA.2.1 r ha h3)))
            have hIdx_val : (s.regs rIdx).val = idx.val := hIdx
            rw [hs1_eq]
            refine ⟨?_, ?_, ?_, ?_,
              hpres_all rAccS (hne 9 2 (by decide)) (hne 9 3 (by decide)) (hne 9 4 (by decide)) (hne 9 5 (by decide)) (hne 9 6 (by decide)),
              hpres_all rAccM (hne 10 2 (by decide)) (hne 10 3 (by decide)) (hne 10 4 (by decide)) (hne 10 5 (by decide)) (hne 10 6 (by decide)),
              hpres_all rIdx (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 0 5 (by decide)) (hne 0 6 (by decide)),
              hpres_all rOne (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 1 5 (by decide)) (hne 1 6 (by decide)),
              hD.2.2.1.trans (hC.2.2.1.trans (hB.2.2.1.trans (hA.2.2.1.trans hmem))),
              hD.2.2.2.trans (hC.2.2.2.trans (hB.2.2.2.trans hA.2.2.2))⟩
            · rw [hD.2.1 rCS (hne 3 2 (by decide)) (hne 3 6 (by decide)),
                  hC.2.1 rCS (hne 3 2 (by decide)) (hne 3 5 (by decide)),
                  hB.2.1 rCS (hne 3 2 (by decide)) (hne 3 4 (by decide)), hA.1, hmem]
              congr 1; exact Fin.ext (by simp [hIdx_val])
            · rw [hD.2.1 rCM (hne 4 2 (by decide)) (hne 4 6 (by decide)),
                  hC.2.1 rCM (hne 4 2 (by decide)) (hne 4 5 (by decide)), hB.1, hA.2.2.1, hmem]
              congr 1; exact Fin.ext (by simp [hIdxA, hIdx_val])
            · rw [hD.2.1 rXS (hne 5 2 (by decide)) (hne 5 6 (by decide)), hC.1, hB.2.2.1, hA.2.2.1, hmem]
              congr 1; exact Fin.ext (by simp [hIdxB, hIdx_val])
            · rw [hD.1, hC.2.2.1, hB.2.2.1, hA.2.2.1, hmem]
              congr 1; exact Fin.ext (by simp [hIdxC, hIdx_val])
          -- Term bound `prod_idx + prevSum ≤ totalSum < 2 ^ W`
          have hfilt_succ : Finset.univ.filter (fun i : Fin M => i.val < M - k) =
              insert idx (Finset.univ.filter (fun i : Fin M => i.val < M - (k + 1))) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, idx]; omega
          have hidx_not : idx ∉ Finset.univ.filter (fun i : Fin M => i.val < M - (k + 1)) := by
            simp [idx]
          have hsum_le_tot : (st.mem ⟨cMBase + idx.val, hcm_idx_lt⟩).val * (st.mem ⟨xMBase + idx.val, hxm_idx_lt⟩).val +
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - (k + 1)),
                (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val < 2 ^ W := by
            have h1 : (st.mem ⟨cMBase + idx.val, hcm_idx_lt⟩).val * (st.mem ⟨xMBase + idx.val, hxm_idx_lt⟩).val +
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - (k + 1)),
                  (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val =
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - k),
                  (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val := by
              rw [hfilt_succ, Finset.sum_insert hidx_not]
            rw [h1]
            exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hSumLt
          have hprod_lt : (s1.regs rCM).val * (s1.regs rXM).val < 2 ^ W := by
            rw [hs1.2.1, hs1.2.2.2.1]; omega
          let s2 := sramFinalState (sramSignedMul rCS rCM rXS rXM rPS rPM) coins s1
          have hs2_mul := sramSignedMul_spec hW (rSA := rCS) (rSB := rXS) (rDS := rPS) (rDM := rPM)
            (hne 7 8 (by decide)) (hne 8 3 (by decide)) (hne 8 5 (by decide))
            coins s1 (by rw [hs1.1]; exact hCS idx) (by rw [hs1.2.2.1]; exact hXS idx) hprod_lt
          have hs2_mag : (s2.regs rPM).val = (st.mem ⟨cMBase + idx.val, hcm_idx_lt⟩).val *
              (st.mem ⟨xMBase + idx.val, hxm_idx_lt⟩).val := by
            have h1 : |sramSignedVal (s2.regs rPS) (s2.regs rPM)| = ((s2.regs rPM).val : ℤ) := by
              unfold sramSignedVal; split_ifs <;> simp
            have h2 : |sramSignedVal (s1.regs rCS) (s1.regs rCM)| = ((s1.regs rCM).val : ℤ) := by
              unfold sramSignedVal; split_ifs <;> simp
            have h3 : |sramSignedVal (s1.regs rXS) (s1.regs rXM)| = ((s1.regs rXM).val : ℤ) := by
              unfold sramSignedVal; split_ifs <;> simp
            rw [hs2_mul.1, abs_mul, h2, h3, hs1.2.1, hs1.2.2.2.1] at h1
            exact_mod_cast h1.symm
          have hs2_pres : ∀ r : Fin R, r ≠ rPS → r ≠ rPM → s2.regs r = s1.regs r := fun r hr1 hr2 =>
            sramFinalState_reg_of_preserves coins (sramSignedMul rCS rCM rXS rXM rPS rPM) s1 (by
              simp [sramSignedMul, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg, hr1, hr2])
          have hAccS2 : s2.regs rAccS = s.regs rAccS :=
            (hs2_pres rAccS (hne 9 7 (by decide)) (hne 9 8 (by decide))).trans hs1.2.2.2.2.1
          have hAccM2 : s2.regs rAccM = s.regs rAccM :=
            (hs2_pres rAccM (hne 10 7 (by decide)) (hne 10 8 (by decide))).trans hs1.2.2.2.2.2.1
          have hIdx2 : s2.regs rIdx = s.regs rIdx :=
            (hs2_pres rIdx (hne 0 7 (by decide)) (hne 0 8 (by decide))).trans hs1.2.2.2.2.2.2.1
          have hOne2 : s2.regs rOne = s.regs rOne :=
            (hs2_pres rOne (hne 1 7 (by decide)) (hne 1 8 (by decide))).trans hs1.2.2.2.2.2.2.2.1
          let s3 := sramFinalState (sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp) coins s2
          have hs3_add := sramSignedAdd_spec hW (rSA := rAccS) (rMA := rAccM) (rSB := rPS)
            (rMB := rPM) (rDS := rNS) (rDM := rNM) (rCmp := rCmp)
            (hne 13 9 (by decide)) (hne 13 10 (by decide))
            (hne 13 7 (by decide)) (hne 13 8 (by decide))
            (hne 11 12 (by decide)) (hne 11 9 (by decide))
            (hne 11 10 (by decide)) (hne 11 7 (by decide))
            (hne 11 8 (by decide)) (hne 12 9 (by decide))
            (hne 12 10 (by decide)) (hne 12 7 (by decide))
            (hne 12 8 (by decide))
            coins s2 (by rw [hAccS2]; exact hAS) hs2_mul.2.1
            (by rw [hAccM2, hs2_mag]; omega)
          have hs3_pres : ∀ r : Fin R, r ≠ rNS → r ≠ rNM → r ≠ rCmp → s3.regs r = s2.regs r := fun r h1 h2 h3 =>
            sramFinalState_reg_of_preserves coins (sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp) s2 (by
              simp [sramSignedAdd, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg, h1, h2, h3])
          have hIdx3 : s3.regs rIdx = s.regs rIdx :=
            (hs3_pres rIdx (hne 0 11 (by decide)) (hne 0 12 (by decide))
              (hne 0 13 (by decide))).trans hIdx2
          have hOne3 : s3.regs rOne = s.regs rOne :=
            (hs3_pres rOne (hne 1 11 (by decide)) (hne 1 12 (by decide))
              (hne 1 13 (by decide))).trans hOne2
          have hNM_le : (s3.regs rNM).val ≤ (s.regs rAccM).val +
              (st.mem ⟨cMBase + idx.val, hcm_idx_lt⟩).val * (st.mem ⟨xMBase + idx.val, hxm_idx_lt⟩).val := by
            have h1 : |sramSignedVal (s3.regs rNS) (s3.regs rNM)| = ((s3.regs rNM).val : ℤ) := by
              unfold sramSignedVal; split_ifs <;> simp
            have h2 : |sramSignedVal (s2.regs rAccS) (s2.regs rAccM)| = ((s.regs rAccM).val : ℤ) := by
              rw [hAccS2, hAccM2]; unfold sramSignedVal; split_ifs <;> simp
            have h3 : |sramSignedVal (s2.regs rPS) (s2.regs rPM)| = ((s2.regs rPM).val : ℤ) := by
              unfold sramSignedVal; split_ifs <;> simp
            have htri : |sramSignedVal (s3.regs rNS) (s3.regs rNM)| ≤
                |sramSignedVal (s2.regs rAccS) (s2.regs rAccM)| + |sramSignedVal (s2.regs rPS) (s2.regs rPM)| := by
              rw [hs3_add.1]; exact abs_add_le _ _
            rw [h1, h2, h3, hs2_mag] at htri; omega
          let s4 := sramFinalState pTail coins s3
          have hs4_eq : (execSRam body coins s).1 = s4 := hbody_eq
          have hIdx4 : (s4.regs rIdx).val = M - k := by
            have h09 : rIdx ≠ rAccS := hne 0 9 (by decide)
            have h0A : rIdx ≠ rAccM := hne 0 10 (by decide)
            have h19 : rOne ≠ rAccS := hne 1 9 (by decide)
            have h1A : rOne ≠ rAccM := hne 1 10 (by decide)
            simp only [s4, pTail, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, Function.update_self,
              Function.update_of_ne h09, Function.update_of_ne h0A,
              Function.update_of_ne h19, Function.update_of_ne h1A,
              hIdx3, hOne3, hIdx, hOne, sramWrap_val_of_lt (show M - (k + 1) + 1 < 2 ^ W by omega)]
            omega
          have hOne4 : (s4.regs rOne).val = 1 := by
            have h10 : rOne ≠ rIdx := hne 1 0 (by decide)
            have h19 : rOne ≠ rAccS := hne 1 9 (by decide)
            have h1A : rOne ≠ rAccM := hne 1 10 (by decide)
            simp only [s4, pTail, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, Function.update_of_ne h10, Function.update_of_ne h19,
              Function.update_of_ne h1A, hOne3, hOne]
          have hAccS4 : s4.regs rAccS = s3.regs rNS := by
            have h90 : rAccS ≠ rIdx := hne 9 0 (by decide)
            have h9A : rAccS ≠ rAccM := hne 9 10 (by decide)
            simp [s4, pTail, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, Function.update_of_ne h90, Function.update_of_ne h9A]
          have hAccM4 : s4.regs rAccM = s3.regs rNM := by
            have hA0 : rAccM ≠ rIdx := hne 10 0 (by decide)
            have hC9 : rNM ≠ rAccS := hne 12 9 (by decide)
            simp [s4, pTail, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, Function.update_of_ne hA0, Function.update_of_ne hC9]
          have hmem4 : s4.mem = st.mem :=
            (show s4.mem = s3.mem from rfl).trans (hs3_add.2.2.1.trans (hs2_mul.2.2.1.trans hs1.2.2.2.2.2.2.2.2.1))
          have hcoin4 : s4.coinIdx = s.coinIdx :=
            (show s4.coinIdx = s3.coinIdx from rfl).trans (hs3_add.2.2.2.trans (hs2_mul.2.2.2.trans hs1.2.2.2.2.2.2.2.2.2))
          have hval4 : sramSignedVal (s4.regs rAccS) (s4.regs rAccM) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - k),
                sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
                sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩) := by
            rw [hAccS4, hAccM4, hs3_add.1, hAccS2, hAccM2, hval, hs2_mul.1, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1,
              hfilt_succ, Finset.sum_insert hidx_not, add_comm]
          have hAM4 : (s4.regs rAccM).val ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < M - k),
              (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val := by
            rw [hAccM4, hfilt_succ, Finset.sum_insert hidx_not]; omega
          rw [hs4_eq]
          have hrec := ih (by omega) s4 hIdx4 hOne4 (by rw [hAccS4]; exact hs3_add.2.1) hAM4 hval4 hmem4
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.trans hcoin4⟩
    let s0 := sramFinalState (SRamProg.seqList [
      .instr (.loadConst rIdx (sramZero W)),
      .instr (.loadConst rOne (sramWrap W 1)),
      .instr (.loadConst rAccS (sramZero W)),
      .instr (.loadConst rAccM (sramZero W))
    ]) coins st
    have hprog_def : sramRatLinearComb M cSBase cMBase xSBase xMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp =
        SRamProg.seqList (
          [.instr (.loadConst rIdx (sramZero W)), .instr (.loadConst rOne (sramWrap W 1)),
           .instr (.loadConst rAccS (sramZero W)), .instr (.loadConst rAccM (sramZero W))] ++
          [.repeatN M body]) := rfl
    have hsplit : sramFinalState (sramRatLinearComb M cSBase cMBase xSBase xMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) coins st =
        (execSRam (.repeatN M body) coins s0).1 := by
      rw [hprog_def, sramFinalState_seqList_append, sramFinalState_seqList_cons]
      rfl
    rw [hsplit]
    have hs0 : (s0.regs rIdx).val = 0 ∧ (s0.regs rOne).val = 1 ∧ (s0.regs rAccS).val = 0 ∧
        (s0.regs rAccM).val = 0 ∧ s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
      have h01 : rIdx ≠ rOne := hne 0 1 (by decide)
      have h09 : rIdx ≠ rAccS := hne 0 9 (by decide)
      have h0A : rIdx ≠ rAccM := hne 0 10 (by decide)
      have h19 : rOne ≠ rAccS := hne 1 9 (by decide)
      have h1A : rOne ≠ rAccM := hne 1 10 (by decide)
      have h9A : rAccS ≠ rAccM := hne 9 10 (by decide)
      simp [s0, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_of_ne h01, Function.update_of_ne h09, Function.update_of_ne h0A,
        Function.update_of_ne h19, Function.update_of_ne h1A, Function.update_of_ne h9A,
        show 0 < W from hW]
    have hfin := hloop M le_rfl s0 (by rw [hs0.1, Nat.sub_self]) hs0.2.1 (by rw [hs0.2.2.1]; omega)
      (by rw [hs0.2.2.2.1]; exact Nat.zero_le _)
      (by simp [sramSignedVal, hs0.2.2.1, hs0.2.2.2.1]) hs0.2.2.2.2.1
    exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.trans hs0.2.2.2.2.2⟩

set_option maxHeartbeats 1500000 in
/-- Exact functional specification of `sramClipRawArrayProg`: clips every `rawNum j` into
    `[-rawDen, rawDen]` (with optional negation `negFlag`) and preserves all memory outside `[2*M, 4*M)`. -/
theorem sramClipRawArrayProg_spec {M_mem W : ℕ} (hW : 1 ≤ W) (M rawDen : ℕ) (negFlag : Bool)
    (hMem : 4 * M ≤ M_mem) (hMLt : M_mem < 2 ^ W) (hDenLt : rawDen < 2 ^ W)
    (coins : ℕ → Bool) (st : SRamState 18 M_mem W)
    (hRS : ∀ j : Fin M, (st.mem ⟨j.val, by omega⟩).val ≤ 1) :
    let st' := sramFinalState (sramClipRawArrayProg M rawDen negFlag) coins st
    (∀ j : Fin M,
      sramSignedVal (st'.mem ⟨2 * M + j.val, by omega⟩) (st'.mem ⟨3 * M + j.val, by omega⟩) =
        clampInt rawDen (if negFlag then
          -sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)
        else
          sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)) ∧
      (st'.mem ⟨2 * M + j.val, by omega⟩).val ≤ 1 ∧
      (st'.mem ⟨3 * M + j.val, by omega⟩).val ≤ rawDen) ∧
    (∀ a : Fin M_mem, (a.val < 2 * M ∨ 4 * M ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hW)
  by_cases hM0 : M = 0
  · subst hM0
    simp [sramClipRawArrayProg, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
      execSRamInstr, execSRam_repeatN_zero, SRamState.setReg]
  · have hMmem_pos : 0 < M_mem := by omega
    let rIdx  : Fin 18 := ⟨0, by decide⟩
    let rOne  : Fin 18 := ⟨1, by decide⟩
    let rAddr : Fin 18 := ⟨2, by decide⟩
    let rS    : Fin 18 := ⟨3, by decide⟩
    let rM    : Fin 18 := ⟨4, by decide⟩
    let rDen  : Fin 18 := ⟨5, by decide⟩
    let rCmp  : Fin 18 := ⟨6, by decide⟩
    let rZero : Fin 18 := ⟨7, by decide⟩
    let rDS   : Fin 18 := ⟨8, by decide⟩
    let rDM   : Fin 18 := ⟨9, by decide⟩
    let body : SRamProg 18 M_mem W := SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W 0)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rS rAddr),
      .instr (.loadConst rAddr (sramWrap W M)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rM rAddr),
      .instr (.cmpLt rCmp rDen rM),
      .ifNz rCmp (.instr (.mov rM rDen)) .nop,
      (if negFlag then sramSignedNeg rS rM rDS rDM rZero rOne
       else SRamProg.seqList [.instr (.mov rDM rM), .ifNz rM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W)))]),
      .instr (.loadConst rAddr (sramWrap W (2 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDS),
      .instr (.loadConst rAddr (sramWrap W (3 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDM),
      .instr (.addMod rIdx rIdx rOne)
    ]
    have hclamp_id : ∀ (sgn : ℕ) (mag : ℕ), sgn ≤ 1 →
        (if negFlag then -(if sgn = 0 then (min rawDen mag : ℤ) else -(min rawDen mag : ℤ))
         else (if sgn = 0 then (min rawDen mag : ℤ) else -(min rawDen mag : ℤ))) =
        clampInt rawDen (if negFlag then -(if sgn = 0 then (mag : ℤ) else -(mag : ℤ))
          else (if sgn = 0 then (mag : ℤ) else -(mag : ℤ))) := by
      intro sgn mag hsgn
      unfold clampInt
      cases negFlag <;> rcases (by omega : sgn = 0 ∨ sgn = 1) with rfl | rfl <;> simp
    have hloop : ∀ (k : ℕ) (hk : k ≤ M) (s : SRamState 18 M_mem W),
        (s.regs rIdx).val = M - k → (s.regs rOne).val = 1 → (s.regs rDen).val = rawDen →
        (∀ j : Fin M, j.val < M - k →
          sramSignedVal (s.mem ⟨2 * M + j.val, by omega⟩) (s.mem ⟨3 * M + j.val, by omega⟩) =
            clampInt rawDen (if negFlag then
              -sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)
            else sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)) ∧
          (s.mem ⟨2 * M + j.val, by omega⟩).val ≤ 1 ∧ (s.mem ⟨3 * M + j.val, by omega⟩).val ≤ rawDen) →
        (∀ a : Fin M_mem, (a.val < 2 * M ∨ 4 * M ≤ a.val) → s.mem a = st.mem a) →
        let s' := (execSRam (.repeatN k body) coins s).1
        (∀ j : Fin M,
          sramSignedVal (s'.mem ⟨2 * M + j.val, by omega⟩) (s'.mem ⟨3 * M + j.val, by omega⟩) =
            clampInt rawDen (if negFlag then
              -sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)
            else sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)) ∧
          (s'.mem ⟨2 * M + j.val, by omega⟩).val ≤ 1 ∧ (s'.mem ⟨3 * M + j.val, by omega⟩).val ≤ rawDen) ∧
        (∀ a : Fin M_mem, (a.val < 2 * M ∨ 4 * M ≤ a.val) → s'.mem a = st.mem a) ∧
        s'.coinIdx = s.coinIdx := by
      intro k
      induction k with
      | zero =>
          intro _ s _ _ _ hdone hout
          simp only [execSRam_repeatN_zero, Nat.sub_zero] at hdone ⊢
          exact ⟨fun j => hdone j j.isLt, hout, trivial⟩
      | succ k ih =>
          intro hk s hIdx hOne hDen hdone hout
          rw [execSRam_repeatN_succ]; dsimp only
          set idx : Fin M := ⟨M - (k + 1), by omega⟩
          -- Split body into: load+clamp (s1), signStep (s2), store+inc (s3)
          let pPre : SRamProg 18 M_mem W := SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W 0)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rS rAddr),
            .instr (.loadConst rAddr (sramWrap W M)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rM rAddr),
            .instr (.cmpLt rCmp rDen rM),
            .ifNz rCmp (.instr (.mov rM rDen)) .nop
          ]
          let pSign : SRamProg 18 M_mem W :=
            if negFlag then sramSignedNeg rS rM rDS rDM rZero rOne
            else SRamProg.seqList [.instr (.mov rDM rM), .ifNz rM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W)))]
          let pPost : SRamProg 18 M_mem W := SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W (2 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDS),
            .instr (.loadConst rAddr (sramWrap W (3 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDM),
            .instr (.addMod rIdx rIdx rOne)
          ]
          let s1 := sramFinalState pPre coins s
          let s2 := sramFinalState pSign coins s1
          let s3 := sramFinalState pPost coins s2
          have hbody_def : body = SRamProg.seqList (
              ([.instr (.loadConst rAddr (sramWrap W 0)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rS rAddr),
                .instr (.loadConst rAddr (sramWrap W M)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rM rAddr),
                .instr (.cmpLt rCmp rDen rM), .ifNz rCmp (.instr (.mov rM rDen)) .nop] ++
               [pSign]) ++
              [.instr (.loadConst rAddr (sramWrap W (2 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDS),
               .instr (.loadConst rAddr (sramWrap W (3 * M))), .instr (.addMod rAddr rAddr rIdx), .instr (.storeMem rAddr rDM),
               .instr (.addMod rIdx rIdx rOne)]) := rfl
          have hbody_eq : (execSRam body coins s).1 = s3 := by
            change sramFinalState body coins s = s3
            rw [hbody_def, sramFinalState_seqList_append, sramFinalState_seqList_append,
              sramFinalState_seqList_cons]
            rfl
          have hrawS_eq : s.mem ⟨idx.val, by omega⟩ = st.mem ⟨idx.val, by omega⟩ := hout _ (Or.inl (by dsimp [idx]; omega))
          have hrawM_eq : s.mem ⟨M + idx.val, by omega⟩ = st.mem ⟨M + idx.val, by omega⟩ := hout _ (Or.inl (by dsimp [idx]; omega))
          have hs1 : s1.regs rS = st.mem ⟨idx.val, by omega⟩ ∧
              (s1.regs rM).val = min rawDen (st.mem ⟨M + idx.val, by omega⟩).val ∧
              s1.regs rIdx = s.regs rIdx ∧ s1.regs rOne = s.regs rOne ∧ s1.regs rDen = s.regs rDen ∧
              s1.mem = s.mem ∧ s1.coinIdx = s.coinIdx := by
            have h0lt : idx.val < 2 ^ W := by dsimp [idx]; omega
            have hMlt : M < 2 ^ W := by omega
            have hMidx_lt : M + idx.val < 2 ^ W := by dsimp [idx]; omega
            have hidx_M : idx.val < M_mem := by dsimp [idx]; omega
            have hMidx_M : M + idx.val < M_mem := by dsimp [idx]; omega
            let pA : SRamProg 18 M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W 0)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rS rAddr)]
            let pB : SRamProg 18 M_mem W := SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W M)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rM rAddr)]
            let pC : SRamProg 18 M_mem W := SRamProg.seqList [
              .instr (.cmpLt rCmp rDen rM), .ifNz rCmp (.instr (.mov rM rDen)) .nop]
            have hpPre_def : pPre = SRamProg.seqList (
                ([.instr (.loadConst rAddr (sramWrap W 0)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rS rAddr)] ++
                 [.instr (.loadConst rAddr (sramWrap W M)), .instr (.addMod rAddr rAddr rIdx), .instr (.loadMem rM rAddr)]) ++
                [.instr (.cmpLt rCmp rDen rM), .ifNz rCmp (.instr (.mov rM rDen)) .nop]) := rfl
            let sa := sramFinalState pA coins s
            let sb := sramFinalState pB coins sa
            let sc := sramFinalState pC coins sb
            have hs1_eq : s1 = sc := by
              change sramFinalState pPre coins s = sc
              rw [hpPre_def, sramFinalState_seqList_append, sramFinalState_seqList_append]
            have hA := sramFinalState_loadArr hMmem_pos 0 rAddr rIdx rS (by decide) (by decide)
              coins s (Nat.two_pow_pos W) (by omega) (by omega)
            have hIdxA : sa.regs rIdx = s.regs rIdx := hA.2.1 rIdx (by decide) (by decide)
            have hB := sramFinalState_loadArr hMmem_pos M rAddr rIdx rM (by decide) (by decide)
              coins sa hMlt (by rw [hIdxA]; omega) (by rw [hIdxA]; omega)
            have hS_b : sb.regs rS = st.mem ⟨idx.val, hidx_M⟩ := by
              rw [hB.2.1 rS (by decide) (by decide), hA.1, ← hrawS_eq]
              congr 1; exact Fin.ext (by simp [idx, hIdx])
            have hM_b : sb.regs rM = st.mem ⟨M + idx.val, hMidx_M⟩ := by
              rw [hB.1, hA.2.2.1, ← hrawM_eq]
              congr 1; exact Fin.ext (by simp [hIdxA, idx, hIdx])
            have hDen_b : (sb.regs rDen).val = rawDen := by
              rw [hB.2.1 rDen (by decide) (by decide), hA.2.1 rDen (by decide) (by decide), hDen]
            have hpres_c : ∀ r : Fin 18, r ≠ rCmp → r ≠ rM → sc.regs r = sb.regs r := fun r h1 h2 =>
              sramFinalState_reg_of_preserves coins pC sb (by
                simp [pC, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg, h1, h2])
            have hM_c : (sc.regs rM).val = min rawDen (st.mem ⟨M + idx.val, hMidx_M⟩).val := by
              dsimp only [sc, pC, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
                execSRamInstr, SRamState.setReg, execSRam]
              simp only [Function.update_self, hDen_b, hM_b]
              by_cases hlt : rawDen < (st.mem ⟨M + idx.val, hMidx_M⟩).val
              · simp only [hlt, ↓reduceIte, sramWrap_val_of_lt h1lt, ite_eq_left (show (1 : ℕ) ≠ 0 by decide), Function.update_self,
                  Function.update_of_ne (show rDen ≠ rCmp by decide), hDen_b, Nat.min_eq_left hlt.le]
              · simp only [hlt, ↓reduceIte, sramWrap_val_of_lt (Nat.two_pow_pos W), ite_eq_right (show ¬ (0 : ℕ) ≠ 0 by simp), Function.update_of_ne (show rM ≠ rCmp by decide),
                  hM_b, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
            have hmem_c : sc.mem = s.mem := by
              have hcm : sc.mem = sb.mem := by
                dsimp only [sc, pC, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
                  execSRamInstr, SRamState.setReg, execSRam]; split_ifs <;> rfl
              exact hcm.trans (hB.2.2.1.trans hA.2.2.1)
            have hcoin_c : sc.coinIdx = s.coinIdx := by
              have hcc : sc.coinIdx = sb.coinIdx := by
                dsimp only [sc, pC, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
                  execSRamInstr, SRamState.setReg, execSRam]; split_ifs <;> rfl
              exact hcc.trans (hB.2.2.2.trans hA.2.2.2)
            rw [hs1_eq]
            exact ⟨(hpres_c rS (by decide) (by decide)).trans hS_b, hM_c,
              (hpres_c rIdx (by decide) (by decide)).trans ((hB.2.1 rIdx (by decide) (by decide)).trans hIdxA),
              (hpres_c rOne (by decide) (by decide)).trans ((hB.2.1 rOne (by decide) (by decide)).trans (hA.2.1 rOne (by decide) (by decide))),
              (hpres_c rDen (by decide) (by decide)).trans ((hB.2.1 rDen (by decide) (by decide)).trans (hA.2.1 rDen (by decide) (by decide))),
              hmem_c, hcoin_c⟩
          have hs2 : sramSignedVal (s2.regs rDS) (s2.regs rDM) =
                clampInt rawDen (if negFlag then
                  -sramSignedVal (st.mem ⟨idx.val, by omega⟩) (st.mem ⟨M + idx.val, by omega⟩)
                else sramSignedVal (st.mem ⟨idx.val, by omega⟩) (st.mem ⟨M + idx.val, by omega⟩)) ∧
              (s2.regs rDS).val ≤ 1 ∧ (s2.regs rDM).val ≤ rawDen ∧
              s2.regs rIdx = s.regs rIdx ∧ (s2.regs rOne).val = 1 ∧ s2.regs rDen = s.regs rDen ∧
              s2.mem = s.mem ∧ s2.coinIdx = s.coinIdx := by
            cases negFlag
            · have hS_le : (s1.regs rS).val ≤ 1 := by rw [hs1.1]; exact hRS idx
              have hM_le : (s1.regs rM).val ≤ rawDen := by rw [hs1.2.1]; exact Nat.min_le_left _ _
              have hs2_simp : s2 = sramFinalState (.ifNz rM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W))))
                  coins (sramFinalState (.instr (.mov rDM rM)) coins s1) := by
                change sramFinalState (SRamProg.seqList [.instr (.mov rDM rM),
                  .ifNz rM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W)))]) coins s1 = _
                rw [sramFinalState_seqList_cons]; rfl
              rw [hs2_simp]
              dsimp only [sramFinalState, execSRam, execSRam_instr, execSRamInstr, SRamState.setReg]
              simp only [Function.update_of_ne (show rM ≠ rDM by decide)]
              by_cases hm : (s1.regs rM).val ≠ 0
              · simp only [ite_eq_left hm, Function.update_self,
                  Function.update_of_ne (show rDM ≠ rDS by decide),
                  Function.update_of_ne (show rS ≠ rDM by decide),
                  Function.update_of_ne (show rIdx ≠ rDS by decide), Function.update_of_ne (show rIdx ≠ rDM by decide),
                  Function.update_of_ne (show rOne ≠ rDS by decide), Function.update_of_ne (show rOne ≠ rDM by decide),
                  Function.update_of_ne (show rDen ≠ rDS by decide), Function.update_of_ne (show rDen ≠ rDM by decide)]
                refine ⟨?_, hS_le, hM_le, hs1.2.2.1, by rw [hs1.2.2.2.1]; exact hOne, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩
                simp only [sramSignedVal, hs1.1, hs1.2.1]
                simpa [Nat.cast_min] using hclamp_id _ (st.mem ⟨M + idx.val, by omega⟩).val (hRS idx)
              · simp only [ite_eq_right hm, Function.update_self, sramZero_val,
                  Function.update_of_ne (show rDM ≠ rDS by decide),
                  Function.update_of_ne (show rIdx ≠ rDS by decide), Function.update_of_ne (show rIdx ≠ rDM by decide),
                  Function.update_of_ne (show rOne ≠ rDS by decide), Function.update_of_ne (show rOne ≠ rDM by decide),
                  Function.update_of_ne (show rDen ≠ rDS by decide), Function.update_of_ne (show rDen ≠ rDM by decide)]
                have hm0 : (s1.regs rM).val = 0 := not_not.mp hm
                refine ⟨?_, Nat.zero_le 1, hM_le, hs1.2.2.1, by rw [hs1.2.2.2.1]; exact hOne, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩
                have hmin0 : min rawDen (st.mem ⟨M + idx.val, by omega⟩).val = 0 := by rw [← hs1.2.1, hm0]
                have h0_eq := hclamp_id (st.mem ⟨idx.val, by omega⟩).val (st.mem ⟨M + idx.val, by omega⟩).val (hRS idx)
                simp [sramSignedVal, hm0, ← Nat.cast_min, hmin0] at h0_eq ⊢
                exact h0_eq
            · have hneg := sramSignedNeg_spec hW (rS := rS) (rM := rM) (rDS := rDS)
                (rDM := rDM) (rZero := rZero) (rOne := rOne) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                coins s1 (by rw [hs1.1]; exact hRS idx)
              have hpres : ∀ r : Fin 18, r ≠ rZero → r ≠ rOne → r ≠ rDS → r ≠ rDM → s2.regs r = s1.regs r := by
                intro r h1 h2 h3 h4
                exact sramFinalState_reg_of_preserves coins (sramSignedNeg rS rM rDS rDM rZero rOne) s1 (by
                  simp [sramSignedNeg, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg, h1, h2, h3, h4])
              have hOne2 : (s2.regs rOne).val = 1 := by
                have hneg_def : sramSignedNeg (M_mem := M_mem) rS rM rDS rDM rZero rOne = SRamProg.seqList (
                    [.instr (.loadConst rZero (sramZero W)), .instr (.loadConst rOne (sramWrap W 1))] ++
                    [.instr (.mov rDM rM),
                     .ifNz rM
                       (.instr (.bitXor rDS rS rOne))
                       (.instr (.mov rDS rZero))]) := rfl
                have hstep : s2 = sramFinalState (SRamProg.seqList [
                    .instr (.mov rDM rM),
                    .ifNz rM
                      (.instr (.bitXor rDS rS rOne))
                      (.instr (.mov rDS rZero))]) coins
                    (sramFinalState (SRamProg.seqList [
                      .instr (.loadConst rZero (sramZero W)),
                      .instr (.loadConst rOne (sramWrap W 1))]) coins s1) := by
                  change sramFinalState (sramSignedNeg rS rM rDS rDM rZero rOne) coins s1 = _
                  rw [hneg_def, sramFinalState_seqList_append]
                rw [hstep, sramFinalState_reg_of_preserves coins _ _ (by
                  simp [SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg,
                    show rOne ≠ rDM by decide, show rOne ≠ rDS by decide])]
                simp [sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
                  SRamState.setReg, Function.update_self, show 0 < W from hW]
              refine ⟨?_, hneg.2.1, by exact hneg.2.2.1.le.trans (hs1.2.1.le.trans (Nat.min_le_left _ _)),
                (hpres rIdx (by decide) (by decide) (by decide) (by decide)).trans hs1.2.2.1,
                hOne2,
                (hpres rDen (by decide) (by decide) (by decide) (by decide)).trans hs1.2.2.2.2.1,
                hneg.2.2.2.1.trans hs1.2.2.2.2.2.1, hneg.2.2.2.2.trans hs1.2.2.2.2.2.2⟩
              refine hneg.1.trans ?_
              simp only [sramSignedVal, hs1.1, hs1.2.1]
              simpa [Nat.cast_min] using hclamp_id _ (st.mem ⟨M + idx.val, by omega⟩).val (hRS idx)
          have h2M_lt : 2 * M < 2 ^ W := by omega
          have h3M_lt : 3 * M < 2 ^ W := by omega
          have h2Mi_lt : 2 * M + idx.val < 2 ^ W := by dsimp [idx]; omega
          have h3Mi_lt : 3 * M + idx.val < 2 ^ W := by dsimp [idx]; omega
          have h2Mi_M : 2 * M + idx.val < M_mem := by dsimp [idx]; omega
          have h3Mi_M : 3 * M + idx.val < M_mem := by dsimp [idx]; omega
          have hIdx3 : (s3.regs rIdx).val = M - k := by
            dsimp only [s3, pPost, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem]
            simp only [hMmem_pos, ↓reduceDIte, Function.update_self,
              Function.update_of_ne (show rIdx ≠ rAddr by decide),
              Function.update_of_ne (show rOne ≠ rAddr by decide),
              hs2.2.2.2.1, hs2.2.2.2.2.1, hIdx, sramWrap_val_of_lt (show M - (k + 1) + 1 < 2 ^ W by omega)]
            omega
          have hOne3 : (s3.regs rOne).val = 1 := by
            dsimp only [s3, pPost, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem]
            simp only [hMmem_pos, ↓reduceDIte, Function.update_of_ne (show rOne ≠ rIdx by decide),
              Function.update_of_ne (show rOne ≠ rAddr by decide), hs2.2.2.2.2.1]
          have hDen3 : (s3.regs rDen).val = rawDen := by
            dsimp only [s3, pPost, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem]
            simp only [hMmem_pos, ↓reduceDIte, Function.update_of_ne (show rDen ≠ rIdx by decide),
              Function.update_of_ne (show rDen ≠ rAddr by decide), hs2.2.2.2.2.2.1, hDen]
          have hmem3 : s3.mem = Function.update
              (Function.update s.mem ⟨2 * M + idx.val, h2Mi_M⟩ (s2.regs rDS))
              ⟨3 * M + idx.val, h3Mi_M⟩ (s2.regs rDM) := by
            dsimp only [s3, pPost, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem]
            simp only [hMmem_pos, ↓reduceDIte, Function.update_self,
              Function.update_of_ne (show rIdx ≠ rAddr by decide),
              Function.update_of_ne (show rDS ≠ rAddr by decide),
              Function.update_of_ne (show rDM ≠ rAddr by decide),
              hs2.2.2.2.1, hs2.2.2.2.2.2.2.1, (show (s.regs rIdx).val = idx.val from hIdx), sramWrap_val_of_lt h2M_lt, sramWrap_val_of_lt h3M_lt,
              sramWrap_val_of_lt h2Mi_lt, sramWrap_val_of_lt h3Mi_lt,
              Nat.mod_eq_of_lt h2Mi_M, Nat.mod_eq_of_lt h3Mi_M]

          have hcoin3 : s3.coinIdx = s.coinIdx := by
            simp [s3, pPost, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
              execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hMmem_pos, hs2.2.2.2.2.2.2.2]
          have hdone3 : ∀ j : Fin M, j.val < M - k →
              sramSignedVal (s3.mem ⟨2 * M + j.val, by omega⟩) (s3.mem ⟨3 * M + j.val, by omega⟩) =
                clampInt rawDen (if negFlag then
                  -sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)
                else sramSignedVal (st.mem ⟨j.val, by omega⟩) (st.mem ⟨M + j.val, by omega⟩)) ∧
              (s3.mem ⟨2 * M + j.val, by omega⟩).val ≤ 1 ∧ (s3.mem ⟨3 * M + j.val, by omega⟩).val ≤ rawDen := by
            intro j hj
            rw [hmem3]
            by_cases hjeq : j = idx
            · subst hjeq
              have hne1 : (⟨2 * M + idx.val, h2Mi_M⟩ : Fin M_mem) ≠ ⟨3 * M + idx.val, h3Mi_M⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp only [Function.update_self, Function.update_of_ne hne1]
              exact ⟨hs2.1, hs2.2.1, hs2.2.2.1⟩
            · have hne_val : j.val ≠ idx.val := fun h => hjeq (Fin.ext h)
              have hjlt : j.val < M - (k + 1) := by dsimp [idx] at hne_val; omega
              have hne22 : (⟨2 * M + j.val, by omega⟩ : Fin M_mem) ≠ ⟨2 * M + idx.val, h2Mi_M⟩ :=
                fun h => hne_val (by have := congrArg Fin.val h; dsimp at this; omega)
              have hne23 : (⟨2 * M + j.val, by omega⟩ : Fin M_mem) ≠ ⟨3 * M + idx.val, h3Mi_M⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne32 : (⟨3 * M + j.val, by omega⟩ : Fin M_mem) ≠ ⟨2 * M + idx.val, h2Mi_M⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne33 : (⟨3 * M + j.val, by omega⟩ : Fin M_mem) ≠ ⟨3 * M + idx.val, h3Mi_M⟩ :=
                fun h => hne_val (by have := congrArg Fin.val h; dsimp at this; omega)
              simp only [Function.update_of_ne hne23, Function.update_of_ne hne22,
                Function.update_of_ne hne33, Function.update_of_ne hne32]
              exact hdone j hjlt
          have hout3 : ∀ a : Fin M_mem, (a.val < 2 * M ∨ 4 * M ≤ a.val) → s3.mem a = st.mem a := by
            intro a ha
            rw [hmem3]
            have hne2 : a ≠ ⟨2 * M + idx.val, h2Mi_M⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [idx] at this; omega
            have hne3 : a ≠ ⟨3 * M + idx.val, h3Mi_M⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [idx] at this; omega
            simp only [Function.update_of_ne hne3, Function.update_of_ne hne2]
            exact hout a ha
          rw [hbody_eq]
          have hrec := ih (by omega) s3 hIdx3 hOne3 hDen3 hdone3 hout3
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.trans hcoin3⟩
    let s0 := sramFinalState (SRamProg.seqList [
      .instr (.loadConst rIdx (sramZero W)),
      .instr (.loadConst rOne (sramWrap W 1)),
      .instr (.loadConst rDen (sramWrap W rawDen))
    ]) coins st
    have hprog_def : sramClipRawArrayProg (M_mem := M_mem) (W := W) M rawDen negFlag =
        SRamProg.seqList (
          [.instr (.loadConst rIdx (sramZero W)), .instr (.loadConst rOne (sramWrap W 1)),
           .instr (.loadConst rDen (sramWrap W rawDen))] ++
          [.repeatN M body]) := rfl
    have hsplit : sramFinalState (sramClipRawArrayProg M rawDen negFlag) coins st =
        (execSRam (.repeatN M body) coins s0).1 := by
      rw [hprog_def, sramFinalState_seqList_append, sramFinalState_seqList_cons]
      rfl
    rw [hsplit]
    have hs0 : (s0.regs rIdx).val = 0 ∧ (s0.regs rOne).val = 1 ∧ (s0.regs rDen).val = rawDen ∧
        s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
      simp [s0, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_of_ne (show rIdx ≠ rOne by decide), Function.update_of_ne (show rIdx ≠ rDen by decide),
        Function.update_of_ne (show rOne ≠ rDen by decide), Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hDenLt]
    have hfin := hloop M le_rfl s0 (by rw [hs0.1, Nat.sub_self]) hs0.2.1 hs0.2.2.1
      (fun j hj => by omega) (fun a _ => by rw [hs0.2.2.2.1])
    exact ⟨hfin.1, hfin.2.1, hfin.2.2.trans hs0.2.2.2.2⟩

/-- Exact functional specification of `sramScaleTiedRowProg`: computes the exact cleared-denominator
    scaled tied row output into `(outSAddr, outMAddr)` and preserves all other memory cells! -/
theorem sramScaleTiedRowProg_spec {M_mem W : ℕ} (hW : 1 ≤ W)
    (M cSBase cMBase xSBase xMBase outSAddr outMAddr TNum fNum s_out denProd : ℕ)
    (hMem : cSBase + M ≤ M_mem ∧ cMBase + M ≤ M_mem ∧ xSBase + M ≤ M_mem ∧ xMBase + M ≤ M_mem ∧
      outSAddr < M_mem ∧ outMAddr < M_mem ∧ outSAddr ≠ outMAddr)
    (hMLt : M_mem < 2 ^ W) (hDenPos : 0 < denProd)
    (hTNum : TNum < 2 ^ W) (hfNum : fNum < 2 ^ W) (hDenLt : denProd < 2 ^ W)
    (coins : ℕ → Bool) (st : SRamState 18 M_mem W)
    (hCS : ∀ i : Fin M, (st.mem ⟨cSBase + i.val, by omega⟩).val ≤ 1)
    (hXS : ∀ i : Fin M, (st.mem ⟨xSBase + i.val, by omega⟩).val ≤ 1)
    (hFit : (∑ i : Fin M, (st.mem ⟨cMBase + i.val, by omega⟩).val *
        (st.mem ⟨xMBase + i.val, by omega⟩).val) * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) < 2 ^ W) :
    let st' := sramFinalState (sramScaleTiedRowProg M cSBase cMBase xSBase xMBase outSAddr outMAddr
      TNum fNum s_out denProd) coins st
    let S_dot : ℤ := ∑ i : Fin M,
      sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
      sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩)
    sramSignedVal (st'.mem ⟨outSAddr, hMem.2.2.2.2.1⟩) (st'.mem ⟨outMAddr, hMem.2.2.2.2.2.1⟩) =
      (S_dot * (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ) ∧
    (∀ a : Fin M_mem, a.val ≠ outSAddr → a.val ≠ outMAddr → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have hMpos : 0 < M_mem := by omega
  have hNodup : ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩,
      ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩] : List (Fin 18)).Nodup := by
    decide
  set sumMag := ∑ i : Fin M, (st.mem ⟨cMBase + i.val, by omega⟩).val * (st.mem ⟨xMBase + i.val, by omega⟩).val
  have hpow2s_pos : 1 ≤ 2 ^ (2 * s_out) := Nat.one_le_pow _ 2 (by norm_num)
  have hSumLt : sumMag < 2 ^ W := by
    have h1 : sumMag ≤ sumMag * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) := by
      have hm1 : 1 ≤ max 1 TNum := le_max_left 1 _
      have hm2 : 1 ≤ max 1 fNum := le_max_left 1 _
      calc sumMag = sumMag * 1 * 1 * 1 := by ring
        _ ≤ sumMag * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left sumMag hm1) hm2) hpow2s_pos
    exact lt_of_le_of_lt h1 hFit
  -- Step 1: `sramRatLinearComb`
  let rIdx  : Fin 18 := ⟨0, by decide⟩
  let rOne  : Fin 18 := ⟨1, by decide⟩
  let rAddr : Fin 18 := ⟨2, by decide⟩
  let rCS   : Fin 18 := ⟨3, by decide⟩
  let rCM   : Fin 18 := ⟨4, by decide⟩
  let rXS   : Fin 18 := ⟨5, by decide⟩
  let rXM   : Fin 18 := ⟨6, by decide⟩
  let rPS   : Fin 18 := ⟨7, by decide⟩
  let rPM   : Fin 18 := ⟨8, by decide⟩
  let rAccS : Fin 18 := ⟨9, by decide⟩
  let rAccM : Fin 18 := ⟨10, by decide⟩
  let rNS   : Fin 18 := ⟨11, by decide⟩
  let rNM   : Fin 18 := ⟨12, by decide⟩
  let rCmp  : Fin 18 := ⟨13, by decide⟩
  let rOpS  : Fin 18 := ⟨14, by decide⟩
  let rOpM  : Fin 18 := ⟨15, by decide⟩
  let rRem  : Fin 18 := ⟨16, by decide⟩
  let s1 := sramFinalState (sramRatLinearComb M cSBase cMBase xSBase xMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) coins st
  have hs1 := sramRatLinearComb_spec hW M cSBase cMBase xSBase xMBase
    ⟨hMem.1, hMem.2.1, hMem.2.2.1, hMem.2.2.2.1⟩ hMLt hNodup coins st hCS hXS hSumLt
  set S_dot : ℤ := ∑ i : Fin M,
    sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
    sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩)
  have hSdot_abs : |S_dot| ≤ (sumMag : ℤ) := by
    calc |S_dot| ≤ ∑ i : Fin M, |sramSignedVal (st.mem ⟨cSBase + i.val, by omega⟩) (st.mem ⟨cMBase + i.val, by omega⟩) *
            sramSignedVal (st.mem ⟨xSBase + i.val, by omega⟩) (st.mem ⟨xMBase + i.val, by omega⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (sumMag : ℤ) := by
          push_cast [sumMag]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]; unfold sramSignedVal; split_ifs <;> simp
  have hAccM1_le : (s1.regs rAccM).val ≤ sumMag := by
    have h1 : |sramSignedVal (s1.regs rAccS) (s1.regs rAccM)| = ((s1.regs rAccM).val : ℤ) := by
      unfold sramSignedVal; split_ifs <;> simp
    rw [hs1.1] at h1; omega
  -- Step 2: load TNum & multiply
  let s2 := sramFinalState (SRamProg.seqList [
    .instr (.loadConst rOpS (sramZero W)),
    .instr (.loadConst rOpM (sramWrap W TNum))
  ]) coins s1
  have hs2_val : s2.regs rAccS = s1.regs rAccS ∧ s2.regs rAccM = s1.regs rAccM ∧
      (s2.regs rOpS).val = 0 ∧ (s2.regs rOpM).val = TNum ∧ s2.mem = st.mem ∧ s2.coinIdx = st.coinIdx := by
    have h1m : s1.mem = st.mem := hs1.2.2.1
    have h1c : s1.coinIdx = st.coinIdx := hs1.2.2.2
    simp [s2, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
      SRamState.setReg, Function.update_of_ne (show rAccS ≠ rOpS by decide),
      Function.update_of_ne (show rAccS ≠ rOpM by decide),
      Function.update_of_ne (show rAccM ≠ rOpS by decide),
      Function.update_of_ne (show rAccM ≠ rOpM by decide),
      Function.update_of_ne (show rOpS ≠ rOpM by decide),
      Nat.mod_eq_of_lt hTNum, h1m, h1c]
  have hmul1_lt : (s2.regs rAccM).val * (s2.regs rOpM).val < 2 ^ W := by
    rw [hs2_val.2.1, hs2_val.2.2.2.1]
    have h1 : (s1.regs rAccM).val * TNum ≤ sumMag * max 1 TNum :=
      Nat.mul_le_mul hAccM1_le (le_max_right 1 TNum)
    have h2 : sumMag * max 1 TNum ≤ sumMag * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) := by
      calc sumMag * max 1 TNum = sumMag * max 1 TNum * 1 * 1 := by ring
        _ ≤ sumMag * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left 1 fNum)) hpow2s_pos
    exact lt_of_le_of_lt (h1.trans h2) hFit
  let s3 := sramFinalState (sramSignedMul rAccS rAccM rOpS rOpM rNS rNM) coins s2
  have hs3 := sramSignedMul_spec hW
    (show rNS ≠ rNM by decide) (show rNM ≠ rAccS by decide) (show rNM ≠ rOpS by decide) coins s2
    (by rw [hs2_val.1]; exact hs1.2.1) (by rw [hs2_val.2.2.1]; omega) hmul1_lt
  have hOpS3 : (s3.regs rOpS).val = 0 := by
    rw [sramFinalState_reg_of_preserves coins (sramSignedMul rAccS rAccM rOpS rOpM rNS rNM) s2 (by
      simp [sramSignedMul, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg,
        show rOpS ≠ rNS by decide, show rOpS ≠ rNM by decide])]
    exact hs2_val.2.2.1
  have hs3_val : sramSignedVal (s3.regs rNS) (s3.regs rNM) = S_dot * (TNum : ℤ) := by
    rw [hs3.1, hs2_val.1, hs2_val.2.1, hs1.1]
    simp [sramSignedVal, hs2_val.2.2.1, hs2_val.2.2.2.1]
  have hNM3_le : (s3.regs rNM).val ≤ sumMag * max 1 TNum := by
    have h1 : |sramSignedVal (s3.regs rNS) (s3.regs rNM)| = ((s3.regs rNM).val : ℤ) := by
      unfold sramSignedVal; split_ifs <;> simp
    rw [hs3_val, abs_mul, Int.abs_natCast] at h1
    have h2 : |S_dot| * (TNum : ℤ) ≤ (sumMag : ℤ) * ((max 1 TNum : ℕ) : ℤ) :=
      mul_le_mul hSdot_abs (by exact_mod_cast le_max_right 1 TNum) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  -- Step 3: load fNum & multiply
  let s4 := sramFinalState (.instr (.loadConst rOpM (sramWrap W fNum))) coins s3
  have hs4_val : s4.regs rNS = s3.regs rNS ∧ s4.regs rNM = s3.regs rNM ∧
      (s4.regs rOpS).val = 0 ∧ (s4.regs rOpM).val = fNum ∧ s4.mem = st.mem ∧ s4.coinIdx = st.coinIdx := by
    have h3m : s3.mem = st.mem := hs3.2.2.1.trans hs2_val.2.2.2.2.1
    have h3c : s3.coinIdx = st.coinIdx := hs3.2.2.2.trans hs2_val.2.2.2.2.2
    simp [s4, sramFinalState, execSRam_instr, execSRamInstr, SRamState.setReg,
      Function.update_of_ne (show rNS ≠ rOpM by decide),
      Function.update_of_ne (show rNM ≠ rOpM by decide),
      Function.update_of_ne (show rOpS ≠ rOpM by decide),
      hOpS3, Nat.mod_eq_of_lt hfNum, h3m, h3c]
  have hmul2_lt : (s4.regs rNM).val * (s4.regs rOpM).val < 2 ^ W := by
    rw [hs4_val.2.1, hs4_val.2.2.2.1]
    have h1 : (s3.regs rNM).val * fNum ≤ sumMag * max 1 TNum * max 1 fNum :=
      Nat.mul_le_mul hNM3_le (le_max_right 1 fNum)
    have h2 : sumMag * max 1 TNum * max 1 fNum ≤ sumMag * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) :=
      Nat.le_mul_of_pos_right _ hpow2s_pos
    exact lt_of_le_of_lt (h1.trans h2) hFit
  let s5 := sramFinalState (sramSignedMul rNS rNM rOpS rOpM rAccS rAccM) coins s4
  have hs5 := sramSignedMul_spec hW
    (show rAccS ≠ rAccM by decide) (show rAccM ≠ rNS by decide) (show rAccM ≠ rOpS by decide) coins s4
    (by rw [hs4_val.1]; exact hs3.2.1) (by rw [hs4_val.2.2.1]; omega) hmul2_lt
  have hOpS5 : (s5.regs rOpS).val = 0 := by
    rw [sramFinalState_reg_of_preserves coins (sramSignedMul rNS rNM rOpS rOpM rAccS rAccM) s4 (by
      simp [sramSignedMul, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg,
        show rOpS ≠ rAccS by decide, show rOpS ≠ rAccM by decide])]
    exact hs4_val.2.2.1
  have hs5_val : sramSignedVal (s5.regs rAccS) (s5.regs rAccM) = S_dot * (TNum : ℤ) * (fNum : ℤ) := by
    rw [hs5.1, hs4_val.1, hs4_val.2.1, hs3_val]
    simp [sramSignedVal, hs4_val.2.2.1, hs4_val.2.2.2.1]
  have hAccM5_le : (s5.regs rAccM).val ≤ sumMag * max 1 TNum * max 1 fNum := by
    have h1 : |sramSignedVal (s5.regs rAccS) (s5.regs rAccM)| = ((s5.regs rAccM).val : ℤ) := by
      unfold sramSignedVal; split_ifs <;> simp
    rw [hs5_val, abs_mul, abs_mul, Int.abs_natCast, Int.abs_natCast] at h1
    have h2 : |S_dot| * (TNum : ℤ) * (fNum : ℤ) ≤
        ((sumMag * max 1 TNum * max 1 fNum : ℕ) : ℤ) := by
      push_cast
      exact mul_le_mul
        (mul_le_mul hSdot_abs (by exact_mod_cast le_max_right 1 TNum) (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (by exact_mod_cast le_max_right 1 fNum) (Int.natCast_nonneg _) (by positivity)
    exact_mod_cast (h1.symm.trans_le h2)
  -- Step 4: shift left by `2 * s_out`
  let s6 := sramFinalState (sramSignedShiftL (2 * s_out) rAccS rAccM rNS rNM) coins s5
  have hs6 := sramSignedShiftL_spec (2 * s_out)
    (show rNM ≠ rAccS by decide) (show rNS ≠ rNM by decide) coins s5 hs5.2.1
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hAccM5_le) hFit)
  have hOpS6 : (s6.regs rOpS).val = 0 := by
    rw [sramFinalState_reg_of_preserves coins (sramSignedShiftL (2 * s_out) rAccS rAccM rNS rNM) s5 (by
      simp [sramSignedShiftL, SRamProg.seqList, sramProgPreservesReg, sramInstrPreservesReg,
        show rOpS ≠ rNS by decide, show rOpS ≠ rNM by decide])]
    exact hOpS5
  -- Step 5: load `denProd` & `sramSignedDiv`
  let s7 := sramFinalState (.instr (.loadConst rOpM (sramWrap W denProd))) coins s6
  have hs7_val : s7.regs rNS = s6.regs rNS ∧ s7.regs rNM = s6.regs rNM ∧
      (s7.regs rOpS).val = 0 ∧ (s7.regs rOpM).val = denProd ∧ s7.mem = st.mem ∧ s7.coinIdx = st.coinIdx := by
    have h6m : s6.mem = st.mem := hs6.2.2.1.trans (hs5.2.2.1.trans hs4_val.2.2.2.2.1)
    have h6c : s6.coinIdx = st.coinIdx := hs6.2.2.2.trans (hs5.2.2.2.trans hs4_val.2.2.2.2.2)
    simp [s7, sramFinalState, execSRam_instr, execSRamInstr, SRamState.setReg,
      Function.update_of_ne (show rNS ≠ rOpM by decide),
      Function.update_of_ne (show rNM ≠ rOpM by decide),
      Function.update_of_ne (show rOpS ≠ rOpM by decide),
      hOpS6, Nat.mod_eq_of_lt hDenLt, h6m, h6c]
  let s8 := sramFinalState (sramSignedDiv rNS rNM rOpS rOpM rAccS rAccM rRem rOne) coins s7
  have hs8 := sramSignedDiv_spec hW
    (show rOne ≠ rNS by decide) (show rOne ≠ rNM by decide) (show rOne ≠ rOpS by decide)
    (show rOne ≠ rOpM by decide) (show rOne ≠ rAccM by decide) (show rOne ≠ rRem by decide)
    (show rAccM ≠ rNS by decide) (show rAccM ≠ rOpS by decide) (show rAccM ≠ rRem by decide)
    (show rAccS ≠ rAccM by decide) (show rRem ≠ rNS by decide) (show rRem ≠ rOpS by decide)
    coins s7 (by rw [hs7_val.1]; exact hs6.2.1) (by rw [hs7_val.2.2.1]; omega)
  have hs8_val : sramSignedVal (s8.regs rAccS) (s8.regs rAccM) =
      (S_dot * (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ) := by
    rw [hs8.1, hs7_val.1, hs7_val.2.1, hs6.1, hs5_val]
    have hden_eq : sramSignedVal (s7.regs rOpS) (s7.regs rOpM) = (denProd : ℤ) := by
      simp [sramSignedVal, hs7_val.2.2.1, hs7_val.2.2.2.1]
    have hden_ne : (denProd : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hDenPos.ne'
    simp only [hden_eq, hden_ne, ↓reduceIte]
  -- Step 6: store `(rAccS, rAccM)` at `(outSAddr, outMAddr)`
  let pStore : SRamProg 18 M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W outSAddr)), .instr (.storeMem rAddr rAccS),
    .instr (.loadConst rAddr (sramWrap W outMAddr)), .instr (.storeMem rAddr rAccM)
  ]
  have hprog_def : sramScaleTiedRowProg (M_mem := M_mem) (W := W) M cSBase cMBase xSBase xMBase outSAddr outMAddr
      TNum fNum s_out denProd = SRamProg.seqList (
      (([sramRatLinearComb M cSBase cMBase xSBase xMBase
          rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp] ++
        [.instr (.loadConst rOpS (sramZero W)), .instr (.loadConst rOpM (sramWrap W TNum))]) ++
       [sramSignedMul rAccS rAccM rOpS rOpM rNS rNM,
        .instr (.loadConst rOpM (sramWrap W fNum)),
        sramSignedMul rNS rNM rOpS rOpM rAccS rAccM,
        sramSignedShiftL (2 * s_out) rAccS rAccM rNS rNM,
        .instr (.loadConst rOpM (sramWrap W denProd)),
        sramSignedDiv rNS rNM rOpS rOpM rAccS rAccM rRem rOne]) ++
      [.instr (.loadConst rAddr (sramWrap W outSAddr)), .instr (.storeMem rAddr rAccS),
       .instr (.loadConst rAddr (sramWrap W outMAddr)), .instr (.storeMem rAddr rAccM)]) := rfl
  have hfinal_eq : sramFinalState (sramScaleTiedRowProg M cSBase cMBase xSBase xMBase outSAddr outMAddr
      TNum fNum s_out denProd) coins st = sramFinalState pStore coins s8 := by
    rw [hprog_def, sramFinalState_seqList_append, sramFinalState_seqList_append, sramFinalState_seqList_append,
      sramFinalState_seqList_cons, sramFinalState_seqList_cons, sramFinalState_seqList_cons,
      sramFinalState_seqList_cons, sramFinalState_seqList_cons, sramFinalState_seqList_cons,
      sramFinalState_seqList_cons]
    rfl
  rw [hfinal_eq]
  have houtS_lt : outSAddr < 2 ^ W := by omega
  have houtM_lt : outMAddr < 2 ^ W := by omega
  have h8m : s8.mem = st.mem := hs8.2.2.1.trans hs7_val.2.2.2.2.1
  have h8c : s8.coinIdx = st.coinIdx := hs8.2.2.2.trans hs7_val.2.2.2.2.2
  have hmem_fin : (sramFinalState pStore coins s8).mem =
      Function.update (Function.update st.mem ⟨outSAddr, hMem.2.2.2.2.1⟩ (s8.regs rAccS))
        ⟨outMAddr, hMem.2.2.2.2.2.1⟩ (s8.regs rAccM) := by
    simp [pStore, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem,
      hMpos, Function.update_of_ne (show rAccS ≠ rAddr by decide),
      Function.update_of_ne (show rAccM ≠ rAddr by decide),
      h8m, Nat.mod_eq_of_lt houtS_lt, Nat.mod_eq_of_lt houtM_lt,
      Nat.mod_eq_of_lt hMem.2.2.2.2.1, Nat.mod_eq_of_lt hMem.2.2.2.2.2.1]
  have hcoin_fin : (sramFinalState pStore coins s8).coinIdx = st.coinIdx := by
    simp [pStore, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hMpos, h8c]
  refine ⟨?_, ?_, hcoin_fin⟩
  · rw [hmem_fin]
    have hne_out : (⟨outSAddr, hMem.2.2.2.2.1⟩ : Fin M_mem) ≠ ⟨outMAddr, hMem.2.2.2.2.2.1⟩ :=
      fun h => hMem.2.2.2.2.2.2 (congrArg Fin.val h)
    simp only [Function.update_self, Function.update_of_ne hne_out]
    exact hs8_val
  · intro a ha1 ha2
    rw [hmem_fin]
    have hne1 : a ≠ ⟨outSAddr, hMem.2.2.2.2.1⟩ := fun h => ha1 (congrArg Fin.val h)
    have hne2 : a ≠ ⟨outMAddr, hMem.2.2.2.2.2.1⟩ := fun h => ha2 (congrArg Fin.val h)
    simp only [Function.update_of_ne hne2, Function.update_of_ne hne1]

set_option maxHeartbeats 2000000 in
/-- Exact functional & error theorem for the COMPLETE `B_tied`-row zero-HOAS `SRamProg`
    post-processor `sramClipScaleTiedAllProg` (ZERO `encodeRawForClip` exact real `Int.floor`!). -/
theorem sramClipScaleTiedAllProg_spec {M B_tied W rawDen p_beta TNum TDen fNum fDen s_out : ℕ}
    (hW : 1 ≤ W) (hDenPos : 0 < rawDen) (hTDen : 0 < TDen) (hfDen : 0 < fDen)
    (negFlag : Bool) (rawNum : Fin M → ℤ) (betaNum : Fin B_tied → Fin M → ℤ)
    (hMLt : tiedPostMemSize M B_tied < 2 ^ W) (hRawDenLt : rawDen < 2 ^ W)
    (hRawLt : ∀ j, (rawNum j).natAbs < 2 ^ W)
    (hBetaLt : ∀ b j, (betaNum b j).natAbs < 2 ^ W)
    (hTNum : TNum < 2 ^ W) (hfNum : fNum < 2 ^ W)
    (hDenProdLt : 2 ^ p_beta * TDen * fDen * rawDen < 2 ^ W)
    (hFit : ∀ b : Fin B_tied,
      (∑ j : Fin M, (betaNum b j).natAbs * rawDen) * max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) < 2 ^ W) :
    let denProd := 2 ^ p_beta * TDen * fDen * rawDen
    let prog := sramClipScaleTiedAllProg M B_tied W rawDen negFlag TNum fNum s_out denProd
    sramMaxCoins prog = 0 ∧
    (∀ b : Fin B_tied,
      let outZ := sramClipScaleTiedOutInt M B_tied W rawDen negFlag TNum fNum s_out denProd rawNum betaNum b
      outZ = ((∑ j : Fin M, betaNum b j * clampInt rawDen (if negFlag then -rawNum j else rawNum j)) *
        (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ) ∧
      |(outZ : ℝ) / (2 : ℝ) ^ (2 * s_out) -
        ∑ j : Fin M, ((betaNum b j : ℝ) / (2 : ℝ) ^ p_beta) *
          (((TNum : ℝ) / (TDen : ℝ)) * ((fNum : ℝ) / (fDen : ℝ)) *
            max (-1 : ℝ) (min 1 ((if negFlag then -(rawNum j : ℝ) else (rawNum j : ℝ)) / (rawDen : ℝ))))| ≤
        1 / (2 : ℝ) ^ (2 * s_out)) := by
  intro denProd prog
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hW)
  have hden_pos : 0 < denProd :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos p_beta) hTDen) hfDen) hDenPos
  -- Prove `sramMaxCoins = 0`
  have hcoins : sramMaxCoins prog = 0 := by
    have hclip0 : sramMaxCoins (sramClipRawArrayProg (M_mem := tiedPostMemSize M B_tied) (W := W) M rawDen negFlag) = 0 := by
      unfold sramClipRawArrayProg
      cases negFlag <;> simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramSignedNeg_maxCoins]
    have hrow0 : ∀ b : Fin B_tied,
        sramMaxCoins (sramScaleTiedRowProg (M_mem := tiedPostMemSize M B_tied) (W := W) M
          (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M) (2 * M) (3 * M)
          (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
          TNum fNum s_out denProd) = 0 := fun _ => by
      simp [sramScaleTiedRowProg, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
        sramRatLinearComb_maxCoins, sramSignedMul_maxCoins, sramSignedShiftL_maxCoins, sramSignedDiv_maxCoins]
    unfold prog sramClipScaleTiedAllProg
    simp only [sramMaxCoins, hclip0, zero_add]
    rw [SRamProg.seqList_maxCoins]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
      exact hrow0 b
  refine ⟨hcoins, ?_⟩
  -- Initial state memory checks
  let st0 := tiedPostInitState M B_tied W rawNum betaNum
  have hinit_raw : ∀ j : Fin M,
      sramSignedVal (st0.mem ⟨j.val, by unfold tiedPostMemSize; omega⟩)
        (st0.mem ⟨M + j.val, by unfold tiedPostMemSize; omega⟩) = rawNum j ∧
      (st0.mem ⟨j.val, by unfold tiedPostMemSize; omega⟩).val ≤ 1 := fun j => by
    have h1 : st0.mem ⟨j.val, by unfold tiedPostMemSize; omega⟩ = (intToSRamSigned W (rawNum j)).1 := by
      simp only [st0, tiedPostInitState, sramInitState, j.isLt, ↓reduceDIte]
    have h2 : st0.mem ⟨M + j.val, by unfold tiedPostMemSize; omega⟩ = (intToSRamSigned W (rawNum j)).2 := by
      have hnot : ¬ (M + j.val < M) := by omega
      have hlt2 : M + j.val < 2 * M := by omega
      simp only [st0, tiedPostInitState, sramInitState, hnot, hlt2, ↓reduceDIte]
      have hsub : M + j.val - M = j.val := by omega
      simp [hsub]
    rw [h1, h2]
    refine ⟨sramSignedVal_intToSRamSigned hW (hRawLt j), ?_⟩
    simp only [intToSRamSigned]; split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
  have hinit_beta : ∀ (b : Fin B_tied) (j : Fin M),
      sramSignedVal (st0.mem ⟨4 * M + 2 * b.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩)
        (st0.mem ⟨4 * M + (2 * b.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩) =
        betaNum b j ∧
      (st0.mem ⟨4 * M + 2 * b.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩).val ≤ 1 ∧
      (st0.mem ⟨4 * M + (2 * b.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩).val =
        (betaNum b j).natAbs := fun b j => by
    have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have h1 : st0.mem ⟨4 * M + 2 * b.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩ =
        (intToSRamSigned W (betaNum b j)).1 := by
      have hn1 : ¬ (4 * M + 2 * b.val * M + j.val < M) := by omega
      have hn2 : ¬ (4 * M + 2 * b.val * M + j.val < 2 * M) := by omega
      have hin : 4 * M ≤ 4 * M + 2 * b.val * M + j.val ∧ 4 * M + 2 * b.val * M + j.val < 4 * M + 2 * B_tied * M :=
        ⟨by omega, by nlinarith [b.isLt, j.isLt]⟩
      have hoff : 4 * M + 2 * b.val * M + j.val - 4 * M = j.val + 2 * M * b.val := by ring_nf; omega
      have hdiv : (4 * M + 2 * b.val * M + j.val - 4 * M) / (2 * M) = b.val := by
        rw [hoff, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * M), Nat.div_eq_of_lt (by omega : j.val < 2 * M), zero_add]
      have hmod : (4 * M + 2 * b.val * M + j.val - 4 * M) % (2 * M) = j.val := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j.val < 2 * M)]
      simp only [st0, tiedPostInitState, sramInitState, hn1, hn2, hin, and_self, hMpos, ↓reduceDIte, hdiv, hmod,
        b.isLt, j.isLt]
    have h2 : st0.mem ⟨4 * M + (2 * b.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b.isLt, j.isLt]⟩ =
        (intToSRamSigned W (betaNum b j)).2 := by
      have hn1 : ¬ (4 * M + (2 * b.val + 1) * M + j.val < M) := by nlinarith [b.isLt, j.isLt]
      have hn2 : ¬ (4 * M + (2 * b.val + 1) * M + j.val < 2 * M) := by nlinarith [b.isLt, j.isLt]
      have hin : 4 * M ≤ 4 * M + (2 * b.val + 1) * M + j.val ∧
          4 * M + (2 * b.val + 1) * M + j.val < 4 * M + 2 * B_tied * M :=
        ⟨by omega, by nlinarith [b.isLt, j.isLt]⟩
      have hoff : 4 * M + (2 * b.val + 1) * M + j.val - 4 * M = (M + j.val) + 2 * M * b.val := by ring_nf; omega
      have hdiv : (4 * M + (2 * b.val + 1) * M + j.val - 4 * M) / (2 * M) = b.val := by
        rw [hoff, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * M), Nat.div_eq_of_lt (by omega : M + j.val < 2 * M), zero_add]
      have hmod : (4 * M + (2 * b.val + 1) * M + j.val - 4 * M) % (2 * M) = M + j.val := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : M + j.val < 2 * M)]
      have hnm : ¬ (M + j.val < M) := by omega
      simp only [st0, tiedPostInitState, sramInitState, hn1, hn2, hin, and_self, hMpos, ↓reduceDIte, hdiv, hmod,
        b.isLt, hnm]
      have hsub : M + j.val - M = j.val := by omega
      simp [hsub]
    rw [h1, h2]
    refine ⟨sramSignedVal_intToSRamSigned hW (hBetaLt b j), ?_, ?_⟩
    · simp only [intToSRamSigned]; split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
    · simp only [intToSRamSigned, sramWrap_val_of_lt (hBetaLt b j)]
  -- Step 1: Run clip pass and abstract `st1` so `sramClipRawArrayProg` is never unfolded in `hseq_list`
  have hclip := sramClipRawArrayProg_spec hW M rawDen negFlag (by unfold tiedPostMemSize; omega)
    hMLt hRawDenLt (fun _ => false) st0 (fun j => (hinit_raw j).2)
  generalize hst1_eq : sramFinalState (sramClipRawArrayProg M rawDen negFlag) (fun _ => false) st0 = st1 at hclip
  have hclip_in : ∀ j : Fin M,
      sramSignedVal (st1.mem ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩)
        (st1.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩) =
        clampInt rawDen (if negFlag then
          -sramSignedVal (st0.mem ⟨j.val, by unfold tiedPostMemSize; omega⟩)
            (st0.mem ⟨M + j.val, by unfold tiedPostMemSize; omega⟩)
        else
          sramSignedVal (st0.mem ⟨j.val, by unfold tiedPostMemSize; omega⟩)
            (st0.mem ⟨M + j.val, by unfold tiedPostMemSize; omega⟩)) ∧
      (st1.mem ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩).val ≤ 1 ∧
      (st1.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩).val ≤ rawDen := hclip.1
  have hclip_out : ∀ a : Fin (tiedPostMemSize M B_tied), (a.val < 2 * M ∨ 4 * M ≤ a.val) → st1.mem a = st0.mem a :=
    hclip.2.1
  -- Step 2: Run row list via list induction preserving all already-written outputs + inputs
  let rowProg : Fin B_tied → SRamProg 18 (tiedPostMemSize M B_tied) W := fun b =>
    sramScaleTiedRowProg M
      (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M)
      (2 * M) (3 * M)
      (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
      TNum fNum s_out denProd
  have hseq_list : ∀ (l : List (Fin B_tied)) (hl : l.Nodup) (s : SRamState 18 (tiedPostMemSize M B_tied) W),
      (∀ a : Fin (tiedPostMemSize M B_tied), a.val < 4 * M + 2 * B_tied * M → s.mem a = st1.mem a) →
      let s' := sramFinalState (SRamProg.seqList (l.map rowProg)) (fun _ => false) s
      (∀ a : Fin (tiedPostMemSize M B_tied), a.val < 4 * M + 2 * B_tied * M → s'.mem a = st1.mem a) ∧
      (∀ b : Fin B_tied, b ∉ l →
        s'.mem ⟨4 * M + 2 * B_tied * M + b.val, by unfold tiedPostMemSize; omega⟩ =
          s.mem ⟨4 * M + 2 * B_tied * M + b.val, by unfold tiedPostMemSize; omega⟩ ∧
        s'.mem ⟨4 * M + 2 * B_tied * M + B_tied + b.val, by unfold tiedPostMemSize; omega⟩ =
          s.mem ⟨4 * M + 2 * B_tied * M + B_tied + b.val, by unfold tiedPostMemSize; omega⟩) ∧
      (∀ b ∈ l,
        sramSignedVal (s'.mem ⟨4 * M + 2 * B_tied * M + b.val, by unfold tiedPostMemSize; omega⟩)
          (s'.mem ⟨4 * M + 2 * B_tied * M + B_tied + b.val, by unfold tiedPostMemSize; omega⟩) =
          ((∑ j : Fin M, betaNum b j * clampInt rawDen (if negFlag then -rawNum j else rawNum j)) *
            (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ)) := by
    intro l
    induction l with
    | nil =>
        intro _ s hpres
        exact ⟨hpres, fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd h (by simp)⟩
    | cons b₀ rest ih =>
        intro hl s hpres
        have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hl).2
        have hb0_not : b₀ ∉ rest := (List.nodup_cons.mp hl).1
        have hstep_eq : sramFinalState (SRamProg.seqList ((b₀ :: rest).map rowProg)) (fun _ => false) s =
            sramFinalState (SRamProg.seqList (rest.map rowProg)) (fun _ => false)
              (sramFinalState (rowProg b₀) (fun _ => false) s) := by
          rw [List.map_cons, sramFinalState_seqList_cons]
        rw [hstep_eq]
        have hpres_b : ∀ j : Fin M,
            s.mem ⟨4 * M + 2 * b₀.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ =
              st0.mem ⟨4 * M + 2 * b₀.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ ∧
            s.mem ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ =
              st0.mem ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ := fun j =>
          ⟨(hpres _ (by nlinarith [b₀.isLt, j.isLt])).trans (hclip_out ⟨4 * M + 2 * b₀.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ (Or.inr (by dsimp only; omega))),
           (hpres _ (by nlinarith [b₀.isLt, j.isLt])).trans (hclip_out ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩ (Or.inr (by dsimp only; omega)))⟩
        have hpres_x : ∀ j : Fin M,
            s.mem ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩ =
              st1.mem ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩ ∧
            s.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩ =
              st1.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩ := fun j =>
          ⟨hpres ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩ (by dsimp only; omega), hpres ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩ (by dsimp only; omega)⟩
        have hfit_s : (∑ j : Fin M,
              (s.mem ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩).val *
              (s.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩).val) *
              max 1 TNum * max 1 fNum * 2 ^ (2 * s_out) < 2 ^ W := by
          have hle : ∑ j : Fin M,
              (s.mem ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩).val *
              (s.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩).val ≤
              ∑ j : Fin M, (betaNum b₀ j).natAbs * rawDen := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [(hpres_b j).2, (hinit_beta b₀ j).2.2, (hpres_x j).2]
            exact Nat.mul_le_mul_left _ (hclip_in j).2.2
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle))) (hFit b₀)
        have hrow := sramScaleTiedRowProg_spec hW M
          (4 * M + 2 * b₀.val * M) (4 * M + (2 * b₀.val + 1) * M) (2 * M) (3 * M)
          (4 * M + 2 * B_tied * M + b₀.val) (4 * M + 2 * B_tied * M + B_tied + b₀.val)
          TNum fNum s_out denProd
          ⟨by unfold tiedPostMemSize; nlinarith [b₀.isLt], by unfold tiedPostMemSize; nlinarith [b₀.isLt],
           by unfold tiedPostMemSize; omega, by unfold tiedPostMemSize; omega,
           by unfold tiedPostMemSize; omega, by unfold tiedPostMemSize; omega,
           by have := b₀.isLt; omega⟩
          hMLt hden_pos hTNum hfNum hDenProdLt (fun _ => false) s
          (fun j => by rw [(hpres_b j).1]; exact (hinit_beta b₀ j).2.1)
          (fun j => by rw [(hpres_x j).1]; exact (hclip_in j).2.1)
          hfit_s
        change _ at hrow
        generalize hs1'_eq : sramFinalState (rowProg b₀) (fun _ => false) s = s1' at hrow ⊢
        have hrow_out : sramSignedVal
            (s1'.mem ⟨4 * M + 2 * B_tied * M + b₀.val, by unfold tiedPostMemSize; omega⟩)
            (s1'.mem ⟨4 * M + 2 * B_tied * M + B_tied + b₀.val, by unfold tiedPostMemSize; omega⟩) =
            ((∑ j : Fin M,
              sramSignedVal (s.mem ⟨4 * M + 2 * b₀.val * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩)
                (s.mem ⟨4 * M + (2 * b₀.val + 1) * M + j.val, by unfold tiedPostMemSize; nlinarith [b₀.isLt, j.isLt]⟩) *
              sramSignedVal (s.mem ⟨2 * M + j.val, by unfold tiedPostMemSize; omega⟩)
                (s.mem ⟨3 * M + j.val, by unfold tiedPostMemSize; omega⟩)) *
              (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ) := hrow.1
        have hrow_pres : ∀ a : Fin (tiedPostMemSize M B_tied),
            a.val ≠ 4 * M + 2 * B_tied * M + b₀.val →
            a.val ≠ 4 * M + 2 * B_tied * M + B_tied + b₀.val →
            s1'.mem a = s.mem a := hrow.2.1
        have hpres1' : ∀ a : Fin (tiedPostMemSize M B_tied), a.val < 4 * M + 2 * B_tied * M → s1'.mem a = st1.mem a :=
          fun a ha => (hrow_pres a (by omega) (by omega)).trans (hpres a ha)
        have hrec := ih hnodup_rest s1' hpres1'
        refine ⟨hrec.1, ?_, ?_⟩
        · intro b hb
          have hne : b ≠ b₀ := fun h => hb (h ▸ List.mem_cons_self ..)
          have hnot_r : b ∉ rest := fun h => hb (List.mem_cons_of_mem b₀ h)
          have hne_v : b.val ≠ b₀.val := fun h => hne (Fin.ext h)
          have h1 := hrec.2.1 b hnot_r
          refine ⟨h1.1.trans (hrow_pres ⟨4 * M + 2 * B_tied * M + b.val, by unfold tiedPostMemSize; omega⟩ (by dsimp only; omega) (by have := b.isLt; have := b₀.isLt; dsimp only; omega)),
                  h1.2.trans (hrow_pres ⟨4 * M + 2 * B_tied * M + B_tied + b.val, by unfold tiedPostMemSize; omega⟩ (by have := b.isLt; have := b₀.isLt; dsimp only; omega) (by dsimp only; omega))⟩
        · intro b hb
          rcases List.mem_cons.mp hb with hbeq | hbr
          · subst b
            have hstay := hrec.2.1 b₀ hb0_not
            rw [hstay.1, hstay.2, hrow_out]
            congr 4
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [(hpres_b j).1, (hpres_b j).2, (hinit_beta b₀ j).1, (hpres_x j).1, (hpres_x j).2,
              (hclip_in j).1, (hinit_raw j).1]
          · exact hrec.2.2 b hbr
  have hall := hseq_list (List.finRange B_tied) (List.nodup_finRange B_tied) st1 (fun _ _ => rfl)
  intro b
  have houtZ : sramClipScaleTiedOutInt M B_tied W rawDen negFlag TNum fNum s_out denProd rawNum betaNum b =
      ((∑ j : Fin M, betaNum b j * clampInt rawDen (if negFlag then -rawNum j else rawNum j)) *
        (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)) / (denProd : ℤ) := by
    dsimp only [sramClipScaleTiedOutInt, sramClipScaleTiedAllProg]
    rw [sramFinalState_seq, hst1_eq]
    exact hall.2.2 b (List.mem_finRange b)
  refine ⟨houtZ, ?_⟩
  rw [houtZ]
  set N_int : ℤ := (∑ j : Fin M, betaNum b j * clampInt rawDen (if negFlag then -rawNum j else rawNum j)) *
      (TNum : ℤ) * (fNum : ℤ) * ((2 ^ (2 * s_out) : ℕ) : ℤ)
  have hdenR : (0 : ℝ) < (denProd : ℝ) := Nat.cast_pos.mpr hden_pos
  have h2sR : (0 : ℝ) < (2 : ℝ) ^ (2 * s_out) := by positivity
  -- Exact identity: `(N_int : ℝ) / (denProd * 2^(2*s_out))` = exact clipped & scaled tied sum
  have hexact : (N_int : ℝ) / ((denProd : ℝ) * (2 : ℝ) ^ (2 * s_out)) =
      ∑ j : Fin M, ((betaNum b j : ℝ) / (2 : ℝ) ^ p_beta) *
        (((TNum : ℝ) / (TDen : ℝ)) * ((fNum : ℝ) / (fDen : ℝ)) *
          max (-1 : ℝ) (min 1 ((if negFlag then -(rawNum j : ℝ) else (rawNum j : ℝ)) / (rawDen : ℝ)))) := by
    have hclampR : ∀ j : Fin M,
        ((clampInt rawDen (if negFlag then -rawNum j else rawNum j) : ℤ) : ℝ) / (rawDen : ℝ) =
        max (-1 : ℝ) (min 1 ((if negFlag then -(rawNum j : ℝ) else (rawNum j : ℝ)) / (rawDen : ℝ))) := fun j => by
      have hrD : (0 : ℝ) < (rawDen : ℝ) := Nat.cast_pos.mpr hDenPos
      set v : ℤ := if negFlag then -rawNum j else rawNum j
      have hvR : (v : ℝ) = if negFlag then -(rawNum j : ℝ) else (rawNum j : ℝ) := by
        dsimp only [v]; cases negFlag <;> simp
      rw [← hvR]
      unfold clampInt
      rw [Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_natCast, 
        (show Monotone (fun x : ℝ => x / rawDen) from fun _ _ h => div_le_div_of_nonneg_right h hrD.le).map_max,
        (show Monotone (fun x : ℝ => x / rawDen) from fun _ _ h => div_le_div_of_nonneg_right h hrD.le).map_min, neg_div, div_self hrD.ne']
    have hden_cast : (denProd : ℝ) = (2 : ℝ) ^ p_beta * (TDen : ℝ) * (fDen : ℝ) * (rawDen : ℝ) := by
      dsimp only [denProd]; push_cast; ring
    have h2p_ne : (2 : ℝ) ^ p_beta ≠ 0 := by positivity
    have hTD_ne : (TDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTDen.ne'
    have hfD_ne : (fDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfDen.ne'
    have hrD_ne : (rawDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDenPos.ne'
    dsimp only [N_int]; push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hclampR j, hden_cast]
    field_simp [h2p_ne, hTD_ne, hfD_ne, hrD_ne, h2sR.ne']
  rw [← hexact]
  have hdm := Int.emod_add_mul_ediv N_int (denProd : ℤ)
  have hr0 : 0 ≤ N_int % (denProd : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hden_pos.ne')
  have hrlt : N_int % (denProd : ℤ) < (denProd : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hden_pos)
  have hdmR : (denProd : ℝ) * ((N_int / (denProd : ℤ) : ℤ) : ℝ) + ((N_int % (denProd : ℤ) : ℤ) : ℝ) = (N_int : ℝ) := by
    have h1 : ((N_int % (denProd : ℤ) + (denProd : ℤ) * (N_int / (denProd : ℤ)) : ℤ) : ℝ) = (N_int : ℝ) := by
      exact_mod_cast hdm
    push_cast at h1; linarith
  have hsub : ((N_int / (denProd : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * s_out) -
      (N_int : ℝ) / ((denProd : ℝ) * (2 : ℝ) ^ (2 * s_out)) =
      -(((N_int % (denProd : ℤ) : ℤ) : ℝ) / ((denProd : ℝ) * (2 : ℝ) ^ (2 * s_out))) := by
    field_simp [hdenR.ne', h2sR.ne']; linarith
  rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hr0) (by positivity))]
  have hrem_le : ((N_int % (denProd : ℤ) : ℤ) : ℝ) ≤ (denProd : ℝ) := by exact_mod_cast hrlt.le
  calc _ ≤ (denProd : ℝ) / ((denProd : ℝ) * (2 : ℝ) ^ (2 * s_out)) :=
        div_le_div_of_nonneg_right hrem_le (by positivity)
    _ = 1 / (2 : ℝ) ^ (2 * s_out) := by field_simp [hdenR.ne']

/-- Polynomial `sramWorstBitOps` bound for `sramClipScaleTiedAllProg`. -/
theorem sramClipScaleTiedAllProg_worstBitOps_le (M B_tied W rawDen : ℕ) (negFlag : Bool)
    (TNum fNum s_out denProd : ℕ) :
    sramWorstBitOps (sramClipScaleTiedAllProg M B_tied W rawDen negFlag TNum fNum s_out denProd) ≤
      (B_tied + 1) * (M + 1) *
        (64 * (sramWordWidth W) ^ 2 + 200 * sramWordWidth W +
          6 * sramMemOpCost (tiedPostMemSize M B_tied) W) := by
  set M_mem := tiedPostMemSize M B_tied
  set Ww := sramWordWidth W
  set Mc := sramMemOpCost M_mem W
  have hclip_le : sramWorstBitOps (sramClipRawArrayProg (M_mem := M_mem) (W := W) M rawDen negFlag) ≤
      M * (64 * Ww + 4 * Mc) + 12 * Ww := by
    unfold sramClipRawArrayProg
    cases negFlag
    · simp only [Bool.false_eq_true, ↓reduceIte, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
        max_eq_left (Nat.zero_le _), max_self]
      have : Ww = sramWordWidth W := rfl
      have : Mc = sramMemOpCost M_mem W := rfl
      nlinarith
    · simp only [↓reduceIte, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
        max_eq_left (Nat.zero_le _)]
      have hneg := sramSignedNeg_worstBitOps (R := 18) (M_mem := M_mem) (W := W)
        ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩
      have : Ww = sramWordWidth W := rfl
      have : Mc = sramMemOpCost M_mem W := rfl
      nlinarith
  have hrow_le : ∀ b : Fin B_tied,
      sramWorstBitOps (sramScaleTiedRowProg (M_mem := M_mem) (W := W) M
        (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M) (2 * M) (3 * M)
        (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
        TNum fNum s_out denProd) ≤
      (M + 1) * (64 * Ww ^ 2 + 120 * Ww + 6 * Mc) := fun b => by
    unfold sramScaleTiedRowProg
    simp only [SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    have hlc := sramRatLinearComb_worstBitOps (R := 18) (M_mem := M_mem) (W := W) M
      (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M) (2 * M) (3 * M)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
      ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩
      ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩
    have hm1 := sramSignedMul_worstBitOps (R := 18) (M_mem := M_mem) (W := W)
      ⟨9, by decide⟩ ⟨10, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩
    have hm2 := sramSignedMul_worstBitOps (R := 18) (M_mem := M_mem) (W := W)
      ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
    have hsh := sramSignedShiftL_worstBitOps (R := 18) (M_mem := M_mem) (W := W) (2 * s_out)
      ⟨9, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩
    have hdv := sramSignedDiv_worstBitOps (R := 18) (M_mem := M_mem) (W := W)
      ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
      ⟨16, by decide⟩ ⟨1, by decide⟩
    have hWw : Ww = sramWordWidth W := rfl
    have hMc : Mc = sramMemOpCost M_mem W := rfl
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]
  unfold sramClipScaleTiedAllProg
  simp only [sramWorstBitOps, SRamProg.seqList_worstBitOps]
  have hsum_rows : (((List.finRange B_tied).map fun b =>
        sramScaleTiedRowProg (M_mem := M_mem) (W := W) M
          (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M) (2 * M) (3 * M)
          (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
          TNum fNum s_out denProd).map sramWorstBitOps).sum ≤
      B_tied * ((M + 1) * (64 * Ww ^ 2 + 120 * Ww + 6 * Mc)) := by
    rw [List.map_map]
    have hsum_le : ∀ {α : Type} (l : List α) (f : α → ℕ) (C : ℕ),
        (∀ x ∈ l, f x ≤ C) → (l.map f).sum ≤ l.length * C := by
      intro α l f C hf
      induction l with
      | nil => simp
      | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hf a (List.mem_cons_self ..)
          have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
          nlinarith
    have h1 := hsum_le (List.finRange B_tied)
      (sramWorstBitOps ∘ fun b => sramScaleTiedRowProg (M_mem := M_mem) (W := W) M
        (4 * M + 2 * b.val * M) (4 * M + (2 * b.val + 1) * M) (2 * M) (3 * M)
        (4 * M + 2 * B_tied * M + b.val) (4 * M + 2 * B_tied * M + B_tied + b.val)
        TNum fNum s_out denProd)
      ((M + 1) * (64 * Ww ^ 2 + 120 * Ww + 6 * Mc))
      (fun b _ => hrow_le b)
    simpa [List.length_finRange] using h1
  have hclip2 : M * (64 * Ww + 4 * Mc) + 12 * Ww ≤ (M + 1) * (64 * Ww ^ 2 + 200 * Ww + 6 * Mc) := by
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]
  have hrows2 : B_tied * ((M + 1) * (64 * Ww ^ 2 + 120 * Ww + 6 * Mc)) ≤
      B_tied * ((M + 1) * (64 * Ww ^ 2 + 200 * Ww + 6 * Mc)) := by
    exact Nat.mul_le_mul_left B_tied (Nat.mul_le_mul_left (M + 1) (by omega))
  have hexp : (B_tied + 1) * (M + 1) * (64 * Ww ^ 2 + 200 * Ww + 6 * Mc) =
      (M + 1) * (64 * Ww ^ 2 + 200 * Ww + 6 * Mc) +
      B_tied * ((M + 1) * (64 * Ww ^ 2 + 200 * Ww + 6 * Mc)) := by ring
  omega

/-- Exact error bound `1 / 2 ^ (2 * tiedPostOutPrec inp) ≤ inp.eps / 8` and width bound! -/
lemma tiedPostOutPrec_spec {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    1 / (2 : ℝ) ^ (2 * tiedPostOutPrec inp) ≤ inp.eps / 8 ∧
    tiedPostOutPrec inp ≤ w_in + 5 := by
  set s_out := tiedPostOutPrec inp
  have hen_eq : (wordToNat inp.eps_w.num : ℤ) = intWordToInt inp.eps_w.num :=
    wordToNat_eq_intWordToInt_of_nonneg inp.eps_w.num hV.eps_num_pos.le
  have hen_pos : 0 < wordToNat inp.eps_w.num := by have := hV.eps_num_pos; omega
  have hed_pos : 0 < wordToNat inp.eps_w.den := hV.eps_den_pos
  have hmax_den : max 1 (wordToNat inp.eps_w.num) = wordToNat inp.eps_w.num := max_eq_right hen_pos
  set num := 8 * wordToNat inp.eps_w.den
  set den := wordToNat inp.eps_w.num
  have h2s_ge : (num + den - 1) / den ≤ 2 ^ s_out := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (max 2 ((num + max 1 den - 1) / max 1 den))
    change max 2 ((num + max 1 den - 1) / max 1 den) ≤ 2 ^ s_out at h1
    rw [hmax_den] at h1; exact (le_max_right 2 _).trans h1
  have hnum_le : (num : ℝ) ≤ (den : ℝ) * (2 : ℝ) ^ s_out := by
    have hnat : num ≤ den * ((num + den - 1) / den) := by
      have h1 := Nat.div_add_mod (num + den - 1) den
      have h2 := Nat.mod_lt (num + den - 1) hen_pos; omega
    exact_mod_cast hnat.trans (Nat.mul_le_mul_left den h2s_ge)
  have h8eps : 1 / (2 : ℝ) ^ s_out ≤ inp.eps / 8 := by
    have heps_eq : inp.eps = (den : ℝ) / (wordToNat inp.eps_w.den : ℝ) := by
      unfold GradApproxOracleInput.eps ratWordToReal; rw [← hen_eq]; push_cast; rfl
    rw [heps_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnumR : (num : ℝ) = 8 * (wordToNat inp.eps_w.den : ℝ) := by dsimp only [num]; push_cast; ring
    linarith
  have h2s_le : 1 / (2 : ℝ) ^ (2 * s_out) ≤ 1 / (2 : ℝ) ^ s_out :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨h2s_le.trans h8eps, ?_⟩
  have hdiv_le : (num + den - 1) / den ≤ num := by
    have h1 : num + den - 1 < (num + 1) * den := by
      have hm : num * 1 ≤ num * den := Nat.mul_le_mul_left num hen_pos
      have hm2 : (num + 1) * den = num * den + den := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hen_pos).mpr h1)
  have hed_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hnum_le_pow : num ≤ 2 ^ (w_in + 4) := by
    have h8 : 8 * 2 ^ (w_in + 1) = 2 ^ (w_in + 4) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    dsimp only [num]; omega
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  change max 2 ((num + max 1 den - 1) / max 1 den) ≤ 2 ^ (w_in + 5)
  rw [hmax_den]
  have h2le : 2 ≤ 2 ^ (w_in + 5) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ w_in + 5)
  exact max_le h2le (hdiv_le.trans (hnum_le_pow.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))))

/-! ### 2D. Exact Discrete-Integer Output Bridges (Stage 2 General & Stage 2 Pair) -/

private lemma intMedian_eq_realMedian {k_med : ℕ} (xs : Fin (2 * k_med + 1) → ℤ)
    {D : ℕ} (hD : 0 < D) :
    (intMedian xs : ℝ) / (D : ℝ) = realMedian (fun r => (xs r : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let f : ℤ → ℝ := fun z => (z : ℝ) / (D : ℝ)
  have hf_le : ∀ a b : ℤ, decide (f a ≤ f b) = decide (a ≤ b) := fun a b => by
    simp only [f, div_le_div_iff_of_pos_right hDR, Int.cast_le]
  have hmap_sort : ∀ l : List ℤ,
      (l.map f).mergeSort (fun x y => decide (x ≤ y)) =
        (l.mergeSort (fun a b => decide (a ≤ b))).map f := by
    intro l
    have hsort : List.Pairwise (fun x y => decide (x ≤ y) = true)
        ((l.mergeSort (fun a b => decide (a ≤ b))).map f) := by
      rw [List.pairwise_map]
      have h0 : List.Pairwise (fun a b => decide (a ≤ b) = true) (l.mergeSort (fun a b => decide (a ≤ b))) :=
        List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
          (trans := fun _ _ _ h1 h2 => by simp_all; omega)
          (total := fun a b => by simp; omega) l
      exact h0.imp fun {a b} hab => by rw [hf_le]; exact hab
    have hperm : ((l.map f).mergeSort (fun x y => decide (x ≤ y))).Perm
        ((l.mergeSort (fun a b => decide (a ≤ b))).map f) :=
      (List.mergeSort_perm (l.map f) _).trans ((List.mergeSort_perm l _).symm.map f)
    have hsortL : List.Pairwise (fun x y => decide (x ≤ y) = true)
        ((l.map f).mergeSort (fun x y => decide (x ≤ y))) :=
      List.pairwise_mergeSort (le := fun x y => decide (x ≤ y))
        (trans := fun _ _ _ h1 h2 => by simp_all; linarith)
        (total := fun a b => by simp; exact le_total a b) (l.map f)
    exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2; exact le_antisymm h1 h2) hsortL hsort
  have hlen : k_med < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
    rw [List.length_mergeSort, List.length_ofFn]; omega
  unfold intMedian realMedian
  have hof : List.ofFn (fun r => f (xs r)) = (List.ofFn xs).map f := (List.map_ofFn (f := xs) (g := f)).symm
  change f (((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).getD k_med 0) = _
  rw [hof, hmap_sort, List.getD_eq_getElem _ _ hlen,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen), List.getElem_map]

private lemma intMedian_mem {k_med : ℕ} (xs : Fin (2 * k_med + 1) → ℤ) :
    ∃ r : Fin (2 * k_med + 1), intMedian xs = xs r := by
  have hlen : k_med < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
    rw [List.length_mergeSort, List.length_ofFn]; omega
  unfold intMedian
  rw [List.getD_eq_getElem _ _ hlen]
  have hmem : ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b)))[k_med] ∈ List.ofFn xs :=
    (List.mergeSort_perm (List.ofFn xs) _).subset (List.getElem_mem hlen)
  rcases List.mem_ofFn.mp hmem with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

/-- **Exact Discrete General-Stage-2 Output Theorem (`peelingMedianInt_spec`):**
    `peelingMedianInt J k_med traj i : ℤ` is 100% discrete/computable, satisfies
    `|peelingMedianInt J k_med traj i| ≤ 2 ^ (2 * J)`, AND equals `costedMedianAmp`'s real output
    multiplied by `2 ^ (2 * J)` identically! -/
theorem peelingMedianInt_spec {M : ℕ} (J k_med : ℕ)
    (traj : Fin (2 * k_med + 1) → Fin J → PeelingSigns M) (i : Fin M) :
    (peelingMedianInt J k_med traj i : ℝ) / (2 : ℝ) ^ (2 * J) =
      realMedian (fun r => peelingMidAt J (traj r) i) ∧
    (peelingMedianInt J k_med traj i).natAbs ≤ 2 ^ (2 * J) := by
  have h1 := intMedian_eq_realMedian (fun r => peelingMidInt J (traj r) i) (Nat.two_pow_pos (2 * J))
  push_cast at h1
  have hfn : (fun r => (peelingMidInt J (traj r) i : ℝ) / (2 : ℝ) ^ (2 * J)) =
      (fun r => peelingMidAt J (traj r) i) := funext fun r => (peelingMidAt_eq_div_pow J (traj r) i).1.symm
  rw [hfn] at h1
  obtain ⟨r, hr⟩ := intMedian_mem (fun r => peelingMidInt J (traj r) i)
  refine ⟨h1, ?_⟩
  change (intMedian (fun r => peelingMidInt J (traj r) i)).natAbs ≤ 2 ^ (2 * J)
  rw [hr]
  have habs : |peelingMidInt J (traj r) i| ≤ (2 : ℤ) ^ (2 * J) := (peelingMidAt_eq_div_pow J (traj r) i).2
  have hcast : ((peelingMidInt J (traj r) i).natAbs : ℤ) ≤ ((2 ^ (2 * J) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact_mod_cast habs
  exact_mod_cast hcast

/-- Common denominator for the exact rational outputs of `compiledPauliMainCosted`:
    `K_dir` on the direct branch, `2 ^ prm.aExp` on the large branch, `1` on the trivial fallback. -/
def pauliExactOutDen {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) : ℕ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  if (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2 then
    max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
  else if 4 ≤ n ∧ 2 ≤ prm.hExp then
    2 ^ prm.aExp
  else 1

lemma pauliExactOutDen_pos {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < pauliExactOutDen hM P ε hε0 hε1 := by
  unfold pauliExactOutDen; dsimp only
  split_ifs
  · exact le_max_left 1 _
  · exact Nat.two_pow_pos _
  · omega

private lemma costedMap_transcriptOut_eq {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B) (τ : (CostedBatchProtocol.costedMap g b q P).Transcript) :
    CostedBatchProtocol.transcriptOut τ =
      g (CostedBatchProtocol.transcriptOut
        (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => .halt (g a) b q) τ).1) := by
  unfold CostedBatchProtocol.costedMap at τ ⊢
  rw [CostedBatchProtocol.costedBind_transcriptOut]
  cases (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => .halt (g a) b q) τ).2; rfl

private lemma costedSeq_transcriptOut_mem {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (Q : α → Prop) : ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B),
    (∀ r (t : (Ps r).Transcript), Q (CostedBatchProtocol.transcriptOut t)) →
    ∀ (τ : (CostedBatchProtocol.costedSeq N Ps).Transcript) (r : Fin N),
      Q (CostedBatchProtocol.transcriptOut τ r)
  | 0, _, _, _, r => Fin.elim0 r
  | N + 1, Ps, hQ, τ, r => by
      dsimp only [CostedBatchProtocol.costedSeq] at τ ⊢
      rw [CostedBatchProtocol.costedBind_transcriptOut, costedMap_transcriptOut_eq]
      exact Fin.lastCases (by simpa using hQ (Fin.last N) _)
        (fun i => by
          simpa using costedSeq_transcriptOut_mem Q N (fun j => Ps j.castSucc)
            (fun j t => hQ j.castSucc t) _ i) r

private lemma realMedian_mem_range {k_med : ℕ} (xs : Fin (2 * k_med + 1) → ℝ) :
    ∃ r : Fin (2 * k_med + 1), realMedian xs = xs r := by
  have hlen : k_med < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
    rw [List.length_mergeSort, List.length_ofFn]; omega
  unfold realMedian
  rw [List.getD_eq_getElem _ _ hlen]
  have hmem : ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b)))[k_med] ∈ List.ofFn xs :=
    (List.mergeSort_perm (List.ofFn xs) _).subset (List.getElem_mem hlen)
  rcases List.mem_ofFn.mp hmem with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

private lemma pauliDirect_exact_rat {K : ℕ} (x : Fin K → Qubit) :
    ∃ z : ℤ, z.natAbs ≤ K ∧
      (K : ℝ)⁻¹ * (∑ j, if x j = 0 then (1 : ℝ) else -1) = (z : ℝ) / (K : ℝ) := by
  let z : ℤ := ∑ j, if x j = 0 then (1 : ℤ) else -1
  have hz : |z| ≤ (K : ℤ) := by
    calc |z| ≤ ∑ j, |(if x j = 0 then (1 : ℤ) else -1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j : Fin K, (1 : ℤ) := Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = (K : ℤ) := by simp
  refine ⟨z, by exact_mod_cast (show (z.natAbs : ℤ) ≤ K by rw [Int.natCast_natAbs]; exact hz), ?_⟩
  rw [inv_mul_eq_div]
  congr 1
  simp [z, apply_ite Int.cast]

private lemma pauliVoted_exact_rat {n V D : ℕ} (P : PauliString n)
    (xs : Fin V → Fin n → Qubit × Qubit) (hV : 0 < V)
    {a : ℝ} (ha : 0 < a) (he : a = 1 / (D : ℝ)) (positive : Prop) [Decidable positive] :
    let p : ℝ := (V : ℝ)⁻¹ * ∑ j, bellPauliSign P (xs j) / 4
    ∃ z : ℤ, z.natAbs ≤ D ∧
      (if positive then (1 : ℝ) else -1) * (a * (⌊2 * Real.sqrt p / a⌋ : ℤ)) = (z : ℝ) / (D : ℝ) := by
  intro p
  have hp : p ≤ 1 / 4 := by
    dsimp only [p]
    rw [inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hV : (0 : ℝ) < V)]
    calc ∑ j, bellPauliSign P (xs j) / 4
        ≤ ∑ _j : Fin V, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          linarith [(bellPauliSign_bounds P (xs j)).2]
      _ = _ := by simp [mul_comm]
  have hs : Real.sqrt p ≤ 1 / 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith
  let m : ℤ := ⌊2 * Real.sqrt p / a⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hm' : m ≤ (D : ℤ) := by
    have h : (m : ℝ) ≤ (D : ℝ) := by
      apply (Int.floor_le _).trans
      rw [he, one_div, div_inv_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  refine ⟨if positive then m else -m, by split_ifs <;> omega, ?_⟩
  change (if positive then (1 : ℝ) else -1) * (a * (m : ℝ)) = _
  rw [he]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2000000 in
private lemma compiledPauliRunCosted_out_exact_rat (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (τ : (compiledPauliRunCosted sk hM P ε hε0 hε1).Transcript) (i : Fin M) :
    let D := pauliExactOutDen hM P ε hε0 hε1
    ∃ z : ℤ, z.natAbs ≤ D ∧
      CostedBatchProtocol.transcriptOut τ i = (z : ℝ) / (D : ℝ) := by
  intro D
  revert τ
  unfold compiledPauliRunCosted
  dsimp only [D, pauliExactOutDen]
  set prm := Classical.choice (exists_pairNoCapParams
    (show 2 ≤ max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card by omega)
    ((pauliCommMatrix P).rank / 2)
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  by_cases hsmall : ((max 2 ((Finset.image P Finset.univ).erase (pauliId n)).card : ℕ) : ℝ) ≤ prm.a⁻¹ ^ 2
  · rw [dite_eq_left hsmall, ite_eq_left hsmall]
    intro τ
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    have hKpos : 0 < K_dir := le_max_left 1 _
    rw [congrFun (costedMap_transcriptOut_eq _ _ _ _ τ) i]
    split
    · refine ⟨(K_dir : ℤ), by rw [Int.natAbs_natCast], ?_⟩
      have hKR : (K_dir : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
      change (1 : ℝ) = ((K_dir : ℤ) : ℝ) / (K_dir : ℝ)
      simp [div_self hKR]
    · exact pauliDirect_exact_rat _
  · rw [dite_eq_right hsmall, ite_eq_right hsmall]
    by_cases hcond : 4 ≤ n ∧ 2 ≤ prm.hExp
    · rw [dite_eq_left hcond, ite_eq_left hcond]
      intro τ
      set D₂ := 2 ^ prm.aExp
      have hDpos : 0 < D₂ := Nat.two_pow_pos _
      have ha_eq : prm.a = 1 / (D₂ : ℝ) := by
        dsimp only [D₂]; rw [prm.ha_eq, _root_.zpow_neg, zpow_natCast]; simp [one_div]
      have hV_pos : 0 < pauliV prm.a prm.J := le_max_left 1 _
      rw [congrFun (CostedBatchProtocol.costedBind_transcriptOut _ _ τ) i]
      set τc := (CostedBatchProtocol.costedBindTranscriptEquiv _ _ τ).2
      rw [congrFun (CostedBatchProtocol.addEntryCost_transcriptOut _ 0 _ τc) i]
      rw [congrFun (costedMap_transcriptOut_eq _ _ _ _ (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)) i]

      split
      · refine ⟨(D₂ : ℤ), by simp, ?_⟩
        have hDR : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        simp
      · split
        · exact ⟨0, Nat.zero_le _, by simp⟩
        · exact pauliVoted_exact_rat _ _ hV_pos prm.ha_pos ha_eq _
    · rw [dite_eq_right hcond, ite_eq_right hcond]
      intro τ
      cases τ
      exact ⟨0, Nat.zero_le _, by change (0 : ℝ) = (0 : ℤ) / ((1 : ℕ) : ℝ); simp⟩

/-- **Exact Rational-Output Theorem for `compiledPauliMainCosted`:**
    EVERY transcript `τ` of `compiledPauliMainCosted` produces exact rational coordinates
    `z / pauliExactOutDen` with `|z| ≤ pauliExactOutDen` (`ZERO` real truncation error!). -/
theorem compiledPauliMainCosted_out_exact_rat (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).Transcript) (i : Fin M) :
    let D := pauliExactOutDen hM P ε hε0 hε1
    ∃ z : ℤ, z.natAbs ≤ D ∧
      CostedBatchProtocol.transcriptOut τ i = (z : ℝ) / (D : ℝ) := by
  intro D
  revert τ
  unfold compiledPauliMainCosted
  intro τ
  rw [congrFun (costedMap_transcriptOut_eq _ _ _ _ τ) i]
  set xs := CostedBatchProtocol.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv _ _ τ).1
  obtain ⟨r, hr⟩ := realMedian_mem_range (fun r => xs r i)
  rw [hr]
  exact costedSeq_transcriptOut_mem (fun est => ∃ z : ℤ, z.natAbs ≤ D ∧ est i = (z : ℝ) / (D : ℝ))
    _ (fun _ => compiledPauliRunCosted sk hM P ε hε0 hε1)
    (fun _ t => compiledPauliRunCosted_out_exact_rat sk hM P ε hε0 hε1 t i) _ r

/-- Exact integer numerator recovered from any transcript of `compiledPauliMainCosted`
    (guaranteed exact: `z / D = transcriptOut τ i` with ZERO approximation error!). -/
def pauliExactOutNum (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).Transcript) (i : Fin M) : ℤ :=
  (compiledPauliMainCosted_out_exact_rat sk hM P ε δ hε0 hε1 hδ0 hδ1 τ i).choose

lemma pauliExactOutNum_spec (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).Transcript) (i : Fin M) :
    (pauliExactOutNum sk hM P ε δ hε0 hε1 hδ0 hδ1 τ i).natAbs ≤ pauliExactOutDen hM P ε hε0 hε1 ∧
    (pauliExactOutNum sk hM P ε δ hε0 hε1 hδ0 hδ1 τ i : ℝ) / (pauliExactOutDen hM P ε hε0 hε1 : ℝ) =
      CostedBatchProtocol.transcriptOut τ i := by
  have hs := (compiledPauliMainCosted_out_exact_rat sk hM P ε δ hε0 hε1 hδ0 hδ1 τ i).choose_spec
  exact ⟨hs.1, hs.2.symm⟩

/-- Polynomial upper bound on `pauliExactOutDen hM P ε hε0 hε1` in terms of `X = n + M + ε⁻¹ + paperLog (1/δ)`. -/
lemma pauliExactOutDen_poly_le {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {X : ℝ} (hX4 : 4 ≤ X)
    (hM_X : (M : ℝ) ≤ X) (hε_X : ε⁻¹ ≤ X) :
    (pauliExactOutDen hM P ε hε0 hε1 : ℝ) ≤ 400000 * X ^ 3 := by
  have hX1 : 1 ≤ X := by linarith only [hX4]
  set labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  set L := labelSet.card
  set M₀ := max 2 L
  set d := (pauliCommMatrix P).rank / 2
  set prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have ha_inv : prm.a⁻¹ ≤ 16 * X := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε, hε_X]
  have h2aExp : ((2 ^ prm.aExp : ℕ) : ℝ) ≤ 16 * X := by
    have h1 : prm.a⁻¹ = ((2 ^ prm.aExp : ℕ) : ℝ) := by
      rw [prm.ha_eq, _root_.zpow_neg, inv_inv, zpow_natCast]; push_cast; rfl
    linarith only [ha_inv, h1]
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ X := by
        rw [prm.hM₀_eq]; exact le_trans (by exact_mod_cast max_le hM hM₀_le_M) hM_X
      linarith only [h1, hX1]
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans
        (by
          have h4X : (1 : ℝ) ≤ 4 * X := by linarith only [hX1]
          exact (logb_two_le_paperLog (4 * X)).trans (paperLog_le_self h4X))
    linarith only [prm.hJ_lt, hlb]
  unfold pauliExactOutDen; dsimp only
  split_ifs with hsmall hcond
  · have hK_le : ((max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)) : ℕ) : ℝ) ≤ 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 + 1 := by
      rw [Nat.cast_max]; push_cast
      refine max_le (by have := prm.ha_pos; linarith [show (0 : ℝ) ≤ 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 by positivity]) ?_
      calc (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) : ℝ)
          ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 + 1 :=
            (Nat.ceil_lt_add_one (by have := prm.ha_pos; positivity : 0 ≤ 40 * (prm.J : ℝ) / prm.a ^ 2)).le
        _ = 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 + 1 := by rw [div_eq_mul_inv, ← inv_pow]
    have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h := pow_le_pow_left₀ (inv_nonneg.mpr prm.ha_pos.le) ha_inv 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h; exact h
    have hprod : 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2 ≤ 163840 * X ^ 3 := by
      calc 40 * (prm.J : ℝ) * prm.a⁻¹ ^ 2
          ≤ 40 * (16 * X) * (256 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity)
        _ = 163840 * X ^ 3 := by ring
    have h1X3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
    linarith only [hK_le, hprod, h1X3]
  · have hX13 : X ≤ X ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hX1 (show 1 ≤ 3 by omega)
    nlinarith only [h2aExp, hX13, hX1]
  · have h1X3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
    push_cast; linarith only [h1X3]

end StructuralControllerSpecs

/-! ## Section 3: Unified Structural Two-Stage Protocol (`StructuralTwoStageProtocol`) -/

section StructuralTwoStageProtocolDef

/-- **Unified Structural Two-Stage Gradient Protocol (`StructuralTwoStageProtocol`):**
    Parametric over ANY uniform `fsk : FiniteSynthSpec` (NO `SolovayKitaevSpec`, ZERO `Classical.choose`!).
    Covers BOTH continuous evolution (`isAppend = false`, `sStage2CopyPrepProg` = `6*r + 3` calls) AND
    discrete gate appending (`isAppend = true`, `sStage2AppendPrepProg` = `6*r + 2` calls).
    EVERY Stage 1 and Stage 2 reflection, flag gate, and feedback phase is realized as an ACTUAL
    `List (CliffordTGate (stage1Qubits n a_H))` word (ZERO opaque `.knownUnitary`!), and Stage 1
    peak live width is `stage1Qubits n a_H ≤ 2 * (n + 1) + a_H`! -/
structure StructuralTwoStageProtocol (fsk : FiniteSynthSpec) (n a_H : ℕ) (Out : Type) : Type 1 where
  m_bits : ℕ
  k_med : ℕ
  p_qft : ℕ
  hp_qft : 1 ≤ p_qft
  runStage1 : Bool
  isAppend : Bool
  hrunStage1_false : runStage1 = false → m_bits = 0 ∧ k_med = 0
  stage1BitOps : ℕ
  rOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  batchOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  prepBitOpsPerCopyOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  stage2CostedOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) →
    CostedBatchProtocol (QubitVec (n + 1)) Out (batchOf runs)

namespace StructuralTwoStageProtocol

variable {fsk : FiniteSynthSpec} {n a_H : ℕ} {Out : Type}

abbrev CalRuns (P : StructuralTwoStageProtocol fsk n a_H Out) : Type :=
  Fin (2 * P.k_med + 1) → Fin (2 ^ P.m_bits)

abbrev Transcript (P : StructuralTwoStageProtocol fsk n a_H Out) : Type :=
  Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript

instance instFintypeTranscript (P : StructuralTwoStageProtocol fsk n a_H Out) :
    Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

instance instDecidableEqTranscript (P : StructuralTwoStageProtocol fsk n a_H Out) :
    DecidableEq P.Transcript :=
  inferInstanceAs (DecidableEq (Σ runs : P.CalRuns, (P.stage2CostedOf runs).Transcript))

/-- Exact Stage 1 oracle calls derived from `sPrepWProg` (`2` calls on EVERY rep) +
    `sRecycledQpeRoundProg` (`6 * (2^m_bits - 1)` calls per rep). -/
def stage1OracleCalls (P : StructuralTwoStageProtocol fsk n a_H Out) : ℕ :=
  if P.runStage1 then (2 * P.k_med + 1) * (2 + 6 * (2 ^ P.m_bits - 1)) else 0

/-- Exact Stage 1 initial-preparation oracle calls paid across all executed repetitions. -/
def stage1InitialPrepCalls (P : StructuralTwoStageProtocol fsk n a_H Out) : ℕ :=
  if P.runStage1 then 2 * (2 * P.k_med + 1) else 0

/-- Structural Stage 1 Clifford+T gate count derived from `sRecycledQpeRoundProg_spec`
    (ALL reflections realized by Barenco dirty-ancilla Clifford+T words, ALL feedback phases
    by `fsk.synth 1 P.p_qft`!). -/
def stage1Gates (P : StructuralTwoStageProtocol fsk n a_H Out) : ℕ :=
  if P.runStage1 then
    (2 * P.k_med + 1) *
      (P.m_bits * (2 + fsk.gateCount 1 P.p_qft) + (2 ^ P.m_bits - 1) * (400 * (1 + a_H + n) + 60))
  else 0

/-- Structural Stage 1 live qubit count: `stage1Qubits n a_H` (`≤ 2*(n+1) + a_H`, `= 2 ≤ 4` at R5!). -/
def stage1LiveQubits (P : StructuralTwoStageProtocol fsk n a_H Out) : ℕ :=
  if P.runStage1 then stage1Qubits n a_H else 0

/-- Exact Stage 2 per-copy oracle calls derived directly from `sStage2CopyPrepProg` (`6*r + 3`)
    or `sStage2AppendPrepProg` (`6*r + 2` when `isAppend = true`). -/
def prepOraclesPerCopyOf (P : StructuralTwoStageProtocol fsk n a_H Out) (runs : P.CalRuns) : ℕ :=
  if P.isAppend then 6 * P.rOf runs + 2 else 6 * P.rOf runs + 3

/-- Structural Stage 2 per-copy Clifford+T gate bound from `sStage2CopyPrepProg_spec` /
    `sStage2AppendPrepProg_spec`. -/
def prepGatesPerCopyOf (P : StructuralTwoStageProtocol fsk n a_H Out) (runs : P.CalRuns) : ℕ :=
  1 + P.rOf runs * (400 * (1 + a_H + n) + 60)

/-- **Full Paper Oracle Query Count along Transcript `τ`:**
    Stage 1 calls + Stage 2 per-copy prep/suffix calls + Stage 2 tomography calls! -/
def actualOracleCalls (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1OracleCalls +
    P.prepOraclesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptOracleCalls τ.2

/-- Total structural Clifford+T gates along transcript `τ`. -/
def actualGates (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1Gates +
    P.prepGatesPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptGates τ.2

/-- Total executed classical bit/RAM operations along transcript `τ`. -/
def actualBitOps (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.stage1BitOps +
    P.prepBitOpsPerCopyOf τ.1 * (P.stage2CostedOf τ.1).transcriptCopies τ.2 +
    (P.stage2CostedOf τ.1).transcriptBitOps τ.2

/-- Total executed work (`actualGates + actualOracleCalls + actualBitOps`) along transcript `τ`. -/
def actualWork (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.actualGates τ + P.actualOracleCalls τ + P.actualBitOps τ

def batchSize (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  P.batchOf τ.1

/-- Stage 2 simultaneously live qubits (`transcriptPeakQubits + a_H`, justified structurally on pairs
    by `stage2Copy2CtrlReflAllZeroWord` borrowing wire `0` of Copy 1 within `2 * (n + 1) + a_H`!). -/
def stage2LiveQubits (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  (P.stage2CostedOf τ.1).transcriptPeakQubits τ.2 + a_H

/-- Joint peak simultaneously live qubits across BOTH Stage 1 AND Stage 2. -/
def peakLiveQubits (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : ℕ :=
  max P.stage1LiveQubits (P.stage2LiveQubits τ)

def output (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript) : Out :=
  (P.stage2CostedOf τ.1).transcriptOut τ.2

def stage1Law {ι : Type} (P : StructuralTwoStageProtocol fsk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.CalRuns :=
  if P.runStage1 then
    sRecycledCompiledQpeCalDist fsk P.m_bits P.k_med P.p_qft U hU U_H hU_H V_suf hV_suf
  else
    ProbDistribution.constant (fun _ => ⟨0, Nat.two_pow_pos P.m_bits⟩)

/-- **Operational Born-Rule Transcript Distribution (`runLaw`)** derived from the EXACT SAME
    `StructuralGradOracleStep` programs (`sPrepWProg`, `sRecycledQpeRoundProg`,
    `sStage2CopyPrepProg` / `sStage2AppendPrepProg` + `partialTraceAncilla`) as `actualOracleCalls`,
    `actualGates`, and `peakLiveQubits`! -/
def runLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : StructuralTwoStageProtocol fsk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.Transcript :=
  probBindSigma (P.stage1Law U hU U_H hU_H V_suf hV_suf) fun runs =>
    let ρ_copy := liftFlagState (mixMState p_suf fun s =>
      partialTraceAncilla (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf (P.rOf runs) s)))
    (P.stage2CostedOf runs).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ_copy)

/-- Idealized Stage-1/Stage-2 reference law (`qpeCalDist` + `ampSuffixState`). -/
def idealLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : StructuralTwoStageProtocol fsk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ProbDistribution P.Transcript :=
  probBindSigma
    (if P.runStage1 then qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n))
     else ProbDistribution.constant (fun _ => ⟨0, Nat.two_pow_pos P.m_bits⟩))
    fun runs =>
      (P.stage2CostedOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n))))

lemma runStage1_iff_stage1OracleCalls_pos (P : StructuralTwoStageProtocol fsk n a_H Out) :
    P.runStage1 = true ↔ 0 < P.stage1OracleCalls := by
  unfold stage1OracleCalls
  cases h : P.runStage1 <;> simp

lemma runStage1_iff_stage1LiveQubits_pos (P : StructuralTwoStageProtocol fsk n a_H Out) :
    P.runStage1 = true ↔ 0 < P.stage1LiveQubits := by
  unfold stage1LiveQubits
  cases h : P.runStage1 <;> simp
  have := stage1Qubits_ge_reg n a_H; omega

lemma peakLiveQubits_le_pair_cap (P : StructuralTwoStageProtocol fsk n a_H Out) (τ : P.Transcript)
    (hStage2 : (P.stage2CostedOf τ.1).transcriptPeakQubits τ.2 ≤ 2 * (n + 1)) :
    P.peakLiveQubits τ ≤ 2 * (n + 1) + a_H := by
  unfold peakLiveQubits stage1LiveQubits stage2LiveQubits
  refine max_le ?_ (by omega)
  split_ifs
  · exact stage1Qubits_le_pair_cap n a_H
  · exact Nat.zero_le _

/-- **Uniform TV Distance Between Operational `runLaw` and Ideal `idealLaw`:** -/
theorem tvDist_runLaw_idealLaw_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : StructuralTwoStageProtocol fsk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tvDist (P.runLaw U hU U_H hU_H p_suf V_suf hV_suf)
           (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) ≤
      if P.runStage1 then (((2 * P.k_med + 1) * P.m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) else 0 := by
  unfold runLaw idealLaw stage1Law
  have hcopy_eq : ∀ runs : P.CalRuns,
      liftFlagState (mixMState p_suf fun s =>
        partialTraceAncilla (MState.pure (stage2CopyPrepKet U hU U_H hU_H V_suf hV_suf (P.rOf runs) s))) =
      ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n)) :=
    fun runs => stage2CopyPrep_mix_eq_ampSuffixState U hU U_H hU_H p_suf V_suf hV_suf (P.rOf runs)
  simp_rw [hcopy_eq]
  cases hrun : P.runStage1
  · simp [tvDist]
  · simp only [↓reduceIte]
    have hK_tv : ∀ {α : Type} {β : α → Type} [Fintype α] [∀ a, Fintype (β a)]
        (p q : ProbDistribution α) (K : (a : α) → ProbDistribution (β a)),
        tvDist (probBindSigma p K) (probBindSigma q K) ≤ tvDist p q := by
      intro α β _ _ p q K
      unfold tvDist
      rw [Fintype.sum_sigma]
      have hinner : ∀ a : α,
          ∑ b : β a, |(probBindSigma p K ⟨a, b⟩ : ℝ) - (probBindSigma q K ⟨a, b⟩ : ℝ)| =
          |(p a : ℝ) - (q a : ℝ)| := fun a => by
        have h1 : ∀ b : β a, |(probBindSigma p K ⟨a, b⟩ : ℝ) - (probBindSigma q K ⟨a, b⟩ : ℝ)| =
            |(p a : ℝ) - (q a : ℝ)| * (K a b : ℝ) := fun b => by
          change |(p a : ℝ) * (K a b : ℝ) - (q a : ℝ) * (K a b : ℝ)| = _
          rw [← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg (K a) b)]
        simp_rw [h1, ← Finset.mul_sum, (K a).normalized, mul_one]
      simp_rw [hinner]; exact le_rfl
    exact (hK_tv _ _ _).trans (tvDist_sRecycledCompiledQpeCalDist_le fsk P.m_bits P.k_med P.p_qft P.hp_qft
      U hU U_H hU_H V_suf hV_suf)

/-- Early-exit zero-query protocol (`runStage1 = false`, 0 oracle calls, 0 live qubits). -/
def constZero (fsk : FiniteSynthSpec) (n a_H : ℕ) (isAppend : Bool) (out : Out) (bitOps : ℕ) :
    StructuralTwoStageProtocol fsk n a_H Out where
  m_bits := 0
  k_med := 0
  p_qft := 1
  hp_qft := le_rfl
  runStage1 := false
  isAppend := isAppend
  hrunStage1_false := fun _ => ⟨rfl, rfl⟩
  stage1BitOps := bitOps
  rOf := fun _ => 0
  batchOf := fun _ => 0
  prepBitOpsPerCopyOf := fun _ => 0
  stage2CostedOf := fun _ => .halt out 0 0

lemma constZero_actualOracleCalls (fsk : FiniteSynthSpec) (n a_H : ℕ) (isAppend : Bool)
    (out : Out) (bitOps : ℕ) (τ : (constZero fsk n a_H isAppend out bitOps).Transcript) :
    (constZero fsk n a_H isAppend out bitOps).actualOracleCalls τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩
  change 0 + _ * 0 + 0 = 0
  omega

lemma constZero_peakLiveQubits (fsk : FiniteSynthSpec) (n a_H : ℕ) (isAppend : Bool)
    (out : Out) (bitOps : ℕ) (τ : (constZero fsk n a_H isAppend out bitOps).Transcript) :
    (constZero fsk n a_H isAppend out bitOps).peakLiveQubits τ = a_H := by
  rcases τ with ⟨_, ⟨⟩⟩
  simp [constZero, peakLiveQubits, stage1LiveQubits, stage2LiveQubits,
    CostedBatchProtocol.transcriptPeakQubits]

lemma constZero_actualWork (fsk : FiniteSynthSpec) (n a_H : ℕ) (isAppend : Bool)
    (out : Out) (bitOps : ℕ) (τ : (constZero fsk n a_H isAppend out bitOps).Transcript) :
    (constZero fsk n a_H isAppend out bitOps).actualWork τ = bitOps := by
  rcases τ with ⟨_, ⟨⟩⟩
  change (0 + _ * 0 + 0) + (0 + _ * 0 + 0) + (bitOps + 0 * 0 + 0) = bitOps
  omega

lemma constZero_output (fsk : FiniteSynthSpec) (n a_H : ℕ) (isAppend : Bool)
    (out : Out) (bitOps : ℕ) (τ : (constZero fsk n a_H isAppend out bitOps).Transcript) :
    (constZero fsk n a_H isAppend out bitOps).output τ = out := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

end StructuralTwoStageProtocol

end StructuralTwoStageProtocolDef

end

end WUP.ADAPTGradients
