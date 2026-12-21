import WUP.Foundations.CompiledProtocol
import WUP.Foundations.RAMBitModel

/-!
# Strict Zero-HOAS Structural Word-RAM & Realized Quantum-Classical Protocol Model (`WUP.Foundations.StructuralCostModel`)

Closes the shared **`COST`** structural-correspondence obligation (the paper correspondence review
& the definition review):

1. **Section 1 — Strict Zero-HOAS Primitive Word-RAM AST (`SRamInstr`, `SRamProg`, `SRamState`):**
   - Fixed machine parameters `(R, M_mem, W)` (number of registers, number of memory cells, word width).
   - **ZERO HOAS, ZERO `pure f`, ZERO `map f`, ZERO arbitrary Lean function fields** anywhere in
     `SRamInstr` or `SRamProg`.
   - Every memory access (`loadMem` / `storeMem`) structurally charges
     `sramMemOpCost M_mem W := max 1 (Nat.clog 2 M_mem) + max 1 W` (address + word bits — never
     a caller-chosen integer).
   - Every primitive ALU, shift, multiply/divide/sqrt, branch, and coin instruction structurally
     charges `≥ 1` bit-operation (`O(W)` linear ALU, `O(W^2)` mul/div/sqrt, `1` coin flip).
   - Proves exact zero-cost impossibility (`sramBitOps_eq_zero_imp_state_eq`): ANY execution with
     `sramBitOps = 0` leaves every register, memory cell, and coin index completely unchanged.
2. **Section 2 — Certified Computable `SRamProg` Subroutine Library (100% Computable):**
   - Register/memory lifting (`SRamProg.lift`) and list sequencing (`SRamProg.seqList`),
   - Sign-magnitude signed integer & fixed-point arithmetic (`sramSignedAdd`, `sramSignedSub`,
     `sramSignedNeg`, `sramSignedCmpLe`, `sramSignedMul`, `sramSignedDivFloor`, `sramSignedSqrt`,
     `sramSignedShiftL`, `sramSignedShiftRFloor`),
   - Direct zero-table uniform dyadic draw (`sramUnifDyadicDraw`),
   - Cumulative weight-table construction (`sramBuildCumTable`) & Word-RAM binary search
     (`sramBinSearchCumTable`, `sramBuildAndSampleCDF`, structurally enforcing `D6`),
   - Cleared-denominator exact rational comparison & linear combination (`sramRatCmpLt`,
     `sramRatLinearComb`),
   - In-place sorting (`sramInsertionSort`), odd-run median (`sramMedian`), linear MSB-first
     radix order-statistic (`sramRadixOrderStat`),
   - Pauli deduplication + reverse map + `GF(2)` symplectic rank (`sramPauliDedupAndRank`),
   - Reversible `CliffordTGate` word encoding/decoding (`encodeCliffordTGate`, `decodeCliffordTGate`,
     `sramEmitStaticCircuit`).
3. **Section 3 — Strict Structural Quantum-Classical Protocol (`RealizedQuantumStep`, `RealizedProtocol`, `RealizedOracleProtocol`):**
   - `RealizedQuantumStep n B`: every quantum step holds an ACTUAL `circuit : List (CliffordTGate (k * n + q_anc))`
     whose `stepGateCount := circuit.length`, `stepLiveQubits := k * n + q_anc`, and `stepPOVM`
     (computational-basis measurement after `evalCliffordTWord circuit` on `k` copies + `|0^{q_anc}⟩`)
     are **structurally computed** (ZERO unchecked annotations).
   - `RealizedProtocol n B R M_mem W`: zero-HOAS inductive protocol AST (`halt`, `runSRam`,
     `ifRegNz`, `seqLoop`, `qMeasureStatic`, `qMeasureDynamic`) with canonical structural compiler
     `toCosted : CostedBatchProtocol (QubitVec n) (SRamState R M_mem W) B` and `toAdaptive`,
     exact composition & worst-case resource bounds, TV-simulation transfer, AND impossibility
     theorems (`COST` Check).
   - `RealizedOracleProtocol n B O_id R M_mem W`: companion structural model for black-box oracle
     algorithms (such as Corollary L.1) where every oracle call is an explicit `.oracle` gate.
4. **Section 4 — Kernel-Verified `COST` Acceptance Regressions (`regression_COST_all_checks`):**
   - Contrasts bare `CostedBatchProtocol` / `RAMComp` zero-cost & under-charged witnesses against
     their proved impossibility in `SRamProg` + `RealizedProtocol`, and verifies an end-to-end
     `RealizedProtocol` execution (1-qubit `H` measurement + `sramBuildAndSampleCDF` on `[5, 1]`).
-/

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Strict Zero-HOAS Primitive Word-RAM AST (`SRamInstr`, `SRamProg`) -/

section SRamCore

/-- Structurally determined address bit-width for a memory of `M_mem` cells (`≥ 1`). -/
def sramAddrWidth (M_mem : ℕ) : ℕ :=
  max 1 (Nat.clog 2 M_mem)

/-- Structurally determined word bit-width (`≥ 1`). -/
def sramWordWidth (W : ℕ) : ℕ :=
  max 1 W

/-- Structural bit-transfer price of ONE indirect memory load or store: `addrWidth + wordWidth`. -/
def sramMemOpCost (M_mem W : ℕ) : ℕ :=
  sramAddrWidth M_mem + sramWordWidth W

/-- Structural bit-op price of ONE linear `W`-bit ALU / move / compare / constant-shift op. -/
def sramAluCost (W : ℕ) : ℕ :=
  4 * sramWordWidth W

/-- Structural bit-op price of ONE quadratic `W`-bit multiply / divide / integer-sqrt op. -/
def sramMulCost (W : ℕ) : ℕ :=
  16 * (sramWordWidth W) ^ 2

/-- Structural bit-op price of ONE register-indexed barrel-shift op. -/
def sramShiftRegCost (W : ℕ) : ℕ :=
  4 * sramWordWidth W * (Nat.clog 2 (max 2 W) + 1)

lemma sramAddrWidth_pos (M_mem : ℕ) : 1 ≤ sramAddrWidth M_mem := le_max_left 1 _
lemma sramWordWidth_pos (W : ℕ) : 1 ≤ sramWordWidth W := le_max_left 1 _
lemma sramWordWidth_ge (W : ℕ) : W ≤ sramWordWidth W := le_max_right 1 W
lemma sramAddrWidth_ge (M_mem : ℕ) : Nat.clog 2 M_mem ≤ sramAddrWidth M_mem := le_max_right 1 _

lemma sramMemOpCost_ge_two (M_mem W : ℕ) : 2 ≤ sramMemOpCost M_mem W := by
  unfold sramMemOpCost; have := sramAddrWidth_pos M_mem; have := sramWordWidth_pos W; omega

lemma sramAluCost_pos (W : ℕ) : 4 ≤ sramAluCost W := by
  unfold sramAluCost; have := sramWordWidth_pos W; omega

lemma sramMulCost_pos (W : ℕ) : 16 ≤ sramMulCost W := by
  unfold sramMulCost
  have h1 : 1 ≤ sramWordWidth W := sramWordWidth_pos W
  have h2 : 1 ≤ (sramWordWidth W) ^ 2 := by nlinarith
  omega

lemma sramShiftRegCost_pos (W : ℕ) : 4 ≤ sramShiftRegCost W := by
  unfold sramShiftRegCost
  have h1 : 1 ≤ sramWordWidth W := sramWordWidth_pos W
  have h2 : 1 ≤ Nat.clog 2 (max 2 W) + 1 := by omega
  nlinarith

/-- Wrap a natural number into `Fin (2 ^ W)` by exact modulo `2 ^ W`. -/
def sramWrap (W : ℕ) (n : ℕ) : Fin (2 ^ W) :=
  ⟨n % 2 ^ W, Nat.mod_lt n (Nat.two_pow_pos W)⟩

@[simp] lemma sramWrap_val (W n : ℕ) : (sramWrap W n).val = n % 2 ^ W := rfl

lemma sramWrap_val_of_lt {W n : ℕ} (h : n < 2 ^ W) : (sramWrap W n).val = n :=
  Nat.mod_eq_of_lt h

/-- Zero `W`-bit word. -/
def sramZero (W : ℕ) : Fin (2 ^ W) := ⟨0, Nat.two_pow_pos W⟩

@[simp] lemma sramZero_val (W : ℕ) : (sramZero W).val = 0 := rfl

/-- Exact bijection between `Fin (2 ^ W)` and `BitWord W` (from `RAMBitModel`). -/
def finWordToBitWord {W : ℕ} (x : Fin (2 ^ W)) : BitWord W :=
  natToWord W x.val

def bitWordToFinWord {W : ℕ} (b : BitWord W) : Fin (2 ^ W) :=
  ⟨wordToNat b, wordToNat_lt b⟩

lemma bitWordToFinWord_finWordToBitWord {W : ℕ} (x : Fin (2 ^ W)) :
    bitWordToFinWord (finWordToBitWord x) = x := by
  ext; exact wordToNat_natToWord_of_lt x.isLt

lemma finWordToBitWord_bitWordToFinWord {W : ℕ} (b : BitWord W) :
    finWordToBitWord (bitWordToFinWord b) = b :=
  natToWord_wordToNat b

/-- Primitive first-order Word-RAM instruction set on `R` registers, `M_mem` memory cells,
    and fixed `W`-bit unsigned words `Fin (2 ^ W)`. Contains ZERO Lean function fields. -/
inductive SRamInstr (R M_mem W : ℕ) : Type
  | loadConst (dst : Fin R) (imm : Fin (2 ^ W))
  | mov (dst src : Fin R)
  | loadMem (dst addrReg : Fin R)
  | storeMem (addrReg valReg : Fin R)
  | addMod (dst a b : Fin R)
  | subMod (dst a b : Fin R)
  | mulLo (dst a b : Fin R)
  | mulHi (dst a b : Fin R)
  | divMod (qDst rDst a b : Fin R)
  | sqrtWord (dst a : Fin R)
  | cmpLt (dst a b : Fin R)
  | cmpEq (dst a b : Fin R)
  | bitAnd (dst a b : Fin R)
  | bitOr (dst a b : Fin R)
  | bitXor (dst a b : Fin R)
  | bitNot (dst a : Fin R)
  | shl (dst a : Fin R) (k : ℕ)
  | shr (dst a : Fin R) (k : ℕ)
  | shlReg (dst a shiftReg : Fin R)
  | shrReg (dst a shiftReg : Fin R)
  | drawCoin (dst : Fin R)
  deriving DecidableEq

/-- Structurally enforced bit-operation price of each primitive `SRamInstr`. -/
def sramInstrCost {R : ℕ} (M_mem W : ℕ) : SRamInstr R M_mem W → ℕ
  | .loadConst _ _ => sramAluCost W
  | .mov _ _ => sramAluCost W
  | .loadMem _ _ => sramMemOpCost M_mem W
  | .storeMem _ _ => sramMemOpCost M_mem W
  | .addMod _ _ _ => sramAluCost W
  | .subMod _ _ _ => sramAluCost W
  | .mulLo _ _ _ => sramMulCost W
  | .mulHi _ _ _ => sramMulCost W
  | .divMod _ _ _ _ => sramMulCost W
  | .sqrtWord _ _ => sramMulCost W
  | .cmpLt _ _ _ => sramAluCost W
  | .cmpEq _ _ _ => sramAluCost W
  | .bitAnd _ _ _ => sramAluCost W
  | .bitOr _ _ _ => sramAluCost W
  | .bitXor _ _ _ => sramAluCost W
  | .bitNot _ _ => sramAluCost W
  | .shl _ _ _ => sramAluCost W
  | .shr _ _ _ => sramAluCost W
  | .shlReg _ _ _ => sramShiftRegCost W
  | .shrReg _ _ _ => sramShiftRegCost W
  | .drawCoin _ => 1

lemma sramInstrCost_pos {R M_mem W : ℕ} (ins : SRamInstr R M_mem W) :
    1 ≤ sramInstrCost M_mem W ins := by
  cases ins <;> simp only [sramInstrCost]
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramMemOpCost_ge_two M_mem W)
  · exact le_trans (by omega) (sramMemOpCost_ge_two M_mem W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramMulCost_pos W)
  · exact le_trans (by omega) (sramMulCost_pos W)
  · exact le_trans (by omega) (sramMulCost_pos W)
  · exact le_trans (by omega) (sramMulCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramAluCost_pos W)
  · exact le_trans (by omega) (sramShiftRegCost_pos W)
  · exact le_trans (by omega) (sramShiftRegCost_pos W)
  · exact le_rfl

/-- Number of fair coin flips consumed by a single `SRamInstr` (`1` for `drawCoin`, `0` otherwise). -/
def sramInstrCoins {R M_mem W : ℕ} : SRamInstr R M_mem W → ℕ
  | .drawCoin _ => 1
  | _ => 0

/-- Complete deterministic Word-RAM machine state (`R` registers, `M_mem` memory cells, coin cursor). -/
@[ext]
structure SRamState (R M_mem W : ℕ) where
  regs    : Fin R → Fin (2 ^ W)
  mem     : Fin M_mem → Fin (2 ^ W)
  coinIdx : ℕ

/-- Functional update of a single register in `SRamState`. -/
def SRamState.setReg {R M_mem W : ℕ} (st : SRamState R M_mem W)
    (r : Fin R) (v : Fin (2 ^ W)) : SRamState R M_mem W :=
  { st with regs := Function.update st.regs r v }

/-- Functional update of a single memory cell in `SRamState`. -/
def SRamState.setMem {R M_mem W : ℕ} (st : SRamState R M_mem W)
    (a : Fin M_mem) (v : Fin (2 ^ W)) : SRamState R M_mem W :=
  { st with mem := Function.update st.mem a v }

/-- Safe indexed memory read (mod `M_mem`, or `0` if `M_mem = 0`). -/
def SRamState.readMemNat {R M_mem W : ℕ} (st : SRamState R M_mem W) (idx : ℕ) : Fin (2 ^ W) :=
  if hM : 0 < M_mem then st.mem ⟨idx % M_mem, Nat.mod_lt idx hM⟩ else sramZero W

/-- Safe indexed memory write (mod `M_mem`, no-op if `M_mem = 0`). -/
def SRamState.writeMemNat {R M_mem W : ℕ} (st : SRamState R M_mem W)
    (idx : ℕ) (v : Fin (2 ^ W)) : SRamState R M_mem W :=
  if hM : 0 < M_mem then st.setMem ⟨idx % M_mem, Nat.mod_lt idx hM⟩ v else st

/-- Initial zero-register machine state with given memory and `coinIdx = 0`. -/
def sramInitState (R M_mem W : ℕ) (mem : Fin M_mem → Fin (2 ^ W)) : SRamState R M_mem W :=
  ⟨fun _ => sramZero W, mem, 0⟩

/-- Exact operational semantics of ONE `SRamInstr`. -/
def execSRamInstr {R M_mem W : ℕ} (ins : SRamInstr R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) : SRamState R M_mem W :=
  match ins with
  | .loadConst dst imm => st.setReg dst imm
  | .mov dst src => st.setReg dst (st.regs src)
  | .loadMem dst addrReg => st.setReg dst (st.readMemNat (st.regs addrReg).val)
  | .storeMem addrReg valReg => st.writeMemNat (st.regs addrReg).val (st.regs valReg)
  | .addMod dst a b => st.setReg dst (sramWrap W ((st.regs a).val + (st.regs b).val))
  | .subMod dst a b => st.setReg dst (sramWrap W ((st.regs a).val + 2 ^ W - (st.regs b).val))
  | .mulLo dst a b => st.setReg dst (sramWrap W ((st.regs a).val * (st.regs b).val))
  | .mulHi dst a b => st.setReg dst (sramWrap W (((st.regs a).val * (st.regs b).val) / 2 ^ W))
  | .divMod qDst rDst a b =>
      let bv := (st.regs b).val
      let qv := if bv = 0 then 0 else (st.regs a).val / bv
      let rv := if bv = 0 then 0 else (st.regs a).val % bv
      (st.setReg qDst (sramWrap W qv)).setReg rDst (sramWrap W rv)
  | .sqrtWord dst a => st.setReg dst (sramWrap W (Nat.sqrt (st.regs a).val))
  | .cmpLt dst a b => st.setReg dst (sramWrap W (if (st.regs a).val < (st.regs b).val then 1 else 0))
  | .cmpEq dst a b => st.setReg dst (sramWrap W (if (st.regs a).val = (st.regs b).val then 1 else 0))
  | .bitAnd dst a b => st.setReg dst (sramWrap W ((st.regs a).val &&& (st.regs b).val))
  | .bitOr dst a b => st.setReg dst (sramWrap W ((st.regs a).val ||| (st.regs b).val))
  | .bitXor dst a b => st.setReg dst (sramWrap W ((st.regs a).val ^^^ (st.regs b).val))
  | .bitNot dst a => st.setReg dst (sramWrap W ((2 ^ W - 1) - (st.regs a).val))
  | .shl dst a k => st.setReg dst (sramWrap W ((st.regs a).val * 2 ^ (min W k)))
  | .shr dst a k => st.setReg dst (sramWrap W ((st.regs a).val / 2 ^ (min W k)))
  | .shlReg dst a sReg => st.setReg dst (sramWrap W ((st.regs a).val * 2 ^ (min W (st.regs sReg).val)))
  | .shrReg dst a sReg => st.setReg dst (sramWrap W ((st.regs a).val / 2 ^ (min W (st.regs sReg).val)))
  | .drawCoin dst =>
      { regs := Function.update st.regs dst (sramWrap W (if coins st.coinIdx then 1 else 0))
        mem := st.mem
        coinIdx := st.coinIdx + 1 }

/-- Strict first-order structured Word-RAM program AST.
    Contains **ZERO HOAS**, **ZERO `pure f`**, and **ZERO `map f`**: every computation must be
    assembled strictly from primitive `SRamInstr` instructions, sequencing, register-tested
    branches, and bounded loops. -/
inductive SRamProg (R M_mem W : ℕ) : Type
  | nop
  | instr (ins : SRamInstr R M_mem W)
  | seq (p₁ p₂ : SRamProg R M_mem W)
  | ifNz (condReg : Fin R) (pThen pElse : SRamProg R M_mem W)
  | repeatN (bound : ℕ) (body : SRamProg R M_mem W)
  | whileNz (fuel : ℕ) (condReg : Fin R) (body : SRamProg R M_mem W)
  deriving DecidableEq

private def execSRamRepeat {R M_mem W : ℕ}
    (step : SRamState R M_mem W → SRamState R M_mem W × ℕ) :
    ℕ → SRamState R M_mem W → SRamState R M_mem W × ℕ
  | 0, s => (s, 0)
  | k + 1, s =>
      let r1 := step s
      let r2 := execSRamRepeat step k r1.1
      (r2.1, r1.2 + r2.2)

private def execSRamWhile {R M_mem W : ℕ} (condReg : Fin R)
    (step : SRamState R M_mem W → SRamState R M_mem W × ℕ) :
    ℕ → SRamState R M_mem W → SRamState R M_mem W × ℕ
  | 0, s => (s, 0)
  | k + 1, s =>
      let testCost := sramWordWidth W
      if (s.regs condReg).val ≠ 0 then
        let r1 := step s
        let r2 := execSRamWhile condReg step k r1.1
        (r2.1, testCost + r1.2 + r2.2)
      else
        (s, testCost)

/-- Execute a `SRamProg` on coin tape `coins` and initial state `st`, returning `(finalState, actualBitOps)`. -/
def execSRam {R M_mem W : ℕ} :
    SRamProg R M_mem W → (ℕ → Bool) → SRamState R M_mem W → SRamState R M_mem W × ℕ
  | .nop, _, st => (st, 0)
  | .instr ins, coins, st => (execSRamInstr ins coins st, sramInstrCost M_mem W ins)
  | .seq p₁ p₂, coins, st =>
      let r₁ := execSRam p₁ coins st
      let r₂ := execSRam p₂ coins r₁.1
      (r₂.1, r₁.2 + r₂.2)
  | .ifNz condReg pThen pElse, coins, st =>
      let testCost := sramWordWidth W
      if (st.regs condReg).val ≠ 0 then
        let r := execSRam pThen coins st
        (r.1, testCost + r.2)
      else
        let r := execSRam pElse coins st
        (r.1, testCost + r.2)
  | .repeatN bound body, coins, st =>
      execSRamRepeat (execSRam body coins) bound st
  | .whileNz fuel condReg body, coins, st =>
      execSRamWhile condReg (execSRam body coins) fuel st

/-- Final machine state after executing `p`. -/
def sramFinalState {R M_mem W : ℕ} (p : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) : SRamState R M_mem W :=
  (execSRam p coins st).1

/-- Actual executed bit-operations of `p` on `(coins, st)`. -/
def sramBitOps {R M_mem W : ℕ} (p : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) : ℕ :=
  (execSRam p coins st).2

/-- Static worst-case bit-operation upper bound over all inputs and coin tapes. -/
def sramWorstBitOps {R M_mem W : ℕ} : SRamProg R M_mem W → ℕ
  | .nop => 0
  | .instr ins => sramInstrCost M_mem W ins
  | .seq p₁ p₂ => sramWorstBitOps p₁ + sramWorstBitOps p₂
  | .ifNz _ pThen pElse => sramWordWidth W + max (sramWorstBitOps pThen) (sramWorstBitOps pElse)
  | .repeatN bound body => bound * sramWorstBitOps body
  | .whileNz fuel _ body => fuel * (sramWordWidth W + sramWorstBitOps body)

/-- Static upper bound on the number of fair coin flips consumed by `p`. -/
def sramMaxCoins {R M_mem W : ℕ} : SRamProg R M_mem W → ℕ
  | .nop => 0
  | .instr ins => sramInstrCoins ins
  | .seq p₁ p₂ => sramMaxCoins p₁ + sramMaxCoins p₂
  | .ifNz _ pThen pElse => max (sramMaxCoins pThen) (sramMaxCoins pElse)
  | .repeatN bound body => bound * sramMaxCoins body
  | .whileNz fuel _ body => fuel * sramMaxCoins body

/-- Sequence a list of `SRamProg` fragments cleanly. -/
def SRamProg.seqList {R M_mem W : ℕ} : List (SRamProg R M_mem W) → SRamProg R M_mem W
  | [] => .nop
  | [p] => p
  | p :: ps => .seq p (SRamProg.seqList ps)

@[simp] lemma execSRam_nop {R M_mem W : ℕ} (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam .nop coins st = (st, 0) := rfl

@[simp] lemma execSRam_instr {R M_mem W : ℕ} (ins : SRamInstr R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.instr ins) coins st = (execSRamInstr ins coins st, sramInstrCost M_mem W ins) := rfl

lemma execSRam_seq {R M_mem W : ℕ} (p₁ p₂ : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.seq p₁ p₂) coins st =
      ((execSRam p₂ coins (execSRam p₁ coins st).1).1,
       (execSRam p₁ coins st).2 + (execSRam p₂ coins (execSRam p₁ coins st).1).2) := rfl

lemma execSRam_repeatN_zero {R M_mem W : ℕ} (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.repeatN 0 body) coins st = (st, 0) := rfl

lemma execSRam_repeatN_succ {R M_mem W : ℕ} (k : ℕ) (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.repeatN (k + 1) body) coins st =
      let r1 := execSRam body coins st
      let r2 := execSRam (.repeatN k body) coins r1.1
      (r2.1, r1.2 + r2.2) := rfl

lemma execSRam_whileNz_zero {R M_mem W : ℕ} (condReg : Fin R) (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.whileNz 0 condReg body) coins st = (st, 0) := rfl

lemma execSRam_whileNz_succ {R M_mem W : ℕ} (k : ℕ) (condReg : Fin R) (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    execSRam (.whileNz (k + 1) condReg body) coins st =
      if (st.regs condReg).val ≠ 0 then
        let r1 := execSRam body coins st
        let r2 := execSRam (.whileNz k condReg body) coins r1.1
        (r2.1, sramWordWidth W + r1.2 + r2.2)
      else
        (st, sramWordWidth W) := rfl

/-- Actual executed bit-operations are ALWAYS bounded by `sramWorstBitOps`. -/
theorem sramBitOps_le_worst {R M_mem W : ℕ} (p : SRamProg R M_mem W) :
    ∀ (coins : ℕ → Bool) (st : SRamState R M_mem W),
      sramBitOps p coins st ≤ sramWorstBitOps p := by
  induction p with
  | nop => intro _ _; exact le_rfl
  | instr ins => intro _ _; exact le_rfl
  | seq p₁ p₂ ih₁ ih₂ =>
      intro coins st
      dsimp only [sramBitOps, execSRam, sramWorstBitOps]
      exact Nat.add_le_add (ih₁ coins st) (ih₂ coins _)
  | ifNz condReg pThen pElse ihT ihE =>
      intro coins st
      dsimp only [sramBitOps, execSRam, sramWorstBitOps]
      split_ifs
      · exact Nat.add_le_add_left ((ihT coins st).trans (le_max_left _ _)) _
      · exact Nat.add_le_add_left ((ihE coins st).trans (le_max_right _ _)) _
  | repeatN bound body ih =>
      induction bound with
      | zero => intro _ _; simp [sramBitOps, execSRam_repeatN_zero, sramWorstBitOps]
      | succ k ihk =>
          intro coins st
          change (execSRam (.repeatN (k + 1) body) coins st).2 ≤ (k + 1) * sramWorstBitOps body
          rw [execSRam_repeatN_succ]
          have h1 := ih coins st
          have h2 := ihk coins (execSRam body coins st).1
          dsimp only [sramBitOps, sramWorstBitOps] at h1 h2 ⊢
          nlinarith
  | whileNz fuel condReg body ih =>
      induction fuel with
      | zero => intro _ _; simp [sramBitOps, execSRam_whileNz_zero, sramWorstBitOps]
      | succ k ihk =>
          intro coins st
          change (execSRam (.whileNz (k + 1) condReg body) coins st).2 ≤
            (k + 1) * (sramWordWidth W + sramWorstBitOps body)
          rw [execSRam_whileNz_succ]
          split_ifs
          · have h1 := ih coins st
            have h2 := ihk coins (execSRam body coins st).1
            dsimp only [sramBitOps, sramWorstBitOps] at h1 h2 ⊢
            nlinarith
          · have : 0 ≤ k * (sramWordWidth W + sramWorstBitOps body) := Nat.zero_le _
            nlinarith

/-- Coin cursor monotonicity and exact `sramMaxCoins` upper bound. -/
theorem sramCoinIdx_bounds {R M_mem W : ℕ} (p : SRamProg R M_mem W) :
    ∀ (coins : ℕ → Bool) (st : SRamState R M_mem W),
      st.coinIdx ≤ (sramFinalState p coins st).coinIdx ∧
      (sramFinalState p coins st).coinIdx ≤ st.coinIdx + sramMaxCoins p := by
  induction p with
  | nop => intro _ st; exact ⟨le_rfl, by simp [sramFinalState, sramMaxCoins]⟩
  | instr ins =>
      intro coins st
      cases ins <;> simp [sramFinalState, execSRamInstr, SRamState.setReg, SRamState.writeMemNat,
        SRamState.setMem, sramMaxCoins, sramInstrCoins]
      · split_ifs <;> simp
  | seq p₁ p₂ ih₁ ih₂ =>
      intro coins st
      have h1 := ih₁ coins st
      have h2 := ih₂ coins (execSRam p₁ coins st).1
      dsimp only [sramFinalState, execSRam, sramMaxCoins] at h1 h2 ⊢
      omega
  | ifNz condReg pThen pElse ihT ihE =>
      intro coins st
      dsimp only [sramFinalState, execSRam, sramMaxCoins]
      split_ifs
      · have h := ihT coins st; dsimp only [sramFinalState] at h
        exact ⟨h.1, h.2.trans (Nat.add_le_add_left (le_max_left _ _) _)⟩
      · have h := ihE coins st; dsimp only [sramFinalState] at h
        exact ⟨h.1, h.2.trans (Nat.add_le_add_left (le_max_right _ _) _)⟩
  | repeatN bound body ih =>
      induction bound with
      | zero => intro _ st; simp [sramFinalState, execSRam_repeatN_zero, sramMaxCoins]
      | succ k ihk =>
          intro coins st
          change st.coinIdx ≤ (execSRam (.repeatN (k + 1) body) coins st).1.coinIdx ∧
            (execSRam (.repeatN (k + 1) body) coins st).1.coinIdx ≤ st.coinIdx + (k + 1) * sramMaxCoins body
          rw [execSRam_repeatN_succ]
          have h1 := ih coins st
          have h2 := ihk coins (execSRam body coins st).1
          dsimp only [sramFinalState, sramMaxCoins] at h1 h2 ⊢
          exact ⟨h1.1.trans h2.1, by nlinarith⟩
  | whileNz fuel condReg body ih =>
      induction fuel with
      | zero => intro _ st; simp [sramFinalState, execSRam_whileNz_zero, sramMaxCoins]
      | succ k ihk =>
          intro coins st
          change st.coinIdx ≤ (execSRam (.whileNz (k + 1) condReg body) coins st).1.coinIdx ∧
            (execSRam (.whileNz (k + 1) condReg body) coins st).1.coinIdx ≤
              st.coinIdx + (k + 1) * sramMaxCoins body
          rw [execSRam_whileNz_succ]
          split_ifs
          · have h1 := ih coins st
            have h2 := ihk coins (execSRam body coins st).1
            dsimp only [sramFinalState, sramMaxCoins] at h1 h2 ⊢
            exact ⟨h1.1.trans h2.1, by nlinarith⟩
          · exact ⟨le_rfl, Nat.le_add_right _ _⟩

/-- Prefix-locality of `execSRam`: execution depends ONLY on coin bits in
    `[st.coinIdx, st.coinIdx + sramMaxCoins p)`. -/
theorem execSRam_congr_coins {R M_mem W : ℕ} (p : SRamProg R M_mem W) :
    ∀ {c₁ c₂ : ℕ → Bool} {st : SRamState R M_mem W},
      (∀ t, st.coinIdx ≤ t → t < st.coinIdx + sramMaxCoins p → c₁ t = c₂ t) →
      execSRam p c₁ st = execSRam p c₂ st := by
  induction p with
  | nop => intro _ _ _ _; rfl
  | instr ins =>
      intro c₁ c₂ st h
      cases ins <;> try rfl
      · simp only [execSRam, execSRamInstr]
        have hc : c₁ st.coinIdx = c₂ st.coinIdx := h st.coinIdx le_rfl (by simp [sramMaxCoins, sramInstrCoins])
        rw [hc]
  | seq p₁ p₂ ih₁ ih₂ =>
      intro c₁ c₂ st h
      have h1 : execSRam p₁ c₁ st = execSRam p₁ c₂ st :=
        ih₁ fun t hlo hhi => h t hlo (by dsimp only [sramMaxCoins]; omega)
      have hb := sramCoinIdx_bounds p₁ c₁ st
      dsimp only [sramFinalState] at hb
      have h2 : execSRam p₂ c₁ (execSRam p₁ c₁ st).1 = execSRam p₂ c₂ (execSRam p₁ c₁ st).1 :=
        ih₂ fun t hlo hhi => h t (hb.1.trans hlo) (by dsimp only [sramMaxCoins]; omega)
      simp only [execSRam_seq, ← h1, h2]
  | ifNz condReg pThen pElse ihT ihE =>
      intro c₁ c₂ st h
      dsimp only [execSRam]
      split_ifs
      · rw [ihT fun t hlo hhi => h t hlo (lt_of_lt_of_le hhi (Nat.add_le_add_left (le_max_left _ _) _))]
      · rw [ihE fun t hlo hhi => h t hlo (lt_of_lt_of_le hhi (Nat.add_le_add_left (le_max_right _ _) _))]
  | repeatN bound body ih =>
      induction bound with
      | zero => intro _ _ _ _; rfl
      | succ k ihk =>
          intro c₁ c₂ st h
          rw [execSRam_repeatN_succ, execSRam_repeatN_succ]
          have h1 : execSRam body c₁ st = execSRam body c₂ st :=
            ih fun t hlo hhi => h t hlo (by dsimp only [sramMaxCoins]; nlinarith)
          have hb := sramCoinIdx_bounds body c₁ st
          dsimp only [sramFinalState] at hb
          have h2 : execSRam (.repeatN k body) c₁ (execSRam body c₁ st).1 =
              execSRam (.repeatN k body) c₂ (execSRam body c₁ st).1 :=
            ihk fun t hlo hhi => h t (hb.1.trans hlo) (by dsimp only [sramMaxCoins] at hhi ⊢; nlinarith)
          dsimp only; rw [← h1, h2]
  | whileNz fuel condReg body ih =>
      induction fuel with
      | zero => intro _ _ _ _; rfl
      | succ k ihk =>
          intro c₁ c₂ st h
          rw [execSRam_whileNz_succ, execSRam_whileNz_succ]
          split_ifs
          · have h1 : execSRam body c₁ st = execSRam body c₂ st :=
              ih fun t hlo hhi => h t hlo (by dsimp only [sramMaxCoins]; nlinarith)
            have hb := sramCoinIdx_bounds body c₁ st
            dsimp only [sramFinalState] at hb
            have h2 : execSRam (.whileNz k condReg body) c₁ (execSRam body c₁ st).1 =
                execSRam (.whileNz k condReg body) c₂ (execSRam body c₁ st).1 :=
              ihk fun t hlo hhi => h t (hb.1.trans hlo) (by dsimp only [sramMaxCoins] at hhi ⊢; nlinarith)
            dsimp only; rw [← h1, h2]
          · rfl

/-- **Zero-Cost Bypass Impossibility Theorem (`COST` Check):**
    In `SRamProg`, NO non-identity computation can execute at `0` bit-operations:
    if `sramBitOps p coins st = 0`, then the entire final machine state (every register,
    every memory cell, and the coin cursor) is IDENTICAL to the initial state `st`! -/
theorem sramBitOps_eq_zero_imp_state_eq {R M_mem W : ℕ} (p : SRamProg R M_mem W) :
    ∀ (coins : ℕ → Bool) (st : SRamState R M_mem W),
      sramBitOps p coins st = 0 → sramFinalState p coins st = st := by
  induction p with
  | nop => intro _ _ _; rfl
  | instr ins =>
      intro _ _ h0
      have hpos := sramInstrCost_pos ins
      dsimp only [sramBitOps, execSRam] at h0
      omega
  | seq p₁ p₂ ih₁ ih₂ =>
      intro coins st h0
      dsimp only [sramBitOps, sramFinalState, execSRam] at h0 ⊢
      have h1 : sramBitOps p₁ coins st = 0 := by dsimp only [sramBitOps]; omega
      have h2 : sramBitOps p₂ coins (execSRam p₁ coins st).1 = 0 := by dsimp only [sramBitOps]; omega
      have hs1 := ih₁ coins st h1
      have hs2 := ih₂ coins (execSRam p₁ coins st).1 h2
      exact hs2.trans hs1
  | ifNz condReg pThen pElse _ _ =>
      intro coins st h0
      dsimp only [sramBitOps, execSRam] at h0
      have hw := sramWordWidth_pos W
      split_ifs at h0 <;> omega
  | repeatN bound body ih =>
      induction bound with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
          intro coins st h0
          change (execSRam (.repeatN (k + 1) body) coins st).2 = 0 at h0
          change (execSRam (.repeatN (k + 1) body) coins st).1 = st
          rw [execSRam_repeatN_succ] at h0 ⊢
          dsimp only at h0 ⊢
          have h1 : sramBitOps body coins st = 0 := by dsimp only [sramBitOps]; omega
          have h2 : sramBitOps (.repeatN k body) coins (execSRam body coins st).1 = 0 := by
            dsimp only [sramBitOps]; omega
          exact (ihk coins _ h2).trans (ih coins st h1)
  | whileNz fuel condReg body _ =>
      cases fuel with
      | zero => intro _ _ _; rfl
      | succ k =>
          intro coins st h0
          change (execSRam (.whileNz (k + 1) condReg body) coins st).2 = 0 at h0
          rw [execSRam_whileNz_succ] at h0
          have hw := sramWordWidth_pos W
          split_ifs at h0 <;> dsimp only at h0 <;> omega

/-- **Memory Transfer Width Impossibility (`COST` Check):**
    Any indirect load or store on a `1024`-bit word machine structurally charges at least `1025`
    bit-operations (never `2` bits). -/
theorem sram_loadMem_1024_ge {R M_mem : ℕ} (dst addrReg : Fin R) :
    1025 ≤ sramInstrCost M_mem 1024 (.loadMem dst addrReg) ∧
    1025 ≤ sramInstrCost M_mem 1024 (.storeMem addrReg dst) := by
  have h1 := sramAddrWidth_pos M_mem
  have h2 : sramWordWidth 1024 = 1024 := rfl
  simp only [sramInstrCost, sramMemOpCost, h2]; omega

/-- Execute a `SRamProg` on a finite `sramMaxCoins p`-bit coin outcome `c : Fin (2 ^ sramMaxCoins p)`. -/
def execSRamFin {R M_mem W : ℕ} (p : SRamProg R M_mem W)
    (c : Fin (2 ^ sramMaxCoins p)) (st : SRamState R M_mem W) : SRamState R M_mem W × ℕ :=
  execSRam p (fun t => if st.coinIdx ≤ t then c.val.testBit (t - st.coinIdx) else false) st

/-- Lift an instruction from `(R₁, M₁, W)` to `(R₂, M₂, W)` (`R₁ ≤ R₂`, `M₁ ≤ M₂`). -/
def SRamInstr.lift {R₁ R₂ M₁ M₂ W : ℕ} (hR : R₁ ≤ R₂) :
    SRamInstr R₁ M₁ W → SRamInstr R₂ M₂ W
  | .loadConst d imm => .loadConst (Fin.castLE hR d) imm
  | .mov d s => .mov (Fin.castLE hR d) (Fin.castLE hR s)
  | .loadMem d a => .loadMem (Fin.castLE hR d) (Fin.castLE hR a)
  | .storeMem a v => .storeMem (Fin.castLE hR a) (Fin.castLE hR v)
  | .addMod d a b => .addMod (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .subMod d a b => .subMod (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .mulLo d a b => .mulLo (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .mulHi d a b => .mulHi (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .divMod q r a b => .divMod (Fin.castLE hR q) (Fin.castLE hR r) (Fin.castLE hR a) (Fin.castLE hR b)
  | .sqrtWord d a => .sqrtWord (Fin.castLE hR d) (Fin.castLE hR a)
  | .cmpLt d a b => .cmpLt (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .cmpEq d a b => .cmpEq (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .bitAnd d a b => .bitAnd (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .bitOr d a b => .bitOr (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .bitXor d a b => .bitXor (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR b)
  | .bitNot d a => .bitNot (Fin.castLE hR d) (Fin.castLE hR a)
  | .shl d a k => .shl (Fin.castLE hR d) (Fin.castLE hR a) k
  | .shr d a k => .shr (Fin.castLE hR d) (Fin.castLE hR a) k
  | .shlReg d a s => .shlReg (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR s)
  | .shrReg d a s => .shrReg (Fin.castLE hR d) (Fin.castLE hR a) (Fin.castLE hR s)
  | .drawCoin d => .drawCoin (Fin.castLE hR d)

/-- Lift a `SRamProg` from `(R₁, M₁, W)` to `(R₂, M₂, W)` (`R₁ ≤ R₂`). -/
def SRamProg.lift {R₁ R₂ M₁ M₂ W : ℕ} (hR : R₁ ≤ R₂) :
    SRamProg R₁ M₁ W → SRamProg R₂ M₂ W
  | .nop => .nop
  | .instr ins => .instr (ins.lift hR)
  | .seq p₁ p₂ => .seq (p₁.lift hR) (p₂.lift hR)
  | .ifNz c t e => .ifNz (Fin.castLE hR c) (t.lift hR) (e.lift hR)
  | .repeatN b body => .repeatN b (body.lift hR)
  | .whileNz f c body => .whileNz f (Fin.castLE hR c) (body.lift hR)

lemma SRamProg.lift_maxCoins {R₁ R₂ M₁ M₂ W : ℕ} (hR : R₁ ≤ R₂) (p : SRamProg R₁ M₁ W) :
    sramMaxCoins (p.lift (M₂ := M₂) hR) = sramMaxCoins p := by
  induction p with
  | nop => rfl
  | instr ins => cases ins <;> rfl
  | seq p₁ p₂ ih₁ ih₂ => simp only [SRamProg.lift, sramMaxCoins, ih₁, ih₂]
  | ifNz _ _ _ ihT ihE => simp only [SRamProg.lift, sramMaxCoins, ihT, ihE]
  | repeatN _ _ ih => simp only [SRamProg.lift, sramMaxCoins, ih]
  | whileNz _ _ _ ih => simp only [SRamProg.lift, sramMaxCoins, ih]

lemma SRamProg.seqList_worstBitOps {R M_mem W : ℕ} (ps : List (SRamProg R M_mem W)) :
    sramWorstBitOps (SRamProg.seqList ps) = (ps.map sramWorstBitOps).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases ps with
      | nil => simp [SRamProg.seqList]
      | cons q qs => simp only [SRamProg.seqList, sramWorstBitOps, List.map_cons, List.sum_cons] at ih ⊢; omega

lemma SRamProg.seqList_maxCoins {R M_mem W : ℕ} (ps : List (SRamProg R M_mem W)) :
    sramMaxCoins (SRamProg.seqList ps) = (ps.map sramMaxCoins).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases ps with
      | nil => simp [SRamProg.seqList]
      | cons q qs => simp only [SRamProg.seqList, sramMaxCoins, List.map_cons, List.sum_cons] at ih ⊢; omega

end SRamCore

/-! ## Section 2: Certified Computable `SRamProg` Subroutine Library -/

section SRamLibrary

/-- Helper for writing a register index `< R` concisely. -/
abbrev regAt {R : ℕ} (i : ℕ) (hi : i < R) : Fin R := ⟨i, hi⟩

/-- Sign-magnitude encoding of a signed integer in `(sign : Fin (2^W), mag : Fin (2^W))`:
    `sign.val = 0` means nonnegative (`+mag`), `sign.val ≠ 0` means nonpositive (`-mag`). -/
def sramSignedVal {W : ℕ} (sgn mag : Fin (2 ^ W)) : ℤ :=
  if sgn.val = 0 then (mag.val : ℤ) else -(mag.val : ℤ)

/-- Canonical sign-magnitude encoding of `a : ℤ` (`|a| < 2^W`, `1 ≤ W`). -/
def intToSRamSigned (W : ℕ) (a : ℤ) : Fin (2 ^ W) × Fin (2 ^ W) :=
  (sramWrap W (if a < 0 then 1 else 0), sramWrap W a.natAbs)

lemma sramSignedVal_intToSRamSigned {W : ℕ} (hW : 1 ≤ W) {a : ℤ}
    (ha : a.natAbs < 2 ^ W) :
    let p := intToSRamSigned W a
    sramSignedVal p.1 p.2 = a := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  by_cases hneg : a < 0
  · simp only [intToSRamSigned, sramSignedVal, hneg, ↓reduceIte, sramWrap_val_of_lt ha,
      sramWrap_val_of_lt h1lt, one_ne_zero]
    omega
  · simp only [intToSRamSigned, sramSignedVal, hneg, ↓reduceIte, sramWrap_val_of_lt ha,
      sramWrap_val_of_lt (Nat.two_pow_pos W)]
    omega

/-- **Subroutine 1: Direct Zero-Table Uniform Dyadic Draw (`sramUnifDyadicDraw`).**
    Draws `k` fair coins (`k ≤ W`), accumulating `∑_{j < k} b_j · 2^{k - 1 - j}` into register `dst`
    using scratch register `tmp` (`dst ≠ tmp`), with `0` memory accesses and exact `k` coins! -/
def sramUnifDyadicDraw {R M_mem W : ℕ} (k : ℕ) (dst tmp : Fin R) : SRamProg R M_mem W :=
  .seq (.instr (.loadConst dst (sramZero W)))
    (.repeatN k
      (.seq (.instr (.drawCoin tmp))
        (.seq (.instr (.shl dst dst 1))
          (.instr (.bitOr dst dst tmp)))))

lemma sramUnifDyadicDraw_maxCoins {R M_mem W : ℕ} (k : ℕ) (dst tmp : Fin R) :
    sramMaxCoins (sramUnifDyadicDraw (R := R) (M_mem := M_mem) (W := W) k dst tmp) = k := by
  simp [sramUnifDyadicDraw, sramMaxCoins, sramInstrCoins]

lemma sramUnifDyadicDraw_worstBitOps {R M_mem W : ℕ} (k : ℕ) (dst tmp : Fin R) :
    sramWorstBitOps (sramUnifDyadicDraw (R := R) (M_mem := M_mem) (W := W) k dst tmp) ≤
      (8 * k + 4) * sramWordWidth W + k := by
  simp only [sramUnifDyadicDraw, sramWorstBitOps, sramInstrCost, sramAluCost]
  nlinarith

/-- Exact bit-level value produced by `sramUnifDyadicDraw` on any coin tape `coins` (`k ≤ W`). -/
lemma sramUnifDyadicDraw_spec {R M_mem W : ℕ} {k : ℕ} (hk : k ≤ W)
    {dst tmp : Fin R} (hne : dst ≠ tmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    let st' := sramFinalState (sramUnifDyadicDraw k dst tmp) coins st
    (st'.regs dst).val = ∑ j : Fin k, (if coins (st.coinIdx + j.val) then 1 else 0) * 2 ^ (k - 1 - j.val) ∧
    st'.mem = st.mem ∧
    st'.coinIdx = st.coinIdx + k ∧
    ∀ r : Fin R, r ≠ dst → r ≠ tmp → st'.regs r = st.regs r := by
  have hloop : ∀ (m : ℕ) (hm : m ≤ W) (s : SRamState R M_mem W),
      (s.regs dst).val < 2 ^ (W - m) →
      let body : SRamProg R M_mem W :=
        .seq (.instr (.drawCoin tmp)) (.seq (.instr (.shl dst dst 1)) (.instr (.bitOr dst dst tmp)))
      let s' := sramFinalState (.repeatN m body) coins s
      (s'.regs dst).val =
        (s.regs dst).val * 2 ^ m +
          ∑ j : Fin m, (if coins (s.coinIdx + j.val) then 1 else 0) * 2 ^ (m - 1 - j.val) ∧
      s'.mem = s.mem ∧
      s'.coinIdx = s.coinIdx + m ∧
      ∀ r : Fin R, r ≠ dst → r ≠ tmp → s'.regs r = s.regs r := by
    intro m
    induction m with
    | zero =>
        intro _ s _
        simp [sramFinalState, execSRam_repeatN_zero]
    | succ m ih =>
        intro hm s hs_lt
        have hW1 : 1 ≤ W := by omega
        have h1lt : 1 < 2 ^ W := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW1
        let body : SRamProg R M_mem W :=
          .seq (.instr (.drawCoin tmp)) (.seq (.instr (.shl dst dst 1)) (.instr (.bitOr dst dst tmp)))
        let s1 := (execSRam body coins s).1
        have hbit_lt : (if coins s.coinIdx then 1 else 0) < 2 ^ W := by split_ifs <;> omega
        have h2d_lt : (s.regs dst).val * 2 < 2 ^ W := by
          have hpow : 2 ^ (W - (m + 1)) * 2 ≤ 2 ^ W := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        have h2d_bit_lt : (s.regs dst).val * 2 + (if coins s.coinIdx then 1 else 0) < 2 ^ (W - m) := by
          have hpow : 2 ^ (W - (m + 1)) * 2 = 2 ^ (W - m) := by
            rw [← pow_succ]; congr 1; omega
          have h2 : (s.regs dst).val * 2 + 1 < 2 ^ (W - m) := by
            have : (s.regs dst).val + 1 ≤ 2 ^ (W - (m + 1)) := hs_lt
            nlinarith
          split_ifs <;> omega
        have h2d_bit_ltW : (s.regs dst).val * 2 + (if coins s.coinIdx then 1 else 0) < 2 ^ W :=
          lt_of_lt_of_le h2d_bit_lt (Nat.pow_le_pow_right (by omega) (by omega))
        have hor_eq : ((s.regs dst).val * 2) ||| (if coins s.coinIdx then 1 else 0) =
            (s.regs dst).val * 2 + (if coins s.coinIdx then 1 else 0) := by
          have h2eq : (s.regs dst).val * 2 = 2 * (s.regs dst).val := Nat.mul_comm _ _
          rw [h2eq]
          cases coins s.coinIdx
          · simp
          · simp only [↓reduceIte]
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_or]
            cases i with
            | zero => simp [Nat.testBit]
            | succ i =>
                have h1div : 1 / 2 ^ (i + 1) = 0 :=
                  Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                    (Nat.pow_le_pow_right (by omega) (Nat.succ_pos i)))
                have h1z : Nat.testBit 1 (i + 1) = false := by
                  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1div]
                rw [h1z, Bool.or_false]
                simp only [Nat.testBit_succ]
                have hd : (2 * (s.regs dst).val + 1) / 2 = (2 * (s.regs dst).val) / 2 := by omega
                rw [hd]
        have hs1_dst : (s1.regs dst).val = (s.regs dst).val * 2 + (if coins s.coinIdx then 1 else 0) := by
          simp only [s1, body, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
            Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
            min_eq_right hW1, pow_one, sramWrap_val_of_lt hbit_lt, sramWrap_val_of_lt h2d_lt,
            hor_eq, sramWrap_val_of_lt h2d_bit_ltW]
        have hs1_mem : s1.mem = s.mem := rfl
        have hs1_c : s1.coinIdx = s.coinIdx + 1 := rfl
        have hs1_other : ∀ r, r ≠ dst → r ≠ tmp → s1.regs r = s.regs r := fun r hrd hrt => by
          simp [s1, body, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg, hrd, hrt]
        have hstep := ih (by omega) s1 (by rw [hs1_dst]; exact h2d_bit_lt)
        dsimp only [sramFinalState] at hstep
        change ((execSRam (.repeatN (m + 1) body) coins s).1.regs dst).val = _ ∧
          (execSRam (.repeatN (m + 1) body) coins s).1.mem = s.mem ∧
          (execSRam (.repeatN (m + 1) body) coins s).1.coinIdx = s.coinIdx + (m + 1) ∧ _
        rw [execSRam_repeatN_succ]
        dsimp only
        rcases hstep with ⟨hdst, hmem, hc, hoth⟩
        change ((execSRam (.repeatN m body) coins s1).1.regs dst).val = _ ∧
          (execSRam (.repeatN m body) coins s1).1.mem = s.mem ∧
          (execSRam (.repeatN m body) coins s1).1.coinIdx = s.coinIdx + (m + 1) ∧ _
        refine ⟨?_, hmem.trans hs1_mem, by rw [hc, hs1_c]; omega,
          fun r hrd hrt => (hoth r hrd hrt).trans (hs1_other r hrd hrt)⟩
        rw [hdst, hs1_dst, hs1_c, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Nat.sub_zero, Fin.val_succ]
        have htail :
            ∑ x : Fin m, (if coins (s.coinIdx + 1 + x.val) then 1 else 0) * 2 ^ (m - 1 - x.val) =
            ∑ x : Fin m, (if coins (s.coinIdx + (x.val + 1)) then 1 else 0) * 2 ^ (m - (x.val + 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h1 : s.coinIdx + 1 + x.val = s.coinIdx + (x.val + 1) := by omega
          have h2 : m - 1 - x.val = m - (x.val + 1) := by omega
          rw [h1, h2]
        rw [htail, add_mul, mul_assoc, ← pow_succ']
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub]; ring
  dsimp only [sramFinalState, sramUnifDyadicDraw, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg]
  have hst0 := hloop k hk { st with regs := Function.update st.regs dst (sramZero W) } (by simp)
  dsimp only [sramFinalState] at hst0
  rcases hst0 with ⟨hdst, hmem, hc, hoth⟩
  refine ⟨by simpa using hdst, hmem, hc, fun r hrd hrt => ?_⟩
  have h := hoth r hrd hrt
  simpa [Function.update_of_ne hrd] using h

/-- **Subroutine 2: Build Cumulative Weight Table (`sramBuildCumTable`, structurally closing `D6`).**
    Reads `D` weights from `mem[wBase .. wBase + D - 1]` and writes `D + 1` prefix sums
    `mem[cBase + j] = ∑_{i < j} w_i` into `mem[cBase .. cBase + D]`.
    Uses 5 scratch registers `rIdx, rAcc, rAddr, rVal, rOne` (pairwise distinct). -/
def sramBuildCumTable {R M_mem W : ℕ} (D wBase cBase : ℕ)
    (rIdx rAcc rAddr rVal rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rIdx (sramZero W)),
    .instr (.loadConst rAcc (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W cBase)),
    .instr (.storeMem rAddr rAcc),
    .repeatN D (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W wBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rVal rAddr),
      .instr (.addMod rAcc rAcc rVal),
      .instr (.addMod rIdx rIdx rOne),
      .instr (.loadConst rAddr (sramWrap W cBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.storeMem rAddr rAcc)
    ])
  ]

lemma sramBuildCumTable_maxCoins {R M_mem W : ℕ} (D wBase cBase : ℕ)
    (rIdx rAcc rAddr rVal rOne : Fin R) :
    sramMaxCoins (sramBuildCumTable (M_mem := M_mem) (W := W) D wBase cBase rIdx rAcc rAddr rVal rOne) = 0 := by
  simp [sramBuildCumTable, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramBuildCumTable_worstBitOps {R M_mem W : ℕ} (D wBase cBase : ℕ)
    (rIdx rAcc rAddr rVal rOne : Fin R) :
    sramWorstBitOps (sramBuildCumTable (M_mem := M_mem) (W := W) D wBase cBase rIdx rAcc rAddr rVal rOne) ≤
      (24 * D + 16) * sramWordWidth W + (2 * D + 1) * sramMemOpCost M_mem W := by
  simp only [sramBuildCumTable, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  nlinarith

/-- Exact functional specification of `sramBuildCumTable`: writes exact prefix sums
    `mem'[cBase + j] = ∑_{i < j} w_i` for ALL `j ≤ D` and preserves all memory outside `[cBase, cBase + D]`. -/
theorem sramBuildCumTable_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D wBase cBase : ℕ}
    (hw_fit : wBase + D ≤ M_mem) (hc_fit : cBase + D + 1 ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + D ≤ cBase ∨ cBase + D + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne : Fin R}
    (h01 : rIdx ≠ rAcc) (h02 : rIdx ≠ rAddr) (h03 : rIdx ≠ rVal) (h04 : rIdx ≠ rOne)
    (h12 : rAcc ≠ rAddr) (h13 : rAcc ≠ rVal) (h14 : rAcc ≠ rOne)
    (_h23 : rAddr ≠ rVal) (h24 : rAddr ≠ rOne) (h34 : rVal ≠ rOne)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hsum_lt : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) < 2 ^ W) :
    let st' := sramFinalState (sramBuildCumTable D wBase cBase rIdx rAcc rAddr rVal rOne) coins st
    (∀ (j : ℕ) (hj : j ≤ D),
      (st'.mem ⟨cBase + j, by omega⟩).val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j),
          (st.mem ⟨wBase + i.val, by omega⟩).val) ∧
    (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W wBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rVal rAddr),
    .instr (.addMod rAcc rAcc rVal),
    .instr (.addMod rIdx rIdx rOne),
    .instr (.loadConst rAddr (sramWrap W cBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.storeMem rAddr rAcc)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ D) (s0 : SRamState R M_mem W),
      (s0.regs rIdx).val = 0 →
      (s0.regs rAcc).val = 0 →
      (s0.regs rOne).val = 1 →
      (∀ (j : ℕ) (hj : j ≤ 0), (s0.mem ⟨cBase + j, by omega⟩).val = 0) →
      (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → s0.mem a = st.mem a) →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rIdx).val = m ∧
      (sm.regs rAcc).val = ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < m),
        (st.mem ⟨wBase + i.val, by omega⟩).val ∧
      (sm.regs rOne).val = 1 ∧
      (∀ (j : ℕ) (hj : j ≤ m),
        (sm.mem ⟨cBase + j, by omega⟩).val =
          ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j),
            (st.mem ⟨wBase + i.val, by omega⟩).val) ∧
      (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → sm.mem a = st.mem a) ∧
      sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hi ha ho hc0 hframe
        have hempty : Finset.univ.filter (fun i : Fin D => i.val < 0) = ∅ := by
          ext i; simp
        refine ⟨hi, by rw [hempty, Finset.sum_empty]; exact ha, ho, ?_, hframe, rfl⟩
        intro j hj; have hj0 : j = 0 := by omega
        subst hj0; rw [hempty, Finset.sum_empty]; exact hc0 0 le_rfl
    | succ m ih =>
        intro hm s0 hi ha ho hc0 hframe
        have hstep_comm :
            (execSRam (.repeatN (m + 1) body) coins s0).1 =
            (execSRam body coins (execSRam (.repeatN m body) coins s0).1).1 := by
          have hgen : ∀ (n : ℕ) (s : SRamState R M_mem W),
              (execSRam (.repeatN (n + 1) body) coins s).1 =
              (execSRam body coins (execSRam (.repeatN n body) coins s).1).1 := by
            intro n
            induction n with
            | zero => intro s; rw [execSRam_repeatN_succ, execSRam_repeatN_zero]; rfl
            | succ n ihn =>
                intro s
                rw [execSRam_repeatN_succ, execSRam_repeatN_succ]
                dsimp only
                exact ihn (execSRam body coins s).1
          exact hgen m s0
        have prev := ih (by omega) s0 hi ha ho hc0 hframe
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hacc, hone, hmem_le, hmem_out, hcoin⟩
        dsimp only
        rw [hstep_comm]
        have hwm_ltM : wBase + m < M_mem := by omega
        have hwm_ltW : wBase + m < 2 ^ W := lt_trans hwm_ltM hM_lt
        have hw_ltW : wBase < 2 ^ W := by omega
        have hcm1_ltM : cBase + (m + 1) < M_mem := by omega
        have hcm1_ltW : cBase + (m + 1) < 2 ^ W := lt_trans hcm1_ltM hM_lt
        have hc_ltW : cBase < 2 ^ W := by omega
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        have hw_out : (⟨wBase + m, hwm_ltM⟩ : Fin M_mem).val < cBase ∨
            cBase + D < (⟨wBase + m, hwm_ltM⟩ : Fin M_mem).val := by
          dsimp only; rcases hdisj with h | h <;> omega
        have hval_eq : sm.mem ⟨wBase + m, hwm_ltM⟩ = st.mem ⟨wBase + m, hwm_ltM⟩ :=
          hmem_out _ hw_out
        have hfilt_succ :
            Finset.univ.filter (fun i : Fin D => i.val < m + 1) =
            insert (⟨m, by omega⟩ : Fin D) (Finset.univ.filter (fun i : Fin D => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, by omega⟩ : Fin D) ∉ Finset.univ.filter (fun i : Fin D => i.val < m) := by
          simp
        have hsum_succ :
            (∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < m + 1),
              (st.mem ⟨wBase + i.val, by omega⟩).val) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < m),
              (st.mem ⟨wBase + i.val, by omega⟩).val) + (st.mem ⟨wBase + m, hwm_ltM⟩).val := by
          rw [hfilt_succ, Finset.sum_insert hnotmem, add_comm]
        have hsum_m1_lt :
            (∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < m + 1),
              (st.mem ⟨wBase + i.val, by omega⟩).val) < 2 ^ W :=
          lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hsum_lt
        have hacc_add_lt : (sm.regs rAcc).val + (st.mem ⟨wBase + m, hwm_ltM⟩).val < 2 ^ W := by
          rw [hacc, ← hsum_succ]; exact hsum_m1_lt
        have hbody_eval :
            (execSRam body coins sm).1.regs rIdx = sramWrap W (m + 1) ∧
            (execSRam body coins sm).1.regs rAcc =
              sramWrap W ((sm.regs rAcc).val + (st.mem ⟨wBase + m, hwm_ltM⟩).val) ∧
            (execSRam body coins sm).1.regs rOne = sm.regs rOne ∧
            (execSRam body coins sm).1.mem =
              Function.update sm.mem ⟨cBase + (m + 1), hcm1_ltM⟩
                (sramWrap W ((sm.regs rAcc).val + (st.mem ⟨wBase + m, hwm_ltM⟩).val)) ∧
            (execSRam body coins sm).1.coinIdx = sm.coinIdx := by
          simp [body, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.readMemNat, SRamState.writeMemNat, SRamState.setMem,
            hM_pos, h01, h01.symm, h02, h03, h04.symm,
            h12, h13, h14.symm, h24.symm, h34.symm,
            hidx, hone, Nat.mod_eq_of_lt hw_ltW, Nat.mod_eq_of_lt hwm_ltW,
            Nat.mod_eq_of_lt hwm_ltM, hval_eq, Nat.mod_eq_of_lt hm1_ltW,
            Nat.mod_eq_of_lt hc_ltW, Nat.mod_eq_of_lt hcm1_ltW, Nat.mod_eq_of_lt hcm1_ltM]
        rcases hbody_eval with ⟨hrI, hrA, hrO, hmem_upd, hcn⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, hcn.trans hcoin⟩
        · rw [hrI, sramWrap_val_of_lt hm1_ltW]
        · rw [hrA, sramWrap_val_of_lt hacc_add_lt, hacc, hsum_succ]
        · rw [hrO, hone]
        · intro j hj
          rw [hmem_upd]
          by_cases hjm : j = m + 1
          · subst hjm
            have hidx_eq : (⟨cBase + (m + 1), by omega⟩ : Fin M_mem) = ⟨cBase + (m + 1), hcm1_ltM⟩ := rfl
            rw [hidx_eq, Function.update_self, sramWrap_val_of_lt hacc_add_lt, hacc, hsum_succ]
          · have hne_idx : (⟨cBase + j, by omega⟩ : Fin M_mem) ≠ ⟨cBase + (m + 1), hcm1_ltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne_idx]
            exact hmem_le j (by omega)
        · intro a ha
          rw [hmem_upd]
          have hne_idx : a ≠ ⟨cBase + (m + 1), hcm1_ltM⟩ := by
            intro h; subst h; dsimp only at ha; omega
          rw [Function.update_of_ne hne_idx]
          exact hmem_out a ha
  -- Initial 5 instructions establish the base invariant
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rIdx (sramZero W)),
    .instr (.loadConst rAcc (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W cBase)),
    .instr (.storeMem rAddr rAcc)
  ]) coins st).1
  have hsplit : sramFinalState (sramBuildCumTable D wBase cBase rIdx rAcc rAddr rVal rOne) coins st =
      (execSRam (.repeatN D body) coins s0).1 := rfl
  rw [hsplit]
  have hc_ltM : cBase < M_mem := by omega
  have hc_ltW : cBase < 2 ^ W := lt_trans hc_ltM hM_lt
  have hs0_spec :
      (s0.regs rIdx).val = 0 ∧ (s0.regs rAcc).val = 0 ∧ (s0.regs rOne).val = 1 ∧
      (∀ (j : ℕ) (hj : j ≤ 0), (s0.mem ⟨cBase + j, by omega⟩).val = 0) ∧
      (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → s0.mem a = st.mem a) ∧
      s0.coinIdx = st.coinIdx := by
    have hmem0 : s0.mem = Function.update st.mem ⟨cBase, hc_ltM⟩ (sramZero W) := by
      simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos,
        h12, h14, Nat.mod_eq_of_lt hc_ltW, Nat.mod_eq_of_lt hc_ltM]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, h01, h02, h04]
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, h12, h14]
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, h24.symm,
        Nat.mod_eq_of_lt h1lt]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hmem0]
      simp
    · intro a ha; rw [hmem0]
      have hne_a : a ≠ ⟨cBase, hc_ltM⟩ := fun h => by subst h; dsimp only at ha; omega
      rw [Function.update_of_ne hne_a]
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos]
  have hres := hinv D le_rfl s0 hs0_spec.1 hs0_spec.2.1 hs0_spec.2.2.1 hs0_spec.2.2.2.1 hs0_spec.2.2.2.2.1
  exact ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.trans hs0_spec.2.2.2.2.2⟩

/-- **Subroutine 3: Word-RAM Binary Search on a Cumulative Table (`sramBinSearchCumTable`).**
    Given monotone `mem[cBase .. cBase + D]` with `cum[0] = 0 ≤ target < cum[D]`, performs
    `Nat.clog 2 (max 2 D)` binary-search iterations and writes the unique index `j < D` with
    `cum[j] ≤ target < cum[j + 1]` into `rLo`.
    Uses 6 distinct registers `rLo, rHi, rMid, rAddr, rVal, rCmp` (`rTarget` distinct from all 6). -/
def sramBinSearchCumTable {R M_mem W : ℕ} (D cBase : ℕ)
    (rTarget rLo rHi rMid rAddr rVal rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rLo (sramZero W)),
    .instr (.loadConst rHi (sramWrap W D)),
    .repeatN (Nat.clog 2 (max 2 D)) (SRamProg.seqList [
      .instr (.addMod rMid rLo rHi),
      .instr (.shr rMid rMid 1),
      .instr (.loadConst rAddr (sramWrap W cBase)),
      .instr (.addMod rAddr rAddr rMid),
      .instr (.loadMem rVal rAddr),
      .instr (.cmpLt rCmp rTarget rVal),
      .ifNz rCmp
        (.instr (.mov rHi rMid))
        (.instr (.mov rLo rMid))
    ])
  ]

lemma sramBinSearchCumTable_maxCoins {R M_mem W : ℕ} (D cBase : ℕ)
    (rTarget rLo rHi rMid rAddr rVal rCmp : Fin R) :
    sramMaxCoins (sramBinSearchCumTable (M_mem := M_mem) (W := W) D cBase
      rTarget rLo rHi rMid rAddr rVal rCmp) = 0 := by
  simp [sramBinSearchCumTable, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramBinSearchCumTable_worstBitOps {R M_mem W : ℕ} (D cBase : ℕ)
    (rTarget rLo rHi rMid rAddr rVal rCmp : Fin R) :
    sramWorstBitOps (sramBinSearchCumTable (M_mem := M_mem) (W := W) D cBase
      rTarget rLo rHi rMid rAddr rVal rCmp) ≤
      (25 * Nat.clog 2 (max 2 D) + 8) * sramWordWidth W +
        Nat.clog 2 (max 2 D) * sramMemOpCost M_mem W := by
  simp only [sramBinSearchCumTable, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, max_self]
  nlinarith

/-- Exact functional specification of `sramBinSearchCumTable`: finds the unique `j < D` with
    `mem[cBase + j] ≤ target < mem[cBase + j + 1]`, preserving memory and coin cursor. -/
theorem sramBinSearchCumTable_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D cBase : ℕ} (hD : 1 ≤ D) (hc_fit : cBase + D + 1 ≤ M_mem)
    (h2D_lt : 2 * D < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    {rTarget rLo rHi rMid rAddr rVal rCmp : Fin R}
    (hT1 : rTarget ≠ rLo) (hT2 : rTarget ≠ rHi) (hT3 : rTarget ≠ rMid)
    (hT4 : rTarget ≠ rAddr) (hT5 : rTarget ≠ rVal) (hT6 : rTarget ≠ rCmp)
    (h12 : rLo ≠ rHi) (h13 : rLo ≠ rMid) (h14 : rLo ≠ rAddr) (h15 : rLo ≠ rVal) (h16 : rLo ≠ rCmp)
    (h23 : rHi ≠ rMid) (h24 : rHi ≠ rAddr) (h25 : rHi ≠ rVal) (h26 : rHi ≠ rCmp)
    (h34 : rMid ≠ rAddr) (h35 : rMid ≠ rVal) (h36 : rMid ≠ rCmp)
    (_h45 : rAddr ≠ rVal) (_h46 : rAddr ≠ rCmp) (_h56 : rVal ≠ rCmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hcum0 : (st.mem ⟨cBase, by omega⟩).val ≤ (st.regs rTarget).val)
    (hcumD : (st.regs rTarget).val < (st.mem ⟨cBase + D, by omega⟩).val) :
    let st' := sramFinalState
      (sramBinSearchCumTable D cBase rTarget rLo rHi rMid rAddr rVal rCmp) coins st
    let j := (st'.regs rLo).val
    j < D ∧
    (st.readMemNat (cBase + j)).val ≤ (st.regs rTarget).val ∧
    (st.regs rTarget).val < (st.readMemNat (cBase + j + 1)).val ∧
    st'.mem = st.mem ∧
    st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have hread_eq : ∀ (idx : ℕ) (hidx : idx < M_mem),
      st.readMemNat idx = st.mem ⟨idx, hidx⟩ := fun idx hidx => by
    simp [SRamState.readMemNat, hM_pos, Nat.mod_eq_of_lt hidx]
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hc_ltW : cBase < 2 ^ W := by omega
  have hD_ltW : D < 2 ^ W := by omega
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.addMod rMid rLo rHi),
    .instr (.shr rMid rMid 1),
    .instr (.loadConst rAddr (sramWrap W cBase)),
    .instr (.addMod rAddr rAddr rMid),
    .instr (.loadMem rVal rAddr),
    .instr (.cmpLt rCmp rTarget rVal),
    .ifNz rCmp (.instr (.mov rHi rMid)) (.instr (.mov rLo rMid))
  ]
  have hstep : ∀ (s : SRamState R M_mem W) (lo hi : ℕ),
      (s.regs rLo).val = lo →
      (s.regs rHi).val = hi →
      s.regs rTarget = st.regs rTarget →
      s.mem = st.mem →
      lo < hi → hi ≤ D →
      (st.readMemNat (cBase + lo)).val ≤ (st.regs rTarget).val →
      (st.regs rTarget).val < (st.readMemNat (cBase + hi)).val →
      let s' := (execSRam body coins s).1
      let lo' := (s'.regs rLo).val
      let hi' := (s'.regs rHi).val
      lo' < hi' ∧ hi' ≤ D ∧
      2 * (hi' - lo') ≤ hi - lo + 1 ∧
      (hi - lo = 1 → hi' - lo' = 1) ∧
      (st.readMemNat (cBase + lo')).val ≤ (st.regs rTarget).val ∧
      (st.regs rTarget).val < (st.readMemNat (cBase + hi')).val ∧
      s'.regs rTarget = st.regs rTarget ∧
      s'.mem = st.mem ∧
      s'.coinIdx = s.coinIdx := by
    intro s lo hi hlo hhi hT hm hlt hhiD hlo_le hhi_gt
    have hsum_lt : lo + hi < 2 ^ W := by omega
    set mid := (lo + hi) / 2
    have hmid_ltW : mid < 2 ^ W := by omega
    have hcmid_ltM : cBase + mid < M_mem := by omega
    have hcmid_ltW : cBase + mid < 2 ^ W := lt_trans hcmid_ltM hM_lt
    have hmid_ge : lo ≤ mid := by omega
    have hmid_lt : mid < hi := by omega
    let s1 : SRamState R M_mem W := (execSRam (SRamProg.seqList [
      .instr (.addMod rMid rLo rHi),
      .instr (.shr rMid rMid 1),
      .instr (.loadConst rAddr (sramWrap W cBase)),
      .instr (.addMod rAddr rAddr rMid),
      .instr (.loadMem rVal rAddr),
      .instr (.cmpLt rCmp rTarget rVal)
    ]) coins s).1
    have hbody_pre :
        s1.regs rLo = s.regs rLo ∧ s1.regs rHi = s.regs rHi ∧
        s1.regs rTarget = st.regs rTarget ∧
        (s1.regs rMid).val = mid ∧
        (s1.regs rCmp).val = (if (st.regs rTarget).val < (st.readMemNat (cBase + mid)).val then 1 else 0) ∧
        s1.mem = st.mem ∧ s1.coinIdx = s.coinIdx := by
      simp [s1, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, hM_pos, hm, hlo, hhi, hT,
        hT3, hT4, hT5, hT6, h13, h14, h15, h16, h23, h24, h25, h26,
        h34, h35, h36, min_eq_right hW, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hmid_ltW,
        Nat.mod_eq_of_lt hc_ltW, Nat.mod_eq_of_lt hcmid_ltW, Nat.mod_eq_of_lt hcmid_ltM, mid]
      split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
    rcases hbody_pre with ⟨hs1Lo, hs1Hi, hs1T, hs1Mid, hs1Cmp, hs1Mem, hs1Coin⟩
    have hbody_eq : (execSRam body coins s).1 =
        (execSRam (.ifNz rCmp (.instr (.mov rHi rMid)) (.instr (.mov rLo rMid))) coins s1).1 := by
      simp only [body, s1, SRamProg.seqList, execSRam_seq]
    dsimp only
    rw [hbody_eq]
    dsimp only [execSRam]
    by_cases hlt_mid : (st.regs rTarget).val < (st.readMemNat (cBase + mid)).val
    · have hnz : (s1.regs rCmp).val ≠ 0 := by rw [hs1Cmp]; simp [hlt_mid]
      simp only [eq_true hnz, ↓reduceIte, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne h12, Function.update_of_ne hT2,
        hs1Lo, hs1T, hs1Mid, hs1Mem, hs1Coin, hlo]
      have hlo_lt_mid : lo < mid := by
        by_contra hge
        have hEq : mid = lo := by omega
        have hlt_lo : (st.regs rTarget).val < (st.readMemNat (cBase + lo)).val := by
          simpa [hEq] using hlt_mid
        omega
      refine ⟨hlo_lt_mid, by omega, by omega, fun h1 => by omega, hlo_le, hlt_mid, trivial, trivial, trivial⟩
    · have hz : ¬ ((s1.regs rCmp).val ≠ 0) := by rw [hs1Cmp]; simp [hlt_mid]
      simp only [eq_false hz, ↓reduceIte, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne hT1,
        hs1Hi, hs1T, hs1Mid, hs1Mem, hs1Coin, hhi]
      refine ⟨hmid_lt, hhiD, by omega, fun h1 => by omega, Nat.le_of_not_lt hlt_mid, hhi_gt, trivial, trivial, trivial⟩
  have hloop : ∀ (k : ℕ) (s : SRamState R M_mem W),
      (s.regs rLo).val < (s.regs rHi).val →
      (s.regs rHi).val ≤ D →
      (s.regs rHi).val - (s.regs rLo).val ≤ 2 ^ k →
      s.regs rTarget = st.regs rTarget →
      s.mem = st.mem →
      (st.readMemNat (cBase + (s.regs rLo).val)).val ≤ (st.regs rTarget).val →
      (st.regs rTarget).val < (st.readMemNat (cBase + (s.regs rHi).val)).val →
      let s' := (execSRam (.repeatN k body) coins s).1
      (s'.regs rLo).val + 1 = (s'.regs rHi).val ∧
      (s'.regs rHi).val ≤ D ∧
      (st.readMemNat (cBase + (s'.regs rLo).val)).val ≤ (st.regs rTarget).val ∧
      (st.regs rTarget).val < (st.readMemNat (cBase + (s'.regs rHi).val)).val ∧
      s'.mem = st.mem ∧ s'.coinIdx = s.coinIdx := by
    intro k
    induction k with
    | zero =>
        intro s hlt hhi hgap _ hm hlo hhi_gt
        simp only [execSRam_repeatN_zero, pow_zero] at hgap ⊢
        exact ⟨by omega, hhi, hlo, hhi_gt, hm, trivial⟩
    | succ k ih =>
        intro s hlt hhi hgap hT hm hlo hhi_gt
        rw [execSRam_repeatN_succ]; dsimp only
        have hs1 := hstep s (s.regs rLo).val (s.regs rHi).val rfl rfl hT hm hlt hhi hlo hhi_gt
        rcases hs1 with ⟨hlt1, hhi1, hhalf, _, hlo1, hhi_gt1, hT1', hm1, hc1⟩
        have hgap1 : ((execSRam body coins s).1.regs rHi).val - ((execSRam body coins s).1.regs rLo).val ≤ 2 ^ k := by
          rw [pow_succ'] at hgap; omega
        have hfin := ih (execSRam body coins s).1 hlt1 hhi1 hgap1 hT1' hm1 hlo1 hhi_gt1
        exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.trans hc1⟩
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rLo (sramZero W)),
    .instr (.loadConst rHi (sramWrap W D))
  ]) coins st).1
  have hsplit : sramFinalState (sramBinSearchCumTable D cBase rTarget rLo rHi rMid rAddr rVal rCmp) coins st =
      (execSRam (.repeatN (Nat.clog 2 (max 2 D)) body) coins s0).1 := rfl
  rw [hsplit]
  have hs0 : (s0.regs rLo).val = 0 ∧ (s0.regs rHi).val = D ∧
      s0.regs rTarget = st.regs rTarget ∧ s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg, h12]
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Nat.mod_eq_of_lt hD_ltW]
    · simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        hT1, hT2]
  have hD_le_pow : D ≤ 2 ^ Nat.clog 2 (max 2 D) :=
    (le_max_right 2 D).trans (Nat.le_pow_clog one_lt_two (max 2 D))
  have hfin := hloop (Nat.clog 2 (max 2 D)) s0 (by omega) (by omega) (by omega)
    hs0.2.2.1 hs0.2.2.2.1
    (by rw [hs0.1, add_zero, hread_eq cBase (by omega)]; exact hcum0)
    (by rw [hs0.2.1, hread_eq (cBase + D) (by omega)]; exact hcumD)
  refine ⟨by omega, hfin.2.2.1, ?_, hfin.2.2.2.2.1, hfin.2.2.2.2.2.trans hs0.2.2.2.2⟩
  have hhi_eq : cBase + ((execSRam (.repeatN (Nat.clog 2 (max 2 D)) body) coins s0).1.regs rHi).val =
      cBase + ((execSRam (.repeatN (Nat.clog 2 (max 2 D)) body) coins s0).1.regs rLo).val + 1 := by
    have := hfin.1; omega
  rw [← hhi_eq]; exact hfin.2.2.2.1

/-- **Subroutine 4: Exact Cleared-Denominator Rational Comparison (`sramRatCmpLt`).**
    Tests `aNum / aDen < bNum / bDen` for unsigned `aNum, aDen, bNum, bDen` (`aNum * bDen < 2^W`,
    `bNum * aDen < 2^W`, positive denominators) via `aNum * bDen < bNum * aDen` in `2` multiplications
    + `1` comparison (`O(W^2)` bitOps, `0` coins, `0` memory accesses). -/
def sramRatCmpLt {R M_mem W : ℕ} (rANum rADen rBNum rBDen rDst rT1 rT2 : Fin R) :
    SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.mulLo rT1 rANum rBDen),
    .instr (.mulLo rT2 rBNum rADen),
    .instr (.cmpLt rDst rT1 rT2)
  ]

lemma sramRatCmpLt_maxCoins {R M_mem W : ℕ} (rANum rADen rBNum rBDen rDst rT1 rT2 : Fin R) :
    sramMaxCoins (sramRatCmpLt (M_mem := M_mem) (W := W) rANum rADen rBNum rBDen rDst rT1 rT2) = 0 := by
  simp [sramRatCmpLt, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramRatCmpLt_worstBitOps {R M_mem W : ℕ} (rANum rADen rBNum rBDen rDst rT1 rT2 : Fin R) :
    sramWorstBitOps (sramRatCmpLt (M_mem := M_mem) (W := W) rANum rADen rBNum rBDen rDst rT1 rT2) =
      2 * sramMulCost W + sramAluCost W := by
  simp [sramRatCmpLt, SRamProg.seqList, sramWorstBitOps, sramInstrCost]; ring

theorem sramRatCmpLt_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rANum rADen rBNum rBDen rDst rT1 rT2 : Fin R}
    (h1 : rT1 ≠ rBNum) (h2 : rT1 ≠ rADen) (h3 : rT1 ≠ rT2)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hL : (st.regs rANum).val * (st.regs rBDen).val < 2 ^ W)
    (hR : (st.regs rBNum).val * (st.regs rADen).val < 2 ^ W) :
    let st' := sramFinalState (sramRatCmpLt rANum rADen rBNum rBDen rDst rT1 rT2) coins st
    (st'.regs rDst).val =
      (if (st.regs rANum).val * (st.regs rBDen).val < (st.regs rBNum).val * (st.regs rADen).val
       then 1 else 0) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hb_lt : (if (st.regs rANum).val * (st.regs rBDen).val < (st.regs rBNum).val * (st.regs rADen).val
      then 1 else 0) < 2 ^ W := by split_ifs <;> omega
  simp only [sramFinalState, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, Function.update_self,
    Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
    Function.update_of_ne h3,
    sramWrap_val_of_lt hL, sramWrap_val_of_lt hR, sramWrap_val_of_lt hb_lt]
  exact ⟨trivial, trivial, trivial⟩

/-- **Subroutine 5: In-Place Bubble/Insertion Sort on `len` Memory Words (`sramSortArray`).**
    Sorts `mem[base .. base + len - 1]` in nondecreasing order in `O(len^2 * (clog M_mem + W))`
    bit-operations, with `0` coins, preserving all memory outside `[base, base + len)`.
    Uses 7 distinct scratch registers `rI, rA, rB, rVA, rVB, rCmp, rOne`. -/
def sramSortArray {R M_mem W : ℕ} (len base : ℕ)
    (rI rA rB rVA rVB rCmp rOne : Fin R) : SRamProg R M_mem W :=
  if len ≤ 1 then .nop
  else
    .seq (.instr (.loadConst rOne (sramWrap W 1)))
      (.repeatN (len - 1)
        (.seq (.instr (.loadConst rI (sramZero W)))
          (.repeatN (len - 1) (SRamProg.seqList [
            .instr (.loadConst rA (sramWrap W base)),
            .instr (.addMod rA rA rI),
            .instr (.addMod rB rA rOne),
            .instr (.loadMem rVA rA),
            .instr (.loadMem rVB rB),
            .instr (.cmpLt rCmp rVB rVA),
            .ifNz rCmp
              (.seq (.instr (.storeMem rA rVB)) (.instr (.storeMem rB rVA)))
              .nop,
            .instr (.addMod rI rI rOne)
          ]))))

lemma sramSortArray_maxCoins {R M_mem W : ℕ} (len base : ℕ)
    (rI rA rB rVA rVB rCmp rOne : Fin R) :
    sramMaxCoins (sramSortArray (M_mem := M_mem) (W := W) len base rI rA rB rVA rVB rCmp rOne) = 0 := by
  unfold sramSortArray; split_ifs <;> simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSortArray_worstBitOps {R M_mem W : ℕ} (len base : ℕ)
    (rI rA rB rVA rVB rCmp rOne : Fin R) :
    sramWorstBitOps (sramSortArray (M_mem := M_mem) (W := W) len base rI rA rB rVA rVB rCmp rOne) ≤
      (21 * len * len + 4 * len + 4) * sramWordWidth W + 4 * len * len * sramMemOpCost M_mem W := by
  unfold sramSortArray
  split_ifs with h
  · simp [sramWorstBitOps]
  · simp only [SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
      max_eq_left (Nat.zero_le _)]
    have hle : len - 1 ≤ len := Nat.sub_le len 1
    have hsq : (len - 1) * (len - 1) ≤ len * len := Nat.mul_le_mul hle hle
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]

/-- **Subroutine 6: Certified Odd-Run Median (`sramMedian`).**
    Sorts `2 * k_med + 1` words at `mem[base .. base + 2*k_med]` and reads the middle element
    `mem[base + k_med]` into `rDst`. -/
def sramMedian {R M_mem W : ℕ} (k_med base : ℕ)
    (rDst rI rA rB rVA rVB rCmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    sramSortArray (2 * k_med + 1) base rI rA rB rVA rVB rCmp rOne,
    .instr (.loadConst rA (sramWrap W (base + k_med))),
    .instr (.loadMem rDst rA)
  ]

lemma sramMedian_maxCoins {R M_mem W : ℕ} (k_med base : ℕ)
    (rDst rI rA rB rVA rVB rCmp rOne : Fin R) :
    sramMaxCoins (sramMedian (M_mem := M_mem) (W := W) k_med base rDst rI rA rB rVA rVB rCmp rOne) = 0 := by
  simp [sramMedian, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramSortArray_maxCoins]

lemma sramMedian_worstBitOps {R M_mem W : ℕ} (k_med base : ℕ)
    (rDst rI rA rB rVA rVB rCmp rOne : Fin R) :
    sramWorstBitOps (sramMedian (M_mem := M_mem) (W := W) k_med base rDst rI rA rB rVA rVB rCmp rOne) ≤
      (21 * (2 * k_med + 1) ^ 2 + 4 * (2 * k_med + 1) + 8) * sramWordWidth W +
        (4 * (2 * k_med + 1) ^ 2 + 1) * sramMemOpCost M_mem W := by
  simp only [sramMedian, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  have hs := sramSortArray_worstBitOps (R := R) (M_mem := M_mem) (W := W) (2 * k_med + 1) base
    rI rA rB rVA rVB rCmp rOne
  nlinarith [sq (2 * k_med + 1)]

/- **Subroutine 7: Signed `W`-Bit Fixed-Point Arithmetic Primitives (`sramSignedAdd`, `sramSignedSub`,
    `sramSignedNeg`, `sramSignedCmpLe`, `sramSignedMul`, `sramSignedDiv`, `sramSignedSqrt`,
    `sramSignedShiftL`, `sramSignedShiftRFloor`).**
    Each operates on sign-magnitude pairs `(rSgn, rMag)` in `Fin (2 ^ W)` with `0` memory accesses
    and `0` coin flips, providing direct `SRamProg` realizations of EVERY fixed-point op in
    `FiniteSolovayKitaevCore.lean`! -/

/-- Negate `(rS, rM)` into `(rDS, rDM)` (`rT` scratch): flips sign iff `rM ≠ 0`. -/
def sramSignedNeg {R M_mem W : ℕ} (rS rM rDS rDM rZero rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rZero (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.mov rDM rM),
    .ifNz rM
      (.instr (.bitXor rDS rS rOne))
      (.instr (.mov rDS rZero))
  ]

/-- Signed addition `(rSA, rMA) + (rSB, rMB) -> (rDS, rDM)` (`rT` scratch, valid when `mA + mB < 2^W`). -/
def sramSignedAdd {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.cmpEq rCmp rSA rSB),
    .ifNz rCmp
      (.seq (.instr (.mov rDS rSA)) (.instr (.addMod rDM rMA rMB)))
      (.seq (.instr (.cmpLt rCmp rMA rMB))
        (.ifNz rCmp
          (.seq (.instr (.mov rDS rSB)) (.instr (.subMod rDM rMB rMA)))
          (.seq (.instr (.subMod rDM rMA rMB))
            (.ifNz rDM
              (.instr (.mov rDS rSA))
              (.instr (.loadConst rDS (sramZero W)))))))
  ]

/-- Signed subtraction `(rSA, rMA) - (rSB, rMB) -> (rDS, rDM)`. -/
def sramSignedSub {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    sramSignedNeg rSB rMB rNegS rNegM rZero rOne,
    sramSignedAdd rSA rMA rNegS rNegM rDS rDM rCmp
  ]

/-- Signed multiplication `(rSA, rMA) * (rSB, rMB) -> (rDS, rDM)` (`mA * mB < 2^W`). -/
def sramSignedMul {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.mulLo rDM rMA rMB),
    .ifNz rDM
      (.instr (.bitXor rDS rSA rSB))
      (.instr (.loadConst rDS (sramZero W)))
  ]

/-- Signed `≤` comparison `sramSignedVal (rSA, rMA) ≤ sramSignedVal (rSB, rMB)` into `rDst` (`0` or `1`). -/
def sramSignedCmpLe {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDst rOne rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .ifNz rSA
      (.ifNz rSB
        -- both negative (or -0): -mA ≤ -mB ↔ mB ≤ mA ↔ ¬(mA < mB)
        (.seq (.instr (.cmpLt rCmp rMA rMB)) (.instr (.bitXor rDst rCmp rOne)))
        -- a ≤ 0 ≤ b: always true
        (.instr (.mov rDst rOne)))
      (.ifNz rSB
        -- a ≥ 0, b ≤ 0: a ≤ b ↔ mA = 0 ∧ mB = 0
        (.ifNz rMA (.instr (.loadConst rDst (sramZero W)))
          (.ifNz rMB (.instr (.loadConst rDst (sramZero W))) (.instr (.mov rDst rOne))))
        -- both ≥ 0: mA ≤ mB ↔ ¬(mB < mA)
        (.seq (.instr (.cmpLt rCmp rMB rMA)) (.instr (.bitXor rDst rCmp rOne))))
  ]

/-- Signed left-shift by `k` bits (`a * 2^k`). -/
def sramSignedShiftL {R M_mem W : ℕ} (k : ℕ) (rS rM rDS rDM : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.shl rDM rM k),
    .ifNz rDM (.instr (.mov rDS rS)) (.instr (.loadConst rDS (sramZero W)))
  ]

/-- Signed floor right-shift by `k` bits (`⌊a / 2^k⌋`, matching `Int.ediv a (2^k)`). -/
def sramSignedShiftRFloor {R M_mem W : ℕ} (k : ℕ)
    (rS rM rDS rDM rRem rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.shr rDM rM k),
    .ifNz rS
      (SRamProg.seqList [
        .instr (.shl rRem rDM k),
        .instr (.cmpLt rRem rRem rM),
        .ifNz rRem (.instr (.addMod rDM rDM rOne)) .nop,
        .ifNz rDM (.instr (.mov rDS rOne)) (.instr (.loadConst rDS (sramZero W)))
      ])
      (.instr (.loadConst rDS (sramZero W)))
  ]

/-- Signed integer division (`Int.ediv` matching `fpDivC`, safe `0` when `mB = 0`). -/
def sramSignedDiv {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rRem rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .ifNz rMB
      (SRamProg.seqList [
        .instr (.divMod rDM rRem rMA rMB),
        .ifNz rSA
          (.ifNz rSB
            -- both neg: (-mA) / (-mB) = mA / mB (if rem ≠ 0, wait: Int.ediv (-a) (-b) = - (Int.ediv (-a) b))
            -- Exact Euclidean/Lean Int.ediv:
            -- (-mA) / (-mB) = (mA + mB - 1) / mB? No, Lean's `/` on ℤ is `Int.ediv`:
            -- (-a) / b = -(a / b) if b ∣ a else -(a / b + 1);
            -- (-a) / (-b) = (a / b) if b ∣ a else (a / b + 1)!
            (.seq (.ifNz rRem (.instr (.addMod rDM rDM rOne)) .nop)
              (.instr (.loadConst rDS (sramZero W))))
            -- a < 0, b > 0: (-mA) / mB = -(mA/mB + [rem ≠ 0])
            (.seq (.ifNz rRem (.instr (.addMod rDM rDM rOne)) .nop)
              (.ifNz rDM (.instr (.mov rDS rOne)) (.instr (.loadConst rDS (sramZero W))))))
          (.ifNz rSB
            -- a ≥ 0, b < 0: mA / (-mB) = -(mA / mB)
            (.ifNz rDM (.instr (.mov rDS rOne)) (.instr (.loadConst rDS (sramZero W))))
            -- a ≥ 0, b > 0: mA / mB
            (.instr (.loadConst rDS (sramZero W))))
      ])
      (.seq (.instr (.loadConst rDS (sramZero W))) (.instr (.loadConst rDM (sramZero W))))
  ]

/-- Signed safe square root (`0` if `a ≤ 0`, else `Nat.sqrt mA`, matching `fpSqrtC` after scaling). -/
def sramSignedSqrt {R M_mem W : ℕ} (rS rM rDS rDM : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rDS (sramZero W)),
    .ifNz rS
      (.instr (.loadConst rDM (sramZero W)))
      (.instr (.sqrtWord rDM rM))
  ]

lemma sramSignedAdd_worstBitOps {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM rCmp : Fin R) :
    sramWorstBitOps (sramSignedAdd (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM rCmp) ≤
      24 * sramWordWidth W := by
  simp only [sramSignedAdd, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  omega

lemma sramSignedMul_worstBitOps {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM : Fin R) :
    sramWorstBitOps (sramSignedMul (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM) ≤
      16 * (sramWordWidth W) ^ 2 + 5 * sramWordWidth W := by
  simp only [sramSignedMul, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, sramMulCost, max_self]
  omega

lemma sramSignedDiv_worstBitOps {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM rRem rOne : Fin R) :
    sramWorstBitOps (sramSignedDiv (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM rRem rOne) ≤
      16 * (sramWordWidth W) ^ 2 + 24 * sramWordWidth W := by
  simp only [sramSignedDiv, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, sramMulCost]
  omega

lemma sramSignedSqrt_worstBitOps {R M_mem W : ℕ} (rS rM rDS rDM : Fin R) :
    sramWorstBitOps (sramSignedSqrt (M_mem := M_mem) (W := W) rS rM rDS rDM) ≤
      16 * (sramWordWidth W) ^ 2 + 5 * sramWordWidth W := by
  simp only [sramSignedSqrt, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, sramMulCost]
  have h1 : 1 ≤ sramWordWidth W := sramWordWidth_pos W
  have hle : 4 * sramWordWidth W ≤ 16 * (sramWordWidth W) ^ 2 := by nlinarith
  rw [Nat.max_eq_right hle]
  omega

/-- Exact specification of `sramSignedAdd` on non-overflowing signed operands. -/
theorem sramSignedAdd_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rSA rMA rSB rMB rDS rDM rCmp : Fin R}
    (h1 : rCmp ≠ rSA) (h2 : rCmp ≠ rMA) (h3 : rCmp ≠ rSB) (h4 : rCmp ≠ rMB)
    (h5 : rDS ≠ rDM) (_h6 : rDS ≠ rSA) (h7 : rDS ≠ rMA) (_h8 : rDS ≠ rSB) (h9 : rDS ≠ rMB)
    (h10 : rDM ≠ rSA) (_h11 : rDM ≠ rMA) (_h12 : rDM ≠ rSB) (_h13 : rDM ≠ rMB)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hSA : (st.regs rSA).val ≤ 1) (hSB : (st.regs rSB).val ≤ 1)
    (hsum : (st.regs rMA).val + (st.regs rMB).val < 2 ^ W) :
    let st' := sramFinalState (sramSignedAdd rSA rMA rSB rMB rDS rDM rCmp) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      sramSignedVal (st.regs rSA) (st.regs rMA) + sramSignedVal (st.regs rSB) (st.regs rMB) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hne_c : ∀ {x y : ℕ}, (if x = y then 1 else 0) < 2 ^ W := by intro _ _; split_ifs <;> omega
  have hlt_c : ∀ {x y : ℕ}, (if x < y then 1 else 0) < 2 ^ W := by intro _ _; split_ifs <;> omega
  dsimp only [sramFinalState, sramSignedAdd, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  by_cases hEq : (st.regs rSA).val = (st.regs rSB).val
  · simp only [hEq, ↓reduceIte, Function.update_self, sramWrap_val_of_lt h1lt]
    simp [hEq, h1.symm, h2.symm, h4.symm, h5, h7.symm, h9.symm, sramSignedVal,
      Nat.mod_eq_of_lt hsum]
    refine ⟨?_, hSB⟩
    split_ifs <;> omega
  · simp only [hEq, ↓reduceIte, Function.update_self, sramWrap_val_of_lt (Nat.two_pow_pos W)]
    by_cases hlt : (st.regs rMA).val < (st.regs rMB).val
    · have hsub : (st.regs rMB).val + 2 ^ W - (st.regs rMA).val = 2 ^ W + ((st.regs rMB).val - (st.regs rMA).val) := by
        omega
      have hmod : ((st.regs rMB).val + 2 ^ W - (st.regs rMA).val) % 2 ^ W = (st.regs rMB).val - (st.regs rMA).val := by
        rw [hsub, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      have h01 : ((st.regs rSA).val = 0 ∧ (st.regs rSB).val = 1) ∨
          ((st.regs rSA).val = 1 ∧ (st.regs rSB).val = 0) := by omega
      rcases h01 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · simp [hlt, ha0, hb1, h2.symm, h3.symm, h4.symm, h5, h7.symm, h9.symm,
          Nat.mod_eq_of_lt h1lt, sramSignedVal, hmod]; omega
      · simp [hlt, ha1, hb0, h2.symm, h3.symm, h4.symm, h5, h7.symm, h9.symm,
          Nat.mod_eq_of_lt h1lt, sramSignedVal, hmod]; omega
    · have hsub : (st.regs rMA).val + 2 ^ W - (st.regs rMB).val = 2 ^ W + ((st.regs rMA).val - (st.regs rMB).val) := by
        omega
      have hmod : ((st.regs rMA).val + 2 ^ W - (st.regs rMB).val) % 2 ^ W = (st.regs rMA).val - (st.regs rMB).val := by
        rw [hsub, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      have h01 : ((st.regs rSA).val = 0 ∧ (st.regs rSB).val = 1) ∨
          ((st.regs rSA).val = 1 ∧ (st.regs rSB).val = 0) := by omega
      by_cases hnz : (st.regs rMA).val - (st.regs rMB).val = 0
      · rcases h01 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
        · simp [hlt, ha0, hb1, h2.symm, h4.symm, h5.symm, hmod, hnz, sramSignedVal]; omega
        · simp [hlt, ha1, hb0, h2.symm, h4.symm, h5.symm, hmod, hnz, sramSignedVal]; omega
      · rcases h01 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
        · simp [hlt, ha0, hb1, h1.symm, h2.symm, h4.symm, h5.symm, h10.symm, hmod, hnz, sramSignedVal]; omega
        · simp [hlt, ha1, hb0, h1.symm, h2.symm, h4.symm, h5.symm, h10.symm, hmod, hnz, sramSignedVal]; omega

/-- Exact specification of `sramSignedMul` on non-overflowing signed operands. -/
theorem sramSignedMul_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rSA rMA rSB rMB rDS rDM : Fin R}
    (h5 : rDS ≠ rDM) (h10 : rDM ≠ rSA) (h12 : rDM ≠ rSB)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hSA : (st.regs rSA).val ≤ 1) (hSB : (st.regs rSB).val ≤ 1)
    (hmul : (st.regs rMA).val * (st.regs rMB).val < 2 ^ W) :
    let st' := sramFinalState (sramSignedMul rSA rMA rSB rMB rDS rDM) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      sramSignedVal (st.regs rSA) (st.regs rMA) * sramSignedVal (st.regs rSB) (st.regs rMB) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hxor_le : ((st.regs rSA).val ^^^ (st.regs rSB).val) ≤ 1 := by
    rcases (by omega : (st.regs rSA).val = 0 ∨ (st.regs rSA).val = 1) with ha | ha <;>
    rcases (by omega : (st.regs rSB).val = 0 ∨ (st.regs rSB).val = 1) with hb | hb <;>
      simp [ha, hb]
  have hxor_lt : ((st.regs rSA).val ^^^ (st.regs rSB).val) < 2 ^ W := lt_of_le_of_lt hxor_le h1lt
  dsimp only [sramFinalState, sramSignedMul, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_self, sramWrap_val_of_lt hmul]
  split_ifs with hnz
  · simp only [Function.update_self, Function.update_of_ne h5.symm,
      Function.update_of_ne h10.symm, Function.update_of_ne h12.symm,
      sramWrap_val_of_lt hxor_lt]
    refine ⟨?_, hxor_le, trivial, trivial⟩
    simp only [sramSignedVal, sramWrap_val_of_lt hmul, sramWrap_val_of_lt hxor_lt]
    rcases (by omega : (st.regs rSA).val = 0 ∨ (st.regs rSA).val = 1) with ha | ha <;>
    rcases (by omega : (st.regs rSB).val = 0 ∨ (st.regs rSB).val = 1) with hb | hb <;>
      simp [ha, hb]
  · simp only [Function.update_self, Function.update_of_ne h5.symm, sramZero_val]
    have hzero : (st.regs rMA).val * (st.regs rMB).val = 0 := not_not.mp hnz
    refine ⟨?_, Nat.zero_le 1, trivial, trivial⟩
    simp only [sramSignedVal, sramZero_val, hzero, ↓reduceIte]
    have hz : (st.regs rMA).val = 0 ∨ (st.regs rMB).val = 0 := Nat.mul_eq_zero.mp hzero
    rcases hz with ha | hb
    · simp [ha]
    · simp [hb]

/-- Single bit-pass of MSB-first binary radix selection (`bit = b`). -/
def sramRadixBitPass {R M_mem W : ℕ} (H srcBase buf0Base buf1Base b : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rCnt0 (sramZero W)),
    .instr (.loadConst rCnt1 (sramZero W)),
    .instr (.loadConst rI (sramZero W)),
    .repeatN H (SRamProg.seqList [
      .instr (.cmpLt rTmp rI rLen),
      .ifNz rTmp (SRamProg.seqList [
        .instr (.loadConst rAddr (sramWrap W srcBase)),
        .instr (.addMod rAddr rAddr rI),
        .instr (.loadMem rVal rAddr),
        .instr (.shr rBit rVal b),
        .instr (.bitAnd rBit rBit rOne),
        .ifNz rBit
          (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W buf1Base)),
            .instr (.addMod rAddr rAddr rCnt1),
            .instr (.storeMem rAddr rVal),
            .instr (.addMod rCnt1 rCnt1 rOne)
          ])
          (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W buf0Base)),
            .instr (.addMod rAddr rAddr rCnt0),
            .instr (.storeMem rAddr rVal),
            .instr (.addMod rCnt0 rCnt0 rOne)
          ]),
        .instr (.addMod rI rI rOne)
      ]) .nop
    ]),
    .instr (.cmpLt rTmp rK rCnt0),
    .ifNz rTmp
      (SRamProg.seqList [
        .instr (.mov rLen rCnt0),
        .instr (.loadConst rI (sramZero W)),
        .repeatN H (SRamProg.seqList [
          .instr (.cmpLt rTmp rI rLen),
          .ifNz rTmp (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W buf0Base)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.loadMem rVal rAddr),
            .instr (.loadConst rAddr (sramWrap W srcBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.storeMem rAddr rVal),
            .instr (.addMod rI rI rOne)
          ]) .nop
        ])
      ])
      (SRamProg.seqList [
        .instr (.subMod rK rK rCnt0),
        .instr (.mov rLen rCnt1),
        .instr (.loadConst rI (sramZero W)),
        .repeatN H (SRamProg.seqList [
          .instr (.cmpLt rTmp rI rLen),
          .ifNz rTmp (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W buf1Base)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.loadMem rVal rAddr),
            .instr (.loadConst rAddr (sramWrap W srcBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.storeMem rAddr rVal),
            .instr (.addMod rI rI rOne)
          ]) .nop
        ])
      ])
  ]

/-- **Subroutine 8: Linear MSB-First Binary Radix Order-Statistic (`sramRadixOrderStat`, `R1`).**
    Selects the `k`-th smallest element (`0 ≤ k < H`) among `H` unsigned `B_bits`-bit words stored
    at `mem[srcBase .. srcBase + H - 1]` using two scratch arrays at `buf0Base` and `buf1Base`
    (each of size `H`), in `O(H * B_bits * (clog M_mem + W))` bit-operations (`0` coins)! -/
def sramRadixOrderStat {R M_mem W : ℕ} (H B_bits srcBase buf0Base buf1Base : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rLen (sramWrap W H)),
    SRamProg.seqList ((List.range B_bits).reverse.map fun b =>
      sramRadixBitPass H srcBase buf0Base buf1Base b rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne),
    .instr (.loadConst rAddr (sramWrap W srcBase)),
    .instr (.loadMem rVal rAddr)
  ]

lemma sramRadixBitPass_maxCoins {R M_mem W : ℕ} (H srcBase buf0Base buf1Base b : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) :
    sramMaxCoins (sramRadixBitPass (M_mem := M_mem) (W := W) H srcBase buf0Base buf1Base b
      rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne) = 0 := by
  simp [sramRadixBitPass, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramRadixBitPass_worstBitOps {R M_mem W : ℕ} (H srcBase buf0Base buf1Base b : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) :
    sramWorstBitOps (sramRadixBitPass (M_mem := M_mem) (W := W) H srcBase buf0Base buf1Base b
      rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne) ≤
      (64 * H + 32) * sramWordWidth W + 4 * H * sramMemOpCost M_mem W := by
  simp only [sramRadixBitPass, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
    max_eq_left (Nat.zero_le _), max_self]
  rw [Nat.max_eq_right (by omega)]
  nlinarith

lemma sramRadixOrderStat_maxCoins {R M_mem W : ℕ} (H B_bits srcBase buf0Base buf1Base : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) :
    sramMaxCoins (sramRadixOrderStat (M_mem := M_mem) (W := W) H B_bits srcBase buf0Base buf1Base
      rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne) = 0 := by
  unfold sramRadixOrderStat
  rw [SRamProg.seqList_maxCoins]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sramMaxCoins, sramInstrCoins,
    add_zero, zero_add]
  rw [SRamProg.seqList_maxCoins, List.map_map]
  exact List.sum_eq_zero fun x hx => by
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact sramRadixBitPass_maxCoins H srcBase buf0Base buf1Base b rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne

lemma sramRadixOrderStat_worstBitOps {R M_mem W : ℕ} (H B_bits srcBase buf0Base buf1Base : ℕ)
    (rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne : Fin R) :
    sramWorstBitOps (sramRadixOrderStat (M_mem := M_mem) (W := W) H B_bits srcBase buf0Base buf1Base
      rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne) ≤
      (B_bits * (64 * H + 32) + 12) * sramWordWidth W + (4 * B_bits * H + 1) * sramMemOpCost M_mem W := by
  unfold sramRadixOrderStat
  rw [SRamProg.seqList_worstBitOps]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sramWorstBitOps, sramInstrCost,
    sramAluCost, add_zero]
  rw [SRamProg.seqList_worstBitOps, List.map_map]
  have hsum : (((List.range B_bits).reverse.map
      (sramWorstBitOps ∘ fun b => sramRadixBitPass (M_mem := M_mem) (W := W)
        H srcBase buf0Base buf1Base b rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne)).sum) ≤
      B_bits * ((64 * H + 32) * sramWordWidth W + 4 * H * sramMemOpCost M_mem W) := by
    have hle : ∀ x ∈ (List.range B_bits).reverse.map
        (sramWorstBitOps ∘ fun b => sramRadixBitPass (M_mem := M_mem) (W := W)
          H srcBase buf0Base buf1Base b rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne),
        x ≤ (64 * H + 32) * sramWordWidth W + 4 * H * sramMemOpCost M_mem W := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact sramRadixBitPass_worstBitOps H srcBase buf0Base buf1Base b rK rLen rI rCnt0 rCnt1 rVal rBit rAddr rTmp rOne
    refine (List.sum_le_length_nsmul _ _ hle).trans_eq ?_
    simp
  nlinarith

/-- **Subroutine 9: Reversible `CliffordTGate q` Word Encoding & Static Circuit Emitter.**
    Encodes any `CliffordTGate q` into a single `W`-bit word whenever `q < 2 ^ ((W - 2) / 2)`:
    - low 2 bits = opcode (`0 = H`, `1 = T`, `2 = Tdag`, `3 = CNOT`),
    - next `wireBits := (W - 2) / 2` bits = primary wire `i` / `ctrl`,
    - next `wireBits` bits = target wire `0` / `tgt`. -/
def sramGateWireBits (W : ℕ) : ℕ := (W - 2) / 2

def encodeCliffordTGate (W : ℕ) {q : ℕ} (g : CliffordTGate q) : Fin (2 ^ W) :=
  let wb := sramGateWireBits W
  let Bw := 2 ^ wb
  match g with
  | .H i => sramWrap W (0 + 4 * i.val)
  | .T i => sramWrap W (1 + 4 * i.val)
  | .Tdag i => sramWrap W (2 + 4 * i.val)
  | .CNOT c t _ => sramWrap W (3 + 4 * (c.val + Bw * t.val))

def decodeCliffordTGate (W q : ℕ) (w : Fin (2 ^ W)) : Option (CliffordTGate q) :=
  let wb := sramGateWireBits W
  let Bw := 2 ^ wb
  let op := w.val % 4
  let rest := w.val / 4
  let i := rest % Bw
  let j := rest / Bw
  if hi : i < q then
    match op with
    | 0 => some (.H ⟨i, hi⟩)
    | 1 => some (.T ⟨i, hi⟩)
    | 2 => some (.Tdag ⟨i, hi⟩)
    | _ =>
        if hj : j < q then
          if hne : (⟨i, hi⟩ : Fin q) ≠ ⟨j, hj⟩ then some (.CNOT ⟨i, hi⟩ ⟨j, hj⟩ hne) else none
        else none
  else none

/-- Exact roundtrip theorem for `encodeCliffordTGate` / `decodeCliffordTGate`. -/
theorem decodeCliffordTGate_encodeCliffordTGate {W q : ℕ} (hW : 2 ≤ W)
    (hq : q ≤ 2 ^ sramGateWireBits W) (g : CliffordTGate q) :
    decodeCliffordTGate W q (encodeCliffordTGate W g) = some g := by
  have hpow : 4 * (2 ^ sramGateWireBits W * 2 ^ sramGateWireBits W) ≤ 2 ^ W := by
    have h4 : 4 = 2 ^ 2 := by decide
    rw [h4, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by dsimp only [sramGateWireBits]; omega)
  have hBw_pos : 0 < 2 ^ sramGateWireBits W := Nat.two_pow_pos _
  cases g with
  | H i =>
      have hi_lt : i.val < 2 ^ sramGateWireBits W := lt_of_lt_of_le i.isLt hq
      have hfit : 0 + 4 * i.val < 2 ^ W := by nlinarith
      dsimp only [encodeCliffordTGate, decodeCliffordTGate]
      rw [sramWrap_val_of_lt hfit]
      simp [Nat.mod_eq_of_lt hi_lt, i.isLt]
  | T i =>
      have hi_lt : i.val < 2 ^ sramGateWireBits W := lt_of_lt_of_le i.isLt hq
      have hfit : 1 + 4 * i.val < 2 ^ W := by nlinarith
      dsimp only [encodeCliffordTGate, decodeCliffordTGate]
      rw [sramWrap_val_of_lt hfit]
      have hop : (1 + 4 * i.val) % 4 = 1 := by omega
      have hrest : (1 + 4 * i.val) / 4 = i.val := by omega
      simp [hop, hrest, Nat.mod_eq_of_lt hi_lt, i.isLt]
  | Tdag i =>
      have hi_lt : i.val < 2 ^ sramGateWireBits W := lt_of_lt_of_le i.isLt hq
      have hfit : 2 + 4 * i.val < 2 ^ W := by nlinarith
      dsimp only [encodeCliffordTGate, decodeCliffordTGate]
      rw [sramWrap_val_of_lt hfit]
      have hop : (2 + 4 * i.val) % 4 = 2 := by omega
      have hrest : (2 + 4 * i.val) / 4 = i.val := by omega
      simp [hop, hrest, Nat.mod_eq_of_lt hi_lt, i.isLt]
  | CNOT c t hne =>
      have hc_lt : c.val < 2 ^ sramGateWireBits W := lt_of_lt_of_le c.isLt hq
      have ht_lt : t.val < 2 ^ sramGateWireBits W := lt_of_lt_of_le t.isLt hq
      have hfit : 3 + 4 * (c.val + 2 ^ sramGateWireBits W * t.val) < 2 ^ W := by nlinarith
      dsimp only [encodeCliffordTGate, decodeCliffordTGate]
      rw [sramWrap_val_of_lt hfit]
      have hop : (3 + 4 * (c.val + 2 ^ sramGateWireBits W * t.val)) % 4 = 3 := by omega
      have hrest : (3 + 4 * (c.val + 2 ^ sramGateWireBits W * t.val)) / 4 =
          c.val + 2 ^ sramGateWireBits W * t.val := by omega
      have hmod : (c.val + 2 ^ sramGateWireBits W * t.val) % 2 ^ sramGateWireBits W = c.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
      have hdiv : (c.val + 2 ^ sramGateWireBits W * t.val) / 2 ^ sramGateWireBits W = t.val := by
        rw [Nat.add_mul_div_left _ _ hBw_pos, Nat.div_eq_of_lt hc_lt, zero_add]
      simp [hop, hrest, hmod, hdiv, c.isLt, t.isLt, hne]

/-- Read and decode `len` gates starting at `gateBufAddr` in `st.mem` (skipping invalid words). -/
def readGateBuf {R M_mem W : ℕ} (st : SRamState R M_mem W) (gateBufAddr len q : ℕ) :
    List (CliffordTGate q) :=
  (List.range len).filterMap fun idx =>
    decodeCliffordTGate W q (st.readMemNat (gateBufAddr + idx))

lemma readGateBuf_length_le {R M_mem W : ℕ} (st : SRamState R M_mem W) (gateBufAddr len q : ℕ) :
    (readGateBuf st gateBufAddr len q).length ≤ len := by
  unfold readGateBuf
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- `SRamProg` emitting a concrete static Clifford+T circuit into `mem[gateBufAddr ..]`,
    structurally charging `loadConst + storeMem` for every emitted gate. -/
def sramEmitStaticCircuit {R M_mem W q : ℕ} (gateBufAddr : ℕ)
    (circuit : List (CliffordTGate q)) (rAddr rVal rLen : Fin R) : SRamProg R M_mem W :=
  .seq
    (SRamProg.seqList ((circuit.zipIdx).map fun ⟨g, idx⟩ =>
      SRamProg.seqList [
        .instr (.loadConst rAddr (sramWrap W (gateBufAddr + idx))),
        .instr (.loadConst rVal (encodeCliffordTGate W g)),
        .instr (.storeMem rAddr rVal)
      ]))
    (.instr (.loadConst rLen (sramWrap W circuit.length)))

lemma sramEmitStaticCircuit_maxCoins {R M_mem W q : ℕ} (gateBufAddr : ℕ)
    (circuit : List (CliffordTGate q)) (rAddr rVal rLen : Fin R) :
    sramMaxCoins (sramEmitStaticCircuit (M_mem := M_mem) (W := W) gateBufAddr circuit rAddr rVal rLen) = 0 := by
  unfold sramEmitStaticCircuit
  simp only [sramMaxCoins, sramInstrCoins, add_zero]
  rw [SRamProg.seqList_maxCoins]
  exact List.sum_eq_zero fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨⟨g, idx⟩, _, rfl⟩
    simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramEmitStaticCircuit_worstBitOps {R M_mem W q : ℕ} (gateBufAddr : ℕ)
    (circuit : List (CliffordTGate q)) (rAddr rVal rLen : Fin R) :
    sramWorstBitOps (sramEmitStaticCircuit (M_mem := M_mem) (W := W) gateBufAddr circuit rAddr rVal rLen) =
      circuit.length * (2 * sramAluCost W + sramMemOpCost M_mem W) + sramAluCost W := by
  unfold sramEmitStaticCircuit
  simp only [sramWorstBitOps, sramInstrCost]
  rw [SRamProg.seqList_worstBitOps]
  have hmap : (((circuit.zipIdx).map fun ⟨g, idx⟩ =>
      SRamProg.seqList [
        .instr (.loadConst rAddr (sramWrap W (gateBufAddr + idx))),
        .instr (.loadConst rVal (encodeCliffordTGate W g)),
        .instr (.storeMem rAddr rVal)
      ]).map (sramWorstBitOps (M_mem := M_mem) (W := W))).sum =
      circuit.length * (2 * sramAluCost W + sramMemOpCost M_mem W) := by
    rw [List.map_map]
    have hconst : ∀ p ∈ circuit.zipIdx,
        (sramWorstBitOps (M_mem := M_mem) (W := W) ∘ fun ⟨g, idx⟩ =>
          SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W (gateBufAddr + idx))),
            .instr (.loadConst rVal (encodeCliffordTGate W g)),
            .instr (.storeMem rAddr rVal)
          ]) p = 2 * sramAluCost W + sramMemOpCost M_mem W := by
      intro ⟨g, idx⟩ _; simp [SRamProg.seqList, sramWorstBitOps, sramInstrCost]; ring
    have hsum_const : ∀ {α : Type} (l : List α) (f : α → ℕ) (c : ℕ),
        (∀ x ∈ l, f x = c) → (l.map f).sum = l.length * c := by
      intro α l f c hf
      induction l with
      | nil => simp
      | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons,
            hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
          ring
    rw [hsum_const circuit.zipIdx _ (2 * sramAluCost W + sramMemOpCost M_mem W) hconst]
    simp
  rw [hmap]

/-! ### Complete Signed Fixed-Point Specifications & Additional Certified Subroutines -/

private lemma int_neg_ediv_nat (m d : ℕ) (hd : 0 < d) :
    (-(m : ℤ)) / (d : ℤ) =
      if m % d = 0 then -((m / d : ℕ) : ℤ) else -((m / d + 1 : ℕ) : ℤ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdiv := Nat.div_add_mod m d
  have hlt := Nat.mod_lt m hd
  split_ifs with hrem
  · have hm : -(m : ℤ) = (d : ℤ) * (-((m / d : ℕ) : ℤ)) := by
      have h1 : d * (m / d) = m := by omega
      calc -(m : ℤ) = -(((d * (m / d) : ℕ) : ℤ)) := by rw [h1]
        _ = (d : ℤ) * (-((m / d : ℕ) : ℤ)) := by push_cast; ring
    rw [hm, Int.mul_ediv_cancel_left _ hdZ.ne']
  · have hpos : 0 < m % d := Nat.pos_of_ne_zero hrem
    have hm : -(m : ℤ) = ((d - m % d : ℕ) : ℤ) + (d : ℤ) * (-((m / d + 1 : ℕ) : ℤ)) := by
      have h1 : d * (m / d) + m % d = m := hdiv
      have h2 : d - m % d + m % d = d := Nat.sub_add_cancel (le_of_lt hlt)
      zify [le_of_lt hlt] at h1 h2 ⊢
      linarith
    rw [hm, Int.add_mul_ediv_left _ _ hdZ.ne']
    have hsmall : ((d - m % d : ℕ) : ℤ) / (d : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
    rw [hsmall, zero_add]

lemma sramSignedNeg_maxCoins {R M_mem W : ℕ} (rS rM rDS rDM rZero rOne : Fin R) :
    sramMaxCoins (sramSignedNeg (M_mem := M_mem) (W := W) rS rM rDS rDM rZero rOne) = 0 := by
  simp [sramSignedNeg, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedNeg_worstBitOps {R M_mem W : ℕ} (rS rM rDS rDM rZero rOne : Fin R) :
    sramWorstBitOps (sramSignedNeg (M_mem := M_mem) (W := W) rS rM rDS rDM rZero rOne) ≤
      17 * sramWordWidth W := by
  simp only [sramSignedNeg, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, max_self]
  omega

lemma sramSignedAdd_maxCoins {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM rCmp : Fin R) :
    sramMaxCoins (sramSignedAdd (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM rCmp) = 0 := by
  simp [sramSignedAdd, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedSub_maxCoins {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp : Fin R) :
    sramMaxCoins (sramSignedSub (M_mem := M_mem) (W := W)
      rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp) = 0 := by
  simp [sramSignedSub, SRamProg.seqList, sramMaxCoins, sramSignedNeg_maxCoins, sramSignedAdd_maxCoins]

lemma sramSignedSub_worstBitOps {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp : Fin R) :
    sramWorstBitOps (sramSignedSub (M_mem := M_mem) (W := W)
      rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp) ≤ 41 * sramWordWidth W := by
  simp only [sramSignedSub, SRamProg.seqList, sramWorstBitOps]
  have h1 := sramSignedNeg_worstBitOps (M_mem := M_mem) (W := W) rSB rMB rNegS rNegM rZero rOne
  have h2 := sramSignedAdd_worstBitOps (M_mem := M_mem) (W := W) rSA rMA rNegS rNegM rDS rDM rCmp
  omega

lemma sramSignedMul_maxCoins {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM : Fin R) :
    sramMaxCoins (sramSignedMul (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM) = 0 := by
  simp [sramSignedMul, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedCmpLe_maxCoins {R M_mem W : ℕ} (rSA rMA rSB rMB rDst rOne rCmp : Fin R) :
    sramMaxCoins (sramSignedCmpLe (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDst rOne rCmp) = 0 := by
  simp [sramSignedCmpLe, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedCmpLe_worstBitOps {R M_mem W : ℕ} (rSA rMA rSB rMB rDst rOne rCmp : Fin R) :
    sramWorstBitOps (sramSignedCmpLe (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDst rOne rCmp) ≤
      16 * sramWordWidth W := by
  simp only [sramSignedCmpLe, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  omega

lemma sramSignedShiftL_maxCoins {R M_mem W : ℕ} (k : ℕ) (rS rM rDS rDM : Fin R) :
    sramMaxCoins (sramSignedShiftL (M_mem := M_mem) (W := W) k rS rM rDS rDM) = 0 := by
  simp [sramSignedShiftL, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedShiftL_worstBitOps {R M_mem W : ℕ} (k : ℕ) (rS rM rDS rDM : Fin R) :
    sramWorstBitOps (sramSignedShiftL (M_mem := M_mem) (W := W) k rS rM rDS rDM) ≤
      9 * sramWordWidth W := by
  simp only [sramSignedShiftL, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost, max_self]
  omega

lemma sramSignedShiftRFloor_maxCoins {R M_mem W : ℕ} (k : ℕ) (rS rM rDS rDM rRem rOne : Fin R) :
    sramMaxCoins (sramSignedShiftRFloor (M_mem := M_mem) (W := W) k rS rM rDS rDM rRem rOne) = 0 := by
  simp [sramSignedShiftRFloor, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedShiftRFloor_worstBitOps {R M_mem W : ℕ} (k : ℕ) (rS rM rDS rDM rRem rOne : Fin R) :
    sramWorstBitOps (sramSignedShiftRFloor (M_mem := M_mem) (W := W) k rS rM rDS rDM rRem rOne) ≤
      28 * sramWordWidth W := by
  simp only [sramSignedShiftRFloor, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  omega

lemma sramSignedDiv_maxCoins {R M_mem W : ℕ} (rSA rMA rSB rMB rDS rDM rRem rOne : Fin R) :
    sramMaxCoins (sramSignedDiv (M_mem := M_mem) (W := W) rSA rMA rSB rMB rDS rDM rRem rOne) = 0 := by
  simp [sramSignedDiv, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramSignedSqrt_maxCoins {R M_mem W : ℕ} (rS rM rDS rDM : Fin R) :
    sramMaxCoins (sramSignedSqrt (M_mem := M_mem) (W := W) rS rM rDS rDM) = 0 := by
  simp [sramSignedSqrt, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

/-- Exact specification of `sramSignedNeg`. -/
theorem sramSignedNeg_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rS rM rDS rDM rZero rOne : Fin R}
    (h1 : rZero ≠ rOne) (h2 : rZero ≠ rS) (h3 : rZero ≠ rM) (h4 : rZero ≠ rDM)
    (h5 : rOne ≠ rS) (h6 : rOne ≠ rM) (h7 : rOne ≠ rDM)
    (h8 : rDM ≠ rS) (h9 : rDM ≠ rM) (h10 : rDS ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hS : (st.regs rS).val ≤ 1) :
    let st' := sramFinalState (sramSignedNeg rS rM rDS rDM rZero rOne) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) = -sramSignedVal (st.regs rS) (st.regs rM) ∧
    (st'.regs rDS).val ≤ 1 ∧ (st'.regs rDM).val = (st.regs rM).val ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  dsimp only [sramFinalState, sramSignedNeg, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_of_ne h3.symm, Function.update_of_ne h6.symm, Function.update_of_ne h9.symm]
  split_ifs with hnz
  · simp only [Function.update_self, Function.update_of_ne h10.symm,
      Function.update_of_ne h2.symm, Function.update_of_ne h5.symm, Function.update_of_ne h8.symm,
      Function.update_of_ne h7, sramWrap_val_of_lt h1lt]
    have hxor_le : ((st.regs rS).val ^^^ 1) ≤ 1 := by
      rcases (by omega : (st.regs rS).val = 0 ∨ (st.regs rS).val = 1) with hs | hs <;> simp [hs]
    have hxor_lt : ((st.regs rS).val ^^^ 1) < 2 ^ W := lt_of_le_of_lt hxor_le h1lt
    refine ⟨?_, by rw [sramWrap_val_of_lt hxor_lt]; exact hxor_le, trivial, trivial, trivial⟩
    simp only [sramSignedVal, sramWrap_val_of_lt hxor_lt]
    rcases (by omega : (st.regs rS).val = 0 ∨ (st.regs rS).val = 1) with hs | hs <;> simp [hs]
  · simp only [Function.update_self, Function.update_of_ne h10.symm,
      Function.update_of_ne h1, Function.update_of_ne h4, sramZero_val]
    have hm0 : (st.regs rM).val = 0 := not_not.mp hnz
    refine ⟨?_, Nat.zero_le 1, trivial, trivial, trivial⟩
    simp [sramSignedVal, hm0]

/-- Exact specification of `sramSignedSub` on non-overflowing signed operands. -/
theorem sramSignedSub_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp : Fin R}
    (hZ1 : rZero ≠ rOne) (hZ2 : rZero ≠ rSB) (hZ3 : rZero ≠ rMB) (hZ4 : rZero ≠ rNegM)
    (hZ5 : rZero ≠ rSA) (hZ6 : rZero ≠ rMA)
    (hO1 : rOne ≠ rSB) (hO2 : rOne ≠ rMB) (hO3 : rOne ≠ rNegM) (hO4 : rOne ≠ rSA) (hO5 : rOne ≠ rMA)
    (hN1 : rNegM ≠ rSB) (hN2 : rNegM ≠ rMB) (hN3 : rNegS ≠ rNegM)
    (hN4 : rNegM ≠ rSA) (hN5 : rNegM ≠ rMA) (hN6 : rNegS ≠ rSA) (hN7 : rNegS ≠ rMA)
    (hC1 : rCmp ≠ rSA) (hC2 : rCmp ≠ rMA) (hC3 : rCmp ≠ rNegS) (hC4 : rCmp ≠ rNegM)
    (hD0 : rDS ≠ rDM) (hD1 : rDS ≠ rSA) (hD2 : rDS ≠ rMA) (hD3 : rDS ≠ rNegS) (hD4 : rDS ≠ rNegM)
    (hD5 : rDM ≠ rSA) (hD6 : rDM ≠ rMA) (hD7 : rDM ≠ rNegS) (hD8 : rDM ≠ rNegM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hSA : (st.regs rSA).val ≤ 1) (hSB : (st.regs rSB).val ≤ 1)
    (hsum : (st.regs rMA).val + (st.regs rMB).val < 2 ^ W) :
    let st' := sramFinalState
      (sramSignedSub rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      sramSignedVal (st.regs rSA) (st.regs rMA) - sramSignedVal (st.regs rSB) (st.regs rMB) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  let st1 := sramFinalState (sramSignedNeg rSB rMB rNegS rNegM rZero rOne) coins st
  have hneg := sramSignedNeg_spec hW hZ1 hZ2 hZ3 hZ4 hO1 hO2 hO3 hN1 hN2 hN3 coins st hSB
  have hpres_SA : st1.regs rSA = st.regs rSA := by
    dsimp only [st1, sramFinalState, sramSignedNeg, SRamProg.seqList, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, execSRam]
    split_ifs <;> simp [Function.update_of_ne hN6.symm, Function.update_of_ne hN4.symm,
      Function.update_of_ne hO4.symm, Function.update_of_ne hZ5.symm]
  have hpres_MA : st1.regs rMA = st.regs rMA := by
    dsimp only [st1, sramFinalState, sramSignedNeg, SRamProg.seqList, execSRam_seq, execSRam_instr,
      execSRamInstr, SRamState.setReg, execSRam]
    split_ifs <;> simp [Function.update_of_ne hN7.symm, Function.update_of_ne hN5.symm,
      Function.update_of_ne hO5.symm, Function.update_of_ne hZ6.symm]
  have hsplit : sramFinalState (sramSignedSub rSA rMA rSB rMB rDS rDM rNegS rNegM rZero rOne rCmp) coins st =
      sramFinalState (sramSignedAdd rSA rMA rNegS rNegM rDS rDM rCmp) coins st1 := rfl
  rw [hsplit]
  have hadd := sramSignedAdd_spec hW hC1 hC2 hC3 hC4 hD0 hD1 hD2 hD3 hD4 hD5 hD6 hD7 hD8 coins st1
    (by rw [hpres_SA]; exact hSA) hneg.2.1 (by rw [hpres_MA, hneg.2.2.1]; exact hsum)
  refine ⟨?_, hadd.2.1, hadd.2.2.1.trans hneg.2.2.2.1, hadd.2.2.2.trans hneg.2.2.2.2⟩
  rw [hadd.1, hpres_SA, hpres_MA, hneg.1]; ring

/-- Exact specification of `sramSignedCmpLe`. -/
theorem sramSignedCmpLe_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rSA rMA rSB rMB rDst rOne rCmp : Fin R}
    (hO1 : rOne ≠ rSA) (hO2 : rOne ≠ rMA) (hO3 : rOne ≠ rSB) (hO4 : rOne ≠ rMB)
    (hO5 : rOne ≠ rCmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hSA : (st.regs rSA).val ≤ 1) (hSB : (st.regs rSB).val ≤ 1) :
    let st' := sramFinalState (sramSignedCmpLe rSA rMA rSB rMB rDst rOne rCmp) coins st
    (st'.regs rDst).val =
      (if sramSignedVal (st.regs rSA) (st.regs rMA) ≤ sramSignedVal (st.regs rSB) (st.regs rMB)
       then 1 else 0) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  dsimp only [sramFinalState, sramSignedCmpLe, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_of_ne hO1.symm, Function.update_of_ne hO2.symm,
    Function.update_of_ne hO3.symm, Function.update_of_ne hO4.symm]
  rcases (by omega : (st.regs rSA).val = 0 ∨ (st.regs rSA).val = 1) with ha | ha <;>
  rcases (by omega : (st.regs rSB).val = 0 ∨ (st.regs rSB).val = 1) with hb | hb
  · simp only [ha, hb, ↓reduceIte, Function.update_self,
      Function.update_of_ne hO5, sramWrap_val_of_lt h1lt, sramSignedVal]
    by_cases hlt : (st.regs rMB).val < (st.regs rMA).val
    · have : ¬ ((st.regs rMA).val : ℤ) ≤ ((st.regs rMB).val : ℤ) := by omega
      simp [hlt, this, Nat.mod_eq_of_lt h1lt]
    · have : ((st.regs rMA).val : ℤ) ≤ ((st.regs rMB).val : ℤ) := by omega
      simp [hlt, this, Nat.mod_eq_of_lt h1lt]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, sramSignedVal]
    by_cases hmA : (st.regs rMA).val = 0
    · by_cases hmB : (st.regs rMB).val = 0
      · simp [hmA, hmB, Nat.mod_eq_of_lt h1lt]
      · simp [hmA, hmB]
    · have hne : ¬ ((st.regs rMA).val : ℤ) ≤ -((st.regs rMB).val : ℤ) := by omega
      simp [hmA, hne]
  · have hle : -((st.regs rMA).val : ℤ) ≤ ((st.regs rMB).val : ℤ) := by omega
    simp [ha, hb, hle, sramSignedVal, Nat.mod_eq_of_lt h1lt]
  · simp only [ha, hb, one_ne_zero, ↓reduceIte, Function.update_self,
      Function.update_of_ne hO5, sramWrap_val_of_lt h1lt, sramSignedVal]
    by_cases hlt : (st.regs rMA).val < (st.regs rMB).val
    · have : ¬ -((st.regs rMA).val : ℤ) ≤ -((st.regs rMB).val : ℤ) := by omega
      simp [hlt, this, Nat.mod_eq_of_lt h1lt]
    · have : -((st.regs rMA).val : ℤ) ≤ -((st.regs rMB).val : ℤ) := by omega
      simp [hlt, this, Nat.mod_eq_of_lt h1lt]

/-- Exact specification of `sramSignedShiftL`. -/
theorem sramSignedShiftL_spec {R M_mem W : ℕ} (k : ℕ)
    {rS rM rDS rDM : Fin R} (h1 : rDM ≠ rS) (h2 : rDS ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hS : (st.regs rS).val ≤ 1)
    (hfit : (st.regs rM).val * 2 ^ k < 2 ^ W) :
    let st' := sramFinalState (sramSignedShiftL k rS rM rDS rDM) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      sramSignedVal (st.regs rS) (st.regs rM) * ((2 ^ k : ℕ) : ℤ) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hsh : (st.regs rM).val * 2 ^ min W k = (st.regs rM).val * 2 ^ k := by
    by_cases hm0 : (st.regs rM).val = 0
    · simp [hm0]
    · have hk_lt : k < W := by
        by_contra hge
        have hWle : W ≤ k := Nat.le_of_not_lt hge
        have hpow : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hWle
        have h1 : 1 ≤ (st.regs rM).val := Nat.pos_of_ne_zero hm0
        have hmul : 2 ^ W ≤ (st.regs rM).val * 2 ^ k := by
          calc 2 ^ W ≤ 1 * 2 ^ k := by omega
            _ ≤ (st.regs rM).val * 2 ^ k := Nat.mul_le_mul_right _ h1
        omega
      rw [min_eq_right (le_of_lt hk_lt)]
  dsimp only [sramFinalState, sramSignedShiftL, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_self, hsh, sramWrap_val_of_lt hfit]
  split_ifs with hnz
  · simp only [Function.update_self, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
    refine ⟨?_, hS, trivial, trivial⟩
    simp only [sramSignedVal, sramWrap_val_of_lt hfit]
    split_ifs <;> push_cast <;> ring
  · simp only [Function.update_self, Function.update_of_ne h2.symm, sramZero_val]
    have hzero : (st.regs rM).val * 2 ^ k = 0 := not_not.mp hnz
    have hm0 : (st.regs rM).val = 0 := by
      rcases Nat.mul_eq_zero.mp hzero with h | h
      · exact h
      · exact absurd h (Nat.two_pow_pos k).ne'
    refine ⟨?_, Nat.zero_le 1, trivial, trivial⟩
    simp [sramSignedVal, hm0]

/-- Exact specification of `sramSignedShiftRFloor` (matches Lean `Int.ediv a (2 ^ k)` for ALL `k`). -/
theorem sramSignedShiftRFloor_spec {R M_mem W : ℕ} (hW : 1 ≤ W) (k : ℕ)
    {rS rM rDS rDM rRem rOne : Fin R}
    (hO1 : rOne ≠ rS) (hO2 : rOne ≠ rM) (hO3 : rOne ≠ rDM) (hO4 : rOne ≠ rRem)
    (hD1 : rDM ≠ rS) (hD2 : rDM ≠ rM) (hD3 : rDM ≠ rRem) (hD4 : rDS ≠ rDM)
    (hR1 : rRem ≠ rM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hS : (st.regs rS).val ≤ 1) :
    let st' := sramFinalState (sramSignedShiftRFloor k rS rM rDS rDM rRem rOne) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      sramSignedVal (st.regs rS) (st.regs rM) / ((2 ^ k : ℕ) : ℤ) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hm_lt : (st.regs rM).val < 2 ^ W := (st.regs rM).isLt
  have hq_eq : (st.regs rM).val / 2 ^ min W k = (st.regs rM).val / 2 ^ k := by
    by_cases hk : k ≤ W
    · rw [min_eq_right hk]
    · rw [min_eq_left (le_of_not_ge hk)]
      have h1 : (st.regs rM).val / 2 ^ W = 0 := Nat.div_eq_of_lt hm_lt
      have h2 : (st.regs rM).val / 2 ^ k = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (le_of_not_ge hk)))
      rw [h1, h2]
  have hq_lt : (st.regs rM).val / 2 ^ k < 2 ^ W :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt
  have hshl_lt : (st.regs rM).val / 2 ^ k * 2 ^ min W k < 2 ^ W := by
    by_cases hk : k ≤ W
    · rw [min_eq_right hk]
      exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hm_lt
    · have h0 : (st.regs rM).val / 2 ^ k = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (le_of_not_ge hk)))
      rw [h0, zero_mul]; exact Nat.two_pow_pos W
  have hrem_iff : (st.regs rM).val / 2 ^ k * 2 ^ min W k < (st.regs rM).val ↔
      (st.regs rM).val % 2 ^ k ≠ 0 := by
    by_cases hk : k ≤ W
    · rw [min_eq_right hk]
      have hdm := Nat.div_add_mod (st.regs rM).val (2 ^ k)
      rw [mul_comm] at hdm; omega
    · have hpow : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (le_of_not_ge hk)
      have h0 : (st.regs rM).val / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm_lt hpow)
      rw [h0, zero_mul, Nat.mod_eq_of_lt (lt_of_lt_of_le hm_lt hpow)]; omega
  dsimp only [sramFinalState, sramSignedShiftRFloor, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_of_ne hO1.symm, Function.update_of_ne hO2.symm,
    Function.update_of_ne hD1.symm, hq_eq]
  rcases (by omega : (st.regs rS).val = 0 ∨ (st.regs rS).val = 1) with hs0 | hs1
  · simp [hs0, hD4.symm, sramSignedVal, Nat.mod_eq_of_lt hq_lt, Int.natCast_ediv]
  · have hed := int_neg_ediv_nat (st.regs rM).val (2 ^ k) (Nat.two_pow_pos k)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hed
    simp only [hs1, Function.update_self,
      Function.update_of_ne hR1.symm,
      sramWrap_val_of_lt hq_lt, sramWrap_val_of_lt hshl_lt]
    by_cases hrem : (st.regs rM).val % 2 ^ k = 0
    · have hnlt : ¬ ((st.regs rM).val / 2 ^ k * 2 ^ min W k < (st.regs rM).val) :=
        fun h => hrem_iff.mp h hrem
      by_cases hq0 : (st.regs rM).val / 2 ^ k = 0
      · have hm0 : (st.regs rM).val = 0 := by
          have h := Nat.div_add_mod (st.regs rM).val (2 ^ k)
          rw [hq0, hrem] at h
          omega
        simp [hs1, hm0, hD3, hD4.symm, hO2.symm, hD2.symm, sramSignedVal]
      · simp [hs1, hnlt, hq0, hD3, hD4.symm, hO3, hO4, hO2.symm, hD2.symm, sramSignedVal,
          Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hq_lt, hed, hrem]
    · have hlt : (st.regs rM).val / 2 ^ k * 2 ^ min W k < (st.regs rM).val := hrem_iff.mpr hrem
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        subst hk0; simp [Nat.mod_one] at hrem
      have h2k_ge : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
      have hq1_lt : (st.regs rM).val / 2 ^ k + 1 < 2 ^ W := by
        have hhalf : (st.regs rM).val / 2 ^ k ≤ (st.regs rM).val / 2 :=
          Nat.div_le_div_left h2k_ge (by omega)
        omega
      simp [hs1, hlt, hD3, hO3, hO4, hD4.symm, hO2.symm, hD2.symm, sramSignedVal,
        Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt hq1_lt, hed, hrem]

/-- Exact specification of `sramSignedDiv` (matches Lean `Int.ediv`, safe `0` on zero divisor). -/
theorem sramSignedDiv_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {rSA rMA rSB rMB rDS rDM rRem rOne : Fin R}
    (hO1 : rOne ≠ rSA) (hO2 : rOne ≠ rMA) (hO3 : rOne ≠ rSB) (hO4 : rOne ≠ rMB)
    (hO5 : rOne ≠ rDM) (hO6 : rOne ≠ rRem)
    (hD1 : rDM ≠ rSA) (hD2 : rDM ≠ rSB) (hD3 : rDM ≠ rRem) (hD4 : rDS ≠ rDM)
    (hR1 : rRem ≠ rSA) (hR2 : rRem ≠ rSB)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hSA : (st.regs rSA).val ≤ 1) (hSB : (st.regs rSB).val ≤ 1) :
    let st' := sramFinalState (sramSignedDiv rSA rMA rSB rMB rDS rDM rRem rOne) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      (if sramSignedVal (st.regs rSB) (st.regs rMB) = 0 then 0
       else sramSignedVal (st.regs rSA) (st.regs rMA) / sramSignedVal (st.regs rSB) (st.regs rMB)) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  dsimp only [sramFinalState, sramSignedDiv, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_of_ne hO4.symm]
  by_cases hmB0 : (st.regs rMB).val = 0
  · simp [hmB0, hD4, sramSignedVal]
  · have hmB_pos : 0 < (st.regs rMB).val := Nat.pos_of_ne_zero hmB0
    have hq_lt : (st.regs rMA).val / (st.regs rMB).val < 2 ^ W :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (st.regs rMA).isLt
    have hr_lt : (st.regs rMA).val % (st.regs rMB).val < 2 ^ W :=
      lt_of_lt_of_le (Nat.mod_lt _ hmB_pos) (le_of_lt (st.regs rMB).isLt)
    have hmB_fin : st.regs rMB ≠ 0 := fun h => hmB0 (by simp [h])
    simp only [eq_true hmB0, ↓reduceIte,
      Function.update_of_ne hO1.symm, Function.update_of_ne hO2.symm,
      Function.update_of_ne hO3.symm,
      Function.update_of_ne hD1.symm, Function.update_of_ne hD2.symm,
      Function.update_of_ne hR1.symm, Function.update_of_ne hR2.symm]
    rcases (by omega : (st.regs rSA).val = 0 ∨ (st.regs rSA).val = 1) with ha | ha <;>
    rcases (by omega : (st.regs rSB).val = 0 ∨ (st.regs rSB).val = 1) with hb | hb
    · simp [ha, hb, hmB_fin, hD4.symm, hD3, sramSignedVal, Nat.mod_eq_of_lt hq_lt, Int.natCast_ediv]
    · by_cases hq0 : (st.regs rMA).val / (st.regs rMB).val = 0
      · simp [ha, hb, hmB_fin, hq0, hD4.symm, hD3, sramSignedVal, Int.ediv_neg]
        rw [← Int.natCast_ediv, hq0]; rfl
      · simp [ha, hb, hmB_fin, hq0, hD4.symm, hD3, hO5, hO6, sramSignedVal, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt hq_lt, Int.ediv_neg, Int.natCast_ediv]
    · by_cases hrem0 : (st.regs rMA).val % (st.regs rMB).val = 0
      · by_cases hq0 : (st.regs rMA).val / (st.regs rMB).val = 0
        · simp [ha, hb, hmB_fin, hrem0, hq0, hD4.symm, hD3, sramSignedVal,
            int_neg_ediv_nat _ _ hmB_pos]
        · simp [ha, hb, hmB_fin, hrem0, hq0, hD4.symm, hD3, hO5, hO6, sramSignedVal,
            Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hq_lt,
            int_neg_ediv_nat _ _ hmB_pos]
      · have hmB_ge2 : 2 ≤ (st.regs rMB).val := by
          by_contra hlt2; have : (st.regs rMB).val = 1 := by omega
          rw [this, Nat.mod_one] at hrem0; exact hrem0 rfl
        have hq1_lt : (st.regs rMA).val / (st.regs rMB).val + 1 < 2 ^ W := by
          have hhalf : (st.regs rMA).val / (st.regs rMB).val ≤ (st.regs rMA).val / 2 :=
            Nat.div_le_div_left hmB_ge2 (by omega)
          have := (st.regs rMA).isLt; omega
        simp [ha, hb, hmB_fin, hrem0, hD3, hD4.symm, hO5, hO6, sramSignedVal,
          Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt hq1_lt, int_neg_ediv_nat _ _ hmB_pos]
    · by_cases hrem0 : (st.regs rMA).val % (st.regs rMB).val = 0
      · simp [ha, hb, hmB_fin, hrem0, hD4.symm, hD3, sramSignedVal,
          Nat.mod_eq_of_lt hq_lt, Int.ediv_neg, int_neg_ediv_nat _ _ hmB_pos]
      · have hmB_ge2 : 2 ≤ (st.regs rMB).val := by
          by_contra hlt2; have : (st.regs rMB).val = 1 := by omega
          rw [this, Nat.mod_one] at hrem0; exact hrem0 rfl
        have hq1_lt : (st.regs rMA).val / (st.regs rMB).val + 1 < 2 ^ W := by
          have hhalf : (st.regs rMA).val / (st.regs rMB).val ≤ (st.regs rMA).val / 2 :=
            Nat.div_le_div_left hmB_ge2 (by omega)
          have := (st.regs rMA).isLt; omega
        simp [ha, hb, hmB_fin, hrem0, hD4.symm, hD3, hO5, hO6, sramSignedVal,
          Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt hq1_lt, Int.ediv_neg, int_neg_ediv_nat _ _ hmB_pos]

/-- Exact specification of `sramSignedSqrt`. -/
theorem sramSignedSqrt_spec {R M_mem W : ℕ}
    {rS rM rDS rDM : Fin R} (h1 : rDS ≠ rS) (h2 : rDS ≠ rM) (h3 : rDS ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hS : (st.regs rS).val ≤ 1) :
    let st' := sramFinalState (sramSignedSqrt rS rM rDS rDM) coins st
    sramSignedVal (st'.regs rDS) (st'.regs rDM) =
      (if sramSignedVal (st.regs rS) (st.regs rM) ≤ 0 then 0
       else (Nat.sqrt (sramSignedVal (st.regs rS) (st.regs rM)).toNat : ℤ)) ∧
    (st'.regs rDS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hsq_lt : Nat.sqrt (st.regs rM).val < 2 ^ W :=
    lt_of_le_of_lt (Nat.sqrt_le_self _) (st.regs rM).isLt
  dsimp only [sramFinalState, sramSignedSqrt, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp only [Function.update_of_ne h1.symm]
  rcases (by omega : (st.regs rS).val = 0 ∨ (st.regs rS).val = 1) with hs0 | hs1
  · by_cases hm0 : (st.regs rM).val = 0
    · simp [hs0, hm0, h2.symm, h3, sramSignedVal]
    · simp [hs0, h2.symm, h3, sramSignedVal, Nat.mod_eq_of_lt hsq_lt, Int.toNat_natCast]
      intro h; simp [h]
  · have hle0 : -((st.regs rM).val : ℤ) ≤ 0 := by omega
    simp [hs1, hle0, h3, sramSignedVal]

/-- **Subroutine 10: Build CDF Table + Draw Dyadic Coins + Binary Search (`sramBuildAndSampleCDF`).**
    Structurally enforces `D6`: materializing a `D`-entry CDF table from weights at `wBase`
    and sampling from it via `p_bits` fair coins ALWAYS charges `Ω(D * (clog M_mem + W))` bitOps! -/
def sramBuildAndSampleCDF {R M_mem W : ℕ} (D wBase cBase p_bits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    sramBuildCumTable D wBase cBase rIdx rAcc rAddr rVal rOne,
    sramUnifDyadicDraw p_bits rTarget rTmp,
    sramBinSearchCumTable D cBase rTarget rLo rHi rMid rAddr rVal rCmp
  ]

lemma sramBuildAndSampleCDF_maxCoins {R M_mem W : ℕ} (D wBase cBase p_bits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) :
    sramMaxCoins (sramBuildAndSampleCDF (M_mem := M_mem) (W := W) D wBase cBase p_bits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) = p_bits := by
  simp [sramBuildAndSampleCDF, SRamProg.seqList, sramMaxCoins,
    sramBuildCumTable_maxCoins, sramUnifDyadicDraw_maxCoins, sramBinSearchCumTable_maxCoins]

lemma sramBuildAndSampleCDF_worstBitOps_ge {R M_mem W : ℕ} (D wBase cBase p_bits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) :
    2 * D * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramBuildAndSampleCDF (M_mem := M_mem) (W := W) D wBase cBase p_bits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) := by
  simp only [sramBuildAndSampleCDF, SRamProg.seqList, sramWorstBitOps, sramBuildCumTable,
    sramInstrCost, sramAluCost]
  nlinarith

lemma sramBuildAndSampleCDF_worstBitOps_le {R M_mem W : ℕ} (D wBase cBase p_bits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) :
    sramWorstBitOps (sramBuildAndSampleCDF (M_mem := M_mem) (W := W) D wBase cBase p_bits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) ≤
      (24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * p_bits + 32) * sramWordWidth W +
        (2 * D + Nat.clog 2 (max 2 D) + 1) * sramMemOpCost M_mem W + p_bits := by
  simp only [sramBuildAndSampleCDF, SRamProg.seqList, sramWorstBitOps]
  have h1 := sramBuildCumTable_worstBitOps (M_mem := M_mem) (W := W) D wBase cBase rIdx rAcc rAddr rVal rOne
  have h2 := sramUnifDyadicDraw_worstBitOps (M_mem := M_mem) (W := W) p_bits rTarget rTmp
  have h3 := sramBinSearchCumTable_worstBitOps (M_mem := M_mem) (W := W) D cBase rTarget rLo rHi rMid rAddr rVal rCmp
  nlinarith

/-- **Subroutine 11: Cleared-Denominator Signed Linear Combination (`sramRatLinearComb`).**
    Accumulates `∑_{i < M} sramSignedVal(cS[i], cM[i]) * sramSignedVal(xS[i], xM[i])` into
    `(rAccS, rAccM)` in `O(M * (W^2 + clog M_mem))` bitOps and `0` coins. -/
def sramRatLinearComb {R M_mem W : ℕ} (M cSBase cMBase xSBase xMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rIdx (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAccS (sramZero W)),
    .instr (.loadConst rAccM (sramZero W)),
    .repeatN M (SRamProg.seqList [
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
    ])
  ]

lemma sramRatLinearComb_maxCoins {R M_mem W : ℕ} (M cSBase cMBase xSBase xMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    sramMaxCoins (sramRatLinearComb (M_mem := M_mem) (W := W) M cSBase cMBase xSBase xMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) = 0 := by
  simp [sramRatLinearComb, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
    sramSignedMul_maxCoins, sramSignedAdd_maxCoins]

lemma sramRatLinearComb_worstBitOps {R M_mem W : ℕ} (M cSBase cMBase xSBase xMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    sramWorstBitOps (sramRatLinearComb (M_mem := M_mem) (W := W) M cSBase cMBase xSBase xMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) ≤
      16 * M * (sramWordWidth W) ^ 2 + (73 * M + 16) * sramWordWidth W +
        4 * M * sramMemOpCost M_mem W := by
  simp only [sramRatLinearComb, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  have hm := sramSignedMul_worstBitOps (M_mem := M_mem) (W := W) rCS rCM rXS rXM rPS rPM
  have ha := sramSignedAdd_worstBitOps (M_mem := M_mem) (W := W) rAccS rAccM rPS rPM rNS rNM rCmp
  nlinarith

/-- **Subroutine 12: Word-RAM Pauli Deduplication, Reverse Map & `GF(2)` Symplectic Rank (`sramPauliDedupAndRank`).**
    Given `M` `n`-qubit Pauli strings stored as `(xMask, zMask)` words (`n ≤ W`) at
    `mem[xBase .. xBase + M - 1]` and `mem[zBase .. zBase + M - 1]`:
    1. Filters out identities and deduplicates into `outXBase`, `outZBase` (`rL` = number of unique
       non-identity Paulis), writing `revMap[i]` at `revBase + i` (`M` for identity, else `j < L`).
    2. Builds the `M × M` `GF(2)` symplectic commutation matrix at `matBase` using `n`-bit parity
       popcount over `(x_i & z_j) ^ (z_i & x_j)` (`bitAnd`/`bitXor`/`shr`).
    3. Runs `GF(2)` Gaussian elimination over the `M × M` matrix to compute `rRank`.
    All steps are 100% primitive `SRamProg` instructions (`0` coins, polynomial bitOps)! -/
def sramPauliDedupAndRank {R M_mem W : ℕ} (M n xBase zBase outXBase outZBase revBase matBase : ℕ)
    (rI rJ rK rL rRank rAddr rXI rZI rXJ rZJ rTmp rBit rFound rOne rM : Fin R) :
    SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rM (sramWrap W M)),
    .instr (.loadConst rL (sramZero W)),
    .instr (.loadConst rI (sramZero W)),
    -- Pass 1: Deduplicate non-identity Paulis + record reverse map
    .repeatN M (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W xBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rXI rAddr),
      .instr (.loadConst rAddr (sramWrap W zBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rZI rAddr),
      .instr (.bitOr rTmp rXI rZI),
      .ifNz rTmp
        (SRamProg.seqList [
          .instr (.loadConst rFound (sramZero W)),
          .instr (.loadConst rJ (sramZero W)),
          .repeatN M (SRamProg.seqList [
            .instr (.cmpLt rBit rJ rL),
            .ifNz rBit (SRamProg.seqList [
              .instr (.loadConst rAddr (sramWrap W outXBase)),
              .instr (.addMod rAddr rAddr rJ),
              .instr (.loadMem rXJ rAddr),
              .instr (.loadConst rAddr (sramWrap W outZBase)),
              .instr (.addMod rAddr rAddr rJ),
              .instr (.loadMem rZJ rAddr),
              .instr (.cmpEq rTmp rXI rXJ),
              .instr (.cmpEq rBit rZI rZJ),
              .instr (.bitAnd rTmp rTmp rBit),
              .ifNz rTmp (SRamProg.seqList [
                .instr (.loadConst rAddr (sramWrap W revBase)),
                .instr (.addMod rAddr rAddr rI),
                .instr (.storeMem rAddr rJ),
                .instr (.mov rFound rOne)
              ]) .nop
            ]) .nop,
            .instr (.addMod rJ rJ rOne)
          ]),
          .ifNz rFound .nop (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W outXBase)),
            .instr (.addMod rAddr rAddr rL),
            .instr (.storeMem rAddr rXI),
            .instr (.loadConst rAddr (sramWrap W outZBase)),
            .instr (.addMod rAddr rAddr rL),
            .instr (.storeMem rAddr rZI),
            .instr (.loadConst rAddr (sramWrap W revBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.storeMem rAddr rL),
            .instr (.addMod rL rL rOne)
          ])
        ])
        (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W revBase)),
          .instr (.addMod rAddr rAddr rI),
          .instr (.storeMem rAddr rM)
        ]),
      .instr (.addMod rI rI rOne)
    ]),
    -- Pass 2: Build M × M GF(2) symplectic commutation matrix at matBase
    .instr (.loadConst rI (sramZero W)),
    .repeatN M (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W xBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rXI rAddr),
      .instr (.loadConst rAddr (sramWrap W zBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rZI rAddr),
      .instr (.loadConst rJ (sramZero W)),
      .repeatN M (SRamProg.seqList [
        .instr (.loadConst rAddr (sramWrap W xBase)),
        .instr (.addMod rAddr rAddr rJ),
        .instr (.loadMem rXJ rAddr),
        .instr (.loadConst rAddr (sramWrap W zBase)),
        .instr (.addMod rAddr rAddr rJ),
        .instr (.loadMem rZJ rAddr),
        .instr (.bitAnd rTmp rXI rZJ),
        .instr (.bitAnd rBit rZI rXJ),
        .instr (.bitXor rTmp rTmp rBit),
        .instr (.loadConst rFound (sramZero W)),
        .repeatN n (SRamProg.seqList [
          .instr (.bitAnd rBit rTmp rOne),
          .instr (.bitXor rFound rFound rBit),
          .instr (.shr rTmp rTmp 1)
        ]),
        .instr (.mulLo rAddr rI rM),
        .instr (.addMod rAddr rAddr rJ),
        .instr (.loadConst rTmp (sramWrap W matBase)),
        .instr (.addMod rAddr rAddr rTmp),
        .instr (.storeMem rAddr rFound),
        .instr (.addMod rJ rJ rOne)
      ]),
      .instr (.addMod rI rI rOne)
    ]),
    -- Pass 3: GF(2) Gaussian elimination over M × M matrix -> rRank
    .instr (.loadConst rRank (sramZero W)),
    .instr (.loadConst rK (sramZero W)),
    .repeatN M (SRamProg.seqList [
      .instr (.loadConst rFound (sramZero W)),
      .instr (.mov rI rRank),
      .repeatN M (SRamProg.seqList [
        .instr (.cmpLt rBit rI rM),
        .ifNz rBit (SRamProg.seqList [
          .ifNz rFound .nop (SRamProg.seqList [
            .instr (.mulLo rAddr rI rM),
            .instr (.addMod rAddr rAddr rK),
            .instr (.loadConst rTmp (sramWrap W matBase)),
            .instr (.addMod rAddr rAddr rTmp),
            .instr (.loadMem rBit rAddr),
            .ifNz rBit (SRamProg.seqList [
              .instr (.mov rFound rOne),
              .instr (.loadConst rJ (sramZero W)),
              .repeatN M (SRamProg.seqList [
                .instr (.mulLo rAddr rRank rM),
                .instr (.addMod rAddr rAddr rJ),
                .instr (.loadConst rTmp (sramWrap W matBase)),
                .instr (.addMod rAddr rAddr rTmp),
                .instr (.loadMem rXI rAddr),
                .instr (.mulLo rXJ rI rM),
                .instr (.addMod rXJ rXJ rJ),
                .instr (.addMod rXJ rXJ rTmp),
                .instr (.loadMem rZI rXJ),
                .instr (.storeMem rAddr rZI),
                .instr (.storeMem rXJ rXI),
                .instr (.addMod rJ rJ rOne)
              ])
            ]) .nop
          ])
        ]) .nop,
        .instr (.addMod rI rI rOne)
      ]),
      .ifNz rFound (SRamProg.seqList [
        .instr (.loadConst rI (sramZero W)),
        .repeatN M (SRamProg.seqList [
          .instr (.cmpEq rBit rI rRank),
          .ifNz rBit .nop (SRamProg.seqList [
            .instr (.mulLo rAddr rI rM),
            .instr (.addMod rAddr rAddr rK),
            .instr (.loadConst rTmp (sramWrap W matBase)),
            .instr (.addMod rAddr rAddr rTmp),
            .instr (.loadMem rBit rAddr),
            .ifNz rBit (SRamProg.seqList [
              .instr (.loadConst rJ (sramZero W)),
              .repeatN M (SRamProg.seqList [
                .instr (.mulLo rAddr rI rM),
                .instr (.addMod rAddr rAddr rJ),
                .instr (.loadConst rTmp (sramWrap W matBase)),
                .instr (.addMod rAddr rAddr rTmp),
                .instr (.loadMem rXI rAddr),
                .instr (.mulLo rXJ rRank rM),
                .instr (.addMod rXJ rXJ rJ),
                .instr (.addMod rXJ rXJ rTmp),
                .instr (.loadMem rZI rXJ),
                .instr (.bitXor rXI rXI rZI),
                .instr (.storeMem rAddr rXI),
                .instr (.addMod rJ rJ rOne)
              ])
            ]) .nop
          ]),
          .instr (.addMod rI rI rOne)
        ]),
        .instr (.addMod rRank rRank rOne)
      ]) .nop,
      .instr (.addMod rK rK rOne)
    ])
  ]

lemma sramPauliDedupAndRank_maxCoins {R M_mem W : ℕ}
    (M n xBase zBase outXBase outZBase revBase matBase : ℕ)
    (rI rJ rK rL rRank rAddr rXI rZI rXJ rZJ rTmp rBit rFound rOne rM : Fin R) :
    sramMaxCoins (sramPauliDedupAndRank (M_mem := M_mem) (W := W)
      M n xBase zBase outXBase outZBase revBase matBase
      rI rJ rK rL rRank rAddr rXI rZI rXJ rZJ rTmp rBit rFound rOne rM) = 0 := by
  simp [sramPauliDedupAndRank, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramPauliDedupAndRank_worstBitOps {R M_mem W : ℕ}
    (M n xBase zBase outXBase outZBase revBase matBase : ℕ)
    (rI rJ rK rL rRank rAddr rXI rZI rXJ rZJ rTmp rBit rFound rOne rM : Fin R) :
    sramWorstBitOps (sramPauliDedupAndRank (M_mem := M_mem) (W := W)
      M n xBase zBase outXBase outZBase revBase matBase
      rI rJ rK rL rRank rAddr rXI rZI rXJ rZJ rTmp rBit rFound rOne rM) ≤
      64 * (M ^ 3 + M ^ 2) * (sramWordWidth W) ^ 2 +
        (16 * M ^ 2 * n + 128 * M ^ 3 + 256 * M ^ 2 + 128 * M + 32) * sramWordWidth W +
        (8 * M ^ 3 + 8 * M ^ 2 + 8 * M) * sramMemOpCost M_mem W := by
  simp only [sramPauliDedupAndRank, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, sramMulCost, max_eq_left (Nat.zero_le _), max_eq_right (Nat.zero_le _)]
  have hbound : ∀ {a b : ℕ}, b ≤ a → max a b = a := fun h => max_eq_left h
  rw [hbound (by nlinarith)]
  ring_nf
  omega

end SRamLibrary

/-! ## Section 3: Strict Structural Quantum-Classical Protocol Model (`RealizedQuantumStep`, `RealizedProtocol`, `RealizedOracleProtocol`) -/

noncomputable section RealizedProtocolModel

open scoped ComplexOrder RealInnerProductSpace

/-! ### 3.1 Exact Coin-Stream Distributions for Randomized `SRamProg`s (`D6`) -/

/-- Embed a finite `K`-bit coin tuple into a `ℕ → Bool` coin stream starting at `offset`. -/
def sramCoinStream (offset K : ℕ) (cs : BitWord K) : ℕ → Bool :=
  fun i => if h : offset ≤ i ∧ i < offset + K then cs ⟨i - offset, by omega⟩ else false

/-- Output probability distribution of `P` run from `st` under `K ≥ sramMaxCoins P` independent
    fair coins, extracted via `extract : SRamState R M_mem W → α`. -/
def sramOutDistWith {α : Type} [Fintype α] [DecidableEq α] {R M_mem W : ℕ}
    (K : ℕ) (P : SRamProg R M_mem W) (st : SRamState R M_mem W)
    (extract : SRamState R M_mem W → α) : ProbDistribution α :=
  probMap (fun cs : BitWord K => extract (sramFinalState P (sramCoinStream st.coinIdx K cs) st))
    (ramUnifBitWordDist K)

/-- Canonical coin-stream output distribution of `P` using exactly `sramMaxCoins P` fair coins. -/
def sramOutDist {α : Type} [Fintype α] [DecidableEq α] {R M_mem W : ℕ}
    (P : SRamProg R M_mem W) (st : SRamState R M_mem W)
    (extract : SRamState R M_mem W → α) : ProbDistribution α :=
  sramOutDistWith (sramMaxCoins P) P st extract

/-- Bit-reversal bijection on `BitWord p_bits`. -/
def revBitWordEquiv (p_bits : ℕ) : BitWord p_bits ≃ BitWord p_bits where
  toFun cs j := cs ⟨p_bits - 1 - j.val, by omega⟩
  invFun cs j := cs ⟨p_bits - 1 - j.val, by omega⟩
  left_inv cs := by
    funext j
    exact congrArg cs (Fin.ext (by dsimp only; omega))
  right_inv cs := by
    funext j
    exact congrArg cs (Fin.ext (by dsimp only; omega))

/-- Bijection between `BitWord p_bits` and `Fin (2 ^ p_bits)` via LSB-first binary value. -/
def bitWordFinEquiv (p_bits : ℕ) : BitWord p_bits ≃ Fin (2 ^ p_bits) where
  toFun := bitWordToFinWord
  invFun := finWordToBitWord
  left_inv := finWordToBitWord_bitWordToFinWord
  right_inv := bitWordToFinWord_finWordToBitWord

/-- Bijection between `BitWord p_bits` and `Fin (2 ^ p_bits)` via MSB-first binary value. -/
def msbWordToFinEquiv (p_bits : ℕ) : BitWord p_bits ≃ Fin (2 ^ p_bits) :=
  (revBitWordEquiv p_bits).trans (bitWordFinEquiv p_bits)

private def revFinEquiv (p_bits : ℕ) : Fin p_bits ≃ Fin p_bits where
  toFun j := ⟨p_bits - 1 - j.val, by omega⟩
  invFun j := ⟨p_bits - 1 - j.val, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

private lemma wordToNat_eq_finSum : ∀ {w : ℕ} (x : BitWord w),
    wordToNat x = ∑ j : Fin w, (if x j then 1 else 0) * 2 ^ j.val
  | 0, _ => by simp [wordToNat]
  | w + 1, x => by
      change (x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ) = _
      rw [wordToNat_eq_finSum (fun i : Fin w => x i.succ), Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      · cases x 0 <;> rfl
      · refine Finset.sum_congr rfl fun i _ => by ring

lemma msbWordToFinEquiv_val (p_bits : ℕ) (cs : BitWord p_bits) :
    (msbWordToFinEquiv p_bits cs).val =
      ∑ j : Fin p_bits, (if cs j then 1 else 0) * 2 ^ (p_bits - 1 - j.val) := by
  have h1 : (msbWordToFinEquiv p_bits cs).val =
      ∑ j : Fin p_bits, (if cs ⟨p_bits - 1 - j.val, by omega⟩ then 1 else 0) * 2 ^ j.val := by
    change wordToNat (revBitWordEquiv p_bits cs) = _
    rw [wordToNat_eq_finSum]
    rfl
  rw [h1, ← Equiv.sum_comp (revFinEquiv p_bits)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [revFinEquiv, Equiv.coe_fn_mk]
  have heq : (⟨p_bits - 1 - (p_bits - 1 - j.val), by omega⟩ : Fin p_bits) = j :=
    Fin.ext (by dsimp only; omega)
  simp only [heq]

/-- Exact uniform distribution theorem for `sramUnifDyadicDraw`: `p_bits` fair coins drawn by
    `sramUnifDyadicDraw` produce the exact uniform distribution on `Fin (2 ^ p_bits)`. -/
theorem sramUnifDyadicDraw_dist {R M_mem W : ℕ}
    {p_bits : ℕ} (hp : p_bits ≤ W) {rDst rTmp : Fin R} (hne : rDst ≠ rTmp)
    (st : SRamState R M_mem W) :
    sramOutDistWith p_bits (sramUnifDyadicDraw p_bits rDst rTmp) st
      (fun s => (⟨(s.regs rDst).val % 2 ^ p_bits, Nat.mod_lt _ (Nat.two_pow_pos p_bits)⟩ : Fin (2 ^ p_bits))) =
      ramUnifFinDist (2 ^ p_bits) (Nat.two_pow_pos p_bits) := by
  ext y
  rw [sramOutDistWith, probMap_apply]
  have hfun : ∀ cs : BitWord p_bits,
      (⟨((sramFinalState (sramUnifDyadicDraw p_bits rDst rTmp)
          (sramCoinStream st.coinIdx p_bits cs) st).regs rDst).val % 2 ^ p_bits,
        Nat.mod_lt _ (Nat.two_pow_pos p_bits)⟩ : Fin (2 ^ p_bits)) =
      msbWordToFinEquiv p_bits cs := by
    intro cs
    apply Fin.ext
    dsimp only
    have hsp := sramUnifDyadicDraw_spec hp hne (sramCoinStream st.coinIdx p_bits cs) st
    have heq_val : ((sramFinalState (sramUnifDyadicDraw p_bits rDst rTmp)
        (sramCoinStream st.coinIdx p_bits cs) st).regs rDst).val =
        (msbWordToFinEquiv p_bits cs).val := by
      rw [hsp.1, msbWordToFinEquiv_val]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : st.coinIdx ≤ st.coinIdx + j.val ∧ st.coinIdx + j.val < st.coinIdx + p_bits := by omega
      simp only [sramCoinStream, hlt, and_self, ↓reduceDIte]
      have hj : (⟨st.coinIdx + j.val - st.coinIdx, by omega⟩ : Fin p_bits) = j :=
        Fin.ext (by dsimp only; omega)
      simp only [hj]
    rw [heq_val]
    exact Nat.mod_eq_of_lt (msbWordToFinEquiv p_bits cs).isLt
  simp_rw [hfun]
  rw [Finset.sum_eq_single ((msbWordToFinEquiv p_bits).symm y)]
  · change (1 : ℝ) / (2 : ℝ) ^ p_bits = (1 : ℝ) / ((2 ^ p_bits : ℕ) : ℝ)
    push_cast; rfl
  · intro cs hcs hne_cs
    exfalso
    exact hne_cs (((msbWordToFinEquiv p_bits).eq_symm_apply).mpr
      (Finset.mem_filter.mp hcs).2)
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (msbWordToFinEquiv p_bits).apply_symm_apply y⟩

/-- Exact weight-proportional distribution theorem for `sramBuildAndSampleCDF` (`D6`):
    materializing the cumulative table from weights summing to `2 ^ p_bits` (`≥ 2 * D * memOpCost`
    bitOps) and drawing `p_bits` fair coins followed by Word-RAM binary search produces exact
    probability `w_j / 2 ^ p_bits` for every `j : Fin D`. -/
theorem sramBuildAndSampleCDF_dist {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D wBase cBase p_bits : ℕ} (hD : 1 ≤ D) (hp : p_bits ≤ W)
    (hw_fit : wBase + D ≤ M_mem) (hc_fit : cBase + D + 1 ≤ M_mem)
    (h2D_lt : 2 * D < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + D ≤ cBase ∨ cBase + D + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (h01 : rIdx ≠ rAcc) (h02 : rIdx ≠ rAddr) (h03 : rIdx ≠ rVal) (h04 : rIdx ≠ rOne)
    (h12 : rAcc ≠ rAddr) (h13 : rAcc ≠ rVal) (h14 : rAcc ≠ rOne)
    (h23 : rAddr ≠ rVal) (h24 : rAddr ≠ rOne) (h34 : rVal ≠ rOne)
    (hTT : rTarget ≠ rTmp)
    (hT1 : rTarget ≠ rLo) (hT2 : rTarget ≠ rHi) (hT3 : rTarget ≠ rMid)
    (hT4 : rTarget ≠ rAddr) (hT5 : rTarget ≠ rVal) (hT6 : rTarget ≠ rCmp)
    (hB12 : rLo ≠ rHi) (hB13 : rLo ≠ rMid) (hB14 : rLo ≠ rAddr) (hB15 : rLo ≠ rVal) (hB16 : rLo ≠ rCmp)
    (hB23 : rHi ≠ rMid) (hB24 : rHi ≠ rAddr) (hB25 : rHi ≠ rVal) (hB26 : rHi ≠ rCmp)
    (hB34 : rMid ≠ rAddr) (hB35 : rMid ≠ rVal) (hB36 : rMid ≠ rCmp)
    (hB46 : rAddr ≠ rCmp) (hB56 : rVal ≠ rCmp)
    (st : SRamState R M_mem W)
    (hsum_eq : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) = 2 ^ p_bits)
    (h2p_lt : 2 ^ p_bits < 2 ^ W) (j : Fin D) :
    (sramOutDistWith p_bits
      (sramBuildAndSampleCDF D wBase cBase p_bits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
      st
      (fun s => (⟨(s.regs rLo).val % D, Nat.mod_lt _ (by omega)⟩ : Fin D)) j : ℝ) =
      ((st.mem ⟨wBase + j.val, by omega⟩).val : ℝ) / ((2 ^ p_bits : ℕ) : ℝ) := by
  have hM_pos : 0 < M_mem := by omega
  let w : Fin D → ℕ := fun i => (st.mem ⟨wBase + i.val, by omega⟩).val
  let cum : ℕ → ℕ := fun m => ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < m), w i
  have hcum_mono : ∀ {a b : ℕ}, a ≤ b → cum a ≤ cum b := fun {a b} hab =>
    Finset.sum_le_sum_of_subset fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hcum_succ : ∀ i : Fin D, cum (i.val + 1) = cum i.val + w i := by
    intro i
    have hfilt : Finset.univ.filter (fun r : Fin D => r.val < i.val + 1) =
        insert i (Finset.univ.filter (fun r : Fin D => r.val < i.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun r : Fin D => r.val < i.val) := by simp
    change ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < i.val + 1), w r = _
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hcumD : cum D = 2 ^ p_bits := by
    have hfilt : Finset.univ.filter (fun r : Fin D => r.val < D) = Finset.univ := by
      ext r; simp
    change ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < D), w r = 2 ^ p_bits
    rw [hfilt]; exact hsum_eq
  have hcum0 : cum 0 = 0 := by
    have hfilt : Finset.univ.filter (fun r : Fin D => r.val < 0) = ∅ := by ext r; simp
    change ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < 0), w r = 0
    rw [hfilt, Finset.sum_empty]
  have hsum_lt : (∑ i : Fin D, w i) < 2 ^ W := by rw [hsum_eq]; exact h2p_lt
  have hpoint : ∀ cs : BitWord p_bits,
      (⟨((sramFinalState
        (sramBuildAndSampleCDF D wBase cBase p_bits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
        (sramCoinStream st.coinIdx p_bits cs) st).regs rLo).val % D,
        Nat.mod_lt _ (by omega)⟩ : Fin D) = j ↔
      cum j.val ≤ (msbWordToFinEquiv p_bits cs).val ∧
        (msbWordToFinEquiv p_bits cs).val < cum (j.val + 1) := by
    intro cs
    let coins := sramCoinStream st.coinIdx p_bits cs
    let st1 := sramFinalState (sramBuildCumTable D wBase cBase rIdx rAcc rAddr rVal rOne) coins st
    let st2 := sramFinalState (sramUnifDyadicDraw p_bits rTarget rTmp) coins st1
    let st3 := sramFinalState (sramBinSearchCumTable D cBase rTarget rLo rHi rMid rAddr rVal rCmp) coins st2
    have hst3 : sramFinalState
        (sramBuildAndSampleCDF D wBase cBase p_bits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins st = st3 := rfl
    rw [hst3]
    have h1 := sramBuildCumTable_spec hW hw_fit hc_fit hM_lt hdisj
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 coins st hsum_lt
    have h2 := sramUnifDyadicDraw_spec hp hTT coins st1
    have ht_eq : (st2.regs rTarget).val = (msbWordToFinEquiv p_bits cs).val := by
      rw [h2.1, msbWordToFinEquiv_val, h1.2.2]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt : st.coinIdx ≤ st.coinIdx + r.val ∧ st.coinIdx + r.val < st.coinIdx + p_bits := by omega
      simp only [coins, sramCoinStream, hlt, and_self, ↓reduceDIte]
      have hr : (⟨st.coinIdx + r.val - st.coinIdx, by omega⟩ : Fin p_bits) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [hr]
    have hst2_mem : st2.mem = st1.mem := h2.2.1
    have hcum0_st2 : (st2.mem ⟨cBase, by omega⟩).val ≤ (st2.regs rTarget).val := by
      rw [hst2_mem]
      have h0 := h1.1 0 (Nat.zero_le D)
      have h0eq : (⟨cBase, by omega⟩ : Fin M_mem) = ⟨cBase + 0, by omega⟩ := by ext; simp
      rw [h0eq, h0]
      change cum 0 ≤ (st2.regs rTarget).val
      rw [hcum0]; exact Nat.zero_le _
    have hcumD_st2 : (st2.regs rTarget).val < (st2.mem ⟨cBase + D, by omega⟩).val := by
      rw [hst2_mem, h1.1 D le_rfl, ht_eq]
      have : (∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < D), w i) = 2 ^ p_bits := hcumD
      rw [this]; exact (msbWordToFinEquiv p_bits cs).isLt
    have h3 := sramBinSearchCumTable_spec hW hD hc_fit h2D_lt hM_lt
      hT1 hT2 hT3 hT4 hT5 hT6 hB12 hB13 hB14 hB15 hB16 hB23 hB24 hB25 hB26 hB34 hB35 hB36
      h23 hB46 hB56 coins st2 hcum0_st2 hcumD_st2
    rcases h3 with ⟨hj_lt, hlo_le, hhi_gt, _, _⟩
    change (st3.regs rLo).val < D at hj_lt
    change (st2.readMemNat (cBase + (st3.regs rLo).val)).val ≤ (st2.regs rTarget).val at hlo_le
    change (st2.regs rTarget).val < (st2.readMemNat (cBase + (st3.regs rLo).val + 1)).val at hhi_gt
    have hread : ∀ (m : ℕ) (hm : m ≤ D), (st2.readMemNat (cBase + m)).val = cum m := fun m hm => by
      have hltM : cBase + m < M_mem := by omega
      simp only [SRamState.readMemNat, hM_pos, ↓reduceDIte, Nat.mod_eq_of_lt hltM, hst2_mem]
      exact h1.1 m hm
    rw [hread _ (le_of_lt hj_lt), ht_eq] at hlo_le
    rw [show cBase + (st3.regs rLo).val + 1 = cBase + ((st3.regs rLo).val + 1) by omega,
      hread _ (by omega), ht_eq] at hhi_gt
    constructor
    · intro heq
      have hval : (st3.regs rLo).val = j.val := by
        have := congrArg Fin.val heq
        dsimp only at this
        rwa [Nat.mod_eq_of_lt hj_lt] at this
      rw [← hval]; exact ⟨hlo_le, hhi_gt⟩
    · intro ⟨hge, hlt⟩
      ext
      dsimp only
      rw [Nat.mod_eq_of_lt hj_lt]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hcum_mono (show (st3.regs rLo).val + 1 ≤ j.val by omega); omega
      · have := hcum_mono (show j.val + 1 ≤ (st3.regs rLo).val by omega); omega
  rw [sramOutDistWith, probMap_apply]
  have hfilt : (Finset.univ.filter fun cs : BitWord p_bits =>
      (⟨((sramFinalState
        (sramBuildAndSampleCDF D wBase cBase p_bits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
        (sramCoinStream st.coinIdx p_bits cs) st).regs rLo).val % D,
        Nat.mod_lt _ (by omega)⟩ : Fin D) = j) =
      Finset.univ.filter (fun cs : BitWord p_bits =>
        cum j.val ≤ (msbWordToFinEquiv p_bits cs).val ∧
          (msbWordToFinEquiv p_bits cs).val < cum (j.val + 1)) := by
    ext cs; simp [hpoint]
  rw [hfilt]
  have hcard : (Finset.univ.filter (fun cs : BitWord p_bits =>
      cum j.val ≤ (msbWordToFinEquiv p_bits cs).val ∧
        (msbWordToFinEquiv p_bits cs).val < cum (j.val + 1))).card = w j := by
    have hbij : (Finset.univ.filter (fun cs : BitWord p_bits =>
        cum j.val ≤ (msbWordToFinEquiv p_bits cs).val ∧
          (msbWordToFinEquiv p_bits cs).val < cum (j.val + 1))).card =
        (Finset.univ.filter (fun t : Fin (2 ^ p_bits) =>
          cum j.val ≤ t.val ∧ t.val < cum (j.val + 1))).card := by
      refine Finset.card_bij (fun cs _ => msbWordToFinEquiv p_bits cs) ?_ ?_ ?_
      · intro cs hcs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢; exact hcs
      · intro a _ b _ hab; exact (msbWordToFinEquiv p_bits).injective hab
      · intro t ht
        refine ⟨(msbWordToFinEquiv p_bits).symm t, ?_, (msbWordToFinEquiv p_bits).apply_symm_apply t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        simpa [(msbWordToFinEquiv p_bits).apply_symm_apply] using ht
    rw [hbij]
    have hle_D : cum (j.val + 1) ≤ 2 ^ p_bits := by
      rw [← hcumD]; exact hcum_mono (by omega)
    have hico : (Finset.univ.filter (fun t : Fin (2 ^ p_bits) =>
        cum j.val ≤ t.val ∧ t.val < cum (j.val + 1))).card =
        (Finset.Ico (cum j.val) (cum (j.val + 1))).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ico.mpr ht
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        refine ⟨⟨m, lt_of_lt_of_le h2 hle_D⟩, ?_, rfl⟩
        simp [h1, h2]
    rw [hico, Nat.card_Ico, hcum_succ j]; omega
  have hsum_const : ∑ _cs ∈ Finset.univ.filter (fun cs : BitWord p_bits =>
        cum j.val ≤ (msbWordToFinEquiv p_bits cs).val ∧
          (msbWordToFinEquiv p_bits cs).val < cum (j.val + 1)),
      ((ramUnifBitWordDist p_bits _cs) : ℝ) =
      ((w j : ℕ) : ℝ) / ((2 ^ p_bits : ℕ) : ℝ) := by
    have hval : ∀ cs : BitWord p_bits, (ramUnifBitWordDist p_bits cs : ℝ) = 1 / (2 : ℝ) ^ p_bits :=
      fun _ => rfl
    simp_rw [hval]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  exact hsum_const

/-! ### 3.2 Realized Quantum Steps (`RealizedQuantumStep`) & Born-Rule POVM -/

/-- Canonical wire-layout equivalence flattening `k` copies of an `n`-qubit register plus
    `q_anc` ancilla qubits into a single `(k * n + q_anc)`-qubit register. -/
def batchAncEquiv (k n q_anc : ℕ) :
    (Fin k → QubitVec n) × QubitVec q_anc ≃ QubitVec (k * n + q_anc) where
  toFun p idx :=
    if h : idx.val < k * n then
      if hn : 0 < n then
        p.1 ⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩ ⟨idx.val % n, Nat.mod_lt _ hn⟩
      else
        False.elim (by
          have hn0 : n = 0 := by omega
          subst hn0; simp at h)
    else
      p.2 ⟨idx.val - k * n, by omega⟩
  invFun v :=
    (fun c j => v ⟨c.val * n + j.val, by
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hc : c.val + 1 ≤ k := c.isLt
      have hmul : (c.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hc
      nlinarith [j.isLt]⟩,
     fun r => v ⟨k * n + r.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨xs, a⟩
    apply Prod.ext
    · funext c j
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hc : c.val + 1 ≤ k := c.isLt
      have hmul : (c.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hc
      have hlt : c.val * n + j.val < k * n := by nlinarith [j.isLt]
      simp only [hlt, hn, ↓reduceDIte]
      have h1 : (⟨(c.val * n + j.val) / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩ : Fin k) = c :=
        Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero])
      have h2 : (⟨(c.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
        Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
      rw [h1, h2]
    · funext r
      have hge : ¬ (k * n + r.val < k * n) := by omega
      simp only [hge, ↓reduceDIte]
      exact congrArg a (Fin.ext (by dsimp only; omega))
  right_inv v := by
    funext idx
    dsimp only
    by_cases h : idx.val < k * n
    · have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0; simp at h
      simp only [h, hn, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; have hdm := Nat.div_add_mod idx.val n; rw [mul_comm] at hdm; exact hdm))
    · simp only [h, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; omega))

/-- Ancilla-`|0^{q_anc}⟩` preparation isometry directly into `QubitVec (k * n + q_anc)`. -/
def batchAncEmbed (k n q_anc : ℕ) :
    Matrix (QubitVec (k * n + q_anc)) (Fin k → QubitVec n) ℂ :=
  Matrix.of fun z x => if (batchAncEquiv k n q_anc).symm z = (x, (fun _ => (0 : Qubit))) then 1 else 0

lemma batchAncEmbed_isometry (k n q_anc : ℕ) :
    (batchAncEmbed k n q_anc)ᴴ * batchAncEmbed k n q_anc = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, batchAncEmbed, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (batchAncEquiv k n q_anc (x, fun _ => (0 : Qubit)))]
  · rw [(batchAncEquiv k n q_anc).symm_apply_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · intro z _ hz
    have hne : (batchAncEquiv k n q_anc).symm z ≠ (x, fun _ => (0 : Qubit)) := fun h =>
      hz ((batchAncEquiv k n q_anc).symm.injective (by rw [h, (batchAncEquiv k n q_anc).symm_apply_apply]))
    simp [hne]
  · simp

lemma batchAncEmbed_mulVec_norm_one (k n q_anc : ℕ) (ψ : Ket (Fin k → QubitVec n)) :
    ‖WithLp.toLp 2 (batchAncEmbed k n q_anc *ᵥ ψ.vec)‖ = 1 := by
  have hsqC : ((‖WithLp.toLp 2 (batchAncEmbed k n q_anc *ᵥ ψ.vec)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have hterm : ∀ z, ((‖(batchAncEmbed k n q_anc *ᵥ ψ.vec) z‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ ((batchAncEmbed k n q_anc *ᵥ ψ.vec) z) * (batchAncEmbed k n q_anc *ᵥ ψ.vec) z :=
      fun z => by
        rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    have hmul : ∀ z, (batchAncEmbed k n q_anc *ᵥ ψ.vec) z =
        if ((batchAncEquiv k n q_anc).symm z).2 = (fun _ => (0 : Qubit)) then
          ψ.vec ((batchAncEquiv k n q_anc).symm z).1
        else 0 := fun z => by
      simp only [Matrix.mulVec, dotProduct, batchAncEmbed, Matrix.of_apply]
      by_cases ha : ((batchAncEquiv k n q_anc).symm z).2 = (fun _ => (0 : Qubit))
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_eq_single ((batchAncEquiv k n q_anc).symm z).1]
        · have hpair : (batchAncEquiv k n q_anc).symm z =
              (((batchAncEquiv k n q_anc).symm z).1, fun _ => (0 : Qubit)) :=
            Prod.ext rfl ha
          have hite : (if (batchAncEquiv k n q_anc).symm z =
              (((batchAncEquiv k n q_anc).symm z).1, fun _ => (0 : Qubit)) then (1 : ℂ) else 0) = 1 :=
            ite_eq_left_iff.mpr (fun h => absurd hpair h)
          rw [hite, one_mul]
        · intro x _ hx
          have hne : (batchAncEquiv k n q_anc).symm z ≠ (x, fun _ => (0 : Qubit)) := fun h =>
            hx (congrArg Prod.fst h).symm
          simp [hne]
        · simp
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (batchAncEquiv k n q_anc).symm z ≠ (x, fun _ => (0 : Qubit)) := fun h =>
          ha (congrArg Prod.snd h)
        simp [hne]
    simp_rw [hmul]
    calc ∑ z : QubitVec (k * n + q_anc),
            starRingEnd ℂ (if ((batchAncEquiv k n q_anc).symm z).2 = (fun _ => (0 : Qubit))
              then ψ.vec ((batchAncEquiv k n q_anc).symm z).1 else 0) *
            (if ((batchAncEquiv k n q_anc).symm z).2 = (fun _ => (0 : Qubit))
              then ψ.vec ((batchAncEquiv k n q_anc).symm z).1 else 0)
        = ∑ p : (Fin k → QubitVec n) × QubitVec q_anc,
            starRingEnd ℂ (if p.2 = (fun _ => (0 : Qubit)) then ψ.vec p.1 else 0) *
            (if p.2 = (fun _ => (0 : Qubit)) then ψ.vec p.1 else 0) := by
          rw [← Equiv.sum_comp (batchAncEquiv k n q_anc)]
          refine Finset.sum_congr rfl fun p _ => by simp [(batchAncEquiv k n q_anc).symm_apply_apply]
      _ = ∑ x : Fin k → QubitVec n, ∑ a : QubitVec q_anc,
            starRingEnd ℂ (if a = (fun _ => (0 : Qubit)) then ψ.vec x else 0) *
            (if a = (fun _ => (0 : Qubit)) then ψ.vec x else 0) := Fintype.sum_prod_type _
      _ = 1 := by
          have hinner : ∀ x : Fin k → QubitVec n,
              ∑ a : QubitVec q_anc,
                starRingEnd ℂ (if a = (fun _ => (0 : Qubit)) then ψ.vec x else 0) *
                  (if a = (fun _ => (0 : Qubit)) then ψ.vec x else 0) =
                ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := fun x => by
            rw [Finset.sum_eq_single (fun _ : Fin q_anc => (0 : Qubit))]
            · simp only [↓reduceIte]
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro a _ ha; simp [ha]
            · simp
          simp_rw [hinner, ← Complex.ofReal_sum, ψ.normalized', Complex.ofReal_one]
  have hsq : ‖WithLp.toLp 2 (batchAncEmbed k n q_anc *ᵥ ψ.vec)‖ ^ 2 = 1 :=
    Complex.ofReal_injective hsqC
  nlinarith [norm_nonneg (WithLp.toLp 2 (batchAncEmbed k n q_anc *ᵥ ψ.vec))]

private lemma unitary_mul_batchAncEmbed_isometry (k n q_anc : ℕ)
    (U : Matrix (QubitVec (k * n + q_anc)) (QubitVec (k * n + q_anc)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (k * n + q_anc)) ℂ) :
    (U * batchAncEmbed k n q_anc)ᴴ * (U * batchAncEmbed k n q_anc) = 1 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  calc (U * batchAncEmbed k n q_anc)ᴴ * (U * batchAncEmbed k n q_anc)
      = (batchAncEmbed k n q_anc)ᴴ * (Uᴴ * U) * batchAncEmbed k n q_anc := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU, Matrix.mul_one, batchAncEmbed_isometry]

/-- Computational-basis POVM on `k` copies of `QubitVec n` obtained by preparing `|0^{q_anc}⟩`,
    applying unitary `U ∈ U(2^{k*n + q_anc})`, and measuring all `k*n + q_anc` qubits in the
    computational basis. -/
def realizedUnitaryCompPOVM (k n q_anc : ℕ)
    (U : Matrix (QubitVec (k * n + q_anc)) (QubitVec (k * n + q_anc)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (k * n + q_anc)) ℂ) :
    POVM (QubitVec (k * n + q_anc)) (Fin k → QubitVec n) :=
  isoPullbackPOVM (U * batchAncEmbed k n q_anc)
    (unitary_mul_batchAncEmbed_isometry k n q_anc U hU)
    (stdBasisPOVM (QubitVec (k * n + q_anc)))

/-- Uniform mixed-state TV bound between two realized unitary POVMs up to global phase `φ`. -/
theorem realizedUnitaryCompPOVM_tvDist_le_opNorm_phase (k n q_anc : ℕ)
    (U₁ U₂ : Matrix (QubitVec (k * n + q_anc)) (QubitVec (k * n + q_anc)) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec (k * n + q_anc)) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec (k * n + q_anc)) ℂ)
    (φ : ℝ) (ρ : MState (Fin k → QubitVec n)) :
    tvDist ((realizedUnitaryCompPOVM k n q_anc U₁ hU₁).measure ρ)
           ((realizedUnitaryCompPOVM k n q_anc U₂ hU₂).measure ρ) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
  refine isoPullbackPOVM_tvDist_le_phase _ _ _ _ (stdBasisPOVM _) φ _ (fun ψ => ?_) ρ
  let x : EuclideanSpace ℂ (QubitVec (k * n + q_anc)) :=
    WithLp.toLp 2 (batchAncEmbed k n q_anc *ᵥ ψ.vec)
  have hx : ‖x‖ = 1 := batchAncEmbed_mulVec_norm_one k n q_anc ψ
  have heq : Complex.exp (Complex.I * (φ : ℂ)) •
        WithLp.toLp 2 ((U₁ * batchAncEmbed k n q_anc) *ᵥ ψ.vec) -
      WithLp.toLp 2 ((U₂ * batchAncEmbed k n q_anc) *ᵥ ψ.vec) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x := by
    ext p
    simp [x, ← Matrix.mulVec_mulVec]
  rw [heq]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one]

/-- Zero-copy classical fair-coin POVM on `Fin 0 → QubitVec n` drawing `c` independent fair bits. -/
def realizedCoinPOVM (n c : ℕ) : POVM (BitWord c) (Fin 0 → QubitVec n) where
  mats _ := ((1 : ℝ) / (2 : ℝ) ^ c) • (1 : HermitianMat (Fin 0 → QubitVec n) ℂ)
  nonneg _ := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ c := by positivity
    have hEq : (((1 : ℝ) / (2 : ℝ) ^ c) : ℝ) •
          (1 : Matrix (Fin 0 → QubitVec n) (Fin 0 → QubitVec n) ℂ) =
        ((((1 : ℝ) / (2 : ℝ) ^ c) : ℝ) : ℂ) •
          (1 : Matrix (Fin 0 → QubitVec n) (Fin 0 → QubitVec n) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hEq]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hnn)
  normalized := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h1 : (((2 ^ c : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ c)) = 1 := by
      have hpos : (2 : ℝ) ^ c ≠ 0 := by positivity
      push_cast; field_simp
    rw [h1, one_smul]

lemma realizedCoinPOVM_measure (n c : ℕ) (ρ : MState (Fin 0 → QubitVec n)) :
    (realizedCoinPOVM n c).measure ρ = ramUnifBitWordDist c := by
  ext cs
  change Complex.re ((((1 : ℝ) / (2 : ℝ) ^ c) • (1 : HermitianMat _ ℂ)).mat * ρ.m).trace =
    (1 : ℝ) / (2 : ℝ) ^ c
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change ((1 : ℝ) / (2 : ℝ) ^ c) * ρ.M.trace = (1 : ℝ) / (2 : ℝ) ^ c
  rw [ρ.tr, mul_one]

/-- **Strict Structural Quantum Measurement Step (`RealizedQuantumStep`):**
    Contains ONLY the physical batch size `k ≤ B`, ancilla count `q_anc`, and the actual
    Clifford+T gate list `circuit : List (CliffordTGate (k * n + q_anc))`.
    Gate count, live qubit count, and Born-rule POVM are ALL structurally derived — NEVER
    supplied as unchecked caller annotations. -/
structure RealizedQuantumStep (n B : ℕ) where
  k : ℕ
  hk : k ≤ B
  q_anc : ℕ
  circuit : List (CliffordTGate (k * n + q_anc))

namespace RealizedQuantumStep

/-- Structurally derived number of simultaneously live qubits (`k * n + q_anc`). -/
def stepLiveQubits {n B : ℕ} (s : RealizedQuantumStep n B) : ℕ :=
  s.k * n + s.q_anc

/-- Structurally derived number of executed Clifford+T gates (`circuit.length`). -/
def stepGateCount {n B : ℕ} (s : RealizedQuantumStep n B) : ℕ :=
  s.circuit.length

/-- Structurally derived physical POVM: `evalCliffordTWord s.circuit` on `k` copies + `|0^{q_anc}⟩`,
    followed by computational-basis readout. -/
def stepPOVM {n B : ℕ} (s : RealizedQuantumStep n B) :
    POVM (QubitVec (s.k * n + s.q_anc)) (Fin s.k → QubitVec n) :=
  realizedUnitaryCompPOVM s.k n s.q_anc (evalCliffordTWord s.circuit)
    (evalCliffordTWord_mem_unitary s.circuit)

/-- Impossibility (`COST` Check): a nonempty Clifford+T circuit CANNOT have `0` gates. -/
theorem stepGateCount_pos_of_nonempty {n B : ℕ} (s : RealizedQuantumStep n B)
    (hne : s.circuit ≠ []) : 1 ≤ s.stepGateCount :=
  List.length_pos_of_ne_nil hne

/-- Impossibility (`COST` Check): live qubits are always at least `k * n`. -/
theorem stepLiveQubits_ge_data {n B : ℕ} (s : RealizedQuantumStep n B) :
    s.k * n ≤ s.stepLiveQubits :=
  Nat.le_add_right _ _

/-- Impossibility (`COST` Check): any measurement on `k ≥ 1` copies of `n ≥ 1` qubits CANNOT
    have `0` live qubits. -/
theorem stepLiveQubits_pos_of_pos {n B : ℕ} (s : RealizedQuantumStep n B)
    (hk : 1 ≤ s.k) (hn : 1 ≤ n) : 1 ≤ s.stepLiveQubits := by
  have hkn : 1 ≤ s.k * n := Nat.mul_le_mul hk hn
  exact hkn.trans (stepLiveQubits_ge_data s)

end RealizedQuantumStep

/-! ### 3.3 Zero-HOAS Structural Quantum-Classical Protocol (`RealizedProtocol`) -/

/-- Write `q` computational-basis readout bits `y : QubitVec q` into `mem[outAddr .. outAddr + q - 1]`. -/
def writeMeasBits {R M_mem W q : ℕ} (outAddr : ℕ) (y : QubitVec q)
    (st : SRamState R M_mem W) : SRamState R M_mem W :=
  Fin.foldl q (fun s i => s.writeMemNat (outAddr + i.val) (sramWrap W (y i).val)) st

/-- Add `extra` classical bit-operations to the root node of a `CostedBatchProtocol` without
    altering its erased `AdaptiveBatchProtocol`, transcripts, or output law. -/
def addRootBitOps {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (extra : ℕ) :
    CostedBatchProtocol d Out B → CostedBatchProtocol d Out B
  | .halt out b q => .halt out (extra + b) q
  | .step k hk m hm Λ g o b q next => .step k hk m hm Λ g o (extra + b) q next

lemma addRootBitOps_toProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B) :
    (addRootBitOps extra P).toProtocol = P.toProtocol := by
  cases P <;> rfl

lemma addRootBitOps_transcriptCopies {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addRootBitOps extra P).Transcript) :
    CostedBatchProtocol.transcriptCopies τ =
      CostedBatchProtocol.transcriptCopies (P := P)
        (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol extra P)) τ) := by
  cases P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next => rfl

lemma addRootBitOps_transcriptGates {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addRootBitOps extra P).Transcript) :
    CostedBatchProtocol.transcriptGates τ =
      CostedBatchProtocol.transcriptGates (P := P)
        (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol extra P)) τ) := by
  cases P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next => rfl

lemma addRootBitOps_transcriptOracleCalls {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addRootBitOps extra P).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ =
      CostedBatchProtocol.transcriptOracleCalls (P := P)
        (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol extra P)) τ) := by
  cases P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next => rfl

lemma addRootBitOps_transcriptBitOps {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addRootBitOps extra P).Transcript) :
    CostedBatchProtocol.transcriptBitOps τ =
      extra + CostedBatchProtocol.transcriptBitOps (P := P)
        (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol extra P)) τ) := by
  cases P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next =>
      rcases τ with ⟨y, t⟩
      change (extra + b) + CostedBatchProtocol.transcriptBitOps t =
        extra + (b + CostedBatchProtocol.transcriptBitOps t)
      omega

lemma addRootBitOps_transcriptPeakQubits {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addRootBitOps extra P).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ =
      CostedBatchProtocol.transcriptPeakQubits (P := P)
        (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol extra P)) τ) := by
  cases P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next => rfl

/-- **Strict Zero-HOAS Structural Quantum-Classical Protocol AST (`RealizedProtocol`):**
    - `halt`: stop and return the current `SRamState R M_mem W`.
    - `runSRam prog cont`: execute the primitive Word-RAM program `prog` (charging its exact
      structural `sramBitOps` and drawing `sramMaxCoins prog` fair coins if nonzero), then `cont`.
    - `ifRegNz rCond thenP elseP`: adaptive classical control branch on register `rCond`
      (charging `sramWordWidth W` bitOps for the zero test).
    - `seqLoop iters body cont`: repeat `body` sequentially `iters` times (preserving state across
      iterations), then execute `cont`.
    - `qMeasureStatic step outAddr cont`: execute the static Clifford+T circuit `step.circuit`
      on `step.k` copies + `|0^{step.q_anc}⟩`, structurally charging `step.stepGateCount` gates,
      `step.stepLiveQubits` live qubits, and `step.stepLiveQubits * sramMemOpCost M_mem W` bitOps
      to store the readout bits into `mem[outAddr ..]`, then run `cont`.
    - `qMeasureDynamic k hk q_anc gateBufAddr rLen maxLen outAddr cont`: decode a dynamically
      synthesized Clifford+T circuit of length `min (regs rLen) maxLen` from `mem[gateBufAddr ..]`,
      structurally charging its decoded `circuit.length` gates, `k * n + q_anc` live qubits, and
      `(min (regs rLen) maxLen + (k * n + q_anc)) * sramMemOpCost M_mem W` bitOps, then run `cont`. -/
inductive RealizedProtocol (n B R M_mem W : ℕ) : Type where
  | halt
  | runSRam (prog : SRamProg R M_mem W) (cont : RealizedProtocol n B R M_mem W)
  | ifRegNz (rCond : Fin R) (thenP elseP : RealizedProtocol n B R M_mem W)
  | seqLoop (iters : ℕ) (body cont : RealizedProtocol n B R M_mem W)
  | qMeasureStatic (step : RealizedQuantumStep n B) (outAddr : ℕ)
      (cont : RealizedProtocol n B R M_mem W)
  | qMeasureDynamic (k : ℕ) (hk : k ≤ B) (q_anc : ℕ)
      (gateBufAddr : ℕ) (rLen : Fin R) (maxLen : ℕ) (outAddr : ℕ)
      (cont : RealizedProtocol n B R M_mem W)

namespace RealizedProtocol

/-- Structural CPS iteration helper (structurally recursive in `iters`, zero `termination_by`). -/
def iterK {α : Type} {β : Type 1} (step : α → (α → β) → β) : ℕ → α → (α → β) → β
  | 0, st, k => k st
  | m + 1, st, k => step st (fun st' => iterK step m st' k)

/-- Sequential composition of two `RealizedProtocol`s. -/
def compose {n B R M_mem W : ℕ} :
    RealizedProtocol n B R M_mem W → RealizedProtocol n B R M_mem W →
      RealizedProtocol n B R M_mem W
  | .halt, Q => Q
  | .runSRam p c, Q => .runSRam p (c.compose Q)
  | .ifRegNz r t e, Q => .ifRegNz r (t.compose Q) (e.compose Q)
  | .seqLoop m body c, Q => .seqLoop m body (c.compose Q)
  | .qMeasureStatic s outAddr c, Q => .qMeasureStatic s outAddr (c.compose Q)
  | .qMeasureDynamic k hk qa buf rL mL outAddr c, Q =>
      .qMeasureDynamic k hk qa buf rL mL outAddr (c.compose Q)

/-- Canonical CPS compiler from `RealizedProtocol` to `CostedBatchProtocol`.
    Every single quantum gate count, live qubit count, and classical bit-op count is structurally
    derived from the executed circuits and primitive `SRamProg` steps. -/
def toCostedK {n B R M_mem W : ℕ} {Out : Type} :
    RealizedProtocol n B R M_mem W →
    SRamState R M_mem W →
    (SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) →
    CostedBatchProtocol (QubitVec n) Out B
  | .halt, st, k => k st
  | .runSRam prog cont, st, k =>
      if sramMaxCoins prog = 0 then
        let res := execSRam prog (fun _ => false) st
        addRootBitOps res.2 (toCostedK cont res.1 k)
      else
        CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (sramMaxCoins prog))
          0 0 0 0 (fun cs =>
            let res := execSRam prog (sramCoinStream st.coinIdx (sramMaxCoins prog) cs) st
            addRootBitOps res.2 (toCostedK cont res.1 k))
  | .ifRegNz rCond thenP elseP, st, k =>
      addRootBitOps (sramWordWidth W)
        (if (st.regs rCond).val ≠ 0 then toCostedK thenP st k else toCostedK elseP st k)
  | .seqLoop iters body cont, st, k =>
      iterK (toCostedK body) iters st (fun st' => toCostedK cont st' k)
  | .qMeasureStatic step outAddr cont, st, k =>
      CostedBatchProtocol.measure step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
  | .qMeasureDynamic k_c hk q_anc gateBufAddr rLen maxLen outAddr cont, st, k =>
      let len := min (st.regs rLen).val maxLen
      let q := k_c * n + q_anc
      let circ := readGateBuf st gateBufAddr len q
      let step : RealizedQuantumStep n B := ⟨k_c, hk, q_anc, circ⟩
      CostedBatchProtocol.measure step.hk step.stepPOVM
        step.stepGateCount 0 ((len + q) * sramMemOpCost M_mem W) step.stepLiveQubits
        (fun y => toCostedK cont (writeMeasBits outAddr y st) k)

/-- Compile a `RealizedProtocol` starting from `init` into a `CostedBatchProtocol`. -/
def toCosted {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) :
    CostedBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  toCostedK P init (fun st => .halt st 0 0)

/-- Compile a `RealizedProtocol` into an `AdaptiveBatchProtocol`. -/
def toAdaptive {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) :
    AdaptiveBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  (P.toCosted init).toProtocol

lemma toCostedK_compose {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P Q : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B),
      toCostedK (P.compose Q) st k = toCostedK P st (fun st' => toCostedK Q st' k)
  | .halt, _, _, _ => rfl
  | .runSRam prog cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      split_ifs
      · rw [toCostedK_compose cont Q]
      · congr 1; funext cs; rw [toCostedK_compose cont Q]
  | .ifRegNz rCond thenP elseP, Q, st, k => by
      dsimp only [compose, toCostedK]
      split_ifs
      · rw [toCostedK_compose thenP Q]
      · rw [toCostedK_compose elseP Q]
  | .seqLoop iters body cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      have hiter : ∀ m s, iterK (toCostedK body) m s (fun st' => toCostedK (cont.compose Q) st' k) =
          iterK (toCostedK body) m s (fun st' => toCostedK cont st' (fun st'' => toCostedK Q st'' k)) := by
        intro m
        induction m with
        | zero => intro s; exact toCostedK_compose cont Q s k
        | succ m ih => intro s; dsimp only [iterK]; congr 1; funext st'; exact ih st'
      exact hiter iters st
  | .qMeasureStatic step outAddr cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      congr 1; funext y; exact toCostedK_compose cont Q _ k
  | .qMeasureDynamic k_c hk q_anc gateBufAddr rLen maxLen outAddr cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      congr 1; funext y; exact toCostedK_compose cont Q _ k

/-! #### Static Worst-Case Structural Resource Bounds -/

/-- Static worst-case quantum copy consumption of `P`. -/
def worstCopies {n B R M_mem W : ℕ} : RealizedProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstCopies
  | .ifRegNz _ t e => max t.worstCopies e.worstCopies
  | .seqLoop m body cont => m * body.worstCopies + cont.worstCopies
  | .qMeasureStatic s _ cont => s.k + cont.worstCopies
  | .qMeasureDynamic k_c _ _ _ _ _ _ cont => k_c + cont.worstCopies

/-- Static worst-case Clifford+T gate count of `P`. -/
def worstGates {n B R M_mem W : ℕ} : RealizedProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstGates
  | .ifRegNz _ t e => max t.worstGates e.worstGates
  | .seqLoop m body cont => m * body.worstGates + cont.worstGates
  | .qMeasureStatic s _ cont => s.stepGateCount + cont.worstGates
  | .qMeasureDynamic _ _ _ _ _ maxLen _ cont => maxLen + cont.worstGates

/-- Static worst-case classical bit-operations of `P`. -/
def worstBitOps {n B R M_mem W : ℕ} : RealizedProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam prog cont => sramWorstBitOps prog + cont.worstBitOps
  | .ifRegNz _ t e => sramWordWidth W + max t.worstBitOps e.worstBitOps
  | .seqLoop m body cont => m * body.worstBitOps + cont.worstBitOps
  | .qMeasureStatic s _ cont => s.stepLiveQubits * sramMemOpCost M_mem W + cont.worstBitOps
  | .qMeasureDynamic k_c _ q_anc _ _ maxLen _ cont =>
      (maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W + cont.worstBitOps

/-- Static worst-case peak live qubits of `P`. -/
def worstPeakQubits {n B R M_mem W : ℕ} : RealizedProtocol n B R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstPeakQubits
  | .ifRegNz _ t e => max t.worstPeakQubits e.worstPeakQubits
  | .seqLoop m body cont => if m = 0 then cont.worstPeakQubits else max body.worstPeakQubits cont.worstPeakQubits
  | .qMeasureStatic s _ cont => max s.stepLiveQubits cont.worstPeakQubits
  | .qMeasureDynamic k_c _ q_anc _ _ _ _ cont => max (k_c * n + q_anc) cont.worstPeakQubits

private lemma forall_ite_prop {α : Type 1} {P : α → Prop} {c : Prop} [Decidable c]
    {a b : α} (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

lemma toCostedK_transcriptCopies_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptCopies (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstCopies] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptCopies τ ≤ cont.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptCopies t ≤ cont.worstCopies + C
        rw [Nat.zero_add, addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptCopies τ ≤ max thenP.worstCopies elseP.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptCopies τm ≤ m * body.worstCopies + (cont.worstCopies + C) := by
        intro m
        induction m with
        | zero =>
            intro s τ0
            simpa [iterK] using toCostedK_transcriptCopies_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptCopies_le body s
              (fun st' => iterK (toCostedK body) m st' (fun st'' => toCostedK cont st'' k))
              (m * body.worstCopies + (cont.worstCopies + C)) ih τm
            calc CostedBatchProtocol.transcriptCopies τm
                ≤ body.worstCopies + (m * body.worstCopies + (cont.worstCopies + C)) := hstep
              _ = (m + 1) * body.worstCopies + (cont.worstCopies + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstCopies + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le hk_c _ _ _ _ _
        (cont.worstCopies + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le cont _ k C hk τy) τ
      omega

lemma toCostedK_transcriptGates_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptGates (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptGates τ ≤ P.worstGates + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstGates] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptGates τ ≤ cont.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptGates t ≤ cont.worstGates + C
        rw [Nat.zero_add, addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptGates τ ≤ max thenP.worstGates elseP.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptGates τm ≤ m * body.worstGates + (cont.worstGates + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [iterK] using toCostedK_transcriptGates_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptGates_le body s _
              (m * body.worstGates + (cont.worstGates + C)) ih τm
            calc CostedBatchProtocol.transcriptGates τm
                ≤ body.worstGates + (m * body.worstGates + (cont.worstGates + C)) := hstep
              _ = (m + 1) * body.worstGates + (cont.worstGates + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptGates_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstGates + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have hlen : (readGateBuf st gateBufAddr (min (st.regs rLen).val maxLen) (k_c * n + q_anc)).length ≤ maxLen :=
        (readGateBuf_length_le st gateBufAddr _ _).trans (min_le_right _ _)
      have h := CostedBatchProtocol.measure_transcriptGates_le hk_c _ _ _ _ _
        (cont.worstGates + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le cont _ k C hk τy) τ
      change CostedBatchProtocol.transcriptGates τ ≤ maxLen + cont.worstGates + C
      have h1 : (readGateBuf st gateBufAddr (min (st.regs rLen).val maxLen) (k_c * n + q_anc)).length +
          (cont.worstGates + C) ≤ maxLen + cont.worstGates + C := by omega
      exact h.trans h1

lemma toCostedK_transcriptOracleCalls_eq_zero {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B),
      (∀ s τ, CostedBatchProtocol.transcriptOracleCalls (P := k s) τ = 0) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | .halt, st, k, hk, τ => hk st τ
  | .runSRam prog cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptOracleCalls τ = 0) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
        rw [Nat.zero_add, addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk _
  | .ifRegNz rCond thenP elseP, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptOracleCalls τ = 0) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero thenP st k hk _
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero elseP st k hk _
  | .seqLoop iters body cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptOracleCalls τm = 0 := by
        intro m
        induction m with
        | zero => intro s τ0; exact toCostedK_transcriptOracleCalls_eq_zero cont s k hk τ0
        | succ m ih => intro s τm; exact toCostedK_transcriptOracleCalls_eq_zero body s _ ih τm
      exact hiter iters st τ
  | .qMeasureStatic step outAddr cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      rcases τ with ⟨i, t⟩
      change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [Nat.zero_add]
      exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk t
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      rcases τ with ⟨i, t⟩
      change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [Nat.zero_add]
      exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk t

lemma toCostedK_transcriptBitOps_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptBitOps (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstBitOps] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptBitOps τ ≤ sramWorstBitOps prog + cont.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        have h1 : (execSRam prog (fun _ => false) st).2 ≤ sramWorstBitOps prog :=
          sramBitOps_le_worst prog (fun _ => false) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptBitOps t ≤ sramWorstBitOps prog + cont.worstBitOps + C
        rw [Nat.zero_add, addRootBitOps_transcriptBitOps]
        have h1 := sramBitOps_le_worst prog
          (sramCoinStream st.coinIdx (sramMaxCoins prog)
            ((Fintype.equivFin (BitWord (sramMaxCoins prog))).symm i)) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptBitOps τ ≤
            sramWordWidth W + max thenP.worstBitOps elseP.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptBitOps τm ≤ m * body.worstBitOps + (cont.worstBitOps + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [iterK] using toCostedK_transcriptBitOps_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptBitOps_le body s _
              (m * body.worstBitOps + (cont.worstBitOps + C)) ih τm
            calc CostedBatchProtocol.transcriptBitOps τm
                ≤ body.worstBitOps + (m * body.worstBitOps + (cont.worstBitOps + C)) := hstep
              _ = (m + 1) * body.worstBitOps + (cont.worstBitOps + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptBitOps_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstBitOps + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have hmin : min (st.regs rLen).val maxLen ≤ maxLen := min_le_right _ _
      have h := CostedBatchProtocol.measure_transcriptBitOps_le hk_c _ _ _ _ _
        (cont.worstBitOps + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le cont _ k C hk τy) τ
      have hmul : (min (st.regs rLen).val maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W ≤
          (maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hmin _)
      omega

lemma toCostedK_transcriptPeakQubits_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (Q : ℕ),
      P.worstPeakQubits ≤ Q →
      (∀ s τ, CostedBatchProtocol.transcriptPeakQubits (P := k s) τ ≤ Q) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptPeakQubits τ ≤ Q
  | .halt, st, k, Q, _, hk, τ => hk st τ
  | .runSRam prog cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine forall_ite_prop (P := fun Qp => ∀ τ : CostedBatchProtocol.Transcript Qp,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le cont _ k Q hPQ hk _
      · intro _ ⟨i, t⟩
        change max 0 (CostedBatchProtocol.transcriptPeakQubits t) ≤ Q
        rw [Nat.zero_max, addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le cont _ k Q hPQ hk _
  | .ifRegNz rCond thenP elseP, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine forall_ite_prop (P := fun Qp => ∀ τ : (addRootBitOps (sramWordWidth W) Qp).Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le thenP st k Q ((le_max_left _ _).trans hPQ) hk _
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le elseP st k Q ((le_max_right _ _).trans hPQ) hk _
  | .seqLoop iters body cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      by_cases hm0 : iters = 0
      · subst hm0; simp only [↓reduceIte] at hPQ; exact toCostedK_transcriptPeakQubits_le cont st k Q hPQ hk τ
      · simp only [hm0, ↓reduceIte] at hPQ
        have hbQ : body.worstPeakQubits ≤ Q := (le_max_left _ _).trans hPQ
        have hcQ : cont.worstPeakQubits ≤ Q := (le_max_right _ _).trans hPQ
        have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
            CostedBatchProtocol.transcriptPeakQubits τm ≤ Q := by
          intro m
          induction m with
          | zero => intro s τ0; exact toCostedK_transcriptPeakQubits_le cont s k Q hcQ hk τ0
          | succ m ih => intro s τm; exact toCostedK_transcriptPeakQubits_le body s _ Q hbQ ih τm
        exact hiter iters st τ
  | .qMeasureStatic step outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le cont _ k Q ((le_max_right _ _).trans hPQ) hk τy) τ
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le hk_c _ _ _ _ _ Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le cont _ k Q ((le_max_right _ _).trans hPQ) hk τy) τ

/-- Every transcript of `P.toCosted init` uses at most `P.worstCopies` copies. -/
theorem toCosted_transcriptCopies_le {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies :=
  (toCostedK_transcriptCopies_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of `P.toCosted init` uses at most `P.worstGates` Clifford+T gates. -/
theorem toCosted_transcriptGates_le {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptGates τ ≤ P.worstGates :=
  (toCostedK_transcriptGates_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of an oracle-free `RealizedProtocol` makes `0` oracle calls. -/
theorem toCosted_transcriptOracleCalls_eq_zero {n B R M_mem W : ℕ}
    (P : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  toCostedK_transcriptOracleCalls_eq_zero P init (fun st => .halt st 0 0) (fun _ _ => rfl) τ

/-- Every transcript of `P.toCosted init` uses at most `P.worstBitOps` classical bit-operations. -/
theorem toCosted_transcriptBitOps_le {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps :=
  (toCostedK_transcriptBitOps_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of `P.toCosted init` uses at most `P.worstPeakQubits` simultaneously live qubits. -/
theorem toCosted_transcriptPeakQubits_le {n B R M_mem W : ℕ} (P : RealizedProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ P.worstPeakQubits :=
  toCostedK_transcriptPeakQubits_le P init (fun st => .halt st 0 0) P.worstPeakQubits le_rfl
    (fun _ _ => Nat.zero_le _) τ

/-! #### Structural Impossibility Theorems (`COST` Check) & TV Transfer -/

/-- **Impossibility Theorem (`COST` Check 1):** Executing a `qMeasureStatic` step with a nonempty
    Clifford+T circuit ALWAYS charges at least `1` quantum gate along every transcript. -/
theorem realized_nonempty_circuit_gates_pos {n B R M_mem W : ℕ}
    (step : RealizedQuantumStep n B) (hne : step.circuit ≠ []) (outAddr : ℕ)
    (cont : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (τ : ((RealizedProtocol.qMeasureStatic step outAddr cont).toCosted init).Transcript) :
    1 ≤ CostedBatchProtocol.transcriptGates τ := by
  rcases τ with ⟨i, t⟩
  change 1 ≤ step.stepGateCount + CostedBatchProtocol.transcriptGates t
  have h1 : 1 ≤ step.stepGateCount := step.stepGateCount_pos_of_nonempty hne
  omega

/-- **Impossibility Theorem (`COST` Check 2):** Executing a `qMeasureStatic` step on `k ≥ 1` copies
    of `n ≥ 1` qubits ALWAYS charges at least `k * n` (`≥ 1`) simultaneously live qubits along every
    transcript. -/
theorem realized_nonempty_copy_qubits_pos {n B R M_mem W : ℕ}
    (step : RealizedQuantumStep n B) (hk : 1 ≤ step.k) (hn : 1 ≤ n) (outAddr : ℕ)
    (cont : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (τ : ((RealizedProtocol.qMeasureStatic step outAddr cont).toCosted init).Transcript) :
    1 ≤ CostedBatchProtocol.transcriptPeakQubits τ ∧
      step.k * n ≤ CostedBatchProtocol.transcriptPeakQubits τ := by
  rcases τ with ⟨i, t⟩
  change 1 ≤ max step.stepLiveQubits (CostedBatchProtocol.transcriptPeakQubits t) ∧
    step.k * n ≤ max step.stepLiveQubits (CostedBatchProtocol.transcriptPeakQubits t)
  exact ⟨(step.stepLiveQubits_pos_of_pos hk hn).trans (le_max_left _ _),
    (step.stepLiveQubits_ge_data).trans (le_max_left _ _)⟩

/-- **Impossibility Theorem (`COST` Check 3):** A deterministic `runSRam prog .halt` with `0`
    executed bit-operations CANNOT change the machine state (`transcriptOut τ = init`). -/
theorem realized_zero_bitOps_runSRam_preserves_state {n B R M_mem W : ℕ}
    (prog : SRamProg R M_mem W) (hdet : sramMaxCoins prog = 0)
    (init : SRamState R M_mem W)
    (τ : ((RealizedProtocol.runSRam prog .halt : RealizedProtocol n B R M_mem W).toCosted init).Transcript)
    (h0 : CostedBatchProtocol.transcriptBitOps τ = 0) :
    CostedBatchProtocol.transcriptOut τ = init := by
  dsimp only [toCosted, toCostedK] at τ h0 ⊢
  refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
      CostedBatchProtocol.transcriptBitOps τ = 0 → CostedBatchProtocol.transcriptOut τ = init)
    ?_ (fun hne => absurd hdet hne) τ h0
  intro _ τ h0
  have hbit : sramBitOps prog (fun _ => false) init = 0 := by
    change (execSRam prog (fun _ => false) init).2 + 0 = 0 at h0
    exact Nat.add_right_cancel (h0.trans (Nat.zero_add 0).symm)
  exact sramBitOps_eq_zero_imp_state_eq prog (fun _ => false) init hbit

/-- **TV-Simulation Success Transfer for `RealizedProtocol`:**
    If `P.toAdaptive init` simulates an ideal protocol `Ideal` up to TV error `ε` via extraction `π`,
    and `Ideal` succeeds with probability `≥ 1 - δ`, then `P.toCosted init` succeeds with
    probability `≥ 1 - δ - ε`. -/
theorem realized_protocol_transfer_of_tv {n B R M_mem W : ℕ} {Out : Type}
    (P : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (π : SRamState R M_mem W → Out)
    (Ideal : AdaptiveBatchProtocol (QubitVec n) Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) B)
    (ε δ : ℝ) (E : Out → Prop) [DecidablePred E]
    (htv : BatchProtoTVLe π (P.toAdaptive init) Ideal sup ε)
    (hIdeal : 1 - δ ≤ probEvent (Ideal.transcriptLaw sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))) :
    1 - δ - ε ≤ probEvent ((P.toCosted init).transcriptLaw sup)
      (fun τ => E (π (CostedBatchProtocol.transcriptOut τ))) := by
  have hge := htv.probEvent_ge E
  exact le_trans (by linarith) hge

end RealizedProtocol

/-! ### 3.4 Companion Oracle-Gate Structural Protocol (`RealizedOracleProtocol`, for Corollary L.1) -/

/-- Elementary quantum gate in an oracle-augmented circuit: either a concrete `CliffordTGate q`
    or an explicit black-box oracle invocation `.oracle id`. -/
inductive RealizedOracleGate (q : ℕ) (O_id : Type) : Type where
  | ct (g : CliffordTGate q)
  | oracle (id : O_id)

/-- Unitary matrix realized by a `RealizedOracleGate` word under oracle semantics `interp`. -/
def evalOracleWord {q : ℕ} {O_id : Type}
    (interp : O_id → Matrix (QubitVec q) (QubitVec q) ℂ) :
    List (RealizedOracleGate q O_id) → Matrix (QubitVec q) (QubitVec q) ℂ
  | [] => 1
  | .ct g :: rest => evalOracleWord interp rest * evalCliffordTGate g
  | .oracle id :: rest => evalOracleWord interp rest * interp id

lemma evalOracleWord_mem_unitary {q : ℕ} {O_id : Type}
    (interp : O_id → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ id, interp id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ w : List (RealizedOracleGate q O_id),
      evalOracleWord interp w ∈ Matrix.unitaryGroup (QubitVec q) ℂ
  | [] => by simp [evalOracleWord]
  | .ct g :: rest => by
      dsimp only [evalOracleWord]
      have h1 := evalOracleWord_mem_unitary interp hInterp rest
      have h2 : evalCliffordTGate g ∈ Matrix.unitaryGroup (QubitVec q) ℂ := by
        simpa [evalCliffordTWord] using evalCliffordTWord_mem_unitary [g]
      exact Submonoid.mul_mem _ h1 h2
  | .oracle id :: rest => by
      dsimp only [evalOracleWord]
      exact Submonoid.mul_mem _ (evalOracleWord_mem_unitary interp hInterp rest) (hInterp id)

/-- Number of non-oracle Clifford+T gates in an oracle-augmented circuit. -/
def oracleGateCount {q : ℕ} {O_id : Type} : List (RealizedOracleGate q O_id) → ℕ
  | [] => 0
  | .ct _ :: rest => 1 + oracleGateCount rest
  | .oracle _ :: rest => oracleGateCount rest

/-- Number of oracle invocations in an oracle-augmented circuit. -/
def oracleCallCount {q : ℕ} {O_id : Type} : List (RealizedOracleGate q O_id) → ℕ
  | [] => 0
  | .ct _ :: rest => oracleCallCount rest
  | .oracle _ :: rest => 1 + oracleCallCount rest

lemma oracleGateCount_add_oracleCallCount {q : ℕ} {O_id : Type} :
    ∀ w : List (RealizedOracleGate q O_id),
      oracleGateCount w + oracleCallCount w = w.length
  | [] => rfl
  | .ct _ :: rest => by
      simp only [oracleGateCount, oracleCallCount, List.length_cons]
      have := oracleGateCount_add_oracleCallCount rest; omega
  | .oracle _ :: rest => by
      simp only [oracleGateCount, oracleCallCount, List.length_cons]
      have := oracleGateCount_add_oracleCallCount rest; omega

/-- Structural oracle-augmented quantum measurement step. -/
structure RealizedOracleStep (n B : ℕ) (O_id : ℕ → Type) where
  k : ℕ
  hk : k ≤ B
  q_anc : ℕ
  circuit : List (RealizedOracleGate (k * n + q_anc) (O_id (k * n + q_anc)))

namespace RealizedOracleStep

def stepLiveQubits {n B : ℕ} {O_id : ℕ → Type} (s : RealizedOracleStep n B O_id) : ℕ :=
  s.k * n + s.q_anc

def stepGateCount {n B : ℕ} {O_id : ℕ → Type} (s : RealizedOracleStep n B O_id) : ℕ :=
  oracleGateCount s.circuit

def stepOracleCount {n B : ℕ} {O_id : ℕ → Type} (s : RealizedOracleStep n B O_id) : ℕ :=
  oracleCallCount s.circuit

def stepPOVM {n B : ℕ} {O_id : ℕ → Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (s : RealizedOracleStep n B O_id) :
    POVM (QubitVec (s.k * n + s.q_anc)) (Fin s.k → QubitVec n) :=
  realizedUnitaryCompPOVM s.k n s.q_anc
    (evalOracleWord (interp _) s.circuit)
    (evalOracleWord_mem_unitary (interp _) (hInterp _) s.circuit)

end RealizedOracleStep

/-- Structural zero-HOAS oracle-augmented quantum-classical protocol AST (for Corollary L.1). -/
inductive RealizedOracleProtocol (n B : ℕ) (O_id : ℕ → Type) (R M_mem W : ℕ) : Type where
  | halt
  | runSRam (prog : SRamProg R M_mem W) (cont : RealizedOracleProtocol n B O_id R M_mem W)
  | ifRegNz (rCond : Fin R) (thenP elseP : RealizedOracleProtocol n B O_id R M_mem W)
  | seqLoop (iters : ℕ) (body cont : RealizedOracleProtocol n B O_id R M_mem W)
  | qMeasureOracle (step : RealizedOracleStep n B O_id) (outAddr : ℕ)
      (cont : RealizedOracleProtocol n B O_id R M_mem W)

namespace RealizedOracleProtocol

def toCostedK {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    RealizedOracleProtocol n B O_id R M_mem W →
    SRamState R M_mem W →
    (SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) →
    CostedBatchProtocol (QubitVec n) Out B
  | .halt, st, k => k st
  | .runSRam prog cont, st, k =>
      if sramMaxCoins prog = 0 then
        let res := execSRam prog (fun _ => false) st
        addRootBitOps res.2 (toCostedK interp hInterp cont res.1 k)
      else
        CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (sramMaxCoins prog))
          0 0 0 0 (fun cs =>
            let res := execSRam prog (sramCoinStream st.coinIdx (sramMaxCoins prog) cs) st
            addRootBitOps res.2 (toCostedK interp hInterp cont res.1 k))
  | .ifRegNz rCond thenP elseP, st, k =>
      addRootBitOps (sramWordWidth W)
        (if (st.regs rCond).val ≠ 0 then
          toCostedK interp hInterp thenP st k
        else
          toCostedK interp hInterp elseP st k)
  | .seqLoop iters body cont, st, k =>
      RealizedProtocol.iterK (toCostedK interp hInterp body) iters st
        (fun st' => toCostedK interp hInterp cont st' k)
  | .qMeasureOracle step outAddr cont, st, k =>
      CostedBatchProtocol.measure step.hk (step.stepPOVM interp hInterp)
        step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (fun y => toCostedK interp hInterp cont (writeMeasBits outAddr y st) k)

def toCosted {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W) :
    CostedBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  toCostedK interp hInterp P init (fun st => .halt st 0 0)

def toAdaptive {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W) :
    AdaptiveBatchProtocol (QubitVec n) (SRamState R M_mem W) B :=
  (P.toCosted interp hInterp init).toProtocol

def worstCopies {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} :
    RealizedOracleProtocol n B O_id R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstCopies
  | .ifRegNz _ t e => max t.worstCopies e.worstCopies
  | .seqLoop m body cont => m * body.worstCopies + cont.worstCopies
  | .qMeasureOracle s _ cont => s.k + cont.worstCopies

def worstGates {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} :
    RealizedOracleProtocol n B O_id R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstGates
  | .ifRegNz _ t e => max t.worstGates e.worstGates
  | .seqLoop m body cont => m * body.worstGates + cont.worstGates
  | .qMeasureOracle s _ cont => s.stepGateCount + cont.worstGates

def worstOracleCalls {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} :
    RealizedOracleProtocol n B O_id R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstOracleCalls
  | .ifRegNz _ t e => max t.worstOracleCalls e.worstOracleCalls
  | .seqLoop m body cont => m * body.worstOracleCalls + cont.worstOracleCalls
  | .qMeasureOracle s _ cont => s.stepOracleCount + cont.worstOracleCalls

def worstBitOps {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} :
    RealizedOracleProtocol n B O_id R M_mem W → ℕ
  | .halt => 0
  | .runSRam prog cont => sramWorstBitOps prog + cont.worstBitOps
  | .ifRegNz _ t e => sramWordWidth W + max t.worstBitOps e.worstBitOps
  | .seqLoop m body cont => m * body.worstBitOps + cont.worstBitOps
  | .qMeasureOracle s _ cont => s.stepLiveQubits * sramMemOpCost M_mem W + cont.worstBitOps

def worstPeakQubits {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} :
    RealizedOracleProtocol n B O_id R M_mem W → ℕ
  | .halt => 0
  | .runSRam _ cont => cont.worstPeakQubits
  | .ifRegNz _ t e => max t.worstPeakQubits e.worstPeakQubits
  | .seqLoop m body cont => if m = 0 then cont.worstPeakQubits else max body.worstPeakQubits cont.worstPeakQubits
  | .qMeasureOracle s _ cont => max s.stepLiveQubits cont.worstPeakQubits

lemma toCostedK_transcriptOracleCalls_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ (P : RealizedOracleProtocol n B O_id R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptOracleCalls (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK interp hInterp P st k).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ ≤ P.worstOracleCalls + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstOracleCalls] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstOracleCalls] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptOracleCalls τ ≤ cont.worstOracleCalls + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_le interp hInterp cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptOracleCalls t ≤ cont.worstOracleCalls + C
        rw [Nat.zero_add, addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_le interp hInterp cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstOracleCalls] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptOracleCalls τ ≤
            max thenP.worstOracleCalls elseP.worstOracleCalls + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact (toCostedK_transcriptOracleCalls_le interp hInterp thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact (toCostedK_transcriptOracleCalls_le interp hInterp elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstOracleCalls] at τ ⊢
      have hiter : ∀ m s (τm : (RealizedProtocol.iterK (toCostedK interp hInterp body) m s
            (fun st' => toCostedK interp hInterp cont st' k)).Transcript),
          CostedBatchProtocol.transcriptOracleCalls τm ≤
            m * body.worstOracleCalls + (cont.worstOracleCalls + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [RealizedProtocol.iterK] using toCostedK_transcriptOracleCalls_le interp hInterp cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptOracleCalls_le interp hInterp body s _
              (m * body.worstOracleCalls + (cont.worstOracleCalls + C)) ih τm
            calc CostedBatchProtocol.transcriptOracleCalls τm
                ≤ body.worstOracleCalls + (m * body.worstOracleCalls + (cont.worstOracleCalls + C)) := hstep
              _ = (m + 1) * body.worstOracleCalls + (cont.worstOracleCalls + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureOracle step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstOracleCalls] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptOracleCalls_le step.hk
        (step.stepPOVM interp hInterp) step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstOracleCalls + C)
        (fun y => toCostedK interp hInterp cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptOracleCalls_le interp hInterp cont _ k C hk τy) τ
      omega

theorem toCosted_transcriptOracleCalls_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted interp hInterp init).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ ≤ P.worstOracleCalls :=
  (toCostedK_transcriptOracleCalls_le interp hInterp P init
    (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

lemma toCostedK_transcriptCopies_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ (P : RealizedOracleProtocol n B O_id R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptCopies (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK interp hInterp P st k).Transcript),
      CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstCopies] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptCopies τ ≤ cont.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le interp hInterp cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptCopies t ≤ cont.worstCopies + C
        rw [Nat.zero_add, addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le interp hInterp cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptCopies τ ≤ max thenP.worstCopies elseP.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le interp hInterp thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le interp hInterp elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have hiter : ∀ m s (τm : (RealizedProtocol.iterK (toCostedK interp hInterp body) m s
            (fun st' => toCostedK interp hInterp cont st' k)).Transcript),
          CostedBatchProtocol.transcriptCopies τm ≤ m * body.worstCopies + (cont.worstCopies + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [RealizedProtocol.iterK] using toCostedK_transcriptCopies_le interp hInterp cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptCopies_le interp hInterp body s _
              (m * body.worstCopies + (cont.worstCopies + C)) ih τm
            calc CostedBatchProtocol.transcriptCopies τm
                ≤ body.worstCopies + (m * body.worstCopies + (cont.worstCopies + C)) := hstep
              _ = (m + 1) * body.worstCopies + (cont.worstCopies + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureOracle step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le step.hk
        (step.stepPOVM interp hInterp) step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstCopies + C)
        (fun y => toCostedK interp hInterp cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le interp hInterp cont _ k C hk τy) τ
      omega

theorem toCosted_transcriptCopies_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted interp hInterp init).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies :=
  (toCostedK_transcriptCopies_le interp hInterp P init
    (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

lemma toCostedK_transcriptGates_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ (P : RealizedOracleProtocol n B O_id R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptGates (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK interp hInterp P st k).Transcript),
      CostedBatchProtocol.transcriptGates τ ≤ P.worstGates + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstGates] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptGates τ ≤ cont.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le interp hInterp cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptGates t ≤ cont.worstGates + C
        rw [Nat.zero_add, addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le interp hInterp cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptGates τ ≤ max thenP.worstGates elseP.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le interp hInterp thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le interp hInterp elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have hiter : ∀ m s (τm : (RealizedProtocol.iterK (toCostedK interp hInterp body) m s
            (fun st' => toCostedK interp hInterp cont st' k)).Transcript),
          CostedBatchProtocol.transcriptGates τm ≤ m * body.worstGates + (cont.worstGates + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [RealizedProtocol.iterK] using toCostedK_transcriptGates_le interp hInterp cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptGates_le interp hInterp body s _
              (m * body.worstGates + (cont.worstGates + C)) ih τm
            calc CostedBatchProtocol.transcriptGates τm
                ≤ body.worstGates + (m * body.worstGates + (cont.worstGates + C)) := hstep
              _ = (m + 1) * body.worstGates + (cont.worstGates + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureOracle step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptGates_le step.hk
        (step.stepPOVM interp hInterp) step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstGates + C)
        (fun y => toCostedK interp hInterp cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le interp hInterp cont _ k C hk τy) τ
      omega

theorem toCosted_transcriptGates_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted interp hInterp init).Transcript) :
    CostedBatchProtocol.transcriptGates τ ≤ P.worstGates :=
  (toCostedK_transcriptGates_le interp hInterp P init
    (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

lemma toCostedK_transcriptBitOps_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ (P : RealizedOracleProtocol n B O_id R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptBitOps (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK interp hInterp P st k).Transcript),
      CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstBitOps] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptBitOps τ ≤ sramWorstBitOps prog + cont.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        have h1 := sramBitOps_le_worst prog (fun _ => false) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le interp hInterp cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptBitOps t ≤ sramWorstBitOps prog + cont.worstBitOps + C
        rw [Nat.zero_add, addRootBitOps_transcriptBitOps]
        have h1 := sramBitOps_le_worst prog
          (sramCoinStream st.coinIdx (sramMaxCoins prog)
            ((Fintype.equivFin (BitWord (sramMaxCoins prog))).symm i)) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le interp hInterp cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptBitOps τ ≤
            sramWordWidth W + max thenP.worstBitOps elseP.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le interp hInterp thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le interp hInterp elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have hiter : ∀ m s (τm : (RealizedProtocol.iterK (toCostedK interp hInterp body) m s
            (fun st' => toCostedK interp hInterp cont st' k)).Transcript),
          CostedBatchProtocol.transcriptBitOps τm ≤ m * body.worstBitOps + (cont.worstBitOps + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [RealizedProtocol.iterK] using toCostedK_transcriptBitOps_le interp hInterp cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptBitOps_le interp hInterp body s _
              (m * body.worstBitOps + (cont.worstBitOps + C)) ih τm
            calc CostedBatchProtocol.transcriptBitOps τm
                ≤ body.worstBitOps + (m * body.worstBitOps + (cont.worstBitOps + C)) := hstep
              _ = (m + 1) * body.worstBitOps + (cont.worstBitOps + C) := by ring
      have := hiter iters st τ; omega
  | .qMeasureOracle step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptBitOps_le step.hk
        (step.stepPOVM interp hInterp) step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstBitOps + C)
        (fun y => toCostedK interp hInterp cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le interp hInterp cont _ k C hk τy) τ
      omega

theorem toCosted_transcriptBitOps_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted interp hInterp init).Transcript) :
    CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps :=
  (toCostedK_transcriptBitOps_le interp hInterp P init
    (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

lemma toCostedK_transcriptPeakQubits_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ} {Out : Type}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ) :
    ∀ (P : RealizedOracleProtocol n B O_id R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (Q : ℕ),
      P.worstPeakQubits ≤ Q →
      (∀ s τ, CostedBatchProtocol.transcriptPeakQubits (P := k s) τ ≤ Q) →
      ∀ (τ : (toCostedK interp hInterp P st k).Transcript),
      CostedBatchProtocol.transcriptPeakQubits τ ≤ Q
  | .halt, st, k, Q, _, hk, τ => hk st τ
  | .runSRam prog cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Qp => ∀ τ : CostedBatchProtocol.Transcript Qp,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le interp hInterp cont _ k Q hPQ hk _
      · intro _ ⟨i, t⟩
        change max 0 (CostedBatchProtocol.transcriptPeakQubits t) ≤ Q
        rw [Nat.zero_max, addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le interp hInterp cont _ k Q hPQ hk _
  | .ifRegNz rCond thenP elseP, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine RealizedProtocol.forall_ite_prop (P := fun Qp => ∀ τ : (addRootBitOps (sramWordWidth W) Qp).Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le interp hInterp thenP st k Q ((le_max_left _ _).trans hPQ) hk _
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le interp hInterp elseP st k Q ((le_max_right _ _).trans hPQ) hk _
  | .seqLoop iters body cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      by_cases hm0 : iters = 0
      · subst hm0; simp only [↓reduceIte] at hPQ
        exact toCostedK_transcriptPeakQubits_le interp hInterp cont st k Q hPQ hk τ
      · simp only [hm0, ↓reduceIte] at hPQ
        have hbQ : body.worstPeakQubits ≤ Q := (le_max_left _ _).trans hPQ
        have hcQ : cont.worstPeakQubits ≤ Q := (le_max_right _ _).trans hPQ
        have hiter : ∀ m s (τm : (RealizedProtocol.iterK (toCostedK interp hInterp body) m s
              (fun st' => toCostedK interp hInterp cont st' k)).Transcript),
            CostedBatchProtocol.transcriptPeakQubits τm ≤ Q := by
          intro m
          induction m with
          | zero => intro s τ0; exact toCostedK_transcriptPeakQubits_le interp hInterp cont s k Q hcQ hk τ0
          | succ m ih => intro s τm; exact toCostedK_transcriptPeakQubits_le interp hInterp body s _ Q hbQ ih τm
        exact hiter iters st τ
  | .qMeasureOracle step outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le step.hk
        (step.stepPOVM interp hInterp) step.stepGateCount step.stepOracleCount
        (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le interp hInterp cont _ k Q
          ((le_max_right _ _).trans hPQ) hk τy) τ

theorem toCosted_transcriptPeakQubits_le {n B : ℕ} {O_id : ℕ → Type} {R M_mem W : ℕ}
    (interp : ∀ q, O_id q → Matrix (QubitVec q) (QubitVec q) ℂ)
    (hInterp : ∀ q id, interp q id ∈ Matrix.unitaryGroup (QubitVec q) ℂ)
    (P : RealizedOracleProtocol n B O_id R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted interp hInterp init).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ P.worstPeakQubits :=
  toCostedK_transcriptPeakQubits_le interp hInterp P init (fun st => .halt st 0 0)
    P.worstPeakQubits le_rfl (fun _ _ => Nat.zero_le _) τ

end RealizedOracleProtocol

end RealizedProtocolModel

/-! ## Section 4: Kernel-Verified `COST` Acceptance Regressions (`regression_COST_all_checks`) -/

noncomputable section COSTRegressions

/-- Concrete 1-qubit Hadamard measurement step (`k = 1, n = 1, q_anc = 0, circuit = [H 0]`). -/
def costCheckHStep : RealizedQuantumStep 1 1 where
  k := 1
  hk := le_rfl
  q_anc := 0
  circuit := [.H ⟨0, by omega⟩]

/-- End-to-end concrete `RealizedProtocol` running 1-qubit Hadamard measurement followed by
    `sramBuildAndSampleCDF` (`D = 2`, weights `[5, 3]` summing to `8 = 2^3`). -/
def costCheckProtocol : RealizedProtocol 1 1 16 16 16 :=
  .qMeasureStatic costCheckHStep 10
    (.runSRam
      (sramBuildAndSampleCDF 2 0 4 3
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
        ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)
      .halt)

/-- Initial machine state for `costCheckProtocol` with weights `[5, 3]` at `mem[0..1]`. -/
def costCheckInit : SRamState 16 16 16 where
  regs := fun _ => sramZero 16
  mem := fun a =>
    if a.val = 0 then sramWrap 16 5
    else if a.val = 1 then sramWrap 16 3
    else sramZero 16
  coinIdx := 0

/-- **Kernel-Verified `COST` Check Regression Suite (`regression_COST_all_checks`):**
    Certifies ALL four structural-correspondence guarantees required by `COST`:
    1. **Bare `CostedBatchProtocol` vs `RealizedProtocol`:** Bare `CostedBatchProtocol.singleStep`
       accepts `0` gates and `0` live qubits on a 1-copy measurement, whereas `RealizedProtocol`
       structurally enforces `1 ≤ transcriptGates τ` for every nonempty circuit AND
       `k * n ≤ transcriptPeakQubits τ` for every `k ≥ 1, n ≥ 1` measurement.
    2. **Bare `RAMComp.pure` vs `SRamProg`:** `RAMComp.pure (12345 + 67890)` charges `totalOps = 0`,
       whereas EVERY `SRamProg` execution with `sramBitOps = 0` leaves the entire machine state
       identical (`sramFinalState = init`).
    3. **Bare `RAMComp.ramReadFin 1 1` vs `SRamProg.loadMem`:** `RAMComp.ramReadFin 1 1` charges
       `totalOps = 2` regardless of word width, whereas `SRamProg` at `W = 1024` structurally
       charges `≥ 1025` bitOps on every memory load.
    4. **End-to-End `RealizedProtocol` (`costCheckProtocol`):** Compiles cleanly to
       `CostedBatchProtocol` with exact `transcriptCopies ≤ 1`, `1 ≤ transcriptGates ≤ 1`,
       `transcriptOracleCalls = 0`, `1 ≤ transcriptPeakQubits ≤ 1`, `sramBuildAndSampleCDF`
       charging `≥ 4 * sramMemOpCost 16 16` (`D6`), and exact CDF output probabilities `5/8`
       and `3/8` from 3 raw fair coins! -/
theorem regression_COST_all_checks :
    -- (1) Bare CostedBatchProtocol allows 0 gates & 0 live qubits on 1-copy measurement:
    (∀ τ : (CostedBatchProtocol.singleStep (d := QubitVec 1) (B := 1) (k := 1) le_rfl
        (stdBasisPOVM (Fin 1 → QubitVec 1)) 0 0 0 0 0 (fun _ => ())).Transcript,
      CostedBatchProtocol.transcriptGates τ = 0 ∧ CostedBatchProtocol.transcriptPeakQubits τ = 0) ∧
    -- (2) RealizedProtocol structurally enforces gates ≥ 1 and liveQubits ≥ 1:
    (∀ τ : (costCheckProtocol.toCosted costCheckInit).Transcript,
      CostedBatchProtocol.transcriptCopies τ ≤ 1 ∧
      1 ≤ CostedBatchProtocol.transcriptGates τ ∧
      CostedBatchProtocol.transcriptGates τ ≤ 1 ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
      1 ≤ CostedBatchProtocol.transcriptPeakQubits τ ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 1) ∧
    -- (3) Bare RAMComp.pure computes at 0 cost, while SRamProg 0 bitOps preserves entire state:
    ((RAMComp.pure (12345 + 67890 : ℕ)).cost.totalOps = 0 ∧
      ∀ (P : SRamProg 4 4 16) (coins : ℕ → Bool) (st : SRamState 4 4 16),
        sramBitOps P coins st = 0 → sramFinalState P coins st = st) ∧
    -- (4) Bare RAMComp.ramReadFin 1 1 charges 2, while SRamProg at W=1024 charges ≥ 1025:
    ((RAMComp.ramReadFin 1 1 (fun _ : Fin 4 => (0 : Fin (2 ^ 1024))) ⟨0, by omega⟩).cost.totalOps = 2 ∧
      ∀ (rD rA : Fin 4) (coins : ℕ → Bool) (st : SRamState 4 4 1024),
        1025 ≤ sramBitOps (.instr (.loadMem rD rA)) coins st) ∧
    -- (5) D6 structural lower bound & exact [5/8, 3/8] CDF sampling from 3 fair coins:
    (4 * sramMemOpCost 16 16 ≤
      sramWorstBitOps (sramBuildAndSampleCDF (R := 16) (M_mem := 16) (W := 16) 2 0 4 3
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
        ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩) ∧
      (sramOutDistWith 3
        (sramBuildAndSampleCDF (R := 16) (M_mem := 16) (W := 16) 2 0 4 3
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
          ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)
        costCheckInit
        (fun s => (⟨(s.regs ⟨7, by omega⟩).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))
        ⟨0, by omega⟩ : ℝ) = (5 : ℝ) / 8 ∧
      (sramOutDistWith 3
        (sramBuildAndSampleCDF (R := 16) (M_mem := 16) (W := 16) 2 0 4 3
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
          ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)
        costCheckInit
        (fun s => (⟨(s.regs ⟨7, by omega⟩).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))
        ⟨1, by omega⟩ : ℝ) = (3 : ℝ) / 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact ⟨CostedBatchProtocol.singleStep_transcriptGates _ _ _ _ _ _ _ _ τ,
      CostedBatchProtocol.singleStep_transcriptPeakQubits _ _ _ _ _ _ _ _ τ⟩
  · intro τ
    have hc := costCheckProtocol.toCosted_transcriptCopies_le costCheckInit τ
    have hg_le := costCheckProtocol.toCosted_transcriptGates_le costCheckInit τ
    have hg_ge := RealizedProtocol.realized_nonempty_circuit_gates_pos costCheckHStep
      (by simp [costCheckHStep]) 10 _ costCheckInit τ
    have ho := costCheckProtocol.toCosted_transcriptOracleCalls_eq_zero costCheckInit τ
    have hq_le := costCheckProtocol.toCosted_transcriptPeakQubits_le costCheckInit τ
    have hq_ge := (RealizedProtocol.realized_nonempty_copy_qubits_pos costCheckHStep
      (by decide) (by decide) 10 _ costCheckInit τ).1
    refine ⟨hc, hg_ge, hg_le, ho, hq_ge, hq_le⟩
  · exact ⟨rfl, fun P coins st h0 => sramBitOps_eq_zero_imp_state_eq P coins st h0⟩
  · exact ⟨rfl, fun rD rA coins st => (sram_loadMem_1024_ge (M_mem := 4) rD rA).1⟩
  · refine ⟨sramBuildAndSampleCDF_worstBitOps_ge 2 0 4 3 _ _ _ _ _ _ _ _ _ _ _, ?_, ?_⟩
    · have hsum : (∑ i : Fin 2, (costCheckInit.mem ⟨0 + i.val, by omega⟩).val) = 2 ^ 3 := by
        decide
      have hdist := sramBuildAndSampleCDF_dist (R := 16) (M_mem := 16) (W := 16)
        (by decide) (D := 2) (wBase := 0) (cBase := 4) (p_bits := 3)
        (rIdx := ⟨0, by omega⟩) (rAcc := ⟨1, by omega⟩) (rAddr := ⟨2, by omega⟩)
        (rVal := ⟨3, by omega⟩) (rOne := ⟨4, by omega⟩) (rTarget := ⟨5, by omega⟩)
        (rTmp := ⟨6, by omega⟩) (rLo := ⟨7, by omega⟩) (rHi := ⟨8, by omega⟩)
        (rMid := ⟨9, by omega⟩) (rCmp := ⟨10, by omega⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) costCheckInit hsum (by decide) ⟨0, by omega⟩
      simpa [costCheckInit, sramWrap] using hdist
    · have hsum : (∑ i : Fin 2, (costCheckInit.mem ⟨0 + i.val, by omega⟩).val) = 2 ^ 3 := by
        decide
      have hdist := sramBuildAndSampleCDF_dist (R := 16) (M_mem := 16) (W := 16)
        (by decide) (D := 2) (wBase := 0) (cBase := 4) (p_bits := 3)
        (rIdx := ⟨0, by omega⟩) (rAcc := ⟨1, by omega⟩) (rAddr := ⟨2, by omega⟩)
        (rVal := ⟨3, by omega⟩) (rOne := ⟨4, by omega⟩) (rTarget := ⟨5, by omega⟩)
        (rTmp := ⟨6, by omega⟩) (rLo := ⟨7, by omega⟩) (rHi := ⟨8, by omega⟩)
        (rMid := ⟨9, by omega⟩) (rCmp := ⟨10, by omega⟩)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) costCheckInit hsum (by decide) ⟨1, by omega⟩
      simpa [costCheckInit, sramWrap] using hdist

end COSTRegressions

end WUP.Foundations
