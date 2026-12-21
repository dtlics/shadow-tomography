import WUP.Foundations.RAMBitModel
import WUP.Foundations.FiniteSolovayKitaev
import WUP.PauliTomography.CompiledRuntime
import WUP.PauliTomography.PairCompiled

/-!
# Computable Word-RAM Pauli Controllers & Concrete Clifford+T Measurement Circuits
(`WUP.PauliTomography.ExactRealizationCore`)

Provides the **100% computable** Word-RAM classical controllers (`RAMComp`) and concrete
Clifford+T quantum measurement circuits for **Main Theorem 1** and **Proposition E.4**
(Item 04 + computable foundations for Item 02, R2, R3):

1. **Section 1 (100% Computable — zero `noncomputable`):**
   - `ramUnitTallyPair` & `ramPairToSigned`: overflow-free two-counter signed `±1` accumulator
     in `RAMComp`.
   - `pauliSupportParityBit` & `ramPauliSupportParity`: computable computational-basis support
     parity readout for direct Pauli measurement (`≤ 4 * n` bit-ops, `0` RAM accesses).
   - `ramPauliDirectTally` & `ramPauliDirectMedian`: direct-branch signed integer-tally
     accumulator and common-denominator `ramIntMedian` (no dyadic denominator rounding; R2).
   - `ramBellPauliSignBit` & `ramBellPilotTally`: computable `n`-qubit Bell parity decoder and
     `V_J`-shot pilot accumulator.
   - `ramPilotActiveCheck` & `ramPilotMagFloor`: exact integer-square pilot activation test
     (`8 * V_J ≤ 2^(2 * aExp) * S_l`) and MSB-first integer-square-root magnitude floor
     (`Int.floor (2 * √(p_pilot l) / a)`) with zero floating-point square roots (`app_pauli_gates.tex:41–43`).
   - `ramSlotSignBit`, `ramCountSketchTally`, `ramCountSketchVoteDecision`, and
     `ramVotingTallyAndMajority`: full CountSketch decoder distinguishing Y-bins (`b i < 3 * k`)
     from counter bins (`3 * k ≤ b i`), reading `g i`, `o (b i)` (indirect Word-RAM read),
     and `ξ i`, summing across `V_ν` shots and `L` slots, and deciding exact `0 ≤ zNew * rawSum`
     and `negVotes ≤ posVotes` tie rules.
   - `pauliBasisChangeWord` (`≤ 3 * n` Clifford+T gates, `n` live qubits, `0` ancillas) and
     `bellMeasWord` (`2 * n` Clifford+T gates, `2 * n` live qubits, `0` ancillas).
2. **Section 2 (Exact Correctness, Order-Invariance, Unit Tests, & Exact POVM Equivalences):**
   - `pauli_order_invariance_mapBack`: exact equivalence between the computable ordered list
     from `ramPauliDedupMapAndRank` and `labelSet.pauliLabelOrder`, plus concrete tests on
     `[I, X, Y, X]` and `[X, X, I, Y]`.
   - Exact value & `RAMCost` theorems for every controller above.
   - Concrete unit tests covering Y-bins, counter bins, zero/positive/negative ties, and
     positive/boundary/zero/negative pilot thresholds.
   - `directPauliCliffordT_measure_eq_pauliPOVM` and `bellMeasCliffordT_measure_eq_bellPOVM`:
     exact Born-rule POVM equalities proving that `pauliBasisChangeWord` + `stdBasisPOVM` +
     `ramPauliSupportParity` realizes `pauliPOVM P` exactly and `bellMeasWord n` +
     `stdBasisPOVM` realizes `bellPOVM n` exactly on every quantum state!
-/

namespace WUP.PauliTomography

open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1: 100% Computable `RAMComp` Pauli Controllers & Clifford+T Measurement Words -/

section ComputablePauliRealization

/-- Zero-extend a `w₁`-bit unsigned word to `w₂` bits (`w₁ ≤ w₂`; static wiring, 0 ops). -/
def ramZeroExtend {w₁ w₂ : ℕ} (x : BitWord w₁) : BitWord w₂ :=
  fun i => if h : i.val < w₁ then x ⟨i.val, h⟩ else false

/-- Convert a `Qubit` (`Fin 2`) to its 1-bit `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def qubitToBool (q : Qubit) : Bool := decide (q = 1)

/-- Convert a `Bool` to a `Qubit` (`false ↦ 0`, `true ↦ 1`). -/
def boolToQubit (b : Bool) : Qubit := if b then 1 else 0

/-- Accumulate `N` signed `±1` readings (`isNeg s = true` means `-1`, `false` means `+1`)
    into a pair of `w`-bit unsigned counters `(posCnt, negCnt)` via `ramRippleInc`. -/
def ramUnitTallyPair (N w : ℕ) (isNeg : Fin N → RAMComp Bool) :
    RAMComp (BitWord w × BitWord w) :=
  RAMComp.iter N (zeroWord w, zeroWord w) fun s acc =>
    (isNeg s).bind fun neg =>
      (RAMComp.ramBNot neg).bind fun pos =>
        (RAMComp.ramRippleInc w acc.1 pos).bind fun rPos =>
          (RAMComp.ramRippleInc w acc.2 neg).bind fun rNeg =>
            RAMComp.pure (rPos.1, rNeg.1)

/-- Convert an unsigned counter pair `(posCnt, negCnt) : BitWord w × BitWord w` into an
    exact signed two's-complement `(w + 2)`-bit word with value `(posCnt : ℤ) - (negCnt : ℤ)`. -/
def ramPairToSigned (w : ℕ) (p : BitWord w × BitWord w) : RAMComp (BitWord (w + 2)) :=
  RAMComp.ramIntSub (w + 1) (snocBit p.1 false) (snocBit p.2 false)

/-! ### 1A. Direct Pauli Support-Parity Readout, Signed Tally & Exact Common-Denominator Median -/

/-- Exact support parity of computational-basis outcome `x : QubitVec n` on the non-identity
    support of `P : PauliString n` (`0` for even parity `+1`, `1` for odd parity `-1`). -/
def pauliSupportParityBit {n : ℕ} (P : PauliString n) (x : QubitVec n) : Qubit :=
  boolToQubit <|
    (Finset.univ.filter fun k : Fin n => P k ≠ Pauli1.I ∧ x k = 1).card % 2 == 1

/-- Computable `RAMComp` support-parity readout (`≤ 3 * n` 1-bit gates, `0` RAM accesses). -/
def ramPauliSupportParity {n : ℕ} (P : PauliString n) (x : QubitVec n) : RAMComp Qubit :=
  (RAMComp.iter n false fun k acc =>
    let inSupp : Bool := decide (P k ≠ Pauli1.I)
    let bitX : Bool := qubitToBool (x k)
    (RAMComp.ramBAnd inSupp bitX).bind fun contrib =>
      RAMComp.ramBXor acc contrib).bind fun par =>
    RAMComp.pure (boolToQubit par)

/-- Computable `RAMComp` direct-branch signed tally accumulator on `K_dir` measurement shots
    (`res s = 0` contributes `+1`, `res s = 1` contributes `-1`), charging explicit Word-RAM
    reads of `res` plus `ramRippleInc` + final `ramIntSub`. -/
def ramPauliDirectTally (K_dir w : ℕ) (res : Fin K_dir → Qubit) : RAMComp (BitWord (w + 2)) :=
  let addrK := Nat.clog 2 (max 2 K_dir)
  (ramUnitTallyPair K_dir w fun s =>
    (RAMComp.ramReadFin addrK 1 res s).bind fun q =>
      RAMComp.pure (qubitToBool q)).bind fun pn =>
    ramPairToSigned w pn

/-- Computable `RAMComp` coordinatewise direct-branch exact integer-tally median over
    `2 * kMed + 1` independent runs (using `revMap` from `ramPauliDedupMapAndRank` and
    `ramIntMedian` from `RAMBitModel`, with ZERO dyadic rounding of `K_dir`; closing R2!). -/
def ramPauliDirectMedian (M L K_dir kMed w : ℕ)
    (revMap : Fin M → Option (Fin L))
    (runRes : Fin (2 * kMed + 1) → Fin L → Fin K_dir → Qubit) :
    RAMComp (Fin M → BitWord (w + 2)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let addrL := Nat.clog 2 (max 2 L)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := w + 2
  let idTally : BitWord wordW := intToWord wordW (K_dir : ℤ)
  -- First tally every (run, label) pair into a `(2*kMed+1) × L` signed-tally table
  (RAMComp.buildArray (2 * kMed + 1) addrB (L * wordW) fun r =>
    RAMComp.buildArray L addrL wordW fun l =>
      ramPauliDirectTally K_dir w (runRes r l)).bind fun tallies =>
    -- Then compute the exact coordinatewise integer median for each `i : Fin M`
    RAMComp.buildArray M addrM wordW fun i =>
      (RAMComp.ramReadFin addrM (addrL + 1) revMap i).bind fun optL =>
        match optL with
        | none => RAMComp.pure idTally
        | some l =>
            (RAMComp.buildArray (2 * kMed + 1) addrB wordW fun r =>
              (RAMComp.ramReadFin addrB (L * wordW) tallies r).bind fun row =>
                RAMComp.ramReadFin addrL wordW row l).bind fun col =>
              ramIntMedian kMed wordW col

/-! ### 1B. Bell Parity, Exact Integer-Square Pilot Threshold & Magnitude Floor (`app_pauli_gates.tex:41–43`) -/

/-- Single-qubit Bell parity bit (`true` iff `bellPauli1Sign p o = -1`, `false` iff `+1`). -/
def ramBellPauli1SignBit (p : Pauli1) (o : Qubit × Qubit) : RAMComp Bool :=
  let b1 := qubitToBool o.1
  let b2 := qubitToBool o.2
  match p with
  | .I => RAMComp.pure false
  | .Z => RAMComp.pure b2
  | .X => RAMComp.pure b1
  | .Y =>
      (RAMComp.ramBXor b1 b2).bind fun x12 =>
        RAMComp.ramBNot x12

/-- Multi-qubit Bell parity bit (`true` iff `bellPauliSign P x = -1`, `false` iff `+1`). -/
def ramBellPauliSignBit {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) : RAMComp Bool :=
  let addrN := Nat.clog 2 (max 2 n)
  RAMComp.iter n false fun k acc =>
    (RAMComp.ramReadFin addrN 2 P k).bind fun pk =>
      (RAMComp.ramReadFin addrN 2 x k).bind fun xk =>
        (ramBellPauli1SignBit pk xk).bind fun sk =>
          RAMComp.ramBXor acc sk

/-- Accumulate `(posCnt, negCnt)` for `V_J` Bell-pilot shots on Pauli string `P`. -/
def ramBellPilotTally {n : ℕ} (V_J w : ℕ) (P : PauliString n)
    (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : RAMComp (BitWord w × BitWord w) :=
  let addrV := Nat.clog 2 (max 2 V_J)
  ramUnitTallyPair V_J w fun s =>
    (RAMComp.ramReadFin addrV (2 * n) pilotOuts s).bind fun x =>
      ramBellPauliSignBit P x

/-- **Exact Integer-Square Pilot Threshold Test (`ramPilotActiveCheck`, `app_pauli_gates.tex:41`):**
    Given unsigned Bell tally pair `(posCnt, negCnt) : BitWord w × BitWord w`, shot count `V_J`,
    and dyadic precision exponent `aExp` (where `a = 2^{-aExp}`), decides
    `8 * V_J ≤ 2 ^ (2 * aExp) * (posCnt - negCnt)` using pure exact unsigned arithmetic
    (ZERO floating-point division or rounding!).
    Equivalently: `2 * a ^ 2 ≤ (V_J : ℝ)⁻¹ * ∑ s', bellPauliSign P (pilotOuts s') / 4`. -/
def ramPilotActiveCheck (V_J aExp w : ℕ) (pn : BitWord w × BitWord w) : RAMComp Bool :=
  let w_cmp := w + 2 * aExp + 4
  (RAMComp.ramBitCmp w pn.2 pn.1).bind fun isNonneg =>
    (RAMComp.ramRippleSub w pn.1 pn.2 false).bind fun diffPair =>
      let diffExt : BitWord w_cmp := ramZeroExtend diffPair.1
      let scaleWord : BitWord w_cmp := natToWord w_cmp (2 ^ (2 * aExp))
      let lhsWord : BitWord (2 * w_cmp) := natToWord (2 * w_cmp) (8 * V_J)
      (RAMComp.ramShiftAddMul w_cmp scaleWord diffExt).bind fun rhsWord =>
        (RAMComp.ramBitCmp (2 * w_cmp) lhsWord rhsWord).bind fun geThresh =>
          RAMComp.ramBAnd isNonneg geThresh

/-- One MSB-first binary-search step testing bit `bitIdx` of candidate `m : BitWord w_m` against
    `V_J * (acc + 2^bitIdx)^2 ≤ target` in exact unsigned integer arithmetic. -/
def ramPilotMagStep (w_m w_v w_t : ℕ) (vWord : BitWord w_v) (targetWord : BitWord w_t)
    (bitIdx : ℕ) (acc : BitWord w_m) : RAMComp (BitWord w_m) :=
  let w_p := max w_v (2 * w_m)
  let w_c := max (2 * w_p) w_t
  let stepWord : BitWord w_m := natToWord w_m (2 ^ bitIdx)
  (RAMComp.ramRippleAdd w_m acc stepWord false).bind fun candPair =>
    let cand := candPair.1
    (RAMComp.ramShiftAddMul w_m cand cand).bind fun candSq =>
      let vExt : BitWord w_p := ramZeroExtend vWord
      let sqExt : BitWord w_p := ramZeroExtend candSq
      (RAMComp.ramShiftAddMul w_p vExt sqExt).bind fun prodWord =>
        let prodExt : BitWord w_c := ramZeroExtend prodWord
        let tgtExt : BitWord w_c := ramZeroExtend targetWord
        (RAMComp.ramBitCmp w_c prodExt tgtExt).bind fun ok =>
          RAMComp.ramWordMux w_m ok cand acc

/-- **Exact Integer-Square-Root Pilot Magnitude Floor (`ramPilotMagFloor`, `app_pauli_gates.tex:41`):**
    Computes `m : BitWord w_m` satisfying `V_J * m^2 ≤ 2^(2 * aExp) * max(0, posCnt - negCnt) < V_J * (m + 1)^2`
    via `w_m`-step MSB-first binary search — proving exact equality with
    `Int.floor (2 * Real.sqrt (p_pilot l) / a)` with ZERO real square roots! -/
def ramPilotMagFloor (V_J aExp w w_m : ℕ) (pn : BitWord w × BitWord w) : RAMComp (BitWord w_m) :=
  let w_v := Nat.clog 2 (max 2 (V_J + 1))
  let w_s := max w (2 * aExp + 1)
  let w_t := 2 * w_s
  let vWord : BitWord w_v := natToWord w_v V_J
  (RAMComp.ramBitCmp w pn.2 pn.1).bind fun isNonneg =>
    (RAMComp.ramRippleSub w pn.1 pn.2 false).bind fun diffPair =>
      (RAMComp.ramWordMux w isNonneg diffPair.1 (zeroWord w)).bind fun clampedDiff =>
        let diffExt : BitWord w_s := ramZeroExtend clampedDiff
        let scaleWord : BitWord w_s := natToWord w_s (2 ^ (2 * aExp))
        (RAMComp.ramShiftAddMul w_s scaleWord diffExt).bind fun targetWord =>
          RAMComp.iter w_m (zeroWord w_m) fun j acc =>
            ramPilotMagStep w_m w_v w_t vWord targetWord (w_m - 1 - j.val) acc

/-! ### 1C. Full CountSketch Slot, Multi-Slot & Multi-Shot Sign-Vote Decoder (Item 04) -/

/-- **Full Single-Slot CountSketch Sign Decoder (`ramSlotSignBit`, Item 04):**
    Given a `SlotOutcome M k = (b, g, o, ξ)` and index `i : Fin M`, explicitly:
    1. reads bin index `b i : Fin (4 * k)` from Word-RAM,
    2. compares `(b i).val < 3 * k` via `ramBitLt` to distinguish Y-bins from counter bins,
    3. reads sign `g i`, indirectly reads bin readout `o (b i)` at address `b i`, and reads
       extra coin `ξ i`,
    4. returns `true` iff `slotSignOut s i = -1` (`false` iff `+1`):
       - Y-bin (`b i < 3 * k`): `g_i ⊕ o_{b(i)} ⊕ ξ_i`,
       - counter bin (`b i ≥ 3 * k`): `ξ_i`. -/
def ramSlotSignBit {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) : RAMComp Bool :=
  let addrM := Nat.clog 2 (max 2 M)
  let wBin := Nat.clog 2 (max 2 (4 * k + 1))
  let threshWord : BitWord wBin := natToWord wBin (3 * k)
  (RAMComp.ramReadFin addrM wBin s.1 i).bind fun bi =>
    let biWord : BitWord wBin := natToWord wBin bi.val
    (RAMComp.ramBitLt wBin biWord threshWord).bind fun isYBin =>
      (RAMComp.ramReadFin addrM 1 s.2.1 i).bind fun gi =>
        (RAMComp.ramReadFin wBin 1 s.2.2.1 bi).bind fun obi =>
          (RAMComp.ramReadFin addrM 1 s.2.2.2 i).bind fun xii =>
            let bg := qubitToBool gi
            let bo := qubitToBool obi
            let bxi := qubitToBool xii
            (RAMComp.ramBXor bg bo).bind fun goXor =>
              (RAMComp.ramBXor goXor bxi).bind fun yBinNeg =>
                RAMComp.ramBMux isYBin yBinNeg bxi

/-- Accumulate `(posCnt, negCnt)` over all `V_ν` shots × `L` slots of a CountSketch readout
    for coordinate `q : Fin M` using `ramSlotSignBit`. -/
def ramCountSketchTally {M k : ℕ} (V_ν L w : ℕ)
    (reads : Fin V_ν → Fin L → SlotOutcome M k) (q : Fin M) :
    RAMComp (BitWord w × BitWord w) :=
  let addrV := Nat.clog 2 (max 2 V_ν)
  let addrL := Nat.clog 2 (max 2 L)
  RAMComp.iter V_ν (zeroWord w, zeroWord w) fun s accShot =>
    (RAMComp.ramReadFin addrV 1 reads s).bind fun traj =>
      RAMComp.iter L accShot fun t accSlot =>
        (RAMComp.ramReadFin addrL 1 traj t).bind fun slotOut =>
          (ramSlotSignBit slotOut q).bind fun neg =>
            (RAMComp.ramBNot neg).bind fun pos =>
              (RAMComp.ramRippleInc w accSlot.1 pos).bind fun rPos =>
                (RAMComp.ramRippleInc w accSlot.2 neg).bind fun rNeg =>
                  RAMComp.pure (rPos.1, rNeg.1)

/-- **Exact CountSketch Sign-Vote Tie Decision (`ramCountSketchVoteDecision`, Item 04):**
    Decides `0 ≤ zNew * rawSum` from the exact integer Bell-comparison counter pair
    `(zPos, zNeg)` (encoding `zNew = (zPos - zNeg) / (4 * V_z)`) and CountSketch readout
    `reads : Fin V_ν → Fin L → SlotOutcome M k` (encoding `rawSum = L^{-1/2} * (yPos - yNeg)`),
    with ZERO real square roots and exact tie handling (`0 ≤ 0` → `true`)! -/
def ramCountSketchVoteDecision {M k : ℕ} (V_ν L w_z w_y : ℕ)
    (zPN : BitWord w_z × BitWord w_z)
    (reads : Fin V_ν → Fin L → SlotOutcome M k) (q : Fin M) : RAMComp Bool :=
  (ramCountSketchTally V_ν L w_y reads q).bind fun yPN =>
    (RAMComp.ramWordEq w_z zPN.1 zPN.2).bind fun zIsZero =>
      (RAMComp.ramBitLt w_z zPN.2 zPN.1).bind fun zIsPos =>
        (RAMComp.ramBitCmp w_y yPN.2 yPN.1).bind fun yNonneg =>
          (RAMComp.ramBitCmp w_y yPN.1 yPN.2).bind fun yNonpos =>
            (RAMComp.ramBMux zIsPos yNonneg yNonpos).bind fun nonZeroRes =>
              RAMComp.ramBOr zIsZero nonZeroRes

/-- **Computable `RAMComp` Majority Vote over `T` Rounds (`ramVotingTallyAndMajority`):**
    Counts `posVotes` (`some true`) and `negVotes` (`some false`) across `Fin T` and decides
    `negVotes ≤ posVotes` for each label `l : Fin L` (exact tie rule matching
    `compiledPauliRunCosted` and `compiledPairRunCosted`!). -/
def ramVotingTallyAndMajority (L T w : ℕ) (roundVotes : Fin T → Fin L → Option Bool) :
    RAMComp (Fin L → Bool) :=
  let addrL := Nat.clog 2 (max 2 L)
  let addrT := Nat.clog 2 (max 2 T)
  RAMComp.buildArray L addrL 1 fun l =>
    (RAMComp.iter T (zeroWord w, zeroWord w) fun t acc =>
      (RAMComp.ramReadFin addrT 1 roundVotes t).bind fun row =>
        (RAMComp.ramReadFin addrL 2 row l).bind fun v =>
          let isPos : Bool := v == some true
          let isNeg : Bool := v == some false
          (RAMComp.ramRippleInc w acc.1 isPos).bind fun rPos =>
            (RAMComp.ramRippleInc w acc.2 isNeg).bind fun rNeg =>
              RAMComp.pure (rPos.1, rNeg.1)).bind fun pn =>
      RAMComp.ramBitCmp w pn.2 pn.1

/-! ### 1D. Concrete Computable Clifford+T Measurement Circuits (Item 04) -/

/-- Single-qubit basis-change Clifford+T word mapping Pauli `p` to computational `Z`:
    - `X ↦ [H]` (`H† Z H = X`),
    - `Y ↦ [H, T†, T†]` (`(H S†)† Z (H S†) = S H Z H S† = S X S† = Y`),
    - `Z, I ↦ []`. -/
def pauli1BasisWord {n : ℕ} (k : Fin n) : Pauli1 → List (CliffordTGate n)
  | .I => []
  | .Z => []
  | .X => [.H k]
  | .Y => [.H k, .Tdag k, .Tdag k]

/-- Concrete `n`-qubit Clifford+T basis-change circuit for measuring an arbitrary Pauli string `P`
    in the computational basis (`≤ 3 * n` gates, `n` live qubits, `0` ancillas). -/
def pauliBasisChangeWordAux {n : ℕ} (P : PauliString n) : (m : ℕ) → m ≤ n → List (CliffordTGate n)
  | 0, _ => []
  | m + 1, hm =>
      pauli1BasisWord ⟨m, hm⟩ (P ⟨m, hm⟩) ++ pauliBasisChangeWordAux P m (Nat.le_of_succ_le hm)

def pauliBasisChangeWord {n : ℕ} (P : PauliString n) : List (CliffordTGate n) :=
  pauliBasisChangeWordAux P n (le_refl n)

lemma pauli1BasisWord_length_le {n : ℕ} (k : Fin n) (p : Pauli1) :
    (pauli1BasisWord k p).length ≤ 3 := by
  cases p <;> simp [pauli1BasisWord]

lemma pauliBasisChangeWordAux_length_le {n : ℕ} (P : PauliString n) :
    ∀ (m : ℕ) (hm : m ≤ n), (pauliBasisChangeWordAux P m hm).length ≤ 3 * m
  | 0, _ => by simp [pauliBasisChangeWordAux]
  | m + 1, hm => by
      simp only [pauliBasisChangeWordAux, List.length_append]
      have h1 := pauli1BasisWord_length_le ⟨m, hm⟩ (P ⟨m, hm⟩)
      have h2 := pauliBasisChangeWordAux_length_le P m (Nat.le_of_succ_le hm)
      omega

lemma pauliBasisChangeWord_length_le {n : ℕ} (P : PauliString n) :
    (pauliBasisChangeWord P).length ≤ 3 * n :=
  pauliBasisChangeWordAux_length_le P n (le_refl n)

private lemma bellMeasPairWord_ne (n : ℕ) (k : Fin n) :
    Fin.castAdd n k ≠ Fin.natAdd n k := fun h => by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Concrete `2n`-qubit Clifford+T Bell-basis disentangler circuit (`(H ⊗ I) * CNOT` on each pair
    `(k, n + k)`): exact length `2 * n`, `2 * n` live qubits, `0` ancillas! -/
def bellMeasPairWord (n : ℕ) (k : Fin n) : List (CliffordTGate (n + n)) :=
  [CliffordTGate.H (Fin.castAdd n k),
   CliffordTGate.CNOT (Fin.castAdd n k) (Fin.natAdd n k) (bellMeasPairWord_ne n k)]

def bellMeasWordAux (n : ℕ) : (m : ℕ) → m ≤ n → List (CliffordTGate (n + n))
  | 0, _ => []
  | m + 1, hm => bellMeasPairWord n ⟨m, hm⟩ ++ bellMeasWordAux n m (Nat.le_of_succ_le hm)

def bellMeasWord (n : ℕ) : List (CliffordTGate (n + n)) :=
  bellMeasWordAux n n (le_refl n)

lemma bellMeasWordAux_length (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (bellMeasWordAux n m hm).length = 2 * m
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [bellMeasWordAux, bellMeasPairWord, List.length_append, List.length_cons,
        List.length_nil]
      rw [bellMeasWordAux_length n m (Nat.le_of_succ_le hm)]
      omega

lemma bellMeasWord_length (n : ℕ) : (bellMeasWord n).length = 2 * n :=
  bellMeasWordAux_length n n (le_refl n)

/-- Explicit equivalence identifying a 2-copy register `QubitVec n × QubitVec n` with
    a flat `(n + n)`-qubit register `QubitVec (n + n)`. -/
def bellRegEquiv (n : ℕ) : (QubitVec n × QubitVec n) ≃ QubitVec (n + n) where
  toFun pq := Fin.append pq.1 pq.2
  invFun z := (fun k => z (Fin.castAdd n k), fun k => z (Fin.natAdd n k))
  left_inv pq := by
    rcases pq with ⟨p, q⟩
    ext k
    · change (Fin.append p q (Fin.castAdd n k)).val = (p k).val
      rw [Fin.append_left]
    · change (Fin.append p q (Fin.natAdd n k)).val = (q k).val
      rw [Fin.append_right]
  right_inv z := by
    funext i
    dsimp only
    by_cases hi : i.val < n
    · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi', Fin.append_left]
    · have hi' : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right]

/-- Explicit equivalence identifying computational-basis outcomes `QubitVec (n + n)` with
    `n`-qubit Bell outcome pairs `Fin n → Qubit × Qubit`. -/
def bellOutEquiv (n : ℕ) : QubitVec (n + n) ≃ (Fin n → Qubit × Qubit) where
  toFun z k := (z (Fin.castAdd n k), z (Fin.natAdd n k))
  invFun o := Fin.append (fun k => (o k).1) (fun k => (o k).2)
  left_inv z := by
    funext i
    dsimp only
    by_cases hi : i.val < n
    · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi', Fin.append_left]
    · have hi' : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right]
  right_inv o := by
    funext k
    dsimp only
    rw [Fin.append_left, Fin.append_right]

/-! ### 1E. Inner-Loop Bell-Comparison, E.4 Terminal Vote & Large-Branch Median Controllers (Item 02 & 04) -/

/-- Computable `RAMComp` tally pair `(posCnt, negCnt)` for `V_E` single-qubit `±1` readout bits
    (`0 ↦ +1`, `1 ↦ -1`), charging explicit Word-RAM reads of `reads`. -/
def ramQubitReadoutTally (V_E w_e : ℕ) (reads : Fin V_E → Qubit) : RAMComp (BitWord w_e × BitWord w_e) :=
  let addrV := Nat.clog 2 (max 2 V_E)
  ramUnitTallyPair V_E w_e fun s =>
    (RAMComp.ramReadFin addrV 1 reads s).bind fun q =>
      RAMComp.pure (qubitToBool q)

/-- **Exact Integer Bell-Comparison Pass Check (`ramBellComparePassCheck`, Item 02 & 04):**
    Given unsigned Bell tally pairs `pPN` (over `V_J` shots) and `zPN` (over `V_E` shots),
    decides `p_pos / 2 ≤ |zNew|` via exact integer cross-multiplication
    `V_E * (pPos - pNeg) ≤ 2 * V_J * |zPos - zNeg|` (returning `true` whenever `pPos ≤ pNeg`),
    with ZERO floating-point division or rounding (`CompiledRuntime.lean:1072`, `PairCompiledCore.lean:2192`). -/
def ramBellComparePassCheck (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p) (zPN : BitWord w_e × BitWord w_e) : RAMComp Bool :=
  let w_mul := max (Nat.clog 2 (max 2 (V_E + 1)))
    (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_p w_e))
  (RAMComp.ramBitLt w_p pPN.2 pPN.1).bind fun hpPos =>
    (RAMComp.ramRippleSub w_p pPN.1 pPN.2 false).bind fun pDiffP =>
      (RAMComp.ramBitLt w_e zPN.1 zPN.2).bind fun hzNeg =>
        (RAMComp.ramRippleSub w_e zPN.1 zPN.2 false).bind fun zPosDiff =>
          (RAMComp.ramRippleSub w_e zPN.2 zPN.1 false).bind fun zNegDiff =>
            (RAMComp.ramWordMux w_e hzNeg zNegDiff.1 zPosDiff.1).bind fun zAbs =>
              let pExt : BitWord w_mul := ramZeroExtend pDiffP.1
              let zExt : BitWord w_mul := ramZeroExtend zAbs
              (RAMComp.ramShiftAddMul w_mul (natToWord w_mul V_E) pExt).bind fun lhs =>
                (RAMComp.ramShiftAddMul w_mul (natToWord w_mul (2 * V_J)) zExt).bind fun rhs =>
                  (RAMComp.ramBitLt (2 * w_mul) rhs lhs).bind fun gt =>
                    (RAMComp.ramBNot gt).bind fun le_ok =>
                      (RAMComp.ramBNot hpPos).bind fun pNonpos =>
                        RAMComp.ramBOr pNonpos le_ok

/-- **Exact E.4 Terminal Vote Check (`ramPairTerminalVoteCheck`, Item 02 & 04):**
    Decides `(passed, voteSign)` matching `PairCompiledCore.lean:2178–2184` from exact integer
    tally pairs `(pPN, zPN, trPN, vPN)`:
    - `passed = decide (p_pos / 2 ≤ |zNew| ∧ 0 < htr_hat * ((p_pos / zNew) * hv_hat))`
    - `voteSign = if passed then some (decide (0 ≤ htr_hat)) else none`
    using ZERO floating-point division or rounding! -/
def ramPairTerminalVoteCheck (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p)
    (zPN trPN vPN : BitWord w_e × BitWord w_e) : RAMComp (Bool × Option Bool) :=
  (ramBellComparePassCheck V_J V_E w_p w_e pPN zPN).bind fun passBell =>
    (RAMComp.ramBitLt w_p pPN.1 pPN.2).bind fun pNeg =>
      (RAMComp.ramBitLt w_p pPN.2 pPN.1).bind fun pPos =>
        (RAMComp.ramBOr pNeg pPos).bind fun pNz =>
          (RAMComp.ramBitLt w_e zPN.1 zPN.2).bind fun zNeg =>
            (RAMComp.ramBitLt w_e zPN.2 zPN.1).bind fun zPos =>
              (RAMComp.ramBOr zNeg zPos).bind fun zNz =>
                (RAMComp.ramBitLt w_e trPN.1 trPN.2).bind fun trNeg =>
                  (RAMComp.ramBitLt w_e trPN.2 trPN.1).bind fun trPos =>
                    (RAMComp.ramBOr trNeg trPos).bind fun trNz =>
                      (RAMComp.ramBitLt w_e vPN.1 vPN.2).bind fun vNeg =>
                        (RAMComp.ramBitLt w_e vPN.2 vPN.1).bind fun vPos =>
                          (RAMComp.ramBOr vNeg vPos).bind fun vNz =>
                            (RAMComp.ramBAnd pNz zNz).bind fun nz1 =>
                              (RAMComp.ramBAnd trNz vNz).bind fun nz2 =>
                                (RAMComp.ramBAnd nz1 nz2).bind fun allNz =>
                                  (RAMComp.ramBXor pNeg zNeg).bind fun x1 =>
                                    (RAMComp.ramBXor trNeg vNeg).bind fun x2 =>
                                      (RAMComp.ramBXor x1 x2).bind fun oddNeg =>
                                        (RAMComp.ramBNot oddNeg).bind fun evenNeg =>
                                          (RAMComp.ramBAnd allNz evenNeg).bind fun signPos =>
                                            (RAMComp.ramBAnd passBell signPos).bind fun passed =>
                                              (RAMComp.ramBNot trNeg).bind fun trNonneg =>
                                                RAMComp.pure (passed, if passed then some trNonneg else none)

/-- **Computable Large-Branch Single-Run Output Encoder (`ramLargeRunOutputWord`, Item 02):**
    Encodes one coordinate of a large-branch run into an exact signed `(aExp + 3)`-bit
    two's-complement integer numerator on common denominator `2 ^ aExp`:
    - `none` (identity): `+ 2 ^ aExp`,
    - `some l` with `active l = false`: `0`,
    - `some l` with `active l = true`: `± wordToNat (magWords l)` according to `majBits l`. -/
def ramLargeRunOutputWord {L : ℕ} (aExp : ℕ)
    (rev : Option (Fin L)) (active : Fin L → Bool)
    (magWords : Fin L → BitWord (aExp + 1)) (majBits : Fin L → Bool) :
    RAMComp (BitWord (aExp + 3)) :=
  let addrL := Nat.clog 2 (max 2 L)
  match rev with
  | none => RAMComp.pure (intToWord (aExp + 3) ((2 ^ aExp : ℕ) : ℤ))
  | some l =>
      (RAMComp.ramReadFin addrL 1 active l).bind fun actBit =>
        (RAMComp.ramReadFin addrL (aExp + 1) magWords l).bind fun magW =>
          (RAMComp.ramReadFin addrL 1 majBits l).bind fun majBit =>
            (ramPairToSigned (aExp + 1) (magW, zeroWord (aExp + 1))).bind fun posW =>
              (ramPairToSigned (aExp + 1) (zeroWord (aExp + 1), magW)).bind fun negW =>
                (RAMComp.ramWordMux (aExp + 3) majBit posW negW).bind fun signedW =>
                  RAMComp.ramWordMux (aExp + 3) actBit signedW (zeroWord (aExp + 3))

/-- **End-to-End Large-Branch Coordinatewise Integer Median (`ramLargeBranchFinalMedian`, Item 02):**
    Encodes every reachable large-branch single-run output (`1`, `0`, or `± a * Int.floor(2√p / a)`)
    into `BitWord (aExp + 3)` via `ramLargeRunOutputWord` and computes the exact coordinatewise
    median over `2 * kMed + 1` runs via `ramIntMedian kMed (aExp + 3)`. -/
def ramLargeBranchFinalMedian (M L aExp kMed : ℕ)
    (revMap : Fin M → Option (Fin L))
    (activeRuns : Fin (2 * kMed + 1) → Fin L → Bool)
    (magRuns : Fin (2 * kMed + 1) → Fin L → BitWord (aExp + 1))
    (majRuns : Fin (2 * kMed + 1) → Fin L → Bool) :
    RAMComp (Fin M → BitWord (aExp + 3)) :=
  let addrM := Nat.clog 2 (max 2 M)
  let addrL := Nat.clog 2 (max 2 L)
  let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
  let wordW := aExp + 3
  RAMComp.buildArray M addrM wordW fun i =>
    (RAMComp.ramReadFin addrM (addrL + 1) revMap i).bind fun rev =>
      (RAMComp.buildArray (2 * kMed + 1) addrB wordW fun r =>
        ramLargeRunOutputWord aExp rev (activeRuns r) (magRuns r) (majRuns r)).bind fun col =>
        ramIntMedian kMed wordW col

/-! ### 1F. Concrete Clifford+T Probe Preparation & Probe/CountSketch Readout Circuits (Item 04) -/

private lemma pauliBasisChangeWordAux_length_eq {n : ℕ} (P : PauliString n) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (pauliBasisChangeWordAux P m hm).length =
        ∑ k : Fin m, (pauli1BasisWord (n := n) ⟨k.val, lt_of_lt_of_le k.isLt hm⟩
          (P ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)).length
  | 0, _ => by simp [pauliBasisChangeWordAux]
  | m + 1, hm => by
      rw [pauliBasisChangeWordAux, List.length_append,
        pauliBasisChangeWordAux_length_eq P m (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, add_comm]
      rfl

/-- Concrete `m`-qubit Clifford+T circuit preparing `|+⟩^{⊗ m} = ketPlusAll m` from `|0^m⟩`:
    exact length `m` (`m` Hadamard gates, `0` extra ancillas). -/
def probePlusPrepWord (m : ℕ) : List (CliffordTGate m) :=
  pauliBasisChangeWord (fun _ : Fin m => Pauli1.X)

lemma probePlusPrepWord_length (m : ℕ) : (probePlusPrepWord m).length = m := by
  unfold probePlusPrepWord pauliBasisChangeWord
  rw [pauliBasisChangeWordAux_length_eq]
  simp [pauli1BasisWord]

/-- Concrete `m`-qubit Clifford+T Y-basis readout circuit (`[H, T†, T†]` on each probe wire):
    exact length `3 * m` (`0` extra ancillas), realizing `probeYPOVM m d` with `stdBasisPOVM`. -/
def probeYReadoutWord (m : ℕ) : List (CliffordTGate m) :=
  pauliBasisChangeWord (fun _ : Fin m => Pauli1.Y)

lemma probeYReadoutWord_length (m : ℕ) : (probeYReadoutWord m).length = 3 * m := by
  unfold probeYReadoutWord pauliBasisChangeWord
  rw [pauliBasisChangeWordAux_length_eq]
  simp [pauli1BasisWord, mul_comm]

/-- Concrete `(4 * k)`-qubit Clifford+T CountSketch bin-measurement readout circuit:
    `[H, T†, T†]` on the `3 * k` Y-bins (`c < 3 * k`) and `[H]` on the `k` X-counter bins
    (`3 * k ≤ c < 4 * k`), exact length `10 * k` (`0` extra ancillas), realizing `binMeasKet k o`
    and `generalSlotKraus` with `stdBasisPOVM` on `4 * k + n ≤ 2 * n` live qubits! -/
def countSketchBinMeasWord (k : ℕ) : List (CliffordTGate (4 * k)) :=
  pauliBasisChangeWord (fun c : Fin (4 * k) => if c.val < 3 * k then Pauli1.Y else Pauli1.X)

lemma countSketchBinMeasWord_length (k : ℕ) : (countSketchBinMeasWord k).length = 10 * k := by
  unfold countSketchBinMeasWord pauliBasisChangeWord
  rw [pauliBasisChangeWordAux_length_eq]
  have hterm : ∀ c : Fin (4 * k),
      (pauli1BasisWord c (if c.val < 3 * k then Pauli1.Y else Pauli1.X)).length =
      if c.val < 3 * k then 3 else 1 := fun c => by
    split_ifs <;> rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have hc1 : (Finset.univ.filter fun c : Fin (4 * k) => c.val < 3 * k).card = 3 * k := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (3 * k))))
      (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)).trans ?_
    simp
  have hc2 : (Finset.univ.filter fun c : Fin (4 * k) => ¬ c.val < 3 * k).card = k := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (4 * k))))
      (p := fun c : Fin (4 * k) => c.val < 3 * k)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [hc1, hc2]; omega

end ComputablePauliRealization

/-! ## Section 2: Exact Correctness Proofs, Order-Invariance, Unit Tests & POVM Equivalences -/

noncomputable section ExactPauliRealizationProofs

/-! ### 2A. Helper BitWord & `RAMComp` Pure-Gate Lemmas -/

private lemma ramBNot_val (x : Bool) : (RAMComp.ramBNot x).val = !x := rfl
private lemma ramBNot_totalOps (x : Bool) : (RAMComp.ramBNot x).cost.totalOps = 1 := rfl
private lemma ramBAnd_val (x y : Bool) : (RAMComp.ramBAnd x y).val = (x && y) := rfl
private lemma ramBAnd_totalOps (x y : Bool) : (RAMComp.ramBAnd x y).cost.totalOps = 1 := rfl
private lemma ramBOr_val (x y : Bool) : (RAMComp.ramBOr x y).val = (x || y) := rfl
private lemma ramBOr_totalOps (x y : Bool) : (RAMComp.ramBOr x y).cost.totalOps = 1 := rfl
private lemma ramBXor_val (x y : Bool) : (RAMComp.ramBXor x y).val = xor x y := rfl
private lemma ramBXor_totalOps (x y : Bool) : (RAMComp.ramBXor x y).cost.totalOps = 1 := rfl
private lemma ramBMux_val (s x y : Bool) : (RAMComp.ramBMux s x y).val = if s then x else y := rfl
private lemma ramBMux_totalOps (s x y : Bool) : (RAMComp.ramBMux s x y).cost.totalOps = 1 := rfl
private lemma ramWordMux_val (w : ℕ) (s : Bool) (x y : BitWord w) :
    (RAMComp.ramWordMux w s x y).val = (wordMux w s x y).val := rfl
private lemma ramWordMux_totalOps (w : ℕ) (s : Bool) (x y : BitWord w) :
    (RAMComp.ramWordMux w s x y).cost.totalOps = (wordMux w s x y).steps := Nat.add_zero _
private lemma ramWordEq_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramWordEq w x y).val = (wordEq w x y).val := rfl
private lemma ramWordEq_totalOps (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramWordEq w x y).cost.totalOps = (wordEq w x y).steps := Nat.add_zero _
private lemma ramRippleAdd_val (w : ℕ) (x y : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w x y c).val = (rippleAdd w x y c).val := rfl
private lemma ramRippleAdd_totalOps (w : ℕ) (x y : BitWord w) (c : Bool) :
    (RAMComp.ramRippleAdd w x y c).cost.totalOps = (rippleAdd w x y c).steps := Nat.add_zero _
private lemma ramRippleSub_val (w : ℕ) (x y : BitWord w) (b : Bool) :
    (RAMComp.ramRippleSub w x y b).val = (rippleSub w x y b).val := rfl
private lemma ramRippleSub_totalOps (w : ℕ) (x y : BitWord w) (b : Bool) :
    (RAMComp.ramRippleSub w x y b).cost.totalOps = (rippleSub w x y b).steps := Nat.add_zero _
private lemma ramRippleInc_val (w : ℕ) (x : BitWord w) (c : Bool) :
    (RAMComp.ramRippleInc w x c).val = (rippleInc w x c).val := rfl
private lemma ramRippleInc_totalOps (w : ℕ) (x : BitWord w) (c : Bool) :
    (RAMComp.ramRippleInc w x c).cost.totalOps = (rippleInc w x c).steps := Nat.add_zero _
private lemma ramBitLt_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramBitLt w x y).val = (bitLt w x y).val := rfl
private lemma ramBitLt_totalOps (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramBitLt w x y).cost.totalOps = (bitLt w x y).steps := Nat.add_zero _
private lemma ramBitCmp_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramBitCmp w x y).val = (bitCmp w x y).val := rfl
private lemma ramBitCmp_totalOps (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramBitCmp w x y).cost.totalOps = (bitCmp w x y).steps := Nat.add_zero _
private lemma ramShiftAddMul_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramShiftAddMul w x y).val = (shiftAddMul w x y).val := rfl
private lemma ramShiftAddMul_totalOps (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramShiftAddMul w x y).cost.totalOps = (shiftAddMul w x y).steps := Nat.add_zero _
private lemma ramIntSub_val (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramIntSub w x y).val = (intSub w x y).val := rfl
private lemma ramIntSub_totalOps (w : ℕ) (x y : BitWord w) :
    (RAMComp.ramIntSub w x y).cost.totalOps = (intSub w x y).steps := Nat.add_zero _
private lemma ramReadFin_val {N : ℕ} {α : Type} (a w : ℕ) (arr : Fin N → α) (idx : Fin N) :
    (RAMComp.ramReadFin a w arr idx).val = arr idx := rfl
private lemma ramReadFin_totalOps {N : ℕ} {α : Type} (a w : ℕ) (arr : Fin N → α) (idx : Fin N) :
    (RAMComp.ramReadFin a w arr idx).cost.totalOps = max 1 (a + w) := Nat.zero_add _
private lemma fin_card_filter_succ {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun i : Fin m => P i.castSucc).card + if P (Fin.last m) then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

lemma wordToNat_ramZeroExtend : ∀ {w₁ w₂ : ℕ} (_h : w₁ ≤ w₂) (x : BitWord w₁),
    wordToNat (ramZeroExtend (w₂ := w₂) x) = wordToNat x
  | 0, w₂, _, x => by
      have h0 : ramZeroExtend (w₂ := w₂) x = zeroWord w₂ := by
        funext i; simp [ramZeroExtend, zeroWord]
      rw [h0, wordToNat_zeroWord, wordToNat]
  | w₁ + 1, 0, h, _ => by omega
  | w₁ + 1, w₂ + 1, h, x => by
      change (ramZeroExtend (w₂ := w₂ + 1) x 0).toNat +
          2 * wordToNat (fun i : Fin w₂ => ramZeroExtend (w₂ := w₂ + 1) x i.succ) =
        (x 0).toNat + 2 * wordToNat (fun i : Fin w₁ => x i.succ)
      have h0 : ramZeroExtend (w₂ := w₂ + 1) x 0 = x 0 := by
        simp [ramZeroExtend]
      have htl : (fun i : Fin w₂ => ramZeroExtend (w₂ := w₂ + 1) x i.succ) =
          ramZeroExtend (w₂ := w₂) (fun i : Fin w₁ => x i.succ) := by
        funext i
        simp only [ramZeroExtend, Fin.val_succ]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rfl
      rw [h0, htl, wordToNat_ramZeroExtend (by omega)]

lemma intWordToInt_snocBit_false {w : ℕ} (x : BitWord w) :
    intWordToInt (snocBit x false) = (wordToNat x : ℤ) := by
  rw [intWordToInt_eq_sub, wordToNat_snocBit]
  simp [snocBit, Fin.snoc_last]

lemma qubitToBool_eq_true (q : Qubit) : qubitToBool q = true ↔ q = 1 := by
  simp [qubitToBool]

lemma qubitToBool_eq_false (q : Qubit) : qubitToBool q = false ↔ q = 0 := by
  fin_cases q <;> decide

lemma boolToQubit_qubitToBool (q : Qubit) : boolToQubit (qubitToBool q) = q := by
  fin_cases q <;> decide

lemma qubitSign_eq_of_qubitToBool (q : Qubit) :
    qubitSign q = if qubitToBool q then -1 else 1 := by
  fin_cases q <;> simp [qubitSign, qubitToBool]

lemma ramUnitTallyPair_val (N w : ℕ) (isNeg : Fin N → RAMComp Bool) (hN : N < 2 ^ w) :
    wordToNat (ramUnitTallyPair N w isNeg).val.1 =
      (Finset.univ.filter fun s : Fin N => (isNeg s).val = false).card ∧
    wordToNat (ramUnitTallyPair N w isNeg).val.2 =
      (Finset.univ.filter fun s : Fin N => (isNeg s).val = true).card := by
  have haux : ∀ (m : ℕ) (hm : m ≤ N),
      let r := (RAMComp.iter m (zeroWord w, zeroWord w) fun s acc =>
        (isNeg ⟨s.val, by omega⟩).bind fun neg =>
          (RAMComp.ramBNot neg).bind fun pos =>
            (RAMComp.ramRippleInc w acc.1 pos).bind fun rPos =>
              (RAMComp.ramRippleInc w acc.2 neg).bind fun rNeg =>
                RAMComp.pure (rPos.1, rNeg.1)).val
      wordToNat r.1 = (Finset.univ.filter fun s : Fin m => (isNeg ⟨s.val, by omega⟩).val = false).card ∧
      wordToNat r.2 = (Finset.univ.filter fun s : Fin m => (isNeg ⟨s.val, by omega⟩).val = true).card := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [RAMComp.iter, wordToNat_zeroWord]
    | succ m ih =>
        intro hm
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
        dsimp only
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, RAMComp.pure_val, ramBNot_val, ramRippleInc_val, Fin.val_last]
        set acc := (RAMComp.iter m (zeroWord w, zeroWord w) fun s a =>
          (isNeg ⟨s.val, by omega⟩).bind fun neg =>
            (RAMComp.ramBNot neg).bind fun pos =>
              (RAMComp.ramRippleInc w a.1 pos).bind fun rPos =>
                (RAMComp.ramRippleInc w a.2 neg).bind fun rNeg =>
                  RAMComp.pure (rPos.1, rNeg.1)).val
        have hinc1 := rippleInc_spec w acc.1 (!(isNeg ⟨m, hm⟩).val)
        have hinc2 := rippleInc_spec w acc.2 (isNeg ⟨m, hm⟩).val
        have hcard1_le : (Finset.univ.filter fun s : Fin m => (isNeg ⟨s.val, by omega⟩).val = false).card ≤ m :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hcard2_le : (Finset.univ.filter fun s : Fin m => (isNeg ⟨s.val, by omega⟩).val = true).card ≤ m :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hc1_zero : (rippleInc w acc.1 (!(isNeg ⟨m, hm⟩).val)).val.2 = false := by
          by_contra hc
          have hct : (rippleInc w acc.1 (!(isNeg ⟨m, hm⟩).val)).val.2 = true := by
            cases hb : (rippleInc w acc.1 (!(isNeg ⟨m, hm⟩).val)).val.2 <;> simp_all
          rw [hct] at hinc1; simp only [Bool.toNat_true, mul_one] at hinc1
          have hbn : (!(isNeg ⟨m, hm⟩).val).toNat ≤ 1 := by
            cases (isNeg ⟨m, hm⟩).val <;> decide
          have := ih1
          omega
        have hc2_zero : (rippleInc w acc.2 (isNeg ⟨m, hm⟩).val).val.2 = false := by
          by_contra hc
          have hct : (rippleInc w acc.2 (isNeg ⟨m, hm⟩).val).val.2 = true := by
            cases hb : (rippleInc w acc.2 (isNeg ⟨m, hm⟩).val).val.2 <;> simp_all
          rw [hct] at hinc2; simp only [Bool.toNat_true, mul_one] at hinc2
          have hbn : (isNeg ⟨m, hm⟩).val.toNat ≤ 1 := by
            cases (isNeg ⟨m, hm⟩).val <;> decide
          have := ih2
          omega
        rw [hc1_zero] at hinc1
        rw [hc2_zero] at hinc2
        simp only [Bool.toNat_false, mul_zero, add_zero] at hinc1 hinc2
        have hsplit : ∀ (b : Bool),
            (Finset.univ.filter fun s : Fin (m + 1) => (isNeg ⟨s.val, by omega⟩).val = b).card =
            (Finset.univ.filter fun s : Fin m => (isNeg ⟨s.val, by omega⟩).val = b).card +
              (if (isNeg ⟨m, hm⟩).val = b then 1 else 0) := fun b => by
          simpa only [Fin.val_castSucc, Fin.val_last] using
            fin_card_filter_succ (fun s : Fin (m + 1) => (isNeg ⟨s.val, by omega⟩).val = b)
        constructor
        · rw [hsplit false]
          change wordToNat (rippleInc w acc.1 (!(isNeg ⟨m, hm⟩).val)).val.1 = _
          rw [hinc1, ih1]
          cases (isNeg ⟨m, hm⟩).val <;> simp
        · rw [hsplit true]
          change wordToNat (rippleInc w acc.2 (isNeg ⟨m, hm⟩).val).val.1 = _
          rw [hinc2, ih2]
          cases (isNeg ⟨m, hm⟩).val <;> simp
  simpa only [ramUnitTallyPair, Fin.eta] using haux N le_rfl

lemma ramUnitTallyPair_totalOps_le (N w : ℕ) (isNeg : Fin N → RAMComp Bool) (B : ℕ)
    (hB : ∀ s, (isNeg s).cost.totalOps ≤ B) :
    (ramUnitTallyPair N w isNeg).cost.totalOps ≤ N * (B + 4 * w + 1) := by
  unfold ramUnitTallyPair
  refine RAMComp.iter_totalOps_le N _ _ (B + 4 * w + 1) fun s acc => ?_
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero, ramBNot_totalOps, ramRippleInc_totalOps, rippleInc_steps]
  have hs := hB s
  omega

lemma ramPairToSigned_val (w : ℕ) (p : BitWord w × BitWord w) :
    intWordToInt (ramPairToSigned w p).val = (wordToNat p.1 : ℤ) - (wordToNat p.2 : ℤ) := by
  simp only [ramPairToSigned, ramIntSub_val, intSub_spec, intWordToInt_snocBit_false]

lemma ramPairToSigned_totalOps_le (w : ℕ) (p : BitWord w × BitWord w) :
    (ramPairToSigned w p).cost.totalOps ≤ 16 * (w + 2) := by
  simp only [ramPairToSigned, ramIntSub_totalOps]
  exact intSub_steps_le (w + 1) _ _

/-! ### 2B. Pauli Dedup Order-Invariance & Concrete Tests `[I, X, Y, X]` and `[X, X, I, Y]` -/

/-- **Order-Invariance Theorem (`pauli_order_invariance_mapBack`, Item 04):**
    The computable ordered non-identity label list `res.labels` and reverse map `res.revMap`
    returned by `ramPauliDedupMapAndRank n M P` are canonically bijective (`e : Fin res.L ≃ Fin L`)
    with `labelSet.pauliLabelOrder` used inside `compiledPauliRunCosted` / `compiledPairRunCosted`,
    preserving every label and every `mapBack` reconstruction identically! -/
theorem pauli_order_invariance_mapBack (n M : ℕ) (P : Fin M → PauliString n) :
    let res := (ramPauliDedupMapAndRank n M P).val
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let eL := labelSet.pauliLabelOrder
    ∃ e : Fin res.L ≃ Fin labelSet.card,
      (∀ a : Fin res.L, res.labels a = (eL.symm (e a)).1) ∧
      (∀ (est : Fin labelSet.card → ℝ) (i : Fin M),
        (match res.revMap i with | none => (1 : ℝ) | some a => est (e a)) =
        (if hId : P i = pauliId n then (1 : ℝ)
         else est (eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩))) := by
  intro res labelSet eL
  have hspec := ramPauliDedupMapAndRank_spec n M P
  dsimp only at hspec
  obtain ⟨hcard, hnonid, hinj, hnone, hsome, hsurj, _, _⟩ := hspec
  have hmem_res : ∀ a : Fin res.L, res.labels a ∈ labelSet := fun a => by
    obtain ⟨i, hi⟩ := hsurj a
    have hpi := hsome i a hi
    exact Finset.mem_erase.mpr ⟨hnonid a, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpi.symm⟩⟩
  let f : Fin res.L → Fin labelSet.card := fun a => eL ⟨res.labels a, hmem_res a⟩
  have hf_inj : Function.Injective f := fun a b hab => by
    have hsub := eL.injective hab
    exact hinj (congrArg Subtype.val hsub)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp only [Fintype.card_fin]; exact hcard⟩
  let e : Fin res.L ≃ Fin labelSet.card := Equiv.ofBijective f hf_bij
  refine ⟨e, fun a => ?_, fun est i => ?_⟩
  · change res.labels a = (eL.symm (eL ⟨res.labels a, hmem_res a⟩)).1
    rw [Equiv.symm_apply_apply]
  · by_cases hId : P i = pauliId n
    · have hrm : res.revMap i = none := (hnone i).mp hId
      simp [hId, hrm]
    · simp only [hId, ↓reduceDIte]
      cases hrm : res.revMap i with
      | none => exact False.elim (hId ((hnone i).mpr hrm))
      | some a =>
          have hpi : res.labels a = P i := hsome i a hrm
          dsimp only
          congr 1
          change eL ⟨res.labels a, hmem_res a⟩ =
            eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
          congr 1; exact Subtype.ext hpi

/-- Concrete Item 04 verification on `[I, X, Y, X]` and `[X, X, I, Y]`:
    re-exports `test_pauliDedup_IXYX` and `test_pauliDedup_XXIY` from `RAMBitModel` and
    checks `pauli_order_invariance_mapBack` on both lists. -/
theorem test_pauliDedup_both_samples_and_mapBack :
    let r1 := (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val
    let r2 := (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val
    r1.L = 2 ∧ r1.rank = 2 ∧ r1.revMap 0 = none ∧ r1.revMap 1 = r1.revMap 3 ∧
    r2.L = 2 ∧ r2.rank = 2 ∧ r2.revMap 2 = none ∧ r2.revMap 0 = r2.revMap 1 ∧
    (∃ e₁ : Fin r1.L ≃ Fin ((Finset.univ.image pauliSample_IXYX).erase (pauliId 1)).card,
      ∀ a, r1.labels a = (((Finset.univ.image pauliSample_IXYX).erase (pauliId 1)).pauliLabelOrder.symm (e₁ a)).1) ∧
    (∃ e₂ : Fin r2.L ≃ Fin ((Finset.univ.image pauliSample_XXIY).erase (pauliId 1)).card,
      ∀ a, r2.labels a = (((Finset.univ.image pauliSample_XXIY).erase (pauliId 1)).pauliLabelOrder.symm (e₂ a)).1) := by
  obtain ⟨h1L, h1rk, h10, ⟨a0, h11, _, h13⟩, _⟩ := test_pauliDedup_IXYX
  obtain ⟨h2L, h2rk, h22, ⟨b0, h20, h21, _⟩, _⟩ := test_pauliDedup_XXIY
  obtain ⟨e₁, he₁, _⟩ := pauli_order_invariance_mapBack 1 4 pauliSample_IXYX
  obtain ⟨e₂, he₂, _⟩ := pauli_order_invariance_mapBack 1 4 pauliSample_XXIY
  exact ⟨h1L, h1rk, h10, h11.trans h13.symm, h2L, h2rk, h22, h20.trans h21.symm,
    ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩

/-! ### 2C. Direct Support Parity, Signed Tally & Exact Common-Denominator Median Proofs -/

lemma ramPauliSupportParity_val {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    (ramPauliSupportParity P x).val = pauliSupportParityBit P x := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n),
      (RAMComp.iter m false fun k acc =>
        (RAMComp.ramBAnd (decide (P ⟨k.val, by omega⟩ ≠ Pauli1.I)) (qubitToBool (x ⟨k.val, by omega⟩))).bind
          fun contrib => RAMComp.ramBXor acc contrib).val =
      ((Finset.univ.filter fun k : Fin m =>
        P ⟨k.val, by omega⟩ ≠ Pauli1.I ∧ x ⟨k.val, by omega⟩ = 1).card % 2 == 1) := by
    intro m
    induction m with
    | zero => intro _; simp [RAMComp.iter]
    | succ m ih =>
        intro hm
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, ramBAnd_val, ramBXor_val, Fin.val_last, Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hm)]
        have hcard :
            (Finset.univ.filter fun k : Fin (m + 1) =>
              P ⟨k.val, by omega⟩ ≠ Pauli1.I ∧ x ⟨k.val, by omega⟩ = 1).card =
            (Finset.univ.filter fun k : Fin m =>
              P ⟨k.val, by omega⟩ ≠ Pauli1.I ∧ x ⟨k.val, by omega⟩ = 1).card +
            (if P ⟨m, hm⟩ ≠ Pauli1.I ∧ x ⟨m, hm⟩ = 1 then 1 else 0) := by
          simpa only [Fin.val_castSucc, Fin.val_last] using
            fin_card_filter_succ (fun k : Fin (m + 1) => P ⟨k.val, by omega⟩ ≠ Pauli1.I ∧ x ⟨k.val, by omega⟩ = 1)
        rw [hcard]
        set c := (Finset.univ.filter fun k : Fin m =>
          P ⟨k.val, by omega⟩ ≠ Pauli1.I ∧ x ⟨k.val, by omega⟩ = 1).card
        by_cases hp : P ⟨m, hm⟩ = Pauli1.I
        · simp [hp]
        · by_cases hx : x ⟨m, hm⟩ = 1
          · rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
            · simp [hp, hx, qubitToBool, Nat.add_mod, h0]
            · simp [hp, hx, qubitToBool, Nat.add_mod, h1]
          · simp [hp, hx, qubitToBool]
  simp only [ramPauliSupportParity, pauliSupportParityBit, RAMComp.bind_val, RAMComp.pure_val]
  congr 1
  simpa only [Fin.eta] using haux n le_rfl

lemma ramPauliSupportParity_totalOps_le {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    (ramPauliSupportParity P x).cost.totalOps ≤ 2 * n := by
  simp only [ramPauliSupportParity, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  have h := RAMComp.iter_totalOps_le n false
    (fun k acc => (RAMComp.ramBAnd (decide (P k ≠ Pauli1.I)) (qubitToBool (x k))).bind fun contrib =>
      RAMComp.ramBXor acc contrib) 2 (fun k acc => by
        simp [RAMComp.bind_cost, RAMCost.add_totalOps, ramBAnd_totalOps, ramBXor_totalOps])
  omega

lemma ramPauliDirectTally_val (K_dir w : ℕ) (res : Fin K_dir → Qubit) (hK : K_dir < 2 ^ w) :
    (intWordToInt (ramPauliDirectTally K_dir w res).val : ℝ) =
      ∑ s : Fin K_dir, if res s = 0 then (1 : ℝ) else -1 := by
  unfold ramPauliDirectTally
  rw [RAMComp.bind_val, ramPairToSigned_val]
  obtain ⟨hpos, hneg⟩ := ramUnitTallyPair_val K_dir w
    (fun s => (RAMComp.ramReadFin (Nat.clog 2 (max 2 K_dir)) 1 res s).bind fun q => RAMComp.pure (qubitToBool q)) hK
  simp only [RAMComp.bind_val, RAMComp.pure_val, ramReadFin_val, qubitToBool_eq_false,
    qubitToBool_eq_true] at hpos hneg
  rw [hpos, hneg]
  push_cast
  have hsum : (∑ s : Fin K_dir, if res s = 0 then (1 : ℝ) else -1) =
      ((Finset.univ.filter fun s : Fin K_dir => res s = 0).card : ℝ) -
      ((Finset.univ.filter fun s : Fin K_dir => res s = 1).card : ℝ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin K_dir => res s = 0)
      (fun s : Fin K_dir => if res s = 0 then (1 : ℝ) else -1)
    rw [← hpart]
    have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin K_dir => res s = 0),
        (if res s = 0 then (1 : ℝ) else -1) =
        ((Finset.univ.filter fun s : Fin K_dir => res s = 0).card : ℝ) := by
      calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin K_dir => res s = 0), (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_filter.mp hs).2]
        _ = _ := by simp
    have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin K_dir => ¬ res s = 0),
        (if res s = 0 then (1 : ℝ) else -1) =
        -((Finset.univ.filter fun s : Fin K_dir => res s = 1).card : ℝ) := by
      have hfilt : Finset.univ.filter (fun s : Fin K_dir => ¬ res s = 0) =
          Finset.univ.filter (fun s : Fin K_dir => res s = 1) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize hq : res s = q; fin_cases q <;> decide
      rw [hfilt]
      calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin K_dir => res s = 1), (-1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => by
              have hs1 := (Finset.mem_filter.mp hs).2
              simp [hs1]
        _ = _ := by simp
    rw [h1, h2]; ring
  have hcast : ((Finset.univ.filter fun s : Fin K_dir => res s = 0).card : ℝ) -
      ((Finset.univ.filter fun s : Fin K_dir => res s = 1).card : ℝ) =
      ∑ s : Fin K_dir, if res s = 0 then (1 : ℝ) else -1 := hsum.symm
  exact hcast

lemma ramPauliDirectTally_totalOps_le (K_dir w : ℕ) (res : Fin K_dir → Qubit) :
    (ramPauliDirectTally K_dir w res).cost.totalOps ≤
      K_dir * (max 1 (Nat.clog 2 (max 2 K_dir) + 1) + 4 * w + 1) + 16 * (w + 2) := by
  unfold ramPauliDirectTally
  rw [RAMComp.bind_cost, RAMCost.add_totalOps]
  refine Nat.add_le_add ?_ (ramPairToSigned_totalOps_le w _)
  exact ramUnitTallyPair_totalOps_le K_dir w _ (max 1 (Nat.clog 2 (max 2 K_dir) + 1)) fun s => by
    simp [RAMComp.ramReadFin]

/-- **Exact Common-Denominator Median Theorem for Direct Branch (`ramPauliDirectMedian_eq_realMedian`, R2):**
    For EVERY `K_dir ≥ 1` (including odd-factor denominators like `K_dir = 10240`) and width `w`
    with `K_dir < 2 ^ w`, `ramPauliDirectMedian` computes the EXACT coordinatewise `realMedian`
    of the `2 * kMed + 1` direct-branch runs with a SINGLE rescaling by `(K_dir : ℝ)⁻¹`! -/
theorem ramPauliDirectMedian_eq_realMedian {n M L K_dir kMed w : ℕ}
    (hKpos : 1 ≤ K_dir) (hKw : K_dir < 2 ^ w)
    (P : Fin M → PauliString n) (revMap : Fin M → Option (Fin L))
    (_hnone : ∀ i, P i = pauliId n ↔ revMap i = none)
    (runRes : Fin (2 * kMed + 1) → Fin L → Fin K_dir → Qubit) (i : Fin M) :
    (intWordToInt ((ramPauliDirectMedian M L K_dir kMed w revMap runRes).val i) : ℝ) / (K_dir : ℝ) =
      realMedian (k := kMed) fun r : Fin (2 * kMed + 1) =>
        match revMap i with
        | none => (1 : ℝ)
        | some l => (K_dir : ℝ)⁻¹ * ∑ s : Fin K_dir, if runRes r l s = 0 then (1 : ℝ) else -1 := by
  have hKposR : (0 : ℝ) < (K_dir : ℝ) := by exact_mod_cast hKpos
  unfold ramPauliDirectMedian
  simp only [RAMComp.bind_val, RAMComp.buildArray_val, ramReadFin_val]
  cases hrm : revMap i with
  | none =>
      simp only [RAMComp.pure_val]
      have hK_lt : (K_dir : ℤ) < 2 ^ (w + 1) := by
        have h1 : K_dir < 2 ^ (w + 1) := lt_trans hKw (by rw [pow_succ]; omega)
        exact_mod_cast h1
      have hint : intWordToInt (intToWord (w + 2) (K_dir : ℤ)) = (K_dir : ℤ) :=
        intWordToInt_intToWord (w := w + 1) (by linarith only [Nat.cast_nonneg (α := ℤ) K_dir, (by positivity : (0 : ℤ) ≤ 2 ^ (w + 1))]) hK_lt
      rw [hint, Int.cast_natCast, div_self hKposR.ne']
      have hconst : (fun _ : Fin (2 * kMed + 1) => (1 : ℝ)) =
          (fun r : Fin (2 * kMed + 1) => (intWordToInt (intToWord (w + 2) (K_dir : ℤ)) : ℝ) / (K_dir : ℝ)) := by
        funext _; rw [hint, Int.cast_natCast, div_self hKposR.ne']
      have hmed := ramIntMedian_eq_realMedian_div kMed (w + 2) (fun _ => intToWord (w + 2) (K_dir : ℤ))
        (K_dir : ℝ) hKposR
      rw [hconst, ← hmed]
      have hval_const : (ramIntMedian kMed (w + 2) (fun _ => intToWord (w + 2) (K_dir : ℤ))).val =
          intToWord (w + 2) (K_dir : ℤ) := by
        rw [ramIntMedian_val]
        set Lst := (bitInsertionSortInt (2 * kMed + 1) (w + 2) (fun _ => intToWord (w + 2) (K_dir : ℤ))).val
        have hperm := bitInsertionSortInt_perm (2 * kMed + 1) (w + 2) (fun _ => intToWord (w + 2) (K_dir : ℤ))
        have hlen : Lst.length = 2 * kMed + 1 := by rw [hperm.length_eq, List.length_ofFn]
        have hklt : kMed < Lst.length := by omega
        have hmem : Lst[kMed]'hklt ∈ Lst := List.getElem_mem hklt
        have hmem' := hperm.subset hmem
        rw [List.mem_ofFn] at hmem'
        obtain ⟨_, hq⟩ := hmem'
        change Lst.getD kMed (zeroWord (w + 2)) = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
        exact hq.symm
      rw [hval_const, hint, Int.cast_natCast, div_self hKposR.ne']
  | some l =>
      dsimp only
      rw [RAMComp.bind_val]
      have hcol : (RAMComp.buildArray (2 * kMed + 1) (Nat.clog 2 (max 2 (2 * kMed + 1))) (w + 2) fun r =>
            (RAMComp.ramReadFin (Nat.clog 2 (max 2 (2 * kMed + 1))) (L * (w + 2))
              (RAMComp.buildArray (2 * kMed + 1) (Nat.clog 2 (max 2 (2 * kMed + 1))) (L * (w + 2)) fun r =>
                RAMComp.buildArray L (Nat.clog 2 (max 2 L)) (w + 2) fun l' =>
                  ramPauliDirectTally K_dir w (runRes r l')).val r).bind fun row =>
              RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) (w + 2) row l).val =
          fun r => (ramPauliDirectTally K_dir w (runRes r l)).val := by
        funext r
        simp only [RAMComp.buildArray_val, RAMComp.bind_val, ramReadFin_val]
      rw [hcol]
      have hmed := ramIntMedian_eq_realMedian_div kMed (w + 2)
        (fun r => (ramPauliDirectTally K_dir w (runRes r l)).val) (K_dir : ℝ) hKposR
      rw [hmed]
      congr 1; funext r
      rw [div_eq_inv_mul, ramPauliDirectTally_val K_dir w (runRes r l) hKw]

lemma ramPauliDirectMedian_totalOps_le (M L K_dir kMed w : ℕ)
    (revMap : Fin M → Option (Fin L))
    (runRes : Fin (2 * kMed + 1) → Fin L → Fin K_dir → Qubit) :
    let addrM := Nat.clog 2 (max 2 M)
    let addrL := Nat.clog 2 (max 2 L)
    let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
    let wordW := w + 2
    let tallyCost := K_dir * (max 1 (Nat.clog 2 (max 2 K_dir) + 1) + 4 * w + 1) + 16 * (w + 2)
    let medCost := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
      (2 * kMed + 2) * max 1 (addrB + wordW)
    (ramPauliDirectMedian M L K_dir kMed w revMap runRes).cost.totalOps ≤
      (2 * kMed + 1) * (L * (tallyCost + max 1 (addrL + wordW)) + max 1 (addrB + L * wordW)) +
      M * (max 1 (addrM + (addrL + 1)) +
           (2 * kMed + 1) * (max 1 (addrB + L * wordW) + max 1 (addrL + wordW) + max 1 (addrB + wordW)) +
           medCost + max 1 (addrM + wordW)) := by
  intro addrM addrL addrB wordW tallyCost medCost
  unfold ramPauliDirectMedian
  rw [RAMComp.bind_cost, RAMCost.add_totalOps]
  refine Nat.add_le_add ?_ ?_
  · refine RAMComp.buildArray_totalOps_le (2 * kMed + 1) addrB (L * wordW) _
      (L * (tallyCost + max 1 (addrL + wordW))) fun r => ?_
    exact RAMComp.buildArray_totalOps_le L addrL wordW _ tallyCost fun l =>
      ramPauliDirectTally_totalOps_le K_dir w (runRes r l)
  · refine RAMComp.buildArray_totalOps_le M addrM wordW _
      (max 1 (addrM + (addrL + 1)) +
        (2 * kMed + 1) * (max 1 (addrB + L * wordW) + max 1 (addrL + wordW) + max 1 (addrB + wordW)) +
        medCost) fun i => ?_
    rw [RAMComp.bind_cost, RAMCost.add_totalOps, ramReadFin_totalOps, ramReadFin_val]
    cases revMap i with
    | none => simp only [RAMComp.pure_cost, RAMCost.zero_totalOps]; omega
    | some l =>
        rw [RAMComp.bind_cost, RAMCost.add_totalOps]
        set tallies := (RAMComp.buildArray (2 * kMed + 1) addrB (L * wordW) fun r =>
          RAMComp.buildArray L addrL wordW fun l' => ramPauliDirectTally K_dir w (runRes r l')).val
        have hcol := RAMComp.buildArray_totalOps_le (2 * kMed + 1) addrB wordW
          (fun r => (RAMComp.ramReadFin addrB (L * wordW) tallies r).bind fun row =>
            RAMComp.ramReadFin addrL wordW row l)
          (max 1 (addrB + L * wordW) + max 1 (addrL + wordW))
          (fun r => by simp [RAMComp.bind_cost, RAMCost.add_totalOps, ramReadFin_totalOps])
        have hmed := ramIntMedian_totalOps_le kMed wordW
          (RAMComp.buildArray (2 * kMed + 1) addrB wordW fun r =>
            (RAMComp.ramReadFin addrB (L * wordW) tallies r).bind fun row =>
              RAMComp.ramReadFin addrL wordW row l).val
        dsimp only [medCost, addrB, addrL, wordW] at hcol hmed ⊢
        omega

/-! ### 2D. Exact Bell Parity, Integer-Square Pilot Threshold & Magnitude Floor Proofs -/

lemma ramBellPauli1SignBit_val (p : Pauli1) (o : Qubit × Qubit) :
    bellPauli1Sign p o = if (ramBellPauli1SignBit p o).val then -1 else 1 := by
  rcases o with ⟨a, b⟩
  cases p <;> fin_cases a <;> fin_cases b <;>
    simp [bellPauli1Sign, ramBellPauli1SignBit, qubitToBool, ramBXor_val, ramBNot_val]

lemma ramBellPauli1SignBit_totalOps_le (p : Pauli1) (o : Qubit × Qubit) :
    (ramBellPauli1SignBit p o).cost.totalOps ≤ 2 := by
  cases p <;> simp [ramBellPauli1SignBit, ramBXor_totalOps, ramBNot_totalOps]

lemma ramBellPauliSignBit_val {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) :
    bellPauliSign P x = if (ramBellPauliSignBit P x).val then -1 else 1 := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n),
      (∏ k : Fin m, bellPauli1Sign (P ⟨k.val, by omega⟩) (x ⟨k.val, by omega⟩)) =
      if (RAMComp.iter m false fun k acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 n)) 2 P ⟨k.val, by omega⟩).bind fun pk =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 n)) 2 x ⟨k.val, by omega⟩).bind fun xk =>
            (ramBellPauli1SignBit pk xk).bind fun sk =>
              RAMComp.ramBXor acc sk).val then -1 else 1 := by
    intro m
    induction m with
    | zero => intro _; simp [RAMComp.iter]
    | succ m ih =>
        intro hm
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm), RAMComp.iter]
        simp only [RAMComp.bind_val, ramReadFin_val, ramBXor_val, Fin.val_castSucc, Fin.val_last]
        rw [ramBellPauli1SignBit_val (P ⟨m, hm⟩) (x ⟨m, hm⟩)]
        set b1 := (RAMComp.iter m false fun k acc =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 n)) 2 P ⟨k.val, by omega⟩).bind fun pk =>
            (RAMComp.ramReadFin (Nat.clog 2 (max 2 n)) 2 x ⟨k.val, by omega⟩).bind fun xk =>
              (ramBellPauli1SignBit pk xk).bind fun sk =>
                RAMComp.ramBXor acc sk).val
        set b2 := (ramBellPauli1SignBit (P ⟨m, hm⟩) (x ⟨m, hm⟩)).val
        change (if b1 = true then (-1 : ℝ) else 1) * (if b2 = true then -1 else 1) =
          if (b1 ^^ b2) = true then -1 else 1
        cases b1 <;> cases b2 <;> norm_num
  exact haux n le_rfl

lemma ramBellPauliSignBit_totalOps_le {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) :
    (ramBellPauliSignBit P x).cost.totalOps ≤
      n * (2 * max 1 (Nat.clog 2 (max 2 n) + 2) + 3) := by
  unfold ramBellPauliSignBit
  refine RAMComp.iter_totalOps_le n false _ _ fun k acc => ?_
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps,
    ramBXor_totalOps]
  have h1 := ramBellPauli1SignBit_totalOps_le (P k) (x k)
  omega

lemma ramBellPilotTally_sum {n : ℕ} (V_J w : ℕ) (hV : V_J < 2 ^ w)
    (P : PauliString n) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) :
    let pn := (ramBellPilotTally V_J w P pilotOuts).val
    ((wordToNat pn.1 : ℤ) - (wordToNat pn.2 : ℤ) : ℝ) =
      ∑ s : Fin V_J, bellPauliSign P (pilotOuts s) := by
  intro pn
  obtain ⟨hpos, hneg⟩ := ramUnitTallyPair_val V_J w
    (fun s => (RAMComp.ramReadFin (Nat.clog 2 (max 2 V_J)) (2 * n) pilotOuts s).bind fun x =>
      ramBellPauliSignBit P x) hV
  simp only [RAMComp.bind_val, ramReadFin_val] at hpos hneg
  change ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) = _
  rw [show wordToNat pn.1 = _ from hpos, show wordToNat pn.2 = _ from hneg]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = false)
    (fun s : Fin V_J => bellPauliSign P (pilotOuts s))
  rw [← hpart]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = false),
      bellPauliSign P (pilotOuts s) =
      ((Finset.univ.filter fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = false).card : ℝ) := by
    calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = false), (1 : ℝ) :=
          Finset.sum_congr rfl fun s hs => by
            rw [ramBellPauliSignBit_val, (Finset.mem_filter.mp hs).2]; rfl
      _ = _ := by simp
  have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin V_J => ¬ (ramBellPauliSignBit P (pilotOuts s)).val = false),
      bellPauliSign P (pilotOuts s) =
      -((Finset.univ.filter fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = true).card : ℝ) := by
    have hfilt : Finset.univ.filter (fun s : Fin V_J => ¬ (ramBellPauliSignBit P (pilotOuts s)).val = false) =
        Finset.univ.filter (fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = true) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases (ramBellPauliSignBit P (pilotOuts s)).val <;> decide
    rw [hfilt]
    calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin V_J => (ramBellPauliSignBit P (pilotOuts s)).val = true), (-1 : ℝ) :=
          Finset.sum_congr rfl fun s hs => by
            rw [ramBellPauliSignBit_val, (Finset.mem_filter.mp hs).2]; rfl
      _ = _ := by simp
  rw [h1, h2, ← sub_eq_add_neg]
  congr 1

/-- Direct unsigned evaluation lemma for `ramPilotActiveCheck`:
    exact for ANY `(V_J, aExp, w, pn)` with `V_J < 2 ^ w`! -/
lemma ramPilotActiveCheck_eval (V_J aExp w : ℕ) (hVw : V_J < 2 ^ w) (pn : BitWord w × BitWord w) :
    (ramPilotActiveCheck V_J aExp w pn).val =
      decide (wordToNat pn.2 ≤ wordToNat pn.1 ∧ 8 * V_J ≤ 2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2)) := by
  unfold ramPilotActiveCheck
  simp only [RAMComp.bind_val, ramBitCmp_val, ramRippleSub_val, ramShiftAddMul_val,
    ramBAnd_val, bitCmp_val]
  set w_cmp := w + 2 * aExp + 4
  have h8V_lt : 8 * V_J < 2 ^ (2 * w_cmp) := by
    have h1 : 8 * V_J < 2 ^ (w + 3) := by rw [pow_add]; omega
    have h2 : 2 ^ (w + 3) ≤ 2 ^ (2 * w_cmp) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [w_cmp]; omega)
    omega
  have h2a_lt : 2 ^ (2 * aExp) < 2 ^ w_cmp := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [w_cmp]; omega)
  rw [wordToNat_natToWord_of_lt h8V_lt, shiftAddMul_spec, wordToNat_natToWord_of_lt h2a_lt,
    wordToNat_ramZeroExtend (by dsimp only [w_cmp]; omega)]
  by_cases hge : wordToNat pn.2 ≤ wordToNat pn.1
  · have hsub := rippleSub_spec w pn.1 pn.2 false
    have hlt1 := wordToNat_lt pn.1
    have hlt2 := wordToNat_lt pn.2
    have hlt_d := wordToNat_lt (rippleSub w pn.1 pn.2 false).val.1
    have hbout : (rippleSub w pn.1 pn.2 false).val.2 = false := by
      cases hb : (rippleSub w pn.1 pn.2 false).val.2
      · rfl
      · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hsub; omega
    rw [hbout] at hsub; simp only [Bool.toNat_false, mul_zero, add_zero] at hsub
    have hdiff : wordToNat (rippleSub w pn.1 pn.2 false).val.1 = wordToNat pn.1 - wordToNat pn.2 := by omega
    rw [hdiff]
    simp [hge]
  · simp [hge]

/-- **Exact Integer-Square Pilot Threshold Equivalence (`ramPilotActiveCheck_eq_decide`, `app_pauli_gates.tex:41`):**
    Under `1 ≤ V_J`, `V_J < 2 ^ w`, and `a = 2 ^ (-aExp)`, the computable `RAMComp` test
    `ramPilotActiveCheck V_J aExp w (ramBellPilotTally V_J w P pilotOuts).val` equals
    `decide (2 * a ^ 2 ≤ (V_J : ℝ)⁻¹ * ∑ s', bellPauliSign P (pilotOuts s') / 4)` **EXACTLY**! -/
theorem ramPilotActiveCheck_eq_decide {n : ℕ} (V_J aExp w : ℕ)
    (hVpos : 1 ≤ V_J) (hVw : V_J < 2 ^ w)
    (P : PauliString n) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pilot : ℝ := (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') / 4
    (ramPilotActiveCheck V_J aExp w (ramBellPilotTally V_J w P pilotOuts).val).val =
      decide (2 * a ^ 2 ≤ p_pilot) := by
  intro a p_pilot
  set pn := (ramBellPilotTally V_J w P pilotOuts).val
  have hsum : ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) =
      ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') := by
    simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_J w hVw P pilotOuts
  have hp_eq : p_pilot = ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) / (4 * (V_J : ℝ)) := by
    dsimp only [p_pilot]
    rw [← Finset.sum_div, ← hsum]; ring
  have hVposR : (0 : ℝ) < (V_J : ℝ) := by exact_mod_cast hVpos
  have ha_sq : a ^ 2 = ((2 ^ (2 * aExp) : ℕ) : ℝ)⁻¹ := by
    dsimp only [a]
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm aExp 2]
    push_cast; rfl
  have h2pow_pos : (0 : ℝ) < ((2 ^ (2 * aExp) : ℕ) : ℝ) := by positivity
  have hiff : 2 * a ^ 2 ≤ p_pilot ↔
      wordToNat pn.2 ≤ wordToNat pn.1 ∧ 8 * V_J ≤ 2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2) := by
    rw [hp_eq, ha_sq, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (V_J : ℝ))]
    have hmul_iff : 2 * ((2 ^ (2 * aExp) : ℕ) : ℝ)⁻¹ * (4 * (V_J : ℝ)) ≤
          (wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ) ↔
        8 * (V_J : ℝ) ≤ ((2 ^ (2 * aExp) : ℕ) : ℝ) * ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) := by
      rw [← mul_le_mul_iff_right₀ h2pow_pos]
      have hL : ((2 ^ (2 * aExp) : ℕ) : ℝ) * (2 * ((2 ^ (2 * aExp) : ℕ) : ℝ)⁻¹ * (4 * (V_J : ℝ))) =
          8 * (V_J : ℝ) := by field_simp [h2pow_pos.ne']; ring
      rw [hL]
    rw [hmul_iff]
    constructor
    · intro hle
      have hge : wordToNat pn.2 ≤ wordToNat pn.1 := by
        by_contra hlt
        have hltR : (wordToNat pn.1 : ℝ) < (wordToNat pn.2 : ℝ) := by exact_mod_cast (by omega : wordToNat pn.1 < wordToNat pn.2)
        have hneg : ((2 ^ (2 * aExp) : ℕ) : ℝ) * ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg h2pow_pos (by linarith)
        linarith
      refine ⟨hge, ?_⟩
      have hcast : ((8 * V_J : ℕ) : ℝ) ≤ ((2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge]; exact_mod_cast hle
      exact_mod_cast hcast
    · rintro ⟨hge, hnat⟩
      have hcast : ((8 * V_J : ℕ) : ℝ) ≤ ((2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge] at hcast
      exact_mod_cast hcast
  rw [ramPilotActiveCheck_eval V_J aExp w hVw pn]
  simp [hiff]

lemma ramPilotActiveCheck_totalOps_le (V_J aExp w : ℕ) (pn : BitWord w × BitWord w) :
    let w_cmp := w + 2 * aExp + 4
    (ramPilotActiveCheck V_J aExp w pn).cost.totalOps ≤
      16 * w_cmp ^ 2 + 16 * w_cmp + 16 * w + 1 := by
  intro w_cmp
  unfold ramPilotActiveCheck
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramBitCmp_totalOps, ramRippleSub_totalOps,
    ramShiftAddMul_totalOps, ramBAnd_totalOps, ramRippleSub_val, ramShiftAddMul_val]
  have h1 := bitCmp_steps_le w pn.2 pn.1
  have h2 := rippleSub_steps_le w pn.1 pn.2 false
  have h3 := shiftAddMul_steps_le w_cmp (natToWord w_cmp (2 ^ (2 * aExp)))
    (ramZeroExtend (rippleSub w pn.1 pn.2 false).val.1)
  have h4 := bitCmp_steps_le (2 * w_cmp) (natToWord (2 * w_cmp) (8 * V_J))
    (shiftAddMul w_cmp (natToWord w_cmp (2 ^ (2 * aExp)))
      (ramZeroExtend (rippleSub w pn.1 pn.2 false).val.1)).val
  dsimp only [w_cmp] at h3 h4 ⊢
  omega

private lemma ramPilotMagStep_val (w_m w_v w_t : ℕ) (vWord : BitWord w_v) (targetWord : BitWord w_t)
    (bitIdx : ℕ) (acc : BitWord w_m) :
    let cand := (rippleAdd w_m acc (natToWord w_m (2 ^ bitIdx)) false).val.1
    let w_p := max w_v (2 * w_m)
    let w_c := max (2 * w_p) w_t
    (ramPilotMagStep w_m w_v w_t vWord targetWord bitIdx acc).val =
      if wordToNat (ramZeroExtend (w₂ := w_c)
            (shiftAddMul w_p (ramZeroExtend vWord)
              (ramZeroExtend (shiftAddMul w_m cand cand).val)).val) ≤
          wordToNat (ramZeroExtend (w₂ := w_c) targetWord)
      then cand else acc := by
  unfold ramPilotMagStep
  simp only [RAMComp.bind_val, ramRippleAdd_val, ramShiftAddMul_val,
    ramBitCmp_val, ramWordMux_val, bitCmp_val, wordMux_val, decide_eq_true_eq]

/-- Loop invariant for the MSB-first binary search in `ramPilotMagFloor`:
    computes the exact integer floor `m` with `V_J * m^2 ≤ target < V_J * (m + 1)^2`. -/
lemma ramPilotMagSearch_spec (w_m w_v w_t : ℕ) (vWord : BitWord w_v) (targetWord : BitWord w_t)
    (_hVpos : 1 ≤ wordToNat vWord)
    (htgt_lt : wordToNat targetWord < wordToNat vWord * (2 ^ w_m) ^ 2) :
    let m := (RAMComp.iter w_m (zeroWord w_m) fun j acc =>
      ramPilotMagStep w_m w_v w_t vWord targetWord (w_m - 1 - j.val) acc).val
    wordToNat vWord * (wordToNat m) ^ 2 ≤ wordToNat targetWord ∧
    wordToNat targetWord < wordToNat vWord * (wordToNat m + 1) ^ 2 := by
  set V := wordToNat vWord
  set T := wordToNat targetWord
  have hinv : ∀ (k : ℕ) (hk : k ≤ w_m),
      let acc := (RAMComp.iter k (zeroWord w_m) fun j a =>
        ramPilotMagStep w_m w_v w_t vWord targetWord (w_m - 1 - j.val) a).val
      (2 ^ (w_m - k) ∣ wordToNat acc) ∧
      V * (wordToNat acc) ^ 2 ≤ T ∧
      T < V * (wordToNat acc + 2 ^ (w_m - k)) ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [RAMComp.iter, RAMComp.pure_val, wordToNat_zeroWord, Nat.sub_zero,
          zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero, dvd_zero, Nat.zero_le, true_and]
        exact htgt_lt
    | succ k ih =>
        intro hk
        obtain ⟨hdvd, hlo, hhi⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, Fin.val_last, Fin.val_castSucc]
        set acc := (RAMComp.iter k (zeroWord w_m) fun j a =>
          ramPilotMagStep w_m w_v w_t vWord targetWord (w_m - 1 - j.val) a).val
        set bitIdx := w_m - 1 - k
        have hstep_eq : w_m - k = bitIdx + 1 := by omega
        have hstep_sub : w_m - (k + 1) = bitIdx := by omega
        have h2step : 2 ^ (w_m - k) = 2 * 2 ^ bitIdx := by rw [hstep_eq, pow_succ']
        have hbit_lt : 2 ^ bitIdx < 2 ^ w_m := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hstepWord : wordToNat (natToWord w_m (2 ^ bitIdx)) = 2 ^ bitIdx :=
          wordToNat_natToWord_of_lt hbit_lt
        have hacc_lt : wordToNat acc < 2 ^ w_m := wordToNat_lt acc
        obtain ⟨q, hq⟩ := hdvd
        have hpow_div : 2 ^ (w_m - k) ∣ 2 ^ w_m := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨Q, hQ⟩ := hpow_div
        have hq_lt_Q : q < Q := by
          have hpos : 0 < 2 ^ (w_m - k) := by positivity
          nlinarith
        have hcand_lt : wordToNat acc + 2 ^ bitIdx < 2 ^ w_m := by
          have hle : wordToNat acc + 2 ^ (w_m - k) ≤ 2 ^ w_m := by
            rw [hq, hQ]; have : q + 1 ≤ Q := hq_lt_Q; nlinarith
          have : 0 < 2 ^ bitIdx := by positivity
          omega
        rw [ramPilotMagStep_val w_m w_v w_t vWord targetWord bitIdx acc]
        have hadd_spec := rippleAdd_spec w_m acc (natToWord w_m (2 ^ bitIdx)) false
        have hcout : (rippleAdd w_m acc (natToWord w_m (2 ^ bitIdx)) false).val.2 = false := by
          cases hc : (rippleAdd w_m acc (natToWord w_m (2 ^ bitIdx)) false).val.2
          · rfl
          · rw [hc] at hadd_spec
            simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero, hstepWord] at hadd_spec
            omega
        rw [hcout] at hadd_spec
        simp only [Bool.toNat_false, mul_zero, add_zero, hstepWord] at hadd_spec
        set cand := (rippleAdd w_m acc (natToWord w_m (2 ^ bitIdx)) false).val.1
        have hcand_val : wordToNat cand = wordToNat acc + 2 ^ bitIdx := hadd_spec
        set w_p := max w_v (2 * w_m)
        set w_c := max (2 * w_p) w_t
        have hprod_val :
            wordToNat (ramZeroExtend (w₂ := w_c)
              (shiftAddMul w_p (ramZeroExtend vWord)
                (ramZeroExtend (shiftAddMul w_m cand cand).val)).val) =
            V * (wordToNat cand) ^ 2 := by
          rw [wordToNat_ramZeroExtend (le_max_left _ _), shiftAddMul_spec,
            wordToNat_ramZeroExtend (le_max_left _ _),
            wordToNat_ramZeroExtend (le_max_right _ _), shiftAddMul_spec, sq]
        have htgt_val : wordToNat (ramZeroExtend (w₂ := w_c) targetWord) = T :=
          wordToNat_ramZeroExtend (le_max_right _ _) targetWord
        rw [hprod_val, htgt_val, hstep_sub]
        by_cases hok : V * (wordToNat cand) ^ 2 ≤ T
        · rw [ite_eq_left hok]
          refine ⟨?_, hok, ?_⟩
          · rw [hcand_val, hq, h2step]; exact ⟨2 * q + 1, by ring⟩
          · rw [hcand_val, add_assoc, ← two_mul, ← h2step]; exact hhi
        · rw [ite_eq_right hok]
          refine ⟨?_, hlo, ?_⟩
          · rw [hq, h2step]; exact ⟨2 * q, by ring⟩
          · rw [← hcand_val]; omega
  obtain ⟨_, hlo, hhi⟩ := hinv w_m le_rfl
  rw [Nat.sub_self, pow_zero] at hhi
  exact ⟨hlo, hhi⟩

/-- Direct unsigned evaluation lemma for `ramPilotMagFloor`:
    gives the exact integer square root bounds for ANY `(V_J, aExp, w, w_m, pn)`! -/
lemma ramPilotMagFloor_eval (V_J aExp w w_m : ℕ)
    (hVpos : 1 ≤ V_J) (hwm : aExp + 1 ≤ w_m) (pn : BitWord w × BitWord w)
    (hpos_le : wordToNat pn.1 ≤ V_J) :
    let m := wordToNat (ramPilotMagFloor V_J aExp w w_m pn).val
    V_J * m ^ 2 ≤ 2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2) ∧
    2 ^ (2 * aExp) * (wordToNat pn.1 - wordToNat pn.2) < V_J * (m + 1) ^ 2 := by
  set w_v := Nat.clog 2 (max 2 (V_J + 1))
  set w_s := max w (2 * aExp + 1)
  set w_t := 2 * w_s
  have hV_lt_wv : V_J < 2 ^ w_v := by
    have h1 : V_J + 1 ≤ max 2 (V_J + 1) := le_max_right _ _
    have h2 : max 2 (V_J + 1) ≤ 2 ^ w_v := Nat.le_pow_clog (by norm_num) _
    omega
  have hvWord : wordToNat (natToWord w_v V_J) = V_J := wordToNat_natToWord_of_lt hV_lt_wv
  have h2a_lt : 2 ^ (2 * aExp) < 2 ^ w_s := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [w_s]; omega)
  have hscale : wordToNat (natToWord w_s (2 ^ (2 * aExp))) = 2 ^ (2 * aExp) :=
    wordToNat_natToWord_of_lt h2a_lt
  dsimp only [ramPilotMagFloor]
  simp only [RAMComp.bind_val, ramBitCmp_val, ramRippleSub_val, ramWordMux_val,
    ramShiftAddMul_val, bitCmp_val, wordMux_val]
  by_cases hge : wordToNat pn.2 ≤ wordToNat pn.1
  · simp only [hge, decide_true, ↓reduceIte]
    have hsub := rippleSub_spec w pn.1 pn.2 false
    have hlt1 := wordToNat_lt pn.1
    have hlt2 := wordToNat_lt pn.2
    have hlt_d := wordToNat_lt (rippleSub w pn.1 pn.2 false).val.1
    have hbout : (rippleSub w pn.1 pn.2 false).val.2 = false := by
      cases hb : (rippleSub w pn.1 pn.2 false).val.2
      · rfl
      · rw [hb] at hsub; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hsub; omega
    rw [hbout] at hsub; simp only [Bool.toNat_false, mul_zero, add_zero] at hsub
    set d := wordToNat pn.1 - wordToNat pn.2
    have hdiff : wordToNat (rippleSub w pn.1 pn.2 false).val.1 = d := by omega
    set tgt := (shiftAddMul w_s (natToWord w_s (2 ^ (2 * aExp)))
      (ramZeroExtend (rippleSub w pn.1 pn.2 false).val.1)).val
    have htgt_val : wordToNat tgt = 2 ^ (2 * aExp) * d := by
      rw [shiftAddMul_spec, hscale, wordToNat_ramZeroExtend (le_max_left _ _), hdiff]
    have htgt_lt : wordToNat tgt < wordToNat (natToWord w_v V_J) * (2 ^ w_m) ^ 2 := by
      rw [htgt_val, hvWord]
      have hd_le : d ≤ V_J := by omega
      have hpow_lt : 2 ^ (2 * aExp) < (2 ^ w_m) ^ 2 := by
        rw [← pow_mul, mul_comm w_m 2]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h1 : 2 ^ (2 * aExp) * d ≤ 2 ^ (2 * aExp) * V_J := Nat.mul_le_mul_left _ hd_le
      have h2 : 2 ^ (2 * aExp) * V_J < (2 ^ w_m) ^ 2 * V_J := Nat.mul_lt_mul_of_pos_right hpow_lt hVpos
      linarith
    obtain ⟨hlo, hhi⟩ := ramPilotMagSearch_spec w_m w_v w_t (natToWord w_v V_J) tgt
      (by rw [hvWord]; exact hVpos) htgt_lt
    rw [hvWord, htgt_val] at hlo hhi
    exact ⟨hlo, hhi⟩
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    set tgt := (shiftAddMul w_s (natToWord w_s (2 ^ (2 * aExp))) (ramZeroExtend (zeroWord w))).val
    have htgt0 : wordToNat tgt = 0 := by
      rw [shiftAddMul_spec, wordToNat_ramZeroExtend (le_max_left _ _), wordToNat_zeroWord, mul_zero]
    have htgt_lt : wordToNat tgt < wordToNat (natToWord w_v V_J) * (2 ^ w_m) ^ 2 := by
      rw [htgt0, hvWord]; positivity
    obtain ⟨hlo, hhi⟩ := ramPilotMagSearch_spec w_m w_v w_t (natToWord w_v V_J) tgt
      (by rw [hvWord]; exact hVpos) htgt_lt
    rw [hvWord, htgt0] at hlo hhi
    have hd0 : wordToNat pn.1 - wordToNat pn.2 = 0 := by omega
    rw [hd0, mul_zero]; exact ⟨hlo, hhi⟩

/-- **Exact Integer-Square-Root Magnitude Floor Theorem (`ramPilotMagFloor_eq_floor`, `app_pauli_gates.tex:41`):**
    Under `1 ≤ V_J`, `V_J < 2 ^ w`, `aExp + 1 ≤ w_m`, and `a = 2 ^ (-aExp)`, the computable `RAMComp`
    binary search `ramPilotMagFloor V_J aExp w w_m (ramBellPilotTally V_J w P pilotOuts).val` equals
    `Int.floor (2 * Real.sqrt (p_pilot) / a)` **EXACTLY** for every pilot outcome (positive, zero, or negative)! -/
theorem ramPilotMagFloor_eq_floor {n : ℕ} (V_J aExp w w_m : ℕ)
    (hVpos : 1 ≤ V_J) (hVw : V_J < 2 ^ w) (hwm : aExp + 1 ≤ w_m)
    (P : PauliString n) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pilot : ℝ := (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') / 4
    ((wordToNat (ramPilotMagFloor V_J aExp w w_m (ramBellPilotTally V_J w P pilotOuts).val).val : ℕ) : ℤ) =
      Int.floor (2 * Real.sqrt p_pilot / a) := by
  intro a p_pilot
  set pn := (ramBellPilotTally V_J w P pilotOuts).val
  have hsum : ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) =
      ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') := by
    simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_J w hVw P pilotOuts
  have hp_eq : p_pilot = ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) / (4 * (V_J : ℝ)) := by
    dsimp only [p_pilot]; rw [← Finset.sum_div, ← hsum]; ring
  have hpos_le_V : wordToNat pn.1 ≤ V_J := by
    obtain ⟨h1, _⟩ := ramUnitTallyPair_val V_J w
      (fun s => (RAMComp.ramReadFin (Nat.clog 2 (max 2 V_J)) (2 * n) pilotOuts s).bind fun x =>
        ramBellPauliSignBit P x) hVw
    rw [show wordToNat pn.1 = _ from h1]; exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨hlo, hhi⟩ := ramPilotMagFloor_eval V_J aExp w w_m hVpos hwm pn hpos_le_V
  set m := wordToNat (ramPilotMagFloor V_J aExp w w_m pn).val
  by_cases hge : wordToNat pn.2 ≤ wordToNat pn.1
  · symm; rw [Int.floor_eq_iff]
    have hVposR : (0 : ℝ) < (V_J : ℝ) := by exact_mod_cast hVpos
    set d := wordToNat pn.1 - wordToNat pn.2
    have hd_eq : (d : ℝ) = (wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ) := Nat.cast_sub hge
    have hp_nn : 0 ≤ p_pilot := by rw [hp_eq, ← hd_eq]; positivity
    have hR_nn : 0 ≤ 2 * Real.sqrt p_pilot / a := by
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      positivity
    have hR_sq : (2 * Real.sqrt p_pilot / a) ^ 2 = ((2 ^ (2 * aExp) * d : ℕ) : ℝ) / (V_J : ℝ) := by
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      rw [div_pow, mul_pow, Real.sq_sqrt hp_nn, hp_eq, ← hd_eq]
      have ha_sq : a ^ 2 = ((2 ^ (2 * aExp) : ℕ) : ℝ)⁻¹ := by
        dsimp only [a]; rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm aExp 2]; push_cast; rfl
      rw [ha_sq]; push_cast; field_simp [hVposR.ne']; ring
    constructor
    · have hloR : (V_J : ℝ) * (m : ℝ) ^ 2 ≤ ((2 ^ (2 * aExp) * d : ℕ) : ℝ) := by exact_mod_cast hlo
      have hsq : (m : ℝ) ^ 2 ≤ (2 * Real.sqrt p_pilot / a) ^ 2 := by
        rw [hR_sq, le_div_iff₀ hVposR]; linarith
      push_cast; nlinarith only [hsq, hR_nn, Nat.cast_nonneg (α := ℝ) m]
    · have hhiR : ((2 ^ (2 * aExp) * d : ℕ) : ℝ) < (V_J : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hhi
      have hsq : (2 * Real.sqrt p_pilot / a) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
        rw [hR_sq, div_lt_iff₀ hVposR]; push_cast at hhiR ⊢; linarith
      push_cast; nlinarith only [hsq, hR_nn, Nat.cast_nonneg (α := ℝ) m]
  · have hd0 : wordToNat pn.1 - wordToNat pn.2 = 0 := by omega
    rw [hd0, mul_zero] at hlo
    have hm0 : m = 0 := by nlinarith
    rw [hm0]
    have hp_neg : p_pilot ≤ 0 := by
      rw [hp_eq]
      have hltR : (wordToNat pn.1 : ℝ) < (wordToNat pn.2 : ℝ) := by
        exact_mod_cast (by omega : wordToNat pn.1 < wordToNat pn.2)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos hp_neg]; simp

lemma ramPilotMagFloor_totalOps_le (V_J aExp w w_m : ℕ) (pn : BitWord w × BitWord w) :
    let w_v := Nat.clog 2 (max 2 (V_J + 1))
    let w_s := max w (2 * aExp + 1)
    let w_t := 2 * w_s
    let w_p := max w_v (2 * w_m)
    let w_c := max (2 * w_p) w_t
    (ramPilotMagFloor V_J aExp w w_m pn).cost.totalOps ≤
      16 * w_s ^ 2 + 17 * w + w_m * (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m) := by
  intro w_v w_s w_t w_p w_c
  unfold ramPilotMagFloor
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramBitCmp_totalOps, ramRippleSub_totalOps,
    ramWordMux_totalOps, ramShiftAddMul_totalOps, ramBitCmp_val, ramRippleSub_val, ramWordMux_val,
    ramShiftAddMul_val]
  have h1 := bitCmp_steps_le w pn.2 pn.1
  have h2 := rippleSub_steps_le w pn.1 pn.2 false
  have h3 : (wordMux w (bitCmp w pn.2 pn.1).val (rippleSub w pn.1 pn.2 false).val.1 (zeroWord w)).steps = w :=
    wordMux_steps _ _ _ _
  have h4 := shiftAddMul_steps_le w_s (natToWord w_s (2 ^ (2 * aExp)))
    (ramZeroExtend (wordMux w (bitCmp w pn.2 pn.1).val (rippleSub w pn.1 pn.2 false).val.1 (zeroWord w)).val)
  set tgtW := (shiftAddMul w_s (natToWord w_s (2 ^ (2 * aExp)))
    (ramZeroExtend (wordMux w (bitCmp w pn.2 pn.1).val (rippleSub w pn.1 pn.2 false).val.1 (zeroWord w)).val)).val
  have h5 := RAMComp.iter_totalOps_le w_m (zeroWord w_m)
    (fun j acc => ramPilotMagStep w_m w_v w_t (natToWord w_v V_J) tgtW (w_m - 1 - j.val) acc)
    (16 * w_m ^ 2 + 16 * w_p ^ 2 + 8 * w_c + 9 * w_m) fun j acc => by
      unfold ramPilotMagStep
      simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramRippleAdd_totalOps, ramShiftAddMul_totalOps,
        ramBitCmp_totalOps, ramWordMux_totalOps, ramRippleAdd_val, ramShiftAddMul_val, ramBitCmp_val]
      set cand := (rippleAdd w_m acc (natToWord w_m (2 ^ (w_m - 1 - j.val))) false).val.1
      have ha := rippleAdd_steps_le w_m acc (natToWord w_m (2 ^ (w_m - 1 - j.val))) false
      have hb := shiftAddMul_steps_le w_m cand cand
      have hc := shiftAddMul_steps_le w_p (ramZeroExtend (natToWord w_v V_J)) (ramZeroExtend (shiftAddMul w_m cand cand).val)
      have hd := bitCmp_steps_le w_c (ramZeroExtend (shiftAddMul w_p (ramZeroExtend (natToWord w_v V_J))
        (ramZeroExtend (shiftAddMul w_m cand cand).val)).val) (ramZeroExtend tgtW)
      have he : (wordMux w_m (bitCmp w_c (ramZeroExtend (shiftAddMul w_p (ramZeroExtend (natToWord w_v V_J))
        (ramZeroExtend (shiftAddMul w_m cand cand).val)).val) (ramZeroExtend tgtW)).val cand acc).steps = w_m :=
        wordMux_steps _ _ _ _
      dsimp only [w_p, w_c, w_v, w_t, w_s] at ha hb hc hd he ⊢
      omega
  dsimp only [w_p, w_c, w_v, w_t, w_s] at h4 h5 ⊢
  omega

/-! ### 2E. Complete CountSketch Decoder & Voting Majority Exactness Proofs (Item 04) -/

/-- Exactness of `ramSlotSignBit` against `slotSignOut` (BOTH Y-bins `b i < 3k` AND counter bins
    `b i ≥ 3k`, applying `g i`, bin readout `o (b i)`, and extra coin `ξ i`). -/
theorem ramSlotSignBit_eq_slotSignOut {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) :
    slotSignOut s i = if (ramSlotSignBit s i).val then -1 else 1 := by
  unfold ramSlotSignBit slotSignOut
  simp only [RAMComp.bind_val, RAMComp.ramReadFin, ramBitLt_val, ramBXor_val, ramBMux_val,
    bitLt_val]
  set wBin := Nat.clog 2 (max 2 (4 * k + 1))
  have hlt1 : (s.1 i).val < 2 ^ wBin := by
    have h1 : (s.1 i).val < 4 * k := (s.1 i).isLt
    have h2 : 4 * k + 1 ≤ max 2 (4 * k + 1) := le_max_right _ _
    have h3 : max 2 (4 * k + 1) ≤ 2 ^ wBin := Nat.le_pow_clog (by norm_num) _
    omega
  have hlt2 : 3 * k < 2 ^ wBin := by
    have h2 : 4 * k + 1 ≤ max 2 (4 * k + 1) := le_max_right _ _
    have h3 : max 2 (4 * k + 1) ≤ 2 ^ wBin := Nat.le_pow_clog (by norm_num) _
    omega
  rw [wordToNat_natToWord_of_lt hlt1, wordToNat_natToWord_of_lt hlt2]
  rw [qubitSign_eq_of_qubitToBool (s.2.1 i), qubitSign_eq_of_qubitToBool (s.2.2.1 (s.1 i)),
    qubitSign_eq_of_qubitToBool (s.2.2.2 i)]
  by_cases hb : (s.1 i).val < 3 * k
  · simp only [hb, decide_true, ↓reduceIte]
    cases qubitToBool (s.2.1 i) <;> cases qubitToBool (s.2.2.1 (s.1 i)) <;>
      cases qubitToBool (s.2.2.2 i) <;> norm_num
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]

lemma ramSlotSignBit_totalOps_le {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) :
    let addrM := Nat.clog 2 (max 2 M)
    let wBin := Nat.clog 2 (max 2 (4 * k + 1))
    (ramSlotSignBit s i).cost.totalOps ≤
      max 1 (addrM + wBin) + 2 * max 1 (addrM + 1) + max 1 (wBin + 1) + 8 * wBin + 3 := by
  intro addrM wBin
  unfold ramSlotSignBit
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps,
    ramBitLt_totalOps, ramBXor_totalOps, ramBMux_totalOps]
  have hlt := bitLt_steps_le wBin (natToWord wBin (s.1 i).val) (natToWord wBin (3 * k))
  dsimp only [addrM, wBin] at hlt ⊢
  omega

lemma ramCountSketchTally_val {M k : ℕ} (V_ν L w : ℕ) (hVL : V_ν * L < 2 ^ w)
    (reads : Fin V_ν → Fin L → SlotOutcome M k) (q : Fin M) :
    let pn := (ramCountSketchTally V_ν L w reads q).val
    ((wordToNat pn.1 : ℝ) - (wordToNat pn.2 : ℝ)) =
      ∑ s' : Fin V_ν, ∑ t : Fin L, slotSignOut (reads s' t) q := by
  intro pn
  have hinner : ∀ (s : Fin V_ν) (init : BitWord w × BitWord w) (hinit : wordToNat init.1 + L < 2 ^ w ∧ wordToNat init.2 + L < 2 ^ w)
      (l : ℕ) (hl : l ≤ L),
      let r := (RAMComp.iter l init fun t acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 1 (reads s) ⟨t.val, by omega⟩).bind fun slotOut =>
          (ramSlotSignBit slotOut q).bind fun neg =>
            (RAMComp.ramBNot neg).bind fun pos =>
              (RAMComp.ramRippleInc w acc.1 pos).bind fun rPos =>
                (RAMComp.ramRippleInc w acc.2 neg).bind fun rNeg =>
                  RAMComp.pure (rPos.1, rNeg.1)).val
      wordToNat r.1 ≤ wordToNat init.1 + l ∧
      wordToNat r.2 ≤ wordToNat init.2 + l ∧
      ((wordToNat r.1 : ℝ) - (wordToNat r.2 : ℝ)) =
        ((wordToNat init.1 : ℝ) - (wordToNat init.2 : ℝ)) +
          ∑ t : Fin l, slotSignOut (reads s ⟨t.val, by omega⟩) q := by
    intro s init hinit l
    induction l with
    | zero => intro _; simp [RAMComp.iter]
    | succ l ih =>
        intro hl
        obtain ⟨ih1, ih2, ihsum⟩ := ih (Nat.le_of_succ_le hl)
        dsimp only
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, RAMComp.pure_val, ramReadFin_val, ramBNot_val,
          ramRippleInc_val, Fin.val_last, Fin.val_castSucc]
        set acc := (RAMComp.iter l init fun t a =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 1 (reads s) ⟨t.val, by omega⟩).bind fun slotOut =>
            (ramSlotSignBit slotOut q).bind fun neg =>
              (RAMComp.ramBNot neg).bind fun pos =>
                (RAMComp.ramRippleInc w a.1 pos).bind fun rPos =>
                  (RAMComp.ramRippleInc w a.2 neg).bind fun rNeg =>
                    RAMComp.pure (rPos.1, rNeg.1)).val
        have hinc1 := rippleInc_spec w acc.1 (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val)
        have hinc2 := rippleInc_spec w acc.2 (ramSlotSignBit (reads s ⟨l, hl⟩) q).val
        have hc1 : (rippleInc w acc.1 (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val)).val.2 = false := by
          cases hb : (rippleInc w acc.1 (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val)).val.2
          · rfl
          · rw [hb] at hinc1; simp only [Bool.toNat_true, mul_one] at hinc1
            have : (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val).toNat ≤ 1 := by
              cases (ramSlotSignBit (reads s ⟨l, hl⟩) q).val <;> decide
            omega
        have hc2 : (rippleInc w acc.2 (ramSlotSignBit (reads s ⟨l, hl⟩) q).val).val.2 = false := by
          cases hb : (rippleInc w acc.2 (ramSlotSignBit (reads s ⟨l, hl⟩) q).val).val.2
          · rfl
          · rw [hb] at hinc2; simp only [Bool.toNat_true, mul_one] at hinc2
            have : (ramSlotSignBit (reads s ⟨l, hl⟩) q).val.toNat ≤ 1 := by
              cases (ramSlotSignBit (reads s ⟨l, hl⟩) q).val <;> decide
            omega
        rw [hc1] at hinc1; rw [hc2] at hinc2
        simp only [Bool.toNat_false, mul_zero, add_zero] at hinc1 hinc2
        have hbn1 : (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val).toNat ≤ 1 := by
          cases (ramSlotSignBit (reads s ⟨l, hl⟩) q).val <;> decide
        have hbn2 : (ramSlotSignBit (reads s ⟨l, hl⟩) q).val.toNat ≤ 1 := by
          cases (ramSlotSignBit (reads s ⟨l, hl⟩) q).val <;> decide
        refine ⟨by omega, by omega, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1R : (wordToNat (rippleInc w acc.1 (!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val)).val.1 : ℝ) =
            (wordToNat acc.1 : ℝ) + ((!(ramSlotSignBit (reads s ⟨l, hl⟩) q).val).toNat : ℝ) := by
          exact_mod_cast hinc1
        have h2R : (wordToNat (rippleInc w acc.2 (ramSlotSignBit (reads s ⟨l, hl⟩) q).val).val.1 : ℝ) =
            (wordToNat acc.2 : ℝ) + ((ramSlotSignBit (reads s ⟨l, hl⟩) q).val.toNat : ℝ) := by
          exact_mod_cast hinc2
        rw [h1R, h2R, ramSlotSignBit_eq_slotSignOut (reads s ⟨l, hl⟩) q]
        cases (ramSlotSignBit (reads s ⟨l, hl⟩) q).val <;>
          simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
            Nat.cast_one, Nat.cast_zero, ↓reduceIte, Bool.false_eq_true] <;>
          linarith only [ihsum]
  have houter : ∀ (m : ℕ) (hm : m ≤ V_ν),
      let r := (RAMComp.iter m (zeroWord w, zeroWord w) fun s accShot =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 V_ν)) 1 reads ⟨s.val, by omega⟩).bind fun traj =>
          RAMComp.iter L accShot fun t accSlot =>
            (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 1 traj t).bind fun slotOut =>
              (ramSlotSignBit slotOut q).bind fun neg =>
                (RAMComp.ramBNot neg).bind fun pos =>
                  (RAMComp.ramRippleInc w accSlot.1 pos).bind fun rPos =>
                    (RAMComp.ramRippleInc w accSlot.2 neg).bind fun rNeg =>
                      RAMComp.pure (rPos.1, rNeg.1)).val
      wordToNat r.1 ≤ m * L ∧
      wordToNat r.2 ≤ m * L ∧
      ((wordToNat r.1 : ℝ) - (wordToNat r.2 : ℝ)) =
        ∑ s : Fin m, ∑ t : Fin L, slotSignOut (reads ⟨s.val, by omega⟩ t) q := by
    intro m
    induction m with
    | zero => intro _; simp [RAMComp.iter, wordToNat_zeroWord]
    | succ m ih =>
        intro hm
        obtain ⟨ih1, ih2, ihsum⟩ := ih (Nat.le_of_succ_le hm)
        dsimp only
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, ramReadFin_val, Fin.val_last, Fin.val_castSucc]
        set accS := (RAMComp.iter m (zeroWord w, zeroWord w) fun s accShot =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 V_ν)) 1 reads ⟨s.val, by omega⟩).bind fun traj =>
            RAMComp.iter L accShot fun t accSlot =>
              (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 1 traj t).bind fun slotOut =>
                (ramSlotSignBit slotOut q).bind fun neg =>
                  (RAMComp.ramBNot neg).bind fun pos =>
                    (RAMComp.ramRippleInc w accSlot.1 pos).bind fun rPos =>
                      (RAMComp.ramRippleInc w accSlot.2 neg).bind fun rNeg =>
                        RAMComp.pure (rPos.1, rNeg.1)).val
        have hlt : wordToNat accS.1 + L < 2 ^ w ∧ wordToNat accS.2 + L < 2 ^ w := by
          have hmul : (m + 1) * L ≤ V_ν * L := Nat.mul_le_mul_right L hm
          have hadd : m * L + L = (m + 1) * L := by ring
          omega
        obtain ⟨hr1, hr2, hrsum⟩ := hinner ⟨m, hm⟩ accS hlt L le_rfl
        have hadd : m * L + L = (m + 1) * L := by ring
        refine ⟨hr1.trans (by omega), hr2.trans (by omega), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last] at hrsum ⊢
        have hsum_eq : (∑ t : Fin L, slotSignOut (reads ⟨m, hm⟩ ⟨t.val, t.isLt⟩) q) =
            ∑ t : Fin L, slotSignOut (reads ⟨m, hm⟩ t) q := by rfl
        linarith only [hrsum, ihsum, hsum_eq]
  exact (houter V_ν le_rfl).2.2

/-- **Exact CountSketch Multi-Shot Sign-Vote Theorem (`ramCountSketchVoteDecision_eq_decide`, Item 04):**
    For EVERY `L ≥ 1`, `V_ν * L < 2 ^ w_y`, and exact Bell-comparison numerator `zNew = (zPos - zNeg) / D_z`
    (`D_z > 0`), `ramCountSketchVoteDecision` computes `decide (0 ≤ zNew * ∑ s', hashedYOut L (reads s') q)`
    **EXACTLY** (handling Y-bins, counter bins, `zNew > 0`, `zNew < 0`, `zNew = 0`, and ties `rawSum = 0`!). -/
theorem ramCountSketchVoteDecision_eq_decide {M k : ℕ} (V_ν L w_z w_y : ℕ)
    (hL : 1 ≤ L) (hVL : V_ν * L < 2 ^ w_y)
    (zPN : BitWord w_z × BitWord w_z) {D_z : ℝ} (hDz : 0 < D_z)
    (reads : Fin V_ν → Fin L → SlotOutcome M k) (q : Fin M) :
    let zNew : ℝ := ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z
    let rawSum : ℝ := ∑ s' : Fin V_ν, hashedYOut L (reads s') q
    (ramCountSketchVoteDecision V_ν L w_z w_y zPN reads q).val =
      decide (0 ≤ zNew * rawSum) := by
  intro zNew rawSum
  have hsqrt_pos : 0 < (Real.sqrt (L : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hL))
  have hraw : rawSum = (Real.sqrt (L : ℝ))⁻¹ *
      ((wordToNat (ramCountSketchTally V_ν L w_y reads q).val.1 : ℝ) -
       (wordToNat (ramCountSketchTally V_ν L w_y reads q).val.2 : ℝ)) := by
    dsimp only [rawSum, hashedYOut]
    rw [← Finset.mul_sum, ramCountSketchTally_val V_ν L w_y hVL reads q]
  set yPN := (ramCountSketchTally V_ν L w_y reads q).val
  unfold ramCountSketchVoteDecision
  simp only [RAMComp.bind_val, ramWordEq_val, ramBitLt_val, ramBitCmp_val,
    ramBMux_val, ramBOr_val, wordEq_val, bitLt_val, bitCmp_val]
  have hweq : (zPN.1 = zPN.2) ↔ wordToNat zPN.1 = wordToNat zPN.2 :=
    ⟨fun h => congrArg wordToNat h, wordToNat_inj⟩
  rw [hraw]
  dsimp only [zNew]
  by_cases hzeq : wordToNat zPN.1 = wordToNat zPN.2
  · have h1 : zPN.1 = zPN.2 := hweq.mpr hzeq
    simp [h1]
  · have h1 : zPN.1 ≠ zPN.2 := fun h => hzeq (hweq.mp h)
    simp only [h1, decide_false, Bool.false_or]
    by_cases hzpos : wordToNat zPN.2 < wordToNat zPN.1
    · simp only [hzpos, decide_true, ↓reduceIte]
      have hzR : 0 < ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z :=
        div_pos (sub_pos.mpr (Nat.cast_lt.mpr hzpos)) hDz
      have hiff : 0 ≤ (((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z) *
            ((Real.sqrt (L : ℝ))⁻¹ * ((wordToNat yPN.1 : ℝ) - (wordToNat yPN.2 : ℝ))) ↔
          wordToNat yPN.2 ≤ wordToNat yPN.1 := by
        rw [← mul_assoc, mul_nonneg_iff_of_pos_left (mul_pos hzR hsqrt_pos), sub_nonneg]
        exact_mod_cast Iff.rfl
      change decide (wordToNat yPN.2 ≤ wordToNat yPN.1) = _
      simp [hiff]
    · have hzneg : wordToNat zPN.1 < wordToNat zPN.2 := by omega
      simp only [hzpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hzR : ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr hzneg)) hDz
      have hiff : 0 ≤ (((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z) *
            ((Real.sqrt (L : ℝ))⁻¹ * ((wordToNat yPN.1 : ℝ) - (wordToNat yPN.2 : ℝ))) ↔
          wordToNat yPN.1 ≤ wordToNat yPN.2 := by
        rw [← mul_assoc]
        have hfac : (((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / D_z) * (Real.sqrt (L : ℝ))⁻¹ < 0 :=
          mul_neg_of_neg_of_pos hzR hsqrt_pos
        constructor
        · intro hnn
          have : (wordToNat yPN.1 : ℝ) - (wordToNat yPN.2 : ℝ) ≤ 0 := by nlinarith
          exact_mod_cast (by linarith : (wordToNat yPN.1 : ℝ) ≤ (wordToNat yPN.2 : ℝ))
        · intro hle
          have : (wordToNat yPN.1 : ℝ) - (wordToNat yPN.2 : ℝ) ≤ 0 := by
            have : (wordToNat yPN.1 : ℝ) ≤ (wordToNat yPN.2 : ℝ) := by exact_mod_cast hle
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos hfac.le this
      change decide (wordToNat yPN.1 ≤ wordToNat yPN.2) = _
      simp [hiff]

lemma ramCountSketchVoteDecision_totalOps_le {M k : ℕ} (V_ν L w_z w_y : ℕ)
    (zPN : BitWord w_z × BitWord w_z)
    (reads : Fin V_ν → Fin L → SlotOutcome M k) (q : Fin M) :
    let addrV := Nat.clog 2 (max 2 V_ν)
    let addrL := Nat.clog 2 (max 2 L)
    let addrM := Nat.clog 2 (max 2 M)
    let wBin := Nat.clog 2 (max 2 (4 * k + 1))
    let slotCost := max 1 (addrM + wBin) + 2 * max 1 (addrM + 1) + max 1 (wBin + 1) + 8 * wBin + 3
    (ramCountSketchVoteDecision V_ν L w_z w_y zPN reads q).cost.totalOps ≤
      V_ν * (max 1 (addrV + 1) + L * (max 1 (addrL + 1) + slotCost + 4 * w_y + 1)) +
      11 * w_z + 16 * w_y + 2 := by
  intro addrV addrL addrM wBin slotCost
  unfold ramCountSketchVoteDecision
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramWordEq_totalOps, ramBitLt_totalOps,
    ramBitCmp_totalOps, ramBMux_totalOps, ramBOr_totalOps]
  have htally : (ramCountSketchTally V_ν L w_y reads q).cost.totalOps ≤
      V_ν * (max 1 (addrV + 1) + L * (max 1 (addrL + 1) + slotCost + 4 * w_y + 1)) := by
    unfold ramCountSketchTally
    refine RAMComp.iter_totalOps_le V_ν _ _ _ fun s accShot => ?_
    rw [RAMComp.bind_cost, RAMCost.add_totalOps]
    simp only [RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
    refine Nat.add_le_add le_rfl ?_
    refine RAMComp.iter_totalOps_le L accShot _ _ fun t accSlot => ?_
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
      add_zero, RAMCost.oneRead_totalOps, ramBNot_totalOps, ramRippleInc_totalOps,
      rippleInc_steps]
    have hsl := ramSlotSignBit_totalOps_le (reads s t) q
    dsimp only [slotCost, addrM, wBin] at hsl ⊢
    omega
  have h1 := wordEq_steps_le w_z zPN.1 zPN.2
  have h2 := bitLt_steps_le w_z zPN.2 zPN.1
  have h3 := bitCmp_steps_le w_y (ramCountSketchTally V_ν L w_y reads q).val.2 (ramCountSketchTally V_ν L w_y reads q).val.1
  have h4 := bitCmp_steps_le w_y (ramCountSketchTally V_ν L w_y reads q).val.1 (ramCountSketchTally V_ν L w_y reads q).val.2
  omega

/-- Exactness of `ramVotingTallyAndMajority` against the majority-vote rule in
    `compiledPauliRunCosted` and `compiledPairRunCosted`. -/
theorem ramVotingTallyAndMajority_val (L T w : ℕ) (hT : T < 2 ^ w)
    (roundVotes : Fin T → Fin L → Option Bool) (l : Fin L) :
    (ramVotingTallyAndMajority L T w roundVotes).val l =
      decide ((Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card ≤
              (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card) := by
  have haux : ∀ (m : ℕ) (hm : m ≤ T),
      let r := (RAMComp.iter m (zeroWord w, zeroWord w) fun t acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) 1 roundVotes ⟨t.val, by omega⟩).bind fun row =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 2 row l).bind fun v =>
            (RAMComp.ramRippleInc w acc.1 (v == some true)).bind fun rPos =>
              (RAMComp.ramRippleInc w acc.2 (v == some false)).bind fun rNeg =>
                RAMComp.pure (rPos.1, rNeg.1)).val
      wordToNat r.1 = (Finset.univ.filter fun t : Fin m => roundVotes ⟨t.val, by omega⟩ l = some true).card ∧
      wordToNat r.2 = (Finset.univ.filter fun t : Fin m => roundVotes ⟨t.val, by omega⟩ l = some false).card := by
    intro m
    induction m with
    | zero => intro _; simp [RAMComp.iter, wordToNat_zeroWord]
    | succ m ih =>
        intro hm
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
        dsimp only
        rw [RAMComp.iter]
        simp only [RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramReadFin, ramRippleInc_val, Fin.val_last]
        set acc := (RAMComp.iter m (zeroWord w, zeroWord w) fun t a =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) 1 roundVotes ⟨t.val, by omega⟩).bind fun row =>
            (RAMComp.ramReadFin (Nat.clog 2 (max 2 L)) 2 row l).bind fun v =>
              (RAMComp.ramRippleInc w a.1 (v == some true)).bind fun rPos =>
                (RAMComp.ramRippleInc w a.2 (v == some false)).bind fun rNeg =>
                  RAMComp.pure (rPos.1, rNeg.1)).val
        have hinc1 := rippleInc_spec w acc.1 (roundVotes ⟨m, hm⟩ l == some true)
        have hinc2 := rippleInc_spec w acc.2 (roundVotes ⟨m, hm⟩ l == some false)
        have hc1_le : (Finset.univ.filter fun t : Fin m => roundVotes ⟨t.val, by omega⟩ l = some true).card ≤ m :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hc2_le : (Finset.univ.filter fun t : Fin m => roundVotes ⟨t.val, by omega⟩ l = some false).card ≤ m :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hco1 : (rippleInc w acc.1 (roundVotes ⟨m, hm⟩ l == some true)).val.2 = false := by
          cases hb : (rippleInc w acc.1 (roundVotes ⟨m, hm⟩ l == some true)).val.2
          · rfl
          · rw [hb] at hinc1; simp only [Bool.toNat_true, mul_one] at hinc1
            have : (roundVotes ⟨m, hm⟩ l == some true).toNat ≤ 1 := by
              cases (roundVotes ⟨m, hm⟩ l == some true) <;> decide
            omega
        have hco2 : (rippleInc w acc.2 (roundVotes ⟨m, hm⟩ l == some false)).val.2 = false := by
          cases hb : (rippleInc w acc.2 (roundVotes ⟨m, hm⟩ l == some false)).val.2
          · rfl
          · rw [hb] at hinc2; simp only [Bool.toNat_true, mul_one] at hinc2
            have : (roundVotes ⟨m, hm⟩ l == some false).toNat ≤ 1 := by
              cases (roundVotes ⟨m, hm⟩ l == some false) <;> decide
            omega
        rw [hco1] at hinc1; rw [hco2] at hinc2
        simp only [Bool.toNat_false, mul_zero, add_zero] at hinc1 hinc2
        have hsplit : ∀ (b : Bool),
            (Finset.univ.filter fun t : Fin (m + 1) => roundVotes ⟨t.val, by omega⟩ l = some b).card =
            (Finset.univ.filter fun t : Fin m => roundVotes ⟨t.val, by omega⟩ l = some b).card +
              (if roundVotes ⟨m, hm⟩ l = some b then 1 else 0) := fun b => by
          simpa only [Fin.val_castSucc, Fin.val_last] using
            fin_card_filter_succ (fun t : Fin (m + 1) => roundVotes ⟨t.val, by omega⟩ l = some b)
        constructor
        · rw [hsplit true]; change wordToNat (rippleInc w acc.1 _).val.1 = _
          rw [hinc1, ih1]; cases roundVotes ⟨m, hm⟩ l with
          | none => simp
          | some b => cases b <;> simp
        · rw [hsplit false]; change wordToNat (rippleInc w acc.2 _).val.1 = _
          rw [hinc2, ih2]; cases roundVotes ⟨m, hm⟩ l with
          | none => simp
          | some b => cases b <;> simp
  unfold ramVotingTallyAndMajority
  simp only [RAMComp.buildArray_val, RAMComp.bind_val, ramBitCmp_val, bitCmp_val]
  obtain ⟨hp, hn⟩ := haux T le_rfl
  change decide (wordToNat _ ≤ wordToNat _) = _
  rw [show wordToNat _ = _ from hn, show wordToNat _ = _ from hp]

lemma ramVotingTallyAndMajority_totalOps_le (L T w : ℕ) (roundVotes : Fin T → Fin L → Option Bool) :
    let addrL := Nat.clog 2 (max 2 L)
    let addrT := Nat.clog 2 (max 2 T)
    (ramVotingTallyAndMajority L T w roundVotes).cost.totalOps ≤
      L * (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w) + 8 * w + max 1 (addrL + 1)) := by
  intro addrL addrT
  unfold ramVotingTallyAndMajority
  refine RAMComp.buildArray_totalOps_le L addrL 1 _
    (T * (max 1 (addrT + 1) + max 1 (addrL + 2) + 4 * w) + 8 * w) fun l => ?_
  rw [RAMComp.bind_cost, RAMCost.add_totalOps]
  refine Nat.add_le_add ?_ ?_
  · refine RAMComp.iter_totalOps_le T _ _ _ fun t acc => ?_
    simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
      add_zero, RAMComp.ramReadFin, RAMCost.oneRead_totalOps, ramRippleInc_totalOps, rippleInc_steps]
    omega
  · rw [ramBitCmp_totalOps]
    exact bitCmp_steps_le w _ _

/-! ### 2F. Concrete Unit Tests: CountSketch Bin Types, Ties, & Positive/Zero Pilot Thresholds -/

/-- **Item 04 Concrete Unit Tests:**
    1. Y-bin (`b 0 = 1 < 3 * 1 = 3`): `g 0 = 1 (-1)`, `o 1 = 0 (+1)`, `ξ 0 = 1 (-1)` →
       `slotSignOut = (-1) * (+1) * (-1) = +1`, `ramSlotSignBit = false`.
    2. Counter bin (`b 0 = 3 ≥ 3 * 1 = 3`): `g 0 = 1 (-1)`, `o 3 = 1 (-1)`, `ξ 0 = 0 (+1)` →
       counter bin ignores `g` and `o`, returning `ξ 0 = +1`, `ramSlotSignBit = false`!
    3. Tie rule `rawSum = 0` (1 Y-bin `+1`, 1 counter-bin `-1` across `L = 2` slots):
       `ramCountSketchVoteDecision = true` for `zNew > 0`, `zNew < 0`, AND `zNew = 0`!
    4. Flipped negative `zNew < 0` with negative `rawSum = -2 / √2 < 0`:
       `zNew * rawSum > 0` → `ramCountSketchVoteDecision = true`!
    5. Positive pilot threshold (`p_pilot = 1/4 ≥ 2 * (1/8)^2 = 1/32` → active = `true`, magFloor = `8`),
       exact boundary tie (`p_pilot = 1/32 = 2 * (1/8)^2` → active = `true`, magFloor = `2`),
       and zero pilot (`p_pilot = 0 < 1/32` → active = `false`, magFloor = `0`)! -/
theorem test_countSketch_bins_ties_and_pilot_thresholds :
    -- (1) Y-bin (`b = 1 < 3`)
    (let sY : SlotOutcome 1 1 := (fun _ => ⟨1, by decide⟩, fun _ => 1, fun _ => 0, fun _ => 1)
     (ramSlotSignBit sY 0).val = false ∧ slotSignOut sY 0 = 1) ∧
    -- (2) Counter bin (`b = 3 ≥ 3`, ignoring `g = 1` and `o 3 = 1`!)
    (let sC : SlotOutcome 1 1 := (fun _ => ⟨3, by decide⟩, fun _ => 1, fun _ => 1, fun _ => 0)
     (ramSlotSignBit sC 0).val = false ∧ slotSignOut sC 0 = 1) ∧
    -- (3) Exact tie `rawSum = 0` under `zNew > 0`, `zNew < 0`, and `zNew = 0`
    (let sPlus : SlotOutcome 1 1 := (fun _ => ⟨0, by decide⟩, fun _ => 0, fun _ => 0, fun _ => 0)
     let sMinus : SlotOutcome 1 1 := (fun _ => ⟨3, by decide⟩, fun _ => 0, fun _ => 0, fun _ => 1)
     let readsTie : Fin 1 → Fin 2 → SlotOutcome 1 1 := fun _ t => if t = 0 then sPlus else sMinus
     (ramCountSketchVoteDecision 1 2 4 4 (natToWord 4 3, natToWord 4 1) readsTie 0).val = true ∧
     (ramCountSketchVoteDecision 1 2 4 4 (natToWord 4 1, natToWord 4 3) readsTie 0).val = true ∧
     (ramCountSketchVoteDecision 1 2 4 4 (natToWord 4 2, natToWord 4 2) readsTie 0).val = true) ∧
    -- (4) Negative `zNew < 0` with negative `rawSum < 0` → product positive (`true`) vs positive `zNew > 0` (`false`)
    (let sMinus : SlotOutcome 1 1 := (fun _ => ⟨3, by decide⟩, fun _ => 0, fun _ => 0, fun _ => 1)
     let readsNeg : Fin 1 → Fin 2 → SlotOutcome 1 1 := fun _ _ => sMinus
     (ramCountSketchVoteDecision 1 2 4 4 (natToWord 4 1, natToWord 4 3) readsNeg 0).val = true ∧
     (ramCountSketchVoteDecision 1 2 4 4 (natToWord 4 3, natToWord 4 1) readsNeg 0).val = false) ∧
    -- (5) Pilot threshold: positive (`S=8, V_J=8, a=1/8`), exact boundary (`S=1, V_J=8, a=1/8`), and zero (`S=0, V_J=8`)
    ((ramPilotActiveCheck 8 3 6 (natToWord 6 8, natToWord 6 0)).val = true ∧
     wordToNat (ramPilotMagFloor 8 3 6 5 (natToWord 6 8, natToWord 6 0)).val = 8 ∧
     (ramPilotActiveCheck 8 3 6 (natToWord 6 1, natToWord 6 0)).val = true ∧
     wordToNat (ramPilotMagFloor 8 3 6 5 (natToWord 6 1, natToWord 6 0)).val = 2 ∧
     (ramPilotActiveCheck 8 3 6 (natToWord 6 4, natToWord 6 4)).val = false ∧
     wordToNat (ramPilotMagFloor 8 3 6 5 (natToWord 6 4, natToWord 6 4)).val = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have h1 : (ramSlotSignBit (M := 1) (k := 1) (fun _ => ⟨1, by decide⟩, fun _ => 1, fun _ => 0, fun _ => 1) 0).val = false := by
      decide
    refine ⟨h1, ?_⟩
    rw [ramSlotSignBit_eq_slotSignOut, h1]; rfl
  · dsimp only
    have h1 : (ramSlotSignBit (M := 1) (k := 1) (fun _ => ⟨3, by decide⟩, fun _ => 1, fun _ => 1, fun _ => 0) 0).val = false := by
      decide
    refine ⟨h1, ?_⟩
    rw [ramSlotSignBit_eq_slotSignOut, h1]; rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · have hw8 : wordToNat (natToWord 6 8) = 8 := wordToNat_natToWord_of_lt (by norm_num)
    have hw4 : wordToNat (natToWord 6 4) = 4 := wordToNat_natToWord_of_lt (by norm_num)
    have hw1 : wordToNat (natToWord 6 1) = 1 := wordToNat_natToWord_of_lt (by norm_num)
    have hw0 : wordToNat (natToWord 6 0) = 0 := wordToNat_natToWord_of_lt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ramPilotActiveCheck_eval 8 3 6 (by norm_num), hw8, hw0]; decide
    · obtain ⟨hlo, hhi⟩ := ramPilotMagFloor_eval 8 3 6 5 (by norm_num) (by norm_num) (natToWord 6 8, natToWord 6 0) (by rw [hw8])
      rw [hw8, hw0] at hlo hhi; norm_num at hlo hhi; nlinarith
    · rw [ramPilotActiveCheck_eval 8 3 6 (by norm_num), hw1, hw0]; decide
    · obtain ⟨hlo, hhi⟩ := ramPilotMagFloor_eval 8 3 6 5 (by norm_num) (by norm_num) (natToWord 6 1, natToWord 6 0) (by rw [hw1]; omega)
      rw [hw1, hw0] at hlo hhi; norm_num at hlo hhi; nlinarith
    · rw [ramPilotActiveCheck_eval 8 3 6 (by norm_num), hw4]; decide
    · obtain ⟨hlo, _⟩ := ramPilotMagFloor_eval 8 3 6 5 (by norm_num) (by norm_num) (natToWord 6 4, natToWord 6 4) (by rw [hw4]; omega)
      rw [hw4] at hlo; norm_num at hlo; nlinarith

/-! ### 2G. Exact Clifford+T Direct Pauli & 2-Copy Bell Measurement Equivalences (Item 04) -/

private lemma povm_eq_of_mats {α d : Type} [Fintype α] [Fintype d] [DecidableEq d]
    {Λ₁ Λ₂ : POVM α d} (h : ∀ a, (Λ₁.mats a).mat = (Λ₂.mats a).mat) : Λ₁ = Λ₂ := by
  cases Λ₁; cases Λ₂; congr; funext a; exact Subtype.ext (h a)

/-- Single-qubit basis-change unitary matrix matching `pauli1BasisWord`:
    `I, Z ↦ 1`, `X ↦ H`, `Y ↦ H * T† * T†`. -/
def pauli1BasisMat : Pauli1 → Matrix Qubit Qubit ℂ
  | .I => 1
  | .Z => 1
  | .X => hadamard1Mat
  | .Y => hadamard1Mat * tDagGate1Mat * tDagGate1Mat

private lemma tDagGate1Mat_sq :
    tDagGate1Mat * tDagGate1Mat = Matrix.diagonal ![1, -Complex.I] := by
  have hexp : Complex.exp (-(Complex.I * Real.pi) / 4) * Complex.exp (-(Complex.I * Real.pi) / 4) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * (Real.pi : ℂ)) / 4 + -(Complex.I * (Real.pi : ℂ)) / 4 = -((Real.pi / 2 : ℂ) * Complex.I) := by
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, hexp]

private lemma pauli1BasisMat_conj_Z (p : Pauli1) :
    (pauli1BasisMat p)ᴴ * (if p = Pauli1.I then 1 else pauli1Mat Pauli1.Z) * pauli1BasisMat p =
      pauli1Mat p := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
  cases p
  · simp [pauli1BasisMat, pauli1Mat]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauli1BasisMat, hadamard1Mat, pauli1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination 2 * hsq2
    · linear_combination 2 * hsq2
  · have hS : pauli1BasisMat Pauli1.Y = hadamard1Mat * Matrix.diagonal ![1, -Complex.I] := by
      dsimp only [pauli1BasisMat]; rw [Matrix.mul_assoc, tDagGate1Mat_sq]
    rw [hS]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hadamard1Mat, pauli1Mat, Qubit.Y, Qubit.Z, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination -2 * Complex.I * hsq2
    · linear_combination 2 * Complex.I * hsq2
  · simp [pauli1BasisMat, pauli1Mat]

private lemma evalCliffordTWord_pauli1BasisWord {n : ℕ} (k : Fin n) (p : Pauli1) :
    evalCliffordTWord (pauli1BasisWord k p) = liftSingleQubitGate k (pauli1BasisMat p) := by
  cases p
  · simp only [pauli1BasisWord, pauli1BasisMat, evalCliffordTWord]
    ext x y; simp only [liftSingleQubitGate, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs with ho hxy
      · exact False.elim (h (funext fun j => if hj : j = k then hj ▸ hxy else ho j hj))
      · rfl
      · rfl
  · simp [pauli1BasisWord, pauli1BasisMat, evalCliffordTWord, evalCliffordTGate]
  · simp only [pauli1BasisWord, pauli1BasisMat, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
      ← liftSingleQubitGate_mul, Matrix.mul_assoc]
  · simp only [pauli1BasisWord, pauli1BasisMat, evalCliffordTWord]
    ext x y; simp only [liftSingleQubitGate, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs with ho hxy
      · exact False.elim (h (funext fun j => if hj : j = k then hj ▸ hxy else ho j hj))
      · rfl
      · rfl

private lemma evalCliffordTWord_pauliBasisChangeWordAux {n : ℕ} (P : PauliString n) :
    ∀ (m : ℕ) (hm : m ≤ n) (x y : QubitVec n),
      evalCliffordTWord (pauliBasisChangeWordAux P m hm) x y =
        (if ∀ j : Fin n, m ≤ j.val → x j = y j then
          ∏ k : Fin m, pauli1BasisMat (P ⟨k.val, by omega⟩) (x ⟨k.val, by omega⟩) (y ⟨k.val, by omega⟩)
         else 0)
  | 0, _, x, y => by
      simp only [pauliBasisChangeWordAux, evalCliffordTWord, Matrix.one_apply, Finset.univ_eq_empty,
        Finset.prod_empty]
      have hiff : x = y ↔ ∀ j : Fin n, 0 ≤ j.val → x j = y j :=
        ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Nat.zero_le _)⟩
      simp [hiff]
  | m + 1, hm, x, y => by
      rw [pauliBasisChangeWordAux, evalCliffordTWord_append, evalCliffordTWord_pauli1BasisWord,
        Matrix.mul_apply]
      let f : Qubit → QubitVec n := fun b => Function.update x ⟨m, hm⟩ b
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ hab => by simpa [f] using congrFun hab ⟨m, hm⟩)]
        simp_rw [liftSingleQubitGate]
        have h1 : ∀ b : Qubit, (∀ j : Fin n, j ≠ ⟨m, hm⟩ → x j = f b j) := fun b j hj => by simp [f, hj]
        have hprod : ∑ b : Qubit,
            (if ∀ j : Fin n, j ≠ ⟨m, hm⟩ → x j = f b j then
              pauli1BasisMat (P ⟨m, hm⟩) (x ⟨m, hm⟩) (f b ⟨m, hm⟩) else 0) *
            evalCliffordTWord (pauliBasisChangeWordAux P m (Nat.le_of_succ_le hm)) (f b) y =
            ∑ b : Qubit,
              pauli1BasisMat (P ⟨m, hm⟩) (x ⟨m, hm⟩) b *
              (if ∀ j : Fin n, m ≤ j.val → f b j = y j then
                ∏ k : Fin m, pauli1BasisMat (P ⟨k.val, by omega⟩) (f b ⟨k.val, by omega⟩) (y ⟨k.val, by omega⟩)
               else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (h1 b))),
            evalCliffordTWord_pauliBasisChangeWordAux P m (Nat.le_of_succ_le hm)]
          simp [f]
        rw [hprod]
        by_cases hall : ∀ j : Fin n, m + 1 ≤ j.val → x j = y j
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]
          rw [Finset.sum_eq_single (y ⟨m, hm⟩)]
          · have hge : ∀ j : Fin n, m ≤ j.val → f (y ⟨m, hm⟩) j = y j := fun j hj => by
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm; simp [f]
              · have hgt : m + 1 ≤ j.val := by
                  have : j.val ≠ m := fun h => hjm (Fin.ext h)
                  omega
                simp [f, hjm, hall j hgt]
            rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hge)), Fin.prod_univ_castSucc, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            have hne : (⟨k.val, by omega⟩ : Fin n) ≠ ⟨m, hm⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [f, hne]
          · intro b _ hb
            have hnot : ¬ ∀ j : Fin n, m ≤ j.val → f b j = y j := fun h =>
              hb (by simpa [f] using h ⟨m, hm⟩ le_rfl)
            simp [hnot]
          · simp
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hall hp))]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnot : ¬ ∀ j : Fin n, m ≤ j.val → f b j = y j := fun h => hall fun j hj => by
            have hne : j ≠ ⟨m, hm⟩ := fun heq => by subst heq; dsimp at hj; omega
            have := h j (by omega)
            simpa [f, hne] using this
          simp [hnot]
      · intro z _ hz
        have hnot : ¬ ∀ j : Fin n, j ≠ ⟨m, hm⟩ → x j = z j := fun ho => by
          apply hz; rw [Finset.mem_image]
          refine ⟨z ⟨m, hm⟩, Finset.mem_univ _, funext fun j => ?_⟩
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp [f]
          · simp [f, hj, (ho j hj).symm]
        simp [liftSingleQubitGate, hnot]

lemma evalCliffordTWord_pauliBasisChangeWord {n : ℕ} (P : PauliString n) (x y : QubitVec n) :
    evalCliffordTWord (pauliBasisChangeWord P) x y =
      ∏ k : Fin n, pauli1BasisMat (P k) (x k) (y k) := by
  unfold pauliBasisChangeWord
  rw [evalCliffordTWord_pauliBasisChangeWordAux P n (le_refl n)]
  have hall : ∀ j : Fin n, n ≤ j.val → x j = y j := fun j hj => False.elim (by omega)
  rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]

/-- Concrete Clifford+T Pauli measurement POVM: apply `pauliBasisChangeWord P`, measure
    `stdBasisPOVM (QubitVec n)`, and coarse-grain by `pauliSupportParityBit P`. -/
def directPauliCliffordTPOVM {n : ℕ} (P : PauliString n) : POVM Qubit (QubitVec n) where
  mats b :=
    ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => pauliSupportParityBit P x = b),
      (directUnitaryPOVM (evalCliffordTWord (pauliBasisChangeWord P))
        (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).mats x
  nonneg b :=
    Finset.sum_nonneg fun x _ => (directUnitaryPOVM _ _ _).nonneg x
  normalized := by
    rw [Fin.sum_univ_two]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : QubitVec n => pauliSupportParityBit P x = 0)
        (Finset.univ.filter fun x : QubitVec n => pauliSupportParityBit P x = 1) := by
      rw [Finset.disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
    have hunion :
        (Finset.univ.filter fun x : QubitVec n => pauliSupportParityBit P x = 0) ∪
        (Finset.univ.filter fun x : QubitVec n => pauliSupportParityBit P x = 1) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize hb : pauliSupportParityBit P x = b; fin_cases b <;> simp
    rw [← Finset.sum_union hdisj, hunion]
    exact (directUnitaryPOVM _ _ _).normalized

private lemma pauliSupportParityBit_sign {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    (if pauliSupportParityBit P x = 0 then (1 : ℂ) else -1) =
      ∏ k : Fin n, if P k = Pauli1.I then (1 : ℂ) else pauli1Mat Pauli1.Z (x k) (x k) := by
  have hterm : ∀ k : Fin n,
      (if P k = Pauli1.I then (1 : ℂ) else pauli1Mat Pauli1.Z (x k) (x k)) =
      if P k ≠ Pauli1.I ∧ x k = 1 then (-1 : ℂ) else 1 := fun k => by
    by_cases hp : P k = Pauli1.I
    · simp [hp]
    · generalize hxk : x k = b; fin_cases b <;> simp [hp, pauli1Mat, Qubit.Z]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  set c := (Finset.univ.filter fun k : Fin n => P k ≠ Pauli1.I ∧ x k = 1).card
  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
  · have heven : Even c := Nat.even_iff.mpr h0
    have hbit : pauliSupportParityBit P x = 0 := by
      simp [pauliSupportParityBit, boolToQubit, c, h0]
    rw [hbit]; simp [heven.neg_one_pow]
  · have hodd : Odd c := Nat.odd_iff.mpr h1
    have hbit : pauliSupportParityBit P x = 1 := by
      simp [pauliSupportParityBit, boolToQubit, c, h1]
    rw [hbit]; simp [hodd.neg_one_pow]

/-- **Exact Operator-Level Clifford+T Direct Pauli Measurement Identity (`directPauliCliffordTPOVM_eq_pauliPOVM`, Item 04):**
    The concrete `n`-qubit Clifford+T circuit `pauliBasisChangeWord P` (`≤ 3n` gates, `0` ancillas)
    followed by computational-basis measurement `stdBasisPOVM` and `ramPauliSupportParity`
    realizes `pauliPOVM P` with **ZERO approximation error**! -/
theorem directPauliCliffordTPOVM_eq_pauliPOVM {n : ℕ} (P : PauliString n) :
    directPauliCliffordTPOVM P = pauliPOVM P := by
  set U := evalCliffordTWord (pauliBasisChangeWord P)
  have hU := evalCliffordTWord_mem_unitary (pauliBasisChangeWord P)
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  -- Key matrix identity: `Uᴴ * Z_{supp P} * U = pauliMat P`
  have hconj_Z :
      Uᴴ * Matrix.diagonal (fun z : QubitVec n => if pauliSupportParityBit P z = 0 then (1 : ℂ) else -1) * U =
        pauliMat P := by
    ext x y
    rw [Matrix.mul_apply, pauliMat_apply]
    have hdiag : ∀ z : QubitVec n,
        (Uᴴ * Matrix.diagonal (fun w : QubitVec n => if pauliSupportParityBit P w = 0 then (1 : ℂ) else -1)) x z =
        star (U z x) * (if pauliSupportParityBit P z = 0 then (1 : ℂ) else -1) := fun z => by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp_rw [hdiag, pauliSupportParityBit_sign P]
    have hterm : ∀ z : QubitVec n,
        star (U z x) * (∏ k : Fin n, if P k = Pauli1.I then (1 : ℂ) else pauli1Mat Pauli1.Z (z k) (z k)) * U z y =
        ∏ k : Fin n, star (pauli1BasisMat (P k) (z k) (x k)) *
          (if P k = Pauli1.I then (1 : ℂ) else pauli1Mat Pauli1.Z (z k) (z k)) *
          pauli1BasisMat (P k) (z k) (y k) := fun z => by
      simp only [U, evalCliffordTWord_pauliBasisChangeWord, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (k : Fin n) (b : Qubit) =>
      star (pauli1BasisMat (P k) b (x k)) *
      (if P k = Pauli1.I then (1 : ℂ) else pauli1Mat Pauli1.Z b b) *
      pauli1BasisMat (P k) b (y k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 := congrFun₂ (pauli1BasisMat_conj_Z (P k)) (x k) (y k)
    rw [← h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply]
    have hZdiag : ∀ a : Qubit, a ≠ b →
        (if P k = Pauli1.I then (1 : Matrix Qubit Qubit ℂ) else pauli1Mat Pauli1.Z) a b = 0 := fun a hab => by
      split_ifs <;> fin_cases a <;> fin_cases b <;> simp_all [pauli1Mat, Qubit.Z]
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [hZdiag a hab, mul_zero]) (fun h => False.elim (h (Finset.mem_univ b)))]
    simp only [Matrix.conjTranspose_apply]
    split_ifs <;> simp
  -- Show `(directPauliCliffordTPOVM P).mats b = (pauliPOVM P).mats b`
  apply povm_eq_of_mats
  intro b
  ext x y
  change (∑ z ∈ Finset.univ.filter (fun z : QubitVec n => pauliSupportParityBit P z = b),
      (directUnitaryPOVM U hU (stdBasisPOVM (QubitVec n))).mats z).mat x y =
    ((pauliPOVM P).mats b).mat x y
  rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
  have hentry : ∀ z : QubitVec n,
      ((directUnitaryPOVM U hU (stdBasisPOVM (QubitVec n))).mats z).mat x y =
      star (U z x) * U z y := fun z => by
    change (Uᴴ * (MState.pure (stdBasisKet (QubitVec n) z)).m * U) x y = _
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single z]
    · rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp [Matrix.conjTranspose_apply, MState.pure_apply, stdBasisKet_apply]
      · intro a _ haz; simp [MState.pure_apply, stdBasisKet_apply, haz]
      · simp
    · intro w _ hwz
      rw [Matrix.mul_apply]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
      simp [MState.pure_apply, stdBasisKet_apply, hwz]
    · simp
  simp_rw [hentry]
  have hind : ∀ z : QubitVec n,
      (if pauliSupportParityBit P z = b then (1 : ℂ) else 0) =
      (1 / 2 : ℂ) * (1 + (if b = 0 then (1 : ℂ) else -1) *
        (if pauliSupportParityBit P z = 0 then (1 : ℂ) else -1)) := fun z => by
    generalize hpb : pauliSupportParityBit P z = p
    fin_cases b <;> fin_cases p <;> norm_num
  have hsum_all : ∑ z : QubitVec n, star (U z x) * U z y = (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y := by
    rw [← hUU, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => by rw [Matrix.conjTranspose_apply]
  have hsum_Z : ∑ z : QubitVec n, star (U z x) *
      (if pauliSupportParityBit P z = 0 then (1 : ℂ) else -1) * U z y = pauliMat P x y := by
    rw [← hconj_Z, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  calc ∑ z ∈ Finset.univ.filter (fun z : QubitVec n => pauliSupportParityBit P z = b), star (U z x) * U z y
      = ∑ z : QubitVec n, (if pauliSupportParityBit P z = b then (1 : ℂ) else 0) * (star (U z x) * U z y) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    _ = (1 / 2 : ℂ) * ((∑ z : QubitVec n, star (U z x) * U z y) +
          (if b = 0 then (1 : ℂ) else -1) *
            ∑ z : QubitVec n, star (U z x) * (if pauliSupportParityBit P z = 0 then (1 : ℂ) else -1) * U z y) := by
          simp_rw [hind]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
    _ = (1 / 2 : ℂ) * ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y +
          (if b = 0 then (1 : ℂ) else -1) * pauliMat P x y) := by rw [hsum_all, hsum_Z]
    _ = ((pauliPOVM P).mats b).mat x y := by
          fin_cases b
          · change _ = (((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)).mat) x y
            rw [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, pauliHerm_mat]
            simp [Complex.real_smul]; ring
          · change _ = (((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P)).mat) x y
            rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one, pauliHerm_mat]
            simp [Complex.real_smul]; ring

/-- **Born-Rule Pushforward Identity (`directPauliCliffordT_measure_eq_pauliPOVM`, Item 04):**
    For EVERY `n`-qubit state `ρ` and EVERY Pauli string `P`, executing `pauliBasisChangeWord P`,
    measuring in the computational basis `stdBasisPOVM`, and running `ramPauliSupportParity`
    produces the **EXACT** distribution `(pauliPOVM P).measure ρ`! -/
theorem directPauliCliffordT_measure_eq_pauliPOVM {n : ℕ} (P : PauliString n)
    (ρ : MState (QubitVec n)) :
    probMap (fun x => (ramPauliSupportParity P x).val)
      ((directUnitaryPOVM (evalCliffordTWord (pauliBasisChangeWord P))
        (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ) =
      (pauliPOVM P).measure ρ := by
  ext b
  rw [← directPauliCliffordTPOVM_eq_pauliPOVM P]
  change (∑ x ∈ Finset.univ.filter (fun x => (ramPauliSupportParity P x).val = b),
      ((directUnitaryPOVM (evalCliffordTWord (pauliBasisChangeWord P))
        (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ x : ℝ)) =
    ((directPauliCliffordTPOVM P).measure ρ b : ℝ)
  simp_rw [ramPauliSupportParity_val]
  change _ = ⟪∑ x ∈ Finset.univ.filter (fun x : QubitVec n => pauliSupportParityBit P x = b),
    (directUnitaryPOVM (evalCliffordTWord (pauliBasisChangeWord P))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).mats x, ρ.M⟫
  rw [sum_inner]
  rfl

/-! #### Exact 2-Copy Bell Measurement Circuit Proof -/

/-- Single-pair 2-qubit Bell disentangler matrix `(H ⊗ I) * CNOT` on `Qubit × Qubit`:
    maps `|Φ_{a,b}⟩ ↦ |a, b⟩`, i.e., `B₁ (a, b) (x, y) = star (bell1Vec (a, b) (x, y))`. -/
private lemma bell1Disentangle_entry (a b x y : Qubit) :
    (∑ u : Qubit, hadamard1Mat a u * (if u = x ∧ b = (if x = 1 then 1 - y else y) then (1 : ℂ) else 0)) =
      star (bell1Vec (a, b) (x, y)) := by
  have hstar : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [hadamard1Mat, bell1Vec, hstar]

private lemma evalCliffordTWord_bellMeasPairWord (n : ℕ) (k : Fin n) (z w : QubitVec (n + n)) :
    evalCliffordTWord (bellMeasPairWord n k) z w =
      if ∀ j : Fin (n + n), j ≠ Fin.castAdd n k → j ≠ Fin.natAdd n k → z j = w j then
        star (bell1Vec (z (Fin.castAdd n k), z (Fin.natAdd n k))
          (w (Fin.castAdd n k), w (Fin.natAdd n k)))
      else 0 := by
  have hck_nk : Fin.castAdd n k ≠ Fin.natAdd n k := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  simp only [bellMeasPairWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, Matrix.mul_apply]
  let f : Qubit → QubitVec (n + n) := fun u => Function.update z (Fin.castAdd n k) u
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ hab => by simpa [f] using congrFun hab (Fin.castAdd n k))]
    have hf_other : ∀ (u : Qubit) (j : Fin (n + n)), j ≠ Fin.castAdd n k → z j = f u j :=
      fun u j hj => by simp [f, hj]
    by_cases hoth : ∀ j : Fin (n + n), j ≠ Fin.castAdd n k → j ≠ Fin.natAdd n k → z j = w j
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hoth))]
      rw [← bell1Disentangle_entry (z (Fin.castAdd n k)) (z (Fin.natAdd n k))
        (w (Fin.castAdd n k)) (w (Fin.natAdd n k))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [liftSingleQubitGate, ite_eq_left_iff.mpr (fun hn => False.elim (hn (hf_other u)))]
      simp only [f, Function.update_self]
      congr 1
      unfold cnotQubitGate
      have hiff : ((∀ j : Fin (n + n), j ≠ Fin.natAdd n k → Function.update z (Fin.castAdd n k) u j = w j) ∧
          Function.update z (Fin.castAdd n k) u (Fin.natAdd n k) =
            if w (Fin.castAdd n k) = 1 then 1 - w (Fin.natAdd n k) else w (Fin.natAdd n k)) ↔
          (u = w (Fin.castAdd n k) ∧
            z (Fin.natAdd n k) = if w (Fin.castAdd n k) = 1 then 1 - w (Fin.natAdd n k) else w (Fin.natAdd n k)) := by
        rw [Function.update_of_ne hck_nk.symm]
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨by simpa using ha (Fin.castAdd n k) hck_nk, hb⟩
        · rintro ⟨hu, hb⟩
          refine ⟨fun j hjn => ?_, hb⟩
          by_cases hjc : j = Fin.castAdd n k
          · subst hjc; simpa using hu
          · simp [hjc, hoth j hjc hjn]
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hoth hp))]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnot : ¬ (∀ j : Fin (n + n), j ≠ Fin.natAdd n k → f u j = w j) := fun h =>
        hoth fun j hjc hjn => by simpa [f, hjc] using h j hjn
      unfold cnotQubitGate
      rw [ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp.1)), mul_zero]
  · intro y _ hy
    have hnot : ¬ ∀ j : Fin (n + n), j ≠ Fin.castAdd n k → z j = y j := fun ho => by
      apply hy; rw [Finset.mem_image]
      refine ⟨y (Fin.castAdd n k), Finset.mem_univ _, funext fun j => ?_⟩
      by_cases hj : j = Fin.castAdd n k
      · subst hj; simp [f]
      · simp [f, hj, (ho j hj).symm]
    simp [liftSingleQubitGate, hnot]

private lemma evalCliffordTWord_bellMeasWordAux (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (z w : QubitVec (n + n)),
      evalCliffordTWord (bellMeasWordAux n m hm) z w =
        if (∀ k : Fin n, m ≤ k.val → z (Fin.castAdd n k) = w (Fin.castAdd n k) ∧
              z (Fin.natAdd n k) = w (Fin.natAdd n k)) then
          ∏ k : Fin m,
            star (bell1Vec (z (Fin.castAdd n ⟨k.val, by omega⟩), z (Fin.natAdd n ⟨k.val, by omega⟩))
              (w (Fin.castAdd n ⟨k.val, by omega⟩), w (Fin.natAdd n ⟨k.val, by omega⟩)))
        else 0
  | 0, _, z, w => by
      simp only [bellMeasWordAux, evalCliffordTWord, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty]
      have hiff : z = w ↔ ∀ k : Fin n, 0 ≤ k.val →
          z (Fin.castAdd n k) = w (Fin.castAdd n k) ∧ z (Fin.natAdd n k) = w (Fin.natAdd n k) := by
        constructor
        · intro h k _; subst h; exact ⟨rfl, rfl⟩
        · intro h; funext i
          by_cases hi : i.val < n
          · have hi' : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hi']; exact (h ⟨i.val, hi⟩ (Nat.zero_le _)).1
          · have hi' : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
            rw [hi']; exact (h ⟨i.val - n, by omega⟩ (Nat.zero_le _)).2
      simp [hiff]
  | m + 1, hm, z, w => by
      rw [bellMeasWordAux, evalCliffordTWord_append, Matrix.mul_apply]
      let km : Fin n := ⟨m, hm⟩
      let ckm : Fin (n + n) := Fin.castAdd n km
      let nkm : Fin (n + n) := Fin.natAdd n km
      have hcn : ckm ≠ nkm := by
        intro h; have hv := congrArg Fin.val h; simp [ckm, nkm] at hv; omega
      let f : Qubit × Qubit → QubitVec (n + n) := fun ab =>
        Function.update (Function.update z ckm ab.1) nkm ab.2
      have hf_inj : Function.Injective f := fun a b hab => by
        have h1 : (f a) ckm = (f b) ckm := congrFun hab ckm
        have h2 : (f a) nkm = (f b) nkm := congrFun hab nkm
        simp only [f, Function.update_of_ne hcn, Function.update_self] at h1 h2
        exact Prod.ext h1 h2
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
        by_cases hall : ∀ k : Fin n, m + 1 ≤ k.val →
            z (Fin.castAdd n k) = w (Fin.castAdd n k) ∧ z (Fin.natAdd n k) = w (Fin.natAdd n k)
        · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]
          rw [Finset.sum_eq_single (w ckm, w nkm)]
          · rw [evalCliffordTWord_bellMeasPairWord, evalCliffordTWord_bellMeasWordAux n m (Nat.le_of_succ_le hm)]
            have h1 : ∀ j : Fin (n + n), j ≠ ckm → j ≠ nkm → z j = f (w ckm, w nkm) j :=
              fun j h1 h2 => by simp [f, h1, h2]
            have h2 : ∀ k : Fin n, m ≤ k.val →
                f (w ckm, w nkm) (Fin.castAdd n k) = w (Fin.castAdd n k) ∧
                f (w ckm, w nkm) (Fin.natAdd n k) = w (Fin.natAdd n k) := fun k hk => by
              by_cases hkm : k = km
              · subst hkm
                exact ⟨by dsimp only [f, ckm, nkm]; rw [Function.update_of_ne hcn, Function.update_self],
                       by dsimp only [f, ckm, nkm]; rw [Function.update_self]⟩
              · have hkgt : m + 1 ≤ k.val := by
                  have : k.val ≠ m := fun h => hkm (Fin.ext h)
                  omega
                have hc1 : Fin.castAdd n k ≠ ckm := fun h => hkm (Fin.ext (by simpa [ckm, km] using congrArg Fin.val h))
                have hc2 : Fin.castAdd n k ≠ nkm := fun h => by
                  have hv := congrArg Fin.val h; simp [nkm, km] at hv; omega
                have hn1 : Fin.natAdd n k ≠ ckm := fun h => by
                  have hv := congrArg Fin.val h; simp [ckm, km] at hv; omega
                have hn2 : Fin.natAdd n k ≠ nkm := fun h => hkm (Fin.ext (by
                  have hv := congrArg Fin.val h; simp [nkm, km] at hv; omega))
                exact ⟨by dsimp only [f]; rw [Function.update_of_ne hc2, Function.update_of_ne hc1]; exact (hall k hkgt).1,
                       by dsimp only [f]; rw [Function.update_of_ne hn2, Function.update_of_ne hn1]; exact (hall k hkgt).2⟩
            rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)),
              ite_eq_left_iff.mpr (fun hn => False.elim (hn h2)),
              Fin.prod_univ_castSucc, mul_comm]
            have hf_ckm : f (w ckm, w nkm) ckm = w ckm := by
              dsimp only [f]; rw [Function.update_of_ne hcn, Function.update_self]
            have hf_nkm : f (w ckm, w nkm) nkm = w nkm := by
              dsimp only [f]; rw [Function.update_self]
            rw [show f (w ckm, w nkm) (Fin.castAdd n ⟨m, hm⟩) = w ckm from hf_ckm,
              show f (w ckm, w nkm) (Fin.natAdd n ⟨m, hm⟩) = w nkm from hf_nkm]
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            have hlt : k.val < m := k.isLt
            have hc1 : Fin.castAdd n ⟨k.val, by omega⟩ ≠ ckm := fun h => by
              have hv := congrArg Fin.val h; simp [ckm, km] at hv; omega
            have hc2 : Fin.castAdd n ⟨k.val, by omega⟩ ≠ nkm := fun h => by
              have hv := congrArg Fin.val h; simp [nkm, km] at hv; omega
            have hn1 : Fin.natAdd n ⟨k.val, by omega⟩ ≠ ckm := fun h => by
              have hv := congrArg Fin.val h; simp [ckm, km] at hv; omega
            have hn2 : Fin.natAdd n ⟨k.val, by omega⟩ ≠ nkm := fun h => by
              have hv := congrArg Fin.val h; simp [nkm, km] at hv; omega
            dsimp only [f]
            rw [Function.update_of_ne hc2, Function.update_of_ne hc1,
              Function.update_of_ne hn2, Function.update_of_ne hn1]
            simp only [Fin.val_castSucc]
          · intro ab _ hab
            rw [evalCliffordTWord_bellMeasWordAux n m (Nat.le_of_succ_le hm)]
            have hnot : ¬ ∀ k : Fin n, m ≤ k.val →
                f ab (Fin.castAdd n k) = w (Fin.castAdd n k) ∧
                f ab (Fin.natAdd n k) = w (Fin.natAdd n k) := fun h => by
              have hm' := h km le_rfl
              dsimp only [f, ckm, nkm] at hm'
              rw [Function.update_of_ne hcn, Function.update_self, Function.update_self] at hm'
              exact hab (Prod.ext hm'.1 hm'.2)
            rw [ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp)), mul_zero]
          · simp
        · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hall hp))]
          refine Finset.sum_eq_zero fun ab _ => ?_
          rw [evalCliffordTWord_bellMeasWordAux n m (Nat.le_of_succ_le hm)]
          have hnot : ¬ ∀ k : Fin n, m ≤ k.val →
              f ab (Fin.castAdd n k) = w (Fin.castAdd n k) ∧
              f ab (Fin.natAdd n k) = w (Fin.natAdd n k) := fun h => hall fun k hk => by
            have hkm : k ≠ km := fun heq => by subst heq; dsimp [km] at hk; omega
            have hc1 : Fin.castAdd n k ≠ ckm := fun he => hkm (Fin.ext (by simpa [ckm, km] using congrArg Fin.val he))
            have hc2 : Fin.castAdd n k ≠ nkm := fun he => by have hv := congrArg Fin.val he; simp [nkm, km] at hv; omega
            have hn1 : Fin.natAdd n k ≠ ckm := fun he => by have hv := congrArg Fin.val he; simp [ckm, km] at hv; omega
            have hn2 : Fin.natAdd n k ≠ nkm := fun he => hkm (Fin.ext (by have hv := congrArg Fin.val he; simp [nkm, km] at hv; omega))
            have hk' := h k (by omega)
            dsimp only [f] at hk'
            rw [Function.update_of_ne hc2, Function.update_of_ne hc1,
              Function.update_of_ne hn2, Function.update_of_ne hn1] at hk'
            exact hk'
          rw [ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp)), mul_zero]
      · intro y _ hy
        rw [evalCliffordTWord_bellMeasPairWord]
        have hnot : ¬ ∀ j : Fin (n + n), j ≠ ckm → j ≠ nkm → z j = y j := fun ho => by
          apply hy; rw [Finset.mem_image]
          refine ⟨(y ckm, y nkm), Finset.mem_univ _, funext fun j => ?_⟩
          by_cases hj2 : j = nkm
          · subst hj2; simp [f]
          · by_cases hj1 : j = ckm
            · subst hj1; simp [f, hj2]
            · simp [f, hj1, hj2, (ho j hj1 hj2).symm]
        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hnot hp)), zero_mul]

lemma evalCliffordTWord_bellMeasWord (n : ℕ) (z w : QubitVec (n + n)) :
    evalCliffordTWord (bellMeasWord n) z w =
      ∏ k : Fin n, star (bell1Vec (z (Fin.castAdd n k), z (Fin.natAdd n k))
        (w (Fin.castAdd n k), w (Fin.natAdd n k))) := by
  unfold bellMeasWord
  rw [evalCliffordTWord_bellMeasWordAux n n (le_refl n)]
  have hall : ∀ k : Fin n, n ≤ k.val → z (Fin.castAdd n k) = w (Fin.castAdd n k) ∧
      z (Fin.natAdd n k) = w (Fin.natAdd n k) := fun k hk => False.elim (by omega)
  rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hall))]

/-- Concrete `2n`-qubit Clifford+T Bell measurement POVM on `QubitVec n × QubitVec n`:
    executes `bellMeasWord n` (`2 * n` Clifford gates, `2 * n` live qubits, `0` ancillas),
    measures `stdBasisPOVM (QubitVec (n + n))`, and maps outcomes via `bellOutEquiv n`. -/
def bellMeasCliffordTPOVM (n : ℕ) : POVM (Fin n → Qubit × Qubit) (QubitVec n × QubitVec n) :=
  CostedBatchProtocol.reindexPOVM (bellOutEquiv n).symm
    (pullbackPOVM_equiv (bellRegEquiv n)
      (directUnitaryPOVM (evalCliffordTWord (bellMeasWord n))
        (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (n + n)))))

/-- **Exact Operator-Level Clifford+T 2-Copy Bell Measurement Identity (`bellMeasCliffordTPOVM_eq_bellPOVM`, Item 04):**
    `bellMeasWord n` (`2 * n` gates, `2 * n` live qubits, `0` ancillas) + `stdBasisPOVM`
    equals `bellPOVM n` with **ZERO approximation error**! -/
theorem bellMeasCliffordTPOVM_eq_bellPOVM (n : ℕ) :
    bellMeasCliffordTPOVM n = bellPOVM n := by
  set U := evalCliffordTWord (bellMeasWord n)
  apply povm_eq_of_mats
  intro o
  ext pq₁ pq₂
  change ((directUnitaryPOVM U (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (n + n)))).mats
      ((bellOutEquiv n).symm o)).mat (bellRegEquiv n pq₁) (bellRegEquiv n pq₂) =
    ((bellPOVM n).mats o).mat pq₁ pq₂
  set z := (bellOutEquiv n).symm o
  have hentry :
      ((directUnitaryPOVM U (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (n + n)))).mats z).mat
        (bellRegEquiv n pq₁) (bellRegEquiv n pq₂) =
      star (U z (bellRegEquiv n pq₁)) * U z (bellRegEquiv n pq₂) := by
    change (Uᴴ * (MState.pure (stdBasisKet (QubitVec (n + n)) z)).m * U)
      (bellRegEquiv n pq₁) (bellRegEquiv n pq₂) = _
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp [Matrix.conjTranspose_apply, MState.pure_apply, stdBasisKet_apply]
      · intro a _ haz; simp [MState.pure_apply, stdBasisKet_apply, haz]
      · simp
    · intro w _ hwz
      rw [Matrix.mul_apply]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
      simp [MState.pure_apply, stdBasisKet_apply, hwz]
    · simp
  rw [hentry]
  have hz_k : ∀ k : Fin n, (z (Fin.castAdd n k), z (Fin.natAdd n k)) = o k := fun k => by
    dsimp only [z, bellOutEquiv, Equiv.coe_fn_symm_mk]; rw [Fin.append_left, Fin.append_right]
  have hpq1_k : ∀ k : Fin n, (bellRegEquiv n pq₁ (Fin.castAdd n k), bellRegEquiv n pq₁ (Fin.natAdd n k)) =
      (pq₁.1 k, pq₁.2 k) := fun k => by
    dsimp only [bellRegEquiv, Equiv.coe_fn_mk]; rw [Fin.append_left, Fin.append_right]
  have hpq2_k : ∀ k : Fin n, (bellRegEquiv n pq₂ (Fin.castAdd n k), bellRegEquiv n pq₂ (Fin.natAdd n k)) =
      (pq₂.1 k, pq₂.2 k) := fun k => by
    dsimp only [bellRegEquiv, Equiv.coe_fn_mk]; rw [Fin.append_left, Fin.append_right]
  dsimp only [U]
  rw [evalCliffordTWord_bellMeasWord, evalCliffordTWord_bellMeasWord]
  simp_rw [hz_k, hpq1_k, hpq2_k, star_prod, star_star]
  change (∏ k : Fin n, bell1Vec (o k) (pq₁.1 k, pq₁.2 k)) *
      (∏ k : Fin n, star (bell1Vec (o k) (pq₂.1 k, pq₂.2 k))) =
    (bellBasisKet n o).vec pq₁ * star ((bellBasisKet n o).vec pq₂)
  simp [bellBasisKet, star_prod]

/-- **Exact Born-Rule 2-Copy Bell Distribution Identity (`bellMeasCliffordT_measure_eq_bellPOVM`, Item 04):**
    For EVERY `ρ, σ : MState (QubitVec n)`, `bellMeasCliffordTPOVM n` produces the **EXACT**
    Born-rule distribution `(bellPOVM n).measure (ρ ⊗ᴹ σ)`! -/
theorem bellMeasCliffordT_measure_eq_bellPOVM (n : ℕ) (ρ σ : MState (QubitVec n)) :
    (bellMeasCliffordTPOVM n).measure (ρ ⊗ᴹ σ) = (bellPOVM n).measure (ρ ⊗ᴹ σ) := by
  rw [bellMeasCliffordTPOVM_eq_bellPOVM]

/-! ### 2H. Exactness & Cost Bounds for Inner-Loop Bell-Compare, E.4 Terminal Vote & Large-Branch Median -/

lemma ramQubitReadoutTally_val (V_E w_e : ℕ) (hVw : V_E < 2 ^ w_e) (reads : Fin V_E → Qubit) :
    wordToNat (ramQubitReadoutTally V_E w_e reads).val.1 =
      (Finset.univ.filter fun s : Fin V_E => reads s = 0).card ∧
    wordToNat (ramQubitReadoutTally V_E w_e reads).val.2 =
      (Finset.univ.filter fun s : Fin V_E => reads s = 1).card := by
  unfold ramQubitReadoutTally
  obtain ⟨hpos, hneg⟩ := ramUnitTallyPair_val V_E w_e _ hVw
  have h0 : (Finset.univ.filter fun s : Fin V_E =>
      ((RAMComp.ramReadFin (Nat.clog 2 (max 2 V_E)) 1 reads s).bind fun q => RAMComp.pure (qubitToBool q)).val = false) =
      (Finset.univ.filter fun s : Fin V_E => reads s = 0) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, RAMComp.bind_val,
      ramReadFin_val, RAMComp.pure_val, qubitToBool_eq_false]
  have h1 : (Finset.univ.filter fun s : Fin V_E =>
      ((RAMComp.ramReadFin (Nat.clog 2 (max 2 V_E)) 1 reads s).bind fun q => RAMComp.pure (qubitToBool q)).val = true) =
      (Finset.univ.filter fun s : Fin V_E => reads s = 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, RAMComp.bind_val,
      ramReadFin_val, RAMComp.pure_val, qubitToBool_eq_true]
  rw [h0] at hpos; rw [h1] at hneg
  exact ⟨hpos, hneg⟩

lemma ramQubitReadoutTally_sum (V_E w_e : ℕ) (hVw : V_E < 2 ^ w_e) (reads : Fin V_E → Qubit) :
    ((wordToNat (ramQubitReadoutTally V_E w_e reads).val.1 : ℝ) -
     (wordToNat (ramQubitReadoutTally V_E w_e reads).val.2 : ℝ)) =
      ∑ s : Fin V_E, WUP.WeakMeasurement.qubitSign (reads s) := by
  obtain ⟨h0, h1⟩ := ramQubitReadoutTally_val V_E w_e hVw reads
  rw [h0, h1]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin V_E)))
    (p := fun s : Fin V_E => reads s = 0) (f := fun s => WUP.WeakMeasurement.qubitSign (reads s))).symm
  rw [hsplit]
  have ha : ∑ s ∈ Finset.univ.filter (fun s : Fin V_E => reads s = 0), WUP.WeakMeasurement.qubitSign (reads s) =
      ((Finset.univ.filter fun s : Fin V_E => reads s = 0).card : ℝ) := by
    calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin V_E => reads s = 0), (1 : ℝ) :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]; rfl
      _ = _ := by simp
  have hfilt : Finset.univ.filter (fun s : Fin V_E => ¬ reads s = 0) =
      Finset.univ.filter (fun s : Fin V_E => reads s = 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hq : reads s = q; fin_cases q <;> decide
  have hb : ∑ s ∈ Finset.univ.filter (fun s : Fin V_E => ¬ reads s = 0), WUP.WeakMeasurement.qubitSign (reads s) =
      -((Finset.univ.filter fun s : Fin V_E => reads s = 1).card : ℝ) := by
    rw [hfilt]
    calc _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin V_E => reads s = 1), (-1 : ℝ) :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]; rfl
      _ = _ := by simp
  rw [ha, hb]; ring

lemma ramQubitReadoutTally_totalOps_le (V_E w_e : ℕ) (reads : Fin V_E → Qubit) :
    (ramQubitReadoutTally V_E w_e reads).cost.totalOps ≤
      V_E * (max 1 (Nat.clog 2 (max 2 V_E) + 1) + 4 * w_e + 1) := by
  unfold ramQubitReadoutTally
  exact ramUnitTallyPair_totalOps_le V_E w_e _ (max 1 (Nat.clog 2 (max 2 V_E) + 1)) fun s => by
    simp [RAMComp.ramReadFin]

private lemma rippleSub_val_of_ge {w : ℕ} {x y : BitWord w} (hge : wordToNat y ≤ wordToNat x) :
    wordToNat (rippleSub w x y false).val.1 = wordToNat x - wordToNat y := by
  have hspec := rippleSub_spec w x y false
  have hlt1 := wordToNat_lt x
  have hlt2 := wordToNat_lt y
  have hlt_d := wordToNat_lt (rippleSub w x y false).val.1
  have hbout : (rippleSub w x y false).val.2 = false := by
    cases hb : (rippleSub w x y false).val.2
    · rfl
    · rw [hb] at hspec; simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at hspec; omega
  rw [hbout] at hspec; simp only [Bool.toNat_false, mul_zero, add_zero] at hspec; omega

/-- Direct unsigned evaluation lemma for `ramBellComparePassCheck`. -/
lemma ramBellComparePassCheck_val (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p) (zPN : BitWord w_e × BitWord w_e) :
    (ramBellComparePassCheck V_J V_E w_p w_e pPN zPN).val =
      decide (wordToNat pPN.1 ≤ wordToNat pPN.2 ∨
        V_E * (wordToNat pPN.1 - wordToNat pPN.2) ≤
          2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ))) := by
  unfold ramBellComparePassCheck
  simp only [RAMComp.bind_val, ramBitLt_val, ramRippleSub_val, ramWordMux_val,
    ramShiftAddMul_val, ramBNot_val, ramBOr_val, bitLt_val, wordMux_val]
  set w_mul := max (Nat.clog 2 (max 2 (V_E + 1)))
    (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_p w_e))
  have hVE_lt : V_E < 2 ^ w_mul := by
    have h1 : V_E < max 2 (V_E + 1) := lt_of_lt_of_le (Nat.lt_succ_self V_E) (le_max_right 2 _)
    have h2 : max 2 (V_E + 1) ≤ 2 ^ Nat.clog 2 (max 2 (V_E + 1)) := Nat.le_pow_clog (by norm_num) _
    have h3 : 2 ^ Nat.clog 2 (max 2 (V_E + 1)) ≤ 2 ^ w_mul :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    omega
  have h2VJ_lt : 2 * V_J < 2 ^ w_mul := by
    have h1 : 2 * V_J < max 2 (2 * V_J + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 2 _)
    have h2 : max 2 (2 * V_J + 1) ≤ 2 ^ Nat.clog 2 (max 2 (2 * V_J + 1)) := Nat.le_pow_clog (by norm_num) _
    have h3 : 2 ^ Nat.clog 2 (max 2 (2 * V_J + 1)) ≤ 2 ^ w_mul :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
    omega
  have hwp_le : w_p ≤ w_mul :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hwe_le : w_e ≤ w_mul :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [shiftAddMul_spec, shiftAddMul_spec, wordToNat_natToWord_of_lt hVE_lt,
    wordToNat_natToWord_of_lt h2VJ_lt, wordToNat_ramZeroExtend hwp_le, wordToNat_ramZeroExtend hwe_le]
  have hzAbs : wordToNat (if decide (wordToNat zPN.1 < wordToNat zPN.2) = true then
      (rippleSub w_e zPN.2 zPN.1 false).val.1 else (rippleSub w_e zPN.1 zPN.2 false).val.1) =
      Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) := by
    by_cases hz : wordToNat zPN.1 < wordToNat zPN.2
    · rw [ite_eq_left (by simp [hz]), rippleSub_val_of_ge (by omega)]
      omega
    · rw [ite_eq_right (by simp [hz]), rippleSub_val_of_ge (by omega)]
      omega
  rw [hzAbs]
  by_cases hp : wordToNat pPN.2 < wordToNat pPN.1
  · have hp_not : ¬ wordToNat pPN.1 ≤ wordToNat pPN.2 := by omega
    rw [rippleSub_val_of_ge (by omega)]
    simp only [hp, decide_true, Bool.not_true, Bool.false_or, hp_not, false_or]
    by_cases hle : V_E * (wordToNat pPN.1 - wordToNat pPN.2) ≤
        2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ))
    · have hnot : ¬ (2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) <
          V_E * (wordToNat pPN.1 - wordToNat pPN.2)) := by omega
      simp [hle, hnot]
    · have hgt : 2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) <
          V_E * (wordToNat pPN.1 - wordToNat pPN.2) := by omega
      simp [hle, hgt]
  · have hp_le : wordToNat pPN.1 ≤ wordToNat pPN.2 := by omega
    simp [hp, hp_le]

/-- **Exact Bell-Comparison Pass Equivalence (`ramBellComparePassCheck_eq_decide`, Item 02 & 04):**
    Matches `decide (p_pos / 2 ≤ |zNew|)` in BOTH `CompiledRuntime.lean:1072` and
    `PairCompiledCore.lean:2192` with ZERO division or rounding! -/
theorem ramBellComparePassCheck_eq_decide {n : ℕ} (V_J V_E w_p w_e : ℕ)
    (hVJ : 1 ≤ V_J) (hVE : 1 ≤ V_E) (hVp : V_J < 2 ^ w_p) (hVe : V_E < 2 ^ w_e)
    (P : PauliString n)
    (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (bellOuts : Fin V_E → Fin n → Qubit × Qubit) :
    let p_pos : ℝ := (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') / 4
    let zNew : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign P (bellOuts r') / 4
    (ramBellComparePassCheck V_J V_E w_p w_e
      (ramBellPilotTally V_J w_p P pilotOuts).val
      (ramBellPilotTally V_E w_e P bellOuts).val).val =
      decide (p_pos / 2 ≤ |zNew|) := by
  intro p_pos zNew
  set pPN := (ramBellPilotTally V_J w_p P pilotOuts).val
  set zPN := (ramBellPilotTally V_E w_e P bellOuts).val
  have hp_sum : ((wordToNat pPN.1 : ℝ) - (wordToNat pPN.2 : ℝ)) =
      ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') := by
    simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_J w_p hVp P pilotOuts
  have hz_sum : ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) =
      ∑ r' : Fin V_E, bellPauliSign P (bellOuts r') := by
    simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_E w_e hVe P bellOuts
  have hp_eq : p_pos = ((wordToNat pPN.1 : ℝ) - (wordToNat pPN.2 : ℝ)) / (4 * (V_J : ℝ)) := by
    dsimp only [p_pos]; rw [← Finset.sum_div, ← hp_sum]; ring
  have hz_eq : zNew = ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) / (4 * (V_E : ℝ)) := by
    dsimp only [zNew]; rw [← Finset.sum_div, ← hz_sum]; ring
  have hVJp : (0 : ℝ) < (V_J : ℝ) := by exact_mod_cast hVJ
  have hVEp : (0 : ℝ) < (V_E : ℝ) := by exact_mod_cast hVE
  have hz_abs : |zNew| = ((Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) : ℕ) : ℝ) / (4 * (V_E : ℝ)) := by
    rw [hz_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (V_E : ℝ))]
    congr 1
    have hcast : ((wordToNat zPN.1 : ℝ) - (wordToNat zPN.2 : ℝ)) =
        (((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [ramBellComparePassCheck_val]
  have hiff : (wordToNat pPN.1 ≤ wordToNat pPN.2 ∨
      V_E * (wordToNat pPN.1 - wordToNat pPN.2) ≤
        2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ))) ↔
      p_pos / 2 ≤ |zNew| := by
    by_cases hp : wordToNat pPN.1 ≤ wordToNat pPN.2
    · have hp_nonpos : p_pos / 2 ≤ 0 := by
        rw [hp_eq]
        have hsub : (wordToNat pPN.1 : ℝ) - (wordToNat pPN.2 : ℝ) ≤ 0 := by
          have : (wordToNat pPN.1 : ℝ) ≤ (wordToNat pPN.2 : ℝ) := by exact_mod_cast hp
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hsub (by positivity)) (by norm_num)
      exact ⟨fun _ => le_trans hp_nonpos (abs_nonneg _), fun _ => Or.inl hp⟩
    · have hp_gt : wordToNat pPN.2 < wordToNat pPN.1 := by omega
      simp only [hp, false_or]
      have hsub_eq : (wordToNat pPN.1 : ℝ) - (wordToNat pPN.2 : ℝ) = ((wordToNat pPN.1 - wordToNat pPN.2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp_gt.le]
      rw [hp_eq, hz_abs, hsub_eq, div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul_eq : ((wordToNat pPN.1 - wordToNat pPN.2 : ℕ) : ℝ) * (4 * (V_E : ℝ)) =
          4 * ((V_E * (wordToNat pPN.1 - wordToNat pPN.2) : ℕ) : ℝ) := by push_cast; ring
      have hmul_eq2 : ((Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) : ℕ) : ℝ) * (4 * (V_J : ℝ) * 2) =
          4 * ((2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) : ℕ) : ℝ) := by push_cast; ring
      rw [hmul_eq, hmul_eq2]
      constructor
      · intro h; have hR : ((V_E * (wordToNat pPN.1 - wordToNat pPN.2) : ℕ) : ℝ) ≤
            ((2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) : ℕ) : ℝ) := by exact_mod_cast h
        linarith only [hR]
      · intro h; have hR : ((V_E * (wordToNat pPN.1 - wordToNat pPN.2) : ℕ) : ℝ) ≤
            ((2 * V_J * Int.natAbs ((wordToNat zPN.1 : ℤ) - (wordToNat zPN.2 : ℤ)) : ℕ) : ℝ) := by linarith only [h]
        exact_mod_cast hR
  exact decide_eq_decide.mpr hiff

lemma ramBellComparePassCheck_totalOps_le (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p) (zPN : BitWord w_e × BitWord w_e) :
    let w_mul := max (Nat.clog 2 (max 2 (V_E + 1)))
      (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_p w_e))
    (ramBellComparePassCheck V_J V_E w_p w_e pPN zPN).cost.totalOps ≤
      32 * w_mul ^ 2 + 16 * w_mul + 16 * w_p + 25 * w_e + 3 := by
  intro w_mul
  unfold ramBellComparePassCheck
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, ramBitLt_totalOps,
    ramRippleSub_totalOps, ramWordMux_totalOps, ramShiftAddMul_totalOps, ramBNot_totalOps,
    ramBOr_totalOps, wordMux_steps, ramBitLt_val, ramRippleSub_val, ramWordMux_val, ramShiftAddMul_val]
  have h1 := bitLt_steps_le w_p pPN.2 pPN.1
  have h2 := rippleSub_steps_le w_p pPN.1 pPN.2 false
  have h3 := bitLt_steps_le w_e zPN.1 zPN.2
  have h4 := rippleSub_steps_le w_e zPN.1 zPN.2 false
  have h5 := rippleSub_steps_le w_e zPN.2 zPN.1 false
  have h6 := shiftAddMul_steps_le w_mul (natToWord w_mul V_E) (ramZeroExtend (rippleSub w_p pPN.1 pPN.2 false).val.1)
  have h7 := shiftAddMul_steps_le w_mul (natToWord w_mul (2 * V_J))
    (ramZeroExtend (wordMux w_e (bitLt w_e zPN.1 zPN.2).val (rippleSub w_e zPN.2 zPN.1 false).val.1 (rippleSub w_e zPN.1 zPN.2 false).val.1).val)
  have h8 := bitLt_steps_le (2 * w_mul)
    (shiftAddMul w_mul (natToWord w_mul (2 * V_J)) (ramZeroExtend (wordMux w_e (bitLt w_e zPN.1 zPN.2).val (rippleSub w_e zPN.2 zPN.1 false).val.1 (rippleSub w_e zPN.1 zPN.2 false).val.1).val)).val
    (shiftAddMul w_mul (natToWord w_mul V_E) (ramZeroExtend (rippleSub w_p pPN.1 pPN.2 false).val.1)).val
  dsimp only [w_mul] at h6 h7 h8 ⊢
  omega

private lemma ramPairTerminalVoteCheck_val (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p) (zPN trPN vPN : BitWord w_e × BitWord w_e) :
    let okB := (ramBellComparePassCheck V_J V_E w_p w_e pPN zPN).val
    let okProd :=
      (((decide (wordToNat pPN.1 < wordToNat pPN.2) || decide (wordToNat pPN.2 < wordToNat pPN.1)) &&
        (decide (wordToNat zPN.1 < wordToNat zPN.2) || decide (wordToNat zPN.2 < wordToNat zPN.1))) &&
       ((decide (wordToNat trPN.1 < wordToNat trPN.2) || decide (wordToNat trPN.2 < wordToNat trPN.1)) &&
        (decide (wordToNat vPN.1 < wordToNat vPN.2) || decide (wordToNat vPN.2 < wordToNat vPN.1)))) &&
      !xor (xor (decide (wordToNat pPN.1 < wordToNat pPN.2)) (decide (wordToNat zPN.1 < wordToNat zPN.2)))
           (xor (decide (wordToNat trPN.1 < wordToNat trPN.2)) (decide (wordToNat vPN.1 < wordToNat vPN.2)))
    (ramPairTerminalVoteCheck V_J V_E w_p w_e pPN zPN trPN vPN).val =
      (okB && okProd, if okB && okProd then some (!decide (wordToNat trPN.1 < wordToNat trPN.2)) else none) := by
  intro okB okProd
  let combine (passBell pNeg pPos zNeg zPos trNeg trPos vNeg vPos : Bool) : Bool × Option Bool :=
    let passed := passBell && ((((pNeg || pPos) && (zNeg || zPos)) && ((trNeg || trPos) && (vNeg || vPos))) &&
      !xor (xor pNeg zNeg) (xor trNeg vNeg))
    (passed, if passed then some (!trNeg) else none)
  change combine okB (bitLt w_p pPN.1 pPN.2).val (bitLt w_p pPN.2 pPN.1).val
      (bitLt w_e zPN.1 zPN.2).val (bitLt w_e zPN.2 zPN.1).val
      (bitLt w_e trPN.1 trPN.2).val (bitLt w_e trPN.2 trPN.1).val
      (bitLt w_e vPN.1 vPN.2).val (bitLt w_e vPN.2 vPN.1).val =
    combine okB (decide (wordToNat pPN.1 < wordToNat pPN.2)) (decide (wordToNat pPN.2 < wordToNat pPN.1))
      (decide (wordToNat zPN.1 < wordToNat zPN.2)) (decide (wordToNat zPN.2 < wordToNat zPN.1))
      (decide (wordToNat trPN.1 < wordToNat trPN.2)) (decide (wordToNat trPN.2 < wordToNat trPN.1))
      (decide (wordToNat vPN.1 < wordToNat vPN.2)) (decide (wordToNat vPN.2 < wordToNat vPN.1))
  rw [bitLt_val, bitLt_val, bitLt_val, bitLt_val, bitLt_val, bitLt_val, bitLt_val, bitLt_val]

private lemma real_four_factor_pos_iff (A B C D : ℝ) :
    (0 < A * ((C / D) * B)) ↔
    (((C < 0 ∨ 0 < C) ∧ (D < 0 ∨ 0 < D) ∧ (A < 0 ∨ 0 < A) ∧ (B < 0 ∨ 0 < B)) ∧
      xor (xor (decide (C < 0)) (decide (D < 0))) (xor (decide (A < 0)) (decide (B < 0))) = false) := by
  have hneg_mul : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      decide (x * y < 0) = xor (decide (x < 0)) (decide (y < 0)) := fun x y hx hy => by
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · have hpos := mul_pos_of_neg_of_neg hx' hy'
      simp [hx', hy', not_lt.mpr hpos.le]
    · have hneg := mul_neg_of_neg_of_pos hx' hy'
      simp [hx', not_lt.mpr hy'.le, hneg]
    · have hneg := mul_neg_of_pos_of_neg hx' hy'
      simp [not_lt.mpr hx'.le, hy', hneg]
    · have hpos := mul_pos hx' hy'
      simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le, not_lt.mpr hpos.le]
  have hneg_div : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      decide (x / y < 0) = xor (decide (x < 0)) (decide (y < 0)) := fun x y hx hy => by
    rw [div_eq_mul_inv, hneg_mul x y⁻¹ hx (inv_ne_zero hy)]
    simp only [inv_lt_zero]
  by_cases hA : A = 0
  · subst hA; simp
  by_cases hB : B = 0
  · subst hB; simp
  by_cases hC : C = 0
  · subst hC; simp
  by_cases hD : D = 0
  · subst hD; simp
  have hne_cd : C / D ≠ 0 := div_ne_zero hC hD
  have hne_cdb : (C / D) * B ≠ 0 := mul_ne_zero hne_cd hB
  have hne_all : A * ((C / D) * B) ≠ 0 := mul_ne_zero hA hne_cdb
  have hnz : (C < 0 ∨ 0 < C) ∧ (D < 0 ∨ 0 < D) ∧ (A < 0 ∨ 0 < A) ∧ (B < 0 ∨ 0 < B) :=
    ⟨lt_or_gt_of_ne hC, lt_or_gt_of_ne hD, lt_or_gt_of_ne hA, lt_or_gt_of_ne hB⟩
  have hxor : decide (A * ((C / D) * B) < 0) =
      xor (xor (decide (C < 0)) (decide (D < 0))) (xor (decide (A < 0)) (decide (B < 0))) := by
    rw [hneg_mul A ((C / D) * B) hA hne_cdb, hneg_mul (C / D) B hne_cd hB, hneg_div C D hC hD]
    cases decide (A < 0) <;> cases decide (B < 0) <;> cases decide (C < 0) <;> cases decide (D < 0) <;> rfl
  rw [and_iff_right hnz, ← hxor]
  constructor
  · intro hpos; exact decide_eq_false (not_lt.mpr hpos.le)
  · intro hfalse
    have hnot : ¬ (A * ((C / D) * B) < 0) := of_decide_eq_false hfalse
    exact lt_of_le_of_ne (not_lt.mp hnot) hne_all.symm

/-- **Exact E.4 Terminal Vote Check Equivalence (`ramPairTerminalVoteCheck_eq_decide`, Item 02 & 04):**
    Proves that `ramPairTerminalVoteCheck` computes the EXACT `(passed, voteSign)` pair of
    `PairCompiledCore.lean:2178–2184` directly from Bell pilot/compare outcomes and probe Y readouts
    with ZERO division or rounding! -/
theorem ramPairTerminalVoteCheck_eq_decide {n : ℕ} (V_J V_E w_p w_e : ℕ)
    (hVJ : 1 ≤ V_J) (hVE : 1 ≤ V_E) (hVp : V_J < 2 ^ w_p) (hVe : V_E < 2 ^ w_e)
    {u : ℝ} (hu : 0 < u)
    (P : PauliString n)
    (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (bellOuts : Fin V_E → Fin n → Qubit × Qubit)
    (trReads vReads : Fin V_E → Qubit) :
    let p_pos : ℝ := (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') / 4
    let zNew : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign P (bellOuts r') / 4
    let htr_hat : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (trReads r') / (2 * u)
    let hv_hat : ℝ := (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (vReads r') / (2 * u)
    let passed : Bool := decide (p_pos / 2 ≤ |zNew| ∧ 0 < htr_hat * ((p_pos / zNew) * hv_hat))
    let res := (ramPairTerminalVoteCheck V_J V_E w_p w_e
      (ramBellPilotTally V_J w_p P pilotOuts).val
      (ramBellPilotTally V_E w_e P bellOuts).val
      (ramQubitReadoutTally V_E w_e trReads).val
      (ramQubitReadoutTally V_E w_e vReads).val).val
    res.1 = passed ∧ res.2 = (if passed then some (decide (0 ≤ htr_hat)) else none) := by
  intro p_pos zNew htr_hat hv_hat passed res
  have hVJp : (0 : ℝ) < (V_J : ℝ) := by exact_mod_cast hVJ
  have hVEp : (0 : ℝ) < (V_E : ℝ) := by exact_mod_cast hVE
  have hbell := ramBellComparePassCheck_eq_decide V_J V_E w_p w_e hVJ hVE hVp hVe P pilotOuts bellOuts
  change (ramBellComparePassCheck V_J V_E w_p w_e
    (ramBellPilotTally V_J w_p P pilotOuts).val (ramBellPilotTally V_E w_e P bellOuts).val).val =
    decide (p_pos / 2 ≤ |zNew|) at hbell
  have hp_eq : p_pos = ((wordToNat (ramBellPilotTally V_J w_p P pilotOuts).val.1 : ℝ) -
      (wordToNat (ramBellPilotTally V_J w_p P pilotOuts).val.2 : ℝ)) / (4 * (V_J : ℝ)) := by
    dsimp only [p_pos]
    have hs : ((wordToNat (ramBellPilotTally V_J w_p P pilotOuts).val.1 : ℝ) -
        (wordToNat (ramBellPilotTally V_J w_p P pilotOuts).val.2 : ℝ)) =
        ∑ s' : Fin V_J, bellPauliSign P (pilotOuts s') := by
      simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_J w_p hVp P pilotOuts
    rw [← Finset.sum_div, ← hs]; ring
  have hz_eq : zNew = ((wordToNat (ramBellPilotTally V_E w_e P bellOuts).val.1 : ℝ) -
      (wordToNat (ramBellPilotTally V_E w_e P bellOuts).val.2 : ℝ)) / (4 * (V_E : ℝ)) := by
    dsimp only [zNew]
    have hs : ((wordToNat (ramBellPilotTally V_E w_e P bellOuts).val.1 : ℝ) -
        (wordToNat (ramBellPilotTally V_E w_e P bellOuts).val.2 : ℝ)) =
        ∑ r' : Fin V_E, bellPauliSign P (bellOuts r') := by
      simpa only [Int.cast_sub, Int.cast_natCast] using ramBellPilotTally_sum V_E w_e hVe P bellOuts
    rw [← Finset.sum_div, ← hs]; ring
  have htr_eq : htr_hat = ((wordToNat (ramQubitReadoutTally V_E w_e trReads).val.1 : ℝ) -
      (wordToNat (ramQubitReadoutTally V_E w_e trReads).val.2 : ℝ)) / (2 * u * (V_E : ℝ)) := by
    dsimp only [htr_hat]
    rw [← Finset.sum_div, ← ramQubitReadoutTally_sum V_E w_e hVe trReads]; ring
  have hv_eq : hv_hat = ((wordToNat (ramQubitReadoutTally V_E w_e vReads).val.1 : ℝ) -
      (wordToNat (ramQubitReadoutTally V_E w_e vReads).val.2 : ℝ)) / (2 * u * (V_E : ℝ)) := by
    dsimp only [hv_hat]
    rw [← Finset.sum_div, ← ramQubitReadoutTally_sum V_E w_e hVe vReads]; ring
  dsimp only [res]
  rw [ramPairTerminalVoteCheck_val]
  dsimp only
  rw [hbell]
  generalize (ramBellPilotTally V_J w_p P pilotOuts).val = pPN at hp_eq ⊢
  generalize (ramBellPilotTally V_E w_e P bellOuts).val = zPN at hz_eq ⊢
  generalize (ramQubitReadoutTally V_E w_e trReads).val = trPN at htr_eq ⊢
  generalize (ramQubitReadoutTally V_E w_e vReads).val = vPN at hv_eq ⊢
  have hsign : ∀ (a b : ℕ) (D : ℝ), 0 < D →
      (let x : ℝ := ((a : ℝ) - (b : ℝ)) / D
       (x < 0 ↔ a < b) ∧ (0 < x ↔ b < a) ∧ (0 ≤ x ↔ ¬ a < b)) := fun a b D hD => by
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [div_neg_iff]; constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ))
      · intro h; right; have hR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr h; exact ⟨by linarith, hD⟩
    · rw [div_pos_iff]; constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ))
        · linarith
      · intro h; left; have hR : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr h; exact ⟨by linarith, hD⟩
    · rw [div_nonneg_iff]; constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · have : (b : ℝ) ≤ (a : ℝ) := by linarith
          have hba : b ≤ a := by exact_mod_cast this
          omega
        · linarith
      · intro h; left; have hba : b ≤ a := by omega
        have hR : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
        exact ⟨by linarith, hD.le⟩
  have hsp := hsign (wordToNat pPN.1) (wordToNat pPN.2) (4 * (V_J : ℝ)) (by positivity)
  have hsz := hsign (wordToNat zPN.1) (wordToNat zPN.2) (4 * (V_E : ℝ)) (by positivity)
  have hstr := hsign (wordToNat trPN.1) (wordToNat trPN.2) (2 * u * (V_E : ℝ)) (by positivity)
  have hsv := hsign (wordToNat vPN.1) (wordToNat vPN.2) (2 * u * (V_E : ℝ)) (by positivity)
  rw [← hp_eq] at hsp; rw [← hz_eq] at hsz; rw [← htr_eq] at hstr; rw [← hv_eq] at hsv
  have htr_nonneg : (!decide (wordToNat trPN.1 < wordToNat trPN.2)) = decide (0 ≤ htr_hat) := by
    by_cases h : wordToNat trPN.1 < wordToNat trPN.2
    · have hnot : ¬ (0 ≤ htr_hat) := fun h0 => (hstr.2.2.mp h0) h
      simp [h, hnot]
    · have h0 : 0 ≤ htr_hat := hstr.2.2.mpr h
      simp [h, h0]
  have hprod_pos :
      ((((decide (wordToNat pPN.1 < wordToNat pPN.2) || decide (wordToNat pPN.2 < wordToNat pPN.1)) &&
         (decide (wordToNat zPN.1 < wordToNat zPN.2) || decide (wordToNat zPN.2 < wordToNat zPN.1))) &&
        ((decide (wordToNat trPN.1 < wordToNat trPN.2) || decide (wordToNat trPN.2 < wordToNat trPN.1)) &&
         (decide (wordToNat vPN.1 < wordToNat vPN.2) || decide (wordToNat vPN.2 < wordToNat vPN.1)))) &&
       !xor (xor (decide (wordToNat pPN.1 < wordToNat pPN.2)) (decide (wordToNat zPN.1 < wordToNat zPN.2)))
            (xor (decide (wordToNat trPN.1 < wordToNat trPN.2)) (decide (wordToNat vPN.1 < wordToNat vPN.2)))) =
      decide (0 < htr_hat * ((p_pos / zNew) * hv_hat)) := by
    have h4' := real_four_factor_pos_iff htr_hat hv_hat p_pos zNew
    simp only [hsp.1, hsp.2.1, hsz.1, hsz.2.1, hstr.1, hstr.2.1, hsv.1, hsv.2.1] at h4'
    have hdec_eq : decide (0 < htr_hat * ((p_pos / zNew) * hv_hat)) =
        decide (((wordToNat pPN.1 < wordToNat pPN.2 ∨ wordToNat pPN.2 < wordToNat pPN.1) ∧
          (wordToNat zPN.1 < wordToNat zPN.2 ∨ wordToNat zPN.2 < wordToNat zPN.1) ∧
          (wordToNat trPN.1 < wordToNat trPN.2 ∨ wordToNat trPN.2 < wordToNat trPN.1) ∧
          (wordToNat vPN.1 < wordToNat vPN.2 ∨ wordToNat vPN.2 < wordToNat vPN.1)) ∧
          xor (xor (decide (wordToNat pPN.1 < wordToNat pPN.2)) (decide (wordToNat zPN.1 < wordToNat zPN.2)))
              (xor (decide (wordToNat trPN.1 < wordToNat trPN.2)) (decide (wordToNat vPN.1 < wordToNat vPN.2))) = false) :=
      decide_eq_decide.mpr h4'
    rw [hdec_eq]
    have hdec_and : ∀ (p q : Prop) [Decidable p] [Decidable q],
        decide (p ∧ q) = (decide p && decide q) := fun p q _ _ => by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    have hdec_or : ∀ (p q : Prop) [Decidable p] [Decidable q],
        decide (p ∨ q) = (decide p || decide q) := fun p q _ _ => by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    have hdec_false : ∀ b : Bool, decide (b = false) = !b := by decide
    simp only [hdec_and, hdec_or, hdec_false, Bool.and_assoc]
  have hdec_passed : (decide (p_pos / 2 ≤ |zNew|) && decide (0 < htr_hat * ((p_pos / zNew) * hv_hat))) = passed := by
    dsimp only [passed]
    by_cases hA : p_pos / 2 ≤ |zNew| <;> by_cases hB : 0 < htr_hat * ((p_pos / zNew) * hv_hat) <;>
      simp [hA, hB]
  rw [hprod_pos, htr_nonneg, hdec_passed]
  exact ⟨rfl, rfl⟩

lemma ramPairTerminalVoteCheck_totalOps_le (V_J V_E w_p w_e : ℕ)
    (pPN : BitWord w_p × BitWord w_p) (zPN trPN vPN : BitWord w_e × BitWord w_e) :
    let w_mul := max (Nat.clog 2 (max 2 (V_E + 1)))
      (max (Nat.clog 2 (max 2 (2 * V_J + 1))) (max w_p w_e))
    (ramPairTerminalVoteCheck V_J V_E w_p w_e pPN zPN trPN vPN).cost.totalOps ≤
      32 * w_mul ^ 2 + 16 * w_mul + 32 * w_p + 73 * w_e + 18 := by
  intro w_mul
  unfold ramPairTerminalVoteCheck
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero, ramBitLt_totalOps, ramBOr_totalOps, ramBAnd_totalOps, ramBXor_totalOps, ramBNot_totalOps]
  have hbell := ramBellComparePassCheck_totalOps_le V_J V_E w_p w_e pPN zPN
  dsimp only at hbell
  have h1 := bitLt_steps_le w_p pPN.1 pPN.2
  have h2 := bitLt_steps_le w_p pPN.2 pPN.1
  have h3 := bitLt_steps_le w_e zPN.1 zPN.2
  have h4 := bitLt_steps_le w_e zPN.2 zPN.1
  have h5 := bitLt_steps_le w_e trPN.1 trPN.2
  have h6 := bitLt_steps_le w_e trPN.2 trPN.1
  have h7 := bitLt_steps_le w_e vPN.1 vPN.2
  have h8 := bitLt_steps_le w_e vPN.2 vPN.1
  dsimp only [w_mul]
  omega

/-- Exact integer-value bridge for `ramLargeRunOutputWord`. -/
lemma ramLargeRunOutputWord_val {L : ℕ} (aExp : ℕ)
    (rev : Option (Fin L)) (active : Fin L → Bool)
    (magWords : Fin L → BitWord (aExp + 1)) (majBits : Fin L → Bool) :
    (intWordToInt (ramLargeRunOutputWord aExp rev active magWords majBits).val : ℝ) / ((2 ^ aExp : ℕ) : ℝ) =
      match rev with
      | none => (1 : ℝ)
      | some l =>
          if active l = false then (0 : ℝ)
          else (if majBits l then (1 : ℝ) else -1) *
            ((2 : ℝ) ^ (-(aExp : ℤ)) * (wordToNat (magWords l) : ℝ)) := by
  have h2pos : (0 : ℝ) < ((2 ^ aExp : ℕ) : ℝ) := by positivity
  unfold ramLargeRunOutputWord
  cases rev with
  | none =>
      simp only [RAMComp.pure_val]
      have hlt : ((2 ^ aExp : ℕ) : ℤ) < 2 ^ (aExp + 2) := by
        have h1 : 2 ^ aExp < 2 ^ (aExp + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact_mod_cast h1
      have hge : -(2 ^ (aExp + 2) : ℤ) ≤ ((2 ^ aExp : ℕ) : ℤ) := by
        linarith only [Nat.cast_nonneg (α := ℤ) (2 ^ aExp), (by positivity : (0 : ℤ) ≤ 2 ^ (aExp + 2))]
      rw [intWordToInt_intToWord (w := aExp + 2) hge hlt, Int.cast_natCast, div_self h2pos.ne']
  | some l =>
      simp only [RAMComp.bind_val, ramReadFin_val, ramWordMux_val, wordMux_val]
      have hposW : intWordToInt (ramPairToSigned (aExp + 1) (magWords l, zeroWord (aExp + 1))).val =
          (wordToNat (magWords l) : ℤ) := by
        rw [ramPairToSigned_val, wordToNat_zeroWord]; simp
      have hnegW : intWordToInt (ramPairToSigned (aExp + 1) (zeroWord (aExp + 1), magWords l)).val =
          -(wordToNat (magWords l) : ℤ) := by
        rw [ramPairToSigned_val, wordToNat_zeroWord]; simp
      have hzero : intWordToInt (zeroWord (aExp + 3)) = 0 := by
        change (wordToNat (zeroWord (aExp + 2)) : ℤ) -
          (if zeroWord (aExp + 3) (Fin.last (aExp + 2)) = true then 2 ^ (aExp + 2) else 0) = 0
        rw [wordToNat_zeroWord]; simp [zeroWord]
      have ha_inv : ((2 ^ aExp : ℕ) : ℝ)⁻¹ = (2 : ℝ) ^ (-(aExp : ℤ)) := by
        rw [_root_.zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      cases ha : active l
      · simp [hzero]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases hm : majBits l
        · simp only [Bool.false_eq_true, ↓reduceIte, hnegW, Int.cast_neg, Int.cast_natCast]
          rw [div_eq_mul_inv, ha_inv]; ring
        · simp only [↓reduceIte, hposW, Int.cast_natCast]
          rw [div_eq_mul_inv, ha_inv]; ring

lemma ramLargeRunOutputWord_totalOps_le {L : ℕ} (aExp : ℕ)
    (rev : Option (Fin L)) (active : Fin L → Bool)
    (magWords : Fin L → BitWord (aExp + 1)) (majBits : Fin L → Bool) :
    let addrL := Nat.clog 2 (max 2 L)
    (ramLargeRunOutputWord aExp rev active magWords majBits).cost.totalOps ≤
      2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * (aExp + 3) := by
  intro addrL
  unfold ramLargeRunOutputWord
  cases rev with
  | none => simp
  | some l =>
      simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin,
        RAMCost.oneRead_totalOps, ramWordMux_totalOps, wordMux_steps]
      have h1 := ramPairToSigned_totalOps_le (aExp + 1) (magWords l, zeroWord (aExp + 1))
      have h2 := ramPairToSigned_totalOps_le (aExp + 1) (zeroWord (aExp + 1), magWords l)
      dsimp only [addrL]
      omega

/-- **End-to-End Large-Branch Median Theorem (`ramLargeBranchFinalMedian_eq_realMedian`, Item 02):**
    Directly connects `ramBellPilotTally`, `ramPilotActiveCheck`, `ramPilotMagFloor`,
    `ramVotingTallyAndMajority`, `ramLargeRunOutputWord`, and `ramIntMedian kMed (aExp + 3)`
    to the EXACT large-branch `realMedian` output of `CompiledRuntime.lean:2822–2829` and
    `PairCompiled.lean:2032–2041`! -/
theorem ramLargeBranchFinalMedian_eq_realMedian {n M L V_J T aExp kMed w_p w_T : ℕ}
    (hVpos : 1 ≤ V_J) (hVp : V_J < 2 ^ w_p) (hTw : T < 2 ^ w_T)
    (labels : Fin L → PauliString n) (revMap : Fin M → Option (Fin L))
    (pilotRuns : Fin (2 * kMed + 1) → Fin V_J → Fin n → Qubit × Qubit)
    (voteRuns : Fin (2 * kMed + 1) → Fin T → Fin L → Option Bool) (i : Fin M) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let p_pilot : Fin (2 * kMed + 1) → Fin L → ℝ := fun r l =>
      (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotRuns r s') / 4
    let activeRuns : Fin (2 * kMed + 1) → Fin L → Bool := fun r l =>
      (ramPilotActiveCheck V_J aExp w_p (ramBellPilotTally V_J w_p (labels l) (pilotRuns r)).val).val
    let magRuns : Fin (2 * kMed + 1) → Fin L → BitWord (aExp + 1) := fun r l =>
      (ramPilotMagFloor V_J aExp w_p (aExp + 1) (ramBellPilotTally V_J w_p (labels l) (pilotRuns r)).val).val
    let majRuns : Fin (2 * kMed + 1) → Fin L → Bool := fun r l =>
      (ramVotingTallyAndMajority L T w_T (voteRuns r)).val l
    (intWordToInt ((ramLargeBranchFinalMedian M L aExp kMed revMap activeRuns magRuns majRuns).val i) : ℝ) /
        ((2 ^ aExp : ℕ) : ℝ) =
      realMedian (k := kMed) fun r : Fin (2 * kMed + 1) =>
        match revMap i with
        | none => (1 : ℝ)
        | some l =>
            if decide (2 * a ^ 2 ≤ p_pilot r l) = false then (0 : ℝ)
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some false).card
              (if negVotes ≤ posVotes then (1 : ℝ) else -1) *
                (a * (Int.floor (2 * Real.sqrt (p_pilot r l) / a) : ℝ)) := by
  intro a p_pilot activeRuns magRuns majRuns
  unfold ramLargeBranchFinalMedian
  simp only [RAMComp.buildArray_val, RAMComp.bind_val, ramReadFin_val]
  rw [ramIntMedian_eq_realMedian_div kMed (aExp + 3) _ ((2 ^ aExp : ℕ) : ℝ) (by positivity)]
  congr 1; funext r
  rw [RAMComp.buildArray_val, ramLargeRunOutputWord_val]
  cases revMap i with
  | none => rfl
  | some l =>
      dsimp only
      have hact : activeRuns r l = decide (2 * a ^ 2 ≤ p_pilot r l) :=
        ramPilotActiveCheck_eq_decide V_J aExp w_p hVpos hVp (labels l) (pilotRuns r)
      have hmag : (wordToNat (magRuns r l) : ℤ) = Int.floor (2 * Real.sqrt (p_pilot r l) / a) :=
        ramPilotMagFloor_eq_floor V_J aExp w_p (aExp + 1) hVpos hVp le_rfl (labels l) (pilotRuns r)
      have hmagR : (wordToNat (magRuns r l) : ℝ) = (Int.floor (2 * Real.sqrt (p_pilot r l) / a) : ℝ) := by
        exact_mod_cast hmag
      have hmaj : majRuns r l =
          decide ((Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some false).card ≤
                  (Finset.univ.filter fun t' : Fin T => voteRuns r t' l = some true).card) :=
        ramVotingTallyAndMajority_val L T w_T hTw (voteRuns r) l
      rw [hact, hmagR, hmaj]
      simp only [decide_eq_true_eq]
      rfl

lemma ramLargeBranchFinalMedian_totalOps_le (M L aExp kMed : ℕ)
    (revMap : Fin M → Option (Fin L))
    (activeRuns : Fin (2 * kMed + 1) → Fin L → Bool)
    (magRuns : Fin (2 * kMed + 1) → Fin L → BitWord (aExp + 1))
    (majRuns : Fin (2 * kMed + 1) → Fin L → Bool) :
    let addrM := Nat.clog 2 (max 2 M)
    let addrL := Nat.clog 2 (max 2 L)
    let addrB := Nat.clog 2 (max 2 (2 * kMed + 1))
    let wordW := aExp + 3
    let encOp := 2 * max 1 (addrL + 1) + max 1 (addrL + (aExp + 1)) + 34 * wordW
    let medOp := (2 * kMed + 1) ^ 2 * (10 * wordW + 2 + 2 * max 1 (addrB + wordW)) +
      (2 * kMed + 2) * max 1 (addrB + wordW)
    (ramLargeBranchFinalMedian M L aExp kMed revMap activeRuns magRuns majRuns).cost.totalOps ≤
      M * (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) +
           medOp + max 1 (addrM + wordW)) := by
  intro addrM addrL addrB wordW encOp medOp
  unfold ramLargeBranchFinalMedian
  refine RAMComp.buildArray_totalOps_le M addrM wordW _
    (max 1 (addrM + (addrL + 1)) + (2 * kMed + 1) * (encOp + max 1 (addrB + wordW)) + medOp) fun i => ?_
  simp only [RAMComp.bind_cost, RAMCost.add_totalOps, RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
  have hcol := RAMComp.buildArray_totalOps_le (2 * kMed + 1) addrB wordW
    (fun r => ramLargeRunOutputWord aExp (revMap i) (activeRuns r) (magRuns r) (majRuns r))
    encOp (fun r => ramLargeRunOutputWord_totalOps_le aExp (revMap i) (activeRuns r) (magRuns r) (majRuns r))
  have hmed := ramIntMedian_totalOps_le kMed wordW
    (RAMComp.buildArray (2 * kMed + 1) addrB wordW fun r =>
      ramLargeRunOutputWord aExp (revMap i) (activeRuns r) (magRuns r) (majRuns r)).val
  dsimp only [addrM, addrL, addrB, wordW, encOp, medOp] at hcol hmed ⊢
  omega

/-! ### 2I. Exact Clifford+T Probe Preparation & Probe/CountSketch Readout Equivalences (Item 04) -/

private lemma pauli1BasisMat_X_eq_star_ketX1 (b z : Qubit) :
    pauli1BasisMat Pauli1.X b z = star (ketX1 b z) := by
  fin_cases b <;> fin_cases z <;>
    simp [pauli1BasisMat, hadamard1Mat, ketX1, one_div]

private lemma pauli1BasisMat_Y_eq_star_ketY1 (b z : Qubit) :
    pauli1BasisMat Pauli1.Y b z = star (ketY1 b z) := by
  have hS : pauli1BasisMat Pauli1.Y = hadamard1Mat * Matrix.diagonal ![1, -Complex.I] := by
    dsimp only [pauli1BasisMat]; rw [Matrix.mul_assoc, tDagGate1Mat_sq]
  rw [hS]
  fin_cases b <;> fin_cases z <;>
    simp [hadamard1Mat, ketY1, Matrix.mul_apply, Fin.sum_univ_two, one_div] <;> ring

/-- **Exact Clifford+T Probe `|+⟩^{⊗ m}` State Preparation (`evalCliffordTWord_probePlusPrepWord_mulVec`, Item 04):**
    Applying `probePlusPrepWord m` (`m` Hadamard gates, `0` extra ancillas) to `|0^m⟩`
    prepares `ketPlusAll m` with ZERO error! -/
theorem evalCliffordTWord_probePlusPrepWord_mulVec (m : ℕ) :
    evalCliffordTWord (probePlusPrepWord m) *ᵥ (stdBasisKet (QubitVec m) (fun _ => 0)).vec =
      (ketPlusAll m).vec := by
  have hket : ∀ y : QubitVec m,
      (stdBasisKet (QubitVec m) (fun _ => 0)).vec y = if y = (fun _ => 0) then 1 else 0 :=
    fun y => stdBasisKet_apply (QubitVec m) (fun _ => 0) y
  funext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin m => (0 : Qubit))]
  · rw [hket]; simp only [↓reduceIte, mul_one, probePlusPrepWord, evalCliffordTWord_pauliBasisChangeWord]
    have h1 : ∀ k : Fin m, pauli1BasisMat Pauli1.X (x k) 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := fun k => by
      generalize hxk : x k = b; fin_cases b <;> simp [pauli1BasisMat, hadamard1Mat, one_div]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m) = (((1 / Real.sqrt 2 : ℝ) ^ m : ℝ) : ℂ)
    rw [Complex.ofReal_pow]
  · intro y _ hy; rw [hket]; simp only [hy, ↓reduceIte, mul_zero]
  · simp

/-- Density-matrix form of `probePlusPrepWord m`: `U |0^m⟩⟨0^m| U† = |+^m⟩⟨+^m|`. -/
theorem evalCliffordTWord_probePlusPrepWord_pure (m : ℕ) :
    mstateConj (evalCliffordTWord (probePlusPrepWord m))
      (evalCliffordTWord_mem_unitary _) (MState.pure (stdBasisKet (QubitVec m) (fun _ => 0))) =
      MState.pure (ketPlusAll m) := by
  have hket : ∀ z : QubitVec m,
      (stdBasisKet (QubitVec m) (fun _ => 0)).vec z = if z = (fun _ => 0) then 1 else 0 :=
    fun z => stdBasisKet_apply (QubitVec m) (fun _ => 0) z
  apply MState.ext_m
  ext x y
  set U := evalCliffordTWord (probePlusPrepWord m)
  change (U * (MState.pure (stdBasisKet (QubitVec m) (fun _ => 0))).m * Uᴴ) x y =
    (ketPlusAll m).vec x * star ((ketPlusAll m).vec y)
  have hv := evalCliffordTWord_probePlusPrepWord_mulVec m
  have hx : U x (fun _ => 0) = (ketPlusAll m).vec x := by
    have h := congrFun hv x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin m => (0 : Qubit))] at h
    · rw [hket] at h; simp only [↓reduceIte, mul_one] at h; exact h
    · intro z _ hz; rw [hket]; simp only [hz, ↓reduceIte, mul_zero]
    · simp
  have hy : U y (fun _ => 0) = (ketPlusAll m).vec y := by
    have h := congrFun hv y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin m => (0 : Qubit))] at h
    · rw [hket] at h; simp only [↓reduceIte, mul_one] at h; exact h
    · intro z _ hz; rw [hket]; simp only [hz, ↓reduceIte, mul_zero]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin m => (0 : Qubit))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin m => (0 : Qubit))]
    · simp only [MState.pure_apply, stdBasisKet_apply, ↓reduceIte, map_one, mul_one,
        Matrix.conjTranspose_apply, hx, hy]
    · intro z _ hz; simp [MState.pure_apply, stdBasisKet_apply, hz]
    · simp
  · intro w _ hw
    rw [Matrix.mul_apply]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun z _ => ?_) _
    simp [MState.pure_apply, stdBasisKet_apply, hw]
  · simp

/-- Entrywise evaluation of `probeYReadoutWord m`: equals `star (ketYAll m y z)`. -/
lemma evalCliffordTWord_probeYReadoutWord (m : ℕ) (y z : QubitVec m) :
    evalCliffordTWord (probeYReadoutWord m) y z = star (ketYAll m y z) := by
  unfold probeYReadoutWord
  rw [evalCliffordTWord_pauliBasisChangeWord]
  simp only [ketYAll, star_prod]
  exact Finset.prod_congr rfl fun k _ => pauli1BasisMat_Y_eq_star_ketY1 (y k) (z k)

/-- Concrete Clifford+T probe Y-basis readout POVM on `QubitVec m × d`:
    applies `probeYReadoutWord m` (`3 * m` Clifford+T gates, `0` extra ancillas) to the `m` probe
    qubits and measures `stdBasisPOVM (QubitVec m)` on the probe register. -/
def probeYCliffordTPOVM (m : ℕ) (d : Type) [Fintype d] [DecidableEq d] :
    POVM (QubitVec m) (QubitVec m × d) where
  mats y :=
    (directUnitaryPOVM (evalCliffordTWord (probeYReadoutWord m))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec m))).mats y ⊗ₖ
    (1 : HermitianMat d ℂ)
  nonneg y := by
    rw [HermitianMat.zero_le_iff]
    exact (HermitianMat.zero_le_iff.mp ((directUnitaryPOVM _ _ _).nonneg y)).kronecker Matrix.PosSemidef.one
  normalized := by
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.sum_apply,
      HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul, ← Matrix.sum_apply]
    have hnorm : (∑ c : QubitVec m,
        ((directUnitaryPOVM (evalCliffordTWord (probeYReadoutWord m))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec m))).mats c).mat) = 1 := by
      have h := congrArg HermitianMat.mat
        (directUnitaryPOVM (evalCliffordTWord (probeYReadoutWord m))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec m))).normalized
      simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using h
    rw [hnorm]
    by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [hz, hxy, Matrix.one_apply]

/-- **Exact Operator-Level Clifford+T Probe Y-Basis Readout Identity (`probeYCliffordTPOVM_eq_probeYPOVM`, Item 04):**
    `probeYReadoutWord m` (`3 * m` gates, `0` ancillas) + `stdBasisPOVM` equals `probeYPOVM m d`! -/
theorem probeYCliffordTPOVM_eq_probeYPOVM (m : ℕ) (d : Type) [Fintype d] [DecidableEq d] :
    probeYCliffordTPOVM m d = probeYPOVM m d := by
  apply povm_eq_of_mats
  intro y
  ext ⟨z₁, a⟩ ⟨z₂, b⟩
  change (((directUnitaryPOVM (evalCliffordTWord (probeYReadoutWord m))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec m))).mats y).mat z₁ z₂) *
      (1 : Matrix d d ℂ) a b =
    projYAll m y z₁ z₂ * (1 : Matrix d d ℂ) a b
  congr 1
  set U := evalCliffordTWord (probeYReadoutWord m)
  change (Uᴴ * (MState.pure (stdBasisKet (QubitVec m) y)).m * U) z₁ z₂ = projYAll m y z₁ z₂
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [Matrix.conjTranspose_apply, MState.pure_apply, stdBasisKet_apply, ↓reduceIte,
        map_one, mul_one, U, evalCliffordTWord_probeYReadoutWord, star_star, projYAll_eq_ket]
    · intro w _ hw; simp [MState.pure_apply, stdBasisKet_apply, hw]
    · simp
  · intro w _ hw
    rw [Matrix.mul_apply]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun v _ => ?_) _
    simp [MState.pure_apply, stdBasisKet_apply, hw]
  · simp

/-- **End-to-End Clifford+T Weak-Measurement Realization (`compiledWeakMeasPOVM_eq_cliffordT_prep_readout`, Item 04):**
    Every `compiledWeakMeasPOVM e w` in Proposition E.4 (`PairCompiledCore.lean:579`) is realized
    with ZERO error by preparing `|0^m⟩` with `probePlusPrepWord m` (`m` gates), executing `w`,
    applying `probeYReadoutWord m` (`3 * m` gates), and measuring `stdBasisPOVM` on the `m` probes! -/
theorem compiledWeakMeasPOVM_eq_cliffordT_prep_readout {m q : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (e : (QubitVec m × d) ≃ QubitVec q) (w : List (CliffordTGate q)) (ω : MState d) :
    (compiledWeakMeasPOVM e w).measure ω =
      (probeYCliffordTPOVM m d).measure
        (mstateConj (Matrix.reindex e.symm e.symm (evalCliffordTWord w))
          (reindex_mem_unitary e (evalCliffordTWord_mem_unitary w))
          (mstateConj (evalCliffordTWord (probePlusPrepWord m))
            (evalCliffordTWord_mem_unitary _)
            (MState.pure (stdBasisKet (QubitVec m) (fun _ => 0))) ⊗ᴹ ω)) := by
  unfold compiledWeakMeasPOVM
  rw [ancillaPOVM_measure, evalCliffordTWord_probePlusPrepWord_pure, probeYCliffordTPOVM_eq_probeYPOVM]

/-- Entrywise evaluation of `countSketchBinMeasWord k`: equals `star (binMeasKet k o z)`. -/
theorem evalCliffordTWord_countSketchBinMeasWord (k : ℕ) (o z : QubitVec (4 * k)) :
    evalCliffordTWord (countSketchBinMeasWord k) o z = star (binMeasKet k o z) := by
  unfold countSketchBinMeasWord
  rw [evalCliffordTWord_pauliBasisChangeWord]
  simp only [binMeasKet, star_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs with hc
  · exact pauli1BasisMat_Y_eq_star_ketY1 (o c) (z c)
  · exact pauli1BasisMat_X_eq_star_ketX1 (o c) (z c)

/-- Concrete `(4 * k)`-qubit Clifford+T CountSketch bin-measurement POVM on `QubitVec (4 * k) × d`:
    applies `countSketchBinMeasWord k` (`10 * k` gates, `0` ancillas) and measures `stdBasisPOVM`. -/
def countSketchBinCliffordTPOVM (k : ℕ) (d : Type) [Fintype d] [DecidableEq d] :
    POVM (QubitVec (4 * k)) (QubitVec (4 * k) × d) where
  mats o :=
    (directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k)))).mats o ⊗ₖ
    (1 : HermitianMat d ℂ)
  nonneg o := by
    rw [HermitianMat.zero_le_iff]
    exact (HermitianMat.zero_le_iff.mp ((directUnitaryPOVM _ _ _).nonneg o)).kronecker Matrix.PosSemidef.one
  normalized := by
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.sum_apply,
      HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul, ← Matrix.sum_apply]
    have hnorm : (∑ o : QubitVec (4 * k),
        ((directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k)))).mats o).mat) = 1 := by
      have h := congrArg HermitianMat.mat
        (directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k)))).normalized
      simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using h
    rw [hnorm]
    by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [hz, hxy, Matrix.one_apply]

/-- Exact operator-level identity: `countSketchBinMeasWord k` + `stdBasisPOVM` yields `binMeasProj k o`. -/
theorem countSketchBinCliffordTPOVM_mats_eq_binMeasProj (k : ℕ) (o : QubitVec (4 * k)) :
    ((directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k)))).mats o).mat =
      binMeasProj k o := by
  ext z₁ z₂
  set U := evalCliffordTWord (countSketchBinMeasWord k)
  change (Uᴴ * (MState.pure (stdBasisKet (QubitVec (4 * k)) o)).m * U) z₁ z₂ =
    binMeasKet k o z₁ * star (binMeasKet k o z₂)
  rw [Matrix.mul_apply, Finset.sum_eq_single o]
  · rw [Matrix.mul_apply, Finset.sum_eq_single o]
    · simp only [Matrix.conjTranspose_apply, MState.pure_apply, stdBasisKet_apply, ↓reduceIte,
        map_one, mul_one, U, evalCliffordTWord_countSketchBinMeasWord, star_star]
    · intro w _ hw; simp [MState.pure_apply, stdBasisKet_apply, hw]
    · simp
  · intro w _ hw
    rw [Matrix.mul_apply]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun v _ => ?_) _
    simp [MState.pure_apply, stdBasisKet_apply, hw]
  · simp

/-- **Exact Clifford+T Realization of `generalSlotKraus` (`generalSlotKraus_eq_cliffordT_prep_readout`, Item 04):**
    Every Main-1 CountSketch slot Kraus operator (`CompiledCore.lean:437`) is realized with ZERO
    error on `4 * k + n` live qubits (`≤ 2 * n` when `4 * k ≤ n`, resetting & reusing the `4 * k`
    probes across all `L` slots) via `probePlusPrepWord (4 * k)` (`4 * k` gates) + `U` +
    `countSketchBinMeasWord k` (`10 * k` gates) + `stdBasisPOVM`! -/
theorem generalSlotKraus_eq_cliffordT_prep_readout {n k : ℕ}
    (U : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ)
    (o : QubitVec (4 * k)) (x y : QubitVec n) :
    generalSlotKraus U o x y =
      ∑ z_p : QubitVec (4 * k),
        evalCliffordTWord (countSketchBinMeasWord k) o z_p *
        ∑ z_in : QubitVec (4 * k),
          U (z_p, x) (z_in, y) *
          (evalCliffordTWord (probePlusPrepWord (4 * k)) *ᵥ
            (stdBasisKet (QubitVec (4 * k)) (fun _ => 0)).vec) z_in := by
  unfold generalSlotKraus
  rw [Matrix.of_apply, evalCliffordTWord_probePlusPrepWord_mulVec]
  refine Finset.sum_congr rfl fun z_p _ => ?_
  rw [evalCliffordTWord_countSketchBinMeasWord]

/-- Born-rule equivalence for CountSketch slot readout: the outcome distribution induced by
    `generalSlotKraus U o` on any mixed state `ρ` equals measuring `countSketchBinCliffordTPOVM`
    after preparing `|0^(4k)⟩` via `probePlusPrepWord (4 * k)` and applying `U`! -/
theorem generalSlotKraus_born_eq_cliffordT {n k : ℕ}
    (U : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (4 * k) × QubitVec n) ℂ)
    (ρ : MState (QubitVec n)) (o : QubitVec (4 * k)) :
    (((countSketchBinCliffordTPOVM k (QubitVec n)).measure
      (mstateConj U hU
        (mstateConj (evalCliffordTWord (probePlusPrepWord (4 * k)))
          (evalCliffordTWord_mem_unitary _)
          (MState.pure (stdBasisKet (QubitVec (4 * k)) (fun _ => 0))) ⊗ᴹ ρ)) o : ℝ) : ℂ) =
      (generalSlotKraus U o * ρ.m * (generalSlotKraus U o)ᴴ).trace := by
  rw [evalCliffordTWord_probePlusPrepWord_pure]
  have hreal : (((countSketchBinCliffordTPOVM k (QubitVec n)).measure
      (mstateConj U hU (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)) o : ℝ) : ℂ) =
      (((countSketchBinCliffordTPOVM k (QubitVec n)).mats o).mat *
        (mstateConj U hU (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).m).trace := by
    set A := (countSketchBinCliffordTPOVM k (QubitVec n)).mats o
    set S := mstateConj U hU (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)
    change (Complex.re (A.mat * S.M.mat).trace : ℂ) = (A.mat * S.M.mat).trace
    have hH : (A.mat * S.M.mat).trace.im = 0 := by
      have htr_conj : star (A.mat * S.M.mat).trace = (A.mat * S.M.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H, S.M.H, Matrix.trace_mul_comm]
      have him := congrArg Complex.im htr_conj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.ext
    · simp
    · exact hH.symm
  rw [hreal]
  have hmat : ((countSketchBinCliffordTPOVM k (QubitVec n)).mats o).mat =
      binMeasProj k o ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    change (((directUnitaryPOVM (evalCliffordTWord (countSketchBinMeasWord k))
      (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (4 * k)))).mats o).mat) ⊗ₖ
      (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = _
    rw [countSketchBinCliffordTPOVM_mats_eq_binMeasProj]
  rw [hmat, mstateConj_m]
  change ((binMeasProj k o ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
    (U * ((MState.pure (ketPlusAll (4 * k))).m ⊗ₖ ρ.m) * Uᴴ)).trace = _
  let mkLift (w : QubitVec (4 * k) → ℂ) : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec n) ℂ :=
    Matrix.of fun ⟨z, x⟩ x' => if x = x' then w z else 0
  have hlift : ∀ (w : QubitVec (4 * k) → ℂ) (A : Matrix (QubitVec n) (QubitVec n) ℂ),
      mkLift w * A * (mkLift w)ᴴ = Matrix.of (fun z₁ z₂ => w z₁ * star (w z₂)) ⊗ₖ A := by
    intro w A
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mkLift, Matrix.of_apply,
      Matrix.kroneckerMap_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      apply_ite star, star_zero, mul_ite, mul_zero]
    ring
  let P := mkLift (binMeasKet k o)
  let L := mkLift (ketPlusAll (4 * k)).vec
  have hP : P * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) * Pᴴ =
      binMeasProj k o ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) :=
    hlift (binMeasKet k o) (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
  have hpure : Matrix.of (fun z₁ z₂ => (ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂)) =
      (MState.pure (ketPlusAll (4 * k))).m := by
    ext z₁ z₂; rfl
  have hL : L * ρ.m * Lᴴ = (MState.pure (ketPlusAll (4 * k))).m ⊗ₖ ρ.m := by
    rw [← hpure]; exact hlift (ketPlusAll (4 * k)).vec ρ.m
  have hK : Pᴴ * U * L = generalSlotKraus U o := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, P, L, mkLift,
      Matrix.of_apply, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, generalSlotKraus, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  have hK_adj : Lᴴ * Uᴴ * P = (generalSlotKraus U o)ᴴ := by
    rw [← hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [← hP, ← hL]
  calc (P * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) * Pᴴ * (U * (L * ρ.m * Lᴴ) * Uᴴ)).trace
      = (P * ((Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ))).trace := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = ((Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ) * P).trace := Matrix.trace_mul_comm _ _
    _ = ((Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ * P)).trace := by simp only [Matrix.mul_assoc]
    _ = (generalSlotKraus U o * ρ.m * (generalSlotKraus U o)ᴴ).trace := by rw [hK, hK_adj]

/-- Probe-register live-qubit bound across `L` sequential CountSketch slots with reset/reuse:
    each slot reuses the same `4 * k` probe qubits alongside the `n` data qubits, keeping peak
    live qubits `4 * k + n ≤ 2 * n` (for `4 * k ≤ n`) and prep+readout Clifford+T gates
    `4 * k + 10 * k = 14 * k` per slot! -/
lemma countSketch_probe_reuse_liveQubits_le {n k : ℕ} (hk : 4 * k ≤ n) :
    4 * k + n ≤ 2 * n ∧ (probePlusPrepWord (4 * k)).length + (countSketchBinMeasWord k).length = 14 * k := by
  rw [probePlusPrepWord_length, countSketchBinMeasWord_length]
  omega

end ExactPauliRealizationProofs

end WUP.PauliTomography
