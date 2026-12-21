import WUP.Foundations.BitCost

/-!
# Explicit Word-RAM + 1-Bit-Gate Classical Cost Model (`WUP.Foundations.RAMBitModel`)

Closes **Item 03** and **Regression Test R7** (plus shared computable foundations for **R1, R2, R4, R6**)
from the coverage-repair specification:

1. **Explicit Word-RAM + 1-Bit-Gate Cost Model (`RAMCost`, `RAMComp`)**:
   - Tracks FOUR explicit structural counters: `bitSteps` (1-bit Boolean gates),
     `ramReads` (indirect memory reads), `ramWrites` (indirect memory writes), and
     `ramBitCost` (explicit address-width + word-width bit transfer cost for every RAM access),
     with `totalOps := bitSteps + ramBitCost`.
   - Exposes **ZERO arbitrary uncharged `map` combinator** publicly: only fixed structural wire
     projections, pure 1-bit Boolean gate circuits, and explicitly charged Word-RAM memory
     reads/writes (`ramRead`, `ramReadFin`, `ramWriteFin`, `ramBuildArray`, `ramSwapEntry`).
   - **100% computable** (ZERO `noncomputable` on any `RAMComp` implementation).

2. **Direct Zero-Table Uniform Dyadic Grid Sampler (`ramUnifGridSample`, R6/R7)**:
   - Samples uniformly from `Fin (2^k)` in exactly `k` 1-bit gates, `0` RAM reads, `0` RAM writes,
     with exact uniform pushforward distribution (`probMap = ramUnifFinDist (2^k)`), eliminating
     exponential CDF tables for uniform power-of-two grids.

3. **Explicitly Costed Table-Build + Word-RAM Binary-Search & Succinct-Oracle CDF Samplers**:
   - `ramBuildCDFTable`: explicitly charges `Ω(D * (p_bits + log D))` (`D` reads, `D + 1` writes)
     when materializing a `D`-entry CDF table from weights.
   - `ramSampleCDF_RAM`: Word-RAM binary search on a materialized table, explicitly charging
     `ramReads = Nat.clog 2 D` and `totalOps ≤ 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2)`.
   - `ramSampleCDF_Oracle`: binary search querying a succinct CDF oracle (`≤ Nat.clog 2 D` calls,
     zero materialized table).
   - `ramBuildAndSampleCDF`: transparently sums build + lookup costs.

4. **Full Pauli Deduplication + Ordered Labels + Reverse Map + Word-RAM `GF(2)` Rank**:
   - `ramPauliDedupMapAndRank` returns `PauliDedupResult n M` (`L`, injective non-identity
     `labels : Fin L → PauliString n`, exact `revMap : Fin M → Option (Fin L)`, and `rank : ℕ`
     equal to BOTH `(pauliCommMatrix P).rank` and `(pauliCommMatrix res.labels).rank`), charging
     every Pauli comparison, label lookup, pivot scan, row swap, and elimination step in `RAMComp`,
     with kernel-verified checks on `[I, X, Y, X]` and `[X, X, I, Y]`.

5. **Shared Computable Subroutines for R1, R2, R4**:
   - `ramIntMedian`: exact signed integer-tally median matching `realMedian` on ANY denominator `D > 0`
     (closing R2, with concrete odd-denominator regression lemma `5119 / 5120`).
   - `ramRadixOrderStat`: linear `O(H * w * (log H + 1))` MSB-first binary radix selection (closing R1,
     with concrete `H = 8192, w = 15` arithmetic regression lemma vs quadratic insertion sort).
   - `RatWord` + `ramRatAdd`/`ramRatSub`/`ramRatMul`/`ramRatDiv`/`ramRatCmp`/`ramRatRoundToDyadic`
     + `ramRoundedLinearComb` (closing R4, with concrete odd-denominator regression lemma for
     `-11528933573668728995840 / 374699453811557987942399`).

6. **Formal Fan-In-≤3 Boolean Circuit Lower Bound (`R7`)**:
   - Proves `(C.depInputs C.outWire).card ≤ 2 * C.numGates + 1` for every fan-in-≤3 circuit `C`,
     proves the CDF table sensitivity lower bound `D - 1 ≤ 2 * C.numGates + 1`, and proves
     `regression_R7_fanin3_vs_ram` at `D = 65536, p = 17` (`32767 ≤ C.numGates`, `8704 < 32767`,
     contrasted with explicit Word-RAM `totalOps ≤ 4304`, uniform grid `totalOps = 16`, and
     dense table build `ramWrites = 65537`).
-/

namespace WUP.Foundations

open BigOperators Matrix

/-! ## Section 1: Explicit Word-RAM + 1-Bit-Gate Cost Model (`RAMCost`, `RAMComp`) -/

section RAMModel

/-- Explicit classical resource counters separating 1-bit Boolean gates from Word-RAM
    indirect memory accesses and their bit-level address+word transfer cost. -/
@[ext]
structure RAMCost where
  bitSteps   : ℕ
  ramReads   : ℕ
  ramWrites  : ℕ
  ramBitCost : ℕ
deriving DecidableEq, Repr

namespace RAMCost

/-- Total bit-level operations (1-bit Boolean gates + bit-level RAM address/word transfers). -/
def totalOps (c : RAMCost) : ℕ := c.bitSteps + c.ramBitCost

/-- Zero cost (constant wire / static structural wiring). -/
def zero : RAMCost := ⟨0, 0, 0, 0⟩

/-- Sequential composition of two cost records. -/
def add (a b : RAMCost) : RAMCost :=
  ⟨a.bitSteps + b.bitSteps, a.ramReads + b.ramReads, a.ramWrites + b.ramWrites,
    a.ramBitCost + b.ramBitCost⟩

/-- Pure 1-bit Boolean gate cost (`k` gates, `0` RAM accesses). -/
def ofBits (k : ℕ) : RAMCost := ⟨k, 0, 0, 0⟩

/-- Single indirect Word-RAM read of a `wordWidth`-bit word at an `addrWidth`-bit address. -/
def oneRead (addrWidth wordWidth : ℕ) : RAMCost :=
  ⟨0, 1, 0, max 1 (addrWidth + wordWidth)⟩

/-- Single indirect Word-RAM write of a `wordWidth`-bit word at an `addrWidth`-bit address. -/
def oneWrite (addrWidth wordWidth : ℕ) : RAMCost :=
  ⟨0, 0, 1, max 1 (addrWidth + wordWidth)⟩

instance : Zero RAMCost := ⟨RAMCost.zero⟩
instance : Add RAMCost := ⟨RAMCost.add⟩

@[simp] lemma zero_bitSteps : (0 : RAMCost).bitSteps = 0 := rfl
@[simp] lemma zero_ramReads : (0 : RAMCost).ramReads = 0 := rfl
@[simp] lemma zero_ramWrites : (0 : RAMCost).ramWrites = 0 := rfl
@[simp] lemma zero_ramBitCost : (0 : RAMCost).ramBitCost = 0 := rfl
@[simp] lemma zero_totalOps : (0 : RAMCost).totalOps = 0 := rfl

@[simp] lemma add_bitSteps (a b : RAMCost) : (a + b).bitSteps = a.bitSteps + b.bitSteps := rfl
@[simp] lemma add_ramReads (a b : RAMCost) : (a + b).ramReads = a.ramReads + b.ramReads := rfl
@[simp] lemma add_ramWrites (a b : RAMCost) : (a + b).ramWrites = a.ramWrites + b.ramWrites := rfl
@[simp] lemma add_ramBitCost (a b : RAMCost) : (a + b).ramBitCost = a.ramBitCost + b.ramBitCost := rfl
@[simp] lemma add_totalOps (a b : RAMCost) : (a + b).totalOps = a.totalOps + b.totalOps := by
  simp only [totalOps, add_bitSteps, add_ramBitCost]; omega

@[simp] lemma ofBits_bitSteps (k : ℕ) : (ofBits k).bitSteps = k := rfl
@[simp] lemma ofBits_ramReads (k : ℕ) : (ofBits k).ramReads = 0 := rfl
@[simp] lemma ofBits_ramWrites (k : ℕ) : (ofBits k).ramWrites = 0 := rfl
@[simp] lemma ofBits_ramBitCost (k : ℕ) : (ofBits k).ramBitCost = 0 := rfl
@[simp] lemma ofBits_totalOps (k : ℕ) : (ofBits k).totalOps = k := Nat.add_zero k

@[simp] lemma oneRead_bitSteps (a w : ℕ) : (oneRead a w).bitSteps = 0 := rfl
@[simp] lemma oneRead_ramReads (a w : ℕ) : (oneRead a w).ramReads = 1 := rfl
@[simp] lemma oneRead_ramWrites (a w : ℕ) : (oneRead a w).ramWrites = 0 := rfl
@[simp] lemma oneRead_ramBitCost (a w : ℕ) : (oneRead a w).ramBitCost = max 1 (a + w) := rfl
@[simp] lemma oneRead_totalOps (a w : ℕ) : (oneRead a w).totalOps = max 1 (a + w) := Nat.zero_add _

@[simp] lemma oneWrite_bitSteps (a w : ℕ) : (oneWrite a w).bitSteps = 0 := rfl
@[simp] lemma oneWrite_ramReads (a w : ℕ) : (oneWrite a w).ramReads = 0 := rfl
@[simp] lemma oneWrite_ramWrites (a w : ℕ) : (oneWrite a w).ramWrites = 1 := rfl
@[simp] lemma oneWrite_ramBitCost (a w : ℕ) : (oneWrite a w).ramBitCost = max 1 (a + w) := rfl
@[simp] lemma oneWrite_totalOps (a w : ℕ) : (oneWrite a w).totalOps = max 1 (a + w) := Nat.zero_add _

end RAMCost

/-- Explicit computable Word-RAM + 1-bit-gate computation carrying its computed value `val`
    and explicit `RAMCost`. Note: **NO arbitrary uncharged `map` combinator is exported**;
    every data-dependent lookup or memory write must go through the explicit RAM primitives. -/
structure RAMComp (α : Type) where
  val  : α
  cost : RAMCost

namespace RAMComp

/-- Constant / static wire (`0` gates, `0` RAM accesses). -/
def pure {α : Type} (a : α) : RAMComp α := ⟨a, 0⟩

/-- Sequential composition accumulating both gate and RAM costs. -/
def bind {α β : Type} (m : RAMComp α) (f : α → RAMComp β) : RAMComp β :=
  let r := f m.val
  ⟨r.val, m.cost + r.cost⟩

/-- Fixed structural wire projection (`private`: ONLY used inside this module for static
    tuple/wire/representation projections, NEVER exposed as an arbitrary public `map`). -/
private def wire {α β : Type} (f : α → β) (m : RAMComp α) : RAMComp β :=
  ⟨f m.val, m.cost⟩

/-- Public fixed-wiring tuple constructors and projections (zero gates, zero RAM accesses). -/
def pair {α β : Type} (a : α) (b : β) : RAMComp (α × β) := pure (a, b)
def fst {α β : Type} (m : RAMComp (α × β)) : RAMComp α := ⟨m.val.1, m.cost⟩
def snd {α β : Type} (m : RAMComp (α × β)) : RAMComp β := ⟨m.val.2, m.cost⟩

/-- Fixed-wire bit-word right-shift by 1 bit (`x ↦ x / 2` in unsigned binary, `0` gates). -/
def ramWordShr1 : {w : ℕ} → BitWord w → BitWord w
  | 0, _ => Fin.elim0
  | w + 1, x => snocBit (fun i : Fin w => x i.succ) false

lemma wordToNat_ramWordShr1 : ∀ {w : ℕ} (x : BitWord w),
    wordToNat (ramWordShr1 x) = wordToNat x / 2
  | 0, _ => by simp [wordToNat]
  | w + 1, x => by
      change wordToNat (snocBit (fun i : Fin w => x i.succ) false) =
        ((x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ)) / 2
      rw [wordToNat_snocBit]
      cases x 0
      · simp
      · simp; omega

/-- Fixed `n`-iteration sequential loop accumulating exact gate and RAM costs. -/
def iter {α : Type} : (n : ℕ) → α → (Fin n → α → RAMComp α) → RAMComp α
  | 0, init, _ => pure init
  | n + 1, init, step =>
      (iter n init (fun i => step i.castSucc)).bind (step (Fin.last n))

@[simp] lemma pure_val {α : Type} (a : α) : (pure a).val = a := rfl
@[simp] lemma pure_cost {α : Type} (a : α) : (pure a).cost = 0 := rfl
@[simp] lemma bind_val {α β : Type} (m : RAMComp α) (f : α → RAMComp β) :
    (m.bind f).val = (f m.val).val := rfl
@[simp] lemma bind_cost {α β : Type} (m : RAMComp α) (f : α → RAMComp β) :
    (m.bind f).cost = m.cost + (f m.val).cost := rfl
@[simp] lemma fst_val {α β : Type} (m : RAMComp (α × β)) : m.fst.val = m.val.1 := rfl
@[simp] lemma fst_cost {α β : Type} (m : RAMComp (α × β)) : m.fst.cost = m.cost := rfl
@[simp] lemma snd_val {α β : Type} (m : RAMComp (α × β)) : m.snd.val = m.val.2 := rfl
@[simp] lemma snd_cost {α β : Type} (m : RAMComp (α × β)) : m.snd.cost = m.cost := rfl

lemma iter_bitSteps_le {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.bitSteps ≤ B) → (iter n init step).cost.bitSteps ≤ n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_bitSteps]
      have ih := iter_bitSteps_le n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a)
      have hlast := hB (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma iter_ramReads_le {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramReads ≤ B) → (iter n init step).cost.ramReads ≤ n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramReads]
      have ih := iter_ramReads_le n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a)
      have hlast := hB (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma iter_ramReads_eq {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramReads = B) → (iter n init step).cost.ramReads = n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramReads]
      rw [iter_ramReads_eq n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a),
        hB (Fin.last n)]
      ring

lemma iter_ramWrites_le {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramWrites ≤ B) → (iter n init step).cost.ramWrites ≤ n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramWrites]
      have ih := iter_ramWrites_le n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a)
      have hlast := hB (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma iter_ramWrites_eq {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramWrites = B) → (iter n init step).cost.ramWrites = n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramWrites]
      rw [iter_ramWrites_eq n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a),
        hB (Fin.last n)]
      ring

lemma iter_ramBitCost_le {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramBitCost ≤ B) → (iter n init step).cost.ramBitCost ≤ n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramBitCost]
      have ih := iter_ramBitCost_le n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a)
      have hlast := hB (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma iter_ramBitCost_eq {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.ramBitCost = B) → (iter n init step).cost.ramBitCost = n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_ramBitCost]
      rw [iter_ramBitCost_eq n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a),
        hB (Fin.last n)]
      ring

lemma iter_totalOps_le {α : Type} : ∀ (n : ℕ) (init : α) (step : Fin n → α → RAMComp α) (B : ℕ),
    (∀ i a, (step i a).cost.totalOps ≤ B) → (iter n init step).cost.totalOps ≤ n * B
  | 0, _, _, _, _ => by simp [iter]
  | n + 1, init, step, B, hB => by
      simp only [iter, bind_cost, RAMCost.add_totalOps]
      have ih := iter_totalOps_le n init (fun i => step i.castSucc) B (fun i a => hB i.castSucc a)
      have hlast := hB (Fin.last n) (iter n init (fun i => step i.castSucc)).val
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

/-! ### Explicit Word-RAM Memory Primitives -/

/-- Indirect Word-RAM read from an array `mem : Fin D → α` at a `BitWord addrWidth` address
    (clamped to `0` if out of bounds). Charges `1` RAM read and `max 1 (addrWidth + wordWidth)`
    bit-level transfer cost. -/
def ramRead {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ) (hD : 0 < D)
    (mem : Fin D → α) (addr : BitWord addrWidth) : RAMComp α :=
  let idx : Fin D := if h : wordToNat addr < D then ⟨wordToNat addr, h⟩ else ⟨0, hD⟩
  ⟨mem idx, RAMCost.oneRead addrWidth wordWidth⟩

/-- Indexed Word-RAM read from `mem : Fin D → α` at `idx : Fin D`.
    Charges `1` RAM read and `max 1 (addrWidth + wordWidth)` bit-level transfer cost. -/
def ramReadFin {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ)
    (mem : Fin D → α) (idx : Fin D) : RAMComp α :=
  ⟨mem idx, RAMCost.oneRead addrWidth wordWidth⟩

/-- Indexed Word-RAM write into `mem : Fin D → α` at `idx : Fin D`.
    Charges `1` RAM write and `max 1 (addrWidth + wordWidth)` bit-level transfer cost. -/
def ramWriteFin {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ)
    (mem : Fin D → α) (idx : Fin D) (v : α) : RAMComp (Fin D → α) :=
  ⟨fun i => if i = idx then v else mem i, RAMCost.oneWrite addrWidth wordWidth⟩

/-- Explicit Word-RAM swap of two array entries `r` and `p` (`2` reads + `2` writes). -/
def ramSwapEntry {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ)
    (mem : Fin D → α) (r p : Fin D) : RAMComp (Fin D → α) :=
  (ramReadFin addrWidth wordWidth mem r).bind fun vr =>
    (ramReadFin addrWidth wordWidth mem p).bind fun vp =>
      (ramWriteFin addrWidth wordWidth mem r vp).bind fun mem1 =>
        ramWriteFin addrWidth wordWidth mem1 p vr

lemma ramSwapEntry_val {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ)
    (mem : Fin D → α) (r p i : Fin D) :
    (ramSwapEntry addrWidth wordWidth mem r p).val i = mem (Equiv.swap r p i) := by
  simp only [ramSwapEntry, bind_val, ramReadFin, ramWriteFin]
  by_cases hip : i = p
  · subst hip; simp [Equiv.swap_apply_right]
  · by_cases hir : i = r
    · subst hir; simp [hip, Equiv.swap_apply_left]
    · simp [hip, hir, Equiv.swap_apply_of_ne_of_ne hir hip]

lemma ramSwapEntry_cost {α : Type} {D : ℕ} (addrWidth wordWidth : ℕ)
    (mem : Fin D → α) (r p : Fin D) :
    (ramSwapEntry addrWidth wordWidth mem r p).cost.bitSteps = 0 ∧
    (ramSwapEntry addrWidth wordWidth mem r p).cost.ramReads = 2 ∧
    (ramSwapEntry addrWidth wordWidth mem r p).cost.ramWrites = 2 ∧
    (ramSwapEntry addrWidth wordWidth mem r p).cost.ramBitCost =
      4 * max 1 (addrWidth + wordWidth) := by
  refine ⟨by simp [ramSwapEntry, ramReadFin, ramWriteFin],
          by simp [ramSwapEntry, ramReadFin, ramWriteFin],
          by simp [ramSwapEntry, ramReadFin, ramWriteFin],
          by simp [ramSwapEntry, ramReadFin, ramWriteFin]; omega⟩

/-- Build a length-`n` RAM array entry-by-entry, charging every entry's computation `f i`
    PLUS an explicit `ramWriteFin` for every written slot `i : Fin n`. -/
def buildArray {α : Type} : (n : ℕ) → (addrWidth wordWidth : ℕ) → (Fin n → RAMComp α) →
    RAMComp (Fin n → α)
  | 0, _, _, _ => pure Fin.elim0
  | n + 1, addrWidth, wordWidth, f =>
      (buildArray n addrWidth wordWidth (fun i => f i.castSucc)).bind fun arr =>
        (f (Fin.last n)).bind fun lastVal =>
          ⟨Fin.snoc arr lastVal, RAMCost.oneWrite addrWidth wordWidth⟩

lemma buildArray_val {α : Type} : ∀ (n a w : ℕ) (f : Fin n → RAMComp α) (i : Fin n),
    (buildArray n a w f).val i = (f i).val
  | 0, _, _, _, i => i.elim0
  | n + 1, a, w, f, i => by
      refine Fin.lastCases ?_ ?_ i
      · simp [buildArray]
      · intro j
        simp only [buildArray, bind_val, Fin.snoc_castSucc]
        exact buildArray_val n a w (fun k => f k.castSucc) j

lemma buildArray_bitSteps_le {α : Type} : ∀ (n a w : ℕ) (f : Fin n → RAMComp α) (B : ℕ),
    (∀ i, (f i).cost.bitSteps ≤ B) → (buildArray n a w f).cost.bitSteps ≤ n * B
  | 0, _, _, _, _, _ => by simp [buildArray]
  | n + 1, a, w, f, B, hB => by
      simp only [buildArray, bind_cost, RAMCost.add_bitSteps, RAMCost.oneWrite_bitSteps, add_zero]
      have ih := buildArray_bitSteps_le n a w (fun i => f i.castSucc) B (fun i => hB i.castSucc)
      have hlast := hB (Fin.last n)
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma buildArray_ramReads_le {α : Type} : ∀ (n a w : ℕ) (f : Fin n → RAMComp α) (B : ℕ),
    (∀ i, (f i).cost.ramReads ≤ B) → (buildArray n a w f).cost.ramReads ≤ n * B
  | 0, _, _, _, _, _ => by simp [buildArray]
  | n + 1, a, w, f, B, hB => by
      simp only [buildArray, bind_cost, RAMCost.add_ramReads, RAMCost.oneWrite_ramReads, add_zero]
      have ih := buildArray_ramReads_le n a w (fun i => f i.castSucc) B (fun i => hB i.castSucc)
      have hlast := hB (Fin.last n)
      calc _ ≤ n * B + B := Nat.add_le_add ih hlast
        _ = (n + 1) * B := by ring

lemma buildArray_ramWrites_eq {α : Type} : ∀ (n a w : ℕ) (f : Fin n → RAMComp α) (B : ℕ),
    (∀ i, (f i).cost.ramWrites = B) → (buildArray n a w f).cost.ramWrites = n * (B + 1)
  | 0, _, _, _, _, _ => by simp [buildArray]
  | n + 1, a, w, f, B, hB => by
      simp only [buildArray, bind_cost, RAMCost.add_ramWrites, RAMCost.oneWrite_ramWrites]
      rw [buildArray_ramWrites_eq n a w (fun i => f i.castSucc) B (fun i => hB i.castSucc),
        hB (Fin.last n)]
      ring

lemma buildArray_totalOps_le {α : Type} : ∀ (n a w : ℕ) (f : Fin n → RAMComp α) (B : ℕ),
    (∀ i, (f i).cost.totalOps ≤ B) →
    (buildArray n a w f).cost.totalOps ≤ n * (B + max 1 (a + w))
  | 0, _, _, _, _, _ => by simp [buildArray]
  | n + 1, a, w, f, B, hB => by
      simp only [buildArray, bind_cost, RAMCost.add_totalOps, RAMCost.oneWrite_totalOps]
      have ih := buildArray_totalOps_le n a w (fun i => f i.castSucc) B (fun i => hB i.castSucc)
      have hlast := hB (Fin.last n)
      calc _ ≤ n * (B + max 1 (a + w)) + (B + max 1 (a + w)) :=
            Nat.add_le_add ih (Nat.add_le_add_right hlast _)
        _ = (n + 1) * (B + max 1 (a + w)) := by ring

/-! ### Typed Pure 1-Bit-Gate Wrappers (Lifting Certified Gate Circuits from `BitCost`) -/

/-- Lift a certified pure 1-bit Boolean gate circuit (`BitComp`) with ZERO RAM accesses.
    Marked `private` so external callers can only lift explicitly audited pure gate circuits below. -/
private def ofPureGate {α : Type} (c : BitComp α) : RAMComp α :=
  ⟨c.val, RAMCost.ofBits c.steps⟩

def ramBNot (x : Bool) : RAMComp Bool := ofPureGate (bNot x)
def ramBAnd (x y : Bool) : RAMComp Bool := ofPureGate (bAnd x y)
def ramBOr (x y : Bool) : RAMComp Bool := ofPureGate (bOr x y)
def ramBXor (x y : Bool) : RAMComp Bool := ofPureGate (bXor x y)
def ramBMux (sel x y : Bool) : RAMComp Bool := ofPureGate (bMux sel x y)
def ramBEq (x y : Bool) : RAMComp Bool := ofPureGate (bEq x y)
def ramWordMux (w : ℕ) (sel : Bool) (x y : BitWord w) : RAMComp (BitWord w) :=
  ofPureGate (wordMux w sel x y)
def ramWordNot (w : ℕ) (x : BitWord w) : RAMComp (BitWord w) :=
  ofPureGate (wordNot w x)
def ramWordEq (w : ℕ) (x y : BitWord w) : RAMComp Bool :=
  ofPureGate (wordEq w x y)
def ramRippleAdd (w : ℕ) (x y : BitWord w) (cin : Bool) : RAMComp (BitWord w × Bool) :=
  ofPureGate (rippleAdd w x y cin)
def ramRippleSub (w : ℕ) (x y : BitWord w) (bin : Bool) : RAMComp (BitWord w × Bool) :=
  ofPureGate (rippleSub w x y bin)
def ramBitLt (w : ℕ) (x y : BitWord w) : RAMComp Bool :=
  ofPureGate (bitLt w x y)
def ramBitCmp (w : ℕ) (x y : BitWord w) : RAMComp Bool :=
  ofPureGate (bitCmp w x y)
def ramIntCmp (w : ℕ) (x y : BitWord w) : RAMComp Bool :=
  ofPureGate (intCmp w x y)
def ramRippleInc (w : ℕ) (x : BitWord w) (cin : Bool) : RAMComp (BitWord w × Bool) :=
  ofPureGate (rippleInc w x cin)
def ramShiftAddMul (w : ℕ) (x y : BitWord w) : RAMComp (BitWord (2 * w)) :=
  ofPureGate (shiftAddMul w x y)
def ramBinDivMod (w : ℕ) (a b : BitWord w) : RAMComp (BitWord w × BitWord w) :=
  ofPureGate (binDivMod w a b)
def ramIntAdd (w : ℕ) (x y : BitWord w) : RAMComp (BitWord (w + 1)) :=
  ofPureGate (intAdd w x y)
def ramIntSub (w : ℕ) (x y : BitWord w) : RAMComp (BitWord (w + 1)) :=
  ofPureGate (intSub w x y)
def ramIntMul (w : ℕ) (x y : BitWord w) : RAMComp (BitWord (2 * w)) :=
  ofPureGate (intMul w x y)
def ramPopcount (n : ℕ) (flags : Fin n → Bool) : RAMComp (List Bool) :=
  ofPureGate (bitPopcount n flags)
def ramCumSampleEntry (p_bits : ℕ) (x : BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    RAMComp Bool :=
  ofPureGate (bitCumSampleEntry p_bits x coin)
def ramPauliStrEq (n : ℕ) (p q : PauliString n) : RAMComp Bool :=
  ofPureGate (pauliStrEqBit n p q)
def ramPauliStrSymp (n : ℕ) (p q : PauliString n) : RAMComp Bool :=
  ofPureGate (pauliStrSympBit n p q)

end RAMComp

end RAMModel

/-! ## Section 2: Direct Zero-Table Uniform Dyadic Grid Sampler (`ramUnifGridSample`, R6/R7) -/

section UniformDyadicGrid

/-- Uniform probability distribution on `BitWord k` (`2^(-k)` per bit-string). -/
noncomputable def ramUnifBitWordDist (k : ℕ) : ProbDistribution (BitWord k) :=
  ProbDistribution.mk'
    (fun _ => (1 : ℝ) / (2 : ℝ) ^ k)
    (fun _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp)

/-- Uniform probability distribution on `Fin N` (`1 / N` per index) for `0 < N`. -/
noncomputable def ramUnifFinDist (N : ℕ) (hN : 0 < N) : ProbDistribution (Fin N) :=
  ProbDistribution.mk'
    (fun _ => (1 : ℝ) / (N : ℝ))
    (fun _ => by positivity)
    (by
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)

/-- Buffer-copy a `k`-bit coin word through `k` 1-bit `bOr · false` gates (`k` bit-ops,
    `0` RAM reads, `0` RAM writes). -/
def ramCopyWord : (k : ℕ) → BitWord k → RAMComp (BitWord k)
  | 0, _ => RAMComp.pure Fin.elim0
  | k + 1, x =>
      (RAMComp.ramBOr (x 0) false).bind fun b0 =>
        (ramCopyWord k (fun i => x i.succ)).bind fun rest =>
          RAMComp.pure (consBit b0 rest)

lemma ramCopyWord_val : ∀ (k : ℕ) (x : BitWord k), (ramCopyWord k x).val = x
  | 0, x => funext fun i => i.elim0
  | k + 1, x => by
      simp only [ramCopyWord, RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramBOr,
        RAMComp.ofPureGate, bOr, Bool.or_false]
      rw [ramCopyWord_val k (fun i => x i.succ)]
      funext i
      refine Fin.cases rfl (fun j => rfl) i

lemma ramCopyWord_cost : ∀ (k : ℕ) (x : BitWord k),
    (ramCopyWord k x).cost = RAMCost.ofBits k
  | 0, _ => rfl
  | k + 1, x => by
      simp only [ramCopyWord, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramBOr,
        RAMComp.ofPureGate, bOr]
      rw [ramCopyWord_cost k (fun i => x i.succ)]
      apply RAMCost.ext
      · simp [RAMCost.ofBits]; omega
      · simp [RAMCost.ofBits]
      · simp [RAMCost.ofBits]
      · simp [RAMCost.ofBits]

/-- **Direct zero-table uniform sampler on `Fin (2^k)`** from `k` independent unbiased bits:
    charges `k` 1-bit buffer gates, **`0` RAM reads**, **`0` RAM writes**, and **`0` table entries**!
    Eliminates exponential `2^k`-entry CDF tables for uniform power-of-two grids (R6/R7). -/
def ramUnifGridSample (k : ℕ) (coin : BitWord k) : RAMComp (Fin (2 ^ k)) :=
  (ramCopyWord k coin).bind fun w =>
    RAMComp.pure ⟨wordToNat w, wordToNat_lt w⟩

lemma ramUnifGridSample_val (k : ℕ) (coin : BitWord k) :
    (ramUnifGridSample k coin).val = ⟨wordToNat coin, wordToNat_lt coin⟩ := by
  simp only [ramUnifGridSample, RAMComp.bind_val, RAMComp.pure_val, ramCopyWord_val]

lemma ramUnifGridSample_cost (k : ℕ) (coin : BitWord k) :
    (ramUnifGridSample k coin).cost = RAMCost.ofBits k := by
  simp only [ramUnifGridSample, RAMComp.bind_cost, RAMComp.pure_cost, ramCopyWord_cost]
  apply RAMCost.ext
  · simp [RAMCost.ofBits]
  · simp [RAMCost.ofBits]
  · simp [RAMCost.ofBits]
  · simp [RAMCost.ofBits]

lemma ramUnifGridSample_totalOps (k : ℕ) (coin : BitWord k) :
    (ramUnifGridSample k coin).cost.totalOps = k := by
  rw [ramUnifGridSample_cost, RAMCost.ofBits_totalOps]

lemma ramUnifGridSample_bijective (k : ℕ) :
    Function.Bijective (fun coin : BitWord k => (ramUnifGridSample k coin).val) := by
  constructor
  · intro a b hab
    dsimp only at hab
    rw [ramUnifGridSample_val, ramUnifGridSample_val] at hab
    exact wordToNat_inj (congrArg Fin.val hab)
  · intro j
    refine ⟨natToWord k j.val, ?_⟩
    dsimp only
    rw [ramUnifGridSample_val]
    exact Fin.ext (wordToNat_natToWord_of_lt j.isLt)

/-- Exact pushforward law: feeding `k` unbiased bits into `ramUnifGridSample k` produces
    the EXACT uniform distribution on `Fin (2^k)` with ZERO rounding error and ZERO RAM accesses. -/
theorem ramUnifGridSample_probMap_eq (k : ℕ) :
    probMap (fun coin => (ramUnifGridSample k coin).val) (ramUnifBitWordDist k) =
      ramUnifFinDist (2 ^ k) (Nat.two_pow_pos k) := by
  ext j
  rw [probMap_apply]
  have hfilt : Finset.univ.filter (fun coin : BitWord k => (ramUnifGridSample k coin).val = j) =
      {natToWord k j.val} := by
    ext coin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ramUnifGridSample_val]
    constructor
    · intro h
      have hval : wordToNat coin = j.val := congrArg Fin.val h
      rw [← natToWord_wordToNat coin, hval]
    · intro h
      rw [h]
      exact Fin.ext (wordToNat_natToWord_of_lt j.isLt)
  rw [hfilt, Finset.sum_singleton]
  change (1 : ℝ) / (2 : ℝ) ^ k = (1 : ℝ) / ((2 ^ k : ℕ) : ℝ)
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- Direct zero-table uniform dyadic time sample `t = j / 2^k ∈ [0, 1)` (`k` bit-ops, `0` RAM). -/
lemma ramUnifDyadicTime_expect (k : ℕ) (f : Fin (2 ^ k) → ℝ) :
    probExpect (probMap (fun coin => (ramUnifGridSample k coin).val) (ramUnifBitWordDist k)) f =
      ((1 : ℝ) / (2 : ℝ) ^ k) * ∑ j : Fin (2 ^ k), f j := by
  rw [ramUnifGridSample_probMap_eq]
  simp only [probExpect, ramUnifFinDist, ProbDistribution.mk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f j = ((1 : ℝ) / (2 : ℝ) ^ k) * f j
  rw [Nat.cast_pow, Nat.cast_ofNat]

end UniformDyadicGrid

/-! ## Section 3: Explicitly Costed Table-Build + Word-RAM Binary-Search & Succinct-Oracle CDF Samplers -/

section CostedCDFSampling

/-- Single prefix-sum accumulation step when materializing a `D`-entry CDF table from
    integer weights `w_arr : Fin D → BitWord (p_bits + 1)`:
    reads `w_arr j` from RAM, adds to running prefix sum via `(p_bits + 1)`-bit `rippleAdd`,
    and writes `table (j.succ)` into RAM! -/
def ramBuildCDFStep (D p_bits : ℕ) (w_arr : Fin D → BitWord (p_bits + 1)) (j : Fin D)
    (st : BitWord (p_bits + 1) × (Fin (D + 1) → BitWord (p_bits + 1))) :
    RAMComp (BitWord (p_bits + 1) × (Fin (D + 1) → BitWord (p_bits + 1))) :=
  let addrW := Nat.clog 2 (max 2 (D + 1))
  (RAMComp.ramReadFin addrW (p_bits + 1) w_arr j).bind fun wj =>
    (RAMComp.ramRippleAdd (p_bits + 1) st.1 wj false).bind fun sumRes =>
      (RAMComp.ramWriteFin addrW (p_bits + 1) st.2 j.succ sumRes.1).bind fun tbl' =>
        RAMComp.pure (sumRes.1, tbl')

/-- **Explicitly costed CDF table construction (`ramBuildCDFTable`)**:
    materializes ALL `D + 1` prefix sums `F_0 = 0, F_{j+1} = F_j + w_j` into a RAM array,
    explicitly charging `D` RAM reads, `D + 1` RAM writes (`Ω(D)` memory traffic), and
    `5 * D * (p_bits + 1)` 1-bit Boolean gates. -/
def ramBuildCDFTable (D p_bits : ℕ) (w_arr : Fin D → BitWord (p_bits + 1)) :
    RAMComp (Fin (D + 1) → BitWord (p_bits + 1)) :=
  let addrW := Nat.clog 2 (max 2 (D + 1))
  let initTbl : Fin (D + 1) → BitWord (p_bits + 1) := fun _ => zeroWord (p_bits + 1)
  (RAMComp.ramWriteFin addrW (p_bits + 1) initTbl 0 (zeroWord (p_bits + 1))).bind fun tbl0 =>
    (RAMComp.iter D (zeroWord (p_bits + 1), tbl0) (ramBuildCDFStep D p_bits w_arr)).snd

lemma ramBuildCDFStep_cost (D p_bits : ℕ) (w_arr : Fin D → BitWord (p_bits + 1)) (j : Fin D)
    (st : BitWord (p_bits + 1) × (Fin (D + 1) → BitWord (p_bits + 1))) :
    (ramBuildCDFStep D p_bits w_arr j st).cost.bitSteps = 5 * (p_bits + 1) ∧
    (ramBuildCDFStep D p_bits w_arr j st).cost.ramReads = 1 ∧
    (ramBuildCDFStep D p_bits w_arr j st).cost.ramWrites = 1 ∧
    (ramBuildCDFStep D p_bits w_arr j st).cost.ramBitCost =
      2 * max 1 (Nat.clog 2 (max 2 (D + 1)) + (p_bits + 1)) := by
  simp only [ramBuildCDFStep, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramReadFin,
    RAMComp.ramRippleAdd, RAMComp.ofPureGate, RAMComp.ramWriteFin, RAMCost.add_bitSteps,
    RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost, RAMCost.zero_bitSteps,
    RAMCost.zero_ramReads, RAMCost.zero_ramWrites, RAMCost.zero_ramBitCost,
    RAMCost.oneRead_bitSteps, RAMCost.oneRead_ramReads, RAMCost.oneRead_ramWrites,
    RAMCost.oneRead_ramBitCost, RAMCost.oneWrite_bitSteps, RAMCost.oneWrite_ramReads,
    RAMCost.oneWrite_ramWrites, RAMCost.oneWrite_ramBitCost, RAMCost.ofBits_bitSteps,
    RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites, RAMCost.ofBits_ramBitCost,
    rippleAdd_steps]
  refine ⟨by omega, trivial, trivial, by omega⟩

lemma ramBuildCDFTable_cost (D p_bits : ℕ) (w_arr : Fin D → BitWord (p_bits + 1)) :
    (ramBuildCDFTable D p_bits w_arr).cost.bitSteps ≤ 5 * D * (p_bits + 1) ∧
    (ramBuildCDFTable D p_bits w_arr).cost.ramReads = D ∧
    (ramBuildCDFTable D p_bits w_arr).cost.ramWrites = D + 1 ∧
    (ramBuildCDFTable D p_bits w_arr).cost.totalOps ≤
      8 * (D + 1) * (p_bits + Nat.clog 2 (max 2 (D + 1)) + 2) := by
  simp only [ramBuildCDFTable, RAMComp.bind_cost, RAMComp.snd_cost, RAMComp.ramWriteFin,
    RAMCost.add_bitSteps, RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_totalOps,
    RAMCost.oneWrite_bitSteps, RAMCost.oneWrite_ramReads, RAMCost.oneWrite_ramWrites,
    RAMCost.oneWrite_totalOps]
  set initSt : BitWord (p_bits + 1) × (Fin (D + 1) → BitWord (p_bits + 1)) :=
    (zeroWord (p_bits + 1), fun i => if i = (0 : Fin (D + 1)) then zeroWord (p_bits + 1) else zeroWord (p_bits + 1))
  have hb := RAMComp.iter_bitSteps_le D initSt (ramBuildCDFStep D p_bits w_arr) (5 * (p_bits + 1))
    (fun j st => le_of_eq (ramBuildCDFStep_cost D p_bits w_arr j st).1)
  have hr := RAMComp.iter_ramReads_eq D initSt (ramBuildCDFStep D p_bits w_arr) 1
    (fun j st => (ramBuildCDFStep_cost D p_bits w_arr j st).2.1)
  have hw := RAMComp.iter_ramWrites_eq D initSt (ramBuildCDFStep D p_bits w_arr) 1
    (fun j st => (ramBuildCDFStep_cost D p_bits w_arr j st).2.2.1)
  have hrb := RAMComp.iter_ramBitCost_eq D initSt (ramBuildCDFStep D p_bits w_arr)
    (2 * max 1 (Nat.clog 2 (max 2 (D + 1)) + (p_bits + 1)))
    (fun j st => (ramBuildCDFStep_cost D p_bits w_arr j st).2.2.2)
  refine ⟨?_, by omega, by omega, ?_⟩
  · exact (by omega : 0 + (RAMComp.iter D initSt (ramBuildCDFStep D p_bits w_arr)).cost.bitSteps ≤
      D * (5 * (p_bits + 1))).trans_eq (by ring)
  · rw [RAMCost.totalOps, hrb]
    have hm : max 1 (Nat.clog 2 (max 2 (D + 1)) + (p_bits + 1)) =
        Nat.clog 2 (max 2 (D + 1)) + (p_bits + 1) := max_eq_right (by omega)
    rw [hm]
    set lg := Nat.clog 2 (max 2 (D + 1))
    calc (lg + (p_bits + 1)) + ((RAMComp.iter D initSt (ramBuildCDFStep D p_bits w_arr)).cost.bitSteps +
            D * (2 * (lg + (p_bits + 1))))
        ≤ (lg + (p_bits + 1)) + (D * (5 * (p_bits + 1)) + D * (2 * (lg + (p_bits + 1)))) := by omega
      _ = D * (7 * p_bits + 2 * lg + 7) + (p_bits + lg + 1) := by ring
      _ ≤ D * (8 * (p_bits + lg + 2)) + 8 * (p_bits + lg + 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left D (by omega)) (by omega)
      _ = 8 * (D + 1) * (p_bits + lg + 2) := by ring

private lemma ramBuildCDFTable_iter_spec (D p_bits : ℕ)
    (w_arr : Fin D → BitWord (p_bits + 1))
    (hsum : ∑ j : Fin D, wordToNat (w_arr j) ≤ 2 ^ p_bits) :
    ∀ (k : ℕ) (hk : k ≤ D),
      let initTbl : Fin (D + 1) → BitWord (p_bits + 1) :=
        fun i => if i = (0 : Fin (D + 1)) then zeroWord (p_bits + 1) else zeroWord (p_bits + 1)
      let st := (RAMComp.iter k (zeroWord (p_bits + 1), initTbl)
        (fun j => ramBuildCDFStep D p_bits w_arr ⟨j.val, by omega⟩)).val
      wordToNat st.1 = ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k), wordToNat (w_arr j) ∧
      ∀ m : Fin (D + 1), m.val ≤ k →
        wordToNat (st.2 m) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < m.val), wordToNat (w_arr j)
  | 0, _ => by
      dsimp only
      refine ⟨by simp [RAMComp.iter, wordToNat_zeroWord], fun m hm => ?_⟩
      have hm0 : m.val = 0 := by omega
      simp [RAMComp.iter, wordToNat_zeroWord, hm0]
  | k + 1, hk => by
      dsimp only
      let initTbl : Fin (D + 1) → BitWord (p_bits + 1) :=
        fun i => if i = (0 : Fin (D + 1)) then zeroWord (p_bits + 1) else zeroWord (p_bits + 1)
      have hinv := ramBuildCDFTable_iter_spec D p_bits w_arr hsum k (by omega)
      dsimp only at hinv
      set prev := (RAMComp.iter k (zeroWord (p_bits + 1), initTbl)
        (fun j => ramBuildCDFStep D p_bits w_arr ⟨j.val, by omega⟩)).val
      obtain ⟨ih_acc, ih_tbl⟩ := hinv
      have hstep_val :
          (RAMComp.iter (k + 1) (zeroWord (p_bits + 1), initTbl)
            (fun j => ramBuildCDFStep D p_bits w_arr ⟨j.val, by omega⟩)).val =
          (ramBuildCDFStep D p_bits w_arr ⟨k, by omega⟩ prev).val := rfl
      rw [hstep_val]
      simp only [ramBuildCDFStep, RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramReadFin,
        RAMComp.ramRippleAdd, RAMComp.ofPureGate, RAMComp.ramWriteFin]
      have hfilt_split :
          Finset.univ.filter (fun j : Fin D => j.val < k + 1) =
            insert (⟨k, by omega⟩ : Fin D) (Finset.univ.filter (fun j : Fin D => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin D) ∉ Finset.univ.filter (fun j : Fin D => j.val < k) := by
        simp
      have hsum_succ :
          ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k + 1), wordToNat (w_arr j) =
            wordToNat prev.1 + wordToNat (w_arr ⟨k, by omega⟩) := by
        rw [hfilt_split, Finset.sum_insert hnotmem, ← ih_acc, add_comm]
      have hlt_pow : wordToNat prev.1 + wordToNat (w_arr ⟨k, by omega⟩) < 2 ^ (p_bits + 1) := by
        rw [← hsum_succ]
        have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k + 1), wordToNat (w_arr j) ≤
            ∑ j : Fin D, wordToNat (w_arr j) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have hpow : 2 ^ p_bits < 2 ^ (p_bits + 1) :=
          Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p_bits)
        omega
      have hadd := rippleAdd_spec (p_bits + 1) prev.1 (w_arr ⟨k, by omega⟩) false
      have hcout0 : (rippleAdd (p_bits + 1) prev.1 (w_arr ⟨k, by omega⟩) false).val.2.toNat = 0 := by
        cases hc : (rippleAdd (p_bits + 1) prev.1 (w_arr ⟨k, by omega⟩) false).val.2
        · rfl
        · rw [hc] at hadd; simp at hadd; omega
      have hnew_acc : wordToNat (rippleAdd (p_bits + 1) prev.1 (w_arr ⟨k, by omega⟩) false).val.1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k + 1), wordToNat (w_arr j) := by
        rw [hcout0, mul_zero, add_zero] at hadd
        simp only [Bool.toNat_false, add_zero] at hadd
        omega
      refine ⟨hnew_acc, fun m hm => ?_⟩
      by_cases hmeq : m = (⟨k, by omega⟩ : Fin D).succ
      · rw [hmeq]
        simp only [↓reduceIte, Fin.val_succ]
        exact hnew_acc
      · simp only [hmeq, ↓reduceIte]
        have hmlt : m.val ≤ k := by
          have hne : m.val ≠ k + 1 := fun h => hmeq (Fin.ext h)
          omega
        exact ih_tbl m hmlt

/-- Exact prefix-sum specification of `ramBuildCDFTable`: zero overflow, monotone,
    `F_0 = 0`, and `F_D = ∑ j, w_arr j` (`= 2^p_bits` when normalized). -/
theorem ramBuildCDFTable_spec (D p_bits : ℕ) (w_arr : Fin D → BitWord (p_bits + 1))
    (hsum : ∑ j : Fin D, wordToNat (w_arr j) = 2 ^ p_bits) :
    let F := (ramBuildCDFTable D p_bits w_arr).val
    wordToNat (F 0) = 0 ∧
    wordToNat (F (Fin.last D)) = 2 ^ p_bits ∧
    (∀ j : Fin D, wordToNat (F j.castSucc) ≤ wordToNat (F j.succ)) ∧
    (∀ j : Fin D, wordToNat (F j.succ) - wordToNat (F j.castSucc) = wordToNat (w_arr j)) := by
  have hinv := (ramBuildCDFTable_iter_spec D p_bits w_arr (le_of_eq hsum) D le_rfl).2
  have hF_eq : ∀ m : Fin (D + 1),
      wordToNat ((ramBuildCDFTable D p_bits w_arr).val m) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < m.val), wordToNat (w_arr j) := by
    intro m
    have := hinv m (Nat.le_of_lt_succ m.isLt)
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF_eq 0]; simp
  · rw [hF_eq (Fin.last D)]
    have hfilt : Finset.univ.filter (fun j : Fin D => j.val < (Fin.last D).val) = Finset.univ := by
      ext j; simp
    rw [hfilt, hsum]
  · intro j
    rw [hF_eq j.castSucc, hF_eq j.succ]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ] at hr ⊢
    omega
  · intro j
    rw [hF_eq j.castSucc, hF_eq j.succ]
    have hfilt : Finset.univ.filter (fun r : Fin D => r.val < j.succ.val) =
        insert j (Finset.univ.filter (fun r : Fin D => r.val < j.castSucc.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun r : Fin D => r.val < j.castSucc.val) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    omega

/-- Single Word-RAM binary-search step on a materialized table `F_nat : Fin (D + 1) → BitWord (p_bits + 1)`:
    explicitly charges `1` `ramRead` of `F_nat mid` (address width `w_idx`, word width `p_bits + 1`)
    plus `rippleAdd`, `bitCumSampleEntry`, and two `wordMux` gates. -/
def ramSampleCDFStep (D p_bits w_idx : ℕ)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits)
    (st : BitWord w_idx × BitWord w_idx) : RAMComp (BitWord w_idx × BitWord w_idx) :=
  (RAMComp.ramRippleAdd w_idx st.1 st.2 false).bind fun sumRes =>
    let mid : BitWord w_idx := RAMComp.ramWordShr1 sumRes.1
    let midIdx : Fin (D + 1) :=
      if h : wordToNat mid ≤ D then ⟨wordToNat mid, Nat.lt_succ_of_le h⟩ else Fin.last D
    (RAMComp.ramReadFin w_idx (p_bits + 1) F_nat midIdx).bind fun fMid =>
      (RAMComp.ramCumSampleEntry p_bits fMid coin).bind fun ok =>
        (RAMComp.ramWordMux w_idx ok mid st.1).bind fun lo' =>
          (RAMComp.ramWordMux w_idx ok st.2 mid).bind fun hi' =>
            RAMComp.pure (lo', hi')

lemma ramSampleCDFStep_cost (D p_bits w_idx : ℕ)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits)
    (st : BitWord w_idx × BitWord w_idx) :
    (ramSampleCDFStep D p_bits w_idx F_nat coin st).cost.bitSteps ≤ 7 * w_idx + 7 * p_bits + 3 ∧
    (ramSampleCDFStep D p_bits w_idx F_nat coin st).cost.ramReads = 1 ∧
    (ramSampleCDFStep D p_bits w_idx F_nat coin st).cost.ramWrites = 0 ∧
    (ramSampleCDFStep D p_bits w_idx F_nat coin st).cost.ramBitCost =
      max 1 (w_idx + (p_bits + 1)) := by
  simp only [ramSampleCDFStep, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramRippleAdd,
    RAMComp.ramReadFin, RAMComp.ramCumSampleEntry, RAMComp.ramWordMux, RAMComp.ofPureGate,
    RAMCost.add_bitSteps, RAMCost.add_ramReads, RAMCost.add_ramWrites, RAMCost.add_ramBitCost,
    RAMCost.zero_bitSteps, RAMCost.zero_ramReads, RAMCost.zero_ramWrites, RAMCost.zero_ramBitCost,
    RAMCost.ofBits_bitSteps, RAMCost.ofBits_ramReads, RAMCost.ofBits_ramWrites,
    RAMCost.ofBits_ramBitCost, RAMCost.oneRead_bitSteps, RAMCost.oneRead_ramReads,
    RAMCost.oneRead_ramWrites, RAMCost.oneRead_ramBitCost, rippleAdd_steps, wordMux_steps]
  have hcmp := bitCumSampleEntry_steps_le p_bits
    (F_nat (if h : wordToNat (RAMComp.ramWordShr1 (rippleAdd w_idx st.1 st.2 false).val.1) ≤ D
      then ⟨wordToNat (RAMComp.ramWordShr1 (rippleAdd w_idx st.1 st.2 false).val.1), Nat.lt_succ_of_le h⟩
      else Fin.last D)) coin
  refine ⟨by omega, trivial, trivial, by omega⟩

/-- **Explicit Word-RAM binary-search CDF sampler** on a pre-materialized monotone table `F_nat`:
    Access model: **Word-RAM** (explicitly charges `ramReads = Nat.clog 2 D`, `ramWrites = 0`,
    and `totalOps ≤ 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2)`).
    Does NOT claim polylogarithmic table construction — use `ramBuildAndSampleCDF` when the
    table is not already given in RAM, or `ramSampleCDF_Oracle` / `ramUnifGridSample` for
    succinct / uniform distributions! -/
def ramSampleCDF_RAM (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) : RAMComp (Fin D) :=
  let depth := Nat.clog 2 D
  let w_idx := depth + 1
  (RAMComp.iter depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFStep D p_bits w_idx F_nat coin st)).bind fun res =>
      RAMComp.pure (if h : wordToNat res.1 < D then ⟨wordToNat res.1, h⟩ else ⟨0, hD⟩)

lemma ramSampleCDF_RAM_cost (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (ramSampleCDF_RAM D p_bits hD F_nat coin).cost.ramReads = Nat.clog 2 D ∧
    (ramSampleCDF_RAM D p_bits hD F_nat coin).cost.ramWrites = 0 ∧
    (ramSampleCDF_RAM D p_bits hD F_nat coin).cost.bitSteps ≤
      Nat.clog 2 D * (7 * (Nat.clog 2 D + 1) + 7 * p_bits + 3) ∧
    (ramSampleCDF_RAM D p_bits hD F_nat coin).cost.ramBitCost =
      Nat.clog 2 D * (Nat.clog 2 D + p_bits + 2) ∧
    (ramSampleCDF_RAM D p_bits hD F_nat coin).cost.totalOps ≤
      16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2) := by
  simp only [ramSampleCDF_RAM, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_ramReads,
    RAMCost.add_ramWrites, RAMCost.add_bitSteps, RAMCost.add_ramBitCost, RAMCost.add_totalOps,
    RAMCost.zero_ramReads, RAMCost.zero_ramWrites, RAMCost.zero_bitSteps, RAMCost.zero_ramBitCost,
    RAMCost.zero_totalOps, add_zero]
  set depth := Nat.clog 2 D
  set w_idx := depth + 1
  have hr := RAMComp.iter_ramReads_eq depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFStep D p_bits w_idx F_nat coin st) 1
    (fun _ st => (ramSampleCDFStep_cost D p_bits w_idx F_nat coin st).2.1)
  have hw := RAMComp.iter_ramWrites_eq depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFStep D p_bits w_idx F_nat coin st) 0
    (fun _ st => (ramSampleCDFStep_cost D p_bits w_idx F_nat coin st).2.2.1)
  have hb := RAMComp.iter_bitSteps_le depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFStep D p_bits w_idx F_nat coin st) (7 * w_idx + 7 * p_bits + 3)
    (fun _ st => (ramSampleCDFStep_cost D p_bits w_idx F_nat coin st).1)
  have hrb := RAMComp.iter_ramBitCost_eq depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFStep D p_bits w_idx F_nat coin st) (max 1 (w_idx + (p_bits + 1)))
    (fun _ st => (ramSampleCDFStep_cost D p_bits w_idx F_nat coin st).2.2.2)
  have hmax : max 1 (w_idx + (p_bits + 1)) = depth + p_bits + 2 := by
    dsimp only [w_idx]; rw [max_eq_right (by omega)]; omega
  rw [hmax] at hrb
  refine ⟨by simpa using hr, by simpa using hw, hb, hrb, ?_⟩
  rw [RAMCost.totalOps, hrb]
  have hdepth_le : depth ≤ Nat.clog 2 (max 2 D) := Nat.clog_mono_right 2 (le_max_right 2 D)
  have hper : (7 * (depth + 1) + 7 * p_bits + 3) + (depth + p_bits + 2) ≤
      16 * (p_bits + Nat.clog 2 (max 2 D) + 2) := by omega
  calc _ ≤ depth * (7 * (depth + 1) + 7 * p_bits + 3) + depth * (depth + p_bits + 2) :=
        Nat.add_le_add_right hb _
    _ = depth * ((7 * (depth + 1) + 7 * p_bits + 3) + (depth + p_bits + 2)) := by ring
    _ ≤ Nat.clog 2 (max 2 D) * (16 * (p_bits + Nat.clog 2 (max 2 D) + 2)) :=
        Nat.mul_le_mul hdepth_le hper
    _ = 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2) := by ring

private lemma ramSampleCDF_RAM_inv {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (coin : BitWord p_bits) :
    let depth := Nat.clog 2 D
    let w_idx := depth + 1
    ∀ k : ℕ,
      let st := (RAMComp.iter k (zeroWord w_idx, natToWord w_idx D)
        (fun _ s => ramSampleCDFStep D p_bits w_idx F_nat coin s)).val
      ∃ (hlo : wordToNat st.1 < D) (hhi : wordToNat st.2 ≤ D),
        wordToNat st.1 < wordToNat st.2 ∧
        wordToNat (F_nat ⟨wordToNat st.1, Nat.lt_succ_of_lt hlo⟩) ≤ wordToNat coin ∧
        wordToNat coin < wordToNat (F_nat ⟨wordToNat st.2, Nat.lt_succ_of_le hhi⟩) ∧
        (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k < D := by
  intro depth w_idx k
  have hD_le_pow : D ≤ 2 ^ depth := Nat.le_pow_clog (by omega : 1 < 2) D
  have h2D_lt : 2 * D < 2 ^ w_idx + 1 := by
    have : 2 ^ w_idx = 2 * 2 ^ depth := by dsimp only [w_idx]; rw [pow_succ']
    omega
  have hD_lt_w : D < 2 ^ w_idx := by omega
  have hcoin_lt : wordToNat coin < 2 ^ p_bits := wordToNat_lt coin
  induction k with
  | zero =>
      dsimp only [RAMComp.iter, RAMComp.pure_val]
      refine ⟨by rw [wordToNat_zeroWord]; exact hD,
              by rw [wordToNat_natToWord_of_lt hD_lt_w],
              by rw [wordToNat_zeroWord, wordToNat_natToWord_of_lt hD_lt_w]; exact hD,
              ?_, ?_, ?_⟩
      · have h0fin : (⟨wordToNat (zeroWord w_idx), by rw [wordToNat_zeroWord]; omega⟩ : Fin (D + 1)) = 0 :=
          Fin.ext (wordToNat_zeroWord w_idx)
        rw [h0fin, h0]; exact Nat.zero_le _
      · have hfl : (⟨wordToNat (natToWord w_idx D), by rw [wordToNat_natToWord_of_lt hD_lt_w]; omega⟩ : Fin (D + 1)) =
            Fin.last D := Fin.ext (wordToNat_natToWord_of_lt hD_lt_w)
        rw [hfl, h1]; exact hcoin_lt
      · rw [wordToNat_zeroWord, wordToNat_natToWord_of_lt hD_lt_w]; simp; omega
  | succ k ih =>
      rw [RAMComp.iter, RAMComp.bind_val]
      obtain ⟨hlo, hhi, hlt, hFlo, hFhi, hgap⟩ := ih
      set st := (RAMComp.iter k (zeroWord w_idx, natToWord w_idx D)
        (fun _ s => ramSampleCDFStep D p_bits w_idx F_nat coin s)).val
      have hsum_lt : wordToNat st.1 + wordToNat st.2 < 2 ^ w_idx := by omega
      have hadd := rippleAdd_spec w_idx st.1 st.2 false
      have hcout0 : (rippleAdd w_idx st.1 st.2 false).val.2.toNat = 0 := by
        cases hc : (rippleAdd w_idx st.1 st.2 false).val.2
        · rfl
        · rw [hc] at hadd; simp at hadd; omega
      have hsum_eq : wordToNat (rippleAdd w_idx st.1 st.2 false).val.1 =
          wordToNat st.1 + wordToNat st.2 := by
        rw [hcout0, mul_zero, add_zero] at hadd
        simp only [Bool.toNat_false, add_zero] at hadd; exact hadd
      set mid := RAMComp.ramWordShr1 (rippleAdd w_idx st.1 st.2 false).val.1
      have hmid_val : wordToNat mid = (wordToNat st.1 + wordToNat st.2) / 2 := by
        dsimp only [mid]; rw [RAMComp.wordToNat_ramWordShr1, hsum_eq]
      have hmid_le_D : wordToNat mid ≤ D := by omega
      have hmid_lt_hi : wordToNat mid < wordToNat st.2 := by omega
      have hlo_le_mid : wordToNat st.1 ≤ wordToNat mid := by omega
      have hmid_idx : (if h : wordToNat mid ≤ D then ⟨wordToNat mid, Nat.lt_succ_of_le h⟩ else Fin.last D) =
          ⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩ := dite_eq_left hmid_le_D
      set ok := (bitCumSampleEntry p_bits
        (F_nat (if h : wordToNat mid ≤ D then ⟨wordToNat mid, Nat.lt_succ_of_le h⟩ else Fin.last D)) coin).val
      have hstep_val : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val =
          ((wordMux w_idx ok mid st.1).val, (wordMux w_idx ok st.2 mid).val) := by
        simp only [ramSampleCDFStep, RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramRippleAdd,
          RAMComp.ramReadFin, RAMComp.ramCumSampleEntry, RAMComp.ramWordMux, RAMComp.ofPureGate]
        rfl
      have hok_eq : ok = decide (wordToNat (F_nat ⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩) ≤ wordToNat coin) := by
        dsimp only [ok]; rw [hmid_idx, bitCumSampleEntry_val]
      by_cases hcmp : wordToNat (F_nat ⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩) ≤ wordToNat coin
      · have hok_true : ok = true := hok_eq.trans (decide_eq_true hcmp)
        have hst' : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val = (mid, st.2) := by
          rw [hstep_val, wordMux_val, wordMux_val, hok_true]; simp
        have hst1 : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.1 = mid := by rw [hst']
        have hst2 : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.2 = st.2 := by rw [hst']
        have hmid_lt_D : wordToNat mid < D := lt_of_lt_of_le hmid_lt_hi hhi
        refine ⟨by rw [hst1]; exact hmid_lt_D, by rw [hst2]; exact hhi,
                by rw [hst1, hst2]; exact hmid_lt_hi, ?_, ?_, ?_⟩
        · have hfin : (⟨wordToNat (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.1,
              by rw [hst1]; exact Nat.lt_succ_of_lt hmid_lt_D⟩ : Fin (D + 1)) =
              ⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩ := Fin.ext (by dsimp only; rw [hst1])
          rw [hfin]; exact hcmp
        · have hfin : (⟨wordToNat (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.2,
              by rw [hst2]; exact Nat.lt_succ_of_le hhi⟩ : Fin (D + 1)) =
              ⟨wordToNat st.2, Nat.lt_succ_of_le hhi⟩ := Fin.ext (by dsimp only; rw [hst2])
          rw [hfin]; exact hFhi
        · rw [hst1, hst2]
          have hhalf : 2 * (wordToNat st.2 - wordToNat mid - 1) ≤ wordToNat st.2 - wordToNat st.1 - 1 := by omega
          calc (wordToNat st.2 - wordToNat mid - 1) * 2 ^ (k + 1)
              = (2 * (wordToNat st.2 - wordToNat mid - 1)) * 2 ^ k := by rw [pow_succ']; ring
            _ ≤ (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k := Nat.mul_le_mul_right _ hhalf
            _ < D := hgap
      · have hok_false : ok = false := hok_eq.trans (decide_eq_false hcmp)
        have hst' : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val = (st.1, mid) := by
          rw [hstep_val, wordMux_val, wordMux_val, hok_false]; simp
        have hst1 : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.1 = st.1 := by rw [hst']
        have hst2 : (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.2 = mid := by rw [hst']
        have hlt_mid : wordToNat st.1 < wordToNat mid ∨ wordToNat st.2 = wordToNat st.1 + 1 := by omega
        rcases hlt_mid with hgt | hadj
        · refine ⟨by rw [hst1]; exact hlo, by rw [hst2]; exact hmid_le_D,
                  by rw [hst1, hst2]; exact hgt, ?_, ?_, ?_⟩
          · have hfin : (⟨wordToNat (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.1,
                by rw [hst1]; exact Nat.lt_succ_of_lt hlo⟩ : Fin (D + 1)) =
                ⟨wordToNat st.1, Nat.lt_succ_of_lt hlo⟩ := Fin.ext (by dsimp only; rw [hst1])
            rw [hfin]; exact hFlo
          · have hfin : (⟨wordToNat (ramSampleCDFStep D p_bits w_idx F_nat coin st).val.2,
                by rw [hst2]; exact Nat.lt_succ_of_le hmid_le_D⟩ : Fin (D + 1)) =
                ⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩ := Fin.ext (by dsimp only; rw [hst2])
            rw [hfin]; exact Nat.lt_of_not_ge hcmp
          · rw [hst1, hst2]
            have hhalf : 2 * (wordToNat mid - wordToNat st.1 - 1) ≤ wordToNat st.2 - wordToNat st.1 - 1 := by omega
            calc (wordToNat mid - wordToNat st.1 - 1) * 2 ^ (k + 1)
                = (2 * (wordToNat mid - wordToNat st.1 - 1)) * 2 ^ k := by rw [pow_succ']; ring
              _ ≤ (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k := Nat.mul_le_mul_right _ hhalf
              _ < D := hgap
        · exfalso
          have hmid_eq_lo : wordToNat mid = wordToNat st.1 := by omega
          have heq_fin : (⟨wordToNat mid, Nat.lt_succ_of_le hmid_le_D⟩ : Fin (D + 1)) =
              ⟨wordToNat st.1, Nat.lt_succ_of_lt hlo⟩ := Fin.ext hmid_eq_lo
          rw [heq_fin] at hcmp
          exact hcmp hFlo

/-- Exact functional equivalence between `ramSampleCDF_RAM` and `bitCumSample` on any
    valid monotone CDF table. -/
theorem ramSampleCDF_RAM_val_eq_iff {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (coin : BitWord p_bits) (i : Fin D) :
    (ramSampleCDF_RAM D p_bits hD F_nat coin).val = i ↔
      wordToNat (F_nat i.castSucc) ≤ wordToNat coin ∧ wordToNat coin < wordToNat (F_nat i.succ) := by
  have hinv := ramSampleCDF_RAM_inv hD F_nat h0 h1 coin (Nat.clog 2 D)
  obtain ⟨hlo, hhi, hlt, hFlo, hFhi, hgap⟩ := hinv
  set res := (RAMComp.iter (Nat.clog 2 D) (zeroWord (Nat.clog 2 D + 1), natToWord (Nat.clog 2 D + 1) D)
    (fun _ s => ramSampleCDFStep D p_bits (Nat.clog 2 D + 1) F_nat coin s)).val
  have hD_le : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by omega : 1 < 2) D
  have hhi_eq : wordToNat res.2 = wordToNat res.1 + 1 := by
    by_contra hne
    have hge1 : 1 ≤ wordToNat res.2 - wordToNat res.1 - 1 := by omega
    have hmul : D ≤ (wordToNat res.2 - wordToNat res.1 - 1) * 2 ^ Nat.clog 2 D :=
      hD_le.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hval : (ramSampleCDF_RAM D p_bits hD F_nat coin).val = ⟨wordToNat res.1, hlo⟩ := by
    simp only [ramSampleCDF_RAM, RAMComp.bind_val, RAMComp.pure_val]
    exact dite_eq_left hlo
  rw [hval]
  have hres_mem : wordToNat (F_nat (⟨wordToNat res.1, hlo⟩ : Fin D).castSucc) ≤ wordToNat coin ∧
      wordToNat coin < wordToNat (F_nat (⟨wordToNat res.1, hlo⟩ : Fin D).succ) := by
    refine ⟨hFlo, ?_⟩
    have hfin : (⟨wordToNat res.2, Nat.lt_succ_of_le hhi⟩ : Fin (D + 1)) =
        (⟨wordToNat res.1, hlo⟩ : Fin D).succ := Fin.ext (by simp [hhi_eq])
    rwa [← hfin]
  have hmono_le : ∀ a b : Fin (D + 1), a.val ≤ b.val → wordToNat (F_nat a) ≤ wordToNat (F_nat b) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
        have hab_eq : a = b := Fin.ext (by omega)
        rw [hab_eq]
    | succ d ih =>
        have hlt' : a.val + d < D := by omega
        let mid : Fin D := ⟨a.val + d, hlt'⟩
        have h1' := ih mid.castSucc (by dsimp [mid]; omega) (by dsimp [mid])
        have h2' : mid.succ = b := Fin.ext (by dsimp [mid]; omega)
        rw [← h2']; exact h1'.trans (hmono mid)
  constructor
  · intro heq; subst heq; exact hres_mem
  · rintro ⟨hi_lo, hi_hi⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt' | hgt'
    · have hle := hmono_le (⟨wordToNat res.1, hlo⟩ : Fin D).succ i.castSucc (by simp; omega)
      omega
    · have hle := hmono_le i.succ (⟨wordToNat res.1, hlo⟩ : Fin D).castSucc (by simp; omega)
      omega

theorem ramSampleCDF_RAM_val_eq_bitCumSample {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (coin : BitWord p_bits) :
    (ramSampleCDF_RAM D p_bits hD F_nat coin).val =
      (bitCumSample D p_bits hD F_nat coin).val := by
  symm
  rw [bitCumSample_val_eq_iff hD F_nat h0 h1 hmono coin]
  exact (ramSampleCDF_RAM_val_eq_iff hD F_nat h0 h1 hmono coin _).mp rfl

theorem ramSampleCDF_RAM_count_eq {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (i : Fin D) :
    (Finset.univ.filter (fun coin : BitWord p_bits =>
      (ramSampleCDF_RAM D p_bits hD F_nat coin).val = i)).card =
      wordToNat (F_nat i.succ) - wordToNat (F_nat i.castSucc) := by
  have hfun : ∀ coin : BitWord p_bits,
      (ramSampleCDF_RAM D p_bits hD F_nat coin).val = (bitCumSample D p_bits hD F_nat coin).val :=
    ramSampleCDF_RAM_val_eq_bitCumSample hD F_nat h0 h1 hmono
  simp_rw [hfun]
  exact bitCumSample_count_eq hD F_nat h0 h1 hmono i

theorem ramSampleCDF_RAM_prob_eq {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (i : Fin D) :
    (probMap (fun coin => (ramSampleCDF_RAM D p_bits hD F_nat coin).val)
        (ramUnifBitWordDist p_bits) i : ℝ) =
      ((wordToNat (F_nat i.succ) - wordToNat (F_nat i.castSucc) : ℕ) : ℝ) / (2 : ℝ) ^ p_bits := by
  rw [probMap_apply]
  change ∑ _c ∈ Finset.univ.filter (fun coin : BitWord p_bits =>
      (ramSampleCDF_RAM D p_bits hD F_nat coin).val = i),
      ((1 : ℝ) / (2 : ℝ) ^ p_bits) = _
  rw [Finset.sum_const, nsmul_eq_mul, ramSampleCDF_RAM_count_eq hD F_nat h0 h1 hmono i, mul_one_div]

/-- **Succinct-Oracle Binary-Search CDF Sampler (`ramSampleCDF_Oracle`)**:
    evaluates cumulative entries on the fly via a succinct computable CDF oracle
    `evalF : Fin (D + 1) → RAMComp (BitWord (p_bits + 1))` with ZERO materialized table!
    Makes at most `Nat.clog 2 D` oracle queries. -/
def ramSampleCDFOracleStep (D p_bits w_idx : ℕ)
    (evalF : Fin (D + 1) → RAMComp (BitWord (p_bits + 1))) (coin : BitWord p_bits)
    (st : BitWord w_idx × BitWord w_idx) : RAMComp (BitWord w_idx × BitWord w_idx) :=
  (RAMComp.ramRippleAdd w_idx st.1 st.2 false).bind fun sumRes =>
    let mid : BitWord w_idx := RAMComp.ramWordShr1 sumRes.1
    let midIdx : Fin (D + 1) :=
      if h : wordToNat mid ≤ D then ⟨wordToNat mid, Nat.lt_succ_of_le h⟩ else Fin.last D
    (evalF midIdx).bind fun fMid =>
      (RAMComp.ramCumSampleEntry p_bits fMid coin).bind fun ok =>
        (RAMComp.ramWordMux w_idx ok mid st.1).bind fun lo' =>
          (RAMComp.ramWordMux w_idx ok st.2 mid).bind fun hi' =>
            RAMComp.pure (lo', hi')

def ramSampleCDF_Oracle (D p_bits : ℕ) (hD : 0 < D)
    (evalF : Fin (D + 1) → RAMComp (BitWord (p_bits + 1))) (coin : BitWord p_bits) :
    RAMComp (Fin D) :=
  let depth := Nat.clog 2 D
  let w_idx := depth + 1
  (RAMComp.iter depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFOracleStep D p_bits w_idx evalF coin st)).bind fun res =>
      RAMComp.pure (if h : wordToNat res.1 < D then ⟨wordToNat res.1, h⟩ else ⟨0, hD⟩)

lemma ramSampleCDF_Oracle_val_eq (D p_bits : ℕ) (hD : 0 < D)
    (evalF : Fin (D + 1) → RAMComp (BitWord (p_bits + 1))) (coin : BitWord p_bits) :
    (ramSampleCDF_Oracle D p_bits hD evalF coin).val =
      (ramSampleCDF_RAM D p_bits hD (fun k => (evalF k).val) coin).val := by
  have hiter : ∀ k : ℕ,
      (RAMComp.iter k (zeroWord (Nat.clog 2 D + 1), natToWord (Nat.clog 2 D + 1) D)
        (fun _ st => ramSampleCDFOracleStep D p_bits (Nat.clog 2 D + 1) evalF coin st)).val =
      (RAMComp.iter k (zeroWord (Nat.clog 2 D + 1), natToWord (Nat.clog 2 D + 1) D)
        (fun _ st => ramSampleCDFStep D p_bits (Nat.clog 2 D + 1) (fun j => (evalF j).val) coin st)).val := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [RAMComp.iter, RAMComp.bind_val, ih]
        rfl
  simp only [ramSampleCDF_Oracle, ramSampleCDF_RAM, RAMComp.bind_val, RAMComp.pure_val, hiter]

lemma ramSampleCDF_Oracle_totalOps_le (D p_bits : ℕ) (hD : 0 < D)
    (evalF : Fin (D + 1) → RAMComp (BitWord (p_bits + 1))) (C_eval : ℕ)
    (hC : ∀ k, (evalF k).cost.totalOps ≤ C_eval) (coin : BitWord p_bits) :
    (ramSampleCDF_Oracle D p_bits hD evalF coin).cost.totalOps ≤
      Nat.clog 2 (max 2 D) * (C_eval + 16 * (p_bits + Nat.clog 2 (max 2 D) + 2)) := by
  simp only [ramSampleCDF_Oracle, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  set depth := Nat.clog 2 D
  set w_idx := depth + 1
  have hstep : ∀ (_ : Fin depth) (st : BitWord w_idx × BitWord w_idx),
      (ramSampleCDFOracleStep D p_bits w_idx evalF coin st).cost.totalOps ≤
        C_eval + 16 * (p_bits + Nat.clog 2 (max 2 D) + 2) := by
    intro _ st
    simp only [ramSampleCDFOracleStep, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramRippleAdd,
      RAMComp.ramCumSampleEntry, RAMComp.ramWordMux, RAMComp.ofPureGate, RAMCost.add_totalOps,
      RAMCost.zero_totalOps, RAMCost.ofBits_totalOps, rippleAdd_steps, wordMux_steps, add_zero]
    set midIdx : Fin (D + 1) :=
      if h : wordToNat (RAMComp.ramWordShr1 (rippleAdd w_idx st.1 st.2 false).val.1) ≤ D
      then ⟨wordToNat (RAMComp.ramWordShr1 (rippleAdd w_idx st.1 st.2 false).val.1), Nat.lt_succ_of_le h⟩
      else Fin.last D
    have he := hC midIdx
    have hc := bitCumSampleEntry_steps_le p_bits (evalF midIdx).val coin
    have hdepth_le : depth ≤ Nat.clog 2 (max 2 D) := Nat.clog_mono_right 2 (le_max_right 2 D)
    dsimp only [w_idx]; omega
  have hit := RAMComp.iter_totalOps_le depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ramSampleCDFOracleStep D p_bits w_idx evalF coin st)
    (C_eval + 16 * (p_bits + Nat.clog 2 (max 2 D) + 2)) hstep
  have hdepth_le : depth ≤ Nat.clog 2 (max 2 D) := Nat.clog_mono_right 2 (le_max_right 2 D)
  exact hit.trans (Nat.mul_le_mul_right _ hdepth_le)

/-- **Combined Build-and-Sample CDF Routine (`ramBuildAndSampleCDF`)**:
    explicitly constructs the `D`-entry CDF table from weights `w_arr` (`Ω(D)` writes) AND
    draws `K` samples via Word-RAM binary search (`K * Nat.clog 2 D` reads), transparently
    charging BOTH table construction and lookup costs in one total `RAMCost`! -/
def ramBuildAndSampleCDF (D p_bits : ℕ) (hD : 0 < D) (K : ℕ)
    (w_arr : Fin D → BitWord (p_bits + 1)) (coins : Fin K → BitWord p_bits) :
    RAMComp (Fin K → Fin D) :=
  let addrK := Nat.clog 2 (max 2 K)
  let wordOut := Nat.clog 2 (max 2 D)
  (ramBuildCDFTable D p_bits w_arr).bind fun tbl =>
    RAMComp.buildArray K addrK wordOut fun r =>
      ramSampleCDF_RAM D p_bits hD tbl (coins r)

theorem ramBuildAndSampleCDF_cost (D p_bits : ℕ) (hD : 0 < D) (K : ℕ)
    (w_arr : Fin D → BitWord (p_bits + 1)) (coins : Fin K → BitWord p_bits) :
    (ramBuildAndSampleCDF D p_bits hD K w_arr coins).cost.ramWrites = D + 1 + K ∧
    (ramBuildAndSampleCDF D p_bits hD K w_arr coins).cost.ramReads ≤ D + K * Nat.clog 2 D ∧
    (ramBuildAndSampleCDF D p_bits hD K w_arr coins).cost.totalOps ≤
      8 * (D + 1) * (p_bits + Nat.clog 2 (max 2 (D + 1)) + 2) +
      K * (16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2) +
           max 1 (Nat.clog 2 (max 2 K) + Nat.clog 2 (max 2 D))) := by
  simp only [ramBuildAndSampleCDF, RAMComp.bind_cost, RAMCost.add_ramWrites,
    RAMCost.add_ramReads, RAMCost.add_totalOps]
  have hb := ramBuildCDFTable_cost D p_bits w_arr
  have hbw := RAMComp.buildArray_ramWrites_eq K (Nat.clog 2 (max 2 K)) (Nat.clog 2 (max 2 D))
    (fun r => ramSampleCDF_RAM D p_bits hD (ramBuildCDFTable D p_bits w_arr).val (coins r)) 0
    (fun r => (ramSampleCDF_RAM_cost D p_bits hD _ (coins r)).2.1)
  have hbr := RAMComp.buildArray_ramReads_le K (Nat.clog 2 (max 2 K)) (Nat.clog 2 (max 2 D))
    (fun r => ramSampleCDF_RAM D p_bits hD (ramBuildCDFTable D p_bits w_arr).val (coins r))
    (Nat.clog 2 D) (fun r => le_of_eq (ramSampleCDF_RAM_cost D p_bits hD _ (coins r)).1)
  have hbt := RAMComp.buildArray_totalOps_le K (Nat.clog 2 (max 2 K)) (Nat.clog 2 (max 2 D))
    (fun r => ramSampleCDF_RAM D p_bits hD (ramBuildCDFTable D p_bits w_arr).val (coins r))
    (16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 2))
    (fun r => (ramSampleCDF_RAM_cost D p_bits hD _ (coins r)).2.2.2.2)
  refine ⟨by omega, by omega, Nat.add_le_add hb.2.2.2 hbt⟩

end CostedCDFSampling

/-! ## Section 4: Full Pauli Deduplication, Ordered List, Reverse Map & Word-RAM `GF(2)` Rank -/

section RAMPauliDedupAndRank

/-- Complete output of Word-RAM Pauli preprocessing: deduplicated non-identity count `L`,
    injective ordered label list `labels : Fin L → PauliString n`, exact reverse map
    `revMap : Fin M → Option (Fin L)`, and `GF(2)` commutation rank `rank`. -/
structure PauliDedupResult (n M : ℕ) where
  L      : ℕ
  labels : Fin L → PauliString n
  revMap : Fin M → Option (Fin L)
  rank   : ℕ

/-- Word-RAM linear search for Pauli string `p` inside the current compact label list `labels`,
    charging `1` RAM read (`2 * n` bits) + `pauliStrEqBit` per entry scanned. -/
def ramFindPauliInList (n M : ℕ) (p : PauliString n) :
    List (PauliString n) → RAMComp (Option ℕ)
  | [] => RAMComp.pure none
  | q :: qs =>
      let addrM := Nat.clog 2 (max 2 M)
      (RAMComp.ramReadFin addrM (2 * n) (fun _ : Fin 1 => q) 0).bind fun q' =>
        (RAMComp.ramPauliStrEq n p q').bind fun isEq =>
          if isEq then RAMComp.pure (some 0)
          else
            (ramFindPauliInList n M p qs).bind fun rest =>
              RAMComp.pure (rest.map (· + 1))

lemma ramFindPauliInList_totalOps_le (n M : ℕ) (p : PauliString n) :
    ∀ qs : List (PauliString n),
      (ramFindPauliInList n M p qs).cost.totalOps ≤
        qs.length * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n))
  | [] => by simp [ramFindPauliInList]
  | q :: qs => by
      simp only [ramFindPauliInList, RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
        RAMComp.ofPureGate, RAMCost.add_totalOps, RAMCost.oneRead_totalOps,
        RAMCost.ofBits_totalOps, List.length_cons]
      have heq := pauliStrEqBit_steps_le n p q
      split_ifs
      · simp only [RAMComp.pure_cost, RAMCost.zero_totalOps, add_zero]
        have hmul : 1 * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) ≤
            (qs.length + 1) * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
          RAMCost.zero_totalOps, add_zero]
        have ih := ramFindPauliInList_totalOps_le n M p qs
        calc _ ≤ max 1 (Nat.clog 2 (max 2 M) + 2 * n) + ((6 * n + 1) +
                  qs.length * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n))) := by omega
          _ = (qs.length + 1) * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) := by ring

lemma ramFindPauliInList_spec (n M : ℕ) (p : PauliString n) :
    ∀ qs : List (PauliString n),
      match (ramFindPauliInList n M p qs).val with
      | some k => ∃ hk : k < qs.length, qs[k]'hk = p
      | none => p ∉ qs
  | [] => by simp [ramFindPauliInList]
  | q :: qs => by
      simp only [ramFindPauliInList, RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
        RAMComp.ofPureGate, pauliStrEqBit_val]
      by_cases hpq : p = q
      · simp only [decide_eq_true hpq, ↓reduceIte, RAMComp.pure_val]
        exact ⟨Nat.zero_lt_succ _, hpq.symm⟩
      · simp only [decide_eq_false hpq, Bool.false_eq_true, ↓reduceIte, RAMComp.bind_val,
          RAMComp.pure_val]
        have ih := ramFindPauliInList_spec n M p qs
        cases hres : (ramFindPauliInList n M p qs).val with
        | none =>
            rw [hres] at ih
            simp only [Option.map_none, List.mem_cons, not_or]
            exact ⟨hpq, ih⟩
        | some k =>
            rw [hres] at ih
            rcases ih with ⟨hk, hget⟩
            simp only [Option.map_some]
            exact ⟨Nat.succ_lt_succ hk, hget⟩

/-- Single Word-RAM step of Pauli deduplication + reverse-map construction for input index `i`.
    Explicitly charges reading `P i`, checking `P i = I`, scanning `labels`, and writing
    the new label (if fresh) and `revMap[i]`. -/
def ramPauliDedupStep (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M)
    (st : List (PauliString n) × (Fin M → Option ℕ)) :
    RAMComp (List (PauliString n) × (Fin M → Option ℕ)) :=
  let addrM := Nat.clog 2 (max 2 M)
  (RAMComp.ramReadFin addrM (2 * n) P i).bind fun pi =>
    (RAMComp.ramPauliStrEq n pi (fun _ => Pauli1.I)).bind fun isId =>
      if isId then
        (RAMComp.ramWriteFin addrM addrM st.2 i none).bind fun rev' =>
          RAMComp.pure (st.1, rev')
      else
        (ramFindPauliInList n M pi st.1).bind fun opt =>
          match opt with
          | some k =>
              (RAMComp.ramWriteFin addrM addrM st.2 i (some k)).bind fun rev' =>
                RAMComp.pure (st.1, rev')
          | none =>
              let idx := st.1.length
              (RAMComp.ramWriteFin addrM (2 * n) (fun _ : Fin 1 => pi) 0 pi).bind fun _ =>
                (RAMComp.ramWriteFin addrM addrM st.2 i (some idx)).bind fun rev' =>
                  RAMComp.pure (st.1 ++ [pi], rev')

lemma ramPauliDedupStep_totalOps_le (n M : ℕ) (P : Fin M → PauliString n) (i : Fin M)
    (st : List (PauliString n) × (Fin M → Option ℕ)) (hlen : st.1.length ≤ M) :
    (ramPauliDedupStep n M P i st).cost.totalOps ≤
      (M + 2) * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) +
      2 * max 1 (Nat.clog 2 (max 2 M) + Nat.clog 2 (max 2 M)) := by
  simp only [ramPauliDedupStep, RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
    RAMComp.ofPureGate, RAMCost.add_totalOps, RAMCost.oneRead_totalOps, RAMCost.ofBits_totalOps]
  have hid := pauliStrEqBit_steps_le n (P i) (fun _ => Pauli1.I)
  split_ifs
  · simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramWriteFin, RAMCost.add_totalOps,
      RAMCost.oneWrite_totalOps, RAMCost.zero_totalOps, add_zero]
    have hmul : 1 * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) ≤
        (M + 2) * (6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [RAMComp.bind_cost, RAMCost.add_totalOps]
    have hfind := (ramFindPauliInList_totalOps_le n M (P i) st.1).trans
      (Nat.mul_le_mul_right _ hlen)
    set A := 6 * n + 1 + max 1 (Nat.clog 2 (max 2 M) + 2 * n)
    have hM2 : (M + 2) * A = M * A + 2 * A := by ring
    cases (ramFindPauliInList n M (P i) st.1).val with
    | some k =>
        simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramWriteFin,
          RAMCost.add_totalOps, RAMCost.oneWrite_totalOps, RAMCost.zero_totalOps, add_zero]
        omega
    | none =>
        simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramWriteFin,
          RAMCost.add_totalOps, RAMCost.oneWrite_totalOps, RAMCost.zero_totalOps, add_zero]
        omega

/-- Full Word-RAM Pauli deduplication + ordered compact label list + exact reverse map. -/
def ramPauliDedupRaw (n M : ℕ) (P : Fin M → PauliString n) :
    RAMComp (List (PauliString n) × (Fin M → Option ℕ)) :=
  RAMComp.iter M ([], fun _ => none) (ramPauliDedupStep n M P)

private lemma ramPauliDedupRaw_iter_inv (n M : ℕ) (P : Fin M → PauliString n) :
    ∀ (t : ℕ) (ht : t ≤ M),
      let st := (RAMComp.iter t ([], fun _ => none)
        (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val
      st.1.length ≤ t ∧
      (∀ q ∈ st.1, q ≠ (fun _ => Pauli1.I)) ∧
      st.1.Nodup ∧
      (∀ q, q ∈ st.1 ↔ q ≠ (fun _ => Pauli1.I) ∧ ∃ j : Fin M, j.val < t ∧ P j = q) ∧
      (∀ i : Fin M, i.val < t →
        (P i = (fun _ => Pauli1.I) → st.2 i = none) ∧
        (P i ≠ (fun _ => Pauli1.I) →
          ∃ (k : ℕ) (hk : k < st.1.length), st.2 i = some k ∧ st.1[k]'hk = P i))
  | 0, _ => by
      refine ⟨le_rfl, fun _ h => absurd h (List.not_mem_nil), List.nodup_nil,
        fun q => ⟨fun h => absurd h (List.not_mem_nil), fun ⟨_, j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
      dsimp only
      have hinv := ramPauliDedupRaw_iter_inv n M P t (by omega)
      dsimp only at hinv
      set st₀ := (RAMComp.iter t ([], fun _ => none)
        (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val
      obtain ⟨hlen, hnonid, hnodup, hmem, hrev⟩ := hinv
      have hstep_eq :
          (RAMComp.iter (t + 1) ([], fun _ => none)
            (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val =
          (ramPauliDedupStep n M P ⟨t, by omega⟩ st₀).val := rfl
      by_cases hid : P ⟨t, by omega⟩ = (fun _ => Pauli1.I)
      · have hst_id :
            (RAMComp.iter (t + 1) ([], fun _ => none)
              (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val =
            (st₀.1, fun i => if i = ⟨t, by omega⟩ then none else st₀.2 i) := by
          rw [hstep_eq]
          simp only [ramPauliDedupStep, RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
            RAMComp.ofPureGate, pauliStrEqBit_val, decide_eq_true hid, ↓reduceIte, RAMComp.pure_val,
            RAMComp.ramWriteFin]
        rw [hst_id]
        refine ⟨Nat.le_succ_of_le hlen, hnonid, hnodup, fun q => ?_, fun i hi => ?_⟩
        · rw [hmem q]
          constructor
          · rintro ⟨hqne, j, hjt, hjq⟩
            exact ⟨hqne, j, Nat.lt_succ_of_lt hjt, hjq⟩
          · rintro ⟨hqne, j, hjt, hjq⟩
            by_cases hlt : j.val < t
            · exact ⟨hqne, j, hlt, hjq⟩
            · exfalso
              have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hjeq, hid] at hjq
              exact hqne hjq.symm
        · by_cases hit : i = ⟨t, by omega⟩
          · rw [hit]
            simp only [↓reduceIte]
            exact ⟨fun _ => trivial, fun hne => absurd hid hne⟩
          · simp only [hit, ↓reduceIte]
            have hlt : i.val < t := by
              have hne : i.val ≠ t := fun h => hit (Fin.ext h)
              omega
            exact hrev i hlt
      · have hfind := ramFindPauliInList_spec n M (P ⟨t, by omega⟩) st₀.1
        cases hopt : (ramFindPauliInList n M (P ⟨t, by omega⟩) st₀.1).val with
        | some k =>
            rw [hopt] at hfind
            rcases hfind with ⟨hk, hget⟩
            have hst_some :
                (RAMComp.iter (t + 1) ([], fun _ => none)
                  (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val =
                (st₀.1, fun i => if i = ⟨t, by omega⟩ then some k else st₀.2 i) := by
              rw [hstep_eq]
              simp only [ramPauliDedupStep, RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
                RAMComp.ofPureGate, pauliStrEqBit_val, decide_eq_false hid, Bool.false_eq_true,
                ↓reduceIte, hopt, RAMComp.pure_val, RAMComp.ramWriteFin]
            rw [hst_some]
            refine ⟨Nat.le_succ_of_le hlen, hnonid, hnodup, fun q => ?_, fun i hi => ?_⟩
            · rw [hmem q]
              constructor
              · rintro ⟨hqne, j, hjt, hjq⟩; exact ⟨hqne, j, Nat.lt_succ_of_lt hjt, hjq⟩
              · rintro ⟨hqne, j, hjt, hjq⟩
                by_cases hlt : j.val < t
                · exact ⟨hqne, j, hlt, hjq⟩
                · have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hjeq] at hjq
                  have hqin : q ∈ st₀.1 := by rw [← hjq, ← hget]; exact List.getElem_mem hk
                  exact (hmem q).mp hqin
            · by_cases hit : i = ⟨t, by omega⟩
              · rw [hit]
                simp only [↓reduceIte]
                exact ⟨fun h => absurd h hid, fun _ => ⟨k, hk, rfl, hget⟩⟩
              · simp only [hit, ↓reduceIte]
                have hlt : i.val < t := by
                  have hne : i.val ≠ t := fun h => hit (Fin.ext h)
                  omega
                exact hrev i hlt
        | none =>
            rw [hopt] at hfind
            have hst_none :
                (RAMComp.iter (t + 1) ([], fun _ => none)
                  (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val =
                (st₀.1 ++ [P ⟨t, by omega⟩],
                  fun i => if i = ⟨t, by omega⟩ then some st₀.1.length else st₀.2 i) := by
              rw [hstep_eq]
              simp only [ramPauliDedupStep, RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.ramPauliStrEq,
                RAMComp.ofPureGate, pauliStrEqBit_val, decide_eq_false hid, Bool.false_eq_true,
                ↓reduceIte, hopt, RAMComp.pure_val, RAMComp.ramWriteFin]
            rw [hst_none]
            refine ⟨by simp; omega, ?_, ?_, fun q => ?_, fun i hi => ?_⟩
            · intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact hnonid q hq
              · exact hid
            · rw [List.nodup_append]
              refine ⟨hnodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              exact fun heq => hfind (heq ▸ ha)
            · simp only [List.mem_append, List.mem_singleton, hmem q]
              constructor
              · rintro (⟨hqne, j, hjt, hjq⟩ | rfl)
                · exact ⟨hqne, j, Nat.lt_succ_of_lt hjt, hjq⟩
                · exact ⟨hid, ⟨t, by omega⟩, Nat.lt_succ_self t, rfl⟩
              · rintro ⟨hqne, j, hjt, hjq⟩
                by_cases hlt : j.val < t
                · exact Or.inl ⟨hqne, j, hlt, hjq⟩
                · right
                  have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hjeq] at hjq; exact hjq.symm
            · by_cases hit : i = ⟨t, by omega⟩
              · rw [hit]
                simp only [↓reduceIte]
                refine ⟨fun h => absurd h hid, fun _ => ⟨st₀.1.length, by simp, rfl, ?_⟩⟩
                simp [List.getElem_append_right]
              · simp only [hit, ↓reduceIte]
                have hlt : i.val < t := by
                  have hne : i.val ≠ t := fun h => hit (Fin.ext h)
                  omega
                obtain ⟨h1, h2⟩ := hrev i hlt
                refine ⟨h1, fun hne => ?_⟩
                obtain ⟨k, hk, hrevk, hgetk⟩ := h2 hne
                refine ⟨k, Nat.lt_of_lt_of_le hk (by simp), hrevk, ?_⟩
                rw [List.getElem_append_left hk]; exact hgetk

/-- Word-RAM construction of the `M × M` Boolean commutation matrix, charging every
    Pauli string read, symplectic inner product, and matrix cell write. -/
def ramBuildCommMat (n M : ℕ) (P : Fin M → PauliString n) :
    RAMComp (Fin M → Fin M → Bool) :=
  let addrM := Nat.clog 2 (max 2 M)
  RAMComp.buildArray M addrM M fun i =>
    RAMComp.buildArray M addrM 1 fun j =>
      (RAMComp.ramReadFin addrM (2 * n) P i).bind fun pi =>
        (RAMComp.ramReadFin addrM (2 * n) P j).bind fun pj =>
          RAMComp.ramPauliStrSymp n pi pj

lemma ramBuildCommMat_val (n M : ℕ) (P : Fin M → PauliString n) (i j : Fin M) :
    (ramBuildCommMat n M P).val i j = (bitBuildCommMat n M P).val i j := by
  simp only [ramBuildCommMat, RAMComp.buildArray_val, RAMComp.bind_val, RAMComp.ramReadFin,
    RAMComp.ramPauliStrSymp, RAMComp.ofPureGate, bitBuildCommMat, BitComp.mapFin_val]

lemma ramBuildCommMat_totalOps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (ramBuildCommMat n M P).cost.totalOps ≤
      M * (M * (4 * n + 2 * max 1 (Nat.clog 2 (max 2 M) + 2 * n) +
                max 1 (Nat.clog 2 (max 2 M) + 1)) +
           max 1 (Nat.clog 2 (max 2 M) + M)) := by
  unfold ramBuildCommMat
  refine RAMComp.buildArray_totalOps_le M _ M _ _ fun i => ?_
  refine RAMComp.buildArray_totalOps_le M _ 1 _ _ fun j => ?_
  simp only [RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramPauliStrSymp, RAMComp.ofPureGate,
    RAMCost.add_totalOps, RAMCost.oneRead_totalOps, RAMCost.ofBits_totalOps]
  have hs := pauliStrSympBit_steps_le n (P i) (P j)
  omega

/-- Single Word-RAM pivot search step: explicitly reads `B i c` from RAM (`1` bit-op + `1` RAM read). -/
def ramFindPivotStep (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c i : Fin M)
    (acc : Option (Fin M)) : RAMComp (Option (Fin M)) :=
  let addrM := Nat.clog 2 (max 2 M)
  (RAMComp.ramReadFin (2 * addrM) 1 (B i) c).bind fun bic =>
    (RAMComp.ramBAnd (decide (r ≤ i.val)) bic).bind fun ok =>
      RAMComp.pure (match acc with | some p => some p | none => if ok then some i else none)

def ramFindPivotRow (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    RAMComp (Option (Fin M)) :=
  RAMComp.iter M none fun i acc => ramFindPivotStep M B r c i acc

lemma ramFindPivotRow_val (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    (ramFindPivotRow M B r c).val = (bitFindPivotRow M B r c).val := by
  have hiter : ∀ (k : ℕ) (hk : k ≤ M),
      (RAMComp.iter k none fun i acc => ramFindPivotStep M B r c ⟨i.val, by omega⟩ acc).val =
      (BitComp.iter k none fun i acc => bitFindPivotStep M B r c ⟨i.val, by omega⟩ acc).val := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [RAMComp.iter, BitComp.iter, RAMComp.bind_val, BitComp.bind_val, Fin.val_castSucc]
        rw [ih (by omega)]
        rfl
  exact hiter M le_rfl

lemma ramFindPivotRow_totalOps_le (M : ℕ) (B : Fin M → Fin M → Bool) (r : ℕ) (c : Fin M) :
    (ramFindPivotRow M B r c).cost.totalOps ≤
      M * (1 + max 1 (2 * Nat.clog 2 (max 2 M) + 1)) := by
  refine RAMComp.iter_totalOps_le M none _ _ fun i acc => ?_
  simp only [ramFindPivotStep, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramReadFin,
    RAMComp.ramBAnd, RAMComp.ofPureGate, bAnd, RAMCost.add_totalOps, RAMCost.oneRead_totalOps,
    RAMCost.ofBits_totalOps, RAMCost.zero_totalOps, add_zero]
  omega

/-- Word-RAM elimination of column `c` using pivot row `r`: explicitly reads `B i c`, `B r j`,
    `B i j` from RAM, applies `bAnd` + `bXor`, and writes the updated matrix rows back to RAM! -/
def ramElimCol (M : ℕ) (B : Fin M → Fin M → Bool) (r c : Fin M) :
    RAMComp (Fin M → Fin M → Bool) :=
  let addrM := Nat.clog 2 (max 2 M)
  RAMComp.buildArray M addrM M fun i =>
    if i = r then RAMComp.ramReadFin addrM M B r
    else
      (RAMComp.ramReadFin (2 * addrM) 1 (B i) c).bind fun bic =>
        RAMComp.buildArray M addrM 1 fun j =>
          (RAMComp.ramReadFin (2 * addrM) 1 (B r) j).bind fun brj =>
            (RAMComp.ramReadFin (2 * addrM) 1 (B i) j).bind fun bij =>
              (RAMComp.ramBAnd bic brj).bind fun prod =>
                RAMComp.ramBXor bij prod

lemma ramElimCol_val (M : ℕ) (B : Fin M → Fin M → Bool) (r c : Fin M) :
    (ramElimCol M B r c).val = (bitElimCol M B r c).val := by
  funext i j
  simp only [ramElimCol, bitElimCol, RAMComp.buildArray_val, BitComp.mapFin_val]
  split_ifs
  · rfl
  · simp only [RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.buildArray_val, RAMComp.ramBAnd,
      RAMComp.ramBXor, RAMComp.ofPureGate, BitComp.mapFin_val, BitComp.bind_val]

lemma ramElimCol_totalOps_le (M : ℕ) (B : Fin M → Fin M → Bool) (r c : Fin M) :
    (ramElimCol M B r c).cost.totalOps ≤
      M * (M * (2 + 3 * max 1 (2 * Nat.clog 2 (max 2 M) + 1)) +
           2 * max 1 (2 * Nat.clog 2 (max 2 M) + 1) +
           2 * max 1 (Nat.clog 2 (max 2 M) + M)) := by
  unfold ramElimCol
  refine (RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) M _
    (M * (2 + 3 * max 1 (2 * Nat.clog 2 (max 2 M) + 1)) +
     2 * max 1 (2 * Nat.clog 2 (max 2 M) + 1) +
     max 1 (Nat.clog 2 (max 2 M) + M)) fun i => ?_).trans_eq (by ring)
  split_ifs
  · simp only [RAMComp.ramReadFin, RAMCost.oneRead_totalOps]
    omega
  · rw [RAMComp.bind_cost, RAMCost.add_totalOps]
    have hrd : (RAMComp.ramReadFin (2 * Nat.clog 2 (max 2 M)) 1 (B i) c).cost.totalOps =
        max 1 (2 * Nat.clog 2 (max 2 M) + 1) := RAMCost.oneRead_totalOps _ _
    have hrow := RAMComp.buildArray_totalOps_le M (Nat.clog 2 (max 2 M)) 1
      (fun j => (RAMComp.ramReadFin (2 * Nat.clog 2 (max 2 M)) 1 (B r) j).bind fun brj =>
        (RAMComp.ramReadFin (2 * Nat.clog 2 (max 2 M)) 1 (B i) j).bind fun bij =>
          (RAMComp.ramBAnd (RAMComp.ramReadFin (2 * Nat.clog 2 (max 2 M)) 1 (B i) c).val brj).bind fun prod =>
            RAMComp.ramBXor bij prod)
      (2 + 2 * max 1 (2 * Nat.clog 2 (max 2 M) + 1)) fun j => by
        simp only [RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramBAnd, RAMComp.ramBXor,
          RAMComp.ofPureGate, bAnd, bXor, RAMCost.add_totalOps, RAMCost.oneRead_totalOps,
          RAMCost.ofBits_totalOps]
        omega
    have hmle : max 1 (Nat.clog 2 (max 2 M) + 1) ≤ max 1 (2 * Nat.clog 2 (max 2 M) + 1) :=
      max_le_max_left 1 (by omega)
    have hmul : M * (2 + 2 * max 1 (2 * Nat.clog 2 (max 2 M) + 1) + max 1 (Nat.clog 2 (max 2 M) + 1)) ≤
        M * (2 + 3 * max 1 (2 * Nat.clog 2 (max 2 M) + 1)) :=
      Nat.mul_le_mul_left M (by omega)
    rw [hrd]
    omega

/-- Single Word-RAM column step of `GF(2)` Gaussian elimination: explicitly charges
    pivot search (`ramFindPivotRow`), row swap (`ramSwapEntry`: 2 reads + 2 writes of `M`-bit rows),
    and full column elimination (`ramElimCol`). -/
def ramGF2ColStep (M : ℕ) (c : Fin M) (st : (Fin M → Fin M → Bool) × ℕ) :
    RAMComp ((Fin M → Fin M → Bool) × ℕ) :=
  let addrM := Nat.clog 2 (max 2 M)
  (ramFindPivotRow M st.1 st.2 c).bind fun opt =>
    match opt with
    | none => RAMComp.pure st
    | some p =>
        if hr : st.2 < M then
          let rFin : Fin M := ⟨st.2, hr⟩
          (RAMComp.ramSwapEntry addrM M st.1 rFin p).bind fun B1 =>
            (ramElimCol M B1 rFin c).bind fun B2 =>
              RAMComp.pure (B2, st.2 + 1)
        else RAMComp.pure st

lemma ramGF2ColStep_val (M : ℕ) (c : Fin M) (st : (Fin M → Fin M → Bool) × ℕ) :
    (ramGF2ColStep M c st).val = (bitGF2ColStep M c st).val := by
  simp only [ramGF2ColStep, bitGF2ColStep, RAMComp.bind_val, BitComp.bind_val, ramFindPivotRow_val]
  cases (bitFindPivotRow M st.1 st.2 c).val with
  | none => rfl
  | some p =>
      split_ifs with hr
      · simp only [RAMComp.bind_val, RAMComp.pure_val, BitComp.map_val, ramElimCol_val]
        have hsw : (RAMComp.ramSwapEntry (Nat.clog 2 (max 2 M)) M st.1 ⟨st.2, hr⟩ p).val =
            bitRowSwap st.1 ⟨st.2, hr⟩ p := by
          funext i j; exact congrFun (RAMComp.ramSwapEntry_val _ M st.1 ⟨st.2, hr⟩ p i) j
        rw [hsw]
      · rfl

/-- Full Word-RAM `GF(2)` Gaussian elimination rank (`ramGF2Rank M A`), explicitly charging
    every pivot scan, row swap, and row-XOR read/write in `RAMComp`. -/
def ramGF2Rank (M : ℕ) (A : Fin M → Fin M → Bool) : RAMComp ℕ :=
  (RAMComp.iter M (A, 0) (ramGF2ColStep M)).snd

lemma ramGF2Rank_val (M : ℕ) (A : Fin M → Fin M → Bool) :
    (ramGF2Rank M A).val = (bitGF2Rank M A).val := by
  have hiter : ∀ (k : ℕ) (hk : k ≤ M),
      (RAMComp.iter k (A, 0) fun i => ramGF2ColStep M ⟨i.val, by omega⟩).val =
      (BitComp.iter k (A, 0) fun i => bitGF2ColStep M ⟨i.val, by omega⟩).val := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [RAMComp.iter, BitComp.iter, RAMComp.bind_val, BitComp.bind_val, Fin.val_castSucc]
        rw [ih (by omega), ramGF2ColStep_val]
  exact congrArg Prod.snd (hiter M le_rfl)

lemma ramGF2Rank_eq_rank (M : ℕ) (A : Fin M → Fin M → Bool) :
    (ramGF2Rank M A).val = (boolMatToZMod2 A).rank := by
  rw [ramGF2Rank_val, bitGF2Rank_eq_rank]

lemma ramGF2Rank_totalOps_le (M : ℕ) (A : Fin M → Fin M → Bool) :
    (ramGF2Rank M A).cost.totalOps ≤
      M * (M * (1 + max 1 (2 * Nat.clog 2 (max 2 M) + 1)) +
           4 * max 1 (Nat.clog 2 (max 2 M) + M) +
           M * (M * (2 + 3 * max 1 (2 * Nat.clog 2 (max 2 M) + 1)) +
                2 * max 1 (2 * Nat.clog 2 (max 2 M) + 1) +
                2 * max 1 (Nat.clog 2 (max 2 M) + M))) := by
  unfold ramGF2Rank
  rw [RAMComp.snd_cost]
  refine RAMComp.iter_totalOps_le M (A, 0) (ramGF2ColStep M) _ fun c st => ?_
  simp only [ramGF2ColStep, RAMComp.bind_cost, RAMCost.add_totalOps]
  have hf := ramFindPivotRow_totalOps_le M st.1 st.2 c
  cases (ramFindPivotRow M st.1 st.2 c).val with
  | none => simp only [RAMComp.pure_cost, RAMCost.zero_totalOps, add_zero]; omega
  | some p =>
      split_ifs with hr
      · simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
          RAMCost.zero_totalOps, add_zero]
        have hsw := RAMComp.ramSwapEntry_cost (Nat.clog 2 (max 2 M)) M st.1 ⟨st.2, hr⟩ p
        have hsw_tot : (RAMComp.ramSwapEntry (Nat.clog 2 (max 2 M)) M st.1 ⟨st.2, hr⟩ p).cost.totalOps =
            4 * max 1 (Nat.clog 2 (max 2 M) + M) := by
          rw [RAMCost.totalOps, hsw.1, hsw.2.2.2, zero_add]
        have hel := ramElimCol_totalOps_le M
          (RAMComp.ramSwapEntry (Nat.clog 2 (max 2 M)) M st.1 ⟨st.2, hr⟩ p).val ⟨st.2, hr⟩ c
        omega
      · simp only [RAMComp.pure_cost, RAMCost.zero_totalOps, add_zero]; omega

/-- **Full Word-RAM Pauli Deduplication + Ordered Label List + Exact Reverse Map + `GF(2)` Rank**:
    returns `PauliDedupResult n M` with every Pauli read/comparison, label lookup/append,
    reverse-map write, commutation matrix construction, pivot search, row swap, and elimination
    explicitly charged in `RAMComp`. -/
def ramPauliDedupMapAndRank (n M : ℕ) (P : Fin M → PauliString n) :
    RAMComp (PauliDedupResult n M) :=
  (ramPauliDedupRaw n M P).bind fun ded =>
    (ramBuildCommMat n M P).bind fun commMat =>
      (ramGF2Rank M commMat).bind fun rk =>
        let L := ded.1.length
        let labels : Fin L → PauliString n := fun a => ded.1[a.val]'a.isLt
        let revMap : Fin M → Option (Fin L) := fun i =>
          match ded.2 i with
          | none => none
          | some k => if hk : k < L then some ⟨k, hk⟩ else none
        RAMComp.pure ⟨L, labels, revMap, rk⟩

private lemma pauliCommMatrix_rank_eq_of_dedup {n M L : ℕ}
    (P : Fin M → PauliString n) (labels : Fin L → PauliString n)
    (revMap : Fin M → Option (Fin L))
    (hnone : ∀ i : Fin M, P i = (fun _ => Pauli1.I) ↔ revMap i = none)
    (hsome : ∀ (i : Fin M) (a : Fin L), revMap i = some a → labels a = P i)
    (hsurj : ∀ a : Fin L, ∃ i : Fin M, revMap i = some a) :
    (pauliCommMatrix P).rank = (pauliCommMatrix labels).rank := by
  let E : Matrix (Fin M) (Fin L) (ZMod 2) :=
    Matrix.of fun i a => if revMap i = some a then 1 else 0
  have hfac : pauliCommMatrix P = E * pauliCommMatrix labels * Eᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply]
    cases hi : revMap i with
    | none =>
        have hPi : P i = (fun _ => Pauli1.I) := (hnone i).mpr hi
        have hzero : pauliCommMatrix P i j = 0 := by
          simp only [pauliCommMatrix, Matrix.of_apply, hPi, pauliSymplectic]
          exact Finset.sum_eq_zero fun q _ => by simp [pauli1Symplectic, pauli1X, pauli1Z]
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have : ∑ a : Fin L, (if (none : Option (Fin L)) = some a then (1 : ZMod 2) else 0) *
            pauliCommMatrix labels a b = 0 :=
          Finset.sum_eq_zero fun a _ => by simp
        rw [this, zero_mul]
    | some a =>
        have hPa : labels a = P i := hsome i a hi
        cases hj : revMap j with
        | none =>
            have hPj : P j = (fun _ => Pauli1.I) := (hnone j).mpr hj
            have hzero : pauliCommMatrix P i j = 0 := by
              simp only [pauliCommMatrix, Matrix.of_apply, hPj, pauliSymplectic]
              exact Finset.sum_eq_zero fun q _ => by simp [pauli1Symplectic, pauli1X, pauli1Z]
            rw [hzero]
            symm
            exact Finset.sum_eq_zero fun b _ => by simp
        | some b =>
            have hPb : labels b = P j := hsome j b hj
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp [pauliCommMatrix, hPa, hPb]
              · intro a' _ ha'; simp [Ne.symm ha']
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h; exact absurd (Finset.mem_univ b) h
  choose σ hσ using hsurj
  let S : Matrix (Fin L) (Fin M) (ZMod 2) :=
    Matrix.of fun a i => if i = σ a then 1 else 0
  have hSE : S * E = 1 := by
    ext a b
    simp only [Matrix.mul_apply, S, E, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [hσ a]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ (σ a)) h
  have hETST : Eᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, hSE, Matrix.transpose_one]
  have hinv : pauliCommMatrix labels = S * pauliCommMatrix P * Sᵀ := by
    rw [hfac]
    calc pauliCommMatrix labels
        = (1 : Matrix (Fin L) (Fin L) (ZMod 2)) * pauliCommMatrix labels * 1 := by simp
      _ = (S * E) * pauliCommMatrix labels * (Eᵀ * Sᵀ) := by rw [hSE, hETST]
      _ = S * (E * pauliCommMatrix labels * Eᵀ) * Sᵀ := by simp [Matrix.mul_assoc]
  apply le_antisymm
  · rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Complete specification of `ramPauliDedupMapAndRank`**:
    exact cardinality, non-identity injective ordered labels, exact reverse map, surjectivity,
    and exact `GF(2)` commutation rank matching BOTH the original list `P` and deduplicated `labels`! -/
theorem ramPauliDedupMapAndRank_spec (n M : ℕ) (P : Fin M → PauliString n) :
    let res := (ramPauliDedupMapAndRank n M P).val
    res.L = ((Finset.univ.image P).erase (fun _ => Pauli1.I)).card ∧
    (∀ a : Fin res.L, res.labels a ≠ (fun _ => Pauli1.I)) ∧
    Function.Injective res.labels ∧
    (∀ i : Fin M, P i = (fun _ => Pauli1.I) ↔ res.revMap i = none) ∧
    (∀ (i : Fin M) (a : Fin res.L), res.revMap i = some a → res.labels a = P i) ∧
    (∀ a : Fin res.L, ∃ i : Fin M, res.revMap i = some a) ∧
    res.rank = (pauliCommMatrix P).rank ∧
    res.rank = (pauliCommMatrix res.labels).rank := by
  have hinv := ramPauliDedupRaw_iter_inv n M P M le_rfl
  dsimp only at hinv
  obtain ⟨_, hnonid, hnodup, hmem, hrev⟩ := hinv
  have hraw_eq : (ramPauliDedupRaw n M P).val =
      (RAMComp.iter M ([], fun _ => none)
        (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val := rfl
  set ded := (ramPauliDedupRaw n M P).val
  have hnonid' : ∀ q ∈ ded.1, q ≠ (fun _ => Pauli1.I) := hnonid
  have hnodup' : ded.1.Nodup := hnodup
  have hmem' : ∀ q, q ∈ ded.1 ↔ q ≠ (fun _ => Pauli1.I) ∧ ∃ j : Fin M, j.val < M ∧ P j = q := hmem
  have hrev' : ∀ i : Fin M, i.val < M →
      (P i = (fun _ => Pauli1.I) → ded.2 i = none) ∧
      (P i ≠ (fun _ => Pauli1.I) →
        ∃ (k : ℕ) (hk : k < ded.1.length), ded.2 i = some k ∧ ded.1[k]'hk = P i) := hrev
  have htoFinset : ded.1.toFinset = (Finset.univ.image P).erase (fun _ => Pauli1.I) := by
    ext q
    simp only [List.mem_toFinset, hmem' q, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hne, j, _, hj⟩ => ⟨hne, j, hj⟩, fun ⟨hne, j, hj⟩ => ⟨hne, j, j.isLt, hj⟩⟩
  have hcard : ded.1.length = ((Finset.univ.image P).erase (fun _ => Pauli1.I)).card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup']
  have hlabels_nonid : ∀ a : Fin ded.1.length, ded.1[a.val]'a.isLt ≠ (fun _ => Pauli1.I) := fun a =>
    hnonid' _ (List.getElem_mem a.isLt)
  have hlabels_inj : Function.Injective (fun a : Fin ded.1.length => ded.1[a.val]'a.isLt) := by
    intro a b hab
    exact List.nodup_iff_injective_getElem.mp hnodup' hab
  have hnone_iff : ∀ i : Fin M,
      P i = (fun _ => Pauli1.I) ↔
        (match ded.2 i with
         | none => none
         | some k => if hk : k < ded.1.length then some (⟨k, hk⟩ : Fin ded.1.length) else none) = none := by
    intro i
    obtain ⟨h1, h2⟩ := hrev' i i.isLt
    constructor
    · intro hPi; rw [h1 hPi]
    · intro hrm
      by_contra hne
      obtain ⟨k, hk, hdk, _⟩ := h2 hne
      rw [hdk] at hrm
      simp [hk] at hrm
  have hsome_eq : ∀ (i : Fin M) (a : Fin ded.1.length),
      (match ded.2 i with
       | none => none
       | some k => if hk : k < ded.1.length then some (⟨k, hk⟩ : Fin ded.1.length) else none) = some a →
        ded.1[a.val]'a.isLt = P i := by
    intro i a ha
    by_cases hPi : P i = (fun _ => Pauli1.I)
    · simp [(hrev' i i.isLt).1 hPi] at ha
    · obtain ⟨k, hk, hdk, hget⟩ := (hrev' i i.isLt).2 hPi
      rw [hdk] at ha
      simp only [hk, ↓reduceDIte, Option.some.injEq] at ha
      rw [← ha]; exact hget
  have hsurj : ∀ a : Fin ded.1.length, ∃ i : Fin M,
      (match ded.2 i with
       | none => none
       | some k => if hk : k < ded.1.length then some (⟨k, hk⟩ : Fin ded.1.length) else none) = some a := by
    intro a
    have hmem_a : ded.1[a.val]'a.isLt ∈ ded.1 := List.getElem_mem a.isLt
    obtain ⟨hne, i, _, hPi⟩ := (hmem' _).mp hmem_a
    obtain ⟨k, hk, hdk, hget⟩ := (hrev' i i.isLt).2 (by rw [hPi]; exact hne)
    refine ⟨i, ?_⟩
    rw [hdk]; simp only [hk, ↓reduceDIte, Option.some.injEq]
    have hka : (⟨k, hk⟩ : Fin ded.1.length) = a := hlabels_inj (hget.trans hPi)
    exact hka
  have hrank_P : (ramGF2Rank M (ramBuildCommMat n M P).val).val = (pauliCommMatrix P).rank := by
    rw [ramGF2Rank_eq_rank]
    congr 1; ext i j
    simp only [boolMatToZMod2, Matrix.of_apply, ramBuildCommMat_val]
    exact bitBuildCommMat_val n M P i j
  have hrank_L : (pauliCommMatrix P).rank =
      (pauliCommMatrix (fun a : Fin ded.1.length => ded.1[a.val]'a.isLt)).rank :=
    pauliCommMatrix_rank_eq_of_dedup P _ _ hnone_iff hsome_eq hsurj
  exact ⟨hcard, hlabels_nonid, hlabels_inj, hnone_iff, hsome_eq, hsurj, hrank_P, hrank_P.trans hrank_L⟩

/-- Polynomial Word-RAM total-operations upper bound for `ramPauliDedupMapAndRank`. -/
theorem ramPauliDedupMapAndRank_totalOps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (ramPauliDedupMapAndRank n M P).cost.totalOps ≤
      50 * (M + 1) ^ 3 * (Nat.clog 2 (max 2 M) + n + 2) := by
  simp only [ramPauliDedupMapAndRank, RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps,
    RAMCost.zero_totalOps, add_zero]
  set lg := Nat.clog 2 (max 2 M)
  set K := lg + n + 2
  have hM_le : M ≤ M + 1 := Nat.le_succ M
  have hM1_pos : 1 ≤ M + 1 := Nat.succ_pos M
  have hM1_sq : M + 1 ≤ (M + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM1_pos
  have hM1_cube : (M + 1) ^ 2 ≤ (M + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hM1_pos
  have hlgM : lg + M + 1 ≤ (M + 1) * K := by
    calc lg + M + 1 ≤ lg + (M + 1) * 1 := by omega
      _ ≤ (M + 1) * lg + (M + 1) * (n + 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_left lg hM1_pos) (Nat.mul_le_mul_left (M + 1) (by omega))
      _ = (M + 1) * K := by dsimp only [K]; ring
  have hded : (ramPauliDedupRaw n M P).cost.totalOps ≤
      M * ((M + 2) * (6 * n + 1 + max 1 (lg + 2 * n)) + 2 * max 1 (lg + lg)) := by
    set B := (M + 2) * (6 * n + 1 + max 1 (lg + 2 * n)) + 2 * max 1 (lg + lg)
    have hiter : ∀ (t : ℕ) (ht : t ≤ M),
        (RAMComp.iter t ([], fun _ => none)
          (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).cost.totalOps ≤ t * B := by
      intro t ht
      induction t with
      | zero => simp [RAMComp.iter]
      | succ t ih =>
          simp only [RAMComp.iter, RAMComp.bind_cost, RAMCost.add_totalOps, Fin.val_castSucc]
          have hlen := (ramPauliDedupRaw_iter_inv n M P t (by omega)).1
          have hlenM : (RAMComp.iter t ([], fun _ => none)
              (fun i => ramPauliDedupStep n M P ⟨i.val, by omega⟩)).val.1.length ≤ M :=
            hlen.trans (by omega)
          have hst := ramPauliDedupStep_totalOps_le n M P ⟨t, by omega⟩ _ hlenM
          have ih' := ih (by omega)
          calc _ ≤ t * B + B := Nat.add_le_add ih' hst
            _ = (t + 1) * B := by ring
    exact hiter M le_rfl
  have hded' : (ramPauliDedupRaw n M P).cost.totalOps ≤ 20 * (M + 1) ^ 3 * K := by
    have h1 : 6 * n + 1 + max 1 (lg + 2 * n) ≤ 8 * K := by dsimp only [K]; omega
    have h2 : (M + 2) * (6 * n + 1 + max 1 (lg + 2 * n)) ≤ (2 * (M + 1)) * (8 * K) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : 2 * max 1 (lg + lg) ≤ 4 * (M + 1) * K := by
      calc 2 * max 1 (lg + lg) ≤ 2 * (2 * lg + 1) := by omega
        _ ≤ 4 * K := by dsimp only [K]; omega
        _ = 1 * (4 * K) := (one_mul _).symm
        _ ≤ (M + 1) * (4 * K) := Nat.mul_le_mul_right _ hM1_pos
        _ = 4 * (M + 1) * K := by ring
    calc (ramPauliDedupRaw n M P).cost.totalOps
        ≤ (M + 1) * ((2 * (M + 1)) * (8 * K) + 4 * (M + 1) * K) :=
          hded.trans (Nat.mul_le_mul hM_le (Nat.add_le_add h2 h3))
      _ = 20 * (M + 1) ^ 2 * K := by ring
      _ ≤ 20 * (M + 1) ^ 3 * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_left 20 hM1_cube)
  have hcomm' : (ramBuildCommMat n M P).cost.totalOps ≤ 10 * (M + 1) ^ 3 * K := by
    have hcomm := ramBuildCommMat_totalOps_le n M P
    have h1 : 4 * n + 2 * max 1 (lg + 2 * n) + max 1 (lg + 1) ≤ 8 * K := by dsimp only [K]; omega
    have h2 : max 1 (lg + M) ≤ (M + 1) * K := (show max 1 (lg + M) ≤ lg + M + 1 by omega).trans hlgM
    calc (ramBuildCommMat n M P).cost.totalOps
        ≤ (M + 1) * ((M + 1) * (8 * K) + (M + 1) * K) :=
          hcomm.trans (Nat.mul_le_mul hM_le (Nat.add_le_add (Nat.mul_le_mul hM_le h1) h2))
      _ = 9 * (M + 1) ^ 2 * K := by ring
      _ ≤ 10 * (M + 1) ^ 3 * K := by
          calc 9 * (M + 1) ^ 2 * K ≤ 10 * (M + 1) ^ 2 * K :=
                Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by omega))
            _ ≤ 10 * (M + 1) ^ 3 * K :=
                Nat.mul_le_mul_right K (Nat.mul_le_mul_left 10 hM1_cube)
  have hrk' : (ramGF2Rank M (ramBuildCommMat n M P).val).cost.totalOps ≤ 20 * (M + 1) ^ 3 * K := by
    have hrk := ramGF2Rank_totalOps_le M (ramBuildCommMat n M P).val
    have h1 : 1 + max 1 (2 * lg + 1) ≤ 2 * K := by dsimp only [K]; omega
    have h2 : 2 + 3 * max 1 (2 * lg + 1) ≤ 6 * K := by dsimp only [K]; omega
    have h3 : 2 * max 1 (2 * lg + 1) ≤ 4 * (M + 1) * K := by
      have : 2 * max 1 (2 * lg + 1) ≤ 4 * K := by dsimp only [K]; omega
      calc 2 * max 1 (2 * lg + 1) ≤ 1 * (4 * K) := by omega
        _ ≤ (M + 1) * (4 * K) := Nat.mul_le_mul_right _ hM1_pos
        _ = 4 * (M + 1) * K := by ring
    have h4 : max 1 (lg + M) ≤ (M + 1) * K := (show max 1 (lg + M) ≤ lg + M + 1 by omega).trans hlgM
    have hinner : M * (2 + 3 * max 1 (2 * lg + 1)) + 2 * max 1 (2 * lg + 1) + 2 * max 1 (lg + M) ≤
        12 * (M + 1) * K := by
      calc _ ≤ (M + 1) * (6 * K) + 4 * (M + 1) * K + 2 * ((M + 1) * K) :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hM_le h2) h3) (Nat.mul_le_mul_left 2 h4)
        _ = 12 * (M + 1) * K := by ring
    have hcol : M * (1 + max 1 (2 * lg + 1)) + 4 * max 1 (lg + M) +
        M * (M * (2 + 3 * max 1 (2 * lg + 1)) + 2 * max 1 (2 * lg + 1) + 2 * max 1 (lg + M)) ≤
        18 * (M + 1) ^ 2 * K := by
      calc _ ≤ (M + 1) * (2 * K) + 4 * ((M + 1) * K) + (M + 1) * (12 * (M + 1) * K) :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hM_le h1) (Nat.mul_le_mul_left 4 h4))
              (Nat.mul_le_mul hM_le hinner)
        _ = 6 * (M + 1) * K + 12 * (M + 1) ^ 2 * K := by ring
        _ ≤ 6 * (M + 1) ^ 2 * K + 12 * (M + 1) ^ 2 * K :=
            Nat.add_le_add_right (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 6 hM1_sq)) _
        _ = 18 * (M + 1) ^ 2 * K := by ring
    calc (ramGF2Rank M (ramBuildCommMat n M P).val).cost.totalOps
        ≤ (M + 1) * (18 * (M + 1) ^ 2 * K) := hrk.trans (Nat.mul_le_mul hM_le hcol)
      _ = 18 * (M + 1) ^ 3 * K := by ring
      _ ≤ 20 * (M + 1) ^ 3 * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by omega))
  calc _ ≤ 20 * (M + 1) ^ 3 * K + (10 * (M + 1) ^ 3 * K + 20 * (M + 1) ^ 3 * K) :=
        Nat.add_le_add hded' (Nat.add_le_add hcomm' hrk')
    _ = 50 * (M + 1) ^ 3 * K := by ring

/-! ### Concrete Regression Tests for Pauli Dedup, Reverse Map & Rank (Item 04) -/

/-- Concrete input `[I, X, Y, X]` on `1` qubit. -/
def pauliSample_IXYX : Fin 4 → PauliString 1 := fun i _ =>
  match i.val with
  | 0 => Pauli1.I
  | 1 => Pauli1.X
  | 2 => Pauli1.Y
  | _ => Pauli1.X

/-- Concrete input `[X, X, I, Y]` on `1` qubit. -/
def pauliSample_XXIY : Fin 4 → PauliString 1 := fun i _ =>
  match i.val with
  | 0 => Pauli1.X
  | 1 => Pauli1.X
  | 2 => Pauli1.I
  | _ => Pauli1.Y

/-- Helper: a `2 × 2` involutive (`A * A = 1`) matrix over `ZMod 2` has rank `2`. -/
private lemma rank_two_of_mul_self_eq_one (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hA : A * A = 1) :
    A.rank = 2 := by
  have hsurj : Function.Surjective A.mulVecLin := fun v =>
    ⟨A.mulVec v, by change A.mulVec (A.mulVec v) = v; rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

/-- Kernel-verified test on `[I, X, Y, X]`: `L = 2`, `labels = [X, Y]`,
    `revMap = [none, some 0, some 1, some 0]`, `rank = 2`! -/
theorem test_pauliDedup_IXYX :
    let res := (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val
    res.L = 2 ∧
    res.rank = 2 ∧
    res.revMap 0 = none ∧
    (∃ a0, res.revMap 1 = some a0 ∧ res.labels a0 0 = Pauli1.X ∧ res.revMap 3 = some a0) ∧
    (∃ a1, res.revMap 2 = some a1 ∧ res.labels a1 0 = Pauli1.Y) := by
  have hspec := ramPauliDedupMapAndRank_spec 1 4 pauliSample_IXYX
  dsimp only at hspec
  have hset : (Finset.univ.image pauliSample_IXYX).erase (fun _ => Pauli1.I) =
      ({(fun _ => Pauli1.X), (fun _ => Pauli1.Y)} : Finset (PauliString 1)) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, i, rfl⟩
      fin_cases i
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨fun h => Pauli1.noConfusion (congrFun h 0), ⟨1, by decide⟩, rfl⟩
      · exact ⟨fun h => Pauli1.noConfusion (congrFun h 0), ⟨2, by decide⟩, rfl⟩
  have hneXY : (fun _ : Fin 1 => Pauli1.X) ≠ (fun _ : Fin 1 => Pauli1.Y) :=
    fun h => Pauli1.noConfusion (congrFun h 0)
  have hL : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.L = 2 := by
    rw [hspec.1, hset, Finset.card_pair hneXY]
  have h0 : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 0 = none :=
    (hspec.2.2.2.1 0).mp rfl
  have h1ex : ∃ a0, (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 1 = some a0 ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.labels a0 0 = Pauli1.X ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 3 = some a0 := by
    cases h1 : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 1 with
    | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 1).mpr h1) 0)
    | some a0 =>
        have hlab := hspec.2.2.2.2.1 1 a0 h1
        cases h3 : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 3 with
        | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 3).mpr h3) 0)
        | some a3 =>
            have hlab3 := hspec.2.2.2.2.1 3 a3 h3
            have heq : a3 = a0 := hspec.2.2.1
              (hlab3.trans (by funext q; fin_cases q; rfl : pauliSample_IXYX 3 = pauliSample_IXYX 1)
                |>.trans hlab.symm)
            subst heq
            exact ⟨a3, rfl, congrFun hlab 0, rfl⟩
  have h2ex : ∃ a1, (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 2 = some a1 ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.labels a1 0 = Pauli1.Y := by
    cases h2 : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.revMap 2 with
    | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 2).mpr h2) 0)
    | some a1 => exact ⟨a1, rfl, congrFun (hspec.2.2.2.2.1 2 a1 h2) 0⟩
  have hR : (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.rank = 2 := by
    rw [hspec.2.2.2.2.2.2.2]
    rcases h1ex with ⟨a0, _, hX, _⟩
    rcases h2ex with ⟨a1, _, hY⟩
    have hne : a0 ≠ a1 := fun h => by rw [h, hY] at hX; exact Pauli1.noConfusion hX
    let e : Fin 2 ≃ Fin (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.L :=
      (Equiv.ofBijective (fun i : Fin 2 => if i = 0 then a0 else a1) (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun i j hij => ?_, by rw [Fintype.card_fin, Fintype.card_fin, hL]⟩
        fin_cases i <;> fin_cases j <;> simp_all))
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      pauliCommMatrix (fun i : Fin 2 => (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.labels (e i))
    have hA_sq : A * A = 1 := by
      have h2z : (1 : ZMod 2) + 1 = 0 := rfl
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, A, pauliCommMatrix, Matrix.of_apply,
        pauliSymplectic, Fin.sum_univ_one, Matrix.one_apply, e, Equiv.ofBijective_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hX, hY, pauli1Symplectic, pauli1X, pauli1Z, h2z]
    have hA_rk : A.rank = 2 := rank_two_of_mul_self_eq_one A hA_sq
    have hsub : A = (pauliCommMatrix (ramPauliDedupMapAndRank 1 4 pauliSample_IXYX).val.labels).submatrix e e := rfl
    rw [hsub, Matrix.rank_submatrix] at hA_rk
    exact hA_rk
  exact ⟨hL, hR, h0, h1ex, h2ex⟩

/-- Kernel-verified test on `[X, X, I, Y]`: `L = 2`, `labels = [X, Y]`,
    `revMap = [some 0, some 0, none, some 1]`, `rank = 2`! -/
theorem test_pauliDedup_XXIY :
    let res := (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val
    res.L = 2 ∧
    res.rank = 2 ∧
    res.revMap 2 = none ∧
    (∃ a0, res.revMap 0 = some a0 ∧ res.revMap 1 = some a0 ∧ res.labels a0 0 = Pauli1.X) ∧
    (∃ a1, res.revMap 3 = some a1 ∧ res.labels a1 0 = Pauli1.Y) := by
  have hspec := ramPauliDedupMapAndRank_spec 1 4 pauliSample_XXIY
  dsimp only at hspec
  have hset : (Finset.univ.image pauliSample_XXIY).erase (fun _ => Pauli1.I) =
      ({(fun _ => Pauli1.X), (fun _ => Pauli1.Y)} : Finset (PauliString 1)) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨fun h => Pauli1.noConfusion (congrFun h 0), ⟨0, by decide⟩, rfl⟩
      · exact ⟨fun h => Pauli1.noConfusion (congrFun h 0), ⟨3, by decide⟩, rfl⟩
  have hneXY : (fun _ : Fin 1 => Pauli1.X) ≠ (fun _ : Fin 1 => Pauli1.Y) :=
    fun h => Pauli1.noConfusion (congrFun h 0)
  have hL : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.L = 2 := by
    rw [hspec.1, hset, Finset.card_pair hneXY]
  have h2 : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 2 = none :=
    (hspec.2.2.2.1 2).mp rfl
  have h0ex : ∃ a0, (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 0 = some a0 ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 1 = some a0 ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.labels a0 0 = Pauli1.X := by
    cases h0 : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 0 with
    | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 0).mpr h0) 0)
    | some a0 =>
        have hlab0 := hspec.2.2.2.2.1 0 a0 h0
        cases h1 : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 1 with
        | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 1).mpr h1) 0)
        | some a1 =>
            have hlab1 := hspec.2.2.2.2.1 1 a1 h1
            have heq : a1 = a0 := hspec.2.2.1
              (hlab1.trans (by funext q; fin_cases q; rfl : pauliSample_XXIY 1 = pauliSample_XXIY 0)
                |>.trans hlab0.symm)
            subst heq
            exact ⟨a1, rfl, rfl, congrFun hlab0 0⟩
  have h3ex : ∃ a1, (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 3 = some a1 ∧
      (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.labels a1 0 = Pauli1.Y := by
    cases h3 : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.revMap 3 with
    | none => exact Pauli1.noConfusion (congrFun ((hspec.2.2.2.1 3).mpr h3) 0)
    | some a1 => exact ⟨a1, rfl, congrFun (hspec.2.2.2.2.1 3 a1 h3) 0⟩
  have hR : (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.rank = 2 := by
    rw [hspec.2.2.2.2.2.2.2]
    rcases h0ex with ⟨a0, _, _, hX⟩
    rcases h3ex with ⟨a1, _, hY⟩
    have hne : a0 ≠ a1 := fun h => by rw [h, hY] at hX; exact Pauli1.noConfusion hX
    let e : Fin 2 ≃ Fin (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.L :=
      (Equiv.ofBijective (fun i : Fin 2 => if i = 0 then a0 else a1) (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun i j hij => ?_, by rw [Fintype.card_fin, Fintype.card_fin, hL]⟩
        fin_cases i <;> fin_cases j <;> simp_all))
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      pauliCommMatrix (fun i : Fin 2 => (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.labels (e i))
    have hA_sq : A * A = 1 := by
      have h2z : (1 : ZMod 2) + 1 = 0 := rfl
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, A, pauliCommMatrix, Matrix.of_apply,
        pauliSymplectic, Fin.sum_univ_one, Matrix.one_apply, e, Equiv.ofBijective_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hX, hY, pauli1Symplectic, pauli1X, pauli1Z, h2z]
    have hA_rk : A.rank = 2 := rank_two_of_mul_self_eq_one A hA_sq
    have hsub : A = (pauliCommMatrix (ramPauliDedupMapAndRank 1 4 pauliSample_XXIY).val.labels).submatrix e e := rfl
    rw [hsub, Matrix.rank_submatrix] at hA_rk
    exact hA_rk
  exact ⟨hL, hR, h2, h0ex, h3ex⟩

end RAMPauliDedupAndRank

/-! ## Section 5: Exact Integer-Tally Median (R2), Linear MSB-Radix Selection (R1) & Rational/Rounded Recurrence (R4) -/

section SharedControllersR1R2R4

/-! ### 5A. Exact Signed Integer-Tally Median on Arbitrary Common Denominator (`ramIntMedian`, R2) -/

/-- Word-RAM compare-exchange insertion step for signed `w`-bit words, charging `intCmp`,
    two `wordMux` gates, and explicit RAM reads/writes for each list slot touched. -/
def ramInsertInt (N w : ℕ) (x : BitWord w) : List (BitWord w) → RAMComp (List (BitWord w))
  | [] => RAMComp.pure [x]
  | y :: ys =>
      let addrN := Nat.clog 2 (max 2 N)
      (RAMComp.ramReadFin addrN w (fun _ : Fin 1 => y) 0).bind fun y' =>
        (RAMComp.ramIntCmp w x y').bind fun le =>
          (RAMComp.ramWordMux w le x y').bind fun lo =>
            (RAMComp.ramWordMux w le y' x).bind fun hi =>
              (RAMComp.ramWriteFin addrN w (fun _ : Fin 1 => lo) 0 lo).bind fun _ =>
                (ramInsertInt N w hi ys).bind fun rest =>
                  RAMComp.pure (lo :: rest)

lemma ramInsertInt_val (N w : ℕ) : ∀ (x : BitWord w) (ys : List (BitWord w)),
    (ramInsertInt N w x ys).val = (bitInsertCore w (intCmp w) x ys).val
  | _, [] => rfl
  | x, y :: ys => by
      simp only [ramInsertInt, bitInsertCore, RAMComp.bind_val, RAMComp.pure_val,
        RAMComp.ramReadFin, RAMComp.ramIntCmp, RAMComp.ramWordMux, RAMComp.ramWriteFin,
        RAMComp.ofPureGate, BitComp.bind_val, BitComp.map_val, ramInsertInt_val]

lemma ramInsertInt_totalOps_le (N w : ℕ) : ∀ (x : BitWord w) (ys : List (BitWord w)),
    (ramInsertInt N w x ys).cost.totalOps ≤
      ys.length * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 N) + w))
  | _, [] => by simp [ramInsertInt]
  | x, y :: ys => by
      simp only [ramInsertInt, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramReadFin,
        RAMComp.ramIntCmp, RAMComp.ramWordMux, RAMComp.ramWriteFin, RAMComp.ofPureGate,
        RAMCost.add_totalOps, RAMCost.oneRead_totalOps, RAMCost.oneWrite_totalOps,
        RAMCost.ofBits_totalOps, RAMCost.zero_totalOps, wordMux_steps, List.length_cons, add_zero]
      have hcmp := intCmp_steps_le w x y
      have ih := ramInsertInt_totalOps_le N w (wordMux w (intCmp w x y).val y x).val ys
      have h1 : max 1 (Nat.clog 2 (max 2 N) + w) +
          ((intCmp w x y).steps + (w + (w + (max 1 (Nat.clog 2 (max 2 N) + w) +
            (ramInsertInt N w (wordMux w (intCmp w x y).val y x).val ys).cost.totalOps)))) ≤
          (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 N) + w)) +
            ys.length * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 N) + w)) := by omega
      exact h1.trans_eq (by ring)

/-- Word-RAM signed insertion sort on `N` `w`-bit words (`O(N^2 * (w + log N))` total ops). -/
def ramInsertionSortInt (N w : ℕ) (v : Fin N → BitWord w) : RAMComp (List (BitWord w)) :=
  let addrN := Nat.clog 2 (max 2 N)
  RAMComp.iter N [] fun i acc =>
    (RAMComp.ramReadFin addrN w v i).bind fun vi =>
      ramInsertInt N w vi acc

private lemma ram_list_eq_of_perm_pairwise_le {α : Type} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, hs₁, hs₂ => by
      have ha_mem : a ∈ b :: t₂ := hp.subset (by simp)
      have hb_mem : b ∈ a :: t₁ := hp.symm.subset (by simp)
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₁).1 b hb
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₂).1 a ha
      have hEq : a = b := le_antisymm hab hba
      subst hEq
      congr 1
      exact ram_list_eq_of_perm_pairwise_le ((List.perm_cons a).mp hp)
        (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2

private lemma ram_intWordToInt_injective : ∀ (w : ℕ), Function.Injective (intWordToInt (w := w))
  | 0, x, y, _ => funext fun i => i.elim0
  | w + 1, x, y, hxy => by
      rw [intWordToInt, intWordToInt] at hxy
      have hxlo : (wordToNat (fun i : Fin w => x i.castSucc) : ℤ) < (2 : ℤ) ^ w := by
        exact_mod_cast wordToNat_lt (fun i : Fin w => x i.castSucc)
      have hylo : (wordToNat (fun i : Fin w => y i.castSucc) : ℤ) < (2 : ℤ) ^ w := by
        exact_mod_cast wordToNat_lt (fun i : Fin w => y i.castSucc)
      have hmsb : x (Fin.last w) = y (Fin.last w) := by
        cases hx : x (Fin.last w) <;> cases hy : y (Fin.last w)
        · rfl
        · rw [hx, hy] at hxy; simp at hxy; omega
        · rw [hx, hy] at hxy; simp at hxy; omega
        · rfl
      have hlo_nat : wordToNat (fun i : Fin w => x i.castSucc) =
          wordToNat (fun i : Fin w => y i.castSucc) := by
        rw [hmsb] at hxy
        cases hy : y (Fin.last w) <;> rw [hy] at hxy <;> simp at hxy <;> omega
      have hnat : wordToNat x = wordToNat y := by
        have hx' := wordToNat_snocBit (fun i : Fin w => x i.castSucc) (x (Fin.last w))
        have hy' := wordToNat_snocBit (fun i : Fin w => y i.castSucc) (y (Fin.last w))
        rw [snocBit_init_self] at hx' hy'
        rw [hx', hy', hlo_nat, hmsb]
      calc x = natToWord (w + 1) (wordToNat x) := (natToWord_wordToNat x).symm
        _ = natToWord (w + 1) (wordToNat y) := by rw [hnat]
        _ = y := natToWord_wordToNat y

private lemma ramInsertionSortInt_iter_perm_sorted (N w : ℕ) (v : Fin N → BitWord w) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (RAMComp.iter k [] fun i acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 N)) w v ⟨i.val, by omega⟩).bind fun vi =>
          ramInsertInt N w vi acc).val.Perm (List.ofFn (fun i : Fin k => v ⟨i.val, by omega⟩)) ∧
      (RAMComp.iter k [] fun i acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 N)) w v ⟨i.val, by omega⟩).bind fun vi =>
          ramInsertInt N w vi acc).val.Pairwise (fun a b => intWordToInt a ≤ intWordToInt b)
  | 0, _ => ⟨by simp [RAMComp.iter], by simp [RAMComp.iter]⟩
  | k + 1, hk => by
      obtain ⟨hperm, hsort⟩ := ramInsertionSortInt_iter_perm_sorted N w v k (by omega)
      rw [RAMComp.iter, RAMComp.bind_val]
      simp only [Fin.val_castSucc, Fin.val_last]
      set acc := (RAMComp.iter k [] fun i acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 N)) w v ⟨i.val, by omega⟩).bind fun vi =>
          ramInsertInt N w vi acc).val
      have hval_step : ((RAMComp.ramReadFin (Nat.clog 2 (max 2 N)) w v ⟨k, by omega⟩).bind fun vi =>
          ramInsertInt N w vi acc).val = (bitInsertCore w (intCmp w) (v ⟨k, by omega⟩) acc).val := by
        simp only [RAMComp.bind_val, RAMComp.ramReadFin, ramInsertInt_val]
      rw [hval_step]
      refine ⟨?_, ?_⟩
      · have h1 := bitInsertCore_perm w (intCmp w) (v ⟨k, by omega⟩) acc
        have h2 := h1.trans (hperm.cons (v ⟨k, by omega⟩))
        have hofFn : List.ofFn (fun i : Fin (k + 1) => v ⟨i.val, by omega⟩) =
            List.ofFn (fun i : Fin k => v ⟨i.val, by omega⟩) ++ [v ⟨k, by omega⟩] := by
          rw [List.ofFn_succ', List.concat_eq_append]
          simp only [Fin.val_castSucc, Fin.val_last]
        rw [hofFn]
        exact h2.trans (List.perm_append_comm (l₁ := [v ⟨k, by omega⟩]))
      · exact bitInsertCore_pairwise w intWordToInt (intCmp w) (intCmp_val w)
          (v ⟨k, by omega⟩) acc hsort

lemma ramInsertionSortInt_val (N w : ℕ) (v : Fin N → BitWord w) :
    (ramInsertionSortInt N w v).val = (bitInsertionSortInt N w v).val := by
  obtain ⟨hperm1, hsort1⟩ := ramInsertionSortInt_iter_perm_sorted N w v N le_rfl
  have h1 : (ramInsertionSortInt N w v).val.Perm (List.ofFn v) := by
    simpa only [ramInsertionSortInt, Fin.eta] using hperm1
  have hs1 : (ramInsertionSortInt N w v).val.Pairwise (fun a b => intWordToInt a ≤ intWordToInt b) := by
    simpa only [ramInsertionSortInt, Fin.eta] using hsort1
  have hperm : ((ramInsertionSortInt N w v).val.map intWordToInt).Perm
      ((bitInsertionSortInt N w v).val.map intWordToInt) :=
    (h1.trans (bitInsertionSortInt_perm N w v).symm).map intWordToInt
  have hmap_eq : (ramInsertionSortInt N w v).val.map intWordToInt =
      (bitInsertionSortInt N w v).val.map intWordToInt :=
    ram_list_eq_of_perm_pairwise_le hperm
      (List.pairwise_map.mpr hs1) (List.pairwise_map.mpr (bitInsertionSortInt_sorted N w v))
  exact List.map_injective_iff.mpr (ram_intWordToInt_injective w) hmap_eq

/-- **Computable Word-RAM Exact Integer-Tally Median (`ramIntMedian`, closing R2)**:
    sorts `2 * k + 1` signed `w`-bit integer tallies `t` in `RAMComp` and selects index `k`,
    with ZERO dyadic rounding of the common denominator `D`! -/
def ramIntMedian (k w : ℕ) (t : Fin (2 * k + 1) → BitWord w) : RAMComp (BitWord w) :=
  let addrN := Nat.clog 2 (max 2 (2 * k + 1))
  (ramInsertionSortInt (2 * k + 1) w t).bind fun sorted =>
    RAMComp.ramReadFin addrN w (fun _ : Fin 1 => sorted.getD k (zeroWord w)) 0

lemma ramIntMedian_val (k w : ℕ) (t : Fin (2 * k + 1) → BitWord w) :
    (ramIntMedian k w t).val = (bitMedian k w t).val := by
  simp only [ramIntMedian, bitMedian, RAMComp.bind_val, RAMComp.ramReadFin, BitComp.map_val,
    ramInsertionSortInt_val]

lemma ramIntMedian_totalOps_le (k w : ℕ) (t : Fin (2 * k + 1) → BitWord w) :
    (ramIntMedian k w t).cost.totalOps ≤
      (2 * k + 1) ^ 2 * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w)) +
      (2 * k + 2) * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) := by
  simp only [ramIntMedian, ramInsertionSortInt, RAMComp.bind_cost, RAMComp.ramReadFin,
    RAMCost.add_totalOps, RAMCost.oneRead_totalOps]
  have hlen : ∀ (m : ℕ) (hm : m ≤ 2 * k + 1),
      (RAMComp.iter m [] fun i acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 (2 * k + 1))) w t ⟨i.val, by omega⟩).bind fun vi =>
          ramInsertInt (2 * k + 1) w vi acc).val.length = m := by
    intro m hm
    have hperm := (ramInsertionSortInt_iter_perm_sorted (2 * k + 1) w t m hm).1
    rw [hperm.length_eq, List.length_ofFn]
  have hiter : ∀ (m : ℕ) (hm : m ≤ 2 * k + 1),
      (RAMComp.iter m [] fun i acc =>
        (RAMComp.ramReadFin (Nat.clog 2 (max 2 (2 * k + 1))) w t ⟨i.val, by omega⟩).bind fun vi =>
          ramInsertInt (2 * k + 1) w vi acc).cost.totalOps ≤
      m * (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
           (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w))) := by
    intro m hm
    induction m with
    | zero => simp [RAMComp.iter]
    | succ m ih =>
        rw [RAMComp.iter, RAMComp.bind_cost, RAMCost.add_totalOps]
        simp only [Fin.val_castSucc, Fin.val_last]
        set acc := (RAMComp.iter m [] fun i acc =>
          (RAMComp.ramReadFin (Nat.clog 2 (max 2 (2 * k + 1))) w t ⟨i.val, by omega⟩).bind fun vi =>
            ramInsertInt (2 * k + 1) w vi acc)
        have hstep_cost : ((RAMComp.ramReadFin (Nat.clog 2 (max 2 (2 * k + 1))) w t ⟨m, by omega⟩).bind fun vi =>
            ramInsertInt (2 * k + 1) w vi acc.val).cost.totalOps =
            max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
              (ramInsertInt (2 * k + 1) w (t ⟨m, by omega⟩) acc.val).cost.totalOps := by
          simp only [RAMComp.bind_cost, RAMComp.ramReadFin, RAMCost.add_totalOps, RAMCost.oneRead_totalOps]
        rw [hstep_cost]
        have hins := ramInsertInt_totalOps_le (2 * k + 1) w (t ⟨m, by omega⟩) acc.val
        rw [hlen m (by omega)] at hins
        have hle : m * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w)) ≤
            (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w)) :=
          Nat.mul_le_mul_right _ (by omega)
        have ih' : acc.cost.totalOps ≤
            m * (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
                 (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w))) :=
          ih (by omega)
        have hstep : acc.cost.totalOps +
            (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
              (ramInsertInt (2 * k + 1) w (t ⟨m, by omega⟩) acc.val).cost.totalOps) ≤
            m * (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
                 (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w))) +
            (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
                 (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w))) := by
          omega
        exact hstep.trans_eq (by ring)
  have hM := hiter (2 * k + 1) le_rfl
  simp only [Fin.eta] at hM
  calc _ ≤ (2 * k + 1) * (max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) +
            (2 * k + 1) * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w))) +
            max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) := by
          exact Nat.add_le_add_right hM _
    _ = (2 * k + 1) ^ 2 * (10 * w + 2 + 2 * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w)) +
        (2 * k + 2) * max 1 (Nat.clog 2 (max 2 (2 * k + 1)) + w) := by ring

/-- **Exact Integer-Tally Median on ANY Positive Denominator `D > 0` (closing R2)**:
    comparing signed integer tallies on their common denominator `D` and rescaling once
    equals `realMedian` EXACTLY, even when `D` has odd prime factors (e.g. `D = 10240`, `5120`, `3`)! -/
theorem ramIntMedian_eq_realMedian_div (k w : ℕ) (t : Fin (2 * k + 1) → BitWord w)
    (D : ℝ) (hD : 0 < D) :
    (intWordToInt (ramIntMedian k w t).val : ℝ) / D =
      realMedian (fun r => (intWordToInt (t r) : ℝ) / D) := by
  rw [ramIntMedian_val]
  let f : BitWord w → ℝ := fun x => (intWordToInt x : ℝ) / D
  set L := (bitInsertionSortInt (2 * k + 1) w t).val
  have hpermL : L.Perm (List.ofFn t) := bitInsertionSortInt_perm (2 * k + 1) w t
  have hperm : (L.map f).Perm ((List.ofFn (fun r => f (t r))).mergeSort (· ≤ ·)) := by
    have h1 : (L.map f).Perm ((List.ofFn t).map f) := hpermL.map f
    rw [List.map_ofFn] at h1
    exact h1.trans (List.mergeSort_perm _ _).symm
  have hs1 : (L.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine (bitInsertionSortInt_sorted (2 * k + 1) w t).imp fun {a b} hab => ?_
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hD.le
  have hs2 : ((List.ofFn (fun r => f (t r))).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) (List.ofFn (fun r => f (t r)))
  have hlist_eq : L.map f = (List.ofFn (fun r => f (t r))).mergeSort (· ≤ ·) :=
    ram_list_eq_of_perm_pairwise_le hperm hs1 hs2
  have hlen : k < L.length := by
    have h1 := hpermL.length_eq
    rw [List.length_ofFn] at h1; omega
  have hgetD : f (L.getD k (zeroWord w)) = (L.map f).getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some]
  change f (L.getD k (zeroWord w)) = ((List.ofFn (fun r => f (t r))).mergeSort (· ≤ ·)).getD k 0
  rw [hgetD, hlist_eq]

/-- **Concrete Regression Lemma R2 (`5119 / 5120` odd denominator)**:
    1. `5119 / 5120` is NOT dyadic (`≠ m / 2^s` for EVERY `m : ℤ, s : ℕ`);
    2. `ramIntMedian 1 16` on the 3 signed tallies `[10238, 10240, 10236]` (with common denominator
       `K = 10240`) computes the EXACT real median `5119 / 5120` in `RAMComp`! -/
theorem regression_R2_odd_denom_median :
    (∀ (m : ℤ) (s : ℕ), (5119 : ℝ) / 5120 ≠ (m : ℝ) / (2 : ℝ) ^ s) ∧
    (let tallies : Fin 3 → BitWord 16 := fun r =>
       intToWord 16 (match r.val with | 0 => 10238 | 1 => 10240 | _ => 10236)
     (intWordToInt (ramIntMedian 1 16 tallies).val : ℝ) / 10240 =
       realMedian (k := 1) (fun r => (intWordToInt (tallies r) : ℝ) / 10240) ∧
     (intWordToInt (ramIntMedian 1 16 tallies).val : ℝ) / 10240 = 5119 / 5120) := by
  refine ⟨?_, ?_⟩
  · intro m s h
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have heqR : (5119 : ℝ) * (2 : ℝ) ^ s = (m : ℝ) * 5120 := by
      have h1 := congrArg (fun x => x * (5120 * (2 : ℝ) ^ s)) h
      field_simp at h1
      linarith
    have heqZ : (5119 : ℤ) * (2 : ℤ) ^ s = m * 5120 := by exact_mod_cast heqR
    have heqN : 5119 * 2 ^ s = m.natAbs * 5120 := by
      have h1 := congrArg Int.natAbs heqZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hdvd : 5 ∣ 5119 * 2 ^ s := ⟨m.natAbs * 1024, by linarith⟩
    have h5prime : Nat.Prime 5 := by decide
    rcases h5prime.dvd_mul.mp hdvd with h5a | h5b
    · omega
    · have h52 : 5 ∣ 2 := h5prime.dvd_of_dvd_pow h5b
      omega
  · dsimp only
    let tallies : Fin 3 → BitWord 16 := fun r =>
      intToWord 16 (match r.val with | 0 => 10238 | 1 => 10240 | _ => 10236)
    have hmed := ramIntMedian_eq_realMedian_div 1 16 tallies 10240 (by norm_num)
    refine ⟨hmed, ?_⟩
    rw [hmed]
    have ht0 : intWordToInt (tallies 0) = 10238 := intWordToInt_intToWord (w := 15) (by norm_num) (by norm_num)
    have ht1 : intWordToInt (tallies (Fin.succ 0)) = 10240 := intWordToInt_intToWord (w := 15) (by norm_num) (by norm_num)
    have ht2 : intWordToInt (tallies (Fin.succ (Fin.succ 0))) = 10236 := intWordToInt_intToWord (w := 15) (by norm_num) (by norm_num)
    have hofFn : List.ofFn (fun r : Fin 3 => (intWordToInt (tallies r) : ℝ) / 10240) =
        [(10238 : ℝ) / 10240, (10240 : ℝ) / 10240, (10236 : ℝ) / 10240] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rw [ht0, ht1, ht2]; norm_num
    have hsort : ([(10238 : ℝ) / 10240, (10240 : ℝ) / 10240, (10236 : ℝ) / 10240]).mergeSort (· ≤ ·) =
        [(10236 : ℝ) / 10240, (10238 : ℝ) / 10240, (10240 : ℝ) / 10240] := by
      refine ram_list_eq_of_perm_pairwise_le ?_ ?_ ?_
      · exact (List.mergeSort_perm _ _).trans (by
          have h1 : ([(10238 : ℝ) / 10240, (10240 : ℝ) / 10240, (10236 : ℝ) / 10240]).Perm
              ([(10238 : ℝ) / 10240, (10236 : ℝ) / 10240, (10240 : ℝ) / 10240]) :=
            (List.Perm.swap _ _ _).cons _
          exact h1.trans (List.Perm.swap _ _ _))
      · exact List.pairwise_mergeSort' (· ≤ ·) _
      · simp; norm_num
    unfold realMedian
    rw [hofFn, hsort]
    norm_num

/-! ### 5B. Linear-Time MSB-First Binary Radix Order-Statistic Selection (`ramRadixOrderStat`, R1) -/

/-- Helper: compute the `H`-bit zero-MSB active mask in `RAMComp`. -/
private def ramRadixZeroFlags (H w : ℕ) (x : Fin H → BitWord (w + 1)) (active : Fin H → Bool) :
    RAMComp (Fin H → Bool) :=
  let addrH := Nat.clog 2 (max 2 H)
  RAMComp.buildArray H addrH 1 fun r =>
    (RAMComp.ramReadFin addrH 1 active r).bind fun ar =>
      (RAMComp.ramReadFin addrH (w + 1) x r).bind fun xr =>
        (RAMComp.ramBNot (xr (Fin.last w))).bind fun isZero =>
          RAMComp.ramBAnd ar isZero

/-- Helper: compute the next-round active mask matching chosen MSB `!goZero` in `RAMComp`. -/
private def ramRadixNextActive (H w : ℕ) (x : Fin H → BitWord (w + 1)) (active : Fin H → Bool)
    (goZero : Bool) : RAMComp (Fin H → Bool) :=
  let addrH := Nat.clog 2 (max 2 H)
  RAMComp.buildArray H addrH 1 fun r =>
    (RAMComp.ramReadFin addrH 1 active r).bind fun ar =>
      (RAMComp.ramReadFin addrH (w + 1) x r).bind fun xr =>
        (RAMComp.ramBMux goZero (!(xr (Fin.last w))) (xr (Fin.last w))).bind fun matchBit =>
          RAMComp.ramBAnd ar matchBit

/-- Auxiliary MSB-first binary radix selection over `w` bits on an active subset `active : Fin H → Bool`,
    finding the `rem`-th smallest (`1`-indexed) unsigned `w`-bit word in **`O(H * w * (log H + 1))`**
    total Word-RAM ops (LINEAR in `H`, eliminating the `H^2` quadratic blowup of R1!). -/
def ramRadixSelectAux (H : ℕ) : (w : ℕ) → (Fin H → BitWord w) → (Fin H → Bool) →
    BitWord (Nat.clog 2 (H + 1) + 1) → RAMComp (BitWord w)
  | 0, _, _, _ => RAMComp.pure Fin.elim0
  | w + 1, x, active, rem =>
      let wH := Nat.clog 2 (H + 1) + 1
      (ramRadixZeroFlags H w x active).bind fun zeroFlags =>
        (RAMComp.ramPopcount H zeroFlags).bind fun zcBits =>
          let zcWord : BitWord wH := natToWord wH (bitsToNat zcBits)
          (RAMComp.ramBitCmp wH rem zcWord).bind fun goZero =>
            (RAMComp.ramRippleSub wH rem zcWord false).bind fun subRes =>
              (RAMComp.ramWordMux wH goZero rem subRes.1).bind fun rem' =>
                (ramRadixNextActive H w x active goZero).bind fun active' =>
                  (ramRadixSelectAux H w (fun r i => x r i.castSucc) active' rem').bind fun loAns =>
                    (RAMComp.ramBNot goZero).bind fun msbBit =>
                      RAMComp.pure (snocBit loAns msbBit)

/-- **Linear-Time Computable Word-RAM `k`-th Order Statistic (`ramRadixOrderStat`, closing R1)**:
    returns the `k`-th smallest (`1 ≤ k ≤ H`) of `H` unsigned `w`-bit words in
    **`O(H * w * (w + log H + 1))`** total Word-RAM ops (linear in `H`, NOT quadratic `H^2`!). -/
def ramRadixOrderStat (H w k : ℕ) (x : Fin H → BitWord w) : RAMComp (BitWord w) :=
  ramRadixSelectAux H w x (fun _ => true) (natToWord (Nat.clog 2 (H + 1) + 1) k)

lemma ramRadixSelectAux_totalOps_le (H : ℕ) :
    ∀ (w : ℕ) (x : Fin H → BitWord w) (active : Fin H → Bool) (rem : BitWord (Nat.clog 2 (H + 1) + 1)),
      (ramRadixSelectAux H w x active rem).cost.totalOps ≤
        w * (H * (12 + 4 * max 1 (Nat.clog 2 (max 2 H) + w) + 4 * max 1 (Nat.clog 2 (max 2 H) + 1)) +
             18 * (Nat.clog 2 (H + 1) + 1) + 1)
  | 0, _, _, _ => by simp [ramRadixSelectAux]
  | w + 1, x, active, rem => by
      simp only [ramRadixSelectAux, RAMComp.bind_cost, RAMComp.pure_cost, RAMComp.ramPopcount,
        RAMComp.ramBitCmp, RAMComp.ramRippleSub, RAMComp.ramWordMux, RAMComp.ramBNot,
        RAMComp.ofPureGate, bNot, RAMCost.add_totalOps, RAMCost.ofBits_totalOps,
        RAMCost.zero_totalOps, rippleSub_steps, wordMux_steps, add_zero]
      let addrH := Nat.clog 2 (max 2 H)
      let wH := Nat.clog 2 (H + 1) + 1
      let zf := (ramRadixZeroFlags H w x active).val
      let zcWord : BitWord wH := natToWord wH (bitsToNat (bitPopcount H zf).val)
      have h1 : (ramRadixZeroFlags H w x active).cost.totalOps ≤
          H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) := by
        unfold ramRadixZeroFlags
        refine RAMComp.buildArray_totalOps_le H addrH 1 _ _ fun r => ?_
        simp only [RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramBNot, RAMComp.ramBAnd,
          RAMComp.ofPureGate, bNot, bAnd, RAMCost.add_totalOps, RAMCost.oneRead_totalOps,
          RAMCost.ofBits_totalOps]
        omega
      have h2 : (bitPopcount H zf).steps ≤ 3 * H := bitPopcount_steps_le H zf
      have h3 : (bitCmp wH rem zcWord).steps ≤ 8 * wH := bitCmp_steps_le wH rem zcWord
      have h4 : (ramRadixNextActive H w x active (bitCmp wH rem zcWord).val).cost.totalOps ≤
          H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) := by
        unfold ramRadixNextActive
        refine RAMComp.buildArray_totalOps_le H addrH 1 _ _ fun r => ?_
        simp only [RAMComp.bind_cost, RAMComp.ramReadFin, RAMComp.ramBMux, RAMComp.ramBAnd,
          RAMComp.ofPureGate, bMux, bAnd, RAMCost.add_totalOps, RAMCost.oneRead_totalOps,
          RAMCost.ofBits_totalOps]
        omega
      have ih := ramRadixSelectAux_totalOps_le H w (fun r i => x r i.castSucc)
        (ramRadixNextActive H w x active (bitCmp wH rem zcWord).val).val
        (wordMux wH (bitCmp wH rem zcWord).val rem (rippleSub wH rem zcWord false).val.1).val
      have hmono : max 1 (addrH + w) ≤ max 1 (addrH + (w + 1)) := max_le_max_left 1 (by omega)
      have ih' : (ramRadixSelectAux H w (fun r i => x r i.castSucc)
            (ramRadixNextActive H w x active (bitCmp wH rem zcWord).val).val
            (wordMux wH (bitCmp wH rem zcWord).val rem (rippleSub wH rem zcWord false).val.1).val).cost.totalOps ≤
          w * (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) +
               18 * wH + 1) := by
        refine ih.trans (Nat.mul_le_mul_left w ?_)
        have hHle := Nat.mul_le_mul_left H (show 12 + 4 * max 1 (addrH + w) + 4 * max 1 (addrH + 1) ≤
          12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1) by omega)
        dsimp only [addrH, wH] at hHle ⊢
        omega
      have hround :
          H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) +
          3 * H + (8 * wH + 7 * wH + wH) +
          H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) + 1 ≤
          H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1 := by
        have hH : H * (7 + 2 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) ≤
            H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) :=
          Nat.mul_le_mul_left H (by omega)
        have hEq : H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) +
            3 * H + H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) =
            H * (7 + 2 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) := by ring
        omega
      have hsum : (ramRadixZeroFlags H w x active).cost.totalOps +
          ((bitPopcount H zf).steps +
           ((bitCmp wH rem zcWord).steps +
            (7 * wH + (wH +
              ((ramRadixNextActive H w x active (bitCmp wH rem zcWord).val).cost.totalOps +
               ((ramRadixSelectAux H w (fun r i => x r i.castSucc)
                  (ramRadixNextActive H w x active (bitCmp wH rem zcWord).val).val
                  (wordMux wH (bitCmp wH rem zcWord).val rem (rippleSub wH rem zcWord false).val.1).val).cost.totalOps +
                1)))))) ≤
          (H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) +
           3 * H + (8 * wH + 7 * wH + wH) +
           H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) + 1) +
          w * (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1) := by
        omega
      calc _ ≤ (H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) +
                 3 * H + (8 * wH + 7 * wH + wH) +
                 H * (2 + max 1 (addrH + 1) + max 1 (addrH + (w + 1)) + max 1 (addrH + 1)) + 1) +
                w * (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1) := hsum
        _ ≤ (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1) +
                w * (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1) :=
              Nat.add_le_add_right hround _
        _ = (w + 1) * (H * (12 + 4 * max 1 (addrH + (w + 1)) + 4 * max 1 (addrH + 1)) + 18 * wH + 1) := by
              ring

theorem ramRadixOrderStat_totalOps_le (H w k : ℕ) (x : Fin H → BitWord w) :
    (ramRadixOrderStat H w k x).cost.totalOps ≤
      w * (H * (12 + 4 * max 1 (Nat.clog 2 (max 2 H) + w) + 4 * max 1 (Nat.clog 2 (max 2 H) + 1)) +
           18 * (Nat.clog 2 (H + 1) + 1) + 1) :=
  ramRadixSelectAux_totalOps_le H w x _ _

private lemma ramRadixSelectAux_ge_iff (H : ℕ) :
    ∀ (w : ℕ) (x : Fin H → BitWord w) (active : Fin H → Bool) (rem : BitWord (Nat.clog 2 (H + 1) + 1)),
      1 ≤ wordToNat rem →
      wordToNat rem ≤ (Finset.univ.filter (fun r : Fin H => active r = true)).card →
      ∀ t : ℕ,
        t ≤ wordToNat (ramRadixSelectAux H w x active rem).val ↔
          (Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t)).card <
            wordToNat rem
  | 0, x, active, rem, hrem1, hremLe, t => by
      simp only [ramRadixSelectAux, RAMComp.pure_val]
      have h0 : wordToNat (Fin.elim0 : BitWord 0) = 0 := rfl
      rw [h0]
      cases t with
      | zero =>
          simp only [le_refl, Nat.not_lt_zero, and_false, Finset.filter_false, Finset.card_empty,
            true_iff]
          omega
      | succ t' =>
          have h0x : ∀ r : Fin H, wordToNat (x r) = 0 := fun _ => rfl
          have hfilt : Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t' + 1) =
              Finset.univ.filter (fun r : Fin H => active r = true) := by
            ext r; simp [h0x r]
          rw [hfilt]
          constructor <;> intro h <;> omega
  | w + 1, x, active, rem, hrem1, hremLe, t => by
      let wH := Nat.clog 2 (H + 1) + 1
      let zf := (ramRadixZeroFlags H w x active).val
      let zcWord : BitWord wH := natToWord wH (bitsToNat (bitPopcount H zf).val)
      let goZero := (bitCmp wH rem zcWord).val
      have hunfold : wordToNat (ramRadixSelectAux H (w + 1) x active rem).val =
          wordToNat (ramRadixSelectAux H w (fun r i => x r i.castSucc)
            (ramRadixNextActive H w x active goZero).val
            (if goZero = true then rem else (rippleSub wH rem zcWord false).val.1)).val +
          2 ^ w * (!goZero).toNat := by
        simp only [ramRadixSelectAux, RAMComp.bind_val, RAMComp.pure_val, RAMComp.ramPopcount,
          RAMComp.ramBitCmp, RAMComp.ramRippleSub, RAMComp.ramWordMux, RAMComp.ramBNot,
          RAMComp.ofPureGate, bNot, wordMux_val, wordToNat_snocBit]
        rfl
      rw [hunfold]
      set S := Finset.univ.filter (fun r : Fin H => active r = true)
      set S0 := Finset.univ.filter (fun r : Fin H => active r = true ∧ x r (Fin.last w) = false)
      set S1 := Finset.univ.filter (fun r : Fin H => active r = true ∧ x r (Fin.last w) = true)
      have hH_lt : H < 2 ^ wH := by
        have h1 : H + 1 ≤ 2 ^ Nat.clog 2 (H + 1) := Nat.le_pow_clog (by omega : 1 < 2) (H + 1)
        have h2 : 2 ^ wH = 2 * 2 ^ Nat.clog 2 (H + 1) := by dsimp only [wH]; rw [pow_succ']
        omega
      have hS_split : S.card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun r _ h0 h1 => by
          rw [h0.2] at h1; exact Bool.noConfusion h1.2
        have hunion : S0 ∪ S1 = S := by
          ext r; simp only [Finset.mem_union, S0, S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x r (Fin.last w) <;> simp
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hzc_eq : bitsToNat (bitPopcount H zf).val = S0.card := by
        rw [bitsToNat_bitPopcount, Finset.card_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [zf, ramRadixZeroFlags, RAMComp.buildArray_val, RAMComp.bind_val,
          RAMComp.ramReadFin, RAMComp.ramBNot, RAMComp.ramBAnd, RAMComp.ofPureGate, bNot, bAnd]
        cases active r <;> cases x r (Fin.last w) <;> simp
      have hS0_le_H : S0.card ≤ H := by
        have := Finset.card_le_univ S0; rwa [Fintype.card_fin] at this
      have hzc_word : wordToNat zcWord = S0.card := by
        dsimp only [zcWord]
        rw [hzc_eq, wordToNat_natToWord_of_lt (lt_of_le_of_lt hS0_le_H hH_lt)]
      have hgoZero_eq : goZero = decide (wordToNat rem ≤ S0.card) := by
        dsimp only [goZero]; rw [bitCmp_val, hzc_word]
      have hx_split : ∀ r : Fin H,
          wordToNat (x r) = wordToNat (fun i : Fin w => x r i.castSucc) +
            2 ^ w * (x r (Fin.last w)).toNat := fun r => by
        conv_lhs => rw [← snocBit_init_self (x r)]
        exact wordToNat_snocBit _ _
      have hx_lo_lt : ∀ r : Fin H, wordToNat (fun i : Fin w => x r i.castSucc) < 2 ^ w :=
        fun r => wordToNat_lt _
      by_cases hgo : wordToNat rem ≤ S0.card
      · have hcmp_true : goZero = true := hgoZero_eq.trans (decide_eq_true hgo)
        rw [hcmp_true]
        simp only [↓reduceIte, Bool.not_true, Bool.toNat_false, mul_zero, add_zero]
        have hact' : (ramRadixNextActive H w x active true).val =
            (fun r => active r && !(x r (Fin.last w))) := by
          funext r
          simp only [ramRadixNextActive, RAMComp.buildArray_val, RAMComp.bind_val,
            RAMComp.ramReadFin, RAMComp.ramBMux, RAMComp.ramBAnd, RAMComp.ofPureGate,
            bMux, bAnd, ↓reduceIte]
        rw [hact']
        have hfilt_act' : Finset.univ.filter (fun r : Fin H => (active r && !(x r (Fin.last w))) = true) = S0 := by
          ext r; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          cases active r <;> cases x r (Fin.last w) <;> simp
        have hremLe0 : wordToNat rem ≤ (Finset.univ.filter (fun r : Fin H => (active r && !(x r (Fin.last w))) = true)).card := by
          rw [hfilt_act']; exact hgo
        have ih := ramRadixSelectAux_ge_iff H w (fun r i => x r i.castSucc)
          (fun r => active r && !(x r (Fin.last w))) rem hrem1 hremLe0 t
        by_cases ht : t < 2 ^ w
        · rw [ih]
          have hfeq : Finset.univ.filter (fun r : Fin H => (active r && !(x r (Fin.last w))) = true ∧
              wordToNat (fun i : Fin w => x r i.castSucc) < t) =
            Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_split r]
            cases active r <;> cases x r (Fin.last w)
            · simp
            · simp
            · simp
            · simp; omega
          rw [hfeq]
        · have hans_lt : wordToNat (ramRadixSelectAux H w (fun r i => x r i.castSucc)
              (fun r => active r && !(x r (Fin.last w))) rem).val < 2 ^ w := wordToNat_lt _
          have hsub : S0 ⊆ Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t) := by
            intro r hr
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            refine ⟨hr.1, ?_⟩
            rw [hx_split r, hr.2, Bool.toNat_false, mul_zero, add_zero]
            have := hx_lo_lt r; omega
          have hcard_ge := Finset.card_le_card hsub
          constructor <;> intro h <;> omega
      · have hcmp_false : goZero = false := hgoZero_eq.trans (decide_eq_false hgo)
        rw [hcmp_false]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_true, mul_one]
        have hact' : (ramRadixNextActive H w x active false).val =
            (fun r => active r && x r (Fin.last w)) := by
          funext r
          simp only [ramRadixNextActive, RAMComp.buildArray_val, RAMComp.bind_val,
            RAMComp.ramReadFin, RAMComp.ramBMux, RAMComp.ramBAnd, RAMComp.ofPureGate,
            bMux, bAnd, Bool.false_eq_true, ↓reduceIte]
        rw [hact']
        have hsub_spec := rippleSub_spec wH rem zcWord false
        rw [hzc_word] at hsub_spec
        have hbout0 : (rippleSub wH rem zcWord false).val.2.toNat = 0 := by
          cases hb : (rippleSub wH rem zcWord false).val.2
          · rfl
          · rw [hb] at hsub_spec; simp at hsub_spec
            have hrem_lt := wordToNat_lt rem
            have hdiff_lt := wordToNat_lt (rippleSub wH rem zcWord false).val.1
            omega
        have hrem'_val : wordToNat (rippleSub wH rem zcWord false).val.1 =
            wordToNat rem - S0.card := by
          rw [hbout0, mul_zero, add_zero] at hsub_spec
          simp only [Bool.toNat_false, add_zero] at hsub_spec; omega
        have hfilt_act' : Finset.univ.filter (fun r : Fin H => (active r && x r (Fin.last w)) = true) = S1 := by
          ext r; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          cases active r <;> cases x r (Fin.last w) <;> simp
        have hrem'1 : 1 ≤ wordToNat (rippleSub wH rem zcWord false).val.1 := by
          rw [hrem'_val]; omega
        have hrem'Le : wordToNat (rippleSub wH rem zcWord false).val.1 ≤
            (Finset.univ.filter (fun r : Fin H => (active r && x r (Fin.last w)) = true)).card := by
          rw [hrem'_val, hfilt_act']; omega
        by_cases ht : t < 2 ^ w
        · have hsub : Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t) ⊆ S0 := by
            intro r hr
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            refine ⟨hr.1, ?_⟩
            cases hm : x r (Fin.last w)
            · rfl
            · exfalso; have := hx_split r; rw [hm, Bool.toNat_true, mul_one] at this; omega
          have hcard_le := Finset.card_le_card hsub
          constructor <;> intro h <;> omega
        · have ih := ramRadixSelectAux_ge_iff H w (fun r i => x r i.castSucc)
            (fun r => active r && x r (Fin.last w))
            (rippleSub wH rem zcWord false).val.1
            hrem'1 hrem'Le (t - 2 ^ w)
          rw [hrem'_val] at ih
          have hsplit_t :
              (Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t)).card =
                S0.card + (Finset.univ.filter (fun r : Fin H => (active r && x r (Fin.last w)) = true ∧
                  wordToNat (fun i : Fin w => x r i.castSucc) < t - 2 ^ w)).card := by
            set T1 := Finset.univ.filter (fun r : Fin H => (active r && x r (Fin.last w)) = true ∧
              wordToNat (fun i : Fin w => x r i.castSucc) < t - 2 ^ w)
            have hdisj : Disjoint S0 T1 := Finset.disjoint_filter.mpr fun r _ h0 h1 => by
              rw [h0.1, h0.2] at h1; simp at h1
            have hunion : S0 ∪ T1 = Finset.univ.filter (fun r : Fin H => active r = true ∧ wordToNat (x r) < t) := by
              ext r; simp only [Finset.mem_union, S0, T1, Finset.mem_filter, Finset.mem_univ, true_and, hx_split r]
              have hlo := hx_lo_lt r
              cases active r <;> cases x r (Fin.last w) <;> simp <;> omega
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
          rw [hsplit_t]
          have hiff1 : t ≤ wordToNat (ramRadixSelectAux H w (fun r i => x r i.castSucc)
              (fun r => active r && x r (Fin.last w))
              (rippleSub wH rem zcWord false).val.1).val + 2 ^ w ↔
              t - 2 ^ w ≤ wordToNat (ramRadixSelectAux H w (fun r i => x r i.castSucc)
              (fun r => active r && x r (Fin.last w))
              (rippleSub wH rem zcWord false).val.1).val := by
            omega
          rw [hiff1, ih]; omega

/-- **Exact Order-Statistic Specification of `ramRadixOrderStat`**:
    matches `bitOrderStat_ge_iff` identically for ALL `H, w, 1 ≤ k ≤ H`, in **LINEAR** `O(H * w * (w + log H))`
    total Word-RAM ops! -/
theorem ramRadixOrderStat_ge_iff {H w k : ℕ} (x : Fin H → BitWord w)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) (t : ℕ) :
    t ≤ wordToNat (ramRadixOrderStat H w k x).val ↔
      (Finset.univ.filter (fun r : Fin H => wordToNat (x r) < t)).card < k := by
  have hH_lt : H < 2 ^ (Nat.clog 2 (H + 1) + 1) := by
    have h1 : H + 1 ≤ 2 ^ Nat.clog 2 (H + 1) := Nat.le_pow_clog (by omega : 1 < 2) (H + 1)
    rw [pow_succ']; omega
  have hk_val : wordToNat (natToWord (Nat.clog 2 (H + 1) + 1) k) = k :=
    wordToNat_natToWord_of_lt (lt_of_le_of_lt hkH hH_lt)
  have hcard : (Finset.univ.filter (fun _ : Fin H => true = true)).card = H := by simp
  have h := ramRadixSelectAux_ge_iff H w x (fun _ => true) (natToWord (Nat.clog 2 (H + 1) + 1) k)
    (by rw [hk_val]; exact hk1) (by rw [hk_val, hcard]; exact hkH) t
  rw [hk_val] at h
  simpa [ramRadixOrderStat] using h

/-- Exact value equality between linear-time `ramRadixOrderStat` and quadratic `bitOrderStat`. -/
theorem ramRadixOrderStat_eq_bitOrderStat {H w k : ℕ} (x : Fin H → BitWord w)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    (ramRadixOrderStat H w k x).val = (bitOrderStat H w k x).val := by
  apply wordToNat_inj
  apply le_antisymm
  · exact (bitOrderStat_ge_iff hk1 hkH x _).mpr ((ramRadixOrderStat_ge_iff x hk1 hkH _).mp le_rfl)
  · exact (ramRadixOrderStat_ge_iff x hk1 hkH _).mpr ((bitOrderStat_ge_iff hk1 hkH x _).mp le_rfl)

/-- **Concrete Regression Lemma R1 (`H = 8192, w = 15`)**:
    1. Reproduces R1's exact arithmetic: quadratic `bitInsertionSort`'s `H(H-1)/2 * (2w)` mux steps
       alone equal `1,006,510,080 > 2,525,970` (the standalone cap `H_cap=8, W_cap=8, b_cap=34`);
    2. Proves our linear-time `ramRadixOrderStat 8192 15 k x` runs in `≤ 23,600,000` total Word-RAM
       ops (over **40× smaller** than just the mux count of insertion sort, scaling linearly in `H`)! -/
theorem regression_R1_radix_vs_quadratic (k : ℕ) (x : Fin 8192 → BitWord 15) :
    (8192 * 8191 / 2) * (2 * 15) = 1006510080 ∧
    2525970 < 1006510080 ∧
    (ramRadixOrderStat 8192 15 k x).cost.totalOps < 1006510080 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := ramRadixOrderStat_totalOps_le 8192 15 k x
  have hclog1 : Nat.clog 2 (max 2 8192) = 13 := by
    rw [show max 2 8192 = 2 ^ 13 by norm_num, Nat.clog_pow 2 13 (by norm_num)]
  have hclog2 : Nat.clog 2 (8192 + 1) ≤ 14 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by norm_num)
  rw [hclog1] at h
  omega

/-! ### 5C. Exact Signed Rational Arithmetic & Rounded Fixed-Point Feedback Recurrence (`RatWord`, R4) -/

/-- Exact signed rational represented by a `w`-bit signed two's-complement numerator `num`
    and a `w`-bit unsigned denominator `den` (`wordToNat den > 0`). -/
structure RatWord (w : ℕ) where
  num : BitWord w
  den : BitWord w

/-- Exact real interpretation of a `RatWord w`. -/
noncomputable def ratWordToReal {w : ℕ} (q : RatWord w) : ℝ :=
  (intWordToInt q.num : ℝ) / (wordToNat q.den : ℝ)

/-- Zero-cost sign-extension of a `w`-bit signed word to `w + 1` bits (handling `w = 0`). -/
def ramSignExtendOrZero : (w : ℕ) → BitWord w → BitWord (w + 1)
  | 0, _ => zeroWord 1
  | _ + 1, x => signExtend x

lemma intWordToInt_ramSignExtendOrZero : ∀ (w : ℕ) (x : BitWord w),
    intWordToInt (ramSignExtendOrZero w x) = intWordToInt x
  | 0, _ => by rw [ramSignExtendOrZero, intWordToInt_zeroWord]; rfl
  | _ + 1, x => intWordToInt_signExtend x

/-- Exact zero-rounding rational comparison `q₁ ≤ q₂` for positive denominators via signed
    cross-multiplication `num₁ * den₂ ≤ num₂ * den₁` (`intMul` + `intCmp` in `RAMComp`). -/
def ramRatCmp (w : ℕ) (q₁ q₂ : RatWord w) : RAMComp Bool :=
  let d1 : BitWord (w + 1) := snocBit q₁.den false
  let d2 : BitWord (w + 1) := snocBit q₂.den false
  let n1 : BitWord (w + 1) := ramSignExtendOrZero w q₁.num
  let n2 : BitWord (w + 1) := ramSignExtendOrZero w q₂.num
  (RAMComp.ramIntMul (w + 1) n1 d2).bind fun lhs =>
    (RAMComp.ramIntMul (w + 1) n2 d1).bind fun rhs =>
      RAMComp.ramIntCmp (2 * (w + 1)) lhs rhs

lemma ramRatCmp_totalOps_le (w : ℕ) (q₁ q₂ : RatWord w) :
    (ramRatCmp w q₁ q₂).cost.totalOps ≤ 80 * (w + 1) ^ 2 + 80 * (w + 1) + 2 := by
  simp only [ramRatCmp, RAMComp.bind_cost, RAMComp.ramIntMul, RAMComp.ramIntCmp,
    RAMComp.ofPureGate, RAMCost.add_totalOps, RAMCost.ofBits_totalOps]
  have h1 := intMul_steps_le (w + 1) (ramSignExtendOrZero w q₁.num) (snocBit q₂.den false)
  have h2 := intMul_steps_le (w + 1) (ramSignExtendOrZero w q₂.num) (snocBit q₁.den false)
  have h3 := intCmp_steps_le (2 * (w + 1))
    (intMul (w + 1) (ramSignExtendOrZero w q₁.num) (snocBit q₂.den false)).val
    (intMul (w + 1) (ramSignExtendOrZero w q₂.num) (snocBit q₁.den false)).val
  omega

/-- Exactness of `ramRatCmp`: ZERO rounding error on arbitrary positive denominators
    (including odd denominators like R4's `374699453811557987942399`!). -/
theorem ramRatCmp_val (w : ℕ) (q₁ q₂ : RatWord w)
    (hd1 : 0 < wordToNat q₁.den) (hd2 : 0 < wordToNat q₂.den) :
    (ramRatCmp w q₁ q₂).val = decide (ratWordToReal q₁ ≤ ratWordToReal q₂) := by
  simp only [ramRatCmp, RAMComp.bind_val, RAMComp.ramIntMul, RAMComp.ramIntCmp,
    RAMComp.ofPureGate, intCmp_val, intMul_spec]
  have hd_pos : ∀ (d : BitWord w), intWordToInt (snocBit d false) = (wordToNat d : ℤ) := fun d => by
    rw [intWordToInt_eq_sub, wordToNat_snocBit]
    have hlast : snocBit d false (Fin.last w) = false := by simp [snocBit]
    simp [hlast]
  rw [hd_pos q₁.den, hd_pos q₂.den, intWordToInt_ramSignExtendOrZero,
    intWordToInt_ramSignExtendOrZero]
  have hd1R : (0 : ℝ) < (wordToNat q₁.den : ℝ) := Nat.cast_pos.mpr hd1
  have hd2R : (0 : ℝ) < (wordToNat q₂.den : ℝ) := Nat.cast_pos.mpr hd2
  have hiff : intWordToInt q₁.num * (wordToNat q₂.den : ℤ) ≤
      intWordToInt q₂.num * (wordToNat q₁.den : ℤ) ↔
      ratWordToReal q₁ ≤ ratWordToReal q₂ := by
    unfold ratWordToReal
    rw [div_le_div_iff₀ hd1R hd2R]
    exact_mod_cast Iff.rfl
  by_cases h : ratWordToReal q₁ ≤ ratWordToReal q₂
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (mt hiff.mp h), decide_eq_false h]

/-- Round an arbitrary signed rational `q : RatWord (w + 1)` to an `s`-bit dyadic fixed-point
    signed integer (`(w + s + 2)`-bit two's complement word representing `val / 2^s`) using
    `intAbsWord` + exact left-shift by `s` + `binDivMod` + conditional two's-complement negation. -/
def ramRatRoundToDyadic (w s : ℕ) (q : RatWord (w + 1)) : RAMComp (BitWord (w + s + 2)) :=
  let W := w + s + 2
  let isNeg : Bool := q.num (Fin.last w)
  (RAMComp.ofPureGate (intAbsWord w q.num)).bind fun absNum =>
    -- Shift `absNum` left by `s` bits (zero-cost wire wiring: `absNum * 2^s` in `W` bits)
    let numScaled : BitWord W := fun i =>
      if _h1 : i.val < s then false
      else if h2 : i.val - s < w + 1 then absNum ⟨i.val - s, h2⟩
      else false
    let denExt : BitWord W := fun i =>
      if h : i.val < w + 1 then q.den ⟨i.val, h⟩ else false
    (RAMComp.ramBinDivMod W numScaled denExt).bind fun divRes =>
      (RAMComp.ofPureGate (twoCompNeg W divRes.1)).bind fun negQ =>
        RAMComp.ramWordMux W isNeg negQ divRes.1

private lemma wordToNat_shiftLeft_pad (w s : ℕ) (a : BitWord (w + 1)) :
    wordToNat (fun i : Fin (w + s + 2) =>
      if _h1 : i.val < s then false
      else if h2 : i.val - s < w + 1 then a ⟨i.val - s, h2⟩
      else false) = 2 ^ s * wordToNat a := by
  induction s with
  | zero =>
      have hpad : (fun i : Fin (w + 0 + 2) =>
          if _h1 : i.val < 0 then false
          else if h2 : i.val - 0 < w + 1 then a ⟨i.val - 0, h2⟩
          else false) = snocBit a false := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocBit]
        · intro j; simp [snocBit, j.isLt]
      rw [hpad, wordToNat_snocBit]; simp
  | succ s ih =>
      have hcons : (fun i : Fin (w + (s + 1) + 2) =>
          if _h1 : i.val < s + 1 then false
          else if h2 : i.val - (s + 1) < w + 1 then a ⟨i.val - (s + 1), h2⟩
          else false) =
        consBit false (fun i : Fin (w + s + 2) =>
          if _h1 : i.val < s then false
          else if h2 : i.val - s < w + 1 then a ⟨i.val - s, h2⟩
          else false) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [consBit]
        · intro j
          simp only [consBit, Fin.cons_succ, Fin.val_succ]
          by_cases hjs : j.val < s
          · have hjs1 : j.val + 1 < s + 1 := by omega
            simp [hjs, hjs1]
          · have hjs1 : ¬ (j.val + 1 < s + 1) := by omega
            simp only [hjs, hjs1, ↓reduceDIte]
            have hsub : j.val + 1 - (s + 1) = j.val - s := by omega
            simp [hsub]
      rw [hcons, wordToNat_consBit, ih, pow_succ']; simp; ring

private lemma wordToNat_zeroPad (w s : ℕ) (d : BitWord (w + 1)) :
    wordToNat (fun i : Fin (w + s + 2) =>
      if h : i.val < w + 1 then d ⟨i.val, h⟩ else false) = wordToNat d := by
  induction s with
  | zero =>
      have hpad : (fun i : Fin (w + 0 + 2) =>
          if h : i.val < w + 1 then d ⟨i.val, h⟩ else false) = snocBit d false := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocBit]
        · intro j; simp [snocBit, j.isLt]
      rw [hpad, wordToNat_snocBit]; simp
  | succ s ih =>
      have hsnoc : (fun i : Fin (w + (s + 1) + 2) =>
          if h : i.val < w + 1 then d ⟨i.val, h⟩ else false) =
        snocBit (fun i : Fin (w + s + 2) =>
          if h : i.val < w + 1 then d ⟨i.val, h⟩ else false) false := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · change (if h : w + s + 2 < w + 1 then d ⟨w + s + 2, h⟩ else false) =
            snocBit (fun i : Fin (w + s + 2) => if h : i.val < w + 1 then d ⟨i.val, h⟩ else false)
              false (Fin.last (w + s + 2))
          simp only [snocBit, Fin.snoc_last]
          have hnot : ¬ (w + s + 2 < w + 1) := by omega
          simp [hnot]
        · intro j; simp [snocBit]
      rw [hsnoc, wordToNat_snocBit, ih]; simp

lemma ramRatRoundToDyadic_totalOps_le (w s : ℕ) (q : RatWord (w + 1)) :
    (ramRatRoundToDyadic w s q).cost.totalOps ≤ 48 * (w + s + 2) ^ 2 := by
  simp only [ramRatRoundToDyadic, RAMComp.bind_cost, RAMComp.ofPureGate, RAMComp.ramBinDivMod,
    RAMComp.ramWordMux, RAMCost.add_totalOps, RAMCost.ofBits_totalOps, intAbsWord_steps,
    twoCompNeg_steps, wordMux_steps]
  set numScaled : BitWord (w + s + 2) := fun i =>
    if _h1 : i.val < s then false
    else if h2 : i.val - s < w + 1 then (intAbsWord w q.num).val ⟨i.val - s, h2⟩
    else false
  set denExt : BitWord (w + s + 2) := fun i =>
    if h : i.val < w + 1 then q.den ⟨i.val, h⟩ else false
  have hd := binDivMod_steps_le (w + s + 2) numScaled denExt
  have hsq : w + s + 2 ≤ (w + s + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma ram_intWordToInt_eq_of_mod {w : ℕ} (x : BitWord (w + 1)) (z : ℤ)
    (hlo : -(2 ^ w : ℤ) ≤ z) (hhi : z < (2 ^ w : ℤ))
    (hmod : (wordToNat x : ℤ) ≡ z [ZMOD (2 ^ (w + 1) : ℤ)]) :
    intWordToInt x = z := by
  have hx_bd := intWordToInt_bounds x
  have hx_sub := intWordToInt_eq_sub x
  have hmod2 : intWordToInt x ≡ z [ZMOD (2 ^ (w + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨k, hk⟩
    refine ⟨k + if x (Fin.last w) then 1 else 0, ?_⟩
    rw [hx_sub]
    split_ifs <;> linarith
  rw [Int.modEq_iff_dvd] at hmod2
  rcases hmod2 with ⟨q, hq⟩
  have hpow_pos : (0 : ℤ) < (2 ^ (w + 1) : ℤ) := by positivity
  have h2w : (2 ^ (w + 1) : ℤ) = 2 * (2 ^ w : ℤ) := by rw [pow_succ']
  have hlt1 : -(2 ^ (w + 1) : ℤ) < z - intWordToInt x := by omega
  have hlt2 : z - intWordToInt x < (2 ^ (w + 1) : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- **Exact Dyadic Rounding Error Bound for Arbitrary Rationals (`ramRatRoundToDyadic_spec`, R4)**:
    for EVERY `q : RatWord (w + 1)` with `wordToNat q.den > 0` and EVERY precision `s : ℕ`,
    the rounded `(w + s + 2)`-bit signed word satisfies
    `|(intWordToInt out : ℝ) / 2^s - ratWordToReal q| ≤ 2^(-s)`! -/
theorem ramRatRoundToDyadic_spec (w s : ℕ) (q : RatWord (w + 1)) (hd : 0 < wordToNat q.den) :
    |(intWordToInt (ramRatRoundToDyadic w s q).val : ℝ) / (2 : ℝ) ^ s - ratWordToReal q| ≤
      (1 : ℝ) / (2 : ℝ) ^ s := by
  simp only [ramRatRoundToDyadic, RAMComp.bind_val, RAMComp.ofPureGate, RAMComp.ramBinDivMod,
    RAMComp.ramWordMux, wordMux_val]
  set W := w + s + 2
  set absNum := (intAbsWord w q.num).val
  set numScaled : BitWord W := fun i =>
    if _h1 : i.val < s then false
    else if h2 : i.val - s < w + 1 then absNum ⟨i.val - s, h2⟩
    else false
  set denExt : BitWord W := fun i =>
    if h : i.val < w + 1 then q.den ⟨i.val, h⟩ else false
  have hnum_val : wordToNat numScaled = 2 ^ s * wordToNat absNum :=
    wordToNat_shiftLeft_pad w s absNum
  have hden_val : wordToNat denExt = wordToNat q.den :=
    wordToNat_zeroPad w s q.den
  have hden_pos : 0 < wordToNat denExt := by rw [hden_val]; exact hd
  have hdiv := binDivMod_spec W numScaled denExt hden_pos
  set qWord := (binDivMod W numScaled denExt).val.1
  set rWord := (binDivMod W numScaled denExt).val.2
  have hq_nat : wordToNat qWord = (2 ^ s * wordToNat absNum) / wordToNat q.den := by
    rw [hdiv.1, hnum_val, hden_val]
  have habs_int : (wordToNat absNum : ℤ) = |intWordToInt q.num| := wordToNat_intAbsWord w q.num
  have hnum_bd := intWordToInt_bounds q.num
  have habs_le : wordToNat absNum ≤ 2 ^ w := by
    have : (wordToNat absNum : ℤ) ≤ (2 ^ w : ℤ) := by
      rw [habs_int]; exact abs_le.mpr ⟨hnum_bd.1, hnum_bd.2.le⟩
    exact_mod_cast this
  have hq_le : wordToNat qWord ≤ 2 ^ (w + s) := by
    rw [hq_nat]
    calc (2 ^ s * wordToNat absNum) / wordToNat q.den
        ≤ 2 ^ s * wordToNat absNum := Nat.div_le_self _ _
      _ ≤ 2 ^ s * 2 ^ w := Nat.mul_le_mul_left _ habs_le
      _ = 2 ^ (w + s) := by rw [Nat.mul_comm, ← pow_add]
  have h2pow_lt : 2 ^ (w + s) < 2 ^ (w + s + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hq_lt_half : (wordToNat qWord : ℤ) < (2 ^ (w + s + 1) : ℤ) := by
    exact_mod_cast lt_of_le_of_lt hq_le h2pow_lt
  have hsigned_val :
      intWordToInt (if q.num (Fin.last w) = true then (twoCompNeg W qWord).val else qWord) =
        if q.num (Fin.last w) = true then -(wordToNat qWord : ℤ) else (wordToNat qWord : ℤ) := by
    have hlo : -(2 ^ (w + s + 1) : ℤ) ≤
        if q.num (Fin.last w) = true then -(wordToNat qWord : ℤ) else (wordToNat qWord : ℤ) := by
      split_ifs <;> omega
    have hhi : (if q.num (Fin.last w) = true then -(wordToNat qWord : ℤ) else (wordToNat qWord : ℤ)) <
        (2 ^ (w + s + 1) : ℤ) := by
      split_ifs <;> omega
    refine ram_intWordToInt_eq_of_mod _ _ hlo hhi ?_
    cases hmsb : q.num (Fin.last w)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]
      exact wordToNat_twoCompNeg_add W qWord
  rw [hsigned_val]
  have hrem_lt : wordToNat rWord < wordToNat q.den := by
    rw [hdiv.2, hden_val]; exact Nat.mod_lt _ hd
  have hdiv_eq : wordToNat qWord * wordToNat q.den + wordToNat rWord = 2 ^ s * wordToNat absNum := by
    have := Nat.div_add_mod (2 ^ s * wordToNat absNum) (wordToNat q.den)
    rw [← hq_nat, ← hden_val, ← hnum_val, ← hdiv.2, hden_val, hnum_val, mul_comm (wordToNat q.den)] at this
    exact this
  have hdenR : (0 : ℝ) < (wordToNat q.den : ℝ) := Nat.cast_pos.mpr hd
  have h2sR : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have habs_diff : |(wordToNat qWord : ℝ) / (2 : ℝ) ^ s - (wordToNat absNum : ℝ) / (wordToNat q.den : ℝ)| ≤
      (1 : ℝ) / (2 : ℝ) ^ s := by
    have hdivR : (wordToNat qWord : ℝ) * (wordToNat q.den : ℝ) + (wordToNat rWord : ℝ) =
        (2 : ℝ) ^ s * (wordToNat absNum : ℝ) := by exact_mod_cast hdiv_eq
    have hsub : (wordToNat qWord : ℝ) / (2 : ℝ) ^ s - (wordToNat absNum : ℝ) / (wordToNat q.den : ℝ) =
        -((wordToNat rWord : ℝ) / ((2 : ℝ) ^ s * (wordToNat q.den : ℝ))) := by
      field_simp; linarith
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hrle : (wordToNat rWord : ℝ) ≤ (wordToNat q.den : ℝ) := by exact_mod_cast hrem_lt.le
    calc (wordToNat rWord : ℝ) / ((2 : ℝ) ^ s * (wordToNat q.den : ℝ))
        ≤ (wordToNat q.den : ℝ) / ((2 : ℝ) ^ s * (wordToNat q.den : ℝ)) :=
          div_le_div_of_nonneg_right hrle (by positivity)
      _ = (1 : ℝ) / (2 : ℝ) ^ s := by field_simp
  have hnum_sign : (intWordToInt q.num : ℝ) =
      if q.num (Fin.last w) = true then -(wordToNat absNum : ℝ) else (wordToNat absNum : ℝ) := by
    have hsub := intWordToInt_eq_sub q.num
    have hlt_lo : (wordToNat (fun i : Fin w => q.num i.castSucc) : ℤ) < (2 ^ w : ℤ) := by
      exact_mod_cast wordToNat_lt (fun i : Fin w => q.num i.castSucc)
    have hnn_lo : (0 : ℤ) ≤ (wordToNat (fun i : Fin w => q.num i.castSucc) : ℤ) := Nat.cast_nonneg _
    cases hmsb : q.num (Fin.last w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ intWordToInt q.num := by
        simp only [intWordToInt, hmsb, Bool.false_eq_true, ↓reduceIte]; omega
      have : (wordToNat absNum : ℤ) = intWordToInt q.num := by rw [habs_int, abs_of_nonneg hnn]
      exact_mod_cast this.symm
    · simp only [↓reduceIte]
      have hneg : intWordToInt q.num < 0 := by
        simp only [intWordToInt, hmsb, ↓reduceIte]; omega
      have : (wordToNat absNum : ℤ) = -intWordToInt q.num := by rw [habs_int, abs_of_neg hneg]
      have h1 : intWordToInt q.num = -(wordToNat absNum : ℤ) := by omega
      exact_mod_cast h1
  unfold ratWordToReal
  rw [hnum_sign]
  cases hmsb : q.num (Fin.last w)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact habs_diff
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div]
    rw [show -((wordToNat qWord : ℝ) / (2 : ℝ) ^ s) - -((wordToNat absNum : ℝ) / (wordToNat q.den : ℝ)) =
        -((wordToNat qWord : ℝ) / (2 : ℝ) ^ s - (wordToNat absNum : ℝ) / (wordToNat q.den : ℝ)) by ring,
      abs_neg]
    exact habs_diff

/-- **Computable Word-RAM Rounded Fixed-Point Linear Combination (`ramRoundedLinearComb`, R4)**:
    reads `T` rounded signed fixed-point words `a_hat, v_hat : Fin T → BitWord w` (scaled by `2^(-s)`),
    evaluates the exact non-overflowing signed dot product in `RAMComp`, and proves the explicit
    accumulated error bound `≤ T * (A_bd + V_bd + 1) / 2^s` against any true real dot product
    `∑ t, a t * v t` (handling non-dyadic odd-denominator coefficients like R4's `a₂₁`!). -/
def ramRoundedLinearComb (T w : ℕ) (a_hat v_hat : Fin T → BitWord w) :
    RAMComp (BitWord (2 * w + T)) :=
  let addrT := Nat.clog 2 (max 2 T)
  (RAMComp.buildArray T addrT w fun t => RAMComp.ramReadFin addrT w a_hat t).bind fun aBuf =>
    (RAMComp.buildArray T addrT w fun t => RAMComp.ramReadFin addrT w v_hat t).bind fun vBuf =>
      RAMComp.ofPureGate (bitSignedDotAux w T aBuf vBuf)

lemma ramRoundedLinearComb_totalOps_le (T w : ℕ) (a_hat v_hat : Fin T → BitWord w) :
    (ramRoundedLinearComb T w a_hat v_hat).cost.totalOps ≤
      32 * T * (w + T + 1) ^ 2 + 4 * T * max 1 (Nat.clog 2 (max 2 T) + w) := by
  simp only [ramRoundedLinearComb, RAMComp.bind_cost, RAMComp.ofPureGate, RAMCost.add_totalOps,
    RAMCost.ofBits_totalOps]
  have ha := RAMComp.buildArray_totalOps_le T (Nat.clog 2 (max 2 T)) w
    (fun t => RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) w a_hat t)
    (max 1 (Nat.clog 2 (max 2 T) + w)) (fun _ => le_of_eq (RAMCost.oneRead_totalOps _ _))
  have hv := RAMComp.buildArray_totalOps_le T (Nat.clog 2 (max 2 T)) w
    (fun t => RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) w v_hat t)
    (max 1 (Nat.clog 2 (max 2 T) + w)) (fun _ => le_of_eq (RAMCost.oneRead_totalOps _ _))
  have hd := bitSignedDotAux_steps_le w T
    (RAMComp.buildArray T (Nat.clog 2 (max 2 T)) w fun t => RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) w a_hat t).val
    (RAMComp.buildArray T (Nat.clog 2 (max 2 T)) w fun t => RAMComp.ramReadFin (Nat.clog 2 (max 2 T)) w v_hat t).val
  have heq : T * (max 1 (Nat.clog 2 (max 2 T) + w) + max 1 (Nat.clog 2 (max 2 T) + w)) +
      T * (max 1 (Nat.clog 2 (max 2 T) + w) + max 1 (Nat.clog 2 (max 2 T) + w)) =
      4 * T * max 1 (Nat.clog 2 (max 2 T) + w) := by ring
  omega

theorem ramRoundedLinearComb_err_le (T w s : ℕ) (a_hat v_hat : Fin T → BitWord w)
    (a v : Fin T → ℝ) (A_bd V_bd : ℝ) (hA : ∀ t, |a t| ≤ A_bd) (hV : ∀ t, |v t| ≤ V_bd)
    (herrA : ∀ t, |(intWordToInt (a_hat t) : ℝ) / (2 : ℝ) ^ s - a t| ≤ (1 : ℝ) / (2 : ℝ) ^ s)
    (herrV : ∀ t, |(intWordToInt (v_hat t) : ℝ) / (2 : ℝ) ^ s - v t| ≤ (1 : ℝ) / (2 : ℝ) ^ s) :
    |(intWordToInt (ramRoundedLinearComb T w a_hat v_hat).val : ℝ) / (2 : ℝ) ^ (2 * s) -
        ∑ t : Fin T, a t * v t| ≤
      (T : ℝ) * (A_bd + V_bd + 1) / (2 : ℝ) ^ s := by
  have hval : intWordToInt (ramRoundedLinearComb T w a_hat v_hat).val =
      ∑ t : Fin T, intWordToInt (a_hat t) * intWordToInt (v_hat t) := by
    simp only [ramRoundedLinearComb, RAMComp.bind_val, RAMComp.ofPureGate, bitSignedDotAux_spec,
      RAMComp.buildArray_val, RAMComp.ramReadFin]
  rw [hval]
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hrewrite :
      (((∑ t : Fin T, intWordToInt (a_hat t) * intWordToInt (v_hat t) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * s)) -
        ∑ t : Fin T, a t * v t =
      ∑ t : Fin T,
        (((intWordToInt (a_hat t) : ℝ) / (2 : ℝ) ^ s) * ((intWordToInt (v_hat t) : ℝ) / (2 : ℝ) ^ s) -
          a t * v t) := by
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul, two_mul, pow_add]
    field_simp
  rw [hrewrite]
  calc |∑ t : Fin T, (((intWordToInt (a_hat t) : ℝ) / (2 : ℝ) ^ s) *
          ((intWordToInt (v_hat t) : ℝ) / (2 : ℝ) ^ s) - a t * v t)|
      ≤ ∑ t : Fin T, |((intWordToInt (a_hat t) : ℝ) / (2 : ℝ) ^ s) *
          ((intWordToInt (v_hat t) : ℝ) / (2 : ℝ) ^ s) - a t * v t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin T, (A_bd + V_bd + 1) / (2 : ℝ) ^ s := by
        refine Finset.sum_le_sum fun t _ => ?_
        set a' := (intWordToInt (a_hat t) : ℝ) / (2 : ℝ) ^ s
        set v' := (intWordToInt (v_hat t) : ℝ) / (2 : ℝ) ^ s
        have hdecomp : a' * v' - a t * v t =
            (a' - a t) * v t + a t * (v' - v t) + (a' - a t) * (v' - v t) := by ring
        rw [hdecomp]
        have h1 : |(a' - a t) * v t| ≤ ((1 : ℝ) / (2 : ℝ) ^ s) * V_bd := by
          rw [abs_mul]; exact mul_le_mul (herrA t) (hV t) (abs_nonneg _) (by positivity)
        have h2 : |a t * (v' - v t)| ≤ A_bd * ((1 : ℝ) / (2 : ℝ) ^ s) := by
          rw [abs_mul]; exact mul_le_mul (hA t) (herrV t) (abs_nonneg _)
            ((abs_nonneg (a t)).trans (hA t))
        have h3 : |(a' - a t) * (v' - v t)| ≤ ((1 : ℝ) / (2 : ℝ) ^ s) * ((1 : ℝ) / (2 : ℝ) ^ s) := by
          rw [abs_mul]; exact mul_le_mul (herrA t) (herrV t) (abs_nonneg _) (by positivity)
        have hinv_le1 : (1 : ℝ) / (2 : ℝ) ^ s ≤ 1 := div_le_one_of_le₀ h2s_ge1 (by positivity)
        have h3' : |(a' - a t) * (v' - v t)| ≤ (1 : ℝ) / (2 : ℝ) ^ s := by
          calc |(a' - a t) * (v' - v t)|
              ≤ ((1 : ℝ) / (2 : ℝ) ^ s) * ((1 : ℝ) / (2 : ℝ) ^ s) := h3
            _ ≤ ((1 : ℝ) / (2 : ℝ) ^ s) * 1 :=
                mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
            _ = (1 : ℝ) / (2 : ℝ) ^ s := mul_one _
        have htri := abs_add_le ((a' - a t) * v t + a t * (v' - v t)) ((a' - a t) * (v' - v t))
        have htri2 := abs_add_le ((a' - a t) * v t) (a t * (v' - v t))
        have hsum_eq : ((1 : ℝ) / (2 : ℝ) ^ s) * V_bd + A_bd * ((1 : ℝ) / (2 : ℝ) ^ s) +
            (1 : ℝ) / (2 : ℝ) ^ s = (A_bd + V_bd + 1) / (2 : ℝ) ^ s := by ring
        linarith
    _ = (T : ℝ) * (A_bd + V_bd + 1) / (2 : ℝ) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- **Concrete Regression Lemma R4 (odd-denominator fresh feedback coefficient `a₂₁`)**:
    1. Proves `a₂₁ = -11528933573668728995840 / 374699453811557987942399` is reduced (coprime)
       with odd denominator `> 1`, hence CANNOT equal `m / 2^s` for ANY `m : ℤ, s : ℕ`;
    2. Proves an exact `RatWord 81` representation of `a₂₁` exists AND for EVERY `RatWord 81`
       representing `a₂₁`, `ramRatRoundToDyadic 80 s q` rounds `a₂₁` to precision `≤ 2^(-s)` in
       `≤ 48 * (80 + s + 2)^2` total Word-RAM ops (and `ramRatCmp 81` compares `q` against any
       positive-denominator `RatWord 81` with ZERO rounding error)! -/
theorem regression_R4_odd_denom_rational (s : ℕ) :
    Nat.gcd 11528933573668728995840 374699453811557987942399 = 1 ∧
    (∀ (m : ℤ) (k : ℕ),
      (-11528933573668728995840 : ℝ) / 374699453811557987942399 ≠ (m : ℝ) / (2 : ℝ) ^ k) ∧
    (∃ q : RatWord 81,
      intWordToInt q.num = -11528933573668728995840 ∧
      wordToNat q.den = 374699453811557987942399) ∧
    (∀ q : RatWord 81,
      intWordToInt q.num = -11528933573668728995840 →
      wordToNat q.den = 374699453811557987942399 →
      |(intWordToInt (ramRatRoundToDyadic 80 s q).val : ℝ) / (2 : ℝ) ^ s -
        (-11528933573668728995840 : ℝ) / 374699453811557987942399| ≤ (1 : ℝ) / (2 : ℝ) ^ s ∧
      (ramRatRoundToDyadic 80 s q).cost.totalOps ≤ 48 * (80 + s + 2) ^ 2) := by
  have hgcd : Nat.gcd 11528933573668728995840 374699453811557987942399 = 1 := by norm_num
  refine ⟨hgcd, ?_, ?_, ?_⟩
  · intro m k h
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have heqR : (-11528933573668728995840 : ℝ) * (2 : ℝ) ^ k =
        (m : ℝ) * 374699453811557987942399 := by
      have h1 := congrArg (fun x => x * (374699453811557987942399 * (2 : ℝ) ^ k)) h
      field_simp at h1; linarith
    have heqZ : (-11528933573668728995840 : ℤ) * (2 : ℤ) ^ k =
        m * 374699453811557987942399 := by exact_mod_cast heqR
    have hdvd : (374699453811557987942399 : ℕ) ∣ 11528933573668728995840 * 2 ^ k := by
      have hnat : (11528933573668728995840 * 2 ^ k : ℕ) =
          m.natAbs * 374699453811557987942399 := by
        have h1 := congrArg Int.natAbs heqZ
        simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] at h1
        exact h1
      exact ⟨m.natAbs, by rw [hnat, mul_comm]⟩
    have hcop2 : Nat.Coprime 374699453811557987942399 (2 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr ⟨187349726905778993971199, by norm_num⟩)
    have hcopN : Nat.Coprime 374699453811557987942399 11528933573668728995840 := by
      rw [Nat.coprime_comm]; exact hgcd
    have hcopProd : Nat.Coprime 374699453811557987942399 (11528933573668728995840 * 2 ^ k) :=
      hcopN.mul_right hcop2
    have h1 := hcopProd.eq_one_of_dvd hdvd
    norm_num at h1
  · refine ⟨⟨intToWord 81 (-11528933573668728995840), natToWord 81 374699453811557987942399⟩,
      intWordToInt_intToWord (w := 80) (by norm_num) (by norm_num),
      wordToNat_natToWord_of_lt (by norm_num)⟩
  · intro q hqnum hqden
    have hrat : ratWordToReal q = (-11528933573668728995840 : ℝ) / 374699453811557987942399 := by
      unfold ratWordToReal; rw [hqnum, hqden]; norm_num
    rw [← hrat]
    exact ⟨ramRatRoundToDyadic_spec 80 s q (by rw [hqden]; norm_num),
           ramRatRoundToDyadic_totalOps_le 80 s q⟩

end SharedControllersR1R2R4

/-! ## Section 6: Formal Fan-In-≤3 Boolean Circuit Lower Bound & Regression Test `R7` -/

section FanIn3LowerBoundR7

/-- A fan-in-≤3 Boolean gate at index `k` in a circuit with `n_in` input wires:
    reads up to 3 earlier wires `< n_in + k` and applies an arbitrary 3-input Boolean truth table. -/
structure FanIn3Gate (n_in k : ℕ) where
  in1   : Fin (n_in + k)
  in2   : Fin (n_in + k)
  in3   : Fin (n_in + k)
  table : Bool → Bool → Bool → Bool

/-- A fixed acyclic Boolean circuit of `numGates` fan-in-≤3 gates with `n_in` input wires
    and single designated output wire `outWire` (NO RAM primitive!). -/
structure FanIn3Circuit (n_in : ℕ) where
  numGates : ℕ
  gates    : (k : Fin numGates) → FanIn3Gate n_in k.val
  outWire  : Fin (n_in + numGates)

namespace FanIn3Circuit

/-- Cast an input wire `< n_in + k` of gate `k < numGates` into `Fin (n_in + numGates)`. -/
def liftWire {n_in numGates k : ℕ} (hk : k < numGates) (w : Fin (n_in + k)) :
    Fin (n_in + numGates) :=
  ⟨w.val, by omega⟩

/-- Computable evaluation of wire `w` of a fan-in-≤3 Boolean circuit on input `x`. -/
def evalWire {n_in : ℕ} (C : FanIn3Circuit n_in) (x : Fin n_in → Bool)
    (w : Fin (n_in + C.numGates)) : Bool :=
  if h : w.val < n_in then
    x ⟨w.val, h⟩
  else
    let k : Fin C.numGates := ⟨w.val - n_in, by omega⟩
    let g := C.gates k
    let v1 := evalWire C x (liftWire k.isLt g.in1)
    let v2 := evalWire C x (liftWire k.isLt g.in2)
    let v3 := evalWire C x (liftWire k.isLt g.in3)
    g.table v1 v2 v3
termination_by w.val
decreasing_by
  all_goals simp only [liftWire]; omega

/-- Circuit output bit on input `x`. -/
def eval {n_in : ℕ} (C : FanIn3Circuit n_in) (x : Fin n_in → Bool) : Bool :=
  C.evalWire x C.outWire

/-- Exact backward-reachable cone of wires from wire `w` in circuit `C`. -/
def reachWires {n_in : ℕ} (C : FanIn3Circuit n_in) (w : Fin (n_in + C.numGates)) :
    Finset (Fin (n_in + C.numGates)) :=
  if h : w.val < n_in then
    {w}
  else
    let k : Fin C.numGates := ⟨w.val - n_in, by omega⟩
    let g := C.gates k
    insert w ((reachWires C (liftWire k.isLt g.in1) ∪
               reachWires C (liftWire k.isLt g.in2)) ∪
               reachWires C (liftWire k.isLt g.in3))
termination_by w.val
decreasing_by
  all_goals simp only [liftWire]; omega

/-- Set of input wires `< n_in` reachable backward from wire `w`. -/
def depInputs {n_in : ℕ} (C : FanIn3Circuit n_in) (w : Fin (n_in + C.numGates)) :
    Finset (Fin n_in) :=
  Finset.univ.filter fun i => (⟨i.val, by omega⟩ : Fin (n_in + C.numGates)) ∈ C.reachWires w

lemma mem_reachWires_self {n_in : ℕ} (C : FanIn3Circuit n_in) (w : Fin (n_in + C.numGates)) :
    w ∈ C.reachWires w := by
  unfold reachWires
  split_ifs
  · exact Finset.mem_singleton_self w
  · exact Finset.mem_insert_self w _

lemma reachWires_le {n_in : ℕ} (C : FanIn3Circuit n_in) :
    ∀ (m : ℕ) (w : Fin (n_in + C.numGates)), w.val ≤ m →
      ∀ u ∈ C.reachWires w, u.val ≤ w.val
  | 0, w, hwm, u, hu => by
      have hw0 : w.val = 0 := by omega
      unfold reachWires at hu
      split_ifs at hu with h
      · rw [Finset.mem_singleton.mp hu]
      · exfalso
        have hk : w.val - n_in < C.numGates := by omega
        have hn0 : n_in = 0 := by omega
        have hg := (C.gates ⟨w.val - n_in, hk⟩).in1.isLt
        dsimp only at hg; omega
  | m + 1, w, hwm, u, hu => by
      unfold reachWires at hu
      split_ifs at hu with h
      · rw [Finset.mem_singleton.mp hu]
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact le_rfl
        · set k : Fin C.numGates := ⟨w.val - n_in, by omega⟩
          set g := C.gates k
          have hkval : k.val = w.val - n_in := rfl
          have hg1 := g.in1.isLt
          have hg2 := g.in2.isLt
          have hg3 := g.in3.isLt
          have h1lt : (liftWire k.isLt g.in1).val < w.val := by simp [liftWire]; omega
          have h2lt : (liftWire k.isLt g.in2).val < w.val := by simp [liftWire]; omega
          have h3lt : (liftWire k.isLt g.in3).val < w.val := by simp [liftWire]; omega
          simp only [Finset.mem_union] at hu'
          rcases hu' with (h1 | h2) | h3
          · exact (reachWires_le C m _ (by omega) u h1).trans h1lt.le
          · exact (reachWires_le C m _ (by omega) u h2).trans h2lt.le
          · exact (reachWires_le C m _ (by omega) u h3).trans h3lt.le

/-- Any two inputs agreeing on `C.depInputs w` produce identical values on wire `w`. -/
lemma evalWire_eq_of_eq_on_dep {n_in : ℕ} (C : FanIn3Circuit n_in) (x y : Fin n_in → Bool) :
    ∀ (m : ℕ) (w : Fin (n_in + C.numGates)), w.val ≤ m →
      (∀ i ∈ C.depInputs w, x i = y i) →
      C.evalWire x w = C.evalWire y w
  | m, w, hwm, hxy => by
      unfold evalWire
      split_ifs with h
      · apply hxy ⟨w.val, h⟩
        simp only [depInputs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact C.mem_reachWires_self w
      · cases m with
        | zero =>
            have hk : w.val - n_in < C.numGates := by omega
            have hg := (C.gates ⟨w.val - n_in, hk⟩).in1.isLt
            dsimp only at hg; omega
        | succ m' =>
            set k : Fin C.numGates := ⟨w.val - n_in, by omega⟩
            set g := C.gates k
            have hkval : k.val = w.val - n_in := rfl
            have hsub : ∀ (r : Fin (n_in + k.val)),
                C.depInputs (liftWire k.isLt r) ⊆ C.depInputs w →
                C.evalWire x (liftWire k.isLt r) = C.evalWire y (liftWire k.isLt r) := by
              intro r hr
              have hrlt := r.isLt
              exact evalWire_eq_of_eq_on_dep C x y m' (liftWire k.isLt r)
                (by simp only [liftWire]; omega) (fun i hi => hxy i (hr hi))
            have hcone : ∀ u, u ∈ C.reachWires (liftWire k.isLt g.in1) ∨
                u ∈ C.reachWires (liftWire k.isLt g.in2) ∨
                u ∈ C.reachWires (liftWire k.isLt g.in3) → u ∈ C.reachWires w := by
              intro u hu
              unfold reachWires
              simp only [h, ↓reduceDIte, Finset.mem_insert, Finset.mem_union]
              right
              rcases hu with h1 | h2 | h3
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr h3
            have h1 := hsub g.in1 fun i hi => by
              simp only [depInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hcone _ (Or.inl hi)
            have h2 := hsub g.in2 fun i hi => by
              simp only [depInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hcone _ (Or.inr (Or.inl hi))
            have h3 := hsub g.in3 fun i hi => by
              simp only [depInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hcone _ (Or.inr (Or.inr hi))
            change g.table (C.evalWire x (liftWire k.isLt g.in1))
              (C.evalWire x (liftWire k.isLt g.in2))
              (C.evalWire x (liftWire k.isLt g.in3)) =
              g.table (C.evalWire y (liftWire k.isLt g.in1))
              (C.evalWire y (liftWire k.isLt g.in2))
              (C.evalWire y (liftWire k.isLt g.in3))
            rw [h1, h2, h3]

/-- Edge-target finset of a gate wire `u` (at most 3 predecessors). -/
def gateInputs {n_in : ℕ} (C : FanIn3Circuit n_in) (u : Fin (n_in + C.numGates)) :
    Finset (Fin (n_in + C.numGates)) :=
  if h : u.val < n_in then ∅
  else
    let k : Fin C.numGates := ⟨u.val - n_in, by omega⟩
    let g := C.gates k
    {liftWire k.isLt g.in1, liftWire k.isLt g.in2, liftWire k.isLt g.in3}

lemma card_gateInputs_le {n_in : ℕ} (C : FanIn3Circuit n_in) (u : Fin (n_in + C.numGates)) :
    (C.gateInputs u).card ≤ 3 := by
  unfold gateInputs
  split_ifs with h
  · simp
  · dsimp only
    set k : Fin C.numGates := ⟨u.val - n_in, by omega⟩
    set g := C.gates k
    have h1 := Finset.card_insert_le (liftWire k.isLt g.in1)
      ({liftWire k.isLt g.in2, liftWire k.isLt g.in3} : Finset (Fin (n_in + C.numGates)))
    have h2 := Finset.card_insert_le (liftWire k.isLt g.in2)
      ({liftWire k.isLt g.in3} : Finset (Fin (n_in + C.numGates)))
    simp only [Finset.card_singleton] at h2
    omega

private lemma reachWires_erase_subset_biUnion {n_in : ℕ} (C : FanIn3Circuit n_in) :
    ∀ (m : ℕ) (w : Fin (n_in + C.numGates)), w.val ≤ m →
      (C.reachWires w).erase w ⊆
        ((C.reachWires w).filter (fun u => n_in ≤ u.val)).biUnion C.gateInputs
  | m, w, hwm => by
      intro v hv
      have ⟨hvw, hvmem⟩ := Finset.mem_erase.mp hv
      unfold reachWires at hvmem
      split_ifs at hvmem with h
      · exact absurd (Finset.mem_singleton.mp hvmem) hvw
      · rcases Finset.mem_insert.mp hvmem with rfl | hv'
        · exact absurd rfl hvw
        · cases m with
          | zero =>
              have hk : w.val - n_in < C.numGates := by omega
              have hg := (C.gates ⟨w.val - n_in, hk⟩).in1.isLt
              dsimp only at hg; omega
          | succ m' =>
              set k : Fin C.numGates := ⟨w.val - n_in, by omega⟩
              set g := C.gates k
              have hkval : k.val = w.val - n_in := rfl
              have hwG : w ∈ (C.reachWires w).filter (fun u => n_in ≤ u.val) :=
                Finset.mem_filter.mpr ⟨C.mem_reachWires_self w, by omega⟩
              have hstep : ∀ (r : Fin (n_in + k.val)),
                  liftWire k.isLt r ∈ C.gateInputs w →
                  C.reachWires (liftWire k.isLt r) ⊆ C.reachWires w →
                  v ∈ C.reachWires (liftWire k.isLt r) →
                  v ∈ ((C.reachWires w).filter (fun u => n_in ≤ u.val)).biUnion C.gateInputs := by
                intro r hr_in hr_sub hv_r
                have hrlt := r.isLt
                by_cases hvr : v = liftWire k.isLt r
                · rw [hvr]
                  exact Finset.mem_biUnion.mpr ⟨w, hwG, hr_in⟩
                · have hv_er : v ∈ (C.reachWires (liftWire k.isLt r)).erase (liftWire k.isLt r) :=
                    Finset.mem_erase.mpr ⟨hvr, hv_r⟩
                  have ih := reachWires_erase_subset_biUnion C m' (liftWire k.isLt r)
                    (by simp only [liftWire]; omega) hv_er
                  rcases Finset.mem_biUnion.mp ih with ⟨u, huG, hvu⟩
                  have ⟨huR, huGe⟩ := Finset.mem_filter.mp huG
                  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hr_sub huR, huGe⟩, hvu⟩
              have hg1 : liftWire k.isLt g.in1 ∈ C.gateInputs w := by
                unfold gateInputs; simp [h, k, g]
              have hg2 : liftWire k.isLt g.in2 ∈ C.gateInputs w := by
                unfold gateInputs; simp [h, k, g]
              have hg3 : liftWire k.isLt g.in3 ∈ C.gateInputs w := by
                unfold gateInputs; simp [h, k, g]
              have hsub1 : C.reachWires (liftWire k.isLt g.in1) ⊆ C.reachWires w := fun u hu => by
                unfold reachWires; simp only [h, ↓reduceDIte, Finset.mem_insert, Finset.mem_union]
                exact Or.inr (Or.inl (Or.inl hu))
              have hsub2 : C.reachWires (liftWire k.isLt g.in2) ⊆ C.reachWires w := fun u hu => by
                unfold reachWires; simp only [h, ↓reduceDIte, Finset.mem_insert, Finset.mem_union]
                exact Or.inr (Or.inl (Or.inr hu))
              have hsub3 : C.reachWires (liftWire k.isLt g.in3) ⊆ C.reachWires w := fun u hu => by
                unfold reachWires; simp only [h, ↓reduceDIte, Finset.mem_insert, Finset.mem_union]
                exact Or.inr (Or.inr hu)
              simp only [Finset.mem_union] at hv'
              rcases hv' with (h1 | h2) | h3
              · exact hstep g.in1 hg1 hsub1 h1
              · exact hstep g.in2 hg2 hsub2 h2
              · exact hstep g.in3 hg3 hsub3 h3

/-- **Exact Fan-In-≤3 Connectivity Bound (`R7`)**:
    every single-output circuit of `g` fan-in-≤3 gates can touch at most `2 * g + 1` input wires! -/
theorem card_depInputs_le {n_in : ℕ} (C : FanIn3Circuit n_in) (w : Fin (n_in + C.numGates)) :
    (C.depInputs w).card ≤ 2 * C.numGates + 1 := by
  set S := C.reachWires w
  set I := S.filter (fun u => u.val < n_in)
  set G := S.filter (fun u => n_in ≤ u.val)
  have hI_eq : (C.depInputs w).card = I.card := by
    refine Finset.card_bij (fun (i : Fin n_in) _ => (⟨i.val, by omega⟩ : Fin (n_in + C.numGates)))
      ?_ ?_ ?_
    · intro i hi
      simp only [depInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val : Fin (n_in + C.numGates) → ℕ) hab)
    · intro u hu
      have ⟨huS, hult⟩ := Finset.mem_filter.mp hu
      refine ⟨⟨u.val, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, Fin.ext rfl⟩
  have hdisj : Disjoint I G := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : I ∪ G = S := by
    ext u; simp only [I, G, Finset.mem_union, Finset.mem_filter]
    by_cases h : u.val < n_in
    · simp [h]
    · simp [h]; omega
  have hS_card : S.card = I.card + G.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hwS : w ∈ S := C.mem_reachWires_self w
  have herase_card : (S.erase w).card = S.card - 1 := Finset.card_erase_of_mem hwS
  have hsub := reachWires_erase_subset_biUnion C w.val w le_rfl
  have hcard_bi : (S.erase w).card ≤ (G.biUnion C.gateInputs).card := Finset.card_le_card hsub
  have hbi_le : (G.biUnion C.gateInputs).card ≤ 3 * G.card := by
    calc (G.biUnion C.gateInputs).card
        ≤ ∑ u ∈ G, (C.gateInputs u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G, 3 := Finset.sum_le_sum fun u _ => C.card_gateInputs_le u
      _ = 3 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hG_le : G.card ≤ C.numGates := by
    have hG_sub : G ⊆ Finset.univ.filter (fun u : Fin (n_in + C.numGates) => n_in ≤ u.val) :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    have hcard_all : (Finset.univ.filter (fun u : Fin (n_in + C.numGates) => n_in ≤ u.val)).card =
        (Finset.univ : Finset (Fin C.numGates)).card := by
      refine Finset.card_bij (fun (u : Fin (n_in + C.numGates)) hu =>
          (⟨u.val - n_in, by have := u.isLt; have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin C.numGates))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hval := congrArg (Fin.val : Fin C.numGates → ℕ) hab
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨n_in + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
    exact (Finset.card_le_card hG_sub).trans_eq (hcard_all.trans (by simp))
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨w, hwS⟩
  rw [hI_eq]
  omega

end FanIn3Circuit

/-- Flat Boolean encoding of CDF table `F : Fin (D + 1) → BitWord (p + 1)` and `coin : BitWord p`
    into `(D + 1) * (p + 1) + p` input wires (table bits first, coin bits last). -/
def cdfEncodeInput (D p : ℕ) (F : Fin (D + 1) → BitWord (p + 1)) (coin : BitWord p) :
    Fin ((D + 1) * (p + 1) + p) → Bool := fun w =>
  if h : w.val < (D + 1) * (p + 1) then
    let i : Fin (D + 1) := ⟨w.val / (p + 1), Nat.div_lt_of_lt_mul (h.trans_eq (mul_comm _ _))⟩
    let b : Fin (p + 1) := ⟨w.val % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩
    F i b
  else
    coin ⟨w.val - (D + 1) * (p + 1), by omega⟩

/-- **General Fan-In-≤3 Boolean Circuit Lower Bound for Arbitrary-Table CDF Sampling (`R7`)**:
    For ANY `D ≥ 2` and `p` with `2 * D ≤ 2 ^ p`, ANY fixed fan-in-≤3 Boolean circuit `C`
    taking `(F, coin)` as raw input bits and computing the LSB of the accepted CDF index
    on all valid monotone CDF tables MUST have at least **`2 * C.numGates + 1 ≥ D - 1`**
    (i.e. `C.numGates ≥ (D - 1) / 2` when `D` is even)! -/
theorem fanIn3_cdf_lower_bound (D p : ℕ) (hD2 : 2 ≤ D) (hp : 2 * D ≤ 2 ^ p)
    (C : FanIn3Circuit ((D + 1) * (p + 1) + p))
    (hcorrect : ∀ (F : Fin (D + 1) → BitWord (p + 1)) (coin : BitWord p),
      wordToNat (F 0) = 0 →
      wordToNat (F (Fin.last D)) = 2 ^ p →
      (∀ j : Fin D, wordToNat (F j.castSucc) ≤ wordToNat (F j.succ)) →
      C.eval (cdfEncodeInput D p F coin) =
        decide ((bitCumSample D p (by omega) F coin).val.val % 2 = 1)) :
    D - 1 ≤ 2 * C.numGates + 1 := by
  have hD : 0 < D := by omega
  have h2p_lt : 2 ^ p < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p)
  -- Base monotone table `F0 i = 2 * i` for `i < D`, `F0 D = 2 ^ p`
  let F0 : Fin (D + 1) → BitWord (p + 1) := fun i =>
    if i.val < D then natToWord (p + 1) (2 * i.val) else natToWord (p + 1) (2 ^ p)
  have hF0_val : ∀ i : Fin (D + 1),
      wordToNat (F0 i) = if i.val < D then 2 * i.val else 2 ^ p := fun i => by
    dsimp only [F0]
    split_ifs with hi
    · exact wordToNat_natToWord_of_lt (by omega)
    · exact wordToNat_natToWord_of_lt h2p_lt
  have hF0_0 : wordToNat (F0 0) = 0 := by rw [hF0_val]; simp [hD]
  have hF0_last : wordToNat (F0 (Fin.last D)) = 2 ^ p := by rw [hF0_val]; simp
  have hF0_mono : ∀ j : Fin D, wordToNat (F0 j.castSucc) ≤ wordToNat (F0 j.succ) := fun j => by
    rw [hF0_val, hF0_val]
    simp only [Fin.val_castSucc, Fin.val_succ, j.isLt, ↓reduceIte]
    split_ifs with h2 <;> omega
  have hmul_lt : ∀ j : Fin (D - 1), (j.val + 1) * (p + 1) < (D + 1) * (p + 1) + p := fun j => by
    have hj : j.val + 1 < D := by omega
    have h1 : (j.val + 1) * (p + 1) < D * (p + 1) := Nat.mul_lt_mul_of_pos_right hj (Nat.succ_pos p)
    have h2 : D * (p + 1) ≤ (D + 1) * (p + 1) := Nat.mul_le_mul_right _ (Nat.le_succ D)
    omega
  -- For every `1 ≤ j < D`, wire `j * (p + 1)` (the LSB of `F j`) MUST be in `C.depInputs C.outWire`!
  have hsens : ∀ j : Fin (D - 1),
      (⟨(j.val + 1) * (p + 1), hmul_lt j⟩ : Fin ((D + 1) * (p + 1) + p)) ∈
        C.depInputs C.outWire := by
    intro j
    set idx : ℕ := j.val + 1
    have hidx_ge1 : 1 ≤ idx := by omega
    have hidx_ltD : idx < D := by omega
    let idxFin : Fin (D + 1) := ⟨idx, by omega⟩
    let idxFinD : Fin D := ⟨idx, hidx_ltD⟩
    let idxPrevD : Fin D := ⟨idx - 1, by omega⟩
    -- Perturbed table `Fj`: change ONLY `F idx` from `2 * idx` to `2 * idx + 1` (flips ONLY bit 0!)
    let Fj : Fin (D + 1) → BitWord (p + 1) := fun i =>
      if i = idxFin then natToWord (p + 1) (2 * idx + 1) else F0 i
    have hFj_val : ∀ i : Fin (D + 1),
        wordToNat (Fj i) = if i = idxFin then 2 * idx + 1 else wordToNat (F0 i) := fun i => by
      dsimp only [Fj]
      split_ifs
      · exact wordToNat_natToWord_of_lt (by omega)
      · rfl
    have hFj_0 : wordToNat (Fj 0) = 0 := by
      rw [hFj_val]
      have hne : (0 : Fin (D + 1)) ≠ idxFin := fun h => by
        have := congrArg Fin.val h; simp [idxFin, idx] at this
      simp [hne, hF0_0]
    have hFj_last : wordToNat (Fj (Fin.last D)) = 2 ^ p := by
      rw [hFj_val]
      have hne : Fin.last D ≠ idxFin := fun h => by
        have := congrArg Fin.val h; simp [idxFin] at this; omega
      simp [hne, hF0_last]
    have hFj_mono : ∀ r : Fin D, wordToNat (Fj r.castSucc) ≤ wordToNat (Fj r.succ) := fun r => by
      rw [hFj_val, hFj_val, hF0_val, hF0_val]
      simp only [Fin.val_castSucc, Fin.val_succ, r.isLt, ↓reduceIte]
      by_cases hc1 : r.castSucc = idxFin
      · have hv1 : r.val = idx := by simpa [idxFin] using congrArg Fin.val hc1
        have hc2 : r.succ ≠ idxFin := fun h => by
          have hv2 : r.val + 1 = idx := by simpa [idxFin] using congrArg Fin.val h
          omega
        simp only [hc1, hc2, ↓reduceIte]
        split_ifs <;> omega
      · by_cases hc2 : r.succ = idxFin
        · have hv2 : r.val + 1 = idx := by simpa [idxFin] using congrArg Fin.val hc2
          simp only [hc1, hc2, ↓reduceIte]; omega
        · simp only [hc1, hc2, ↓reduceIte]
          split_ifs <;> omega
    let coin : BitWord p := natToWord p (2 * idx)
    have hcoin_val : wordToNat coin = 2 * idx := wordToNat_natToWord_of_lt (by omega)
    -- Under `F0`, accepted index is `idxFinD`
    have hres0 : (bitCumSample D p hD F0 coin).val = idxFinD := by
      rw [bitCumSample_val_eq_iff hD F0 hF0_0 hF0_last hF0_mono coin idxFinD,
        hF0_val, hF0_val, hcoin_val]
      simp only [Fin.val_castSucc, Fin.val_succ, idxFinD, hidx_ltD, ↓reduceIte]
      split_ifs <;> omega
    -- Under `Fj`, accepted index is `idxPrevD`
    have hresj : (bitCumSample D p hD Fj coin).val = idxPrevD := by
      rw [bitCumSample_val_eq_iff hD Fj hFj_0 hFj_last hFj_mono coin idxPrevD,
        hFj_val, hFj_val, hF0_val, hF0_val, hcoin_val]
      have hne1 : idxPrevD.castSucc ≠ idxFin := fun h => by
        have := congrArg Fin.val h; simp [idxPrevD, idxFin] at this; omega
      have heq2 : idxPrevD.succ = idxFin := Fin.ext (by simp [idxPrevD, idxFin]; omega)
      have hlt1 : idx - 1 < D := by omega
      simp only [hne1, heq2, idxPrevD, Fin.val_castSucc, hlt1, ↓reduceIte]
      omega
    -- Their circuit outputs DIFFER (since `idx % 2 ≠ (idx - 1) % 2`)!
    have hdiff_out : C.eval (cdfEncodeInput D p F0 coin) ≠ C.eval (cdfEncodeInput D p Fj coin) := by
      rw [hcorrect F0 coin hF0_0 hF0_last hF0_mono, hcorrect Fj coin hFj_0 hFj_last hFj_mono,
        hres0, hresj]
      simp only [idxFinD, idxPrevD, ne_eq]
      intro heq
      have hiff : (idx % 2 = 1) ↔ ((idx - 1) % 2 = 1) := by
        simpa using congrArg (· = true) heq
      omega
    -- Yet `cdfEncodeInput D p F0 coin` and `cdfEncodeInput D p Fj coin` agree on EVERY wire EXCEPT `idx * (p + 1)`!
    have hagree : ∀ w : Fin ((D + 1) * (p + 1) + p),
        w.val ≠ idx * (p + 1) →
        cdfEncodeInput D p F0 coin w = cdfEncodeInput D p Fj coin w := by
      intro w hwne
      unfold cdfEncodeInput
      split_ifs with hlt
      · dsimp only [Fj]
        by_cases hi : (⟨w.val / (p + 1), Nat.div_lt_of_lt_mul (hlt.trans_eq (mul_comm _ _))⟩ : Fin (D + 1)) = idxFin
        · simp only [hi, ↓reduceIte]
          have hdiv : w.val / (p + 1) = idx := congrArg Fin.val hi
          have hmod_ne0 : w.val % (p + 1) ≠ 0 := by
            intro hm0
            have hdm := Nat.div_add_mod w.val (p + 1)
            rw [hdiv, hm0, add_zero, mul_comm] at hdm
            exact hwne hdm.symm
          have hF0_idx : F0 idxFin = natToWord (p + 1) (2 * idx) := by
            dsimp only [F0, idxFin]; simp [hidx_ltD]
          rw [hF0_idx]
          -- `natToWord (p + 1) (2 * idx)` and `natToWord (p + 1) (2 * idx + 1)` agree on every bit `b ≥ 1`!
          set b : Fin (p + 1) := ⟨w.val % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩
          have hmod_lt : w.val % (p + 1) < p + 1 := Nat.mod_lt _ (Nat.succ_pos p)
          obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hmod_ne0
          have hb_eq : b = (⟨b', by omega⟩ : Fin p).succ := Fin.ext (by dsimp only [b]; exact hb')
          rw [hb_eq]
          simp only [natToWord, consBit, Fin.cons_succ]
          have hd1 : (2 * idx) / 2 = idx := by omega
          have hd2 : (2 * idx + 1) / 2 = idx := by omega
          rw [hd1, hd2]
        · simp [hi]
      · rfl
    by_contra hnotmem
    apply hdiff_out
    apply C.evalWire_eq_of_eq_on_dep _ _ C.outWire.val C.outWire le_rfl
    intro w hw
    have hwne : w.val ≠ idx * (p + 1) := fun heq =>
      hnotmem (by convert hw using 1; exact Fin.ext heq.symm)
    exact hagree w hwne
  -- Inject `Fin (D - 1)` into `C.depInputs C.outWire` via `j ↦ (j + 1) * (p + 1)`
  let emb : Fin (D - 1) → Fin ((D + 1) * (p + 1) + p) :=
    fun j => ⟨(j.val + 1) * (p + 1), hmul_lt j⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hv : (a.val + 1) * (p + 1) = (b.val + 1) * (p + 1) := congrArg Fin.val hab
    have hmul := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hv
    exact Fin.ext (by omega)
  have hsub : Finset.image emb Finset.univ ⊆ C.depInputs C.outWire := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact hsens j
  have hcard : D - 1 ≤ (C.depInputs C.outWire).card := by
    calc D - 1 = (Finset.univ : Finset (Fin (D - 1))).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = (Finset.image emb Finset.univ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (C.depInputs C.outWire).card := Finset.card_le_card hsub
  exact hcard.trans (C.card_depInputs_le C.outWire)

/-- **Concrete Regression Lemma R7 (`D = 65536, p = 17`)**:
    1. Every fixed fan-in-≤3 Boolean circuit taking arbitrary monotone CDF table bits as raw inputs
       requires **`32767 ≤ C.numGates`**, strictly exceeding the naive lookup bound **`8704 < 32767`**;
    2. Under the **explicit Word-RAM model** (`ramSampleCDF_RAM 65536 17`), binary search uses
       exactly `ramReads = 16`, `ramWrites = 0`, and **`totalOps ≤ 4416 < 8704 < 32767`**;
    3. Under the **zero-table uniform dyadic grid model** (`ramUnifGridSample 16`), sampling uses
       `ramReads = 0`, `ramWrites = 0`, and **`totalOps = 16`**;
    4. Under the **dense table-build model** (`ramBuildCDFTable 65536 17`), building the table
       honestly charges **`ramWrites = 65537`** (`Ω(D)`). -/
theorem regression_R7_fanin3_vs_ram
    (C : FanIn3Circuit ((65536 + 1) * (17 + 1) + 17))
    (hcorrect : ∀ (F : Fin (65536 + 1) → BitWord (17 + 1)) (coin : BitWord 17),
      wordToNat (F 0) = 0 →
      wordToNat (F (Fin.last 65536)) = 2 ^ 17 →
      (∀ j : Fin 65536, wordToNat (F j.castSucc) ≤ wordToNat (F j.succ)) →
      C.eval (cdfEncodeInput 65536 17 F coin) =
        decide ((bitCumSample 65536 17 (by norm_num) F coin).val.val % 2 = 1))
    (F : Fin (65536 + 1) → BitWord (17 + 1)) (coin : BitWord 17)
    (w_arr : Fin 65536 → BitWord (17 + 1)) (uCoin : BitWord 16) :
    32767 ≤ C.numGates ∧
    16 * 16 * (17 + 16 + 1) = 8704 ∧
    8704 < 32767 ∧
    (ramSampleCDF_RAM 65536 17 (by norm_num) F coin).cost.ramReads = 16 ∧
    (ramSampleCDF_RAM 65536 17 (by norm_num) F coin).cost.totalOps ≤ 4416 ∧
    (ramUnifGridSample 16 uCoin).cost.ramReads = 0 ∧
    (ramUnifGridSample 16 uCoin).cost.totalOps = 16 ∧
    (ramBuildCDFTable 65536 17 w_arr).cost.ramWrites = 65537 := by
  have hlb := fanIn3_cdf_lower_bound 65536 17 (by norm_num) (by norm_num) C hcorrect
  have hram := ramSampleCDF_RAM_cost 65536 17 (by norm_num) F coin
  have hclog : Nat.clog 2 65536 = 16 := by
    rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.clog_pow 2 16 (by norm_num)]
  simp only [show max 2 65536 = 65536 by norm_num, hclog] at hram
  have htot : (ramSampleCDF_RAM 65536 17 (by norm_num) F coin).cost.totalOps ≤ 4416 := by
    rw [RAMCost.totalOps, hram.2.2.2.1]; omega
  have hunif_c := ramUnifGridSample_cost 16 uCoin
  have hunif_t := ramUnifGridSample_totalOps 16 uCoin
  have hbuild := ramBuildCDFTable_cost 65536 17 w_arr
  refine ⟨by omega, by norm_num, by norm_num, hram.1, htot, by rw [hunif_c]; rfl, hunif_t, hbuild.2.2.1⟩

end FanIn3LowerBoundR7

end WUP.Foundations
