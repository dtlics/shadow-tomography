/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.SharpRetainedH3Core:
Core 2-Bank Run-Length Compression, Reversible Shift Operations, Kraus Equivalence,
and Certified Denominator-Cleared Word-RAM Readout for Item 08 (`H.3 · Main 2 retained · B`):
- Section 1 (100% Computable):
  1. Fixed-width `(M + P)`-bit unary run-length encoding `runEncodeVec` / `runDecodeVec`,
     reversible run scanner `runLookupStartLen`, bit-level shift-out `runDecrement` and
     shift-in `runIncrement`, zero-bank reset `zeroBankVec`, and explicit computable
     cyclic shift bijection `runShiftPerm` / `runShiftPermInv` (`app_keep.tex:253–257`).
  2. Explicit active + retiring 2-bank operational schedule (`TwoBankRegState`,
     `runTwoBankSchedule`) strictly separating `dataWires` from `auxWires = 2 * (M + P) + ancWires`
     with proved invariant that retiring banks are discarded and reset before reuse.
  3. Certified denominator-cleared Word-RAM threshold test (`ramKeepThreshold`,
     `ramKeepPeelingUpdate`) comparing `β_num² < 65536 * m * β_den²` via `RAMComp`
     1-bit Boolean gates with exact tie preservation (`β² = 65536 * m → false`).
- Section 2 (`noncomputable section`):
  1. Exact real-arithmetic bridge linking `ramKeepThreshold` / `ramKeepPeelingUpdate` to
     `keepEstVal` / `nextPeelingSigns` and dyadic grid `keepBetaRaw`.
  2. Compressed quantum operators (`compAnnih`, `compCreate`, `compZ`, `compY`), partial
     isometry `embedBank`, exact intertwining on `< P` counters, zero-count & truncation
     boundary annihilation, and 1-qubit / 2-qubit unitary block encodings
     (`compCounterDecUnitary`, `compCounterZUnitary`, `compCounterYUnitary`).
  3. Two-bank compressed pulse Hamiltonian `twoBankPulseH`, exact `twoBankPulseBlockEnc`,
     discard-retire-reset Kraus channel `twoBankRunState` with arbitrary external reference
     `ref`, exact equivalence `twoBankRunState_eq_projected_partialTrace` preserving arbitrary
     data-reference entanglement, and Heisenberg-pullback TV telescoping `cleanTwoBankSeq_tvDist_le`.
-/

import WUP.Foundations.RAMBitModel
import WUP.GeneralTomography.CompiledRetained

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

/-! ## Section 1: 100% Computable Run-Length Operations, 2-Bank Invariant & Word-RAM Readout -/

section ComputableRunLengthAndRAM

/-! ### 1.1 Fixed-Width `(M + P)`-Bit Reversible Run-Length Bank (`app_keep.tex:253–257`) -/

/-- Single compressed counter bank of `M + P` bits (`BitWord (M + P) = Fin (M + P) → Bool`). -/
abbrev BankBits (M P : ℕ) : Type := BitWord (M + P)

/-- Unpadded unary run-length body `1^{c_0} 0 1^{c_1} 0 ... 1^{c_{M-1}} 0`. -/
def runEncodeBody (M : ℕ) (c : Fin M → ℕ) : List Bool :=
  (List.finRange M).flatMap fun i => List.replicate (c i) true ++ [false]

/-- Zero-padded `(M + P)`-bit run-length encoding as a `List Bool`. -/
def runEncodeList (M P : ℕ) (c : Fin M → ℕ) : List Bool :=
  let body := runEncodeBody M c
  body ++ List.replicate (M + P - body.length) false

/-- Fixed-width `(M + P)`-bit run-length encoding vector `BankBits M P`. -/
def runEncodeVec (M P : ℕ) (c : Fin M → ℕ) : BankBits M P :=
  let bs := runEncodeList M P c
  fun idx => bs.getD idx.val false

/-- Materialize a `BankBits M P` register as a length-`(M + P)` `List Bool`. -/
def bankToList (M P : ℕ) (b : BankBits M P) : List Bool :=
  (List.finRange (M + P)).map b

/-- Decode the first `k` unary runs `1^{m_i} 0` from a `List Bool`. -/
def runDecodeList : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k + 1, bs =>
      let m := (bs.takeWhile (· = true)).length
      let rest := (bs.dropWhile (· = true)).drop 1
      m :: runDecodeList k rest

/-- Decode all `M` counter values from a `BankBits M P` register. -/
def runDecodeVec (M P : ℕ) (b : BankBits M P) : Fin M → ℕ :=
  let cs := runDecodeList M (bankToList M P b)
  fun i => cs.getD i.val 0

/-- Total decoded occupation across all `M` counters in a bank. -/
def runTotalCount (M P : ℕ) (b : BankBits M P) : ℕ :=
  ∑ i : Fin M, runDecodeVec M P b i

/-- Exact starting bit offset of run `i` in `runEncodeBody M c`. -/
def runStartPos (M : ℕ) (c : Fin M → ℕ) (i : Fin M) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < i.val), (c k + 1)

/-- Computable validity check: `b` is the exact `(M + P)`-bit run-length encoding of a counter
    vector `c` with `∑ c_i < P` and every `c_i ≤ N`. -/
def isValidRunCode (M P N : ℕ) (b : BankBits M P) : Bool :=
  let c := runDecodeVec M P b
  decide (∑ i : Fin M, c i < P) &&
  (List.finRange M).all (fun i => decide (c i ≤ N)) &&
  (List.finRange (M + P)).all (fun idx => runEncodeVec M P c idx == b idx)

/-- Reversible left-to-right bit-stream scanner returning `(start_pos, run_length)` of the
    `k`-th unary run `1^{m_k} 0`, or `none` if fewer than `k` zero-delimiters precede it. -/
def scanRunAux : ℕ → ℕ → List Bool → Option (ℕ × ℕ)
  | 0, pos, bs => some (pos, (bs.takeWhile (· = true)).length)
  | k + 1, pos, bs =>
      let len := (bs.takeWhile (· = true)).length
      match bs.dropWhile (· = true) with
      | false :: rest => scanRunAux k (pos + len + 1) rest
      | _ => none

/-- Scan a `BankBits M P` bank for run `i`, returning `some (start_pos, run_length)`. -/
def runLookupStartLen (M P : ℕ) (b : BankBits M P) (i : Fin M) : Option (ℕ × ℕ) :=
  scanRunAux i.val 0 (bankToList M P b)

/-- Read out counter `i` from a compressed bank `BankBits M P` (`0` if `runLookupStartLen` fails). -/
def runReadoutCount (M P : ℕ) (b : BankBits M P) (i : Fin M) : ℕ :=
  runDecodeVec M P b i

/-- Shift out the bit at index `pos` of an `L`-bit register, shifting higher bits left by 1
    and appending `false` at position `L - 1`. -/
def shiftOutBitAt (L pos : ℕ) (b : BitWord L) : BitWord L :=
  fun idx =>
    if idx.val < pos then b idx
    else if h : idx.val + 1 < L then b ⟨idx.val + 1, h⟩
    else false

/-- Insert `true` at index `pos` of an `L`-bit register, shifting bits `[pos, L - 2]` right by 1. -/
def shiftInTrueAt (L pos : ℕ) (b : BitWord L) : BitWord L :=
  fun idx =>
    if idx.val < pos then b idx
    else if idx.val = pos then true
    else b ⟨idx.val - 1, by omega⟩

/-- Reversible compressed lowering (`app_keep.tex:254–256`): validates code `b`, scans for
    run `i`'s start offset and length `m`, and when `0 < m` shifts out its first `true` bit
    while appending `false`, returning `some (b', m)`. Returns `none` at `m = 0` or invalid code. -/
def runDecrement (M P N : ℕ) (b : BankBits M P) (i : Fin M) : Option (BankBits M P × ℕ) :=
  if isValidRunCode M P N b then
    match runLookupStartLen M P b i with
    | some (pos, len) =>
        if 0 < len then some (shiftOutBitAt (M + P) pos b, len) else none
    | none => none
  else none

/-- Reversible compressed raising (adjoint of `runDecrement`): validates code `b`, scans for
    run `i`, and when `∑ c + 1 < P` and `c_i < N` inserts `true` at run `i`'s start offset,
    returning `some (b', m + 1)`. Returns `none` at truncation boundary `∑ c = P - 1`,
    per-counter ceiling `c_i = N`, or invalid code. -/
def runIncrement (M P N : ℕ) (b : BankBits M P) (i : Fin M) : Option (BankBits M P × ℕ) :=
  if isValidRunCode M P N b then
    match runLookupStartLen M P b i with
    | some (pos, len) =>
        if runTotalCount M P b + 1 < P ∧ len < N then
          some (shiftInTrueAt (M + P) pos b, len + 1)
        else none
    | none => none
  else none

/-- Reset state of a compressed bank: all `M + P` bits `false` (encodes `c = 0` for `0 < P`). -/
def zeroBankVec (M P : ℕ) : BankBits M P :=
  fun _ => false

/-- Maximum admissible value of counter `i` holding all other counters `k ≠ i` fixed. -/
def runMaxAllowedAt (M P N : ℕ) (c : Fin M → ℕ) (i : Fin M) : ℕ :=
  min N (P - 1 - ∑ k ∈ Finset.univ.erase i, c k)

/-- Explicit computable cyclic decrement permutation on `BankBits M P` for coordinate `i`:
    - On invalid codes: identity.
    - On valid codes with `0 < c i`: exact `shiftOutBitAt` decrement (`c_i ↦ c_i - 1`).
    - On valid codes with `c i = 0`: wraps `0 ↦ maxAllowed` (paired with rotation amplitude `0`
      in `compCounterDecUnitary`, so its `⟨0|·|0⟩` block entry vanishes identically!). -/
def runShiftPerm (M P N : ℕ) (i : Fin M) (b : BankBits M P) : BankBits M P :=
  if isValidRunCode M P N b then
    let c := runDecodeVec M P b
    if 0 < c i then
      runEncodeVec M P (Function.update c i (c i - 1))
    else
      runEncodeVec M P (Function.update c i (runMaxAllowedAt M P N c i))
  else b

/-- Explicit computable inverse of `runShiftPerm M P N i`. -/
def runShiftPermInv (M P N : ℕ) (i : Fin M) (b : BankBits M P) : BankBits M P :=
  if isValidRunCode M P N b then
    let c := runDecodeVec M P b
    if c i < runMaxAllowedAt M P N c i then
      runEncodeVec M P (Function.update c i (c i + 1))
    else
      runEncodeVec M P (Function.update c i 0)
  else b

lemma runEncodeBody_length (M : ℕ) (c : Fin M → ℕ) :
    (runEncodeBody M c).length = (∑ i : Fin M, c i) + M := by
  unfold runEncodeBody
  rw [List.length_flatMap]
  have hmap : ((List.finRange M).map (fun i => (List.replicate (c i) true ++ [false]).length)).sum =
      ∑ i : Fin M, (c i + 1) := by
    have h1 : (List.finRange M).map (fun i => (List.replicate (c i) true ++ [false]).length) =
        (List.finRange M).map (fun i => c i + 1) :=
      List.map_congr_left fun i _ => by simp
    rw [h1, ← Fin.sum_univ_def]
  rw [hmap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

lemma runEncodeList_length {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P) :
    (runEncodeList M P c).length = M + P := by
  unfold runEncodeList
  simp only [List.length_append, List.length_replicate, runEncodeBody_length]
  omega

lemma bankToList_length (M P : ℕ) (b : BankBits M P) :
    (bankToList M P b).length = M + P := by
  simp [bankToList]

lemma bankToList_runEncodeVec {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P) :
    bankToList M P (runEncodeVec M P c) = runEncodeList M P c := by
  have hlen := runEncodeList_length (P := P) c hsum
  apply List.ext_getElem
  · rw [bankToList_length, hlen]
  · intro idx h1 h2
    simp only [bankToList, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      runEncodeVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private lemma runDecodeList_append_zero (k : ℕ) (cs : List ℕ) (pad : List Bool) (hk : cs.length = k) :
    runDecodeList k (cs.flatMap (fun m => List.replicate m true ++ [false]) ++ pad) = cs := by
  induction k generalizing cs with
  | zero =>
      cases cs with
      | nil => rfl
      | cons _ _ => simp at hk
  | succ k ih =>
      cases cs with
      | nil => simp at hk
      | cons m ms =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
          simp only [List.flatMap_cons, List.append_assoc, runDecodeList]
          have htake : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad))).takeWhile (· = true) =
              List.replicate m true := by
            induction m with
            | zero => simp
            | succ n ihn => simp [List.replicate_succ]
          have hdrop : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad))).dropWhile (· = true) =
              false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ pad) := by
            induction m with
            | zero => simp
            | succ n ihn => simp [List.replicate_succ]
          simp only [List.cons_append, List.nil_append] at htake hdrop ⊢
          rw [htake, hdrop, List.length_replicate, List.drop_succ_cons, List.drop_zero, ih ms hk]

lemma runDecodeVec_runEncodeVec {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P) :
    runDecodeVec M P (runEncodeVec M P c) = c := by
  funext i
  unfold runDecodeVec
  rw [bankToList_runEncodeVec c hsum]
  unfold runEncodeList runEncodeBody
  have hmap_eq : (List.finRange M).flatMap (fun j => List.replicate (c j) true ++ [false]) =
      ((List.finRange M).map c).flatMap (fun m => List.replicate m true ++ [false]) := by
    rw [List.flatMap_map]
  rw [hmap_eq, runDecodeList_append_zero M ((List.finRange M).map c) _ (by simp)]
  have hi : i.val < ((List.finRange M).map c).length := by simp [i.isLt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  congr 1

lemma runEncodeVec_injective {M P : ℕ} {c₁ c₂ : Fin M → ℕ}
    (h1 : ∑ i : Fin M, c₁ i < P) (h2 : ∑ i : Fin M, c₂ i < P)
    (heq : runEncodeVec M P c₁ = runEncodeVec M P c₂) : c₁ = c₂ := by
  rw [← runDecodeVec_runEncodeVec c₁ h1, ← runDecodeVec_runEncodeVec c₂ h2, heq]

lemma runReadoutCount_runEncodeVec {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P)
    (i : Fin M) : runReadoutCount M P (runEncodeVec M P c) i = c i := by
  unfold runReadoutCount; rw [runDecodeVec_runEncodeVec c hsum]

lemma isValidRunCode_iff {M P N : ℕ} (b : BankBits M P) :
    isValidRunCode M P N b = true ↔
      ∃ c : Fin M → ℕ, (∑ i : Fin M, c i < P) ∧ (∀ i : Fin M, c i ≤ N) ∧ b = runEncodeVec M P c := by
  unfold isValidRunCode
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, forall_const]
  constructor
  · rintro ⟨⟨hsum, hle⟩, henc⟩
    refine ⟨runDecodeVec M P b, hsum, hle, ?_⟩
    funext idx; exact (henc idx).symm
  · rintro ⟨c, hsum, hle, rfl⟩
    rw [runDecodeVec_runEncodeVec c hsum]
    exact ⟨⟨hsum, hle⟩, fun _ => rfl⟩

lemma isValidRunCode_runEncodeVec {M P N : ℕ} {c : Fin M → ℕ}
    (hsum : ∑ i : Fin M, c i < P) (hle : ∀ i : Fin M, c i ≤ N) :
    isValidRunCode M P N (runEncodeVec M P c) = true :=
  (isValidRunCode_iff _).mpr ⟨c, hsum, hle, rfl⟩

lemma zeroBankVec_eq_runEncodeVec {M P : ℕ} :
    zeroBankVec M P = runEncodeVec M P (fun _ => 0) := by
  funext idx
  unfold zeroBankVec runEncodeVec runEncodeList runEncodeBody
  have hbody : (List.finRange M).flatMap (fun _ => List.replicate 0 true ++ [false]) =
      List.replicate M false := by
    have hmap : ∀ (l : List (Fin M)),
        l.flatMap (fun _ => [false]) = List.replicate l.length false := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl ih => simp [List.flatMap_cons, List.replicate_succ, ih]
    simpa using hmap (List.finRange M)
  dsimp only
  rw [hbody, List.length_replicate, ← List.replicate_add]
  have hlen : idx.val < (List.replicate (M + (M + P - M)) false).length := by
    rw [List.length_replicate]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_replicate]

lemma isValidRunCode_zeroBankVec {M P N : ℕ} (hP : 0 < P) :
    isValidRunCode M P N (zeroBankVec M P) = true := by
  rw [zeroBankVec_eq_runEncodeVec]
  exact isValidRunCode_runEncodeVec (by simpa using hP) (fun _ => Nat.zero_le N)

private lemma list_finRange_split {M : ℕ} (i : Fin M) :
    List.finRange M =
      (List.finRange i.val).map (fun j => ⟨j.val, by omega⟩) ++
      [i] ++
      (List.finRange (M - 1 - i.val)).map (fun j => ⟨i.val + 1 + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp only [List.length_finRange] at h1
    simp only [List.getElem_finRange, List.append_assoc]
    by_cases hlt : idx < i.val
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [List.getElem_map, List.getElem_finRange]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      by_cases heq : idx = i.val
      · subst heq
        simp only [Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
        rfl
      · have hne : idx - i.val ≠ 0 := by omega
        simp only [List.cons_append, List.nil_append, List.getElem_cons, hne, ↓reduceDIte,
          List.getElem_map, List.getElem_finRange]
        ext; simp only [Fin.val_cast]; omega

private lemma runEncodeBody_split {M : ℕ} (c : Fin M → ℕ) (i : Fin M) :
    let pre := ((List.finRange i.val).map (fun j => (⟨j.val, by omega⟩ : Fin M))).flatMap
      (fun k => List.replicate (c k) true ++ [false])
    let post := ((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
      (fun k => List.replicate (c k) true ++ [false])
    runEncodeBody M c = pre ++ (List.replicate (c i) true ++ [false]) ++ post ∧
    pre.length = runStartPos M c i := by
  intro pre post
  refine ⟨?_, ?_⟩
  · unfold runEncodeBody
    conv_lhs => rw [list_finRange_split i]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, pre, post]
  · dsimp only [pre]
    rw [List.length_flatMap, List.map_map]
    have hmap : (List.finRange i.val).map ((fun k => (List.replicate (c k) true ++ [false]).length) ∘
          fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M)) =
        (List.finRange i.val).map (fun j : Fin i.val => c ⟨j.val, by omega⟩ + 1) :=
      List.map_congr_left fun j _ => by simp
    rw [hmap, ← Fin.sum_univ_def]
    unfold runStartPos
    refine Finset.sum_bij (fun (j : Fin i.val) _ => (⟨j.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl

private lemma scanRunAux_flatMap_prefix (pos : ℕ) :
    ∀ (cs : List ℕ) (tail : List Bool),
      scanRunAux cs.length pos (cs.flatMap (fun m => List.replicate m true ++ [false]) ++ tail) =
        some (pos + (cs.flatMap (fun m => List.replicate m true ++ [false])).length,
          (tail.takeWhile (· = true)).length)
  | [], tail => by simp [scanRunAux]
  | m :: ms, tail => by
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.length_append,
        List.length_replicate, scanRunAux]
      have htake : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ tail))).takeWhile (· = true) =
          List.replicate m true := by
        induction m with
        | zero => simp
        | succ n ihn => simp [List.replicate_succ]
      have hdrop : (List.replicate m true ++ (false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ tail))).dropWhile (· = true) =
          false :: (ms.flatMap (fun m => List.replicate m true ++ [false]) ++ tail) := by
        induction m with
        | zero => simp
        | succ n ihn => simp [List.replicate_succ]
      simp only [List.cons_append, List.nil_append] at htake hdrop ⊢
      rw [htake, hdrop, List.length_replicate]
      dsimp only
      rw [scanRunAux_flatMap_prefix (pos + m + 1) ms tail]
      congr 1; exact Prod.ext (by simp only [List.length_nil]; omega) rfl

lemma runLookupStartLen_runEncodeVec {M P : ℕ} (c : Fin M → ℕ) (hsum : ∑ i : Fin M, c i < P)
    (i : Fin M) :
    runLookupStartLen M P (runEncodeVec M P c) i = some (runStartPos M c i, c i) := by
  unfold runLookupStartLen
  rw [bankToList_runEncodeVec c hsum]
  obtain ⟨hsplit, hpre_len⟩ := runEncodeBody_split c i
  unfold runEncodeList
  dsimp only
  set padLen := M + P - (runEncodeBody M c).length
  rw [hsplit]
  set preList : List ℕ := (List.finRange i.val).map (fun j : Fin i.val => c ⟨j.val, by omega⟩)
  have hpre_eq : ((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c k) true ++ [false]) =
      preList.flatMap (fun m => List.replicate m true ++ [false]) := by
    simp only [preList, List.flatMap_map]
  rw [hpre_eq, List.append_assoc, List.append_assoc]
  have hlen_i : preList.length = i.val := by simp [preList]
  have hscan := scanRunAux_flatMap_prefix 0 preList
    (List.replicate (c i) true ++ (false ::
      ((((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c k) true ++ [false])) ++
        List.replicate padLen false)))
  rw [hlen_i, zero_add] at hscan
  have htake : (List.replicate (c i) true ++ (false ::
      ((((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c k) true ++ [false])) ++
        List.replicate padLen false))).takeWhile (· = true) =
      List.replicate (c i) true := by
    generalize c i = m
    induction m with
    | zero => simp
    | succ n ihn => simp [List.replicate_succ]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hscan htake ⊢
  rw [hscan, htake, List.length_replicate, ← hpre_eq, hpre_len]

private lemma shiftOutBitAt_runEncodeVec {M P : ℕ} (c : Fin M → ℕ)
    (hsum : ∑ i : Fin M, c i < P) (i : Fin M) (hi : 0 < c i) :
    shiftOutBitAt (M + P) (runStartPos M c i) (runEncodeVec M P c) =
      runEncodeVec M P (Function.update c i (c i - 1)) := by
  let c' : Fin M → ℕ := Function.update c i (c i - 1)
  have hsum' : ∑ k : Fin M, c' k < P := by
    have hle : ∑ k : Fin M, c' k ≤ ∑ k : Fin M, c k := Finset.sum_le_sum fun k _ => by
      dsimp only [c']
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]
    exact lt_of_le_of_lt hle hsum
  obtain ⟨hsplit, hpre_len⟩ := runEncodeBody_split c i
  obtain ⟨hsplit', hpre_len'⟩ := runEncodeBody_split c' i
  have hpre_eq : ((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c' k) true ++ [false]) =
      ((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c k) true ++ [false]) := by
    refine List.flatMap_congr fun k hk => ?_
    simp only [List.mem_map, List.mem_finRange, true_and] at hk
    rcases hk with ⟨j, rfl⟩
    have hne : (⟨j.val, by omega⟩ : Fin M) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [c', Function.update_of_ne hne]
  have hpost_eq : ((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c' k) true ++ [false]) =
      ((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c k) true ++ [false]) := by
    refine List.flatMap_congr fun k hk => ?_
    simp only [List.mem_map, List.mem_finRange, true_and] at hk
    rcases hk with ⟨j, rfl⟩
    have hne : (⟨i.val + 1 + j.val, by omega⟩ : Fin M) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [c', Function.update_of_ne hne]
  have hci' : c' i = c i - 1 := Function.update_self i (c i - 1) c
  have hsum_eq : (∑ k : Fin M, c' k) + 1 = ∑ k : Fin M, c k := by
    rw [← Finset.add_sum_erase _ c' (Finset.mem_univ i), ← Finset.add_sum_erase _ c (Finset.mem_univ i)]
    have her : ∑ k ∈ Finset.univ.erase i, c' k = ∑ k ∈ Finset.univ.erase i, c k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ c
    rw [her, hci']; omega
  set pre := ((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M))).flatMap
    (fun k => List.replicate (c k) true ++ [false])
  set post := ((List.finRange (M - 1 - i.val)).map (fun j => (⟨i.val + 1 + j.val, by omega⟩ : Fin M))).flatMap
    (fun k => List.replicate (c k) true ++ [false])
  set padLen := M + P - (runEncodeBody M c).length
  have hpadLen' : M + P - (runEncodeBody M c').length = padLen + 1 := by
    dsimp only [padLen]
    rw [runEncodeBody_length, runEncodeBody_length]
    omega
  set tail := List.replicate (c i - 1) true ++ [false] ++ post ++ List.replicate padLen false
  have hlist_c : runEncodeList M P c = pre ++ (true :: tail) := by
    unfold runEncodeList
    dsimp only
    change runEncodeBody M c ++ List.replicate padLen false = _
    rw [hsplit]
    have hrep : List.replicate (c i) true = true :: List.replicate (c i - 1) true := by
      conv_lhs => rw [← Nat.sub_add_cancel hi]
      exact List.replicate_succ
    simp only [tail, pre, post, hrep, List.cons_append, List.append_assoc]
  have hlist_c' : runEncodeList M P c' = pre ++ tail ++ [false] := by
    unfold runEncodeList
    dsimp only
    rw [hpadLen', hsplit', hpre_eq, hpost_eq, hci', List.replicate_succ']
    simp only [tail, pre, post, List.append_assoc]
  have hlen_c := runEncodeList_length (P := P) c hsum
  have hlen_c' := runEncodeList_length (P := P) c' hsum'
  have htail_len : pre.length + tail.length + 1 = M + P := by
    have := hlen_c'
    rw [hlist_c', List.length_append, List.length_append, List.length_singleton] at this
    exact this
  funext idx
  unfold shiftOutBitAt runEncodeVec
  rw [hlist_c, hlist_c']
  by_cases hlt : idx.val < runStartPos M c i
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.append_assoc pre tail [false], List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
  · simp only [hlt, ↓reduceIte]
    by_cases hnext : idx.val + 1 < M + P
    · simp only [hnext, ↓reduceDIte, List.getD_eq_getElem?_getD]
      conv_lhs =>
        rw [List.getElem?_append_right (by omega),
          show idx.val + 1 - pre.length = (idx.val - pre.length) + 1 by omega,
          List.getElem?_cons_succ]
      conv_rhs =>
        rw [List.getElem?_append_left (by simp [List.length_append]; omega),
          List.getElem?_append_right (by omega)]
    · simp only [hnext, ↓reduceDIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega),
        show idx.val - (pre ++ tail).length = 0 by simp [List.length_append]; omega]
      rfl

private lemma shiftInTrueAt_runEncodeVec {M P : ℕ} (c : Fin M → ℕ)
    (hsum : ∑ i : Fin M, c i + 1 < P) (i : Fin M) :
    shiftInTrueAt (M + P) (runStartPos M c i) (runEncodeVec M P c) =
      runEncodeVec M P (Function.update c i (c i + 1)) := by
  let c' : Fin M → ℕ := Function.update c i (c i + 1)
  have hsum' : ∑ k : Fin M, c' k < P := by
    rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hsum
    rw [← Finset.add_sum_erase _ c' (Finset.mem_univ i)]
    have her : ∑ k ∈ Finset.univ.erase i, c' k = ∑ k ∈ Finset.univ.erase i, c k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ c
    have hci' : c' i = c i + 1 := Function.update_self i (c i + 1) c
    rw [her, hci']; omega
  have hpos_eq : runStartPos M c' i = runStartPos M c i := by
    unfold runStartPos
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hne : k ≠ i := fun h => by subst h; omega
    simp [c', Function.update_of_ne hne]
  have hback : Function.update c' i (c' i - 1) = c := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [c']
    · simp [c', Function.update_of_ne hki]
  have hdec := shiftOutBitAt_runEncodeVec (P := P) c' hsum' i (by simp [c'])
  rw [hpos_eq, hback] at hdec
  -- Show `shiftInTrueAt` is left inverse of `shiftOutBitAt` at `runStartPos M c i`
  have hbit_true : runEncodeVec M P c' ⟨runStartPos M c i, by
      have hlen := runEncodeBody_length M c'
      have hle : runStartPos M c i < (runEncodeBody M c').length := by
        obtain ⟨hsplit', hpre'⟩ := runEncodeBody_split c' i
        rw [← hpos_eq, ← hpre', hsplit', List.length_append, List.length_append,
          List.length_append, List.length_replicate, List.length_singleton]
        omega
      omega⟩ = true := by
    obtain ⟨hsplit', hpre'⟩ := runEncodeBody_split c' i
    unfold runEncodeVec runEncodeList
    dsimp only
    rw [List.getD_eq_getElem?_getD, hsplit', List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by omega),
      show runStartPos M c i - (((List.finRange i.val).map (fun j : Fin i.val => (⟨j.val, by omega⟩ : Fin M))).flatMap
        (fun k => List.replicate (c' k) true ++ [false])).length = 0 by omega]
    have hci' : c' i = c i + 1 := Function.update_self i (c i + 1) c
    simp [hci', List.replicate_succ]
  rw [← hdec]
  funext idx
  unfold shiftInTrueAt shiftOutBitAt
  by_cases hlt : idx.val < runStartPos M c i
  · simp [hlt, c']
  · by_cases heq : idx.val = runStartPos M c i
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      have hpos_lt : runStartPos M c i < M + P := by omega
      have hidx_eq : idx = ⟨runStartPos M c i, hpos_lt⟩ := Fin.ext heq
      have htarget : runEncodeVec M P (Function.update c i (c i + 1)) idx =
          runEncodeVec M P c' ⟨runStartPos M c i, hpos_lt⟩ := by rw [hidx_eq]
      rw [htarget, hbit_true]
    · simp only [hlt, heq, ↓reduceIte]
      have hprev_lt : ¬ (idx.val - 1 < runStartPos M c i) := by omega
      have hnext_lt : idx.val - 1 + 1 < M + P := by omega
      simp only [hprev_lt, hnext_lt, ↓reduceIte, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

lemma runDecrement_runEncodeVec {M P N : ℕ} {c : Fin M → ℕ}
    (hsum : ∑ i : Fin M, c i < P) (hle : ∀ i : Fin M, c i ≤ N)
    (i : Fin M) (hi : 0 < c i) :
    runDecrement M P N (runEncodeVec M P c) i =
      some (runEncodeVec M P (Function.update c i (c i - 1)), c i) := by
  unfold runDecrement
  simp only [isValidRunCode_runEncodeVec hsum hle, ↓reduceIte,
    runLookupStartLen_runEncodeVec c hsum i, hi, shiftOutBitAt_runEncodeVec c hsum i hi]

lemma runDecrement_zero_eq_none {M P N : ℕ} {c : Fin M → ℕ}
    (hsum : ∑ i : Fin M, c i < P) (hle : ∀ i : Fin M, c i ≤ N)
    (i : Fin M) (hi : c i = 0) :
    runDecrement M P N (runEncodeVec M P c) i = none := by
  unfold runDecrement
  simp [isValidRunCode_runEncodeVec hsum hle, runLookupStartLen_runEncodeVec c hsum i, hi]

lemma runDecrement_invalid_eq_none {M P N : ℕ} {b : BankBits M P}
    (hinv : isValidRunCode M P N b = false) (i : Fin M) :
    runDecrement M P N b i = none := by
  unfold runDecrement; simp [hinv]

lemma runIncrement_runEncodeVec {M P N : ℕ} {c : Fin M → ℕ}
    (hsum : ∑ i : Fin M, c i + 1 < P) (hle : ∀ i : Fin M, c i ≤ N)
    (i : Fin M) (hi : c i < N) :
    runIncrement M P N (runEncodeVec M P c) i =
      some (runEncodeVec M P (Function.update c i (c i + 1)), c i + 1) := by
  have hsum0 : ∑ k : Fin M, c k < P := by omega
  unfold runIncrement
  have htot : runTotalCount M P (runEncodeVec M P c) = ∑ k : Fin M, c k := by
    unfold runTotalCount; rw [runDecodeVec_runEncodeVec c hsum0]
  simp only [isValidRunCode_runEncodeVec hsum0 hle, ↓reduceIte,
    runLookupStartLen_runEncodeVec c hsum0 i, htot, hsum, hi, and_self,
    shiftInTrueAt_runEncodeVec c hsum i]

/-- Truncation boundary theorem: when `∑ c_i = P - 1` (`0 < P`), `runIncrement` returns `none`. -/
lemma runIncrement_boundary_eq_none {M P N : ℕ} {c : Fin M → ℕ} (hP : 0 < P)
    (hbdry : ∑ i : Fin M, c i = P - 1) (hle : ∀ i : Fin M, c i ≤ N) (i : Fin M) :
    runIncrement M P N (runEncodeVec M P c) i = none := by
  have hsum0 : ∑ k : Fin M, c k < P := by omega
  unfold runIncrement
  have htot : runTotalCount M P (runEncodeVec M P c) = P - 1 := by
    unfold runTotalCount; rw [runDecodeVec_runEncodeVec c hsum0, hbdry]
  have hnot : ¬ (P - 1 + 1 < P ∧ c i < N) := by omega
  simp only [isValidRunCode_runEncodeVec hsum0 hle, ↓reduceIte,
    runLookupStartLen_runEncodeVec c hsum0 i, htot, hnot]

/-- Exact reversibility / uncomputation: `runIncrement` inverts `runDecrement` and recovers the
    exact old run length `(m - 1) + 1 = m` (`app_keep.tex:255–256`). -/
lemma runIncrement_runDecrement {M P N : ℕ} {b b' : BankBits M P} {i : Fin M} {m : ℕ}
    (hdec : runDecrement M P N b i = some (b', m)) :
    runIncrement M P N b' i = some (b, m) ∧ runReadoutCount M P b' i + 1 = m := by
  have hval : isValidRunCode M P N b = true := by
    by_contra h
    have hf : isValidRunCode M P N b = false := Bool.eq_false_iff.mpr h
    rw [runDecrement_invalid_eq_none hf] at hdec; cases hdec
  obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hval
  by_cases hi : 0 < c i
  · rw [runDecrement_runEncodeVec hsum hle i hi] at hdec
    cases hdec
    let c' : Fin M → ℕ := Function.update c i (c i - 1)
    have hsum' : ∑ k : Fin M, c' k + 1 < P := by
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hsum
      rw [← Finset.add_sum_erase _ c' (Finset.mem_univ i)]
      have her : ∑ k ∈ Finset.univ.erase i, c' k = ∑ k ∈ Finset.univ.erase i, c k :=
        Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ c
      have hci' : c' i = c i - 1 := Function.update_self i (c i - 1) c
      rw [her, hci']; omega
    have hle' : ∀ k : Fin M, c' k ≤ N := fun k => by
      dsimp only [c']
      by_cases hki : k = i
      · subst hki; simp; have := hle k; omega
      · rw [Function.update_of_ne hki]; exact hle k
    have hlt' : c' i < N := by
      have := hle i; simp only [c', Function.update_self]; omega
    have hback : Function.update c' i (c' i + 1) = c := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [c']; omega
      · simp [c', Function.update_of_ne hki]
    have hinc := runIncrement_runEncodeVec hsum' hle' i hlt'
    rw [hback, show c' i + 1 = c i from by simp [c']; omega] at hinc
    refine ⟨hinc, ?_⟩
    rw [runReadoutCount_runEncodeVec c' (by omega) i]
    simp [c']; omega
  · have h0 : c i = 0 := by omega
    rw [runDecrement_zero_eq_none hsum hle i h0] at hdec; cases hdec

lemma runDecrement_runIncrement {M P N : ℕ} {b b' : BankBits M P} {i : Fin M} {m : ℕ}
    (hinc : runIncrement M P N b i = some (b', m)) :
    runDecrement M P N b' i = some (b, m) := by
  have hval : isValidRunCode M P N b = true := by
    by_contra h
    have hf : isValidRunCode M P N b = false := Bool.eq_false_iff.mpr h
    unfold runIncrement at hinc; simp [hf] at hinc
  obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hval
  have htot : runTotalCount M P (runEncodeVec M P c) = ∑ k : Fin M, c k := by
    unfold runTotalCount; rw [runDecodeVec_runEncodeVec c hsum]
  by_cases hok : ∑ k : Fin M, c k + 1 < P ∧ c i < N
  · rw [runIncrement_runEncodeVec hok.1 hle i hok.2] at hinc
    cases hinc
    let c' : Fin M → ℕ := Function.update c i (c i + 1)
    have hsum' : ∑ k : Fin M, c' k < P := by
      have hok1 := hok.1
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hok1
      rw [← Finset.add_sum_erase _ c' (Finset.mem_univ i)]
      have her : ∑ k ∈ Finset.univ.erase i, c' k = ∑ k ∈ Finset.univ.erase i, c k :=
        Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ c
      have hci' : c' i = c i + 1 := Function.update_self i (c i + 1) c
      rw [her, hci']; omega
    have hle' : ∀ k : Fin M, c' k ≤ N := fun k => by
      dsimp only [c']
      by_cases hki : k = i
      · subst hki; simp; omega
      · rw [Function.update_of_ne hki]; exact hle k
    have hback : Function.update c' i (c' i - 1) = c := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [c']
      · simp [c', Function.update_of_ne hki]
    have hdec := runDecrement_runEncodeVec hsum' hle' i (by simp [c'])
    rwa [hback, show c' i = c i + 1 from Function.update_self i _ c] at hdec
  · unfold runIncrement at hinc
    simp only [isValidRunCode_runEncodeVec hsum hle, ↓reduceIte,
      runLookupStartLen_runEncodeVec c hsum i, htot, hok] at hinc
    cases hinc

private lemma runMaxAllowedAt_update (M P N : ℕ) (c : Fin M → ℕ) (i : Fin M) (v : ℕ) :
    runMaxAllowedAt M P N (Function.update c i v) i = runMaxAllowedAt M P N c i := by
  unfold runMaxAllowedAt
  congr 2
  refine Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 v c

private lemma runShift_update_valid {M P N : ℕ} {c : Fin M → ℕ}
    (hsum : ∑ k : Fin M, c k < P) (hle : ∀ k : Fin M, c k ≤ N)
    (i : Fin M) {v : ℕ} (hv : v ≤ runMaxAllowedAt M P N c i) :
    (∑ k : Fin M, Function.update c i v k < P) ∧ (∀ k : Fin M, Function.update c i v k ≤ N) := by
  have hv1 : v ≤ N := le_trans hv (min_le_left _ _)
  have hv2 : v ≤ P - 1 - ∑ k ∈ Finset.univ.erase i, c k := le_trans hv (min_le_right _ _)
  have her_lt : ∑ k ∈ Finset.univ.erase i, c k < P := by
    rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hsum; omega
  refine ⟨?_, fun k => ?_⟩
  · rw [← Finset.add_sum_erase _ (Function.update c i v) (Finset.mem_univ i)]
    have her : ∑ k ∈ Finset.univ.erase i, Function.update c i v k = ∑ k ∈ Finset.univ.erase i, c k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 v c
    rw [Function.update_self, her]; omega
  · by_cases hki : k = i
    · subst hki; rw [Function.update_self]; exact hv1
    · rw [Function.update_of_ne hki]; exact hle k

lemma runShiftPerm_left_inv (M P N : ℕ) (i : Fin M) (b : BankBits M P) :
    runShiftPermInv M P N i (runShiftPerm M P N i b) = b := by
  by_cases hval : isValidRunCode M P N b = true
  · obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hval
    have hci_le : c i ≤ runMaxAllowedAt M P N c i := by
      unfold runMaxAllowedAt
      refine le_min (hle i) ?_
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hsum; omega
    unfold runShiftPerm
    simp only [isValidRunCode_runEncodeVec hsum hle, ↓reduceIte, runDecodeVec_runEncodeVec c hsum]
    by_cases hi : 0 < c i
    · simp only [hi, ↓reduceIte]
      have ⟨hsum', hle'⟩ := runShift_update_valid hsum hle i (v := c i - 1) (by omega)
      unfold runShiftPermInv
      simp only [isValidRunCode_runEncodeVec hsum' hle', ↓reduceIte,
        runDecodeVec_runEncodeVec (Function.update c i (c i - 1)) hsum']
      rw [runMaxAllowedAt_update]
      have hlt' : Function.update c i (c i - 1) i < runMaxAllowedAt M P N c i := by
        rw [Function.update_self]; omega
      simp only [hlt', ↓reduceIte]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp; omega
      · simp [Function.update_of_ne hki]
    · simp only [hi, ↓reduceIte]
      have h0 : c i = 0 := by omega
      have ⟨hsum', hle'⟩ := runShift_update_valid hsum hle i (v := runMaxAllowedAt M P N c i) le_rfl
      unfold runShiftPermInv
      simp only [isValidRunCode_runEncodeVec hsum' hle', ↓reduceIte,
        runDecodeVec_runEncodeVec (Function.update c i (runMaxAllowedAt M P N c i)) hsum']
      rw [runMaxAllowedAt_update]
      have hnlt' : ¬ Function.update c i (runMaxAllowedAt M P N c i) i < runMaxAllowedAt M P N c i := by
        rw [Function.update_self]; exact lt_irrefl _
      simp only [hnlt', ↓reduceIte]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [h0]
      · simp [Function.update_of_ne hki]
  · have hf : isValidRunCode M P N b = false := Bool.eq_false_iff.mpr hval
    simp [runShiftPerm, runShiftPermInv, hf]

lemma runShiftPerm_right_inv (M P N : ℕ) (i : Fin M) (b : BankBits M P) :
    runShiftPerm M P N i (runShiftPermInv M P N i b) = b := by
  by_cases hval : isValidRunCode M P N b = true
  · obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hval
    have hci_le : c i ≤ runMaxAllowedAt M P N c i := by
      unfold runMaxAllowedAt
      refine le_min (hle i) ?_
      rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hsum; omega
    unfold runShiftPermInv
    simp only [isValidRunCode_runEncodeVec hsum hle, ↓reduceIte, runDecodeVec_runEncodeVec c hsum]
    by_cases hlt : c i < runMaxAllowedAt M P N c i
    · simp only [hlt, ↓reduceIte]
      have ⟨hsum', hle'⟩ := runShift_update_valid hsum hle i (v := c i + 1) (by omega)
      unfold runShiftPerm
      simp only [isValidRunCode_runEncodeVec hsum' hle', ↓reduceIte,
        runDecodeVec_runEncodeVec (Function.update c i (c i + 1)) hsum']
      have hpos' : 0 < Function.update c i (c i + 1) i := by rw [Function.update_self]; omega
      simp only [hpos', ↓reduceIte]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki]
    · simp only [hlt, ↓reduceIte]
      have hmax : c i = runMaxAllowedAt M P N c i := by omega
      have ⟨hsum', hle'⟩ := runShift_update_valid hsum hle i (v := 0) (Nat.zero_le _)
      unfold runShiftPerm
      simp only [isValidRunCode_runEncodeVec hsum' hle', ↓reduceIte,
        runDecodeVec_runEncodeVec (Function.update c i 0) hsum']
      have hnpos' : ¬ 0 < Function.update c i 0 i := by rw [Function.update_self]; omega
      simp only [hnpos', ↓reduceIte]
      rw [runMaxAllowedAt_update]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [hmax]
      · simp [Function.update_of_ne hki]
  · have hf : isValidRunCode M P N b = false := Bool.eq_false_iff.mpr hval
    simp [runShiftPerm, runShiftPermInv, hf]

/-- Explicit computable bijection (`Equiv.Perm`) on `BankBits M P` realizing `runDecrement`
    on every valid nonzero code and identity on invalid codes. -/
def runShiftEquiv (M P N : ℕ) (i : Fin M) : Equiv.Perm (BankBits M P) where
  toFun := runShiftPerm M P N i
  invFun := runShiftPermInv M P N i
  left_inv := runShiftPerm_left_inv M P N i
  right_inv := runShiftPerm_right_inv M P N i

lemma runShiftPerm_eq_runDecrement {M P N : ℕ} {b b' : BankBits M P} {i : Fin M} {m : ℕ}
    (hdec : runDecrement M P N b i = some (b', m)) :
    runShiftPerm M P N i b = b' ∧ m = runReadoutCount M P b i ∧
    isValidRunCode M P N b = true ∧ 0 < runReadoutCount M P b i := by
  have hval : isValidRunCode M P N b = true := by
    by_contra h
    have hf : isValidRunCode M P N b = false := Bool.eq_false_iff.mpr h
    rw [runDecrement_invalid_eq_none hf] at hdec; cases hdec
  obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hval
  by_cases hi : 0 < c i
  · rw [runDecrement_runEncodeVec hsum hle i hi] at hdec
    cases hdec
    refine ⟨?_, ?_, isValidRunCode_runEncodeVec hsum hle, ?_⟩
    · unfold runShiftPerm
      simp only [isValidRunCode_runEncodeVec hsum hle, ↓reduceIte, runDecodeVec_runEncodeVec c hsum, hi]
    · rw [runReadoutCount_runEncodeVec c hsum i]
    · rw [runReadoutCount_runEncodeVec c hsum i]; exact hi
  · rw [runDecrement_zero_eq_none hsum hle i (by omega)] at hdec; cases hdec

/-! ### 1.2 Active + Retiring 2-Bank Operational Schedule & Wire Separation Invariant -/

/-- Two physical `(M + P)`-bit compressed counter banks (`bank0` and `bank1`). -/
inductive BankSlot : Type
  | bank0
  | bank1
  deriving DecidableEq, Repr

/-- Swap to the complementary physical bank slot. -/
def BankSlot.other : BankSlot → BankSlot
  | .bank0 => .bank1
  | .bank1 => .bank0

@[simp] lemma BankSlot.other_other (s : BankSlot) : s.other.other = s := by cases s <;> rfl
@[simp] lemma BankSlot.other_ne (s : BankSlot) : s.other ≠ s := by cases s <;> decide
@[simp] lemma BankSlot.ne_other (s : BankSlot) : s ≠ s.other := by cases s <;> decide

/-- Operational register-allocation state explicitly separating `dataWires` from
    `bankWires` (`2 * (M + P)`) and `ancWires`, while tracking which logical layer (`Option ℕ`,
    where `none` means freshly reset to `|zeroBankVec⟩`) resides in each physical bank. -/
structure TwoBankRegState where
  activeSlot   : BankSlot
  bank0Layer   : Option ℕ
  bank1Layer   : Option ℕ
  dataWires    : ℕ
  bankWires    : ℕ
  ancWires     : ℕ
  readoutLayer : Option ℕ
  halted       : Bool
  deriving DecidableEq, Repr

def TwoBankRegState.slotLayer (st : TwoBankRegState) : BankSlot → Option ℕ
  | .bank0 => st.bank0Layer
  | .bank1 => st.bank1Layer

def TwoBankRegState.setSlotLayer (st : TwoBankRegState) (s : BankSlot) (v : Option ℕ) :
    TwoBankRegState :=
  match s with
  | .bank0 => { st with bank0Layer := v }
  | .bank1 => { st with bank1Layer := v }

def TwoBankRegState.auxWires (st : TwoBankRegState) : ℕ :=
  st.bankWires + st.ancWires

def TwoBankRegState.totalWires (st : TwoBankRegState) : ℕ :=
  st.dataWires + st.auxWires

/-- Explicit elementary operations on the 2-bank register machine. -/
inductive TwoBankOp : Type
  | allocActive (layer : ℕ)
  | applyPulse (layer : ℕ)
  | discardAndResetRetiring
  | readoutActiveAndHalt
  deriving DecidableEq, Repr

/-- Initial 2-bank state: both physical banks reset (`none`), fixed `bankWires = 2 * (M + P)`. -/
def initTwoBankState (M P dataWires ancWires : ℕ) : TwoBankRegState :=
  { activeSlot := .bank1
    bank0Layer := none
    bank1Layer := none
    dataWires := dataWires
    bankWires := 2 * (M + P)
    ancWires := ancWires
    readoutLayer := none
    halted := false }

/-- Execute one operational step on `TwoBankRegState`. -/
def applyTwoBankOp (st : TwoBankRegState) : TwoBankOp → TwoBankRegState
  | .allocActive j =>
      let newActive := st.activeSlot.other
      { (st.setSlotLayer newActive (some j)) with activeSlot := newActive }
  | .applyPulse _ => st
  | .discardAndResetRetiring =>
      st.setSlotLayer st.activeSlot.other none
  | .readoutActiveAndHalt =>
      let st1 := st.setSlotLayer st.activeSlot.other none
      { st1 with readoutLayer := st1.slotLayer st1.activeSlot, halted := true }

/-- Operational pulse step `j` (with optional early crossing stop at `j = j_star`). -/
def runTwoBankPulseStep (st : TwoBankRegState) (j : ℕ) (isCrossing : Bool) : TwoBankRegState :=
  if st.halted then st
  else
    let st1 := applyTwoBankOp st (.allocActive j)
    let st2 := applyTwoBankOp st1 (.applyPulse j)
    if isCrossing then applyTwoBankOp st2 .readoutActiveAndHalt
    else applyTwoBankOp st2 .discardAndResetRetiring

/-- Execute `k` sequential adjacent-layer pulses (`0, 1, ..., k - 1`) with optional crossing layer
    `crossOpt : Option ℕ` on the 2-bank architecture. -/
def runTwoBankSchedule (M P dataWires ancWires : ℕ) (crossOpt : Option ℕ) :
    ℕ → TwoBankRegState
  | 0 => initTwoBankState M P dataWires ancWires
  | k + 1 =>
      let prev := runTwoBankSchedule M P dataWires ancWires crossOpt k
      runTwoBankPulseStep prev k (decide (crossOpt = some k))

/-- **Active + Retiring 2-Bank Invariant (`app_keep.tex:229,246–257`):**
    At EVERY pulse `k` and EVERY crossing choice `crossOpt`:
    1. `bankWires = 2 * (M + P)` identically (NEVER grows with `T`!), and `dataWires` stays
       strictly separated from `auxWires = 2 * (M + P) + ancWires`.
    2. The retiring bank slot (`activeSlot.other`) is ALWAYS discarded and reset (`none`)
       before the next pulse allocates into it.
    3. Before crossing, `activeSlot` holds layer `k - 1` (if `0 < k`) and `activeSlot.other` is
       `none`; after crossing at `j_star < k`, `halted = true` and `readoutLayer = some j_star`
       with retiring bank already reset (`none`). -/
theorem twoBankSchedule_invariant (M P dataWires ancWires : ℕ) (crossOpt : Option ℕ) :
    ∀ k : ℕ,
      let st := runTwoBankSchedule M P dataWires ancWires crossOpt k
      st.dataWires = dataWires ∧
      st.bankWires = 2 * (M + P) ∧
      st.ancWires = ancWires ∧
      st.auxWires = 2 * (M + P) + ancWires ∧
      st.totalWires = dataWires + (2 * (M + P) + ancWires) ∧
      st.slotLayer st.activeSlot.other = none ∧
      (match crossOpt with
       | some j_star =>
           if j_star < k then
             st.halted = true ∧ st.readoutLayer = some j_star ∧ st.slotLayer st.activeSlot = some j_star
           else
             st.halted = false ∧ st.readoutLayer = none ∧
             st.slotLayer st.activeSlot = (if k = 0 then none else some (k - 1))
       | none =>
           st.halted = false ∧ st.readoutLayer = none ∧
           st.slotLayer st.activeSlot = (if k = 0 then none else some (k - 1)))
  | 0 => by
      dsimp only [runTwoBankSchedule, initTwoBankState, TwoBankRegState.auxWires,
        TwoBankRegState.totalWires, TwoBankRegState.slotLayer, BankSlot.other]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      cases crossOpt with
      | none => simp
      | some j_star => simp
  | k + 1 => by
      have ih := twoBankSchedule_invariant M P dataWires ancWires crossOpt k
      dsimp only at ih
      rcases ih with ⟨hdat, hbnk, hanc, haux, htot, hret_none, hcase⟩
      set prev := runTwoBankSchedule M P dataWires ancWires crossOpt k
      have hstep : runTwoBankSchedule M P dataWires ancWires crossOpt (k + 1) =
          runTwoBankPulseStep prev k (decide (crossOpt = some k)) := rfl
      dsimp only
      rw [hstep]
      cases crossOpt with
      | none =>
          rcases hcase with ⟨hhalt, hro, _⟩
          have hne_none : ¬ ((none : Option ℕ) = some k) := by simp
          simp only [runTwoBankPulseStep, hhalt, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false hne_none, applyTwoBankOp, TwoBankRegState.auxWires,
            TwoBankRegState.totalWires, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          cases hs : prev.activeSlot <;>
            simp [TwoBankRegState.setSlotLayer, TwoBankRegState.slotLayer, BankSlot.other,
              hdat, hbnk, hanc, hhalt, hro]
      | some j_star =>
          by_cases hlt : j_star < k
          · simp only [hlt, ↓reduceIte] at hcase
            rcases hcase with ⟨hhalt, hro, hact⟩
            have hlt1 : j_star < k + 1 := by omega
            simp only [runTwoBankPulseStep, hhalt, ↓reduceIte, hlt1]
            exact ⟨hdat, hbnk, hanc, haux, htot, hret_none, trivial, hro, hact⟩
          · simp only [hlt, ↓reduceIte] at hcase
            rcases hcase with ⟨hhalt, hro, _⟩
            by_cases heq : j_star = k
            · subst heq
              have hlt1 : j_star < j_star + 1 := Nat.lt_succ_self _
              simp only [runTwoBankPulseStep, hhalt, Bool.false_eq_true, ↓reduceIte, decide_true,
                applyTwoBankOp, hlt1, TwoBankRegState.auxWires, TwoBankRegState.totalWires]
              cases hs : prev.activeSlot <;>
                simp [TwoBankRegState.setSlotLayer, TwoBankRegState.slotLayer, BankSlot.other,
                  hdat, hbnk, hanc]
            · have hnotlt1 : ¬ j_star < k + 1 := by omega
              have hne : ¬ (some j_star = some k) := fun h => heq (Option.some.inj h)
              simp only [runTwoBankPulseStep, hhalt, Bool.false_eq_true, ↓reduceIte,
                decide_eq_false hne, applyTwoBankOp, hnotlt1, TwoBankRegState.auxWires,
                TwoBankRegState.totalWires, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel]
              cases hs : prev.activeSlot <;>
                simp [TwoBankRegState.setSlotLayer, TwoBankRegState.slotLayer, BankSlot.other,
                  hdat, hbnk, hanc, hhalt, hro]

/-! ### 1.3 Certified Denominator-Cleared Word-RAM Square-Root Threshold Test -/

/-- Exact integer numerator of `keepBetaRaw T (gridVec T p_bits c) k`:
    `4096^k * ∏_{r < k} (2 * a_r + 1)^2`. -/
def keepBetaNum (T p_bits : ℕ) (a : Fin T → Fin (2 ^ p_bits)) (k : ℕ) (hk : k ≤ T) : ℕ :=
  4096 ^ k * ∏ r : Fin k, (2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1) ^ 2

/-- Exact integer denominator of `keepBetaRaw T (gridVec T p_bits c) k`:
    `16^T * (2^(p_bits + 1))^(2 * k)`. -/
def keepBetaDen (T p_bits : ℕ) (k : ℕ) : ℕ :=
  16 ^ T * (2 ^ (p_bits + 1)) ^ (2 * k)

lemma keepBetaNum_pos (T p_bits : ℕ) (a : Fin T → Fin (2 ^ p_bits)) (k : ℕ) (hk : k ≤ T) :
    0 < keepBetaNum T p_bits a k hk := by
  unfold keepBetaNum
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun r _ => by positivity)

lemma keepBetaDen_pos (T p_bits : ℕ) (k : ℕ) : 0 < keepBetaDen T p_bits k := by
  unfold keepBetaDen; positivity

lemma keepBetaNum_lt_pow (T p_bits : ℕ) (a : Fin T → Fin (2 ^ p_bits)) (k : ℕ) (hk : k ≤ T) :
    keepBetaNum T p_bits a k hk < 2 ^ (12 * T + 2 * T * (p_bits + 1) + 1) := by
  unfold keepBetaNum
  have h4096 : 4096 ^ k = 2 ^ (12 * k) := by
    rw [show (4096 : ℕ) = 2 ^ 12 by decide, ← Nat.pow_mul]
  have hprod_le : ∏ r : Fin k, (2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1) ^ 2 ≤
      (2 ^ (2 * (p_bits + 1))) ^ k := by
    calc ∏ r : Fin k, (2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1) ^ 2
        ≤ ∏ _r : Fin k, 2 ^ (2 * (p_bits + 1)) := by
          refine Finset.prod_le_prod fun r _ => ?_
          have ha : (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val < 2 ^ p_bits := (a _).isLt
          have h1 : 2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1 ≤ 2 ^ (p_bits + 1) := by
            rw [Nat.pow_succ']; omega
          calc (2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1) ^ 2
              ≤ (2 ^ (p_bits + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 2 ^ (2 * (p_bits + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ = (2 ^ (2 * (p_bits + 1))) ^ k := by simp
  rw [h4096]
  have hpow1 : 2 ^ (12 * k) * (2 ^ (2 * (p_bits + 1))) ^ k ≤ 2 ^ (12 * T + 2 * T * (p_bits + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hmul : 2 * (p_bits + 1) * k ≤ 2 * T * (p_bits + 1) := by
      have : 2 * (p_bits + 1) * k = 2 * k * (p_bits + 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)
    omega
  have hle : 2 ^ (12 * k) * ∏ r : Fin k, (2 * (a ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val + 1) ^ 2 ≤
      2 ^ (12 * T + 2 * T * (p_bits + 1)) :=
    (Nat.mul_le_mul_left _ hprod_le).trans hpow1
  exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

lemma keepBetaDen_lt_pow (T p_bits : ℕ) (k : ℕ) (hk : k ≤ T) :
    keepBetaDen T p_bits k < 2 ^ (12 * T + 2 * T * (p_bits + 1) + 1) := by
  unfold keepBetaDen
  have h16 : 16 ^ T = 2 ^ (4 * T) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_mul]
  rw [h16, ← Nat.pow_mul, ← Nat.pow_add]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have hmul : (p_bits + 1) * (2 * k) ≤ 2 * T * (p_bits + 1) := by
    have : (p_bits + 1) * (2 * k) = 2 * k * (p_bits + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)
  omega

/-- Zero-extend a `(2 * w)`-bit word to `(2 * (2 * w))` bits (fixed wiring, `0` gates). -/
def zeroExtend2to4 (w : ℕ) (x : BitWord (2 * w)) : BitWord (2 * (2 * w)) :=
  fun i => if h : i.val < 2 * w then x ⟨i.val, h⟩ else false

lemma wordToNat_zeroExtend2to4 (w : ℕ) (x : BitWord (2 * w)) :
    wordToNat (zeroExtend2to4 w x) = wordToNat x := by
  have heq : zeroExtend2to4 w x =
      fun i : Fin (2 * (2 * w)) => (wordConcat (2 * w) (2 * w) x (zeroWord (2 * w))) ⟨i.val, by omega⟩ := by
    funext i
    simp only [zeroExtend2to4, wordConcat, zeroWord]
  rw [heq, wordToNat_cast (show 2 * w + 2 * w = 2 * (2 * w) by omega), wordToNat_concat,
    wordToNat_zeroWord, mul_zero, add_zero]

/-- **Certified Denominator-Cleared Word-RAM Square-Root Threshold Test (`RAMComp`):**
    Tests `(1 / 4 : ℝ) < clip01 (√(4096 m) / (β_num / β_den))` at zero shift and `0 < β`
    WITHOUT any floating-point square roots by clearing positive denominators and evaluating
    `β_num² < 65536 * m * β_den²` via certified 1-bit Boolean multipliers (`ramShiftAddMul`)
    and strict unsigned comparison (`ramBitLt`), preserving the exact tie rule (`=` → `false`). -/
def ramKeepThreshold (w : ℕ) (β_num β_den m_word : BitWord w) : RAMComp Bool :=
  (RAMComp.ramShiftAddMul w β_num β_num).bind fun numSq =>
    (RAMComp.ramShiftAddMul w β_den β_den).bind fun denSq =>
      (RAMComp.ramShiftAddMul w (natToWord w 65536) m_word).bind fun mScaled =>
        (RAMComp.ramShiftAddMul (2 * w) mScaled denSq).bind fun rhs =>
          RAMComp.ramBitLt (2 * (2 * w)) (zeroExtend2to4 w numSq) rhs

lemma ramKeepThreshold_val (w : ℕ) (β_num β_den m_word : BitWord w) (hw : 17 ≤ w) :
    (ramKeepThreshold w β_num β_den m_word).val =
      decide (wordToNat β_num * wordToNat β_num <
        65536 * wordToNat m_word * (wordToNat β_den * wordToNat β_den)) := by
  change (bitLt (2 * (2 * w)) (zeroExtend2to4 w (shiftAddMul w β_num β_num).val)
    (shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
      (shiftAddMul w β_den β_den).val).val).val = _
  rw [bitLt_val, wordToNat_zeroExtend2to4, shiftAddMul_spec, shiftAddMul_spec,
    shiftAddMul_spec, shiftAddMul_spec]
  have h65536 : 65536 < 2 ^ w := by
    have h17 : 65536 < 2 ^ 17 := by decide
    exact lt_of_lt_of_le h17 (Nat.pow_le_pow_right (by norm_num) hw)
  rw [wordToNat_natToWord_of_lt h65536]

lemma ramKeepThreshold_totalOps_le (w : ℕ) (β_num β_den m_word : BitWord w) :
    (ramKeepThreshold w β_num β_den m_word).cost.bitSteps ≤ 112 * w * w + 32 * w ∧
    (ramKeepThreshold w β_num β_den m_word).cost.ramReads = 0 ∧
    (ramKeepThreshold w β_num β_den m_word).cost.ramWrites = 0 ∧
    (ramKeepThreshold w β_num β_den m_word).cost.totalOps ≤ 112 * w * w + 32 * w := by
  have h1 := shiftAddMul_steps_le w β_num β_num
  have h2 := shiftAddMul_steps_le w β_den β_den
  have h3 := shiftAddMul_steps_le w (natToWord w 65536) m_word
  have h4 := shiftAddMul_steps_le (2 * w)
    (shiftAddMul w (natToWord w 65536) m_word).val (shiftAddMul w β_den β_den).val
  have h5 := bitLt_steps_le (2 * (2 * w))
    (zeroExtend2to4 w (shiftAddMul w β_num β_num).val)
    (shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
      (shiftAddMul w β_den β_den).val).val
  have hsteps_sum :
      (shiftAddMul w β_num β_num).steps +
        ((shiftAddMul w β_den β_den).steps +
          ((shiftAddMul w (natToWord w 65536) m_word).steps +
            ((shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
                (shiftAddMul w β_den β_den).val).steps +
              (bitLt (2 * (2 * w)) (zeroExtend2to4 w (shiftAddMul w β_num β_num).val)
                (shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
                  (shiftAddMul w β_den β_den).val).val).steps))) ≤
      112 * w * w + 32 * w := by
    have hsq1 : w ^ 2 = w * w := sq w
    have hsq2 : (2 * w) ^ 2 = 4 * (w * w) := by ring
    have h112 : 112 * w * w = 112 * (w * w) := by ring
    omega
  have hb_eq : (ramKeepThreshold w β_num β_den m_word).cost.bitSteps =
      (shiftAddMul w β_num β_num).steps +
        ((shiftAddMul w β_den β_den).steps +
          ((shiftAddMul w (natToWord w 65536) m_word).steps +
            ((shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
                (shiftAddMul w β_den β_den).val).steps +
              (bitLt (2 * (2 * w)) (zeroExtend2to4 w (shiftAddMul w β_num β_num).val)
                (shiftAddMul (2 * w) (shiftAddMul w (natToWord w 65536) m_word).val
                  (shiftAddMul w β_den β_den).val).val).steps))) := rfl
  have hr_eq : (ramKeepThreshold w β_num β_den m_word).cost.ramReads = 0 := rfl
  have hw_eq : (ramKeepThreshold w β_num β_den m_word).cost.ramWrites = 0 := rfl
  have hrb_eq : (ramKeepThreshold w β_num β_den m_word).cost.ramBitCost = 0 := rfl
  have ht_eq : (ramKeepThreshold w β_num β_den m_word).cost.totalOps =
      (ramKeepThreshold w β_num β_den m_word).cost.bitSteps := by
    unfold RAMCost.totalOps; rw [hrb_eq, add_zero]
  exact ⟨hb_eq ▸ hsteps_sum, hr_eq, hw_eq, ht_eq ▸ hb_eq ▸ hsteps_sum⟩

lemma ramKeepThreshold_tie_false (w : ℕ) (β_num β_den m_word : BitWord w) (hw : 17 ≤ w)
    (htie : wordToNat β_num * wordToNat β_num =
      65536 * wordToNat m_word * (wordToNat β_den * wordToNat β_den)) :
    (ramKeepThreshold w β_num β_den m_word).val = false := by
  rw [ramKeepThreshold_val w β_num β_den m_word hw, htie]
  simp

lemma ramKeepThreshold_zero_count_false (w : ℕ) (β_num β_den : BitWord w) (hw : 17 ≤ w) :
    (ramKeepThreshold w β_num β_den (zeroWord w)).val = false := by
  rw [ramKeepThreshold_val w β_num β_den (zeroWord w) hw, wordToNat_zeroWord]
  simp

/-- Full Word-RAM peeling sign update across all `M` observables using `ramKeepThreshold` and
    explicit `ramReadFin` / `ramBXor` / `buildArray` memory traffic. -/
def ramKeepPeelingUpdate (M w : ℕ) (σ : PeelingSigns M)
    (β_num β_den : BitWord w) (m_words : Fin M → BitWord w) : RAMComp (PeelingSigns M) :=
  let addrM := Nat.clog 2 (max 2 M)
  RAMComp.buildArray M addrM 1 fun i =>
    (RAMComp.ramReadFin addrM w m_words i).bind fun mi =>
      (RAMComp.ramReadFin addrM 1 σ i).bind fun si =>
        (ramKeepThreshold w β_num β_den mi).bind fun flip =>
          RAMComp.ramBXor si flip

lemma ramKeepPeelingUpdate_val (M w : ℕ) (σ : PeelingSigns M)
    (β_num β_den : BitWord w) (m_words : Fin M → BitWord w) (hw : 17 ≤ w) (i : Fin M) :
    (ramKeepPeelingUpdate M w σ β_num β_den m_words).val i =
      if wordToNat β_num * wordToNat β_num <
          65536 * wordToNat (m_words i) * (wordToNat β_den * wordToNat β_den)
      then !σ i else σ i := by
  unfold ramKeepPeelingUpdate
  rw [RAMComp.buildArray_val]
  simp only [RAMComp.bind_val, RAMComp.ramReadFin, RAMComp.ramBXor,
    ramKeepThreshold_val w β_num β_den (m_words i) hw]
  change xor (σ i) (decide (wordToNat β_num * wordToNat β_num <
    65536 * wordToNat (m_words i) * (wordToNat β_den * wordToNat β_den))) = _
  by_cases h : wordToNat β_num * wordToNat β_num <
      65536 * wordToNat (m_words i) * (wordToNat β_den * wordToNat β_den)
  · simp [h]
  · simp [h]

lemma ramKeepPeelingUpdate_totalOps_le (M w : ℕ) (σ : PeelingSigns M)
    (β_num β_den : BitWord w) (m_words : Fin M → BitWord w) :
    (ramKeepPeelingUpdate M w σ β_num β_den m_words).cost.totalOps ≤
      M * (112 * w * w + 34 * w + 3 * Nat.clog 2 (max 2 M) + 6) := by
  unfold ramKeepPeelingUpdate
  set addrM := Nat.clog 2 (max 2 M)
  have hbuild := RAMComp.buildArray_totalOps_le M addrM 1
    (fun i =>
      (RAMComp.ramReadFin addrM w m_words i).bind fun mi =>
        (RAMComp.ramReadFin addrM 1 σ i).bind fun si =>
          (ramKeepThreshold w β_num β_den mi).bind fun flip =>
            RAMComp.ramBXor si flip)
    (max 1 (addrM + w) + max 1 (addrM + 1) + (112 * w * w + 32 * w) + 1)
    (fun i => by
      simp only [RAMComp.bind_cost, RAMComp.ramReadFin,
        RAMCost.add_totalOps, RAMCost.oneRead_totalOps]
      have hth := (ramKeepThreshold_totalOps_le w β_num β_den (m_words i)).2.2.2
      have hxor : (RAMComp.ramBXor (σ i) (ramKeepThreshold w β_num β_den (m_words i)).val).cost.totalOps = 1 := rfl
      omega)
  refine hbuild.trans (Nat.mul_le_mul_left M ?_)
  have hm1 : max 1 (addrM + w) ≤ addrM + w + 1 := by omega
  have hm2 : max 1 (addrM + 1) ≤ addrM + 2 := by omega
  omega

end ComputableRunLengthAndRAM

/-! ## Section 2: Real-Arithmetic Readout Bridge, Compressed Operators & 2-Bank Kraus Channel -/

noncomputable section

section ReadoutRealBridge

/-- **Exact zero-shift positive-`β` threshold equivalence (`Item 08`):**
    `(1 / 4 : ℝ) < keepEstVal β m 0 i ↔ β^2 < 65536 * (m i).val`, preserving the exact tie rule
    (`β^2 = 65536 * m → False`). -/
theorem keepThreshold_iff_sq_lt {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : Fin M → Fin (N + 1)) (i : Fin M) :
    (1 / 4 : ℝ) < keepEstVal β m 0 i ↔ β ^ 2 < 65536 * ((m i).val : ℝ) := by
  unfold keepEstVal clip01
  rw [sub_zero]
  have hclip : (1 / 4 : ℝ) < max (0 : ℝ) (min 1 (Real.sqrt (4096 * ((m i).val : ℝ)) / β)) ↔
      (1 / 4 : ℝ) < Real.sqrt (4096 * ((m i).val : ℝ)) / β := by
    constructor
    · intro h
      by_contra hle; push Not at hle
      have h1 : min (1 : ℝ) (Real.sqrt (4096 * ((m i).val : ℝ)) / β) ≤ 1 / 4 :=
        (min_le_right _ _).trans hle
      have h2 : max (0 : ℝ) (min 1 (Real.sqrt (4096 * ((m i).val : ℝ)) / β)) ≤ 1 / 4 :=
        max_le (by norm_num) h1
      linarith
    · intro h
      exact lt_of_lt_of_le (lt_min (by norm_num) h) (le_max_right _ _)
  rw [hclip, lt_div_iff₀ hβ]
  have hsqrt4096 : Real.sqrt (4096 * ((m i).val : ℝ)) = 64 * Real.sqrt ((m i).val : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4096),
      show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4096]
  have hlin : (1 / 4 : ℝ) * β < 64 * Real.sqrt ((m i).val : ℝ) ↔
      β < 256 * Real.sqrt ((m i).val : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  have hrhs_nn : 0 ≤ 256 * Real.sqrt ((m i).val : ℝ) := by positivity
  have hsq_rhs : (256 * Real.sqrt ((m i).val : ℝ)) ^ 2 = 65536 * ((m i).val : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  constructor
  · intro h
    have hsq := pow_lt_pow_left₀ h hβ.le (by norm_num : 2 ≠ 0)
    rwa [hsq_rhs] at hsq
  · intro h
    rw [← hsq_rhs] at h
    nlinarith [sq_nonneg (β - 256 * Real.sqrt ((m i).val : ℝ))]

/-- Exact tie preservation: whenever `β^2 = 65536 * (m i).val` (`0 < β`), the threshold
    comparison `(1 / 4) < keepEstVal β m 0 i` evaluates to `False`. -/
theorem keepThreshold_tie_false {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : Fin M → Fin (N + 1)) (i : Fin M) (htie : β ^ 2 = 65536 * ((m i).val : ℝ)) :
    ¬ ((1 / 4 : ℝ) < keepEstVal β m 0 i) := by
  rw [keepThreshold_iff_sq_lt hβ m i, htie]; exact lt_irrefl _

/-- Exact denominator-cleared rational equivalence for `β = β_num / β_den` (`0 < β_num, β_den`). -/
theorem keepThreshold_rat_iff {M N : ℕ} {β_num β_den : ℕ}
    (hnum : 0 < β_num) (hden : 0 < β_den) (m : Fin M → Fin (N + 1)) (i : Fin M) :
    (1 / 4 : ℝ) < keepEstVal ((β_num : ℝ) / (β_den : ℝ)) m 0 i ↔
      β_num * β_num < 65536 * (m i).val * (β_den * β_den) := by
  have hnumR : (0 : ℝ) < (β_num : ℝ) := Nat.cast_pos.mpr hnum
  have hdenR : (0 : ℝ) < (β_den : ℝ) := Nat.cast_pos.mpr hden
  rw [keepThreshold_iff_sq_lt (div_pos hnumR hdenR) m i, div_pow, div_lt_iff₀ (sq_pos_of_pos hdenR)]
  have hcast : ((β_num * β_num : ℕ) : ℝ) < ((65536 * (m i).val * (β_den * β_den) : ℕ) : ℝ) ↔
      (β_num : ℝ) ^ 2 < 65536 * ((m i).val : ℝ) * (β_den : ℝ) ^ 2 := by
    push_cast; rw [sq, sq]
  rw [← hcast, Nat.cast_lt]

/-- Exact rational representation of `keepBetaRaw` on every dyadic grid midpoint `gridVec T p c`. -/
theorem keepBetaRaw_gridVec_eq_div (T p_bits : ℕ) (c : Fin (2 ^ (T * p_bits)))
    (k : ℕ) (hk : k ≤ T) :
    keepBetaRaw T (gridVec T p_bits c) ⟨k, Nat.lt_succ_of_le hk⟩ =
      (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) k hk : ℝ) /
        (keepBetaDen T p_bits k : ℝ) := by
  unfold keepBetaRaw keepBetaNum keepBetaDen gridVec gridMid
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (p_bits + 1) := by positivity
  have h16 : (0 : ℝ) < (16 : ℝ) ^ T := by positivity
  have hprod :
      (∏ r : Fin k, 4096 * ((2 * ((gridTupleEquiv T p_bits c ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℝ) + 1) /
        (2 : ℝ) ^ (p_bits + 1)) ^ 2) =
      ((4096 : ℝ) ^ k * ∏ r : Fin k,
          (2 * ((gridTupleEquiv T p_bits c ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℝ) + 1) ^ 2) /
        ((2 : ℝ) ^ (p_bits + 1)) ^ (2 * k) := by
    have hterm : ∀ r : Fin k,
        4096 * ((2 * ((gridTupleEquiv T p_bits c ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℝ) + 1) /
          (2 : ℝ) ^ (p_bits + 1)) ^ 2 =
        (4096 * (2 * ((gridTupleEquiv T p_bits c ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℝ) + 1) ^ 2) /
          ((2 : ℝ) ^ (p_bits + 1)) ^ 2 := fun r => by rw [div_pow]; ring
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 2; ring
  rw [hprod]
  push_cast
  have h16_inv : (1 / 16 : ℝ) ^ T = 1 / (16 : ℝ) ^ T := by rw [one_div_pow]
  rw [h16_inv]
  field_simp [h16.ne', h2p.ne']

/-- Exact agreement between Word-RAM `ramKeepPeelingUpdate` and `nextPeelingSigns σ (keepEstVal ...)`. -/
theorem ramKeepPeelingUpdate_eq_nextPeelingSigns {M N w : ℕ}
    (σ : PeelingSigns M) {β_num β_den : ℕ} (hnum : 0 < β_num) (hden : 0 < β_den)
    (hw17 : 17 ≤ w) (hnum_lt : β_num < 2 ^ w) (hden_lt : β_den < 2 ^ w) (hN_lt : N < 2 ^ w)
    (m : Fin M → Fin (N + 1)) :
    (ramKeepPeelingUpdate M w σ (natToWord w β_num) (natToWord w β_den)
        (fun i => natToWord w (m i).val)).val =
      nextPeelingSigns σ (keepEstVal ((β_num : ℝ) / (β_den : ℝ)) m 0) := by
  funext i
  rw [ramKeepPeelingUpdate_val M w σ _ _ _ hw17 i,
    wordToNat_natToWord_of_lt hnum_lt, wordToNat_natToWord_of_lt hden_lt,
    wordToNat_natToWord_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ (m i).isLt) hN_lt)]
  unfold nextPeelingSigns
  have hiff := keepThreshold_rat_iff hnum hden m i
  by_cases h : β_num * β_num < 65536 * (m i).val * (β_den * β_den)
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · have hn : ¬ ((1 / 4 : ℝ) < keepEstVal ((β_num : ℝ) / (β_den : ℝ)) m 0 i) := fun hc => h (hiff.mp hc)
    simp only [h, hn, ↓reduceIte]

end ReadoutRealBridge

/-! ### 2.1 Compressed Run-Length Quantum Operators & 1-Qubit / 2-Qubit Unitary Block Encodings -/

section CompressedQuantumOperators

open scoped Matrix.Norms.L2Operator

/-- Total occupation of a single uncompressed layer `c : Fin M → Fin (N + 1)`. -/
def singleBankTotal {M N : ℕ} (c : Fin M → Fin (N + 1)) : ℕ :=
  ∑ i : Fin M, (c i).val

/-- Partial isometry embedding `{c : Fin M → Fin (N + 1) | ∑ (c i).val < P}` into `BankBits M P`
    via `runEncodeVec M P`. -/
def embedBank (M P N : ℕ) : Matrix (BankBits M P) (Fin M → Fin (N + 1)) ℂ :=
  Matrix.of fun b c =>
    if singleBankTotal c < P ∧ b = runEncodeVec M P (fun i => (c i).val) then 1 else 0

/-- Diagonal projector onto valid `(M + P)`-bit run-length codes (`∑ c < P ∧ ∀ i, c_i ≤ N`). -/
def projValidCode (M P N : ℕ) : Matrix (BankBits M P) (BankBits M P) ℂ :=
  Matrix.diagonal fun b => if isValidRunCode M P N b then (1 : ℂ) else 0

lemma embedBank_conj_mul (M P N : ℕ) :
    (embedBank M P N)ᴴ * embedBank M P N = projLt (singleBankTotal (M := M) (N := N)) P := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedBank, Matrix.of_apply,
    projLt, Matrix.diagonal_apply]
  by_cases h1 : singleBankTotal c₁ < P
  · rw [Finset.sum_eq_single (runEncodeVec M P (fun i => (c₁ i).val))]
    · by_cases h2 : singleBankTotal c₂ < P
      · by_cases hc : c₁ = c₂
        · subst hc; simp [h1]
        · have hne : runEncodeVec M P (fun i => (c₁ i).val) ≠ runEncodeVec M P (fun i => (c₂ i).val) := by
            intro heq
            have hfn := runEncodeVec_injective h1 h2 heq
            exact hc (funext fun i => Fin.ext (congrFun hfn i))
          simp [h1, h2, hc, hne]
      · have hne : c₁ ≠ c₂ := fun h => h2 (h ▸ h1)
        simp [h1, h2, hne]
    · intro b _ hb; simp [hb]
    · simp
  · by_cases hc : c₁ = c₂
    · subst hc; simp [h1]
    · simp [h1, hc]

lemma embedBank_mul_conj (M P N : ℕ) :
    embedBank M P N * (embedBank M P N)ᴴ = projValidCode M P N := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedBank, Matrix.of_apply,
    projValidCode, Matrix.diagonal_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte]
    by_cases hv : isValidRunCode M P N b₁ = true
    · simp only [hv, ↓reduceIte]
      obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b₁).mp hv
      let cf : Fin M → Fin (N + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (hle i)⟩
      have htot : singleBankTotal cf < P := hsum
      have henc : runEncodeVec M P (fun i => (cf i).val) = runEncodeVec M P c := rfl
      rw [Finset.sum_eq_single cf]
      · simp [htot, henc]
      · intro c' _ hc'
        by_cases htot' : singleBankTotal c' < P
        · have hne : runEncodeVec M P c ≠ runEncodeVec M P (fun i => (c' i).val) := by
            intro heq
            have hfn := runEncodeVec_injective hsum htot' heq
            exact hc' (funext fun i => Fin.ext (congrFun hfn i).symm)
          simp [htot', hne]
        · simp [htot']
      · simp
    · have hf : isValidRunCode M P N b₁ = false := Bool.eq_false_iff.mpr hv
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases htot : singleBankTotal c < P
      · have hne : b₁ ≠ runEncodeVec M P (fun i => (c i).val) := fun h => by
          have := (isValidRunCode_iff b₁).mpr ⟨fun i => (c i).val, htot,
            fun i => Nat.le_of_lt_succ (c i).isLt, h⟩
          exact hv this
        simp [htot, hne]
      · simp [htot]
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : singleBankTotal c < P ∧ b₁ = runEncodeVec M P (fun i => (c i).val)
    · have h2 : b₂ ≠ runEncodeVec M P (fun i => (c i).val) :=
        fun h2 => hb (h1.2.trans h2.symm)
      simp [h1.1, h1.2, h2]
    · simp [h1]

/-- Compressed lowering operator on `BankBits M P` defined directly from computable `runDecrement`
    (`app_keep.tex:222–223,254–256`): amplitude `√(r * m)` on valid decrement, `0` at `m = 0` or
    on invalid bitstrings. -/
def compAnnih (M P N : ℕ) (r : ℝ) (i : Fin M) : Matrix (BankBits M P) (BankBits M P) ℂ :=
  Matrix.of fun b' b =>
    match runDecrement M P N b i with
    | some (b_dec, m) => if b' = b_dec then (Real.sqrt (r * (m : ℝ)) : ℂ) else 0
    | none => 0

/-- Compressed raising operator (adjoint of `compAnnih`). -/
def compCreate (M P N : ℕ) (r : ℝ) (i : Fin M) : Matrix (BankBits M P) (BankBits M P) ℂ :=
  (compAnnih M P N r i)ᴴ

/-- Compressed position quadrature `compZ = a_comp + a_comp†` on `BankBits M P`. -/
def compZ (M P N : ℕ) (r : ℝ) (i : Fin M) : Matrix (BankBits M P) (BankBits M P) ℂ :=
  compAnnih M P N r i + compCreate M P N r i

/-- Compressed momentum quadrature `compY = i (a_comp - a_comp†)` on `BankBits M P`. -/
def compY (M P N : ℕ) (r : ℝ) (i : Fin M) : Matrix (BankBits M P) (BankBits M P) ℂ :=
  Complex.I • (compAnnih M P N r i - compCreate M P N r i)

lemma compZ_hermitian (M P N : ℕ) (r : ℝ) (i : Fin M) : (compZ M P N r i).IsHermitian := by
  show (compAnnih M P N r i + (compAnnih M P N r i)ᴴ)ᴴ =
    compAnnih M P N r i + (compAnnih M P N r i)ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma compY_hermitian (M P N : ℕ) (r : ℝ) (i : Fin M) : (compY M P N r i).IsHermitian := by
  show (Complex.I • (compAnnih M P N r i - (compAnnih M P N r i)ᴴ))ᴴ =
    Complex.I • (compAnnih M P N r i - (compAnnih M P N r i)ᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I]
  ext a b; simp; ring

def compZHerm (M P N : ℕ) (r : ℝ) (i : Fin M) : HermitianMat (BankBits M P) ℂ :=
  ⟨compZ M P N r i, compZ_hermitian M P N r i⟩

def compYHerm (M P N : ℕ) (r : ℝ) (i : Fin M) : HermitianMat (BankBits M P) ℂ :=
  ⟨compY M P N r i, compY_hermitian M P N r i⟩

/-- Zero-count annihilation on compressed basis state (`c i = 0 → compAnnih * |encode c⟩ = 0`). -/
lemma compAnnih_zero_apply {M P N : ℕ} (r : ℝ) {c : Fin M → ℕ}
    (hsum : ∑ k : Fin M, c k < P) (hle : ∀ k : Fin M, c k ≤ N)
    (i : Fin M) (hi : c i = 0) (b' : BankBits M P) :
    compAnnih M P N r i b' (runEncodeVec M P c) = 0 := by
  simp [compAnnih, runDecrement_zero_eq_none hsum hle i hi]

/-- Invalid-code annihilation: both `compAnnih` and `compCreate` vanish on every invalid code. -/
lemma compAnnih_invalid_apply {M P N : ℕ} (r : ℝ) {b : BankBits M P}
    (hinv : isValidRunCode M P N b = false) (i : Fin M) (b' : BankBits M P) :
    compAnnih M P N r i b' b = 0 := by
  simp [compAnnih, runDecrement_invalid_eq_none hinv i]

lemma compCreate_invalid_apply {M P N : ℕ} (r : ℝ) {b : BankBits M P}
    (hinv : isValidRunCode M P N b = false) (i : Fin M) (b' : BankBits M P) :
    compCreate M P N r i b' b = 0 := by
  simp only [compCreate, Matrix.conjTranspose_apply, compAnnih, Matrix.of_apply]
  cases hdec : runDecrement M P N b' i with
  | none => simp
  | some p =>
      rcases p with ⟨b_dec, m⟩
      have hinc := (runIncrement_runDecrement hdec).1
      have hval_dec : isValidRunCode M P N b_dec = true := by
        by_contra hc
        have hf : isValidRunCode M P N b_dec = false := Bool.eq_false_iff.mpr hc
        unfold runIncrement at hinc; simp [hf] at hinc
      have hne : b ≠ b_dec := fun h => by rw [h, hval_dec] at hinv; cases hinv
      simp [hne]

/-- Truncation boundary annihilation: when `∑ c_k = P - 1` (`0 < P`), `compCreate` annihilates
    `|runEncodeVec M P c⟩` (zero leakage above total occupation `P - 1`). -/
lemma compCreate_boundary_apply {M P N : ℕ} (r : ℝ) (hP : 0 < P) {c : Fin M → ℕ}
    (hbdry : ∑ k : Fin M, c k = P - 1) (hle : ∀ k : Fin M, c k ≤ N)
    (i : Fin M) (b' : BankBits M P) :
    compCreate M P N r i b' (runEncodeVec M P c) = 0 := by
  simp only [compCreate, Matrix.conjTranspose_apply, compAnnih, Matrix.of_apply]
  cases hdec : runDecrement M P N b' i with
  | none => simp
  | some p =>
      rcases p with ⟨b_dec, m⟩
      by_cases heq : runEncodeVec M P c = b_dec
      · exfalso
        have hinc := (runIncrement_runDecrement hdec).1
        rw [← heq, runIncrement_boundary_eq_none hP hbdry hle i] at hinc
        cases hinc
      · simp [heq]

/-- **Exact intertwining of `compAnnih` with the `< P`-projected bosonic annihilation operator**
    on `Fin M → Fin (N + 1)`:
    `compAnnih i * embedBank = embedBank * (Q_bank * siteOp i (counterAnn N r) * Q_bank)`. -/
theorem compAnnih_intertwine (M P N : ℕ) (r : ℝ) (i : Fin M) :
    compAnnih M P N r i * embedBank M P N =
      embedBank M P N *
        (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
          projLt (singleBankTotal (M := M) (N := N)) P) := by
  ext b' c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [embedBank, Matrix.of_apply]
  by_cases htot : singleBankTotal c < P
  · -- LHS collapses to single `b = runEncodeVec c`
    have hL : (∑ b : BankBits M P,
        compAnnih M P N r i b' b *
          if singleBankTotal c < P ∧ b = runEncodeVec M P (fun k => (c k).val) then 1 else 0) =
        compAnnih M P N r i b' (runEncodeVec M P (fun k => (c k).val)) := by
      rw [Finset.sum_eq_single (runEncodeVec M P (fun k => (c k).val))]
      · simp [htot]
      · intro b _ hb; simp [hb]
      · simp
    rw [hL]
    have hle : ∀ k : Fin M, (c k).val ≤ N := fun k => Nat.le_of_lt_succ (c k).isLt
    by_cases hci : 0 < (c i).val
    · let c_dec : Fin M → Fin (N + 1) :=
        Function.update c i ⟨(c i).val - 1, by have := (c i).isLt; omega⟩
      have hfn_dec : (fun k : Fin M => (c_dec k).val) = Function.update (fun k => (c k).val) i ((c i).val - 1) := by
        funext k; dsimp only [c_dec]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki]
      have htot_dec : singleBankTotal c_dec < P := by
        have hle_sum : singleBankTotal c_dec ≤ singleBankTotal c := Finset.sum_le_sum fun k _ => by
          dsimp only [c_dec]
          by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update_of_ne hki]
        exact lt_of_le_of_lt hle_sum htot
      have hL_val : compAnnih M P N r i b' (runEncodeVec M P (fun k => (c k).val)) =
          if b' = runEncodeVec M P (fun k => (c_dec k).val)
          then (Real.sqrt (r * ((c i).val : ℝ)) : ℂ) else 0 := by
        simp only [compAnnih, Matrix.of_apply, runDecrement_runEncodeVec htot hle i hci, hfn_dec]
      rw [hL_val]
      -- RHS collapses to `c' = c_dec`
      symm
      rw [Finset.sum_eq_single c_dec]
      · have hmat_dec : (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
            projLt (singleBankTotal (M := M) (N := N)) P) c_dec c = (Real.sqrt (r * ((c i).val : ℝ)) : ℂ) := by
          have hother : ∀ k : Fin M, k ≠ i → c_dec k = c k := fun k hk => Function.update_of_ne hk _ c
          have hother_t : (∀ k : Fin M, k ≠ i → c_dec k = c k) ↔ True := iff_true_intro hother
          have hsucc : (c_dec i).val + 1 = (c i).val := by simp [c_dec]; omega
          simp only [projLt, Matrix.mul_diagonal, Matrix.diagonal_mul, htot_dec, htot, ↓reduceIte,
            mul_one, one_mul, siteOp_apply, hother_t, counterAnn, Matrix.of_apply, hsucc]
        rw [hmat_dec]
        simp only [htot_dec, true_and]
        split_ifs <;> ring
      · intro c' _ hc'
        have hmat0 : (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
            projLt (singleBankTotal (M := M) (N := N)) P) c' c = 0 := by
          simp only [projLt, Matrix.mul_diagonal, Matrix.diagonal_mul, siteOp_apply, counterAnn,
            Matrix.of_apply]
          by_cases h1 : singleBankTotal c' < P
          · by_cases h2 : ∀ k : Fin M, k ≠ i → c' k = c k
            · have hne_i : (c' i).val + 1 ≠ (c i).val := by
                intro heq
                apply hc'
                funext k
                by_cases hki : k = i
                · subst hki; ext; simp [c_dec]; omega
                · simp [c_dec, h2 k hki, Function.update_of_ne hki]
              simp [h1, htot, hne_i]
            · simp [h1, htot, h2]
          · simp [h1]
        rw [hmat0, mul_zero]
      · simp
    · have h0 : (c i).val = 0 := by omega
      rw [compAnnih_zero_apply r htot hle i h0 b']
      symm; refine Finset.sum_eq_zero fun c' _ => ?_
      have hmat0 : (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
          projLt (singleBankTotal (M := M) (N := N)) P) c' c = 0 := by
        simp only [projLt, Matrix.mul_diagonal, Matrix.diagonal_mul, siteOp_apply, counterAnn,
          Matrix.of_apply, h0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs <;> simp
      rw [hmat0, mul_zero]
  · -- `singleBankTotal c ≥ P`: both sides `0`
    have hL : (∑ b : BankBits M P,
        compAnnih M P N r i b' b *
          if singleBankTotal c < P ∧ b = runEncodeVec M P (fun k => (c k).val) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [htot]
    have hR : (∑ c' : Fin M → Fin (N + 1),
        (if singleBankTotal c' < P ∧ b' = runEncodeVec M P (fun k => (c' k).val) then (1 : ℂ) else 0) *
          (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
            projLt (singleBankTotal (M := M) (N := N)) P) c' c) = 0 :=
      Finset.sum_eq_zero fun c' _ => by
        simp [projLt, Matrix.mul_diagonal, htot]
    rw [hL, hR]

lemma compCreate_intertwine (M P N : ℕ) (r : ℝ) (i : Fin M) :
    compCreate M P N r i * embedBank M P N =
      embedBank M P N *
        (projLt (singleBankTotal (M := M) (N := N)) P * (siteOp i (counterAnn N r))ᴴ *
          projLt (singleBankTotal (M := M) (N := N)) P) := by
  have h1 := compAnnih_intertwine M P N r i
  have h2 : (embedBank M P N)ᴴ * compAnnih M P N r i =
      (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
        projLt (singleBankTotal (M := M) (N := N)) P) * (embedBank M P N)ᴴ := by
    have hcomm_r : compAnnih M P N r i * projValidCode M P N = compAnnih M P N r i := by
      ext b₁ b₂
      simp only [projValidCode, Matrix.mul_diagonal]
      by_cases hv : isValidRunCode M P N b₂ = true
      · simp [hv]
      · have hf : isValidRunCode M P N b₂ = false := Bool.eq_false_iff.mpr hv
        simp [hf, compAnnih_invalid_apply r hf i b₁]
    calc (embedBank M P N)ᴴ * compAnnih M P N r i
        = (embedBank M P N)ᴴ * (compAnnih M P N r i * (embedBank M P N * (embedBank M P N)ᴴ)) := by
            rw [embedBank_mul_conj, hcomm_r]
      _ = (embedBank M P N)ᴴ * ((compAnnih M P N r i * embedBank M P N) * (embedBank M P N)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ((embedBank M P N)ᴴ * embedBank M P N) *
            (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
              projLt (singleBankTotal (M := M) (N := N)) P) * (embedBank M P N)ᴴ := by
            rw [h1]; simp only [Matrix.mul_assoc]
      _ = projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterAnn N r) *
            projLt (singleBankTotal (M := M) (N := N)) P * (embedBank M P N)ᴴ := by
            rw [embedBank_conj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projLt_mul_self]
  have hdag := congrArg Matrix.conjTranspose h2
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (projLt_hermitian _ _).eq] at hdag
  simpa only [compCreate, Matrix.mul_assoc] using hdag

lemma compZ_intertwine (M P N : ℕ) (r : ℝ) (i : Fin M) :
    compZ M P N r i * embedBank M P N =
      embedBank M P N *
        (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterZ N r) *
          projLt (singleBankTotal (M := M) (N := N)) P) := by
  unfold compZ counterZ
  rw [Matrix.add_mul, compAnnih_intertwine, compCreate_intertwine, ← Matrix.mul_add]
  congr 1
  have hsite : siteOp i (counterAnn N r + (counterAnn N r)ᴴ) =
      siteOp i (counterAnn N r) + (siteOp i (counterAnn N r))ᴴ := by
    rw [siteOp_conjTranspose]
    ext x y; simp only [siteOp_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [hsite, Matrix.mul_add, Matrix.add_mul]

lemma compY_intertwine (M P N : ℕ) (r : ℝ) (i : Fin M) :
    compY M P N r i * embedBank M P N =
      embedBank M P N *
        (projLt (singleBankTotal (M := M) (N := N)) P * siteOp i (counterY N r) *
          projLt (singleBankTotal (M := M) (N := N)) P) := by
  unfold compY counterY
  rw [Matrix.smul_mul, Matrix.sub_mul, compAnnih_intertwine, compCreate_intertwine,
    ← Matrix.mul_sub, ← Matrix.mul_smul]
  congr 1
  have hsite : siteOp i (Complex.I • (counterAnn N r - (counterAnn N r)ᴴ)) =
      Complex.I • (siteOp i (counterAnn N r) - (siteOp i (counterAnn N r))ᴴ) := by
    rw [siteOp_conjTranspose]
    ext x y; simp only [siteOp_apply, Matrix.smul_apply, Matrix.sub_apply]; split_ifs <;> simp
  rw [hsite, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- Exact 1-ancilla-qubit unitary block encoding of `compAnnih M P N r i` at scale `√(r N)`,
    built directly from the computable reversible permutation `runShiftPerm M P N i` and
    `padRotMat` (`app_keep.tex:222–223,254–256`). -/
def compCounterDecUnitary (M P N : ℕ) (i : Fin M) :
    Matrix (Qubit × BankBits M P) (Qubit × BankBits M P) ℂ :=
  Matrix.of fun p q =>
    if p.2 = runShiftPerm M P N i q.2 then
      padRotMat (if isValidRunCode M P N q.2 && decide (0 < runReadoutCount M P q.2 i)
        then Real.sqrt ((runReadoutCount M P q.2 i : ℝ) / (N : ℝ)) else 0) p.1 q.1
    else 0

lemma compCounterDecUnitary_unitary (M P : ℕ) {N : ℕ} (hN : 0 < N) (i : Fin M) :
    compCounterDecUnitary M P N i ∈ Matrix.unitaryGroup (Qubit × BankBits M P) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨q₁, b₁⟩ ⟨q₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compCounterDecUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  let target : BankBits M P := runShiftPermInv M P N i b₁
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [and_true]
    rw [Finset.sum_comm, Finset.sum_eq_single target]
    · have hhit : b₁ = runShiftPerm M P N i target := (runShiftPerm_right_inv M P N i b₁).symm
      simp only [hhit, ↓reduceIte]
      set c : ℝ := if isValidRunCode M P N target && decide (0 < runReadoutCount M P target i)
        then Real.sqrt ((runReadoutCount M P target i : ℝ) / (N : ℝ)) else 0
      have hc0 : 0 ≤ c := by dsimp only [c]; split_ifs <;> positivity
      have hc1 : c ≤ 1 := by
        dsimp only [c]; split_ifs with hcond
        · rw [Real.sqrt_le_one, div_le_one (Nat.cast_pos.mpr hN)]
          have hv : isValidRunCode M P N target = true := (Bool.and_eq_true _ _).mp hcond |>.1
          obtain ⟨cv, hsum, hle, htar⟩ := (isValidRunCode_iff target).mp hv
          rw [htar, runReadoutCount_runEncodeVec cv hsum i]
          exact_mod_cast hle i
        · exact zero_le_one
      have hR := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (padRotMat_unitary hc0 hc1)) q₁ q₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, c] using hR
    · intro b _ hne
      have hne' : b₁ ≠ runShiftPerm M P N i b := fun h => hne (by
        dsimp only [target]; rw [h, runShiftPerm_left_inv])
      refine Finset.sum_eq_zero fun _ _ => by simp [hne']
    · simp
  · simp only [hb, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b₁ = runShiftPerm M P N i b
    · have h2 : b₂ ≠ runShiftPerm M P N i b := fun h2 => hb (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

theorem compCounterDecUnitary_isBlockEncoding (M P : ℕ) {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin M) :
    IsBlockEncoding (compCounterDecUnitary M P N i) (compAnnih M P N r i)
      (Real.sqrt (r * (N : ℝ))) 0 := by
  refine ⟨compCounterDecUnitary_unitary M P hN i, ?_⟩
  suffices hzb : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterDecUnitary M P N i) =
      compAnnih M P N r i by
    rw [hzb, sub_self, norm_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext b' b
  simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, compCounterDecUnitary, compAnnih,
    Matrix.of_apply, padRotMat, Matrix.cons_val_zero]
  cases hdec : runDecrement M P N b i with
  | none =>
      by_cases hcond : isValidRunCode M P N b && decide (0 < runReadoutCount M P b i)
      · exfalso
        have hv := (Bool.and_eq_true _ _).mp hcond |>.1
        have hpos := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond |>.2)
        obtain ⟨c, hsum, hle, rfl⟩ := (isValidRunCode_iff b).mp hv
        rw [runReadoutCount_runEncodeVec c hsum i] at hpos
        rw [runDecrement_runEncodeVec hsum hle i hpos] at hdec; cases hdec
      · simp [hcond]
  | some p =>
      rcases p with ⟨b_dec, m⟩
      obtain ⟨hperm, hm_eq, hv, hpos⟩ := runShiftPerm_eq_runDecrement hdec
      have hcond : (isValidRunCode M P N b && decide (0 < runReadoutCount M P b i)) = true := by
        simp [hv, hpos]
      rw [hperm, hcond]
      simp only [↓reduceIte, ← hm_eq]
      by_cases heq : b' = b_dec
      · subst heq; simp only [↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (mul_nonneg hr hNpos.le)]
        congr 2; field_simp [hNpos.ne']
      · simp [heq]

/-- Exact 2-ancilla-qubit block encoding of `compZ M P N r i` at scale `2 √(r N)`. -/
def compCounterZUnitary (M P N : ℕ) (i : Fin M) :
    Matrix ((Fin 2 × Qubit) × BankBits M P) ((Fin 2 × Qubit) × BankBits M P) ℂ :=
  lcuExactBlockEnc (K := 2) (by norm_num) (fun _ => 1) (fun _ => 1)
    (fun k => if k.val = 0 then compCounterDecUnitary M P N i else (compCounterDecUnitary M P N i)ᴴ)

/-- Exact 2-ancilla-qubit block encoding of `compY M P N r i` at scale `2 √(r N)`. -/
def compCounterYUnitary (M P N : ℕ) (i : Fin M) :
    Matrix ((Fin 2 × Qubit) × BankBits M P) ((Fin 2 × Qubit) × BankBits M P) ℂ :=
  lcuExactBlockEnc (K := 2) (by norm_num) (fun _ => 1)
    (fun k => if k.val = 0 then Complex.I else -Complex.I)
    (fun k => if k.val = 0 then compCounterDecUnitary M P N i else (compCounterDecUnitary M P N i)ᴴ)

theorem compCounterZUnitary_isBlockEncoding (M P : ℕ) {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin M) :
    IsBlockEncoding (compCounterZUnitary M P N i) (compZ M P N r i)
      (2 * Real.sqrt (r * (N : ℝ))) 0 := by
  have hdec := compCounterDecUnitary_isBlockEncoding M P hN hr i
  have hU2 : ∀ k : Fin 2, (if k.val = 0 then compCounterDecUnitary M P N i
      else (compCounterDecUnitary M P N i)ᴴ) ∈ Matrix.unitaryGroup (Qubit × BankBits M P) ℂ := fun k => by
    fin_cases k
    · exact hdec.1
    · exact hdec.conjTranspose.1
  have hlcu := lcuExactBlockEnc_isBlockEncoding (K := 2) (by norm_num)
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by norm_num)
    (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one) hU2
  have hscaled := hlcu.smul_nonneg (Real.sqrt_nonneg (r * (N : ℝ)))
  have hsc : Real.sqrt (r * (N : ℝ)) * ∑ _k : Fin 2, (1 : ℝ) = 2 * Real.sqrt (r * (N : ℝ)) := by simp; ring
  have hmat : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin 2, (((1 : ℝ) : ℂ) * 1) •
        zeroBlock (if k.val = 0 then compCounterDecUnitary M P N i else (compCounterDecUnitary M P N i)ᴴ) =
      compZ M P N r i := by
    have hzb : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterDecUnitary M P N i) =
        compAnnih M P N r i := (sub_eq_zero.mp (norm_le_zero_iff.mp hdec.2)).symm
    have hzb' : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterDecUnitary M P N i)ᴴ =
        compCreate M P N r i := by
      rw [zeroBlock_conjTranspose, compCreate, ← hzb, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Complex.ofReal_one, mul_one,
      one_smul, smul_add, hzb, hzb']
    rfl
  rw [hmat, hsc, mul_zero] at hscaled; exact hscaled

theorem compCounterYUnitary_isBlockEncoding (M P : ℕ) {N : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin M) :
    IsBlockEncoding (compCounterYUnitary M P N i) (compY M P N r i)
      (2 * Real.sqrt (r * (N : ℝ))) 0 := by
  have hdec := compCounterDecUnitary_isBlockEncoding M P hN hr i
  have hU2 : ∀ k : Fin 2, (if k.val = 0 then compCounterDecUnitary M P N i
      else (compCounterDecUnitary M P N i)ᴴ) ∈ Matrix.unitaryGroup (Qubit × BankBits M P) ℂ := fun k => by
    fin_cases k
    · exact hdec.1
    · exact hdec.conjTranspose.1
  have hlcu := lcuExactBlockEnc_isBlockEncoding (K := 2) (by norm_num)
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by norm_num)
    (sgn := fun k : Fin 2 => if k.val = 0 then Complex.I else -Complex.I)
    (fun k => by fin_cases k <;> simp) hU2
  have hscaled := hlcu.smul_nonneg (Real.sqrt_nonneg (r * (N : ℝ)))
  have hsc : Real.sqrt (r * (N : ℝ)) * ∑ _k : Fin 2, (1 : ℝ) = 2 * Real.sqrt (r * (N : ℝ)) := by simp; ring
  have hmat : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin 2, (((1 : ℝ) : ℂ) * (if k.val = 0 then Complex.I else -Complex.I)) •
        zeroBlock (if k.val = 0 then compCounterDecUnitary M P N i else (compCounterDecUnitary M P N i)ᴴ) =
      compY M P N r i := by
    have hzb : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterDecUnitary M P N i) =
        compAnnih M P N r i := (sub_eq_zero.mp (norm_le_zero_iff.mp hdec.2)).symm
    have hzb' : ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterDecUnitary M P N i)ᴴ =
        compCreate M P N r i := by
      rw [zeroBlock_conjTranspose, compCreate, ← hzb, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Complex.ofReal_one, one_mul,
      neg_smul, smul_comm ((Real.sqrt (r * (N : ℝ)) : ℝ) : ℂ), ← sub_eq_add_neg, ← smul_sub]
    rw [smul_sub, hzb, hzb']
    rfl
  rw [hmat, hsc, mul_zero] at hscaled; exact hscaled

end CompressedQuantumOperators

/-! ### 2.2 Two-Bank Compressed Pulse Hamiltonian, Block Encoding & Discard-Retire-Reset Kraus Channel -/

section TwoBankChannelAndEquivalence

open scoped Matrix.Norms.L2Operator

/-- Two-bank compressed Hilbert space: `(data × ref) × (retiringBank × activeBank)`,
    holding ONLY `2 * (M + P)` counter qubits (independent of `T`!). -/
abbrev TwoBankSpaceRef (B M P : ℕ) (d_reg ref : Type) : Type :=
  ((Fin B → d_reg) × ref) × (BankBits M P × BankBits M P)

/-- Single-bank live state space between pulses: `(data × ref) × activeBank`. -/
abbrev OneBankSpaceRef (B M P : ℕ) (d_reg ref : Type) : Type :=
  ((Fin B → d_reg) × ref) × BankBits M P

/-- Two-bank compressed Hilbert space without external reference (`ref = PUnit` specialization
    for the executed protocol): `(Fin B → d_reg) × (BankBits M P × BankBits M P)`. -/
abbrev TwoBankSpace (B M P : ℕ) (d_reg : Type) : Type :=
  (Fin B → d_reg) × (BankBits M P × BankBits M P)

/-- Single-bank live state space without external reference. -/
abbrev OneBankSpace (B M P : ℕ) (d_reg : Type) : Type :=
  (Fin B → d_reg) × BankBits M P

/-- Pure vacuum ket `|zeroBankVec M P⟩` on a compressed `(M + P)`-bit bank. -/
def zeroBankKet (M P : ℕ) : Ket (BankBits M P) :=
  ⟨fun b => if b = zeroBankVec M P then 1 else 0, by
    rw [Finset.sum_eq_single (zeroBankVec M P)]
    · simp
    · intro b _ hb; simp [hb]
    · simp⟩

/-- Two-bank compressed pulse Hamiltonian on `(data × ref) × (retiringBank × activeBank)`:
    acts via `compZ` on the active bank (`slot 2`), via `compY` on the retiring bank (`slot 1`)
    when `hasRetiring = true`, via `batchAvgA` / `batchAvgD` on `data`, and as identity on `ref`. -/
def twoBankPulseHMat (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    Matrix (TwoBankSpaceRef B M P d_reg ref) (TwoBankSpaceRef B M P d_reg ref) ℂ :=
  ((β : ℂ) • ∑ i : Fin M,
    ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
      (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
       if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
       else 0)) -
  (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
    ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
      (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ))

lemma twoBankPulseHMat_herm (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    (twoBankPulseHMat B (P := P) (N := N) (ref := ref) S hasRetiring β).IsHermitian := by
  unfold twoBankPulseHMat
  have h1 : ∀ i : Fin M,
      (((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
         if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
         else 0))ᴴ =
      ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
         if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
         else 0) := fun i => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      (batchAvgA B S i).H.eq, Matrix.conjTranspose_one, (compZ_hermitian M P N 4096 i).eq]
    cases hasRetiring
    · simp
    · simp [Matrix.conjTranspose_kronecker, (compY_hermitian M P N 4096 i).eq]
  have h2 : ∀ i : Fin M,
      (((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ))ᴴ =
      ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ) := fun i => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      (batchAvgD B S i).H.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  show (_ - _)ᴴ = _ - _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
  simp_rw [h1, h2, Complex.star_def, Complex.conj_ofReal]

def twoBankPulseHRef (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    HermitianMat (TwoBankSpaceRef B M P d_reg ref) ℂ :=
  ⟨twoBankPulseHMat B (P := P) (N := N) (ref := ref) S hasRetiring β,
   twoBankPulseHMat_herm B (P := P) (N := N) (ref := ref) S hasRetiring β⟩

/-- No-reference specialization of `twoBankPulseHRef` on `TwoBankSpace B M P d_reg`. -/
def twoBankPulseH (B : ℕ) {M P N : ℕ} {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    HermitianMat (TwoBankSpace B M P d_reg) ℂ :=
  ⟨((β : ℂ) • ∑ i : Fin M,
      (batchAvgA B S i).mat ⊗ₖ
        (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
         if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
         else 0)) -
    (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
      (batchAvgD B S i).mat ⊗ₖ
        (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)), by
    show (_ - _)ᴴ = _ - _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
    simp_rw [Complex.star_def, Complex.conj_ofReal]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, (batchAvgA B S i).H.eq, Matrix.conjTranspose_add,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (compZ_hermitian M P N 4096 i).eq]
      cases hasRetiring
      · simp
      · simp [Matrix.conjTranspose_kronecker, (compY_hermitian M P N 4096 i).eq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, (batchAvgD B S i).H.eq, Matrix.conjTranspose_one]⟩

/-- **Exact Block Encoding of `twoBankPulseH` on `TwoBankSpace B M P d_reg`:**
    Reuses the exact `KeepLayerAnc M B A` ancilla register and power-of-2 normalization
    `α_pad ≤ 2 * M * (4 * b_* * √(4096 N) + b_*^2) + 2` while acting ONLY on the two
    `(M + P)`-bit compressed banks `BankBits M P × BankBits M P`! -/
theorem twoBankPulseBlockEnc {M P N B : ℕ} {A d_reg : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg]
    [NeZero M] [NeZero B]
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × d_reg) (A × d_reg) ℂ)
    (hU_S : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × d_reg) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_S i) = (S i).mat)
    (hasRetiring : Bool) {β b_star : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ b_star) :
    let α_raw : ℝ := (M : ℝ) * (4 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + β ^ 2)
    let α_pad : ℕ := 2 ^ Nat.clog 2 ⌈α_raw⌉₊
    ∃ U_pad : Matrix (KeepLayerAnc M B A × TwoBankSpace B M P d_reg)
                     (KeepLayerAnc M B A × TwoBankSpace B M P d_reg) ℂ,
      IsBlockEncoding U_pad (twoBankPulseH B (P := P) (N := N) S hasRetiring β).mat (α_pad : ℝ) 0 ∧
      (α_pad : ℝ) ≤ 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) + 2 := by
  intro α_raw α_pad
  -- Lift `U_S i` to register `k : Fin B`, then LCU average for `batchAvgA` and `batchAvgD`
  let liftReg : Fin B → Matrix (A × d_reg) (A × d_reg) ℂ →
      Matrix (A × (Fin B → d_reg)) (A × (Fin B → d_reg)) ℂ := fun k U =>
    Matrix.of fun p q =>
      if ∀ l : Fin B, l ≠ k → p.2 l = q.2 l then U (p.1, p.2 k) (q.1, q.2 k) else 0
  have hliftReg_u : ∀ (k : Fin B) (U : Matrix (A × d_reg) (A × d_reg) ℂ),
      U ∈ Matrix.unitaryGroup (A × d_reg) ℂ →
      liftReg k U ∈ Matrix.unitaryGroup (A × (Fin B → d_reg)) ℂ :=
    fun k _ hU => liftEffectToReg_unitary k hU
  have hlift_zb : ∀ (k : Fin B) (i : Fin M),
      zeroBlock (liftReg k (U_S i)) = (regHerm k (S i)).mat :=
    fun k i => liftEffectToReg_zeroBlock k (U_S i) (S i) (hU_zb i)
  let padCnt : Matrix (A × (Fin B → d_reg)) (A × (Fin B → d_reg)) ℂ →
      Matrix ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg))
             ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg)) ℂ := fun U =>
    Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0
  have hpadCnt_u : ∀ U, U ∈ Matrix.unitaryGroup (A × (Fin B → d_reg)) ℂ →
      padCnt U ∈ Matrix.unitaryGroup ((ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg)) ℂ := by
    intro U hU
    have hUU := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨z₁, a₁⟩, x₁⟩ ⟨⟨z₂, a₂⟩, x₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : (ZMod (2 ^ counterBits 2) × A) × (Fin B → d_reg) => _),
      Fintype.sum_prod_type (f := fun za : ZMod (2 ^ counterBits 2) × A => _)]
    simp only [Matrix.conjTranspose_apply, padCnt, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hz : z₁ = z₂
    · subst hz
      rw [Finset.sum_eq_single z₁]
      · have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hxy
        simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply,
          Prod.mk.injEq] at hxy
        simpa only [↓reduceIte, true_and] using hxy
      · intro z _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · simp
    · simp only [hz, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : z₁ = z
      · have h2 : z₂ ≠ z := fun h => hz (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  let U_A_reg : Fin M → Matrix (KeepLayerDataAnc B A × (Fin B → d_reg))
      (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ)) (fun k => padCnt (liftReg k (U_S i)))
  let U_D_reg : Fin M → Matrix (KeepLayerDataAnc B A × (Fin B → d_reg))
      (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    lcuExactBlockEnc hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℂ))
      (fun k => reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftReg k (U_S i)))
  have hUA_u : ∀ i, U_A_reg i ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    (lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => hpadCnt_u _ (hliftReg_u k _ (hU_S i)))).1
  have hUD_u : ∀ i, U_D_reg i ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ := fun i =>
    (lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => reusableProdUnitary_unitary (m := 2) (fun _ => hliftReg_u k _ (hU_S i)))).1
  have hUA_zb : ∀ i, zeroBlock (U_A_reg i) = (batchAvgA B S i).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => hpadCnt_u _ (hliftReg_u k _ (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_pad : ∀ k : Fin B, zeroBlock (padCnt (liftReg k (U_S i))) = (regHerm k (S i)).mat := fun k => by
      rw [← hlift_zb k i]; ext x y
      simp only [zeroBlock_apply, padCnt, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, ↓reduceIte]
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_pad] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun X => ((B : ℝ)⁻¹ : ℂ) • X) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    rw [← hmul]; unfold batchAvgA; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    ext a b; simp [Complex.real_smul]
  have hUD_zb : ∀ i, zeroBlock (U_D_reg i) = (batchAvgD B S i).mat := by
    intro i
    have hlcu := lcuExactBlockEnc_isBlockEncoding hB (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simp; exact Nat.cast_pos.mpr hB) (sgn := fun _ => (1 : ℂ)) (fun _ => norm_one)
      (fun k => reusableProdUnitary_unitary (m := 2) (fun _ => hliftReg_u k _ (hU_S i)))
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hlcu.2)
    have hsum1 : ((∑ _k : Fin B, (1 : ℝ) : ℝ) : ℂ) = ((B : ℝ) : ℂ) := by simp
    rw [hsum1] at h0
    have hzb_prod : ∀ k : Fin B,
        zeroBlock (reusableProdUnitary (m := 2) (fun _ : Fin 2 => liftReg k (U_S i))) =
        (regHerm k (S i ^ 2)).mat := fun k => by
      rw [reusableProdUnitary_zeroBlock]
      simp only [matFinProd, Matrix.mul_one, hlift_zb k i, regHerm_mat, HermitianMat.mat_pow, sq]
      exact regOp_mul_same k (S i).mat (S i).mat
    simp only [Complex.ofReal_one, one_mul, one_smul, hzb_prod] at h0
    have hBne : ((B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
    have hmul := congrArg (fun X => ((B : ℝ)⁻¹ : ℂ) • X) h0
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hmul
    rw [← hmul]; unfold batchAvgD; rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
    ext a b; simp [Complex.real_smul]
  -- Lift active-bank (`slot 2`) and retiring-bank (`slot 1`) unitaries paired with `U_dat`
  let liftActiveDat : Matrix ((Fin 2 × Qubit) × BankBits M P) ((Fin 2 × Qubit) × BankBits M P) ℂ →
      Matrix (KeepLayerDataAnc B A × (Fin B → d_reg)) (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      Matrix (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg)
             (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := fun U_cnt U_dat =>
    Matrix.of fun p q =>
      if p.2.2.1 = q.2.2.1 then
        U_cnt (p.1.1, p.2.2.2) (q.1.1, q.2.2.2) * U_dat (p.1.2, p.2.1) (q.1.2, q.2.1)
      else 0
  let liftRetiringDat : Matrix ((Fin 2 × Qubit) × BankBits M P) ((Fin 2 × Qubit) × BankBits M P) ℂ →
      Matrix (KeepLayerDataAnc B A × (Fin B → d_reg)) (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      Matrix (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg)
             (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := fun U_cnt U_dat =>
    Matrix.of fun p q =>
      if p.2.2.2 = q.2.2.2 then
        U_cnt (p.1.1, p.2.2.1) (q.1.1, q.2.2.1) * U_dat (p.1.2, p.2.1) (q.1.2, q.2.1)
      else 0
  let liftPureDat : Matrix (KeepLayerDataAnc B A × (Fin B → d_reg)) (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      Matrix (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg)
             (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := fun U_dat =>
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.2.2 = q.2.2 then U_dat (p.1.2, p.2.1) (q.1.2, q.2.1) else 0
  let zeroEncU : Matrix (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg)
                        (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ :=
    Matrix.of fun p q =>
      if p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then
        (Qubit.X : Matrix Qubit Qubit ℂ) p.1.1.2 q.1.1.2
      else 0
  have hliftActive_u : ∀ U_cnt U_dat,
      U_cnt ∈ Matrix.unitaryGroup ((Fin 2 × Qubit) × BankBits M P) ℂ →
      U_dat ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      liftActiveDat U_cnt U_dat ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := by
    intro U_cnt U_dat hUc hUd
    have hUc1 := (Matrix.mem_unitaryGroup_iff).mp hUc
    have hUd1 := (Matrix.mem_unitaryGroup_iff).mp hUd
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨ac₁, ad₁⟩, x₁, r₁, a₁⟩ ⟨⟨ac₂, ad₂⟩, x₂, r₂, a₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × TwoBankSpace B M P d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _)]
    have hsp : ∀ (ac : Fin 2 × Qubit) (ad : KeepLayerDataAnc B A),
        (∑ s : TwoBankSpace B M P d_reg,
          liftActiveDat U_cnt U_dat ((ac₁, ad₁), (x₁, (r₁, a₁))) ((ac, ad), s) *
          (liftActiveDat U_cnt U_dat)ᴴ ((ac, ad), s) ((ac₂, ad₂), (x₂, (r₂, a₂)))) =
        ∑ x : Fin B → d_reg, ∑ r : BankBits M P, ∑ a : BankBits M P,
          (if r₁ = r then U_cnt (ac₁, a₁) (ac, a) * U_dat (ad₁, x₁) (ad, x) else 0) *
          star (if r₂ = r then U_cnt (ac₂, a₂) (ac, a) * U_dat (ad₂, x₂) (ad, x) else 0) := fun ac ad => by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_prod_type]; rfl
    simp_rw [hsp]; simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hr : r₁ = r₂
    · subst hr
      have hsum_r : ∀ ac ad x,
          (∑ r : BankBits M P, ∑ a : BankBits M P,
            (if r₁ = r then U_cnt (ac₁, a₁) (ac, a) * U_dat (ad₁, x₁) (ad, x) else 0) *
            star (if r₁ = r then U_cnt (ac₂, a₂) (ac, a) * U_dat (ad₂, x₂) (ad, x) else 0)) =
          (∑ a : BankBits M P, U_cnt (ac₁, a₁) (ac, a) * star (U_cnt (ac₂, a₂) (ac, a))) *
            (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := fun ac ad x => by
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by simp [star_mul']; ring
        · intro r _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      simp_rw [hsum_r]
      have hfac :
          (∑ ac : Fin 2 × Qubit, ∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg,
            (∑ a : BankBits M P, U_cnt (ac₁, a₁) (ac, a) * star (U_cnt (ac₂, a₂) (ac, a))) *
              (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x)))) =
          (∑ ac : Fin 2 × Qubit, ∑ a : BankBits M P, U_cnt (ac₁, a₁) (ac, a) * star (U_cnt (ac₂, a₂) (ac, a))) *
          (∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg, U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ac _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ad _ => by rw [Finset.mul_sum]
      rw [hfac]
      have h1 := congrFun₂ hUc1 (ac₁, a₁) (ac₂, a₂)
      have h2 := congrFun₂ hUd1 (ad₁, x₁) (ad₂, x₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1 h2
      simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply, Prod.mk.injEq] at h1 h2
      rw [h1, h2]
      by_cases h_ac : ac₁ = ac₂ <;> by_cases h_ad : ad₁ = ad₂ <;>
        by_cases h_x : x₁ = x₂ <;> by_cases h_a : a₁ = a₂ <;> simp [h_ac, h_ad, h_x, h_a]
    · simp only [hr, false_and, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : r₁ = r
      · have h2 : r₂ ≠ r := fun h => hr (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hliftRetiring_u : ∀ U_cnt U_dat,
      U_cnt ∈ Matrix.unitaryGroup ((Fin 2 × Qubit) × BankBits M P) ℂ →
      U_dat ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      liftRetiringDat U_cnt U_dat ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := by
    intro U_cnt U_dat hUc hUd
    have hUc1 := (Matrix.mem_unitaryGroup_iff).mp hUc
    have hUd1 := (Matrix.mem_unitaryGroup_iff).mp hUd
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨ac₁, ad₁⟩, x₁, r₁, a₁⟩ ⟨⟨ac₂, ad₂⟩, x₂, r₂, a₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × TwoBankSpace B M P d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _)]
    have hsp : ∀ (ac : Fin 2 × Qubit) (ad : KeepLayerDataAnc B A),
        (∑ s : TwoBankSpace B M P d_reg,
          liftRetiringDat U_cnt U_dat ((ac₁, ad₁), (x₁, (r₁, a₁))) ((ac, ad), s) *
          (liftRetiringDat U_cnt U_dat)ᴴ ((ac, ad), s) ((ac₂, ad₂), (x₂, (r₂, a₂)))) =
        ∑ x : Fin B → d_reg, ∑ r : BankBits M P, ∑ a : BankBits M P,
          (if a₁ = a then U_cnt (ac₁, r₁) (ac, r) * U_dat (ad₁, x₁) (ad, x) else 0) *
          star (if a₂ = a then U_cnt (ac₂, r₂) (ac, r) * U_dat (ad₂, x₂) (ad, x) else 0) := fun ac ad => by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_prod_type]; rfl
    simp_rw [hsp]; simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      have hsum_a : ∀ ac ad x,
          (∑ r : BankBits M P, ∑ a : BankBits M P,
            (if a₁ = a then U_cnt (ac₁, r₁) (ac, r) * U_dat (ad₁, x₁) (ad, x) else 0) *
            star (if a₁ = a then U_cnt (ac₂, r₂) (ac, r) * U_dat (ad₂, x₂) (ad, x) else 0)) =
          (∑ r : BankBits M P, U_cnt (ac₁, r₁) (ac, r) * star (U_cnt (ac₂, r₂) (ac, r))) *
            (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := fun ac ad x => by
        rw [Finset.sum_comm, Finset.sum_eq_single a₁]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by simp [star_mul']; ring
        · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      simp_rw [hsum_a]
      have hfac :
          (∑ ac : Fin 2 × Qubit, ∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg,
            (∑ r : BankBits M P, U_cnt (ac₁, r₁) (ac, r) * star (U_cnt (ac₂, r₂) (ac, r))) *
              (U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x)))) =
          (∑ ac : Fin 2 × Qubit, ∑ r : BankBits M P, U_cnt (ac₁, r₁) (ac, r) * star (U_cnt (ac₂, r₂) (ac, r))) *
          (∑ ad : KeepLayerDataAnc B A, ∑ x : Fin B → d_reg, U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ac _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ad _ => by rw [Finset.mul_sum]
      rw [hfac]
      have h1 := congrFun₂ hUc1 (ac₁, r₁) (ac₂, r₂)
      have h2 := congrFun₂ hUd1 (ad₁, x₁) (ad₂, x₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1 h2
      simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply, Prod.mk.injEq] at h1 h2
      rw [h1, h2]
      by_cases h_ac : ac₁ = ac₂ <;> by_cases h_ad : ad₁ = ad₂ <;>
        by_cases h_x : x₁ = x₂ <;> by_cases h_r : r₁ = r₂ <;> simp [h_ac, h_ad, h_x, h_r]
    · simp only [ha, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : a₁ = a
      · have h2 : a₂ ≠ a := fun h => ha (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hliftPure_u : ∀ U_dat,
      U_dat ∈ Matrix.unitaryGroup (KeepLayerDataAnc B A × (Fin B → d_reg)) ℂ →
      liftPureDat U_dat ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := by
    intro U_dat hUd
    have hUd1 := (Matrix.mem_unitaryGroup_iff).mp hUd
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨ac₁, ad₁⟩, x₁, c₁⟩ ⟨⟨ac₂, ad₂⟩, x₂, c₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × TwoBankSpace B M P d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _)]
    have hsp : ∀ (ac : Fin 2 × Qubit) (ad : KeepLayerDataAnc B A),
        (∑ s : TwoBankSpace B M P d_reg,
          liftPureDat U_dat ((ac₁, ad₁), (x₁, c₁)) ((ac, ad), s) *
          (liftPureDat U_dat)ᴴ ((ac, ad), s) ((ac₂, ad₂), (x₂, c₂))) =
        ∑ x : Fin B → d_reg, ∑ c : BankBits M P × BankBits M P,
          (if ac₁ = ac ∧ c₁ = c then U_dat (ad₁, x₁) (ad, x) else 0) *
          star (if ac₂ = ac ∧ c₂ = c then U_dat (ad₂, x₂) (ad, x) else 0) := fun ac ad => by
      rw [Fintype.sum_prod_type]; rfl
    simp_rw [hsp]; simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hacc : ac₁ = ac₂ ∧ c₁ = c₂
    · rcases hacc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single ac₁]
      · have hinner : ∀ ad x, ∑ c : BankBits M P × BankBits M P,
            (if ac₁ = ac₁ ∧ c₁ = c then U_dat (ad₁, x₁) (ad, x) else 0) *
            star (if ac₁ = ac₁ ∧ c₁ = c then U_dat (ad₂, x₂) (ad, x) else 0) =
            U_dat (ad₁, x₁) (ad, x) * star (U_dat (ad₂, x₂) (ad, x)) := fun ad x => by
          rw [Finset.sum_eq_single c₁]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        refine (Finset.sum_congr rfl fun ad _ => Finset.sum_congr rfl fun x _ => hinner ad x).trans ?_
        have h2 := congrFun₂ hUd1 (ad₁, x₁) (ad₂, x₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h2
        simp only [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply, Prod.mk.injEq] at h2
        rw [h2]; by_cases ha : ad₁ = ad₂ <;> by_cases hx : x₁ = x₂ <;> simp [ha, hx]
      · intro ac _ hac; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hac]
      · simp
    · have hne : ¬ ((ac₁ = ac₂ ∧ ad₁ = ad₂) ∧ x₁ = x₂ ∧ c₁ = c₂) := fun h => hacc ⟨h.1.1, h.2.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun ac _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : ac₁ = ac ∧ c₁ = c
      · have h2 : ¬ (ac₂ = ac ∧ c₂ = c) := fun h => hacc ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hzeroEncU_u : zeroEncU ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨⟨f₁, q₁⟩, ad₁⟩, s₁⟩ ⟨⟨⟨f₂, q₂⟩, ad₂⟩, s₂⟩
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : KeepLayerTermAnc B A × TwoBankSpace B M P d_reg => _),
      Fintype.sum_prod_type (f := fun a : (Fin 2 × Qubit) × KeepLayerDataAnc B A => _),
      Fintype.sum_prod_type (f := fun ac : Fin 2 × Qubit => _)]
    simp only [Matrix.conjTranspose_apply, zeroEncU, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : f₁ = f₂ ∧ ad₁ = ad₂ ∧ s₁ = s₂
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single f₁]
      · have hinner : ∀ q : Qubit,
            ∑ ad : KeepLayerDataAnc B A, ∑ s : TwoBankSpace B M P d_reg,
              (if f₁ = f₁ ∧ ad₁ = ad ∧ s₁ = s then (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q else 0) *
              star (if f₁ = f₁ ∧ ad₁ = ad ∧ s₁ = s then (Qubit.X : Matrix Qubit Qubit ℂ) q₂ q else 0) =
            (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q * star ((Qubit.X : Matrix Qubit Qubit ℂ) q₂ q) := fun q => by
          rw [Finset.sum_eq_single ad₁]
          · rw [Finset.sum_eq_single s₁]
            · simp
            · intro s _ hs; simp [Ne.symm hs]
            · simp
          · intro ad _ had; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm had]
          · simp
        refine (Finset.sum_congr rfl fun q _ => hinner q).trans ?_
        fin_cases q₁ <;> fin_cases q₂ <;> simp [Fin.sum_univ_two, Qubit.X]
      · intro f _ hf; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf]
      · simp
    · have hne : ¬ (((f₁ = f₂ ∧ q₁ = q₂) ∧ ad₁ = ad₂) ∧ s₁ = s₂) := fun h => hrest ⟨h.1.1.1, h.1.2, h.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun ad _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : f₁ = f ∧ ad₁ = ad ∧ s₁ = s
      · have h2 : ¬ (f₂ = f ∧ ad₂ = ad ∧ s₂ = s) :=
          fun h => hrest ⟨h1.1.trans h.1.symm, h1.2.1.trans h.2.1.symm, h1.2.2.trans h.2.2.symm⟩
        simp only [h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hzeroEncU_zb : zeroBlock zeroEncU = 0 := by
    ext p q
    simp only [zeroBlock_apply, zeroEncU, Matrix.of_apply, Matrix.zero_apply,
      Prod.fst_zero, Prod.snd_zero, Qubit.X]
    split_ifs <;> simp
  -- Assemble `3 * M` LCU terms matching `twoBankPulseH` identically
  let termW : Fin (3 * M) → ℝ := fun r =>
    if r.val / M = 0 then 2 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ))
    else if r.val / M = 1 then 2 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ))
    else β ^ 2
  let termSgn : Fin (3 * M) → ℂ := fun r =>
    if r.val / M = 0 then 1 else if r.val / M = 1 then 1 else -1
  let termU : Fin (3 * M) →
      Matrix (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg)
             (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := fun r =>
    let i : Fin M := ⟨r.val % M, Nat.mod_lt _ hM⟩
    if r.val / M = 0 then liftActiveDat (compCounterZUnitary M P N i) (U_A_reg i)
    else if r.val / M = 1 then
      if hasRetiring then liftRetiringDat (compCounterYUnitary M P N i) (U_A_reg i)
      else zeroEncU
    else liftPureDat (U_D_reg i)
  have htu : ∀ r, termU r ∈ Matrix.unitaryGroup (KeepLayerTermAnc B A × TwoBankSpace B M P d_reg) ℂ := fun r => by
    dsimp only [termU]; split_ifs
    · exact hliftActive_u _ _ (compCounterZUnitary_isBlockEncoding M P hN (by norm_num : (0 : ℝ) ≤ 4096) _).1 (hUA_u _)
    · exact hliftRetiring_u _ _ (compCounterYUnitary_isBlockEncoding M P hN (by norm_num : (0 : ℝ) ≤ 4096) _).1 (hUA_u _)
    · exact hzeroEncU_u
    · exact hliftPure_u _ (hUD_u _)
  let e3M : Fin 3 × Fin M ≃ Fin (3 * M) :=
    { toFun := fun p => ⟨p.1.val * M + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun r => (⟨r.val / M, Nat.div_lt_of_lt_mul (by have hr := r.isLt; linarith)⟩, ⟨r.val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨a, i⟩ => by
        ext
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt, add_zero]
        · dsimp only; rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun r => by ext; dsimp only; rw [mul_comm (r.val / M) M]; exact Nat.div_add_mod r.val M }
  have hq0 : ∀ i : Fin M, (e3M (0, i)).val / M = 0 := fun i => by
    change (0 * M + i.val) / M = 0
    simp [Nat.div_eq_of_lt i.isLt]
  have hq1 : ∀ i : Fin M, (e3M (1, i)).val / M = 1 := fun i => by
    change (1 * M + i.val) / M = 1
    rw [one_mul, show M + i.val = i.val + M * 1 by ring, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt i.isLt]
  have hq2 : ∀ i : Fin M, (e3M (2, i)).val / M = 2 := fun i => by
    change (2 * M + i.val) / M = 2
    rw [show 2 * M + i.val = i.val + M * 2 by ring, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt i.isLt]
  have hr_mod : ∀ (a : Fin 3) (i : Fin M), (⟨(e3M (a, i)).val % M, Nat.mod_lt _ hM⟩ : Fin M) = i := fun a i => by
    ext; change (a.val * M + i.val) % M = i.val
    rw [mul_comm a.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hW_nn : ∀ r, 0 ≤ termW r := fun r => by dsimp only [termW]; split_ifs <;> positivity
  have hW_sum : ∑ r : Fin (3 * M), termW r = α_raw := by
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : ∑ i : Fin M, termW (e3M (0, i)) = (M : ℝ) * (2 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ))) := by
      simp only [termW, hq0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ i : Fin M, termW (e3M (1, i)) = (M : ℝ) * (2 * β * Real.sqrt ((4096 : ℝ) * (N : ℝ))) := by
      simp only [termW, hq1, one_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin M, termW (e3M (2, i)) = (M : ℝ) * (β ^ 2) := by
      simp only [termW, hq2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h0, h1, h2]; dsimp only [α_raw]; ring
  have hα_pos : 0 < α_raw := by
    dsimp only [α_raw]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    positivity
  have hSgn : ∀ r, ‖termSgn r‖ = 1 := fun r => by dsimp only [termSgn]; split_ifs <;> simp
  have h3M : 0 < 3 * M := by omega
  let U_lcu := lcuExactBlockEnc h3M termW termSgn termU
  have hlcu := lcuExactBlockEnc_isBlockEncoding h3M hW_nn (by rw [hW_sum]; exact hα_pos) hSgn htu
  have hzb_compZ : ∀ i : Fin M,
      ((2 * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterZUnitary M P N i) =
      compZ M P N 4096 i := fun i =>
    (sub_eq_zero.mp (norm_le_zero_iff.mp (compCounterZUnitary_isBlockEncoding M P hN (by norm_num) i).2)).symm
  have hzb_compY : ∀ i : Fin M,
      ((2 * Real.sqrt ((4096 : ℝ) * (N : ℝ)) : ℝ) : ℂ) • zeroBlock (compCounterYUnitary M P N i) =
      compY M P N 4096 i := fun i =>
    (sub_eq_zero.mp (norm_le_zero_iff.mp (compCounterYUnitary_isBlockEncoding M P hN (by norm_num) i).2)).symm
  have hsum_mat :
      (∑ r : Fin (3 * M), ((termW r : ℂ) * termSgn r) • zeroBlock (termU r)) =
      (twoBankPulseH B (P := P) (N := N) S hasRetiring β).mat := by
    rw [← Equiv.sum_comp e3M, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hpart0 : ∑ i : Fin M, ((termW (e3M (0, i)) : ℂ) * termSgn (e3M (0, i))) • zeroBlock (termU (e3M (0, i))) =
        (β : ℂ) • ∑ i : Fin M, (batchAvgA B S i).mat ⊗ₖ
          ((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [termW, termSgn, termU]
      rw [hq0 i, hr_mod 0 i]; simp only [↓reduceIte, mul_one]
      ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
      have hZ := congrFun₂ (hzb_compZ i) a₁ a₂
      have hA := congrFun₂ (hUA_zb i) x₁ x₂
      simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, liftActiveDat, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero] at hZ hA ⊢
      rw [hA]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [↓reduceIte, one_mul]
        calc ((2 * β * Real.sqrt (4096 * (N : ℝ)) : ℝ) : ℂ) *
              (compCounterZUnitary M P N i (0, a₁) (0, a₂) * (batchAvgA B S i).mat x₁ x₂)
            = (β : ℂ) * ((batchAvgA B S i).mat x₁ x₂ *
                (((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ) : ℂ) * compCounterZUnitary M P N i (0, a₁) (0, a₂))) := by
              push_cast; ring
          _ = (β : ℂ) * ((batchAvgA B S i).mat x₁ x₂ * compZ M P N 4096 i a₁ a₂) := by rw [hZ]
      · simp [hr]
    have hpart1 : ∑ i : Fin M, ((termW (e3M (1, i)) : ℂ) * termSgn (e3M (1, i))) • zeroBlock (termU (e3M (1, i))) =
        (β : ℂ) • ∑ i : Fin M, (batchAvgA B S i).mat ⊗ₖ
          (if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ) else 0) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [termW, termSgn, termU]
      rw [hq1 i, hr_mod 1 i]; simp only [one_ne_zero, ↓reduceIte, mul_one]
      cases hasRetiring
      · simp only [Bool.false_eq_true, ↓reduceIte, hzeroEncU_zb, smul_zero]
        ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩; simp
      · simp only [↓reduceIte]
        ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
        have hY := congrFun₂ (hzb_compY i) r₁ r₂
        have hA := congrFun₂ (hUA_zb i) x₁ x₂
        simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, liftRetiringDat, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero] at hY hA ⊢
        rw [hA]
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte, mul_one]
          calc ((2 * β * Real.sqrt (4096 * (N : ℝ)) : ℝ) : ℂ) *
                (compCounterYUnitary M P N i (0, r₁) (0, r₂) * (batchAvgA B S i).mat x₁ x₂)
              = (β : ℂ) * ((batchAvgA B S i).mat x₁ x₂ *
                  (((2 * Real.sqrt (4096 * (N : ℝ)) : ℝ) : ℂ) * compCounterYUnitary M P N i (0, r₁) (0, r₂))) := by
                push_cast; ring
            _ = (β : ℂ) * ((batchAvgA B S i).mat x₁ x₂ * compY M P N 4096 i r₁ r₂) := by rw [hY]
        · simp [ha]
    have hpart2 : ∑ i : Fin M, ((termW (e3M (2, i)) : ℂ) * termSgn (e3M (2, i))) • zeroBlock (termU (e3M (2, i))) =
        -(((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M, (batchAvgD B S i).mat ⊗ₖ
          (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)) := by
      rw [← neg_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [termW, termSgn, termU]
      rw [hq2 i, hr_mod 2 i]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, mul_neg_one]
      ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
      have hD := congrFun₂ (hUD_zb i) x₁ x₂
      simp only [Matrix.smul_apply, smul_eq_mul, zeroBlock_apply, liftPureDat, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero, true_and] at hD ⊢
      rw [hD]; split_ifs <;> simp
    rw [hpart0, hpart1, hpart2]
    ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
    change _ = ((((β : ℂ) • ∑ i : Fin M,
        (batchAvgA B S i).mat ⊗ₖ
          (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
           if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
           else 0)) -
      (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        (batchAvgD B S i).mat ⊗ₖ
          (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ))) :
        Matrix (TwoBankSpace B M P d_reg) (TwoBankSpace B M P d_reg) ℂ) (x₁, r₁, a₁) (x₂, r₂, a₂)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      mul_add, Finset.sum_add_distrib]
    ring
  rw [hW_sum, hsum_mat] at hlcu
  have hα_le_pad : α_raw ≤ (α_pad : ℝ) := by
    have h1 : α_raw ≤ (⌈α_raw⌉₊ : ℝ) := Nat.le_ceil α_raw
    have h2 : (⌈α_raw⌉₊ : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈α_raw⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two ⌈α_raw⌉₊
    exact h1.trans h2
  have hpad_le_2 : (α_pad : ℝ) ≤ 2 * α_raw + 2 := by
    have hceil_pos : 0 < ⌈α_raw⌉₊ := Nat.ceil_pos.mpr hα_pos
    have hpow_le : 2 ^ Nat.clog 2 ⌈α_raw⌉₊ ≤ 2 * ⌈α_raw⌉₊ := by
      by_cases h1 : ⌈α_raw⌉₊ ≤ 1
      · have h1' : ⌈α_raw⌉₊ = 1 := by omega
        rw [h1']; norm_num
      · have hk_pos : 0 < Nat.clog 2 ⌈α_raw⌉₊ := Nat.clog_pos one_lt_two (by omega)
        have hlt : 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) < ⌈α_raw⌉₊ :=
          (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
        have hmul : 2 ^ Nat.clog 2 ⌈α_raw⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈α_raw⌉₊ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
        omega
    have h1 : (α_pad : ℝ) ≤ 2 * (⌈α_raw⌉₊ : ℝ) := by exact_mod_cast hpow_le
    have h2 : (⌈α_raw⌉₊ : ℝ) < α_raw + 1 := Nat.ceil_lt_add_one hα_pos.le
    linarith
  have hα_le_b : α_raw ≤ (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b_star ^ 2) := by
    dsimp only [α_raw]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (pow_le_pow_left₀ hβ_pos.le hβ_le 2)) (Nat.cast_nonneg M)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) (Real.sqrt_nonneg _)
  refine ⟨padBlockEnc U_lcu α_raw (α_pad : ℝ), ?_, by linarith⟩
  have hpad := IsBlockEncoding.pad_scale hlcu hα_pos hα_le_pad
  simpa only [mul_zero] using hpad

/-! ### 2.3 Stinespring / Discard-Retire-Reset Kraus Channel & Exact Equivalence With Projected `T`-Layer State -/

/-- Partial trace over the left factor `E` of a matrix on `E × S`. -/
def partialTraceLeft {E S : Type} [Fintype E] (A : Matrix (E × S) (E × S) ℂ) : Matrix S S ℂ :=
  Matrix.of fun s₁ s₂ => ∑ e : E, A (e, s₁) (e, s₂)

/-- Partial trace over the right factor `E` of a matrix on `S × E`. -/
def partialTraceRight {S E : Type} [Fintype E] (A : Matrix (S × E) (S × E) ℂ) : Matrix S S ℂ :=
  Matrix.of fun s₁ s₂ => ∑ e : E, A (s₁, e) (s₂, e)

/-- Re-associate `(X × A) × B ≃ X × (A × B)`. -/
def assocEquiv (X A B : Type) : (X × A) × B ≃ X × (A × B) :=
  Equiv.prodAssoc X A B

/-- Partial trace over the retiring bank slot (`BankBits M P`, left slot of the 2-bank pair)
    of a matrix on `((data × ref) × (BankBits M P × BankBits M P))`. -/
def partialTraceRetiringMat {X B_ret B_act : Type} [Fintype B_ret]
    (A : Matrix (X × (B_ret × B_act)) (X × (B_ret × B_act)) ℂ) :
    Matrix (X × B_act) (X × B_act) ℂ :=
  Matrix.of fun p q => ∑ r : B_ret, A (p.1, (r, p.2)) (q.1, (r, q.2))

lemma partialTraceRetiringMat_posSemidef {X B_ret B_act : Type}
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    {A : Matrix (X × (B_ret × B_act)) (X × (B_ret × B_act)) ℂ} (hA : A.PosSemidef) :
    (partialTraceRetiringMat A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
    simp only [Matrix.conjTranspose_apply, partialTraceRetiringMat, Matrix.of_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hH := congrFun₂ hA.1 (x₁, (r, a₁)) (x₂, (r, a₂))
    simpa [Matrix.conjTranspose_apply] using hH
  · have hsum : star v ⬝ᵥ partialTraceRetiringMat A *ᵥ v =
        ∑ r : B_ret,
          let vr : X × (B_ret × B_act) → ℂ := fun p => if p.2.1 = r then v (p.1, p.2.2) else 0
          star vr ⬝ᵥ A *ᵥ vr := by
      simp only [dotProduct, Matrix.mulVec, partialTraceRetiringMat, Matrix.of_apply, Pi.star_apply]
      have hR : ∀ r : B_ret,
          (∑ p : X × (B_ret × B_act),
            star (if p.2.1 = r then v (p.1, p.2.2) else 0) *
              ∑ q : X × (B_ret × B_act), A p q * (if q.2.1 = r then v (q.1, q.2.2) else 0)) =
          ∑ p : X × B_act, star (v p) * ∑ q : X × B_act, A (p.1, (r, p.2)) (q.1, (r, q.2)) * v q := by
        intro r
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : X,
            (∑ ba : B_ret × B_act,
              star (if ba.1 = r then v (x, ba.2) else 0) *
                ∑ q : X × (B_ret × B_act), A (x, ba) q * (if q.2.1 = r then v (q.1, q.2.2) else 0)) =
            ∑ a : B_act, star (v (x, a)) *
              ∑ q : X × B_act, A (x, (r, a)) (q.1, (r, q.2)) * v q := fun x => by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [↓reduceIte]; congr 1
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
            · refine Finset.sum_congr rfl fun b _ => by simp
            · intro r' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
            · simp
          · intro r' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · simp
        simp_rw [h1]; rw [Fintype.sum_prod_type]
      simp_rw [hR]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
    rw [hsum]
    exact Finset.sum_nonneg fun r _ => hA.2 _

lemma partialTraceRetiringMat_trace {X B_ret B_act : Type}
    [Fintype X] [Fintype B_ret] [Fintype B_act]
    (A : Matrix (X × (B_ret × B_act)) (X × (B_ret × B_act)) ℂ) :
    (partialTraceRetiringMat A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRetiringMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Partial trace of an `MState` over the retiring bank slot (`B_ret`). -/
def partialTraceRetiring {X B_ret B_act : Type}
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (ρ : MState (X × (B_ret × B_act))) : MState (X × B_act) where
  M := ⟨partialTraceRetiringMat ρ.m, (partialTraceRetiringMat_posSemidef (HermitianMat.zero_le_iff.mp ρ.nonneg)).1⟩
  nonneg := HermitianMat.zero_le_iff.mpr (partialTraceRetiringMat_posSemidef (HermitianMat.zero_le_iff.mp ρ.nonneg))
  tr := by
    change RCLike.re (partialTraceRetiringMat ρ.m).trace = 1
    rw [partialTraceRetiringMat_trace]; exact ρ.tr

/-- Append a fresh ancilla ket `ψ : Ket B_act` to `ρ : MState (X × B_ret)` yielding
    `MState (X × (B_ret × B_act))` (putting existing `B_ret` in retiring slot and fresh `ψ`
    in active slot). -/
def appendActiveBank {X B_ret B_act : Type}
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (ρ : MState (X × B_ret)) (ψ : Ket B_act) : MState (X × (B_ret × B_act)) :=
  let M0 : HermitianMat (X × (B_ret × B_act)) ℂ :=
    ⟨Matrix.of fun p q => ρ.m (p.1, p.2.1) (q.1, q.2.1) * (ψ.vec p.2.2 * star (ψ.vec q.2.2)), by
      show (Matrix.of fun p q : X × (B_ret × B_act) =>
          ρ.m (p.1, p.2.1) (q.1, q.2.1) * (ψ.vec p.2.2 * star (ψ.vec q.2.2)))ᴴ = _
      ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star]
      have hH : star (ρ.m (x₂, r₂) (x₁, r₁)) = ρ.m (x₁, r₁) (x₂, r₂) :=
        congrFun₂ ρ.M.H.eq (x₁, r₁) (x₂, r₂)
      rw [hH]; ring⟩
  { M := M0
    nonneg := by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨M0.H, fun v => ?_⟩
      let w : X × B_ret → ℂ := fun pr => ∑ a : B_act, star (ψ.vec a) * v (pr.1, (pr.2, a))
      have heq : star v ⬝ᵥ M0.mat *ᵥ v = star w ⬝ᵥ ρ.m *ᵥ w := by
        change star v ⬝ᵥ (Matrix.of fun p q : X × (B_ret × B_act) =>
            ρ.m (p.1, p.2.1) (q.1, q.2.1) * (ψ.vec p.2.2 * star (ψ.vec q.2.2))) *ᵥ v = _
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, w]
        have hL : ∀ p : X × (B_ret × B_act),
            star (v p) * ∑ q : X × (B_ret × B_act),
              ρ.m (p.1, p.2.1) (q.1, q.2.1) * (ψ.vec p.2.2 * star (ψ.vec q.2.2)) * v q =
            (star (v p) * ψ.vec p.2.2) * ∑ qr : X × B_ret,
              ρ.m (p.1, p.2.1) qr * ∑ b : B_act, star (ψ.vec b) * v (qr.1, (qr.2, b)) := fun p => by
          rw [Fintype.sum_prod_type]
          have hinner : ∀ y : X,
              (∑ ba : B_ret × B_act, ρ.m (p.1, p.2.1) (y, ba.1) * (ψ.vec p.2.2 * star (ψ.vec ba.2)) * v (y, ba)) =
              ψ.vec p.2.2 * ∑ r : B_ret, ρ.m (p.1, p.2.1) (y, r) * ∑ b : B_act, star (ψ.vec b) * v (y, (r, b)) := fun y => by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [Finset.sum_congr rfl fun y _ => hinner y, ← Finset.mul_sum, Fintype.sum_prod_type]
          ring
        rw [Finset.sum_congr rfl fun p _ => hL p, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        rw [← Finset.sum_mul]; congr 1
        rw [Complex.star_def, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, ← Complex.star_def, star_star, mul_comm]
      rw [heq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp ρ.nonneg)).2 w
    tr := by
      have htr : M0.mat.trace = ρ.m.trace := by
        change (Matrix.of fun p q : X × (B_ret × B_act) =>
          ρ.m (p.1, p.2.1) (q.1, q.2.1) * (ψ.vec p.2.2 * star (ψ.vec q.2.2))).trace = ρ.m.trace
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        rw [← Finset.mul_sum]
        have hψ1 : ∑ a : B_act, ψ.vec a * star (ψ.vec a) = 1 := by
          have hn := ψ.normalized'
          have hC : ((∑ a : B_act, ‖ψ.vec a‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hn]; simp
          rw [Complex.ofReal_sum] at hC
          rw [← hC]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hψ1, mul_one]
      change RCLike.re M0.mat.trace = 1
      rw [htr]; exact ρ.tr }

/-- Single ideal 2-bank discard-retire-reset quantum step channel on `MState (OneBankSpaceRef B M P d_reg ref)`:
    1. Appends fresh reset active bank `|zeroBankVec M P⟩⟨zeroBankVec M P|`.
    2. Evolves under 2-bank compressed pulse Hamiltonian `twoBankPulseHRef`.
    3. Immediately discards & resets the retiring bank slot via `partialTraceRetiring`. -/
def twoBankStepChannel (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β t : ℝ)
    (ρ : MState (OneBankSpaceRef B M P d_reg ref)) :
    MState (OneBankSpaceRef B M P d_reg ref) :=
  let H := twoBankPulseHRef B (P := P) (N := N) (ref := ref) S hasRetiring β
  partialTraceRetiring (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t)
    (appendActiveBank ρ (zeroBankKet M P)))

/-- Iterate `k` sequential 2-bank discard-retire-reset pulses `(β_0, t_0), ..., (β_{k-1}, t_{k-1})`
    on an arbitrary initial `(data × ref)` state `ρ_DR` (preserving arbitrary entanglement with `ref`). -/
def twoBankRunState (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    ℕ → MState (OneBankSpaceRef B M P d_reg ref)
  | 0 => ρ_DR ⊗ᴹ MState.pure (zeroBankKet M P)
  | k + 1 =>
      twoBankStepChannel B (P := P) (N := N) (ref := ref) S (decide (0 < k)) (β k) (t k)
        (twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k)

/-- Retained-batch pulse Hamiltonian lifted to include an arbitrary external reference `ref`
    on `((Fin B → d_reg) × ref) × KeepCnt T M N` (acting as `I` on `ref`). -/
def keepPulseHRef (B : ℕ) {M T N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ) :
    HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
  ⟨((β : ℂ) • ∑ i : Fin M,
      ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (siteOp (j, i) (counterZ N 4096) +
          if hj : 0 < j.val then siteOp (⟨j.val - 1, by omega⟩, i) (counterY N 4096) else 0)) -
    (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
      ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)), by
    show (_ - _)ᴴ = _ - _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
    simp_rw [Complex.star_def, Complex.conj_ofReal]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        (batchAvgA B S i).H.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_add,
        (siteOp_hermitian _ (counterZ_hermitian N 4096)).eq]
      split_ifs with hj
      · rw [(siteOp_hermitian _ (counterY_hermitian N 4096)).eq]
      · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        (batchAvgD B S i).H.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]⟩

/-- Total occupation of layer `l : Fin T` in `KeepCnt T M N`. -/
def keepLayerTotal {T M N : ℕ} (l : Fin T) (c : KeepCnt T M N) : ℕ :=
  ∑ i : Fin M, (c (l, i)).val

/-- Global projector `Q_all` onto states where EVERY layer `l : Fin T` has total `< P`. -/
def projAllLayersLt (B M T N P : ℕ) (d_reg ref : Type) [DecidableEq d_reg] [DecidableEq ref] :
    Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N) (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
  Matrix.diagonal fun p => if ∀ l : Fin T, keepLayerTotal l p.2 < P then (1 : ℂ) else 0

lemma projAllLayersLt_herm (B M T N P : ℕ) (d_reg ref : Type) [DecidableEq d_reg] [DecidableEq ref] :
    (projAllLayersLt B M T N P d_reg ref).IsHermitian := by
  ext p q
  by_cases h : p = q
  · subst h; simp only [Matrix.conjTranspose_apply, projAllLayersLt, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.conjTranspose_apply, projAllLayersLt, h, Ne.symm h]

lemma projAllLayersLt_mul_self (B M T N P : ℕ) (d_reg ref : Type)
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref] :
    projAllLayersLt B M T N P d_reg ref * projAllLayersLt B M T N P d_reg ref =
      projAllLayersLt B M T N P d_reg ref := by
  ext p q
  simp only [projAllLayersLt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; split_ifs <;> simp
  · simp [h]

/-- Projected `T`-layer pulse Hamiltonian `Q_all * keepPulseHRef j β * Q_all`. -/
def keepPulseHRefProj (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ) :
    HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
  let Q := projAllLayersLt B M T N P d_reg ref
  let H := keepPulseHRef B (N := N) (ref := ref) S j β
  ⟨Q * H.mat * Q, by
    show (Q * H.mat * Q)ᴴ = Q * H.mat * Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (projAllLayersLt_herm B M T N P d_reg ref).eq,
      H.H.eq, Matrix.mul_assoc]⟩

/-- Sequential projected `T`-layer evolution of `ρ_DR ⊗ |0⟩⟨0|_{KeepCnt}` through pulses `0..k-1`. -/
def projectedTLayerState (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    (k : ℕ) → k ≤ T → MState (((Fin B → d_reg) × ref) × KeepCnt T M N)
  | 0, _ => ρ_DR ⊗ᴹ MState.pure (keepCounterKet0 T M N)
  | k + 1, hk =>
      let H := keepPulseHRefProj B (P := P) (N := N) (ref := ref) S ⟨k, hk⟩ (β k)
      mstateConj (unitaryEvol H (t k)) (unitaryEvol_unitary H (t k))
        (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k (Nat.le_of_succ_le hk))

/-- Partial trace of a `T`-layer matrix over all layers `l ≠ j`, leaving `(data × ref) × layer_j`. -/
def partialTraceOtherLayersMat {M T N : ℕ} {d_X : Type} [DecidableEq d_X]
    (j : Fin T) (A : Matrix (d_X × KeepCnt T M N) (d_X × KeepCnt T M N) ℂ) :
    Matrix (d_X × (Fin M → Fin (N + 1))) (d_X × (Fin M → Fin (N + 1))) ℂ :=
  Matrix.of fun p q =>
    ∑ c_other : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)),
      let mk : (Fin M → Fin (N + 1)) → KeepCnt T M N := fun m li =>
        if h : li.1 = j then m li.2 else c_other ⟨li.1, h⟩ li.2
      A (p.1, mk p.2) (q.1, mk q.2)

/-- Lift `embedBank M P N` to `(d_X × (Fin M → Fin (N + 1))) → (d_X × BankBits M P)`. -/
def liftEmbedBank {d_X : Type} [DecidableEq d_X] (M P N : ℕ) :
    Matrix (d_X × BankBits M P) (d_X × (Fin M → Fin (N + 1))) ℂ :=
  (1 : Matrix d_X d_X ℂ) ⊗ₖ embedBank M P N

private lemma norm_entry_le_l2_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (x y : d) : ‖M x y‖ ≤ ‖M‖ := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let ey : EuclideanSpace ℂ d := WithLp.toLp 2 (fun z => if z = y then (1 : ℂ) else 0)
  have hey : ‖ey‖ = 1 := by
    have hsq : ‖ey‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single y]
      · simp [ey]
      · intro z _ hz; simp [ey, hz]
      · simp
    nlinarith [norm_nonneg ey]
  have h1 : ‖M x y‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ey‖ := by
    have hval : (Matrix.toEuclideanCLM (𝕜 := ℂ) M ey).ofLp x = M x y := by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ey]
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    rw [← hval]
    exact PiLp.norm_apply_le _ x
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ey‖ ≤ ‖M‖ * ‖ey‖ :=
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ey
  rw [hey, mul_one] at h2
  exact h1.trans h2

/-- ODE intertwining lemma: if `E * H_src = H_dst * E` (`H_src, H_dst` Hermitian), then
    `E * unitaryEvol H_src t = unitaryEvol H_dst t * E` for all `t : ℝ`. -/
lemma unitaryEvol_intertwine {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (H₁ : HermitianMat d₁ ℂ) (H₂ : HermitianMat d₂ ℂ) (E : Matrix d₂ d₁ ℂ)
    (hE : E * H₁.mat = H₂.mat * E) (t : ℝ) :
    E * unitaryEvol H₁ t = unitaryEvol H₂ t * E := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₁)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d₁)
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₂)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d₂)
  -- Check derivative of `F(s) = U₂(-s) * E * U₁(s)` entrywise is `0`!
  let F : ℝ → Matrix d₂ d₁ ℂ := fun s => (unitaryEvol H₂ s)ᴴ * E * unitaryEvol H₁ s
  have hF0 : F 0 = E := by simp [F, unitaryEvol_zero]
  have hFd : ∀ (a : d₂) (b : d₁) (s : ℝ), HasDerivAt (fun r => F r a b) 0 s := by
    intro a b s
    have hd1 : ∀ (x y : d₁), HasDerivAt (fun r => unitaryEvol H₁ r x y)
        (((-Complex.I) • H₁.mat * unitaryEvol H₁ s) x y) s := fun x y => by
      have h := hasDerivAt_unitaryEvol H₁ s
      let L : Matrix d₁ d₁ ℂ →L[ℝ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M x y
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 (fun M => by rw [one_mul]; exact norm_entry_le_l2_opNorm M x y)
      exact L.hasFDerivAt.comp_hasDerivAt s h
    have hd2 : ∀ (x y : d₂), HasDerivAt (fun r => (unitaryEvol H₂ r)ᴴ x y)
        (((unitaryEvol H₂ s)ᴴ * (Complex.I • H₂.mat)) x y) s := fun x y => by
      have h := hasDerivAt_unitaryEvol_conjTranspose H₂ s
      let L : Matrix d₂ d₂ ℂ →L[ℝ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M x y
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 (fun M => by rw [one_mul]; exact norm_entry_le_l2_opNorm M x y)
      exact L.hasFDerivAt.comp_hasDerivAt s h
    have hF_eq : (fun r => F r a b) = fun r =>
        ∑ k : d₂, ∑ l : d₁, (unitaryEvol H₂ r)ᴴ a k * (E k l * unitaryEvol H₁ r l b) := by
      funext r
      simp only [F, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hF_eq]
    have hsum_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset d₂)) fun k _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset d₁)) fun l _ =>
        (hd2 a k).mul ((hd1 l b).const_mul (E k l))
    refine hsum_d.congr_deriv ?_
    have h1 : ∑ k : d₂, ∑ l : d₁,
        (((unitaryEvol H₂ s)ᴴ * (Complex.I • H₂.mat)) a k * (E k l * unitaryEvol H₁ s l b) +
         (unitaryEvol H₂ s)ᴴ a k * (E k l * (((-Complex.I) • H₁.mat) * unitaryEvol H₁ s) l b)) =
        (((unitaryEvol H₂ s)ᴴ * (Complex.I • (H₂.mat * E - E * H₁.mat)) * unitaryEvol H₁ s) a b) := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib]
      have hA : ∑ k : d₂, ∑ l : d₁,
          (∑ u : d₂, (unitaryEvol H₂ s)ᴴ a u * (Complex.I * H₂.mat u k)) * (E k l * unitaryEvol H₁ s l b) =
          ∑ u : d₂, ∑ l : d₁, (unitaryEvol H₂ s)ᴴ a u *
            (Complex.I * (∑ k : d₂, H₂.mat u k * E k l)) * unitaryEvol H₁ s l b := by
        calc ∑ k : d₂, ∑ l : d₁,
              (∑ u : d₂, (unitaryEvol H₂ s)ᴴ a u * (Complex.I * H₂.mat u k)) * (E k l * unitaryEvol H₁ s l b)
            = ∑ k : d₂, ∑ l : d₁, ∑ u : d₂,
                (unitaryEvol H₂ s)ᴴ a u * (Complex.I * (H₂.mat u k * E k l)) * unitaryEvol H₁ s l b := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = ∑ u : d₂, ∑ l : d₁, ∑ k : d₂,
                (unitaryEvol H₂ s)ᴴ a u * (Complex.I * (H₂.mat u k * E k l)) * unitaryEvol H₁ s l b := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have hB : ∑ k : d₂, ∑ l : d₁,
          (unitaryEvol H₂ s)ᴴ a k * (E k l * ∑ v : d₁, (-Complex.I * H₁.mat l v) * unitaryEvol H₁ s v b) =
          ∑ k : d₂, ∑ v : d₁, (unitaryEvol H₂ s)ᴴ a k *
            (-(Complex.I * (∑ l : d₁, E k l * H₁.mat l v))) * unitaryEvol H₁ s v b := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc ∑ l : d₁, (unitaryEvol H₂ s)ᴴ a k * (E k l * ∑ v : d₁, (-Complex.I * H₁.mat l v) * unitaryEvol H₁ s v b)
            = ∑ l : d₁, ∑ v : d₁, (unitaryEvol H₂ s)ᴴ a k * (-Complex.I * (E k l * H₁.mat l v)) * unitaryEvol H₁ s v b := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ v : d₁, ∑ l : d₁, (unitaryEvol H₂ s)ᴴ a k * (-Complex.I * (E k l * H₁.mat l v)) * unitaryEvol H₁ s v b :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
      rw [hA, hB, ← Finset.sum_add_distrib]
      have hR_rew :
          (∑ j : d₁, (∑ j_1 : d₂, (unitaryEvol H₂ s)ᴴ a j_1 *
              (Complex.I * (∑ j_2 : d₂, H₂.mat j_1 j_2 * E j_2 j - ∑ j_2 : d₁, E j_1 j_2 * H₁.mat j_2 j))) *
            unitaryEvol H₁ s j b) =
          ∑ u : d₂, ∑ v : d₁, (unitaryEvol H₂ s)ᴴ a u *
            (Complex.I * (∑ k : d₂, H₂.mat u k * E k v - ∑ l : d₁, E u l * H₁.mat l v)) *
            unitaryEvol H₁ s v b := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hR_rew]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, hE, sub_self, smul_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  have hFt : F t = E := by
    ext a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hFd a b s) (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero, hF0] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hU2 : unitaryEvol H₂ t * (unitaryEvol H₂ t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H₂ t)
  calc E * unitaryEvol H₁ t
      = (unitaryEvol H₂ t * (unitaryEvol H₂ t)ᴴ) * E * unitaryEvol H₁ t := by rw [hU2, Matrix.one_mul]
    _ = unitaryEvol H₂ t * F t := by dsimp only [F]; simp only [Matrix.mul_assoc]
    _ = unitaryEvol H₂ t * E := by rw [hFt]

/-- Two-layer local projected Hamiltonian on `((Fin B → d_reg) × ref) × ((Fin M → Fin (N+1)) × (Fin M → Fin (N+1)))`. -/
private def twoLayerLocalProjH (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    HermitianMat (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
  let Q1 := projLt (singleBankTotal (M := M) (N := N)) P
  let Q2 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) _ ℂ :=
    (1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ (Q1 ⊗ₖ Q1)
  let H0 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) _ ℂ :=
    ((β : ℂ) • ∑ i : Fin M,
      ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (((1 : Matrix (Fin M → Fin (N + 1)) _ ℂ) ⊗ₖ siteOp i (counterZ N 4096)) +
         if hasRetiring then siteOp i (counterY N 4096) ⊗ₖ (1 : Matrix (Fin M → Fin (N + 1)) _ ℂ)
         else 0)) -
    (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
      ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
        (1 : Matrix ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))) _ ℂ))
  ⟨Q2 * H0 * Q2, by
    have hQ2 : Q2ᴴ = Q2 := by
      dsimp only [Q2]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (projLt_hermitian _ _).eq]
    have hH0 : H0ᴴ = H0 := by
      dsimp only [H0]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
      simp_rw [Complex.star_def, Complex.conj_ofReal]
      congr 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, (batchAvgA B S i).H.eq,
          Matrix.conjTranspose_one, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, (siteOp_hermitian i (counterZ_hermitian N 4096)).eq]
        cases hasRetiring
        · simp
        · simp [Matrix.conjTranspose_kronecker, (siteOp_hermitian i (counterY_hermitian N 4096)).eq]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, (batchAvgD B S i).H.eq,
          Matrix.conjTranspose_one, Matrix.conjTranspose_one]
    show (Q2 * H0 * Q2)ᴴ = Q2 * H0 * Q2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ2, hH0, Matrix.mul_assoc]⟩

private lemma rect_mul_kronecker_mul {l₁ m₁ n₁ l₂ m₂ n₂ : Type}
    [Fintype m₁] [Fintype m₂]
    (A : Matrix l₁ m₁ ℂ) (B : Matrix m₁ n₁ ℂ)
    (C : Matrix l₂ m₂ ℂ) (D : Matrix m₂ n₂ ℂ) :
    (A ⊗ₖ C) * (B ⊗ₖ D) = (A * B) ⊗ₖ (C * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => by ring

private lemma twoLayerLocalProjH_mat_eq (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β : ℝ) :
    (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S hasRetiring β).mat =
      ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
        (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P)) *
      (((β : ℂ) • ∑ i : Fin M,
          ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (((1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) ⊗ₖ siteOp i (counterZ N 4096)) +
             if hasRetiring then siteOp i (counterY N 4096) ⊗ₖ (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
             else 0)) -
        (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
          ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (1 : Matrix ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))
                        ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))) ℂ))) *
      ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
        (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P)) := rfl

private lemma keepPulseHRefProj_mat_eq (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (j : Fin T) (β : ℝ) :
    (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β).mat =
      projAllLayersLt B M T N P d_reg ref *
      (((β : ℂ) • ∑ i : Fin M,
          ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (siteOp (j, i) (counterZ N 4096) +
              if hj : 0 < j.val then siteOp (⟨j.val - 1, by omega⟩, i) (counterY N 4096) else 0)) -
        (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
          ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))) *
      projAllLayersLt B M T N P d_reg ref := rfl

private lemma twoBank_intertwine_local (B : ℕ) {M P N : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β t : ℝ) :
    let E2 : Matrix (TwoBankSpaceRef B M P d_reg ref)
        (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      (1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)
    E2 * unitaryEvol (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S hasRetiring β) t =
      unitaryEvol (twoBankPulseHRef B (P := P) (N := N) (ref := ref) S hasRetiring β) t * E2 := by
  intro E2
  refine unitaryEvol_intertwine _ _ E2 ?_ t
  have hEQ : embedBank M P N * projLt (singleBankTotal (M := M) (N := N)) P = embedBank M P N := by
    ext b c
    simp only [Matrix.mul_diagonal, embedBank, Matrix.of_apply, projLt]
    by_cases h : singleBankTotal c < P <;> simp [h]
  have hEQ_id : embedBank M P N * (projLt (singleBankTotal (M := M) (N := N)) P *
      (1 : Matrix (Fin M → Fin (N + 1)) _ ℂ) * projLt (singleBankTotal (M := M) (N := N)) P) =
      (1 : Matrix (BankBits M P) (BankBits M P) ℂ) * embedBank M P N := by
    rw [Matrix.mul_one, projLt_mul_self, hEQ]
    ext b c
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  have hQ_kr : ∀ (A B' : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ),
      (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P) *
        (A ⊗ₖ B') *
        (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P) =
      (projLt (singleBankTotal (M := M) (N := N)) P * A * projLt (singleBankTotal (M := M) (N := N)) P) ⊗ₖ
        (projLt (singleBankTotal (M := M) (N := N)) P * B' * projLt (singleBankTotal (M := M) (N := N)) P) := by
    intro A B'
    rw [rect_mul_kronecker_mul, rect_mul_kronecker_mul]
  have hE_mul : ∀ (A B' : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
      (C D : Matrix (BankBits M P) (BankBits M P) ℂ),
      C * embedBank M P N = embedBank M P N * (projLt (singleBankTotal (M := M) (N := N)) P * A *
        projLt (singleBankTotal (M := M) (N := N)) P) →
      D * embedBank M P N = embedBank M P N * (projLt (singleBankTotal (M := M) (N := N)) P * B' *
        projLt (singleBankTotal (M := M) (N := N)) P) →
      (embedBank M P N ⊗ₖ embedBank M P N) *
        ((projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P) *
          (A ⊗ₖ B') *
          (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P)) =
      (C ⊗ₖ D) * (embedBank M P N ⊗ₖ embedBank M P N) := by
    intro A B' C D hC hD
    rw [hQ_kr, rect_mul_kronecker_mul, rect_mul_kronecker_mul, hC, hD]
  have h1_kr : (1 : Matrix ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))
        ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))) ℂ) =
      (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) ⊗ₖ
        (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
  have h1_kr' : (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ) =
      (1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
  have hR_mat : (twoBankPulseHRef B (P := P) (N := N) (ref := ref) S hasRetiring β).mat =
      ((β : ℂ) • ∑ i : Fin M,
          ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (((1 : Matrix (BankBits M P) (BankBits M P) ℂ) ⊗ₖ compZ M P N 4096 i) +
             if hasRetiring then compY M P N 4096 i ⊗ₖ (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
             else 0)) -
      (((β ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
          ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
            (1 : Matrix (BankBits M P × BankBits M P) (BankBits M P × BankBits M P) ℂ)) := rfl
  have hStep : ∀ (X0 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ)
      (A B' : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
      (C D : Matrix (BankBits M P) (BankBits M P) ℂ),
      C * embedBank M P N = embedBank M P N * (projLt (singleBankTotal (M := M) (N := N)) P * A *
        projLt (singleBankTotal (M := M) (N := N)) P) →
      D * embedBank M P N = embedBank M P N * (projLt (singleBankTotal (M := M) (N := N)) P * B' *
        projLt (singleBankTotal (M := M) (N := N)) P) →
      ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)) *
        (((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
            (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P)) *
          (X0 ⊗ₖ (A ⊗ₖ B')) *
          ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
            (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ projLt (singleBankTotal (M := M) (N := N)) P))) =
      (X0 ⊗ₖ (C ⊗ₖ D)) *
        ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)) := by
    intro X0 A B' C D hC hD
    rw [rect_mul_kronecker_mul (1 : Matrix _ _ ℂ) X0, Matrix.one_mul,
      rect_mul_kronecker_mul X0 (1 : Matrix _ _ ℂ), Matrix.mul_one,
      rect_mul_kronecker_mul (1 : Matrix _ _ ℂ) X0, Matrix.one_mul,
      rect_mul_kronecker_mul X0 (1 : Matrix _ _ ℂ), Matrix.mul_one]
    congr 1; exact hE_mul A B' C D hC hD
  rw [twoLayerLocalProjH_mat_eq, hR_mat]
  dsimp only [E2]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.kronecker_add, Matrix.kronecker_add]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · exact hStep ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ))
        (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
        (siteOp i (counterZ N 4096))
        (1 : Matrix (BankBits M P) (BankBits M P) ℂ) (compZ M P N 4096 i)
        hEQ_id.symm (compZ_intertwine M P N 4096 i)
    · cases hasRetiring
      · simp
      · simp only [↓reduceIte]
        exact hStep ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ))
          (siteOp i (counterY N 4096))
          (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
          (compY M P N 4096 i) (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
          (compY_intertwine M P N 4096 i) hEQ_id.symm
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1_kr, h1_kr']
    exact hStep ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ))
      (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
      (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
      (1 : Matrix (BankBits M P) (BankBits M P) ℂ)
      (1 : Matrix (BankBits M P) (BankBits M P) ℂ) hEQ_id.symm hEQ_id.symm

/-- Reindex equivalence splitting `KeepCnt T M N` into `(layer_ret, layer_act, other_layers)`
    for `j > 0`, or `(layer_0, other_layers)` for `j = 0`. -/
private def splitTwoLayersEquiv {T M N : ℕ} (j₁ j₂ : Fin T) (hne : j₁ ≠ j₂) :
    KeepCnt T M N ≃
      ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))) ×
        ({l : Fin T // l ≠ j₁ ∧ l ≠ j₂} → (Fin M → Fin (N + 1))) where
  toFun c :=
    ((fun i => c (j₁, i), fun i => c (j₂, i)), fun l i => c (l.1, i))
  invFun p li :=
    if h1 : li.1 = j₁ then p.1.1 li.2
    else if h2 : li.1 = j₂ then p.1.2 li.2
    else p.2 ⟨li.1, h1, h2⟩ li.2
  left_inv c := by
    funext ⟨l, i⟩
    by_cases h1 : l = j₁
    · subst h1; simp
    · by_cases h2 : l = j₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    rcases p with ⟨⟨c1, c2⟩, crest⟩
    ext1
    · ext1
      · funext i; simp
      · funext i; simp [hne.symm]
    · funext ⟨l, h1, h2⟩ i; simp [h1, h2]

private def splitOneLayerEquiv {T M N : ℕ} (j : Fin T) :
    KeepCnt T M N ≃ (Fin M → Fin (N + 1)) × ({l : Fin T // l ≠ j} → (Fin M → Fin (N + 1))) where
  toFun c := (fun i => c (j, i), fun l i => c (l.1, i))
  invFun p li := if h : li.1 = j then p.1 li.2 else p.2 ⟨li.1, h⟩ li.2
  left_inv c := by
    funext ⟨l, i⟩
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨c1, crest⟩
    ext1
    · funext i; simp
    · funext ⟨l, h⟩ i; simp [h]

private lemma kron_pure_m {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ : MState d₁) (ψ : Ket d₂) (p q : d₁ × d₂) :
    (ρ ⊗ᴹ MState.pure ψ).m p q = ρ.m p.1 q.1 * (ψ.vec p.2 * star (ψ.vec q.2)) := rfl

private lemma ite_of_true {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
  · exact absurd h hp

private lemma ite_of_false {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  by_cases hp : p
  · exact absurd hp h
  · simp only [hp, ↓reduceIte]

private lemma keepCounterKet0_vec_eq_iff {T M N : ℕ} (c : KeepCnt T M N) :
    (keepCounterKet0 T M N).vec c = if c = fun _ => 0 then (1 : ℂ) else 0 := by
  change (if ∀ p : Fin T × Fin M, (c p).val = 0 then (1 : ℂ) else 0) = _
  by_cases h1 : ∀ p : Fin T × Fin M, (c p).val = 0 <;> by_cases h2 : c = fun _ => 0
  · rw [ite_of_true h1, ite_of_true h2]
  · exact absurd (funext fun p => Fin.ext (h1 p)) h2
  · exfalso; exact h1 fun p => by rw [h2]; rfl
  · rw [ite_of_false h1, ite_of_false h2]

private lemma povm_measure_eq_trace_re {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (Λ : POVM Y d) (ρ : MState d) (y : Y) :
    (Λ.measure ρ y : ℝ) = RCLike.re (ρ.m * (Λ.mats y).mat).trace := by
  have h1 : (Λ.measure ρ y : ℝ) = RCLike.re ((Λ.mats y).mat * ρ.m).trace := rfl
  rw [h1, Matrix.trace_mul_comm]

/-- Exact invariant of `projectedTLayerState` at step `k ≤ T`:
    (1) Supported strictly on `Q_all` (`∀ l, keepLayerTotal l c < P`),
    (2) Every future layer `l ≥ k` is STILL untouched in the exact vacuum `|0⟩`! -/
lemma projectedTLayerState_support (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk : k ≤ T) (p q : ((Fin B → d_reg) × ref) × KeepCnt T M N),
      ((∃ l : Fin T, P ≤ keepLayerTotal l p.2) ∨ (∃ l : Fin T, k ≤ l.val ∧ ∃ i : Fin M, p.2 (l, i) ≠ 0) ∨
       (∃ l : Fin T, P ≤ keepLayerTotal l q.2) ∨ (∃ l : Fin T, k ≤ l.val ∧ ∃ i : Fin M, q.2 (l, i) ≠ 0)) →
      (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hk).m p q = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ p q hcond
      rw [projectedTLayerState, kron_pure_m, keepCounterKet0_vec_eq_iff, keepCounterKet0_vec_eq_iff]
      have hzero : ∀ c : KeepCnt T M N,
          ((∃ l : Fin T, P ≤ keepLayerTotal l c) ∨ (∃ l : Fin T, 0 ≤ l.val ∧ ∃ i : Fin M, c (l, i) ≠ 0)) →
          (if c = fun _ => 0 then (1 : ℂ) else 0) = 0 := by
        intro c hc
        by_cases h0 : c = fun _ => 0
        · exfalso; subst h0
          rcases hc with ⟨l, hl⟩ | ⟨l, _, i, hi⟩
          · simp [keepLayerTotal] at hl; omega
          · exact hi rfl
        · simp [h0]
      rcases hcond with h1 | h2 | h3 | h4
      · rw [hzero p.2 (Or.inl h1)]; simp
      · rw [hzero p.2 (Or.inr h2)]; simp
      · rw [hzero q.2 (Or.inl h3)]; simp
      · rw [hzero q.2 (Or.inr h4)]; simp
  | succ k ih =>
      intro hk p q hcond
      set H := keepPulseHRefProj B (P := P) (N := N) (ref := ref) S ⟨k, hk⟩ (β k)
      set U := unitaryEvol H (t k)
      set ρ_prev := projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k (Nat.le_of_succ_le hk)
      -- Diagonal projector `R_good` onto `{c | (∀ l, total l < P) ∧ (∀ l ≥ k + 1, ∀ i, c (l, i) = 0)}`
      let good : KeepCnt T M N → Prop := fun c =>
        (∀ l : Fin T, keepLayerTotal l c < P) ∧ (∀ l : Fin T, k + 1 ≤ l.val → ∀ i : Fin M, c (l, i) = 0)
      let R : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N) _ ℂ :=
        Matrix.diagonal fun r => if good r.2 then (1 : ℂ) else 0
      -- `R` commutes with `H.mat` because `H` is projected by `Q_all` and diagonal on all layers `l ≥ k + 1`!
      have hH_mat : H.mat = projAllLayersLt B M T N P d_reg ref *
          (keepPulseHRef B (N := N) (ref := ref) S ⟨k, hk⟩ (β k)).mat *
          projAllLayersLt B M T N P d_reg ref := rfl
      have hK_mat : (keepPulseHRef B (N := N) (ref := ref) S ⟨k, hk⟩ (β k)).mat =
          ((β k : ℂ) • ∑ i : Fin M,
            ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
              (siteOp (⟨k, hk⟩, i) (counterZ N 4096) +
                if hj : 0 < k then siteOp (⟨k - 1, by omega⟩, i) (counterY N 4096) else 0)) -
          (((β k ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
            ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) := rfl
      have hRH : R * H.mat = H.mat * R := by
        ext r₁ r₂
        simp only [R, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hg1 : good r₁.2 <;> by_cases hg2 : good r₂.2
        · simp [hg1, hg2]
        · simp only [hg1, hg2, ↓reduceIte, one_mul, mul_zero]
          -- Show `H.mat r₁ r₂ = 0` when `good r₁.2` and `¬ good r₂.2`
          rw [hH_mat]
          by_cases hQ2 : ∀ l : Fin T, keepLayerTotal l r₂.2 < P
          · have hex : ∃ (l : Fin T) (i : Fin M), k + 1 ≤ l.val ∧ r₁.2 (l, i) ≠ r₂.2 (l, i) := by
              have hnot : ¬ ∀ l : Fin T, k + 1 ≤ l.val → ∀ i : Fin M, r₂.2 (l, i) = 0 :=
                fun h => hg2 ⟨hQ2, h⟩
              push Not at hnot
              rcases hnot with ⟨l, hl, i, hi⟩
              exact ⟨l, i, hl, by rw [hg1.2 l hl i]; exact Ne.symm hi⟩
            rcases hex with ⟨l, i_bad, hl, hne_li⟩
            rw [hK_mat]
            have hQ1_true : (∀ l : Fin T, keepLayerTotal l r₁.2 < P) ↔ True := iff_true_intro hg1.1
            have hQ2_true : (∀ l : Fin T, keepLayerTotal l r₂.2 < P) ↔ True := iff_true_intro hQ2
            simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul, hQ1_true, hQ2_true,
              ↓reduceIte, mul_one, one_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
              Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply]
            have hne_c : r₁.2 ≠ r₂.2 := fun h => hne_li (congrFun h (l, i_bad))
            have h1 : ∀ i : Fin M,
                (siteOp (((⟨k, hk⟩ : Fin T), i)) (counterZ N 4096) +
                  if hj : 0 < k then siteOp (((⟨k - 1, by omega⟩ : Fin T), i)) (counterY N 4096) else 0) r₁.2 r₂.2 = 0 := by
              intro i
              simp only [Matrix.add_apply, siteOp_apply]
              have hne1 : (l, i_bad) ≠ ((⟨k, hk⟩ : Fin T), i) := by
                intro h; have := congrArg (fun x : Fin T × Fin M => x.1.val) h; dsimp at this; omega
              have hn1 : ¬ ∀ q : Fin T × Fin M, q ≠ ((⟨k, hk⟩ : Fin T), i) → r₁.2 q = r₂.2 q :=
                fun h => hne_li (h (l, i_bad) hne1)
              simp only [hn1, ↓reduceIte, zero_add]
              split_ifs with hj
              · simp only [siteOp_apply]
                have hne2 : (l, i_bad) ≠ ((⟨k - 1, by omega⟩ : Fin T), i) := by
                  intro h; have := congrArg (fun x : Fin T × Fin M => x.1.val) h; dsimp at this; omega
                have hn2 : ¬ ∀ q : Fin T × Fin M, q ≠ ((⟨k - 1, by omega⟩ : Fin T), i) → r₁.2 q = r₂.2 q :=
                  fun h => hne_li (h (l, i_bad) hne2)
                simp only [hn2, ↓reduceIte]
              · rfl
            have hsum0 : (∑ i : Fin M, (batchAvgA B S i).mat r₁.1.1 r₂.1.1 *
                (if r₁.1.2 = r₂.1.2 then (1 : ℂ) else 0) *
                (siteOp (((⟨k, hk⟩ : Fin T), i)) (counterZ N 4096) r₁.2 r₂.2 +
                  (if hj : 0 < k then siteOp (((⟨k - 1, by omega⟩ : Fin T), i)) (counterY N 4096) else 0) r₁.2 r₂.2)) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hi0 := h1 i
                rw [Matrix.add_apply] at hi0
                rw [hi0, mul_zero]
            simp only [hsum0, smul_zero, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]
          · simp [projAllLayersLt, Matrix.mul_diagonal, hQ2]
        · simp only [hg1, hg2, ↓reduceIte, zero_mul, mul_one]
          rw [hH_mat]
          by_cases hQ1 : ∀ l : Fin T, keepLayerTotal l r₁.2 < P
          · have hex : ∃ (l : Fin T) (i : Fin M), k + 1 ≤ l.val ∧ r₁.2 (l, i) ≠ r₂.2 (l, i) := by
              have hnot : ¬ ∀ l : Fin T, k + 1 ≤ l.val → ∀ i : Fin M, r₁.2 (l, i) = 0 :=
                fun h => hg1 ⟨hQ1, h⟩
              push Not at hnot
              rcases hnot with ⟨l, hl, i, hi⟩
              exact ⟨l, i, hl, by rw [hg2.2 l hl i]; exact hi⟩
            rcases hex with ⟨l, i_bad, hl, hne_li⟩
            rw [hK_mat]
            have hQ1_true : (∀ l : Fin T, keepLayerTotal l r₁.2 < P) ↔ True := iff_true_intro hQ1
            have hQ2_true : (∀ l : Fin T, keepLayerTotal l r₂.2 < P) ↔ True := iff_true_intro hg2.1
            simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul, hQ1_true, hQ2_true,
              ↓reduceIte, mul_one, one_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
              Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply]
            have hne_c : r₁.2 ≠ r₂.2 := fun h => hne_li (congrFun h (l, i_bad))
            have h1 : ∀ i : Fin M,
                (siteOp (((⟨k, hk⟩ : Fin T), i)) (counterZ N 4096) +
                  if hj : 0 < k then siteOp (((⟨k - 1, by omega⟩ : Fin T), i)) (counterY N 4096) else 0) r₁.2 r₂.2 = 0 := by
              intro i
              simp only [Matrix.add_apply, siteOp_apply]
              have hne1 : (l, i_bad) ≠ ((⟨k, hk⟩ : Fin T), i) := by
                intro h; have := congrArg (fun x : Fin T × Fin M => x.1.val) h; dsimp at this; omega
              have hn1 : ¬ ∀ q : Fin T × Fin M, q ≠ ((⟨k, hk⟩ : Fin T), i) → r₁.2 q = r₂.2 q :=
                fun h => hne_li (h (l, i_bad) hne1)
              simp only [hn1, ↓reduceIte, zero_add]
              split_ifs with hj
              · simp only [siteOp_apply]
                have hne2 : (l, i_bad) ≠ ((⟨k - 1, by omega⟩ : Fin T), i) := by
                  intro h; have := congrArg (fun x : Fin T × Fin M => x.1.val) h; dsimp at this; omega
                have hn2 : ¬ ∀ q : Fin T × Fin M, q ≠ ((⟨k - 1, by omega⟩ : Fin T), i) → r₁.2 q = r₂.2 q :=
                  fun h => hne_li (h (l, i_bad) hne2)
                simp only [hn2, ↓reduceIte]
              · rfl
            have hsum0 : (∑ i : Fin M, (batchAvgA B S i).mat r₁.1.1 r₂.1.1 *
                (if r₁.1.2 = r₂.1.2 then (1 : ℂ) else 0) *
                (siteOp (((⟨k, hk⟩ : Fin T), i)) (counterZ N 4096) r₁.2 r₂.2 +
                  (if hj : 0 < k then siteOp (((⟨k - 1, by omega⟩ : Fin T), i)) (counterY N 4096) else 0) r₁.2 r₂.2)) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hi0 := h1 i
                rw [Matrix.add_apply] at hi0
                rw [hi0, mul_zero]
            simp only [hsum0, smul_zero, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]
          · simp [projAllLayersLt, Matrix.diagonal_mul, hQ1]
        · simp [hg1, hg2]
      have hRU : R * U = U * R := unitaryEvol_intertwine H H R hRH (t k)
      have hR_prev : R * ρ_prev.m * R = ρ_prev.m := by
        ext r₁ r₂
        simp only [R, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases hg1 : good r₁.2
        · by_cases hg2 : good r₂.2
          · simp [hg1, hg2]
          · simp only [hg1, hg2, ↓reduceIte, mul_zero]
            symm; apply ih (Nat.le_of_succ_le hk) r₁ r₂
            by_cases hQ2 : ∀ l : Fin T, keepLayerTotal l r₂.2 < P
            · have hnot : ¬ ∀ l : Fin T, k + 1 ≤ l.val → ∀ i : Fin M, r₂.2 (l, i) = 0 :=
                fun h => hg2 ⟨hQ2, h⟩
              push Not at hnot
              rcases hnot with ⟨l, hl, i, hi⟩
              exact Or.inr (Or.inr (Or.inr ⟨l, by omega, i, hi⟩))
            · push Not at hQ2; exact Or.inr (Or.inr (Or.inl hQ2))
        · simp only [hg1, ↓reduceIte, zero_mul]
          symm; apply ih (Nat.le_of_succ_le hk) r₁ r₂
          by_cases hQ1 : ∀ l : Fin T, keepLayerTotal l r₁.2 < P
          · have hnot : ¬ ∀ l : Fin T, k + 1 ≤ l.val → ∀ i : Fin M, r₁.2 (l, i) = 0 :=
              fun h => hg1 ⟨hQ1, h⟩
            push Not at hnot
            rcases hnot with ⟨l, hl, i, hi⟩
            exact Or.inr (Or.inl ⟨l, by omega, i, hi⟩)
          · push Not at hQ1; exact Or.inl hQ1
      have hR_cur : R * (U * ρ_prev.m * Uᴴ) * R = U * ρ_prev.m * Uᴴ := by
        have hRU' : Uᴴ * R = R * Uᴴ := by
          have hRh : Rᴴ = R := by
            ext r₁ r₂; by_cases h : r₁ = r₂
            · subst h; simp only [Matrix.conjTranspose_apply, R, Matrix.diagonal_apply_eq]; split_ifs <;> simp
            · simp [Matrix.conjTranspose_apply, R, h, Ne.symm h]
          have hd := congrArg Matrix.conjTranspose hRU
          rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh] at hd
        calc R * (U * ρ_prev.m * Uᴴ) * R
            = (R * U) * ρ_prev.m * (Uᴴ * R) := by simp only [Matrix.mul_assoc]
          _ = (U * R) * ρ_prev.m * (R * Uᴴ) := by rw [hRU, hRU']
          _ = U * (R * ρ_prev.m * R) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * ρ_prev.m * Uᴴ := by rw [hR_prev]
      have hcur : (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR (k + 1) hk).m =
          U * ρ_prev.m * Uᴴ := mstateConj_m U (unitaryEvol_unitary H (t k)) ρ_prev
      rw [hcur, ← hR_cur]
      simp only [R, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hng : ¬ good p.2 ∨ ¬ good q.2 := by
        rcases hcond with ⟨l, hl⟩ | ⟨l, hl, i, hi⟩ | ⟨l, hl⟩ | ⟨l, hl, i, hi⟩
        · exact Or.inl fun h => not_lt_of_ge hl (h.1 l)
        · exact Or.inl fun h => hi (h.2 l hl i)
        · exact Or.inr fun h => not_lt_of_ge hl (h.1 l)
        · exact Or.inr fun h => hi (h.2 l hl i)
      rcases hng with hnp | hnq
      · simp [hnp]
      · simp [hnq]

private lemma q2Proj_apply {X : Type} [Fintype X] [DecidableEq X] {M N P : ℕ}
    (u v : X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) :
    ((1 : Matrix X X ℂ) ⊗ₖ
      (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ
       projLt (singleBankTotal (M := M) (N := N)) P)) u v =
    if u = v ∧ singleBankTotal u.2.1 < P ∧ singleBankTotal u.2.2 < P then 1 else 0 := by
  rcases u with ⟨a, b, c⟩; rcases v with ⟨a', b', c'⟩
  simp only [projLt, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : a = a'
  · subst h1
    by_cases h2 : b = b'
    · subst h2
      by_cases h3 : c = c'
      · subst h3
        by_cases h4 : singleBankTotal b < P <;> by_cases h5 : singleBankTotal c < P <;> simp [h4, h5]
      · simp [h3]
    · simp [h2]
  · simp [h1]

private lemma q2Proj_mul_apply {X : Type} [Fintype X] [DecidableEq X] {M N P : ℕ}
    (M0 : Matrix (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                 (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ)
    (p q : X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) :
    let Q2 : Matrix (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                    (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      (1 : Matrix X X ℂ) ⊗ₖ
        (projLt (singleBankTotal (M := M) (N := N)) P ⊗ₖ
         projLt (singleBankTotal (M := M) (N := N)) P)
    (Q2 * M0 * Q2) p q =
    if singleBankTotal p.2.1 < P ∧ singleBankTotal p.2.2 < P ∧
       singleBankTotal q.2.1 < P ∧ singleBankTotal q.2.2 < P
    then M0 p q else 0 := by
  intro Q2
  simp only [Matrix.mul_apply, Q2, q2Proj_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · by_cases h1 : singleBankTotal p.2.1 < P <;> by_cases h2 : singleBankTotal p.2.2 < P <;>
        by_cases h3 : singleBankTotal q.2.1 < P <;> by_cases h4 : singleBankTotal q.2.2 < P <;>
        simp [h1, h2, h3, h4]
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro v _ hv; simp [hv]
  · simp

private lemma embedBank_zero_apply (M P N : ℕ) (hP : 0 < P) (b : BankBits M P) :
    embedBank M P N b (0 : Fin M → Fin (N + 1)) = if b = zeroBankVec M P then 1 else 0 := by
  simp only [embedBank, Matrix.of_apply, singleBankTotal, Pi.zero_apply, Fin.val_zero,
    Finset.sum_const_zero, hP, true_and, ← zeroBankVec_eq_runEncodeVec]

private lemma twoBank_stepA_zero {X : Type} [Fintype X] [DecidableEq X] {M N P : ℕ}
    (hP : 0 < P) (ρ_X : MState X) :
    let E2 : Matrix (X × (BankBits M P × BankBits M P))
        (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      (1 : Matrix X X ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)
    let σ0 : Matrix (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
        (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      Matrix.of fun p q =>
        ρ_X.m p.1 q.1 * (if p.2.1 = 0 ∧ q.2.1 = 0 then 1 else 0) * (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
    (appendActiveBank (ρ_X ⊗ᴹ MState.pure (zeroBankKet M P)) (zeroBankKet M P)).m = E2 * σ0 * E2ᴴ := by
  intro E2 σ0
  ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
  change (ρ_X ⊗ᴹ MState.pure (zeroBankKet M P)).m (x₁, r₁) (x₂, r₂) *
      ((zeroBankKet M P).vec a₁ * star ((zeroBankKet M P).vec a₂)) = _
  rw [kron_pure_m]
  simp only [zeroBankKet, Matrix.mul_apply, Matrix.conjTranspose_apply, E2, σ0,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x₂, ((0 : Fin M → Fin (N + 1)), (0 : Fin M → Fin (N + 1))))]
  · rw [Finset.sum_eq_single (x₁, ((0 : Fin M → Fin (N + 1)), (0 : Fin M → Fin (N + 1))))]
    · simp only [↓reduceIte, and_self, mul_one, one_mul, embedBank_zero_apply M P N hP]
      by_cases hr1 : r₁ = zeroBankVec M P <;> by_cases hr2 : r₂ = zeroBankVec M P <;>
        by_cases ha1 : a₁ = zeroBankVec M P <;> by_cases ha2 : a₂ = zeroBankVec M P <;>
        simp [hr1, hr2, ha1, ha2]
    · intro p _ hp
      by_cases h1 : x₁ = p.1
      · by_cases h2 : p.2.1 = 0
        · have h3 : p.2.2 ≠ 0 := fun h3 => hp (Prod.ext h1.symm (Prod.ext h2 h3))
          simp [h3]
        · simp [h2]
      · simp [h1]
    · simp
  · intro q _ hq
    by_cases h1 : x₂ = q.1
    · by_cases h2 : q.2.1 = 0
      · have h3 : q.2.2 ≠ 0 := fun h3 => hq (Prod.ext h1.symm (Prod.ext h2 h3))
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [h3]) _
      · exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [h2]) _
    · simp [h1]
  · simp

private lemma twoBank_stepA_succ {X : Type} [Fintype X] [DecidableEq X] {M N P : ℕ}
    (hP : 0 < P) (ρ_2_prev : MState (X × BankBits M P))
    (P_prev : Matrix (X × (Fin M → Fin (N + 1))) (X × (Fin M → Fin (N + 1))) ℂ)
    (hprev : ρ_2_prev.m = liftEmbedBank (d_X := X) M P N * P_prev * (liftEmbedBank (d_X := X) M P N)ᴴ) :
    let E2 : Matrix (X × (BankBits M P × BankBits M P))
        (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      (1 : Matrix X X ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)
    let σ_succ : Matrix (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
        (X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      Matrix.of fun p q =>
        P_prev (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
    (appendActiveBank ρ_2_prev (zeroBankKet M P)).m = E2 * σ_succ * E2ᴴ := by
  intro E2 σ_succ
  ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
  change ρ_2_prev.m (x₁, r₁) (x₂, r₂) * ((zeroBankKet M P).vec a₁ * star ((zeroBankKet M P).vec a₂)) = _
  rw [hprev]
  simp only [zeroBankKet, Matrix.mul_apply, Matrix.conjTranspose_apply, E2, σ_succ,
    liftEmbedBank, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
  · rw [Fintype.sum_prod_type]
    have hsum_c2 : ∀ c₁' : Fin M → Fin (N + 1),
        (∑ c₂' : Fin M → Fin (N + 1),
          (∑ p : X × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            ((if x₁ = p.1 then (1 : ℂ) else 0) * (embedBank M P N r₁ p.2.1 * embedBank M P N a₁ p.2.2)) *
            (P_prev (p.1, p.2.1) (x₂, c₁') * if p.2.2 = 0 ∧ c₂' = 0 then 1 else 0)) *
          star ((if x₂ = x₂ then (1 : ℂ) else 0) * (embedBank M P N r₂ c₁' * embedBank M P N a₂ c₂'))) =
        (∑ c₁ : Fin M → Fin (N + 1), embedBank M P N r₁ c₁ * P_prev (x₁, c₁) (x₂, c₁')) *
          star (embedBank M P N r₂ c₁') *
          ((if a₁ = zeroBankVec M P then (1 : ℂ) else 0) * star (if a₂ = zeroBankVec M P then (1 : ℂ) else 0)) := by
      intro c₁'
      rw [Finset.sum_eq_single (0 : Fin M → Fin (N + 1))]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
        · rw [Fintype.sum_prod_type]
          have hsum_in : ∀ c₁ : Fin M → Fin (N + 1),
              (∑ c₂ : Fin M → Fin (N + 1),
                ((if x₁ = x₁ then (1 : ℂ) else 0) * (embedBank M P N r₁ c₁ * embedBank M P N a₁ c₂)) *
                (P_prev (x₁, c₁) (x₂, c₁') * if c₂ = 0 ∧ (0 : Fin M → Fin (N + 1)) = 0 then 1 else 0)) =
              embedBank M P N r₁ c₁ * P_prev (x₁, c₁) (x₂, c₁') *
                (if a₁ = zeroBankVec M P then (1 : ℂ) else 0) := fun c₁ => by
            rw [Finset.sum_eq_single (0 : Fin M → Fin (N + 1))]
            · simp only [↓reduceIte, and_self, mul_one, one_mul, embedBank_zero_apply M P N hP]; ring
            · intro c _ hc; simp [hc]
            · simp
          rw [Finset.sum_congr rfl fun c₁ _ => hsum_in c₁, ← Finset.sum_mul]
          simp only [↓reduceIte, one_mul, star_mul', embedBank_zero_apply M P N hP]
          ring
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · simp
      · intro c₂' _ hc2'
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [hc2']) _
      · simp
    rw [Finset.sum_congr rfl fun c₁' _ => hsum_c2 c₁', ← Finset.sum_mul]
    congr 1
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
    · refine Finset.sum_congr rfl fun c₁' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
      · simp only [↓reduceIte, one_mul]
      · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
      · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
  · simp

private lemma twoBank_stepB (B : ℕ) {M N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (hasRetiring : Bool) (β_val t_val : ℝ)
    (σ_loc : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                    (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ)
    (hQ2_σ :
      let Q1 := projLt (singleBankTotal (M := M) (N := N)) P
      let Q2 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                      (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
        (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (Q1 ⊗ₖ Q1)
      Q2 * σ_loc * Q2 = σ_loc) :
    let E := liftEmbedBank (d_X := (Fin B → d_reg) × ref) M P N
    let E2 : Matrix (TwoBankSpaceRef B M P d_reg ref)
        (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (embedBank M P N ⊗ₖ embedBank M P N)
    let U_2 := unitaryEvol (twoBankPulseHRef B (P := P) (N := N) (ref := ref) S hasRetiring β_val) t_val
    let U_loc := unitaryEvol (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S hasRetiring β_val) t_val
    partialTraceRetiringMat (U_2 * (E2 * σ_loc * E2ᴴ) * U_2ᴴ) =
      E * partialTraceRetiringMat (U_loc * σ_loc * U_locᴴ) * Eᴴ := by
  intro E E2 U_2 U_loc
  have hE2_int : E2 * U_loc = U_2 * E2 :=
    twoBank_intertwine_local B (P := P) (N := N) (ref := ref) S hasRetiring β_val t_val
  let Q1 := projLt (singleBankTotal (M := M) (N := N)) P
  let Q2 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                  (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
    (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (Q1 ⊗ₖ Q1)
  have hQ2_h : Q2ᴴ = Q2 := by
    dsimp only [Q2]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (projLt_hermitian _ _).eq]
  have hQ2_id : Q2 * Q2 = Q2 := by
    dsimp only [Q2]; rw [rect_mul_kronecker_mul, rect_mul_kronecker_mul, Matrix.one_mul, projLt_mul_self]
  have hQ2_comm : Q2 * (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S hasRetiring β_val).mat =
      (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S hasRetiring β_val).mat * Q2 := by
    rw [twoLayerLocalProjH_mat_eq]
    set H0 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                    (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      ((β_val : ℂ) • ∑ i : Fin M,
        ((batchAvgA B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (((1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) ⊗ₖ siteOp i (counterZ N 4096)) +
           if hasRetiring then siteOp i (counterY N 4096) ⊗ₖ (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ)
           else 0)) -
      (((β_val ^ 2 : ℝ) : ℂ) • ∑ i : Fin M,
        ((batchAvgD B S i).mat ⊗ₖ (1 : Matrix ref ref ℂ)) ⊗ₖ
          (1 : Matrix ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))
                      ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))) ℂ))
    change Q2 * (Q2 * H0 * Q2) = (Q2 * H0 * Q2) * Q2
    calc Q2 * (Q2 * H0 * Q2) = (Q2 * Q2) * H0 * Q2 := by simp only [Matrix.mul_assoc]
      _ = Q2 * H0 * Q2 := by rw [hQ2_id]
      _ = Q2 * H0 * (Q2 * Q2) := by rw [hQ2_id]
      _ = (Q2 * H0 * Q2) * Q2 := by simp only [Matrix.mul_assoc]
  have hQ2_U : Q2 * U_loc = U_loc * Q2 := unitaryEvol_intertwine _ _ Q2 hQ2_comm t_val
  have hQ2_U' : U_locᴴ * Q2 = Q2 * U_locᴴ := by
    have hd := congrArg Matrix.conjTranspose hQ2_U
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ2_h] at hd
  have hQ2_cur : Q2 * (U_loc * σ_loc * U_locᴴ) * Q2 = U_loc * σ_loc * U_locᴴ := by
    calc Q2 * (U_loc * σ_loc * U_locᴴ) * Q2
        = (Q2 * U_loc) * σ_loc * (U_locᴴ * Q2) := by simp only [Matrix.mul_assoc]
      _ = (U_loc * Q2) * σ_loc * (Q2 * U_locᴴ) := by rw [hQ2_U, hQ2_U']
      _ = U_loc * (Q2 * σ_loc * Q2) * U_locᴴ := by simp only [Matrix.mul_assoc]
      _ = U_loc * σ_loc * U_locᴴ := by rw [hQ2_σ]
  have hUloc_Q2 : ∀ (p q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))),
      (P ≤ singleBankTotal p.2.1 ∨ P ≤ singleBankTotal p.2.2 ∨
       P ≤ singleBankTotal q.2.1 ∨ P ≤ singleBankTotal q.2.2) →
      (U_loc * σ_loc * U_locᴴ) p q = 0 := by
    intro p q hbad
    rw [← hQ2_cur, q2Proj_mul_apply]
    have hn : ¬ (singleBankTotal p.2.1 < P ∧ singleBankTotal p.2.2 < P ∧
        singleBankTotal q.2.1 < P ∧ singleBankTotal q.2.2 < P) := by omega
    simp [hn]
  have hU2E : U_2 * (E2 * σ_loc * E2ᴴ) * U_2ᴴ = E2 * (U_loc * σ_loc * U_locᴴ) * E2ᴴ := by
    have hdag : E2ᴴ * U_2ᴴ = U_locᴴ * E2ᴴ := by
      have := congrArg Matrix.conjTranspose hE2_int
      simpa only [Matrix.conjTranspose_mul] using this.symm
    calc U_2 * (E2 * σ_loc * E2ᴴ) * U_2ᴴ
        = (U_2 * E2) * σ_loc * (E2ᴴ * U_2ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (E2 * U_loc) * σ_loc * (U_locᴴ * E2ᴴ) := by rw [← hE2_int, hdag]
      _ = E2 * (U_loc * σ_loc * U_locᴴ) * E2ᴴ := by simp only [Matrix.mul_assoc]
  rw [hU2E]
  set M_loc := U_loc * σ_loc * U_locᴴ
  ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
  simp only [partialTraceRetiringMat, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    E2, E, liftEmbedBank, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hLHS_r : ∀ rb : BankBits M P,
      (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
        (∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
          ((if x₁ = p.1 then (1 : ℂ) else 0) * (embedBank M P N rb p.2.1 * embedBank M P N a₁ p.2.2)) *
            M_loc p q) *
        star ((if x₂ = q.1 then (1 : ℂ) else 0) * (embedBank M P N rb q.2.1 * embedBank M P N a₂ q.2.2))) =
      ∑ c₂ : Fin M → Fin (N + 1), ∑ c₁ : Fin M → Fin (N + 1),
        ∑ r₁ : Fin M → Fin (N + 1), ∑ r₂ : Fin M → Fin (N + 1),
          embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
          (star (embedBank M P N rb r₂) * embedBank M P N rb r₁) *
          M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂)) := by
    intro rb
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      have hinner : ∀ r₂ : Fin M → Fin (N + 1),
          (∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            ((if x₁ = p.1 then (1 : ℂ) else 0) * (embedBank M P N rb p.2.1 * embedBank M P N a₁ p.2.2)) *
              M_loc p (x₂, (r₂, c₂))) *
          star ((if x₂ = x₂ then (1 : ℂ) else 0) * (embedBank M P N rb r₂ * embedBank M P N a₂ c₂)) =
          ∑ c₁ : Fin M → Fin (N + 1), ∑ r₁ : Fin M → Fin (N + 1),
            embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
            (star (embedBank M P N rb r₂) * embedBank M P N rb r₁) *
            M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂)) := fun r₂ => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          simp only [↓reduceIte, one_mul, star_mul']; ring
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · simp
      rw [Finset.sum_congr rfl fun r₂ _ => hinner r₂, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
    · simp
  rw [Finset.sum_congr rfl fun rb _ => hLHS_r rb, Finset.sum_comm]
  have hswap1 : ∀ c₂ : Fin M → Fin (N + 1),
      (∑ rb : BankBits M P, ∑ c₁ : Fin M → Fin (N + 1), ∑ r₁ : Fin M → Fin (N + 1), ∑ r₂ : Fin M → Fin (N + 1),
        embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
        (star (embedBank M P N rb r₂) * embedBank M P N rb r₁) *
        M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂))) =
      ∑ c₁ : Fin M → Fin (N + 1),
        embedBank M P N a₁ c₁ *
          (∑ r : Fin M → Fin (N + 1), M_loc (x₁, (r, c₁)) (x₂, (r, c₂))) *
          star (embedBank M P N a₂ c₂) := by
    intro c₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner_r1 : ∀ r₁ : Fin M → Fin (N + 1),
        (∑ rb : BankBits M P, ∑ r₂ : Fin M → Fin (N + 1),
          embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
          (star (embedBank M P N rb r₂) * embedBank M P N rb r₁) *
          M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂))) =
        embedBank M P N a₁ c₁ * M_loc (x₁, (r₁, c₁)) (x₂, (r₁, c₂)) * star (embedBank M P N a₂ c₂) := fun r₁ => by
      rw [Finset.sum_comm]
      have hgram : ∀ r₂ : Fin M → Fin (N + 1),
          (∑ rb : BankBits M P, star (embedBank M P N rb r₂) * embedBank M P N rb r₁) =
          if r₂ = r₁ ∧ singleBankTotal r₁ < P then 1 else 0 := fun r₂ => by
        have h := congrFun₂ (embedBank_conj_mul M P N) r₂ r₁
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projLt, Matrix.diagonal_apply] at h
        rw [h]; by_cases heq : r₂ = r₁
        · subst heq; by_cases hlt : singleBankTotal r₂ < P <;> simp [hlt]
        · simp [heq]
      have hpull : ∀ r₂ : Fin M → Fin (N + 1),
          (∑ rb : BankBits M P,
            embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
            (star (embedBank M P N rb r₂) * embedBank M P N rb r₁) *
            M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂))) =
          embedBank M P N a₁ c₁ * star (embedBank M P N a₂ c₂) *
            (if r₂ = r₁ ∧ singleBankTotal r₁ < P then 1 else 0) *
            M_loc (x₁, (r₁, c₁)) (x₂, (r₂, c₂)) := fun r₂ => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hgram r₂]
      rw [Finset.sum_congr rfl fun r₂ _ => hpull r₂, Finset.sum_eq_single r₁]
      · by_cases hlt : singleBankTotal r₁ < P
        · simp only [true_and, hlt, ↓reduceIte, mul_one]; ring
        · have h0 : M_loc (x₁, (r₁, c₁)) (x₂, (r₁, c₂)) = 0 :=
            hUloc_Q2 (x₁, (r₁, c₁)) (x₂, (r₁, c₂)) (Or.inl (by dsimp only; omega))
          simp [hlt, h0]
      · intro r₂ _ hne; simp [hne]
      · simp
    rw [Finset.sum_congr rfl fun r₁ _ => hinner_r1 r₁, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun c₂ _ => hswap1 c₂]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
  · refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => by simp only [↓reduceIte, one_mul]
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
  · simp

private lemma twoBank_stepC_zero (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hP : 0 < P) (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) (hkT : 1 ≤ T) :
    let j : Fin T := ⟨0, hkT⟩
    let U_loc := unitaryEvol (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)) (t 0)
    let U_T := unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β 0)) (t 0)
    let σ0 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                    (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      Matrix.of fun p q =>
        ρ_DR.m p.1 q.1 * (if p.2.1 = 0 ∧ q.2.1 = 0 then 1 else 0) * (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
    let ρ_T0 := projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR 0 (Nat.zero_le T)
    partialTraceRetiringMat (U_loc * σ0 * U_locᴴ) =
      partialTraceOtherLayersMat j (U_T * ρ_T0.m * U_Tᴴ) := by
  intro j U_loc U_T σ0 ρ_T0
  let emb0 : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
      (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
    Matrix.of fun p q =>
      if p.1 = q.1 ∧ (∀ i, p.2 (j, i) = q.2.2 i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ q.2.1 = 0
      then 1 else 0
  have hemb0_H : emb0 * (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)).mat =
      (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β 0)).mat * emb0 := by
    ext ⟨x₁, c₁⟩ ⟨x₂, r₂, a₂⟩
    simp only [Matrix.mul_apply, emb0, Matrix.of_apply]
    have hL_sum :
        (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
          (if x₁ = q.1 ∧ (∀ i, c₁ (j, i) = q.2.2 i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) ∧ q.2.1 = 0
            then (1 : ℂ) else 0) *
          (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)).mat q (x₂, (r₂, a₂))) =
        if (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) then
          (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)).mat
            (x₁, (0, fun i => c₁ (j, i))) (x₂, (r₂, a₂))
        else 0 := by
      by_cases hrest : ∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0
      · have hrt : (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) ↔ True := iff_true_intro hrest
        simp only [hrt, ↓reduceIte]
        rw [Finset.sum_eq_single (x₁, (0, fun i => c₁ (j, i)))]
        · simp
        · intro q _ hq
          have hne : ¬ (x₁ = q.1 ∧ (∀ i, c₁ (j, i) = q.2.2 i) ∧ True ∧ q.2.1 = 0) := by
            rintro ⟨h1, h2, _, h4⟩
            apply hq; ext1
            · exact h1.symm
            · exact Prod.ext h4 (funext fun i => (h2 i).symm)
          rw [ite_of_false hne, zero_mul]
        · simp
      · have hrf : (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) ↔ False := iff_false_intro hrest
        simp only [hrf, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => by simp
    have hR_sum :
        (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
          (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β 0)).mat (x₁, c₁) p *
          if p.1 = x₂ ∧ (∀ i, p.2 (j, i) = a₂ i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ r₂ = 0
          then (1 : ℂ) else 0) =
        if r₂ = 0 then
          (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β 0)).mat (x₁, c₁)
            (x₂, fun li => if li.1 = j then a₂ li.2 else 0)
        else 0 := by
      by_cases hr2 : r₂ = 0
      · simp only [hr2, ↓reduceIte]
        rw [Finset.sum_eq_single (x₂, fun li => if li.1 = j then a₂ li.2 else 0)]
        · simp
        · intro p _ hp
          have hne : ¬ (p.1 = x₂ ∧ (∀ i, p.2 (j, i) = a₂ i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ True) := by
            rintro ⟨h1, h2, h3, _⟩
            apply hp; ext1
            · exact h1
            · funext ⟨l, i⟩
              by_cases hl : l = j
              · subst hl; simp [h2 i]
              · simp [hl, h3 l hl i]
          rw [ite_of_false hne, mul_zero]
        · simp
      · simp only [hr2, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => by simp
    rw [hL_sum, hR_sum]
    have hj0 : j.val = 0 := rfl
    by_cases hrest : ∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0
    · have hrt : (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) ↔ True := iff_true_intro hrest
      by_cases hr2 : r₂ = 0
      · subst hr2; simp only [hrt, ↓reduceIte]
        have hQ_c1 : (∀ l : Fin T, keepLayerTotal l c₁ < P) ↔ singleBankTotal (fun i => c₁ (j, i)) < P := by
          constructor
          · intro h; exact h j
          · intro h l
            by_cases hl : l = j
            · subst hl; exact h
            · have h0 : keepLayerTotal l c₁ = 0 := by
                unfold keepLayerTotal; exact Finset.sum_eq_zero fun i _ => by simp [hrest l hl i]
              omega
        have hQ_a2 : (∀ l : Fin T, keepLayerTotal l (fun li => if li.1 = j then a₂ li.2 else 0) < P) ↔
            singleBankTotal a₂ < P := by
          constructor
          · intro h; simpa [keepLayerTotal, singleBankTotal] using h j
          · intro h l
            by_cases hl : l = j
            · subst hl; simpa [keepLayerTotal, singleBankTotal] using h
            · have h0 : keepLayerTotal l (fun li => if li.1 = j then a₂ li.2 else 0) = 0 := by
                unfold keepLayerTotal; exact Finset.sum_eq_zero fun i _ => by simp [hl]
              omega
        have h0P : singleBankTotal (0 : Fin M → Fin (N + 1)) < P := by simpa [singleBankTotal] using hP
        have hsite_eq : ∀ i : Fin M,
            siteOp (j, i) (counterZ N 4096) c₁ (fun li => if li.1 = j then a₂ li.2 else 0) =
            siteOp i (counterZ N 4096) (fun i' => c₁ (j, i')) a₂ := fun i => by
          simp only [siteOp_apply, ↓reduceIte]
          have hiff : (∀ q : Fin T × Fin M, q ≠ (j, i) → c₁ q = if q.1 = j then a₂ q.2 else 0) ↔
              (∀ i' : Fin M, i' ≠ i → c₁ (j, i') = a₂ i') := by
            constructor
            · intro h i' hi'
              have := h (j, i') (fun heq => hi' (congrArg Prod.snd heq))
              simpa using this
            · intro h ⟨l, i'⟩ hne
              by_cases hl : l = j
              · subst hl; simp only [↓reduceIte]; exact h i' (fun hi' => hne (by subst hi'; rfl))
              · simp [hl, hrest l hl i']
          by_cases h1 : ∀ q : Fin T × Fin M, q ≠ (j, i) → c₁ q = if q.1 = j then a₂ q.2 else 0
          · exact (ite_eq_left h1).trans (ite_eq_left (hiff.mp h1)).symm
          · exact (ite_eq_right h1).trans (ite_eq_right (mt hiff.mpr h1)).symm
        have heq_cnt : (c₁ = fun li => if li.1 = j then a₂ li.2 else 0) ↔
            (fun i => c₁ (j, i)) = a₂ := by
          constructor
          · intro h; funext i; have := congrFun h (j, i); simpa using this
          · intro h; funext ⟨l, i⟩
            by_cases hl : l = j
            · subst hl; simp [← h]
            · simp [hl, hrest l hl i]
        rw [twoLayerLocalProjH_mat_eq, keepPulseHRefProj_mat_eq, q2Proj_mul_apply]
        simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul, hQ_c1, hQ_a2, h0P, true_and]
        by_cases h1 : singleBankTotal (fun i => c₁ (j, i)) < P <;> by_cases h2 : singleBankTotal a₂ < P
        · simp only [h1, h2, and_self, ↓reduceIte, mul_one, one_mul,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Bool.false_eq_true, add_zero, Prod.mk.injEq,
            true_and, hj0, lt_self_iff_false, dite_false]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun i _ => by rw [hsite_eq i]
          · congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases he : (fun i' => c₁ (j, i')) = a₂
            · simp only [heq_cnt.mpr he, ↓reduceIte]
            · rw [ite_of_false he, ite_of_false (mt heq_cnt.mp he)]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · simp only [hrt, hr2, ↓reduceIte]
        rw [twoLayerLocalProjH_mat_eq, q2Proj_mul_apply]
        by_cases hQ : singleBankTotal (0 : Fin M → Fin (N + 1)) < P ∧
            singleBankTotal (fun i => c₁ (j, i)) < P ∧ singleBankTotal r₂ < P ∧ singleBankTotal a₂ < P
        · refine (ite_eq_left hQ).trans ?_
          have hne0 : (0 : Fin M → Fin (N + 1)) ≠ r₂ := Ne.symm hr2
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Prod.mk.injEq, hne0, false_and, zero_mul, mul_zero, Finset.sum_const_zero, smul_zero, sub_self]
        · exact ite_eq_right hQ
    · have hrf : (∀ l : Fin T, l ≠ j → ∀ i, c₁ (l, i) = 0) ↔ False := iff_false_intro hrest
      simp only [hrf, ↓reduceIte]
      by_cases hr2 : r₂ = 0
      · simp only [hr2, ↓reduceIte]; symm
        push Not at hrest; rcases hrest with ⟨l, hl, i_bad, hi_bad⟩
        rw [keepPulseHRefProj_mat_eq]
        simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, hj0, lt_self_iff_false, dite_false, add_zero]
        have hne_c : c₁ ≠ fun li => if li.1 = j then a₂ li.2 else 0 := fun h => by
          have := congrFun h (l, i_bad); simp [hl] at this; exact hi_bad this
        have hsite0 : ∀ i : Fin M,
            siteOp (j, i) (counterZ N 4096) c₁ (fun li => if li.1 = j then a₂ li.2 else 0) = 0 := fun i => by
          simp only [siteOp_apply]
          have hne_pair : (l, i_bad) ≠ (j, i) := fun h => hl (congrArg Prod.fst h)
          have hnot : ¬ ∀ q : Fin T × Fin M, q ≠ (j, i) → c₁ q = if q.1 = j then a₂ q.2 else 0 :=
            fun h => by have := h (l, i_bad) hne_pair; simp [hl] at this; exact hi_bad this
          exact ite_of_false hnot _ _
        simp [hne_c, hsite0]
      · simp only [hr2, ↓reduceIte]
  have hemb0_U := unitaryEvol_intertwine _ _ emb0 hemb0_H (t 0)
  have hU_entry : ∀ (x₁ x₂ : (Fin B → d_reg) × ref) (a₁ a₂ : Fin M → Fin (N + 1)),
      U_T (x₁, fun li => if li.1 = j then a₁ li.2 else 0)
          (x₂, fun li => if li.1 = j then a₂ li.2 else 0) =
      U_loc (x₁, (0, a₁)) (x₂, (0, a₂)) := by
    intro x₁ x₂ a₁ a₂
    have h := congrFun₂ hemb0_U (x₁, fun li => if li.1 = j then a₁ li.2 else 0) (x₂, (0, a₂))
    simp only [Matrix.mul_apply, emb0, Matrix.of_apply, ↓reduceIte] at h
    have hL : (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
        (if x₁ = q.1 ∧ (∀ i, a₁ i = q.2.2 i) ∧
            (∀ l : Fin T, l ≠ j → ∀ i, (if l = j then a₁ i else 0) = 0) ∧ q.2.1 = 0
          then (1 : ℂ) else 0) * U_loc q (x₂, (0, a₂))) = U_loc (x₁, (0, a₁)) (x₂, (0, a₂)) := by
      rw [Finset.sum_eq_single (x₁, (0, a₁))]
      · simp
      · intro q _ hq
        have hne : ¬ (x₁ = q.1 ∧ (∀ i, a₁ i = q.2.2 i) ∧
            (∀ l : Fin T, l ≠ j → ∀ i, (if l = j then a₁ i else 0) = 0) ∧ q.2.1 = 0) := by
          rintro ⟨h1, h2, _, h4⟩
          apply hq; ext1
          · exact h1.symm
          · exact Prod.ext h4 (funext fun i => (h2 i).symm)
        rw [ite_of_false hne, zero_mul]
      · simp
    have hR : (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
        U_T (x₁, fun li => if li.1 = j then a₁ li.2 else 0) p *
        if p.1 = x₂ ∧ (∀ i, p.2 (j, i) = a₂ i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ True
        then (1 : ℂ) else 0) =
        U_T (x₁, fun li => if li.1 = j then a₁ li.2 else 0) (x₂, fun li => if li.1 = j then a₂ li.2 else 0) := by
      rw [Finset.sum_eq_single (x₂, fun li => if li.1 = j then a₂ li.2 else 0)]
      · simp
      · intro p _ hp
        have hne : ¬ (p.1 = x₂ ∧ (∀ i, p.2 (j, i) = a₂ i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ True) := by
          rintro ⟨h1, h2, h3, _⟩
          apply hp; ext1
          · exact h1
          · funext ⟨l, i⟩
            by_cases hl : l = j
            · subst hl; simp [h2 i]
            · simp [hl, h3 l hl i]
        rw [ite_of_false hne, mul_zero]
      · simp
    have h' : (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
        (if x₁ = q.1 ∧ (∀ i, a₁ i = q.2.2 i) ∧
            (∀ l : Fin T, l ≠ j → ∀ i, (if l = j then a₁ i else 0) = 0) ∧ q.2.1 = 0
          then (1 : ℂ) else 0) * U_loc q (x₂, (0, a₂))) =
        (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
          U_T (x₁, fun li => if li.1 = j then a₁ li.2 else 0) p *
          if p.1 = x₂ ∧ (∀ i, p.2 (j, i) = a₂ i) ∧ (∀ l : Fin T, l ≠ j → ∀ i, p.2 (l, i) = 0) ∧ True
          then (1 : ℂ) else 0) := h
    rw [hL, hR] at h'
    exact h'.symm
  have hU_loc_r0 : ∀ (x₁ x₂ : (Fin B → d_reg) × ref) (r a₁ a₂ : Fin M → Fin (N + 1)),
      r ≠ 0 → U_loc (x₁, (r, a₁)) (x₂, (0, a₂)) = 0 := by
    intro x₁ x₂ r a₁ a₂ hr
    let Pr : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                    (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      Matrix.diagonal fun p => if p.2.1 = 0 then (1 : ℂ) else 0
    have hPr_H : Pr * (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)).mat =
        (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S false (β 0)).mat * Pr := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [Pr, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h1 : b = 0 <;> by_cases h2 : b' = 0
      · simp [h1, h2]
      · subst h1
        simp only [h2, ↓reduceIte, one_mul, mul_zero]
        have hne : (0 : Fin M → Fin (N + 1)) ≠ b' := Ne.symm h2
        rw [twoLayerLocalProjH_mat_eq, q2Proj_mul_apply]
        by_cases hQ : singleBankTotal (0 : Fin M → Fin (N + 1)) < P ∧ singleBankTotal c < P ∧
            singleBankTotal b' < P ∧ singleBankTotal c' < P
        · refine (ite_eq_left hQ).trans ?_
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Prod.mk.injEq, hne, false_and, zero_mul, mul_zero, Finset.sum_const_zero, smul_zero, sub_self]
        · exact ite_eq_right hQ
      · subst h2
        simp only [h1, ↓reduceIte, zero_mul, mul_one]; symm
        rw [twoLayerLocalProjH_mat_eq, q2Proj_mul_apply]
        by_cases hQ : singleBankTotal b < P ∧ singleBankTotal c < P ∧
            singleBankTotal (0 : Fin M → Fin (N + 1)) < P ∧ singleBankTotal c' < P
        · refine (ite_eq_left hQ).trans ?_
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Prod.mk.injEq, h1, false_and, zero_mul, mul_zero, Finset.sum_const_zero, smul_zero, sub_self]
        · exact ite_eq_right hQ
      · simp [h1, h2]
    have hPr_U := unitaryEvol_intertwine _ _ Pr hPr_H (t 0)
    have h := congrFun₂ hPr_U (x₁, (r, a₁)) (x₂, (0, a₂))
    simp only [Pr, Matrix.diagonal_mul, Matrix.mul_diagonal, hr, ↓reduceIte, zero_mul, mul_one] at h
    exact h.symm
  ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
  simp only [partialTraceRetiringMat, partialTraceOtherLayersMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin M → Fin (N + 1))]
  · rw [Finset.sum_eq_single (0 : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)))]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, σ0, Matrix.of_apply,
        ρ_T0, projectedTLayerState, kron_pure_m, keepCounterKet0_vec_eq_iff]
      have hL_in :
          (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            (∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
              U_loc (x₁, (0, a₁)) p *
                (ρ_DR.m p.1 q.1 * (if p.2.1 = 0 ∧ q.2.1 = 0 then 1 else 0) *
                  (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0))) *
            star (U_loc (x₂, (0, a₂)) q)) =
          ∑ y₂ : (Fin B → d_reg) × ref, ∑ y₁ : (Fin B → d_reg) × ref,
            U_loc (x₁, (0, a₁)) (y₁, (0, 0)) * ρ_DR.m y₁ y₂ * star (U_loc (x₂, (0, a₂)) (y₂, (0, 0))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single ((0 : Fin M → Fin (N + 1)), (0 : Fin M → Fin (N + 1)))]
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single ((0 : Fin M → Fin (N + 1)), (0 : Fin M → Fin (N + 1)))]
          · simp
          · intro ra _ hra
            by_cases h1 : ra.1 = 0
            · have h2 : ra.2 ≠ 0 := fun h2 => hra (Prod.ext h1 h2)
              simp [h2]
            · simp [h1]
          · simp
        · intro ra _ hra
          by_cases h1 : ra.1 = 0
          · have h2 : ra.2 ≠ 0 := fun h2 => hra (Prod.ext h1 h2)
            exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [h2]) _
          · exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [h1]) _
        · simp
      have hR_in :
          (∑ q : ((Fin B → d_reg) × ref) × KeepCnt T M N,
            (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
              U_T (x₁, fun li => if h : li.1 = j then a₁ li.2 else (0 : {l : Fin T // l ≠ j} → Fin M → Fin (N + 1)) ⟨li.1, h⟩ li.2) p *
                (ρ_DR.m p.1 q.1 * ((if p.2 = fun _ => 0 then 1 else 0) * star (if q.2 = fun _ => 0 then 1 else 0)))) *
            star (U_T (x₂, fun li => if h : li.1 = j then a₂ li.2 else (0 : {l : Fin T // l ≠ j} → Fin M → Fin (N + 1)) ⟨li.1, h⟩ li.2) q)) =
          ∑ y₂ : (Fin B → d_reg) × ref, ∑ y₁ : (Fin B → d_reg) × ref,
            U_T (x₁, fun li => if li.1 = j then a₁ li.2 else 0) (y₁, fun li => if li.1 = j then (0 : Fin M → Fin (N + 1)) li.2 else 0) *
              ρ_DR.m y₁ y₂ *
            star (U_T (x₂, fun li => if li.1 = j then a₂ li.2 else 0) (y₂, fun li => if li.1 = j then (0 : Fin M → Fin (N + 1)) li.2 else 0)) := by
        have hzero_fn : (fun li : Fin T × Fin M => if li.1 = j then (0 : Fin M → Fin (N + 1)) li.2 else 0) = fun _ => 0 := by
          funext li; simp
        have hmk_eq : ∀ a : Fin M → Fin (N + 1),
            (fun li : Fin T × Fin M => if h : li.1 = j then a li.2 else (0 : {l : Fin T // l ≠ j} → Fin M → Fin (N + 1)) ⟨li.1, h⟩ li.2) =
            (fun li : Fin T × Fin M => if li.1 = j then a li.2 else 0) := fun a => by
          funext li; by_cases h : li.1 = j <;> simp [h]
        simp_rw [hmk_eq, hzero_fn]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single (fun _ : Fin T × Fin M => (0 : Fin (N + 1)))]
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin T × Fin M => (0 : Fin (N + 1)))]
          · simp
          · intro c _ hc; simp [hc]
          · simp
        · intro c _ hc; exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ => by simp [hc]) _
        · simp
      rw [hL_in, hR_in]
      refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₁ _ => ?_
      rw [hU_entry x₁ y₁ a₁ 0, hU_entry x₂ y₂ a₂ 0]
    · intro c_other _ hne
      have hex : ∃ (l : {l : Fin T // l ≠ j}) (i : Fin M), c_other l i ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext fun l => funext fun i => h l i)
      rcases hex with ⟨⟨l, hl⟩, i, hi⟩
      have hl1 : 1 ≤ l.val := by
        have : l.val ≠ 0 := fun h0 => hl (Fin.ext h0)
        omega
      have hcur := projectedTLayerState_support B hP S β t ρ_DR 1 hkT
        (x₁, fun li => if h : li.1 = j then a₁ li.2 else c_other ⟨li.1, h⟩ li.2)
        (x₂, fun li => if h : li.1 = j then a₂ li.2 else c_other ⟨li.1, h⟩ li.2)
        (Or.inr (Or.inl ⟨l, hl1, i, by simpa [hl] using hi⟩))
      simpa [projectedTLayerState, mstateConj_m, U_T, ρ_T0] using hcur
    · simp
  · intro r _ hr
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, σ0, Matrix.of_apply]
    refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => ?_) _
    rcases p with ⟨px, pr, pa⟩
    by_cases hp : pr = 0 ∧ q.2.1 = 0
    · rw [hp.1, hU_loc_r0 x₁ px r a₁ pa hr, zero_mul]
    · simp [hp]
  · simp

private lemma twoBank_bgEmb_intertwine (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (S : Fin M → HermitianMat d_reg ℂ) (k : ℕ) (hk_pos : 0 < k) (hkT : k + 1 ≤ T)
    (β_val t_val : ℝ) :
    let j : Fin T := ⟨k, hkT⟩
    let j_prev : Fin T := ⟨k - 1, by omega⟩
    let hj_ne : j_prev ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp [j_prev, j] at this; omega
    let U_loc := unitaryEvol (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S true β_val) t_val
    let U_T := unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β_val) t_val
    (∀ (c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1))),
      (∀ l, singleBankTotal (c_bg l) < P) →
      ∀ (x₁ x₂ : (Fin B → d_reg) × ref) (r₁ a₁ r₂ a₂ : Fin M → Fin (N + 1)),
        U_T (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg))
            (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg)) =
        U_loc (x₁, (r₁, a₁)) (x₂, (r₂, a₂))) ∧
    (∀ (c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)))
      (s₁ s₂ : ((Fin B → d_reg) × ref) × KeepCnt T M N),
      (splitTwoLayersEquiv j_prev j hj_ne s₁.2).2 = c_bg →
      (splitTwoLayersEquiv j_prev j hj_ne s₂.2).2 ≠ c_bg →
      U_T s₁ s₂ = 0) := by
  intro j j_prev hj_ne U_loc U_T
  let bgEmb (c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1))) :
      Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
        (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
    Matrix.of fun p q =>
      if p.1 = q.1 ∧ p.2 = (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)
      then 1 else 0
  have hbgEmb_U : ∀ c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)),
      (∀ l, singleBankTotal (c_bg l) < P) →
      bgEmb c_bg * U_loc = U_T * bgEmb c_bg := by
    intro c_bg hbg_P
    refine unitaryEvol_intertwine _ _ (bgEmb c_bg) ?_ t_val
    ext ⟨x₁, c₁⟩ ⟨x₂, r₂, a₂⟩
    simp only [Matrix.mul_apply, bgEmb, Matrix.of_apply]
    set c_src : KeepCnt T M N := (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg)
    have hR_sum :
        (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
          (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β_val).mat (x₁, c₁) p *
          if p.1 = x₂ ∧ p.2 = c_src then (1 : ℂ) else 0) =
        (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β_val).mat (x₁, c₁) (x₂, c_src) := by
      rw [Finset.sum_eq_single (x₂, c_src)]
      · simp
      · intro p _ hp
        have hne : ¬ (p.1 = x₂ ∧ p.2 = c_src) := fun h => hp (Prod.ext h.1 h.2)
        simp [hne]
      · simp
    rw [hR_sum]
    by_cases hmatch : (splitTwoLayersEquiv j_prev j hj_ne c₁).2 = c_bg
    · set r₁ : Fin M → Fin (N + 1) := (splitTwoLayersEquiv j_prev j hj_ne c₁).1.1
      set a₁ : Fin M → Fin (N + 1) := (splitTwoLayersEquiv j_prev j hj_ne c₁).1.2
      have hc1_eq : c₁ = (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg) := by
        rw [← hmatch]; exact ((splitTwoLayersEquiv j_prev j hj_ne).symm_apply_apply c₁).symm
      have hL_sum :
          (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            (if x₁ = q.1 ∧ c₁ = (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)
              then (1 : ℂ) else 0) *
            (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S true β_val).mat q (x₂, (r₂, a₂))) =
          (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S true β_val).mat
            (x₁, (r₁, a₁)) (x₂, (r₂, a₂)) := by
        rw [Finset.sum_eq_single (x₁, (r₁, a₁))]
        · simp [hc1_eq]
        · intro q _ hq
          have hne : ¬ (x₁ = q.1 ∧ c₁ = (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) := by
            rintro ⟨h1, h2⟩
            apply hq; ext1
            · exact h1.symm
            · have heq := congrArg (splitTwoLayersEquiv j_prev j hj_ne) (hc1_eq.symm.trans h2)
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at heq
              exact (congrArg Prod.fst heq).symm
          simp [hne]
        · simp
      rw [hL_sum]
      have hQ_c1 : (∀ l : Fin T, keepLayerTotal l c₁ < P) ↔
          singleBankTotal r₁ < P ∧ singleBankTotal a₁ < P := by
        constructor
        · intro h; exact ⟨h j_prev, h j⟩
        · rintro ⟨hr, ha⟩ l
          by_cases h1 : l = j_prev
          · subst h1; exact hr
          · by_cases h2 : l = j
            · subst h2; exact ha
            · have htot_l : keepLayerTotal l c₁ = singleBankTotal (c_bg ⟨l, h1, h2⟩) := by
                unfold keepLayerTotal singleBankTotal
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hc1_eq]; simp [splitTwoLayersEquiv, h1, h2]
              rw [htot_l]; exact hbg_P ⟨l, h1, h2⟩
      have hQ_src : (∀ l : Fin T, keepLayerTotal l c_src < P) ↔
          singleBankTotal r₂ < P ∧ singleBankTotal a₂ < P := by
        have h_jp : keepLayerTotal j_prev c_src = singleBankTotal r₂ := by
          unfold keepLayerTotal singleBankTotal
          exact Finset.sum_congr rfl fun i _ => by simp [c_src, splitTwoLayersEquiv]
        have h_j : keepLayerTotal j c_src = singleBankTotal a₂ := by
          unfold keepLayerTotal singleBankTotal
          exact Finset.sum_congr rfl fun i _ => by simp [c_src, splitTwoLayersEquiv, hj_ne.symm]
        constructor
        · intro h; exact ⟨h_jp ▸ h j_prev, h_j ▸ h j⟩
        · rintro ⟨hr, ha⟩ l
          by_cases h1 : l = j_prev
          · subst h1; rwa [h_jp]
          · by_cases h2 : l = j
            · subst h2; rwa [h_j]
            · have h_l : keepLayerTotal l c_src = singleBankTotal (c_bg ⟨l, h1, h2⟩) := by
                unfold keepLayerTotal singleBankTotal
                exact Finset.sum_congr rfl fun i _ => by simp [c_src, splitTwoLayersEquiv, h1, h2]
              rw [h_l]; exact hbg_P ⟨l, h1, h2⟩
      have hZ_eq : ∀ i : Fin M,
          siteOp (j, i) (counterZ N 4096) c₁ c_src =
          (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) r₁ r₂ *
            siteOp i (counterZ N 4096) a₁ a₂ := fun i => by
        rw [hc1_eq]; simp only [siteOp_apply, Matrix.one_apply, c_src, splitTwoLayersEquiv,
          Equiv.coe_fn_symm_mk, hj_ne.symm, ↓reduceDIte]
        have hiff : (∀ q : Fin T × Fin M, q ≠ (j, i) →
            (if h1 : q.1 = j_prev then r₁ q.2 else if h2 : q.1 = j then a₁ q.2 else c_bg ⟨q.1, h1, h2⟩ q.2) =
            (if h1 : q.1 = j_prev then r₂ q.2 else if h2 : q.1 = j then a₂ q.2 else c_bg ⟨q.1, h1, h2⟩ q.2)) ↔
            (r₁ = r₂ ∧ ∀ i' : Fin M, i' ≠ i → a₁ i' = a₂ i') := by
          constructor
          · intro h
            refine ⟨funext fun i' => ?_, fun i' hi' => ?_⟩
            · have := h (j_prev, i') (fun heq => hj_ne (congrArg Prod.fst heq))
              simpa using this
            · have := h (j, i') (fun heq => hi' (congrArg Prod.snd heq))
              simpa [hj_ne.symm] using this
          · rintro ⟨hr, ha⟩ ⟨l, i'⟩ hne
            by_cases h1 : l = j_prev
            · subst h1; simp [hr]
            · by_cases h2 : l = j
              · subst h2; simp [h1, ha i' (fun hi' => hne (by subst hi'; rfl))]
              · simp [h1, h2]
        by_cases h2 : r₁ = r₂
        · by_cases h3 : ∀ i' : Fin M, i' ≠ i → a₁ i' = a₂ i'
          · exact (ite_eq_left (hiff.mpr ⟨h2, h3⟩)).trans
              ((one_mul _).symm.trans (congrArg₂ (· * ·) (ite_eq_left h2).symm (ite_eq_left h3).symm))
          · exact (ite_eq_right (fun h => h3 (hiff.mp h).2)).trans
              ((mul_zero _).symm.trans (congrArg (_ * ·) (ite_eq_right h3).symm))
        · exact (ite_eq_right (fun h => h2 (hiff.mp h).1)).trans
            ((zero_mul _).symm.trans (congrArg (· * _) (ite_eq_right h2).symm))
      have hY_eq : ∀ i : Fin M,
          siteOp (j_prev, i) (counterY N 4096) c₁ c_src =
          siteOp i (counterY N 4096) r₁ r₂ *
            (1 : Matrix (Fin M → Fin (N + 1)) (Fin M → Fin (N + 1)) ℂ) a₁ a₂ := fun i => by
        rw [hc1_eq]; simp only [siteOp_apply, Matrix.one_apply, c_src, splitTwoLayersEquiv,
          Equiv.coe_fn_symm_mk, ↓reduceDIte]
        have hiff : (∀ q : Fin T × Fin M, q ≠ (j_prev, i) →
            (if h1 : q.1 = j_prev then r₁ q.2 else if h2 : q.1 = j then a₁ q.2 else c_bg ⟨q.1, h1, h2⟩ q.2) =
            (if h1 : q.1 = j_prev then r₂ q.2 else if h2 : q.1 = j then a₂ q.2 else c_bg ⟨q.1, h1, h2⟩ q.2)) ↔
            ((∀ i' : Fin M, i' ≠ i → r₁ i' = r₂ i') ∧ a₁ = a₂) := by
          constructor
          · intro h
            refine ⟨fun i' hi' => ?_, funext fun i' => ?_⟩
            · have := h (j_prev, i') (fun heq => hi' (congrArg Prod.snd heq))
              simpa using this
            · have := h (j, i') (fun heq => hj_ne.symm (congrArg Prod.fst heq))
              simpa [hj_ne.symm] using this
          · rintro ⟨hr, ha⟩ ⟨l, i'⟩ hne
            by_cases h1 : l = j_prev
            · subst h1; simp [hr i' (fun hi' => hne (by subst hi'; rfl))]
            · by_cases h2 : l = j
              · subst h2; simp [h1, ha]
              · simp [h1, h2]
        by_cases h2 : ∀ i' : Fin M, i' ≠ i → r₁ i' = r₂ i'
        · by_cases h3 : a₁ = a₂
          · exact (ite_eq_left (hiff.mpr ⟨h2, h3⟩)).trans
              ((mul_one _).symm.trans (congrArg₂ (· * ·) (ite_eq_left h2).symm (ite_eq_left h3).symm))
          · exact (ite_eq_right (fun h => h3 (hiff.mp h).2)).trans
              ((mul_zero _).symm.trans (congrArg (_ * ·) (ite_eq_right h3).symm))
        · exact (ite_eq_right (fun h => h2 (hiff.mp h).1)).trans
            ((zero_mul _).symm.trans (congrArg (· * _) (ite_eq_right h2).symm))
      have hceq : (c₁ = c_src) ↔ (r₁ = r₂ ∧ a₁ = a₂) := by
        rw [hc1_eq]; dsimp only [c_src]
        constructor
        · intro h
          have := congrArg (splitTwoLayersEquiv j_prev j hj_ne) h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          exact Prod.mk.inj (congrArg Prod.fst this)
        · rintro ⟨rfl, rfl⟩; rfl
      have hjk : j.val = k := rfl
      have hjprev_eq : (⟨j.val - 1, by omega⟩ : Fin T) = j_prev := Fin.ext rfl
      rw [twoLayerLocalProjH_mat_eq, keepPulseHRefProj_mat_eq, q2Proj_mul_apply]
      simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul, hQ_c1, hQ_src]
      by_cases q1 : singleBankTotal r₁ < P <;> by_cases q2 : singleBankTotal a₁ < P <;>
        by_cases q3 : singleBankTotal r₂ < P <;> by_cases q4 : singleBankTotal a₂ < P
      · simp only [q1, q2, q3, q4, and_self, ↓reduceIte, mul_one, one_mul,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, hjk, hk_pos, ↓reduceDIte]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hjprev_eq, hZ_eq i, hY_eq i]
          simp only [Matrix.one_apply]
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : r₁ = r₂ ∧ a₁ = a₂
          · simp only [h, hceq.mpr h, and_self, ↓reduceIte]
          · rw [ite_of_false h, ite_of_false (mt hceq.mp h)]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
      · simp [q1, q2, q3, q4]
    · have hL0 :
          (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            (if x₁ = q.1 ∧ c₁ = (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)
              then (1 : ℂ) else 0) *
            (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S true β_val).mat q (x₂, (r₂, a₂))) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          have hne : c₁ ≠ (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg) := fun h => by
            apply hmatch; rw [h, Equiv.apply_symm_apply]
          simp [hne]
      rw [hL0]; symm
      have hex : ∃ (l : {l : Fin T // l ≠ j_prev ∧ l ≠ j}) (i : Fin M), c₁ (l.1, i) ≠ c_bg l i := by
        by_contra h; push Not at h
        exact hmatch (funext fun l => funext fun i => h l i)
      rcases hex with ⟨⟨l, hl1, hl2⟩, i_bad, hi_bad⟩
      have hne_c : c₁ ≠ c_src := fun h => by
        have := congrFun h (l, i_bad); simp [c_src, splitTwoLayersEquiv, hl1, hl2] at this
        exact hi_bad this
      have hjk : j.val = k := rfl
      have hjprev_eq : (⟨j.val - 1, by omega⟩ : Fin T) = j_prev := Fin.ext rfl
      rw [keepPulseHRefProj_mat_eq]
      simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Matrix.add_apply, Matrix.one_apply, hjk, hk_pos, ↓reduceDIte]
      have hsite0 : ∀ i : Fin M,
          (siteOp (j, i) (counterZ N 4096) c₁ c_src +
           siteOp (j_prev, i) (counterY N 4096) c₁ c_src) = 0 := fun i => by
        simp only [siteOp_apply]
        have hn1 : ¬ ∀ q : Fin T × Fin M, q ≠ (j, i) → c₁ q = c_src q := fun h => by
          have := h (l, i_bad) (fun heq => hl2 (congrArg Prod.fst heq))
          simp [c_src, splitTwoLayersEquiv, hl1, hl2] at this; exact hi_bad this
        have hn2 : ¬ ∀ q : Fin T × Fin M, q ≠ (j_prev, i) → c₁ q = c_src q := fun h => by
          have := h (l, i_bad) (fun heq => hl1 (congrArg Prod.fst heq))
          simp [c_src, splitTwoLayersEquiv, hl1, hl2] at this; exact hi_bad this
        rw [ite_of_false hn1, ite_of_false hn2, add_zero]
      have hsum0 : (∑ i : Fin M, (batchAvgA B S i).mat x₁.1 x₂.1 * (if x₁.2 = x₂.2 then (1 : ℂ) else 0) *
          (siteOp (j, i) (counterZ N 4096) c₁ c_src +
            siteOp ((⟨k - 1, by omega⟩ : Fin T), i) (counterY N 4096) c₁ c_src)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hjprev_eq, hsite0 i, mul_zero]
      simp only [hsum0, smul_zero, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self, zero_mul]
  refine ⟨?_, ?_⟩
  · intro c_bg hbg_P x₁ x₂ r₁ a₁ r₂ a₂
    have h := congrFun₂ (hbgEmb_U c_bg hbg_P)
      (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg)) (x₂, (r₂, a₂))
    simp only [Matrix.mul_apply, bgEmb, Matrix.of_apply] at h
    have hL : (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
        (if x₁ = q.1 ∧ (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg) =
            (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg) then (1 : ℂ) else 0) *
          U_loc q (x₂, (r₂, a₂))) = U_loc (x₁, (r₁, a₁)) (x₂, (r₂, a₂)) := by
      rw [Finset.sum_eq_single (x₁, (r₁, a₁))]
      · simp
      · intro q _ hq
        have hne : ¬ (x₁ = q.1 ∧ (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg) =
            (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) := by
          rintro ⟨h1, h2⟩
          apply hq; ext1
          · exact h1.symm
          · have := (splitTwoLayersEquiv j_prev j hj_ne).symm.injective h2
            exact (congrArg Prod.fst this).symm
        rw [ite_of_false hne, zero_mul]
      · simp
    have hR : (∑ p : ((Fin B → d_reg) × ref) × KeepCnt T M N,
        U_T (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg)) p *
        if p.1 = x₂ ∧ p.2 = (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg) then (1 : ℂ) else 0) =
        U_T (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₁, a₁), c_bg))
            (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg)) := by
      rw [Finset.sum_eq_single (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg))]
      · simp
      · intro p _ hp
        have hne : ¬ (p.1 = x₂ ∧ p.2 = (splitTwoLayersEquiv j_prev j hj_ne).symm ((r₂, a₂), c_bg)) :=
          fun h => hp (Prod.ext h.1 h.2)
        simp [hne]
      · simp
    change _ = _ at h
    rw [hL, hR] at h
    exact h.symm
  · intro c_bg s₁ s₂ hs1 hs2
    let Pbg : Matrix (((Fin B → d_reg) × ref) × KeepCnt T M N)
                     (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ :=
      Matrix.diagonal fun s => if (splitTwoLayersEquiv j_prev j hj_ne s.2).2 = c_bg then (1 : ℂ) else 0
    have hPbg_H : Pbg * (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β_val).mat =
        (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j β_val).mat * Pbg := by
      have hjk : j.val = k := rfl
      have hjprev_eq : (⟨j.val - 1, by omega⟩ : Fin T) = j_prev := Fin.ext rfl
      ext u₁ u₂
      simp only [Pbg, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hu1 : (splitTwoLayersEquiv j_prev j hj_ne u₁.2).2 = c_bg <;>
        by_cases hu2 : (splitTwoLayersEquiv j_prev j hj_ne u₂.2).2 = c_bg
      · simp [hu1, hu2]
      · simp only [hu1, hu2, ↓reduceIte, one_mul, mul_zero]
        have hex : ∃ (l : {l : Fin T // l ≠ j_prev ∧ l ≠ j}) (i : Fin M), u₁.2 (l.1, i) ≠ u₂.2 (l.1, i) := by
          by_contra h; push Not at h
          apply hu2
          have heq12 : (splitTwoLayersEquiv j_prev j hj_ne u₂.2).2 = (splitTwoLayersEquiv j_prev j hj_ne u₁.2).2 :=
            funext fun l => funext fun i => (h l i).symm
          exact heq12.trans hu1
        rcases hex with ⟨⟨l, hl1, hl2⟩, i_bad, hi_bad⟩
        have hne_c : u₁.2 ≠ u₂.2 := fun h => hi_bad (congrFun h (l, i_bad))
        rw [keepPulseHRefProj_mat_eq]
        simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.add_apply, Matrix.one_apply, hjk, hk_pos, ↓reduceDIte]
        have hsite0 : ∀ i : Fin M,
            siteOp (j, i) (counterZ N 4096) u₁.2 u₂.2 +
            siteOp (j_prev, i) (counterY N 4096) u₁.2 u₂.2 = 0 := fun i => by
          simp only [siteOp_apply]
          have hn1 : ¬ ∀ q : Fin T × Fin M, q ≠ (j, i) → u₁.2 q = u₂.2 q :=
            fun h => hi_bad (h (l, i_bad) (fun heq => hl2 (congrArg Prod.fst heq)))
          have hn2 : ¬ ∀ q : Fin T × Fin M, q ≠ (j_prev, i) → u₁.2 q = u₂.2 q :=
            fun h => hi_bad (h (l, i_bad) (fun heq => hl1 (congrArg Prod.fst heq)))
          rw [ite_of_false hn1, ite_of_false hn2, add_zero]
        have hsum0 : (∑ i : Fin M, (batchAvgA B S i).mat u₁.1.1 u₂.1.1 * (if u₁.1.2 = u₂.1.2 then (1 : ℂ) else 0) *
            (siteOp (j, i) (counterZ N 4096) u₁.2 u₂.2 +
              siteOp ((⟨k - 1, by omega⟩ : Fin T), i) (counterY N 4096) u₁.2 u₂.2)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hjprev_eq, hsite0 i, mul_zero]
        simp only [hsum0, smul_zero, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self, zero_mul]
      · simp only [hu1, hu2, ↓reduceIte, zero_mul, mul_one]; symm
        have hex : ∃ (l : {l : Fin T // l ≠ j_prev ∧ l ≠ j}) (i : Fin M), u₁.2 (l.1, i) ≠ u₂.2 (l.1, i) := by
          by_contra h; push Not at h
          apply hu1
          have heq12 : (splitTwoLayersEquiv j_prev j hj_ne u₁.2).2 = (splitTwoLayersEquiv j_prev j hj_ne u₂.2).2 :=
            funext fun l => funext fun i => h l i
          exact heq12.trans hu2
        rcases hex with ⟨⟨l, hl1, hl2⟩, i_bad, hi_bad⟩
        have hne_c : u₁.2 ≠ u₂.2 := fun h => hi_bad (congrFun h (l, i_bad))
        rw [keepPulseHRefProj_mat_eq]
        simp only [projAllLayersLt, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Matrix.add_apply, Matrix.one_apply, hjk, hk_pos, ↓reduceDIte]
        have hsite0 : ∀ i : Fin M,
            siteOp (j, i) (counterZ N 4096) u₁.2 u₂.2 +
            siteOp (j_prev, i) (counterY N 4096) u₁.2 u₂.2 = 0 := fun i => by
          simp only [siteOp_apply]
          have hn1 : ¬ ∀ q : Fin T × Fin M, q ≠ (j, i) → u₁.2 q = u₂.2 q :=
            fun h => hi_bad (h (l, i_bad) (fun heq => hl2 (congrArg Prod.fst heq)))
          have hn2 : ¬ ∀ q : Fin T × Fin M, q ≠ (j_prev, i) → u₁.2 q = u₂.2 q :=
            fun h => hi_bad (h (l, i_bad) (fun heq => hl1 (congrArg Prod.fst heq)))
          rw [ite_of_false hn1, ite_of_false hn2, add_zero]
        have hsum0 : (∑ i : Fin M, (batchAvgA B S i).mat u₁.1.1 u₂.1.1 * (if u₁.1.2 = u₂.1.2 then (1 : ℂ) else 0) *
            (siteOp (j, i) (counterZ N 4096) u₁.2 u₂.2 +
              siteOp ((⟨k - 1, by omega⟩ : Fin T), i) (counterY N 4096) u₁.2 u₂.2)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hjprev_eq, hsite0 i, mul_zero]
        simp only [hsum0, smul_zero, hne_c, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self, zero_mul]
      · simp [hu1, hu2]
    have hPbg_U := unitaryEvol_intertwine _ _ Pbg hPbg_H t_val
    have h := congrFun₂ hPbg_U s₁ s₂
    simp only [Pbg, Matrix.diagonal_mul, Matrix.mul_diagonal, hs1, hs2, ↓reduceIte, one_mul, mul_zero] at h
    exact h

private lemma twoBank_stepC_succ (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hP : 0 < P) (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) (k : ℕ) (hk_pos : 0 < k) (hkT : k + 1 ≤ T) :
    let j : Fin T := ⟨k, hkT⟩
    let j_prev : Fin T := ⟨k - 1, by omega⟩
    let U_loc := unitaryEvol (twoLayerLocalProjH B (P := P) (N := N) (ref := ref) S true (β k)) (t k)
    let U_T := unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β k)) (t k)
    let ρ_T_prev := projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k (Nat.le_of_succ_le hkT)
    let σ_succ : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                        (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
      Matrix.of fun p q =>
        partialTraceOtherLayersMat j_prev ρ_T_prev.m (p.1, p.2.1) (q.1, q.2.1) *
          (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
    partialTraceRetiringMat (U_loc * σ_succ * U_locᴴ) =
      partialTraceOtherLayersMat j (U_T * ρ_T_prev.m * U_Tᴴ) := by
  intro j j_prev U_loc U_T ρ_T_prev σ_succ
  have hj_ne : j_prev ≠ j := fun h => by
    have := congrArg Fin.val h; dsimp [j_prev, j] at this; omega
  obtain ⟨hUT_entry, hbg_proj⟩ := twoBank_bgEmb_intertwine B (P := P) (N := N) (ref := ref) S k hk_pos hkT (β k) (t k)
  let eOther : ({l : Fin T // l ≠ j} → (Fin M → Fin (N + 1))) ≃
      (Fin M → Fin (N + 1)) × ({l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1))) :=
    { toFun := fun f => (f ⟨j_prev, hj_ne⟩, fun l => f ⟨l.1, l.2.2⟩)
      invFun := fun p l => if h : l.1 = j_prev then p.1 else p.2 ⟨l.1, h, l.2⟩
      left_inv := fun f => by
        funext ⟨l, hl⟩; by_cases h : l = j_prev
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨r, bg⟩ => by
        ext1
        · simp
        · funext ⟨l, h1, h2⟩; simp [h1] }
  let eOtherPrev : ({l : Fin T // l ≠ j_prev} → (Fin M → Fin (N + 1))) ≃
      (Fin M → Fin (N + 1)) × ({l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1))) :=
    { toFun := fun f => (f ⟨j, hj_ne.symm⟩, fun l => f ⟨l.1, l.2.1⟩)
      invFun := fun p l => if h : l.1 = j then p.1 else p.2 ⟨l.1, l.2, h⟩
      left_inv := fun f => by
        funext ⟨l, hl⟩; by_cases h : l = j
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, bg⟩ => by
        ext1
        · simp
        · funext ⟨l, h1, h2⟩; simp [h2] }
  ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
  simp only [partialTraceRetiringMat, partialTraceOtherLayersMat, Matrix.of_apply]
  rw [← Equiv.sum_comp eOther.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hσ_expand : ∀ (p q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))),
      σ_succ p q = ∑ c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)),
        ρ_T_prev.m
          (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
          (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) := by
    intro ⟨y₁, u₁, v₁⟩ ⟨y₂, u₂, v₂⟩
    simp only [σ_succ, Matrix.of_apply, partialTraceOtherLayersMat]
    rw [← Equiv.sum_comp eOtherPrev.symm, Fintype.sum_prod_type]
    by_cases hv : v₁ = 0 ∧ v₂ = 0
    · rcases hv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (0 : Fin M → Fin (N + 1))]
      · refine Finset.sum_congr rfl fun c_bg _ => ?_
        have hmk1 : (fun li : Fin T × Fin M =>
            if h : li.1 = j_prev then u₁ li.2 else (eOtherPrev.symm (0, c_bg)) ⟨li.1, h⟩ li.2) =
            (splitTwoLayersEquiv j_prev j hj_ne).symm ((u₁, 0), c_bg) := by
          funext ⟨l, i⟩
          by_cases h1 : l = j_prev
          · subst h1; simp [splitTwoLayersEquiv]
          · by_cases h2 : l = j
            · subst h2; simp [splitTwoLayersEquiv, eOtherPrev, h1]
            · simp [splitTwoLayersEquiv, eOtherPrev, h1, h2]
        have hmk2 : (fun li : Fin T × Fin M =>
            if h : li.1 = j_prev then u₂ li.2 else (eOtherPrev.symm (0, c_bg)) ⟨li.1, h⟩ li.2) =
            (splitTwoLayersEquiv j_prev j hj_ne).symm ((u₂, 0), c_bg) := by
          funext ⟨l, i⟩
          by_cases h1 : l = j_prev
          · subst h1; simp [splitTwoLayersEquiv]
          · by_cases h2 : l = j
            · subst h2; simp [splitTwoLayersEquiv, eOtherPrev, h1]
            · simp [splitTwoLayersEquiv, eOtherPrev, h1, h2]
        rw [hmk1, hmk2]
      · intro v _ hv0
        refine Finset.sum_eq_zero fun c_bg _ => ?_
        have hex : ∃ i : Fin M, v i ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        rcases hex with ⟨i, hi⟩
        apply projectedTLayerState_support B hP S β t ρ_DR k (Nat.le_of_succ_le hkT)
        refine Or.inr (Or.inl ⟨j, le_rfl, i, ?_⟩)
        simp [eOtherPrev, hj_ne.symm, hi]
      · simp
    · simp only [hv, ↓reduceIte, mul_zero]; symm
      refine Finset.sum_eq_zero fun c_bg _ => ?_
      apply projectedTLayerState_support B hP S β t ρ_DR k (Nat.le_of_succ_le hkT)
      by_cases hv1 : v₁ = 0
      · have hv2 : v₂ ≠ 0 := fun h => hv ⟨hv1, h⟩
        have hex : ∃ i : Fin M, v₂ i ≠ 0 := by by_contra h; push Not at h; exact hv2 (funext h)
        rcases hex with ⟨i, hi⟩
        exact Or.inr (Or.inr (Or.inr ⟨j, le_rfl, i, by simpa [splitTwoLayersEquiv, hj_ne.symm] using hi⟩))
      · have hex : ∃ i : Fin M, v₁ i ≠ 0 := by by_contra h; push Not at h; exact hv1 (funext h)
        rcases hex with ⟨i, hi⟩
        exact Or.inr (Or.inl ⟨j, le_rfl, i, by simpa [splitTwoLayersEquiv, hj_ne.symm] using hi⟩)
  have hLHS_bg :
      (U_loc * σ_succ * U_locᴴ) (x₁, (r, a₁)) (x₂, (r, a₂)) =
      ∑ c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)),
        ∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
          ∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            U_loc (x₁, (r, a₁)) p *
              ρ_T_prev.m
                (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
                (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) *
              star (U_loc (x₂, (r, a₂)) q) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hσ_expand, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
        ∑ c_bg : {l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)),
          ∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            U_loc (x₁, (r, a₁)) p *
              ρ_T_prev.m
                (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
                (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) *
              star (U_loc (x₂, (r, a₂)) q)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [hLHS_bg]
  refine Finset.sum_congr rfl fun c_bg _ => ?_
  have hmk_eq : ∀ a : Fin M → Fin (N + 1),
      (fun li : Fin T × Fin M => if h : li.1 = j then a li.2 else (eOther.symm (r, c_bg)) ⟨li.1, h⟩ li.2) =
      (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a), c_bg) := fun a => by
    funext ⟨l, i⟩
    by_cases h1 : l = j_prev
    · subst h1; simp [splitTwoLayersEquiv, eOther, hj_ne]
    · by_cases h2 : l = j
      · subst h2; simp [splitTwoLayersEquiv, h1]
      · simp [splitTwoLayersEquiv, eOther, h1, h2]
  rw [hmk_eq a₁, hmk_eq a₂]
  by_cases hbg_P : ∀ l, singleBankTotal (c_bg l) < P
  · symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    let eFull : (((Fin B → d_reg) × ref) × KeepCnt T M N) ≃
        ((((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ×
          ({l : Fin T // l ≠ j_prev ∧ l ≠ j} → (Fin M → Fin (N + 1)))) :=
      { toFun := fun s => ((s.1, (splitTwoLayersEquiv j_prev j hj_ne s.2).1),
          (splitTwoLayersEquiv j_prev j hj_ne s.2).2)
        invFun := fun t => (t.1.1, (splitTwoLayersEquiv j_prev j hj_ne).symm (t.1.2, t.2))
        left_inv := fun ⟨x, c⟩ => Prod.ext rfl ((splitTwoLayersEquiv j_prev j hj_ne).symm_apply_apply c)
        right_inv := fun ⟨⟨x, ra⟩, bg⟩ => by
          dsimp only
          rw [(splitTwoLayersEquiv j_prev j hj_ne).apply_symm_apply (ra, bg)] }
    rw [← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c_bg]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Equiv.sum_comp eFull.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c_bg]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : U_T (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₁), c_bg)) (eFull.symm (p, c_bg)) =
            U_loc (x₁, (r, a₁)) p := hUT_entry c_bg hbg_P x₁ p.1 r a₁ p.2.1 p.2.2
        have h2 : U_T (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₂), c_bg)) (eFull.symm (q, c_bg)) =
            U_loc (x₂, (r, a₂)) q := hUT_entry c_bg hbg_P x₂ q.1 r a₂ q.2.1 q.2.2
        have h3 : ρ_T_prev.m (eFull.symm (p, c_bg)) (eFull.symm (q, c_bg)) =
            ρ_T_prev.m (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
              (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) := rfl
        exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h3) (congrArg star h2)
      · intro bg' _ hne_bg
        refine Finset.sum_eq_zero fun p _ => ?_
        have hU0 : U_T (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₁), c_bg)) (eFull.symm (p, bg')) = 0 :=
          hbg_proj c_bg _ _
            (by change ((splitTwoLayersEquiv j_prev j hj_ne) ((splitTwoLayersEquiv j_prev j hj_ne).symm _)).2 = _;
                rw [Equiv.apply_symm_apply])
            (by change ((splitTwoLayersEquiv j_prev j hj_ne) ((splitTwoLayersEquiv j_prev j hj_ne).symm _)).2 ≠ _;
                rw [Equiv.apply_symm_apply]; exact hne_bg)
        exact mul_eq_zero_of_left hU0 _
      · simp
    · intro bg' _ hne_bg
      refine Finset.sum_eq_zero fun q _ => ?_
      have h0 : U_T (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₂), c_bg)) (eFull.symm (q, bg')) = 0 :=
        hbg_proj c_bg _ _
          (by change ((splitTwoLayersEquiv j_prev j hj_ne) ((splitTwoLayersEquiv j_prev j hj_ne).symm _)).2 = _;
              rw [Equiv.apply_symm_apply])
          (by change ((splitTwoLayersEquiv j_prev j hj_ne) ((splitTwoLayersEquiv j_prev j hj_ne).symm _)).2 ≠ _;
              rw [Equiv.apply_symm_apply]; exact hne_bg)
      exact mul_eq_zero_of_right _ (by rw [h0, star_zero])
    · simp
  · push Not at hbg_P; rcases hbg_P with ⟨⟨l, hl1, hl2⟩, hlP⟩
    have hL0 :
        (∑ q : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
          ∑ p : ((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))),
            U_loc (x₁, (r, a₁)) p *
              ρ_T_prev.m
                (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
                (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg)) *
              star (U_loc (x₂, (r, a₂)) q)) = 0 :=
      Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => by
        have h0 := projectedTLayerState_support B hP S β t ρ_DR k (Nat.le_of_succ_le hkT)
          (p.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((p.2.1, p.2.2), c_bg))
          (q.1, (splitTwoLayersEquiv j_prev j hj_ne).symm ((q.2.1, q.2.2), c_bg))
          (Or.inl ⟨l, by simpa [keepLayerTotal, singleBankTotal, splitTwoLayersEquiv, hl1, hl2] using hlP⟩)
        rw [h0, mul_zero, zero_mul]
    have hR0 : (U_T * ρ_T_prev.m * U_Tᴴ)
        (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₁), c_bg))
        (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₂), c_bg)) = 0 := by
      have h0 := projectedTLayerState_support B hP S β t ρ_DR (k + 1) hkT
        (x₁, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₁), c_bg))
        (x₂, (splitTwoLayersEquiv j_prev j hj_ne).symm ((r, a₂), c_bg))
        (Or.inl ⟨l, by simpa [keepLayerTotal, singleBankTotal, splitTwoLayersEquiv, hl1, hl2] using hlP⟩)
      simpa [projectedTLayerState, mstateConj_m, U_T, ρ_T_prev] using h0
    rw [hL0, hR0]

/-- **Exact 2-Bank Equivalence Theorem (`twoBankRunState_eq_projected_partialTrace`):**
    For EVERY `k` (`1 ≤ k ≤ T`), EVERY sequence of distinct pulse parameters `(β_j, t_j)`,
    and EVERY initial `(data × ref)` density matrix `ρ_DR` (including maximally entangled states!),
    iterating the 2-bank discard-retire-reset compressed channel `twoBankRunState` (using ONLY
    `2 * (M + P)` counter qubits!) yields the **EXACT** embedded partial trace of the deferred
    `T`-layer projected evolution `projectedTLayerState` onto `(data × ref) × layer_{k-1}`! -/
theorem twoBankRunState_eq_projected_partialTrace (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref)) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T),
      let j : Fin T := ⟨k - 1, by omega⟩
      let E := liftEmbedBank (d_X := (Fin B → d_reg) × ref) M P N
      (twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k).m =
        E * partialTraceOtherLayersMat j
            (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m * Eᴴ := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
      intro _ hkT
      dsimp only [Nat.add_sub_cancel]
      set j : Fin T := ⟨k, hkT⟩
      set E := liftEmbedBank (d_X := (Fin B → d_reg) × ref) M P N
      set U_2 := unitaryEvol (twoBankPulseHRef B (P := P) (N := N) (ref := ref) S (decide (0 < k)) (β k)) (t k)
      set U_T := unitaryEvol (keepPulseHRefProj B (P := P) (N := N) (ref := ref) S j (β k)) (t k)
      set ρ_T_prev := projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k (Nat.le_of_succ_le hkT)
      set ρ_2_prev := twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k
      change partialTraceRetiringMat (U_2 * (appendActiveBank ρ_2_prev (zeroBankKet M P)).m * U_2ᴴ) =
        E * partialTraceOtherLayersMat j (U_T * ρ_T_prev.m * U_Tᴴ) * Eᴴ
      by_cases hk0 : k = 0
      · subst hk0
        let σ0 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                        (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
          Matrix.of fun p q =>
            ρ_DR.m p.1 q.1 * (if p.2.1 = 0 ∧ q.2.1 = 0 then 1 else 0) * (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
        have hQ2_σ :
            let Q1 := projLt (singleBankTotal (M := M) (N := N)) P
            let Q2 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                            (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
              (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (Q1 ⊗ₖ Q1)
            Q2 * σ0 * Q2 = σ0 := by
          intro Q1 Q2
          ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
          rw [q2Proj_mul_apply]
          by_cases hgood : singleBankTotal r₁ < P ∧ singleBankTotal a₁ < P ∧
              singleBankTotal r₂ < P ∧ singleBankTotal a₂ < P
          · simp [hgood]
          · simp only [hgood, ↓reduceIte, σ0, Matrix.of_apply]; symm
            by_cases h0 : r₁ = 0 ∧ r₂ = 0 ∧ a₁ = 0 ∧ a₂ = 0
            · exfalso; rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
              exact hgood ⟨by simpa [singleBankTotal] using hP, by simpa [singleBankTotal] using hP,
                by simpa [singleBankTotal] using hP, by simpa [singleBankTotal] using hP⟩
            · by_cases h1 : r₁ = 0 ∧ r₂ = 0 <;> by_cases h2 : a₁ = 0 ∧ a₂ = 0 <;> simp_all
        have hA := twoBank_stepA_zero (M := M) (N := N) hP ρ_DR
        have hB := twoBank_stepB B (P := P) (N := N) (ref := ref) S false (β 0) (t 0) σ0 hQ2_σ
        have hC := twoBank_stepC_zero B (P := P) (N := N) (ref := ref) hP S β t ρ_DR hkT
        dsimp only at hA hB hC
        have hdec : decide (0 < 0) = false := rfl
        dsimp only [ρ_2_prev, twoBankRunState, U_2]
        rw [hdec, hA, hB, hC]
      · have hk_pos : 0 < k := by omega
        have hdec : decide (0 < k) = true := decide_eq_true hk_pos
        have hprev := ih hk_pos (Nat.le_of_succ_le hkT)
        dsimp only at hprev
        let j_prev : Fin T := ⟨k - 1, by omega⟩
        let σ_succ : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                            (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
          Matrix.of fun p q =>
            partialTraceOtherLayersMat j_prev ρ_T_prev.m (p.1, p.2.1) (q.1, q.2.1) *
              (if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0)
        have hQ2_σ :
            let Q1 := projLt (singleBankTotal (M := M) (N := N)) P
            let Q2 : Matrix (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1))))
                            (((Fin B → d_reg) × ref) × ((Fin M → Fin (N + 1)) × (Fin M → Fin (N + 1)))) ℂ :=
              (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ (Q1 ⊗ₖ Q1)
            Q2 * σ_succ * Q2 = σ_succ := by
          intro Q1 Q2
          ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
          rw [q2Proj_mul_apply]
          by_cases hgood : singleBankTotal r₁ < P ∧ singleBankTotal a₁ < P ∧
              singleBankTotal r₂ < P ∧ singleBankTotal a₂ < P
          · simp [hgood]
          · simp only [hgood, ↓reduceIte, σ_succ, Matrix.of_apply]; symm
            by_cases ha0 : a₁ = 0 ∧ a₂ = 0
            · rcases ha0 with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte, mul_one]
              have hbad_r : P ≤ singleBankTotal r₁ ∨ P ≤ singleBankTotal r₂ := by
                have haP : singleBankTotal (0 : Fin M → Fin (N + 1)) < P := by simpa [singleBankTotal] using hP
                by_contra h; push Not at h; exact hgood ⟨h.1, haP, h.2, haP⟩
              unfold partialTraceOtherLayersMat; simp only [Matrix.of_apply]
              refine Finset.sum_eq_zero fun c_other _ => ?_
              apply projectedTLayerState_support B hP S β t ρ_DR k (Nat.le_of_succ_le hkT)
              rcases hbad_r with hr1 | hr2
              · refine Or.inl ⟨j_prev, ?_⟩
                simpa [keepLayerTotal, singleBankTotal] using hr1
              · refine Or.inr (Or.inr (Or.inl ⟨j_prev, ?_⟩))
                simpa [keepLayerTotal, singleBankTotal] using hr2
            · simp [ha0]
        have hA := twoBank_stepA_succ hP ρ_2_prev (partialTraceOtherLayersMat j_prev ρ_T_prev.m) hprev
        have hB := twoBank_stepB B (P := P) (N := N) (ref := ref) S true (β k) (t k) σ_succ hQ2_σ
        have hC := twoBank_stepC_succ B (P := P) (N := N) (ref := ref) hP S β t ρ_DR k hk_pos hkT
        dsimp only at hA hB hC
        dsimp only [U_2]
        rw [hdec, hA, hB, hC]

/-! ### 2.4 Active-Bank Computational Readout POVM & Clean-Simulated 2-Bank Sequential Channel -/

/-- Projective computational-basis readout POVM on the live active `(M + P)`-bit compressed bank
    `BankBits M P`, decoding valid codes via `runReadoutCount` into `Fin M → Fin (N + 1)`
    (clamping invalid codes to `0`). -/
def compBankReadoutProj {M P N : ℕ} (m : Fin M → Fin (N + 1)) :
    Matrix (BankBits M P) (BankBits M P) ℂ :=
  Matrix.diagonal fun b : BankBits M P =>
    let decoded : Fin M → Fin (N + 1) := fun i =>
      if h : isValidRunCode M P N b ∧ runReadoutCount M P b i ≤ N then
        ⟨runReadoutCount M P b i, Nat.lt_succ_of_le h.2⟩
      else 0
    if decoded = m then (1 : ℂ) else 0

def compBankReadoutPOVM {d_X : Type} [Fintype d_X] [DecidableEq d_X] (M P N : ℕ) :
    POVM (Fin M → Fin (N + 1)) (d_X × BankBits M P) :=
  let M_of : (Fin M → Fin (N + 1)) → HermitianMat (d_X × BankBits M P) ℂ := fun m =>
    ⟨(1 : Matrix d_X d_X ℂ) ⊗ₖ compBankReadoutProj (P := P) m, by
      show ((1 : Matrix d_X d_X ℂ) ⊗ₖ compBankReadoutProj (P := P) m)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext b₁ b₂
      by_cases h : b₁ = b₂
      · subst h; simp only [Matrix.conjTranspose_apply, compBankReadoutProj, Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [Matrix.conjTranspose_apply, compBankReadoutProj, h, Ne.symm h]⟩
  { mats := M_of
    nonneg := fun m => by
      rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.one.kronecker ?_
      rw [compBankReadoutProj, Matrix.posSemidef_diagonal_iff]
      intro b; dsimp only; split_ifs <;> simp
    normalized := by
      apply Subtype.ext
      change (∑ m : Fin M → Fin (N + 1), M_of m).mat = (1 : HermitianMat (d_X × BankBits M P) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hterm : ∀ m : Fin M → Fin (N + 1),
          (M_of m).mat (x₁, b₁) (x₂, b₂) =
          (if x₁ = x₂ then (1 : ℂ) else 0) *
            (if b₁ = b₂ then
              (if (fun i => if h : isValidRunCode M P N b₁ ∧ runReadoutCount M P b₁ i ≤ N
                    then (⟨runReadoutCount M P b₁ i, Nat.lt_succ_of_le h.2⟩ : Fin (N + 1)) else 0) = m
               then 1 else 0)
             else 0) := fun m => by
        simp [M_of, Matrix.kroneckerMap_apply, Matrix.one_apply, compBankReadoutProj, Matrix.diagonal_apply]
      simp_rw [hterm]
      by_cases hb : b₁ = b₂
      · subst hb
        let d0 : Fin M → Fin (N + 1) := fun i =>
          if h : isValidRunCode M P N b₁ ∧ runReadoutCount M P b₁ i ≤ N
          then ⟨runReadoutCount M P b₁ i, Nat.lt_succ_of_le h.2⟩ else 0
        rw [Finset.sum_eq_single d0]
        · simp [d0]
        · intro m _ hm; simp [d0, Ne.symm hm]
        · simp
      · simp [hb] }

/-- Exact readout distribution equality: measuring `compBankReadoutPOVM` on `twoBankRunState`
    after `k` pulses (`1 ≤ k ≤ T`) yields the **EXACT SAME** distribution on `Fin M → Fin (N + 1)`
    as measuring `keepCountPOVM ⟨k - 1, _⟩` (lifted to `ref`) on `projectedTLayerState`! -/
theorem twoBankReadout_eq_projected_keepCountPOVM (B : ℕ) {M T N P : ℕ} {d_reg ref : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Fintype ref] [DecidableEq ref]
    (hP : 0 < P)
    (S : Fin M → HermitianMat d_reg ℂ) (β t : ℕ → ℝ)
    (ρ_DR : MState ((Fin B → d_reg) × ref))
    (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    let j : Fin T := ⟨k - 1, by omega⟩
    let M_proj : (Fin M → Fin (N + 1)) → HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ := fun m =>
      ⟨(1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j m, by
        show ((1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j m)ᴴ = _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; ext c₁ c₂
        by_cases h : c₁ = c₂
        · subst h; simp only [Matrix.conjTranspose_apply, keepCountProjMat, Matrix.diagonal_apply_eq]; split_ifs <;> simp
        · simp [Matrix.conjTranspose_apply, keepCountProjMat, h, Ne.symm h]⟩
    let Λ_proj : POVM (Fin M → Fin (N + 1)) (((Fin B → d_reg) × ref) × KeepCnt T M N) :=
      { mats := M_proj
        nonneg := fun m => by
          rw [HermitianMat.zero_le_iff]
          exact Matrix.PosSemidef.one.kronecker (by
            rw [keepCountProjMat, Matrix.posSemidef_diagonal_iff]; intro c; split_ifs <;> simp)
        normalized := by
          apply Subtype.ext
          change (∑ m : Fin M → Fin (N + 1), M_proj m).mat =
            (1 : HermitianMat (((Fin B → d_reg) × ref) × KeepCnt T M N) ℂ).mat
          rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
          ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
          rw [Matrix.sum_apply, Matrix.one_apply]
          have hterm : ∀ m : Fin M → Fin (N + 1),
              (M_proj m).mat (x₁, c₁) (x₂, c₂) =
              (if x₁ = x₂ then (1 : ℂ) else 0) *
                (if c₁ = c₂ then (if (fun i => c₁ (j, i)) = m then 1 else 0) else 0) := fun m => by
            simp [M_proj, Matrix.kroneckerMap_apply, Matrix.one_apply, keepCountProjMat, Matrix.diagonal_apply]
          simp_rw [hterm]
          by_cases hc : c₁ = c₂
          · subst hc
            rw [Finset.sum_eq_single (fun i => c₁ (j, i))]
            · simp
            · intro m _ hm; simp [Ne.symm hm]
            · simp
          · simp [hc] }
    (compBankReadoutPOVM (d_X := (Fin B → d_reg) × ref) M P N).measure
        (twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k) =
      Λ_proj.measure (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT) := by
  intro j M_proj Λ_proj
  have heq_state := twoBankRunState_eq_projected_partialTrace B (N := N) hP S β t ρ_DR k hk1 hkT
  dsimp only at heq_state
  ext m
  rw [povm_measure_eq_trace_re, povm_measure_eq_trace_re]
  congr 1
  change ((twoBankRunState B (P := P) (N := N) (ref := ref) S β t ρ_DR k).m *
      ((1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ compBankReadoutProj (P := P) m)).trace =
    ((projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m *
      ((1 : Matrix ((Fin B → d_reg) × ref) _ ℂ) ⊗ₖ keepCountProjMat (N := N) j m)).trace
  rw [heq_state]
  set E := liftEmbedBank (d_X := (Fin B → d_reg) × ref) M P N
  set P_j := partialTraceOtherLayersMat j
    (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m
  -- Use cyclicity of trace: `Tr(E * P_j * Eᴴ * (I ⊗ D_m)) = Tr(P_j * (Eᴴ * (I ⊗ D_m) * E))`!
  rw [Matrix.mul_assoc E P_j Eᴴ, Matrix.mul_assoc E, Matrix.trace_mul_comm E,
    Matrix.mul_assoc P_j]
  have hpull : Eᴴ * ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ compBankReadoutProj (P := P) m) * E =
      (1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun c : Fin M → Fin (N + 1) =>
          if singleBankTotal c < P ∧ c = m then (1 : ℂ) else 0) := by
    have hcomp_prod : (embedBank M P N)ᴴ * compBankReadoutProj (P := P) m * embedBank M P N =
        Matrix.diagonal (fun c : Fin M → Fin (N + 1) =>
          if singleBankTotal c < P ∧ c = m then (1 : ℂ) else 0) := by
      ext c₁ c₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedBank, Matrix.of_apply,
        compBankReadoutProj, Matrix.diagonal_apply]
      by_cases h1 : singleBankTotal c₁ < P
      · rw [Finset.sum_eq_single (runEncodeVec M P (fun i => (c₁ i).val))]
        · rw [Finset.sum_eq_single (runEncodeVec M P (fun i => (c₁ i).val))]
          · have hle : ∀ i : Fin M, (c₁ i).val ≤ N := fun i => Nat.le_of_lt_succ (c₁ i).isLt
            have hval : isValidRunCode M P N (runEncodeVec M P (fun i => (c₁ i).val)) = true :=
              isValidRunCode_runEncodeVec h1 hle
            have hdec : (fun i : Fin M =>
                if h : isValidRunCode M P N (runEncodeVec M P (fun i => (c₁ i).val)) ∧
                    runReadoutCount M P (runEncodeVec M P (fun i => (c₁ i).val)) i ≤ N
                then (⟨runReadoutCount M P (runEncodeVec M P (fun i => (c₁ i).val)) i, Nat.lt_succ_of_le h.2⟩ : Fin (N + 1))
                else 0) = c₁ := by
              funext i
              have hro := runReadoutCount_runEncodeVec (P := P) (fun k => (c₁ k).val) h1 i
              have hcond : isValidRunCode M P N (runEncodeVec M P (fun k => (c₁ k).val)) = true ∧
                  runReadoutCount M P (runEncodeVec M P (fun k => (c₁ k).val)) i ≤ N :=
                ⟨hval, by rw [hro]; exact hle i⟩
              simp only [hcond, and_self, ↓reduceDIte]
              ext; exact hro
            by_cases hc : c₁ = c₂
            · subst hc; simp [h1, hdec]
            · by_cases h2 : singleBankTotal c₂ < P
              · have hne : runEncodeVec M P (fun i => (c₁ i).val) ≠ runEncodeVec M P (fun i => (c₂ i).val) := fun h =>
                  hc (funext fun i => Fin.ext (congrFun (runEncodeVec_injective h1 h2 h) i))
                simp [h1, h2, hc, hne]
              · simp [h1, h2, hc]
          · intro b _ hb; simp [hb]
          · simp
        · intro b _ hb; refine mul_eq_zero_of_left (Finset.sum_eq_zero fun b' _ => ?_) _
          by_cases hbb : b' = b
          · subst hbb; simp [hb]
          · simp [hbb]
        · simp
      · by_cases hc : c₁ = c₂
        · subst hc; simp [h1]
        · simp [h1, hc]
    dsimp only [E, liftEmbedBank]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      rect_mul_kronecker_mul (1 : Matrix _ _ ℂ) (1 : Matrix _ _ ℂ),
      rect_mul_kronecker_mul ((1 : Matrix _ _ ℂ) * (1 : Matrix _ _ ℂ)) (1 : Matrix _ _ ℂ),
      Matrix.one_mul, Matrix.one_mul, hcomp_prod]
  have htr_lhs : (P_j * (Eᴴ * ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ compBankReadoutProj (P := P) m)) * E).trace =
      (P_j * ((1 : Matrix ((Fin B → d_reg) × ref) ((Fin B → d_reg) × ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun c : Fin M → Fin (N + 1) =>
          if singleBankTotal c < P ∧ c = m then (1 : ℂ) else 0))).trace := by
    rw [Matrix.mul_assoc P_j, hpull]
  rw [htr_lhs]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, P_j, partialTraceOtherLayersMat, Matrix.of_apply,
    keepCountProjMat]
  -- Evaluate LHS trace over `(x, c)` and RHS trace over `(x, cnt)` (reindexed via `splitOneLayerEquiv j`)!
  have hLHS :
      (∑ p : ((Fin B → d_reg) × ref) × (Fin M → Fin (N + 1)),
        ∑ q : ((Fin B → d_reg) × ref) × (Fin M → Fin (N + 1)),
          (∑ c_other : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)),
            (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m
              (p.1, fun li => if h : li.1 = j then p.2 li.2 else c_other ⟨li.1, h⟩ li.2)
              (q.1, fun li => if h : li.1 = j then q.2 li.2 else c_other ⟨li.1, h⟩ li.2)) *
          ((if q.1 = p.1 then (1 : ℂ) else 0) *
            if q.2 = p.2 then (if singleBankTotal q.2 < P ∧ q.2 = m then 1 else 0) else 0)) =
      ∑ x : (Fin B → d_reg) × ref, ∑ c_other : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)),
        if singleBankTotal m < P then
          (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m
            (x, (splitOneLayerEquiv j).symm (m, c_other))
            (x, (splitOneLayerEquiv j).symm (m, c_other))
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∀ c : Fin M → Fin (N + 1),
        (∑ q : ((Fin B → d_reg) × ref) × (Fin M → Fin (N + 1)),
          (∑ c_other : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)),
            (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m
              (x, fun li => if h : li.1 = j then c li.2 else c_other ⟨li.1, h⟩ li.2)
              (q.1, fun li => if h : li.1 = j then q.2 li.2 else c_other ⟨li.1, h⟩ li.2)) *
          ((if q.1 = x then (1 : ℂ) else 0) *
            if q.2 = c then (if singleBankTotal q.2 < P ∧ q.2 = m then 1 else 0) else 0)) =
        if c = m then
          ∑ c_other : {l : Fin T // l ≠ j} → (Fin M → Fin (N + 1)),
            if singleBankTotal m < P then
              (projectedTLayerState B (P := P) (N := N) (ref := ref) S β t ρ_DR k hkT).m
                (x, (splitOneLayerEquiv j).symm (m, c_other))
                (x, (splitOneLayerEquiv j).symm (m, c_other))
            else 0
        else 0 := fun c => by
      rw [Finset.sum_eq_single (x, c)]
      · by_cases hcm : c = m
        · subst hcm
          by_cases hmP : singleBankTotal c < P
          · simp [hmP, splitOneLayerEquiv]
          · simp [hmP]
        · simp [hcm]
      · intro q _ hq
        have hne : ¬ (q.1 = x ∧ q.2 = c) := fun h => hq (Prod.ext h.1 h.2)
        by_cases h1 : q.1 = x
        · have h2 : q.2 ≠ c := fun h2 => hne ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single m]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  rw [hLHS]
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (splitOneLayerEquiv j).symm, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun c_other _ => ?_
    rw [Finset.sum_eq_single (x, (splitOneLayerEquiv j).symm (m, c_other))]
    · have hproj_eq : (fun i : Fin M => (splitOneLayerEquiv j).symm (m, c_other) (j, i)) = m := by
        funext i; simp [splitOneLayerEquiv]
      simp only [↓reduceIte, hproj_eq, mul_one]
      by_cases hmP : singleBankTotal m < P
      · simp [hmP]
      · simp only [hmP, ↓reduceIte]
        apply projectedTLayerState_support B hP S β t ρ_DR k hkT
        refine Or.inl ⟨j, ?_⟩
        have htot : keepLayerTotal j ((splitOneLayerEquiv j).symm (m, c_other)) = singleBankTotal m := by
          unfold keepLayerTotal singleBankTotal
          refine Finset.sum_congr rfl fun i _ => by simp [splitOneLayerEquiv]
        dsimp only; omega
    · intro q _ hq
      by_cases h1 : q.1 = x
      · have h2 : q.2 ≠ (splitOneLayerEquiv j).symm (m, c_other) := fun h2 => hq (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun c_other _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = (x, (splitOneLayerEquiv j).symm (c, c_other))
    · subst hq
      have hproj_eq : (fun i : Fin M => (splitOneLayerEquiv j).symm (c, c_other) (j, i)) = c := by
        funext i; simp [splitOneLayerEquiv]
      simp [hproj_eq, hc]
    · by_cases h1 : q.1 = x
      · have h2' : q.2 ≠ (splitOneLayerEquiv j).symm (c, c_other) := fun h => hq (Prod.ext h1 h)
        simp [h1, h2']
      · simp [h1]
  · simp

/-! ### 2.5 Clean-Simulated 2-Bank Sequential Channel, Heisenberg POVM Pullback & TV Telescoping -/

/-- Lift a POVM `Λ` on `X × B_act` to `X × (B_ret × B_act)` by tensoring with `I_{B_ret}`
    (so measuring `liftPOVMRetiring Λ` on `ρ` equals measuring `Λ` on `partialTraceRetiring ρ`!). -/
def liftPOVMRetiring {Y X B_ret B_act : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (Λ : POVM Y (X × B_act)) : POVM Y (X × (B_ret × B_act)) :=
  let M_of : Y → HermitianMat (X × (B_ret × B_act)) ℂ := fun y =>
    ⟨Matrix.of fun p q => if p.2.1 = q.2.1 then (Λ.mats y).mat (p.1, p.2.2) (q.1, q.2.2) else 0, by
      show (Matrix.of fun p q : X × (B_ret × B_act) =>
        if p.2.1 = q.2.1 then (Λ.mats y).mat (p.1, p.2.2) (q.1, q.2.2) else 0)ᴴ = _
      ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [↓reduceIte]; exact congrFun₂ (Λ.mats y).H.eq (x₁, a₁) (x₂, a₂)
      · simp [hr, Ne.symm hr]⟩
  { mats := M_of
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(M_of y).H, fun v => ?_⟩
      have hsum : star v ⬝ᵥ (M_of y).mat *ᵥ v =
          ∑ r : B_ret,
            let vr : X × B_act → ℂ := fun p => v (p.1, (r, p.2))
            star vr ⬝ᵥ (Λ.mats y).mat *ᵥ vr := by
        change star v ⬝ᵥ (Matrix.of fun p q : X × (B_ret × B_act) =>
            if p.2.1 = q.2.1 then (Λ.mats y).mat (p.1, p.2.2) (q.1, q.2.2) else 0) *ᵥ v = _
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : X,
            (∑ ba : B_ret × B_act, star (v (x, ba)) *
              ∑ q : X × (B_ret × B_act), (if ba.1 = q.2.1 then (Λ.mats y).mat (x, ba.2) (q.1, q.2.2) else 0) * v q) =
            ∑ r : B_ret, ∑ a : B_act, star (v (x, (r, a))) *
              ∑ q : X × B_act, (Λ.mats y).mat (x, a) q * v (q.1, (r, q.2)) := fun x => by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
          · simp
          · intro r' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · simp
        rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [Fintype.sum_prod_type]
      rw [hsum]
      exact Finset.sum_nonneg fun r _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (Λ.nonneg y))).2 _
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, M_of y).mat = (1 : HermitianMat (X × (B_ret × B_act)) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hnorm : (∑ y : Y, (Λ.mats y).mat) = 1 := by
        rw [← HermitianMat.mat_finset_sum, Λ.normalized]; rfl
      ext ⟨x₁, r₁, a₁⟩ ⟨x₂, r₂, a₂⟩
      rw [Matrix.sum_apply, Matrix.one_apply]
      by_cases hr : r₁ = r₂
      · subst hr
        have h1 := congrFun₂ hnorm (x₁, a₁) (x₂, a₂)
        simp only [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq] at h1
        have h2 : (∑ y : Y, (M_of y).mat (x₁, r₁, a₁) (x₂, r₁, a₂)) =
            ∑ y : Y, (Λ.mats y).mat (x₁, a₁) (x₂, a₂) := by simp [M_of]
        rw [h2, h1]; simp [Prod.mk.injEq]
      · have h2 : (∑ y : Y, (M_of y).mat (x₁, r₁, a₁) (x₂, r₂, a₂)) = 0 := by simp [M_of, hr]
        rw [h2]; simp [hr, Prod.mk.injEq] }

lemma liftPOVMRetiring_measure {Y X B_ret B_act : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (Λ : POVM Y (X × B_act)) (ρ : MState (X × (B_ret × B_act))) :
    (liftPOVMRetiring (B_ret := B_ret) Λ).measure ρ = Λ.measure (partialTraceRetiring ρ) := by
  ext y
  rw [povm_measure_eq_trace_re, povm_measure_eq_trace_re]
  congr 1
  change (ρ.m * Matrix.of fun p q : X × (B_ret × B_act) =>
      if p.2.1 = q.2.1 then (Λ.mats y).mat (p.1, p.2.2) (q.1, q.2.2) else 0).trace =
    ((Matrix.of fun p q : X × B_act => ∑ r : B_ret, ρ.m (p.1, (r, p.2)) (q.1, (r, q.2))) * (Λ.mats y).mat).trace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hL : ∀ r : B_ret,
      (∑ q : X × (B_ret × B_act), ρ.m (x, (r, a)) q *
        if q.2.1 = r then (Λ.mats y).mat (q.1, q.2.2) (x, a) else 0) =
      ∑ q : X × B_act, ρ.m (x, (r, a)) (q.1, (r, q.2)) * (Λ.mats y).mat q (x, a) := fun r => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp
    · intro r' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  rw [Finset.sum_congr rfl fun r _ => hL r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]

/-- Pullback of a POVM `Λ` on `X × (B_ret × B_act)` along appending `ψ : Ket B_act` to `X × B_ret`. -/
def appendActivePullbackPOVM {Y X B_ret B_act : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (ψ : Ket B_act) (Λ : POVM Y (X × (B_ret × B_act))) : POVM Y (X × B_ret) :=
  ancillaUnitaryPullbackPOVM (1 : Matrix ((X × B_ret) × B_act) _ ℂ) (one_mem _) ψ
    (pullbackPOVM_equiv (Equiv.prodAssoc X B_ret B_act) Λ)

lemma appendActivePullbackPOVM_measure {Y X B_ret B_act : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (ψ : Ket B_act) (Λ : POVM Y (X × (B_ret × B_act))) (ρ : MState (X × B_ret)) :
    (appendActivePullbackPOVM ψ Λ).measure ρ = Λ.measure (appendActiveBank ρ ψ) := by
  unfold appendActivePullbackPOVM
  have hst_eq : ∀ p q : (X × B_ret) × B_act,
      (ρ ⊗ᴹ MState.pure ψ).m p q = (appendActiveBank ρ ψ).m (Equiv.prodAssoc X B_ret B_act p)
        (Equiv.prodAssoc X B_ret B_act q) := fun ⟨⟨x₁, r₁⟩, a₁⟩ ⟨⟨x₂, r₂⟩, a₂⟩ => rfl
  have h1conj : mstateConj (1 : Matrix ((X × B_ret) × B_act) _ ℂ) (one_mem _) (ρ ⊗ᴹ MState.pure ψ) =
      ρ ⊗ᴹ MState.pure ψ := by
    apply MState.ext_m; rw [mstateConj_m, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  ext y
  rw [ancillaUnitaryPullbackPOVM_measure, h1conj]
  exact congrFun (congrArg (fun d : ProbDistribution Y => fun z => (d z : ℝ))
    (pullbackPOVM_equiv_measure (Equiv.prodAssoc X B_ret B_act) Λ
      (ρ ⊗ᴹ MState.pure ψ) (appendActiveBank ρ ψ) hst_eq)) y

/-- Pullback of a POVM `Λ` on `X × B_act` through ONE clean-simulated 2-bank discard-retire-reset
    step with clean-workspace unitary `V ∈ U(W × (X × (B_ret × B_act)))`. -/
def cleanTwoBankStepPOVM {Y W X B_ret B_act : Type} [Fintype Y]
    [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype B_ret] [DecidableEq B_ret] [Fintype B_act] [DecidableEq B_act]
    (ψ : Ket B_act)
    (V : Matrix (W × (X × (B_ret × B_act))) (W × (X × (B_ret × B_act))) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (W × (X × (B_ret × B_act))) ℂ)
    (Λ : POVM Y (X × B_act)) : POVM Y (X × B_ret) :=
  appendActivePullbackPOVM ψ (cleanSimPOVM V hV (liftPOVMRetiring (B_ret := B_ret) Λ))

/-- Pullback of a POVM `Λ` on `X × B` through ONE ideal 2-bank discard-retire-reset step
    with unitary `U ∈ U(X × (B × B))`. -/
def idealTwoBankStepPOVM {Y X B_bank : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank)
    (U : Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ)
    (Λ : POVM Y (X × B_bank)) : POVM Y (X × B_bank) :=
  let M_of : Y → HermitianMat (X × (B_bank × B_bank)) ℂ := fun y =>
    ⟨Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat * U, by
      show (Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat * U)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).H.eq, Matrix.mul_assoc]⟩
  appendActivePullbackPOVM ψ
    { mats := M_of
      nonneg := fun y => by
        rw [HermitianMat.zero_le_iff]
        exact (HermitianMat.zero_le_iff.mp ((liftPOVMRetiring (B_ret := B_bank) Λ).nonneg y)).conjTranspose_mul_mul_same U
      normalized := by
        apply Subtype.ext
        change (∑ y : Y, M_of y).mat = (1 : HermitianMat (X × (B_bank × B_bank)) ℂ).mat
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
        have hsum : (∑ y : Y, (M_of y).mat) =
            Uᴴ * (∑ y : Y, ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat) * U := by
          calc (∑ y : Y, (M_of y).mat)
              = ∑ y : Y, Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat * U := rfl
            _ = (∑ y : Y, Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat) * U :=
                  (Finset.sum_mul _ _ _).symm
            _ = Uᴴ * (∑ y : Y, ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat) * U := by
                  rw [← Matrix.mul_sum]
        have hnorm : (∑ y : Y, ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat) = 1 := by
          rw [← HermitianMat.mat_finset_sum, (liftPOVMRetiring (B_ret := B_bank) Λ).normalized]; rfl
        rw [hsum, hnorm, Matrix.mul_one]
        exact (Matrix.mem_unitaryGroup_iff').mp hU }

lemma idealTwoBankStepPOVM_measure {Y X B_bank : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank)
    (U : Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ)
    (Λ : POVM Y (X × B_bank)) (ρ : MState (X × B_bank)) :
    (idealTwoBankStepPOVM ψ U hU Λ).measure ρ =
      Λ.measure (partialTraceRetiring (mstateConj U hU (appendActiveBank ρ ψ))) := by
  unfold idealTwoBankStepPOVM
  rw [appendActivePullbackPOVM_measure, ← liftPOVMRetiring_measure]
  ext y
  rw [povm_measure_eq_trace_re, povm_measure_eq_trace_re]
  congr 1
  change ((appendActiveBank ρ ψ).m * (Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat * U)).trace =
    ((U * (appendActiveBank ρ ψ).m * Uᴴ) * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat).trace
  calc ((appendActiveBank ρ ψ).m * (Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat * U)).trace
      = (((appendActiveBank ρ ψ).m * Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat) * U).trace := by
          simp only [Matrix.mul_assoc]
    _ = (U * ((appendActiveBank ρ ψ).m * Uᴴ * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat)).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((U * (appendActiveBank ρ ψ).m * Uᴴ) * ((liftPOVMRetiring (B_ret := B_bank) Λ).mats y).mat).trace := by
          simp only [Matrix.mul_assoc]

/-- Sequential Heisenberg pullback of a final POVM `Λ` through `k` clean-simulated 2-bank steps
    `V 0, ..., V (k - 1)` (applying step `0` first and step `k - 1` last before measuring `Λ`). -/
def cleanTwoBankSeqPOVM {Y W X B_bank : Type} [Fintype Y]
    [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank) :
    (k : ℕ) →
    (V : Fin k → Matrix (W × (X × (B_bank × B_bank))) (W × (X × (B_bank × B_bank))) ℂ) →
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup (W × (X × (B_bank × B_bank))) ℂ) →
    POVM Y (X × B_bank) → POVM Y (X × B_bank)
  | 0, _, _, Λ => Λ
  | k + 1, V, hV, Λ =>
      cleanTwoBankSeqPOVM ψ k (fun j => V j.castSucc) (fun j => hV j.castSucc)
        (cleanTwoBankStepPOVM ψ (V (Fin.last k)) (hV (Fin.last k)) Λ)

/-- Matching ideal sequential Heisenberg pullback through `k` ideal 2-bank steps `U 0, ..., U (k - 1)`. -/
def idealTwoBankSeqPOVM {Y X B_bank : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank) :
    (k : ℕ) →
    (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ) →
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ) →
    POVM Y (X × B_bank) → POVM Y (X × B_bank)
  | 0, _, _, Λ => Λ
  | k + 1, U, hU, Λ =>
      idealTwoBankSeqPOVM ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc)
        (idealTwoBankStepPOVM ψ (U (Fin.last k)) (hU (Fin.last k)) Λ)

/-- Forward Schrödinger evolution of `ρ` through `k` ideal 2-bank discard-retire-reset steps. -/
def idealTwoBankSeqState {X B_bank : Type}
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank) :
    (k : ℕ) →
    (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ) →
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ) →
    MState (X × B_bank) → MState (X × B_bank)
  | 0, _, _, ρ => ρ
  | k + 1, U, hU, ρ =>
      partialTraceRetiring (mstateConj (U (Fin.last k)) (hU (Fin.last k))
        (appendActiveBank (idealTwoBankSeqState ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) ρ) ψ))

lemma idealTwoBankSeqPOVM_measure {Y X B_bank : Type} [Fintype Y]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank) :
    ∀ (k : ℕ)
      (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
      (hU : ∀ j, U j ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ)
      (Λ : POVM Y (X × B_bank)) (ρ : MState (X × B_bank)),
      (idealTwoBankSeqPOVM ψ k U hU Λ).measure ρ =
        Λ.measure (idealTwoBankSeqState ψ k U hU ρ)
  | 0, _, _, _, _ => rfl
  | k + 1, U, hU, Λ, ρ => by
      simp only [idealTwoBankSeqPOVM, idealTwoBankSeqState]
      rw [idealTwoBankSeqPOVM_measure ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) _ ρ,
        idealTwoBankStepPOVM_measure]

/-- **5-Line Heisenberg-Pullback TV Telescoping for Clean-Simulated 2-Bank Channels:**
    Composes per-pulse clean-simulation errors `ξ_j` across ALL `k` sequential 2-bank
    discard-retire-reset pulses WITHOUT requiring trace-norm contractivity machinery! -/
theorem cleanTwoBankSeq_tvDist_le {Y W X B_bank : Type} [Fintype Y]
    [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype B_bank] [DecidableEq B_bank]
    (ψ : Ket B_bank) :
    ∀ (k : ℕ)
      (V : Fin k → Matrix (W × (X × (B_bank × B_bank))) (W × (X × (B_bank × B_bank))) ℂ)
      (hV : ∀ j, V j ∈ Matrix.unitaryGroup (W × (X × (B_bank × B_bank))) ℂ)
      (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
      (hU : ∀ j, U j ∈ Matrix.unitaryGroup (X × (B_bank × B_bank)) ℂ)
      (ξ : Fin k → ℝ), (∀ j, 0 ≤ ξ j) →
      (∀ (j : Fin k) (φ : EuclideanSpace ℂ (X × (B_bank × B_bank))), ‖φ‖ = 1 →
        let φ_in : EuclideanSpace ℂ (W × (X × (B_bank × B_bank))) :=
          WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)
        let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) (V j) φ_in
        let φ_i : EuclideanSpace ℂ (W × (X × (B_bank × B_bank))) :=
          WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) φ).ofLp p.2 else 0)
        ‖φ_c - φ_i‖ ≤ ξ j) →
      ∀ (Λ : POVM Y (X × B_bank)) (ρ : MState (X × B_bank)),
      tvDist ((cleanTwoBankSeqPOVM ψ k V hV Λ).measure ρ)
             ((idealTwoBankSeqPOVM ψ k U hU Λ).measure ρ) ≤ ∑ j : Fin k, ξ j
  | 0, _, _, _, _, _, _, _, Λ, ρ => by
      simp [cleanTwoBankSeqPOVM, idealTwoBankSeqPOVM, tvDist]
  | k + 1, V, hV, U, hU, ξ, hξ, herr, Λ, ρ => by
      rw [Fin.sum_univ_castSucc]
      set Λ_c := cleanTwoBankStepPOVM ψ (V (Fin.last k)) (hV (Fin.last k)) Λ
      set Λ_i := idealTwoBankStepPOVM ψ (U (Fin.last k)) (hU (Fin.last k)) Λ
      have htri := tvDist_triangle
        ((cleanTwoBankSeqPOVM ψ k (fun j => V j.castSucc) (fun j => hV j.castSucc) Λ_c).measure ρ)
        ((idealTwoBankSeqPOVM ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) Λ_c).measure ρ)
        ((idealTwoBankSeqPOVM ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) Λ_i).measure ρ)
      have h1 := cleanTwoBankSeq_tvDist_le ψ k
        (fun j => V j.castSucc) (fun j => hV j.castSucc)
        (fun j => U j.castSucc) (fun j => hU j.castSucc)
        (fun j => ξ j.castSucc) (fun j => hξ j.castSucc)
        (fun j => herr j.castSucc) Λ_c ρ
      have h2 : tvDist
          ((idealTwoBankSeqPOVM ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) Λ_c).measure ρ)
          ((idealTwoBankSeqPOVM ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) Λ_i).measure ρ) ≤
          ξ (Fin.last k) := by
        rw [idealTwoBankSeqPOVM_measure, idealTwoBankSeqPOVM_measure]
        set ρ_k := idealTwoBankSeqState ψ k (fun j => U j.castSucc) (fun j => hU j.castSucc) ρ
        dsimp only [Λ_c, Λ_i, cleanTwoBankStepPOVM]
        rw [appendActivePullbackPOVM_measure, idealTwoBankStepPOVM_measure, ← liftPOVMRetiring_measure]
        exact cleanSimPOVM_tvDist_le (V (Fin.last k)) (hV (Fin.last k)) (U (Fin.last k)) (hU (Fin.last k))
          (liftPOVMRetiring (B_ret := B_bank) Λ) (hξ (Fin.last k)) (herr (Fin.last k))
          (appendActiveBank ρ_k ψ)
      exact htri.trans (add_le_add h1 h2)

end TwoBankChannelAndEquivalence

end

end WUP.GeneralTomography
