import WUP.ADAPTGradients.RecycledCalAndL1
import WUP.GeneralTomography.CliffordTGadgets
import WUP.GeneralTomography.CompiledSubroutines
import WUP.GeneralTomography.CompiledMain2Realized

/-!
# Structural Clifford+T Reflections, Approximation-Oracle Inputs (`D5`), & Zero-Oracle Stage 2 Core
(`WUP.ADAPTGradients.StructuralL1Core`)

Independent core supporting `WUP.ADAPTGradients.StructuralL1` (closing **`GRAD` + `D5`**):

1. **Section 1 (100% Computable — Zero `noncomputable`):**
   - Zero-clean-ancilla Barenco dirty-ancilla multi-controlled Clifford+T circuits:
     `halfVWord`, `dirtyMcxWord` (`60 * (m + 2)` gates, `m + 1` dirty ancillas restored identically),
     `oneDirtyMcxWord` (`≤ 120 * k` gates, ONLY `1` dirty ancilla), and `mczPatternDirtyWord`
     (`≤ 132 * w + 16` gates, `0` ancillas for `w ≤ 3`, `1` dirty ancilla for `w ≥ 4`).
   - Explicit Clifford+T words `ctrlReflAllZeroWord`, `ctrlReflCleanBlockWord` on
     `stage1Qubits n a_H ≤ 2 * (n + 1) + a_H` (`= 2 ≤ 4` at R5 `n = 1, a_H = 0`), plus
     `stage2Copy2CtrlReflAllZeroWord` / `stage2Copy2CtrlReflCleanBlockWord` borrowing wire `0`
     of Copy 1 so two simultaneously live copies stay strictly within `2 * (n + 1) + a_H` qubits!
   - Computable approximation-oracle input interface `GradApproxOracleInput M B_tied w_in`,
     `approxInputUpperLamWord`, concrete `sqrt2Approx` / `invSqrt2Approx`, `d5ApproxInput`,
     and exact dyadic integer midpoint `peelingMidInt` for Stage 2 General tomography.
2. **Section 2 (Exact Clifford+T Reflection Semantics & Structural Allowed-Oracle Programs):**
   - Exact permutation and diagonal matrix equalities for `halfVWord`, `dirtyMcxWord`,
     `oneDirtyMcxWord`, `mczPatternDirtyWord`, `ctrlReflAllZeroWord`, `ctrlReflCleanBlockWord`,
     and `stage2Copy2CtrlReflAllZeroWord`.
   - `StructuralGradOracleStep n a_H ι`: replaces opaque `.knownUnitary (gateOps : ℕ)` with
     actual `.cliffordT (word : List (CliffordTGate (stage1Qubits n a_H)))` where
     `gateCount := word.length` structurally!
   - Structural programs `sPrepWProg`, `sCtrlReflUProg`, `sCtrlReflPProg`, `sCtrlReflPiProg`,
     `sCtrlReflWProg`, `sCtrlGroverProg`, `sCtrlGroverPowProg`, `sStage2CopyPrepProg` with exact
     unitary equivalence to `RecycledCalCore`, exact oracle counts, and structural gate bounds.
3. **Section 3 (Approximation-Oracle Error Transfer & Diagnostic `D5`):**
   - `GradApproxOracleInput.Valid`, `approx_upperLam_bounds`, `approx_A_le_four_beta_L`,
     `approx_early_exit_err_le`, `approx_stage1_stop_err_le`, `approx_stage2_scale_err_le`,
     `approx_stage2_tied_err_le`.
   - Concrete Diagnostic **`D5`** (`diagnostic_D5_irrational_sqrt2_witness`):
     `|+⟩` on 1 qubit, `H = √2 Z`, `λ = √2` (proved irrational), `Q = ![Y, Z]`, tied row
     `(1/√2, 0)` (proved irrational), proving exact residual `√2`, exact `HasDerivAt` `-√2`
     on `Y`, exact tied `HasDerivAt` `-1`, valid computable `d5ApproxInput`, and full error transfer.
4. **Section 4 (Discrete Gate Appending, Pauli-to-LocalGate Circuits, & Zero-Oracle Stage 2):**
   - `appendTiedTarget` & `appendTiedTarget_hasDerivAt` (`U(θ) = exp(-i (θ/2) Q_tied) U_ref`),
     `contTiedTarget_zeroH0_oneT_eq_appendTiedTarget`.
   - `pauliToLocalGateCircuit` & `liftFlagLocalGateCircuit` (`LocalGateCircuitDesc` with exact
     `zeroBlock` equalities, `0` paper-oracle calls).
   - `peelingMidAt_eq_div_pow` (exact `(2*J)`-bit dyadic integer output — NO exact real `Int.floor`!),
     `compiledFreshStageCosted_oracleCalls_zero`, `sharpRetainedStageCosted_oracleCalls_zero`, and
     `realized_general_tomo_zero_oracles` (BOTH retained & fresh Stage 2 protocols with
     `∀ τ, transcriptOracleCalls τ = 0`!).
-/

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

private lemma ite_true_of {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [h, ↓reduceIte]

private lemma ite_false_of {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [h, ↓reduceIte]

private lemma dite_true_of {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by simp only [h, ↓reduceDIte]

private lemma dite_false_of {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by simp only [h, ↓reduceDIte]

/-! ## Section 1 (100% Computable): Barenco Dirty-Ancilla Reflections, Approx Oracles & Dyadic Peeling -/

section ComputableStructuralCore

/-- Exact Barenco Lemma 7.2 half-V Toffoli ladder on `m + 3` controls `c`, `m + 1` dirty ancillas
    `d`, and target `t` (length `30 * (m + 2)` Clifford+T gates, `0` clean ancillas).
    Maps `t ↦ t ⊕ (c_{m+2} ∧ d_m)` and `d_j ↦ d_j ⊕ (c_0 ∧ ⋯ ∧ c_{j+1})` for all `j ≤ m`. -/
def halfVWord {N : ℕ} :
    (m : ℕ) → (c : Fin (m + 3) → Fin N) → (d : Fin (m + 1) → Fin N) → (t : Fin N) →
    (hc : ∀ i j, c i = c j → i = j) → (hd : ∀ i j, d i = d j → i = j) →
    (hcd : ∀ i j, c i ≠ d j) → (hct : ∀ i, c i ≠ t) → (hdt : ∀ j, d j ≠ t) →
    List (CliffordTGate N)
  | 0, c, d, t, hc, _, hcd, hct, hdt =>
      toffoliWord (c 0) (c 1) (d 0) (fun h => absurd (hc _ _ h) (by decide)) (hcd 0 0) (hcd 1 0) ++
      toffoliWord (c 2) (d 0) t (hcd 2 0) (hct 2) (hdt 0)
  | m + 1, c, d, t, hc, hd, hcd, hct, hdt =>
      let c_sub : Fin (m + 3) → Fin N := fun i => c i.castSucc
      let d_sub : Fin (m + 1) → Fin N := fun j => d j.castSucc
      let t_sub : Fin N := d (Fin.last (m + 1))
      let c_pen : Fin N := c (Fin.last (m + 2)).castSucc
      let d_pen : Fin N := d (Fin.last m).castSucc
      let c_top : Fin N := c (Fin.last (m + 3))
      toffoliWord c_pen d_pen t_sub
        (hcd _ _) (hcd _ _) (fun h => Fin.castSucc_ne_last (Fin.last m) (hd _ _ h)) ++
      halfVWord m c_sub d_sub t_sub
        (fun i j h => Fin.castSucc_injective _ (hc _ _ h))
        (fun i j h => Fin.castSucc_injective _ (hd _ _ h))
        (fun i j => hcd i.castSucc j.castSucc)
        (fun i => hcd i.castSucc (Fin.last (m + 1)))
        (fun j h => Fin.castSucc_ne_last j (hd _ _ h)) ++
      toffoliWord c_top t_sub t
        (hcd (Fin.last (m + 3)) (Fin.last (m + 1))) (hct (Fin.last (m + 3))) (hdt (Fin.last (m + 1)))

/-- Exact Barenco Lemma 7.2 dirty-ancilla `C^{m+3}-X` (`halfVWord ++ halfVWord`):
    `60 * (m + 2)` Clifford+T gates, ZERO clean ancillas, all `m + 1` dirty ancillas restored identically! -/
def dirtyMcxWord {N : ℕ} (m : ℕ) (c : Fin (m + 3) → Fin N) (d : Fin (m + 1) → Fin N) (t : Fin N)
    (hc : ∀ i j, c i = c j → i = j) (hd : ∀ i j, d i = d j → i = j)
    (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t) :
    List (CliffordTGate N) :=
  let hv := halfVWord m c d t hc hd hcd hct hdt
  hv ++ hv

/-- Exact Barenco Lemma 7.3 single-dirty-ancilla `C^k-X` for ANY `k : ℕ`, distinct controls `c`,
    target `t`, and JUST ONE dirty ancilla `b` (restored identically, ZERO clean ancillas,
    `≤ 120 * k + 6` Clifford+T gates!). -/
def oneDirtyMcxWord {N : ℕ} (k : ℕ) (c : Fin k → Fin N) (t b : Fin N)
    (hc : ∀ i j, c i = c j → i = j) (hct : ∀ i, c i ≠ t) (hcb : ∀ i, c i ≠ b) (hbt : b ≠ t) :
    List (CliffordTGate N) :=
  if hk0 : k = 0 then
    pauliXWord t
  else if hk1 : k = 1 then
    [.CNOT (c ⟨0, by omega⟩) t (hct ⟨0, by omega⟩)]
  else if hk2 : k = 2 then
    toffoliWord (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) t
      (fun h => by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega)
      (hct ⟨0, by omega⟩) (hct ⟨1, by omega⟩)
  else if hk3 : k = 3 then
    let c3 : Fin 3 → Fin N := fun i => c ⟨i.val, by omega⟩
    let d1 : Fin 1 → Fin N := fun _ => b
    dirtyMcxWord 0 c3 d1 t
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hc _ _ h); simpa using this))
      (fun i j _ => Fin.ext (by omega))
      (fun i _ => hcb ⟨i.val, by omega⟩)
      (fun i => hct ⟨i.val, by omega⟩)
      (fun _ => hbt)
  else if hk4 : k = 4 then
    let wA := toffoliWord (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) b
      (fun h => by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega)
      (hcb ⟨0, by omega⟩) (hcb ⟨1, by omega⟩)
    let cB : Fin 3 → Fin N := ![c ⟨2, by omega⟩, c ⟨3, by omega⟩, b]
    let dB : Fin 1 → Fin N := fun _ => c ⟨0, by omega⟩
    have hcB : ∀ i j, cB i = cB j → i = j := by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp only [cB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      · rfl
      · exfalso; have := congrArg Fin.val (hc _ _ h); dsimp at this; omega
      · exact False.elim (hcb ⟨2, by omega⟩ h)
      · exfalso; have := congrArg Fin.val (hc _ _ h); dsimp at this; omega
      · rfl
      · exact False.elim (hcb ⟨3, by omega⟩ h)
      · exact False.elim (hcb ⟨2, by omega⟩ h.symm)
      · exact False.elim (hcb ⟨3, by omega⟩ h.symm)
      · rfl
    have hcdB : ∀ i j, cB i ≠ dB j := by
      intro i _; fin_cases i <;> dsimp only [cB, dB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact fun h => by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega
      · exact fun h => by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega
      · exact (hcb ⟨0, by omega⟩).symm
    have hctB : ∀ i, cB i ≠ t := by
      intro i; fin_cases i <;> dsimp only [cB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact hct ⟨2, by omega⟩
      · exact hct ⟨3, by omega⟩
      · exact hbt
    let wB := dirtyMcxWord 0 cB dB t hcB (fun i j _ => Fin.ext (by omega)) hcdB hctB
      (fun _ => hct ⟨0, by omega⟩)
    wA ++ wB ++ wA ++ wB
  else
    -- `k ≥ 5`: split `k₁ = (k + 1) / 2 ≥ 3`, `k₂ = k - k₁ ≥ 2` (`k₁ ≤ k₂ + 1`)
    let k₁ : ℕ := (k + 1) / 2
    let k₂ : ℕ := k - k₁
    let cA : Fin ((k₁ - 3) + 3) → Fin N := fun i => c ⟨i.val, by omega⟩
    let dA : Fin ((k₁ - 3) + 1) → Fin N := fun j => c ⟨k₁ + j.val, by omega⟩
    let wA := dirtyMcxWord (k₁ - 3) cA dA b
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hc _ _ h); simpa using this))
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega))
      (fun i j h => by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega)
      (fun i => hcb ⟨i.val, by omega⟩)
      (fun j => hcb ⟨k₁ + j.val, by omega⟩)
    let cB : Fin ((k₂ - 2) + 3) → Fin N := fun i =>
      if h : i.val < k₂ then c ⟨k₁ + i.val, by omega⟩ else b
    let dB : Fin ((k₂ - 2) + 1) → Fin N := fun j => c ⟨j.val, by omega⟩
    have hcB : ∀ i j, cB i = cB j → i = j := by
      intro i j h
      dsimp only [cB] at h
      by_cases hi : i.val < k₂ <;> by_cases hj : j.val < k₂
      · simp only [hi, hj, ↓reduceDIte] at h
        exact Fin.ext (by have := congrArg Fin.val (hc _ _ h); dsimp at this; omega)
      · simp only [hi, hj, ↓reduceDIte] at h
        exact False.elim (hcb ⟨k₁ + i.val, by omega⟩ h)
      · simp only [hi, hj, ↓reduceDIte] at h
        exact False.elim (hcb ⟨k₁ + j.val, by omega⟩ h.symm)
      · exact Fin.ext (by omega)
    have hcdB : ∀ i j, cB i ≠ dB j := by
      intro i j h
      dsimp only [cB, dB] at h
      by_cases hi : i.val < k₂
      · simp only [hi, ↓reduceDIte] at h
        have := congrArg Fin.val (hc _ _ h); dsimp at this; omega
      · simp only [hi, ↓reduceDIte] at h
        exact hcb ⟨j.val, by omega⟩ h.symm
    have hctB : ∀ i, cB i ≠ t := by
      intro i; dsimp only [cB]
      split_ifs with hi
      · exact hct ⟨k₁ + i.val, by omega⟩
      · exact hbt
    let wB := dirtyMcxWord (k₂ - 2) cB dB t hcB
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hc _ _ h); simpa using this))
      hcdB hctB (fun j => hct ⟨j.val, by omega⟩)
    wA ++ wB ++ wA ++ wB

/-- Apply `pauliXWord` on every wire `wires i` where `pat i = 0`. -/
def patternFlipXWord {N w : ℕ} (wires : Fin w → Fin N) (pat : Fin w → Qubit) :
    List (CliffordTGate N) :=
  (List.finRange w).flatMap fun i => if pat i = 0 then pauliXWord (wires i) else []

/-- Exact pattern-reflection Clifford+T word `I - 2 |pat⟩⟨pat|` on `w ≥ 1` distinct wires:
    - For `w ≤ 3`: uses **ZERO** extra ancillas (`dirty` ignored!).
    - For `w ≥ 4`: uses **ONLY ONE** dirty ancilla `b` (disjoint from `range wires`, restored identically!).
    Length `≤ 132 * w + 16` Clifford+T gates! -/
def mczPatternDirtyWord {N w : ℕ} (hw : 1 ≤ w) (wires : Fin w → Fin N) (pat : Fin w → Qubit)
    (hwires : ∀ i j, wires i = wires j → i = j)
    (hdirty : 4 ≤ w → { b : Fin N // ∀ i, wires i ≠ b }) :
    List (CliffordTGate N) :=
  let xPre := patternFlipXWord wires pat
  let tgt : Fin N := wires ⟨w - 1, by omega⟩
  let core : List (CliffordTGate N) :=
    if hw1 : w = 1 then
      pauliZWord tgt
    else if hw2 : w = 2 then
      [.H tgt, .CNOT (wires ⟨0, by omega⟩) tgt
        (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega), .H tgt]
    else if hw3 : w = 3 then
      [.H tgt] ++
      toffoliWord (wires ⟨0, by omega⟩) (wires ⟨1, by omega⟩) tgt
        (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega) ++
      [.H tgt]
    else
      let b := hdirty (by omega)
      let ctrls : Fin (w - 1) → Fin N := fun i => wires ⟨i.val, by omega⟩
      ([.H tgt] : List (CliffordTGate N)) ++
      oneDirtyMcxWord (w - 1) ctrls tgt b.val
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hwires _ _ h); simpa using this))
        (fun i h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
        (fun i => b.property ⟨i.val, by omega⟩)
        (b.property ⟨w - 1, by omega⟩).symm ++
      [.H tgt]
  xPre ++ core ++ xPre

/-- Exact Stage 1 live qubit count for structural Clifford+T reflections:
    - `1 + a_H + n` when `1 + a_H + n ≤ 3` (e.g. R5 `n = 1, a_H = 0` → `2 ≤ 4`!),
    - `1 + a_H + n + 1` when `1 + a_H + n ≥ 4` (1 borrowed/scratch wire, still `≤ 2 * (n + 1) + a_H`!). -/
def stage1Qubits (n a_H : ℕ) : ℕ :=
  if 1 + a_H + n ≤ 3 then 1 + a_H + n else 1 + a_H + n + 1

lemma stage1Qubits_le_pair_cap (n a_H : ℕ) : stage1Qubits n a_H ≤ 2 * (n + 1) + a_H := by
  unfold stage1Qubits; split_ifs <;> omega

lemma stage1Qubits_ge_reg (n a_H : ℕ) : 1 + a_H + n ≤ stage1Qubits n a_H := by
  unfold stage1Qubits; split_ifs <;> omega

lemma stage1Qubits_R5 : stage1Qubits 1 0 = 2 := by decide

/-- Actual Clifford+T word realizing `ctrlOnFlag (reflAllZeroMat a_H n)` on `stage1Qubits n a_H`
    qubits (wire `0` = flag, wires `1 .. a_H` = ancilla, wires `1 + a_H .. a_H + n` = data;
    optional wire `1 + a_H + n` = borrowed/scratch wire when `4 ≤ 1 + a_H + n`). -/
def ctrlReflAllZeroWord (n a_H : ℕ) : List (CliffordTGate (stage1Qubits n a_H)) :=
  let w := 1 + a_H + n
  let wires : Fin w → Fin (stage1Qubits n a_H) :=
    fun i => ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩
  let pat : Fin w → Qubit := fun i => if i.val = 0 then 1 else 0
  mczPatternDirtyWord (by omega) wires pat
    (fun i j h => Fin.ext (by simpa [wires] using congrArg Fin.val h))
    (fun h4 => ⟨⟨w, by unfold stage1Qubits; simp only [show ¬(1 + a_H + n ≤ 3) by omega, ↓reduceIte]; omega⟩,
      fun i h => by have := congrArg Fin.val h; dsimp [wires] at this; omega⟩)

/-- Actual Clifford+T word realizing `ctrlOnFlag (reflCleanBlockMat a_H n)` on `stage1Qubits n a_H`
    qubits (pattern `flag = 1, anc = 0^{a_H}` on `1 + a_H` wires; reduces to `pauliZWord 0` at `a_H = 0`!). -/
def ctrlReflCleanBlockWord (n a_H : ℕ) : List (CliffordTGate (stage1Qubits n a_H)) :=
  let w := 1 + a_H
  let wires : Fin w → Fin (stage1Qubits n a_H) :=
    fun i => ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩
  let pat : Fin w → Qubit := fun i => if i.val = 0 then 1 else 0
  mczPatternDirtyWord (by omega) wires pat
    (fun i j h => Fin.ext (by simpa [wires] using congrArg Fin.val h))
    (fun h4 => ⟨⟨1 + a_H + n, by unfold stage1Qubits; simp only [show ¬(1 + a_H + n ≤ 3) by omega, ↓reduceIte]; omega⟩,
      fun i h => by have := congrArg Fin.val h; dsimp [wires] at this; omega⟩)

/-- Actual Clifford+T word realizing `I_{Copy1} ⊗ ctrlOnFlag (reflAllZeroMat a_H n)_{Copy2}` on
    EXACTLY `2 * (n + 1) + a_H` qubits (Copy 1 occupies wires `0 .. n`, Copy 2 occupies wires
    `(n + 1) .. (2n + 1 + a_H)`), borrowing Copy 1 wire `0` as the single dirty ancilla when needed
    (restored identically to Copy 1's unknown quantum state — ZERO extra qubits!!). -/
def stage2Copy2CtrlReflAllZeroWord (n a_H : ℕ) : List (CliffordTGate (2 * (n + 1) + a_H)) :=
  let w := 1 + a_H + n
  let wires : Fin w → Fin (2 * (n + 1) + a_H) := fun i => ⟨(n + 1) + i.val, by omega⟩
  let pat : Fin w → Qubit := fun i => if i.val = 0 then 1 else 0
  mczPatternDirtyWord (by omega) wires pat
    (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [wires] at this; omega))
    (fun _ => ⟨⟨0, by omega⟩, fun i h => by have := congrArg Fin.val h; dsimp [wires] at this; omega⟩)

/-- Actual Clifford+T word realizing `I_{Copy1} ⊗ ctrlOnFlag (reflCleanBlockMat a_H n)_{Copy2}`
    on EXACTLY `2 * (n + 1) + a_H` qubits, borrowing Copy 1 wire `0` when needed. -/
def stage2Copy2CtrlReflCleanBlockWord (n a_H : ℕ) : List (CliffordTGate (2 * (n + 1) + a_H)) :=
  let w := 1 + a_H
  let wires : Fin w → Fin (2 * (n + 1) + a_H) := fun i => ⟨(n + 1) + i.val, by omega⟩
  let pat : Fin w → Qubit := fun i => if i.val = 0 then 1 else 0
  mczPatternDirtyWord (by omega) wires pat
    (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [wires] at this; omega))
    (fun _ => ⟨⟨0, by omega⟩, fun i h => by have := congrArg Fin.val h; dsimp [wires] at this; omega⟩)

/-- Exact 1-gate Clifford+T `H` on flag wire `0`. -/
def flagHWord (n a_H : ℕ) : List (CliffordTGate (stage1Qubits n a_H)) :=
  [.H ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩]

/-- Exact 4-gate Clifford+T `Z` on flag wire `0`. -/
def flagZWord (n a_H : ℕ) : List (CliffordTGate (stage1Qubits n a_H)) :=
  pauliZWord ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩

/-! ### 1B. Computable Approximation-Oracle Input Class (`D5`) & Exact Dyadic Peeling Integer -/

/-- **Efficiently Computable Real Input Class (`app_extensions.tex:82–84, 192–254`, closing `D5`):**
    Allows arbitrary real (including irrational!) `lam > 0` and `betaMat b j : ℝ`, accessed by
    executable routines ONLY through their finite-precision computable dyadic approximation oracles
    `lamApprox p` (error `≤ 2^(-p)`) and `betaApprox p b j` (error `≤ 2^(-p)`), together with
    polynomial-bit finite-word rational parameters `(T, ε, β, κ, δ)` and an explicit oracle bit-cost
    function `oracleBitOps p`. -/
structure GradApproxOracleInput (M B_tied w_in : ℕ) where
  lam          : ℝ
  betaMat      : Fin B_tied → Fin M → ℝ
  T_w          : RatWord (w_in + 1)
  eps_w        : RatWord (w_in + 1)
  beta_w       : RatWord (w_in + 1)
  kappa_w      : RatWord (w_in + 1)
  delta_w      : RatWord (w_in + 1)
  lamApprox    : ℕ → ℕ
  betaApprox   : ℕ → Fin B_tied → Fin M → ℤ
  oracleBitOps : ℕ → ℕ

/-- Computable bit precision `p_lam` for upper-bounding `λ` within `τ / 256` (`2^(-p_lam) ≤ τ / 512`).
    Computed strictly from integer words `(beta_w, T_w, eps_w)`:
    `p_lam = Nat.clog 2 (max 8 ((1024 * beta.num * T.num * eps.den + den - 1) / den))`. -/
def approxInputLamPrec {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  let num : ℕ := 1024 * wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.eps_w.den
  let den : ℕ := max 1 (wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.eps_w.num)
  Nat.clog 2 (max 8 ((num + den - 1) / den))

/-- Computable upper-bound integer numerator `q_Λ = lamApprox p_lam + 1` so `Λ = q_Λ / 2^p_lam ∈ [λ, λ + τ/256]`. -/
def approxInputUpperLamNum {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  inp.lamApprox (approxInputLamPrec inp) + 1

/-- Computable bit precision `p_beta` for approximating tied coefficients `β_{bj}` within
    `ε / (32 * M * T * Λ)`: `2^(-p_beta) ≤ ε / (32 * M * T * Λ)`. -/
def approxInputBetaPrec {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  let p_lam := approxInputLamPrec inp
  let q_Λ := approxInputUpperLamNum inp
  let num : ℕ := 32 * M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den
  let den : ℕ := max 1 (wordToNat inp.T_w.den * 2 ^ p_lam * wordToNat inp.eps_w.num)
  Nat.clog 2 (max 4 ((num + den - 1) / den))

/-- Computable common word width predicate `w_fin` accommodating `T_w, eps_w, beta_w, kappa_w, delta_w`,
    `Λ_w = (q_Λ, 2^p_lam)`, and `β̂_{bj} = (betaApprox p_beta b j, 2^p_beta)`. -/
def approxInputFiniteWidth {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℕ :=
  w_in + approxInputLamPrec inp + approxInputBetaPrec inp + 4

/-- Zero-cost resize of a signed `RatWord (w₁ + 1)` to `RatWord (w₂ + 1)` (preserving exact rational
    value for `w₁ ≤ w₂`). -/
def resizeRatWord {w₁ : ℕ} (w₂ : ℕ) (r : RatWord (w₁ + 1)) : RatWord (w₂ + 1) :=
  { num := wireSignExtend w₁ w₂ r.num, den := wireResizeWord (w₂ + 1) r.den }

/-- Computable `GradFiniteInput` derived ONLY from the finite-precision approximation oracles
    `lamApprox` and `betaApprox` (NEVER inspecting exact reals `inp.lam` or `inp.betaMat`!). -/
def approxInputToFinite {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) :
    GradFiniteInput M B_tied (approxInputFiniteWidth inp) :=
  let wf := approxInputFiniteWidth inp
  let p_lam := approxInputLamPrec inp
  let p_beta := approxInputBetaPrec inp
  { lam_w := { num := natToWord (wf + 1) (approxInputUpperLamNum inp),
               den := natToWord (wf + 1) (2 ^ p_lam) }
    T_w := resizeRatWord wf inp.T_w
    eps_w := resizeRatWord wf inp.eps_w
    beta_w := resizeRatWord wf inp.beta_w
    kappa_w := resizeRatWord wf inp.kappa_w
    delta_w := resizeRatWord wf inp.delta_w
    beta_mat_w := fun b j =>
      { num := intToWord (wf + 1) (inp.betaApprox p_beta b j),
        den := natToWord (wf + 1) (2 ^ p_beta) } }

/-- Computable dyadic approximation oracle for `√2`: `⌊√2 · 2^p⌋ = Nat.sqrt (2 * 4^p)`. -/
def sqrt2Approx (p : ℕ) : ℕ := Nat.sqrt (2 * 4 ^ p)

/-- Computable dyadic approximation oracle for `1 / √2`: `1` at `p = 0`, `Nat.sqrt (2^(2*p - 1))` for `p ≥ 1`. -/
def invSqrt2Approx (p : ℕ) : ℤ :=
  if p = 0 then 1 else (Nat.sqrt (2 ^ (2 * p - 1)) : ℤ)

/-- Helper creating a positive rational `RatWord 9` (`w_in = 8`) from small naturals `p, q < 2^8`. -/
def d5RatWord (p q : ℕ) : RatWord 9 :=
  { num := natToWord 9 p, den := natToWord 9 q }

/-- **100% Computable Exact Dyadic Integer Midpoint for General Tomography Peeling (`peelingMidInt`):**
    `peelingMidAt J traj i = (peelingMidInt J traj i : ℝ) / 2^(2 * J)` EXACTLY for EVERY
    trajectory `traj : Fin J → PeelingSigns M`, eliminating any need for real `Int.floor`! -/
def peelingMidInt {M : ℕ} : (j : ℕ) → (Fin j → PeelingSigns M) → Fin M → ℤ
  | 0, _, _ => 0
  | j + 1, hist, i =>
      4 * peelingMidInt j (fun t => hist t.castSucc) i -
        if hist (Fin.last j) i then (3 : ℤ) ^ j else -((3 : ℤ) ^ j)

end ComputableStructuralCore

noncomputable section

/-! ## Section 2: Exact Clifford+T Reflection Proofs & Structural Allowed-Oracle Programs -/

section CliffordTReflectionProofs

private lemma qbit_cases_s (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma qbit_sub_self_cancel (b a : Qubit) :
    (if a = 1 then 1 - (if a = 1 then 1 - b else b) else (if a = 1 then 1 - b else b)) = b := by
  rcases qbit_cases_s a with rfl | rfl <;> rcases qbit_cases_s b with rfl | rfl <;> decide

private lemma qbit_xor_comm_assoc (x a b : Qubit) :
    (if b = 1 then 1 - (if a = 1 then 1 - x else x) else (if a = 1 then 1 - x else x)) =
    (if a = 1 then 1 - (if b = 1 then 1 - x else x) else (if b = 1 then 1 - x else x)) := by
  rcases qbit_cases_s a with rfl | rfl <;> rcases qbit_cases_s b with rfl | rfl <;>
    rcases qbit_cases_s x with rfl | rfl <;> decide

/-- Boolean prefix conjunction `∀ i ≤ j + 1, x (c i) = 1` used as the exact `halfVWord` invariant. -/
private def ctrlPrefixAllOne {N m : ℕ} (c : Fin (m + 3) → Fin N) (j : Fin (m + 1)) (x : QubitVec N) : Prop :=
  ∀ i : Fin (m + 3), i.val ≤ j.val + 1 → x (c i) = 1

private instance {N m : ℕ} (c : Fin (m + 3) → Fin N) (j : Fin (m + 1)) (x : QubitVec N) :
    Decidable (ctrlPrefixAllOne c j x) := by
  unfold ctrlPrefixAllOne; infer_instance

/-- Exact involutive/affine permutation realized by `halfVWord m c d t`:
    - Leaves every control `c i` and every wire outside `{t} ∪ range d` unchanged;
    - Maps `t ↦ t ⊕ (c_{m+2} ∧ d_m)`;
    - Maps `d_j ↦ d_j ⊕ (c_0 ∧ ⋯ ∧ c_{j+1})` for every `j : Fin (m + 1)`. -/
def halfVEquiv {N m : ℕ} (c : Fin (m + 3) → Fin N) (d : Fin (m + 1) → Fin N) (t : Fin N)
    (hd : ∀ i j, d i = d j → i = j) (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t) :
    QubitVec N ≃ QubitVec N where
  toFun x u :=
    if u = t then
      if x (c (Fin.last (m + 2))) = 1 ∧ x (d (Fin.last m)) = 1 then 1 - x t else x t
    else if h : ∃ j : Fin (m + 1), d j = u then
      if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x u else x u
    else x u
  invFun x u :=
    if u = t then
      let dm_orig := if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m))
      if x (c (Fin.last (m + 2))) = 1 ∧ dm_orig = 1 then 1 - x t else x t
    else if h : ∃ j : Fin (m + 1), d j = u then
      if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x u else x u
    else x u
  left_inv x := by
    have hc_eq : ∀ i, (if c i = t then
        if x (c (Fin.last (m + 2))) = 1 ∧ x (d (Fin.last m)) = 1 then 1 - x t else x t
      else if h : ∃ j : Fin (m + 1), d j = c i then
        if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x (c i) else x (c i)
      else x (c i)) = x (c i) := fun i => by
      have h1 : c i ≠ t := hct i
      have h2 : ¬ ∃ j : Fin (m + 1), d j = c i := fun ⟨j, hj⟩ => hcd i j hj.symm
      simp [h1, h2]
    have hpref_iff : ∀ j : Fin (m + 1),
        ctrlPrefixAllOne c j (fun u =>
          if u = t then
            if x (c (Fin.last (m + 2))) = 1 ∧ x (d (Fin.last m)) = 1 then 1 - x t else x t
          else if h : ∃ j' : Fin (m + 1), d j' = u then
            if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x u else x u
          else x u) ↔ ctrlPrefixAllOne c j x := fun j => by
      constructor <;> intro h i hi
      · have h1 := h i hi; dsimp only at h1; rwa [hc_eq i] at h1
      · dsimp only; rw [hc_eq i]; exact h i hi
    have hd_val : ∀ j : Fin (m + 1),
        (if d j = t then
            if x (c (Fin.last (m + 2))) = 1 ∧ x (d (Fin.last m)) = 1 then 1 - x t else x t
          else if h : ∃ j' : Fin (m + 1), d j' = d j then
            if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x (d j) else x (d j)
          else x (d j)) =
        if ctrlPrefixAllOne c j x then 1 - x (d j) else x (d j) := fun j => by
      have hne : d j ≠ t := hdt j
      have hex : ∃ j' : Fin (m + 1), d j' = d j := ⟨j, rfl⟩
      simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
      have hch : Classical.choose hex = j := hd _ _ (Classical.choose_spec hex)
      rw [hch]
    funext u
    dsimp only
    by_cases hut : u = t
    · subst hut
      simp only [↓reduceIte, hc_eq, hpref_iff, hd_val]
      have hdm : (if ctrlPrefixAllOne c (Fin.last m) x then
          1 - (if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m)))
          else (if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m)))) =
          x (d (Fin.last m)) := by
        by_cases hp : ctrlPrefixAllOne c (Fin.last m) x
        · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x (d (Fin.last m))) with h | h <;> simp [h]
        · simp [hp]
      rw [hdm]
      by_cases hcond : x (c (Fin.last (m + 2))) = 1 ∧ x (d (Fin.last m)) = 1
      · simp only [hcond]; rcases qbit_cases_s (x u) with h | h <;> simp [h]
      · simp [hcond]
    · simp only [hut, ↓reduceIte]
      by_cases hex : ∃ j : Fin (m + 1), d j = u
      · simp only [hex, ↓reduceDIte, hpref_iff]
        by_cases hp : ctrlPrefixAllOne c (Classical.choose hex) x
        · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with h | h <;> simp [h]
        · simp [hp]
      · simp [hex]
  right_inv x := by
    have hc_eq : ∀ i, (if c i = t then
        let dm_orig := if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m))
        if x (c (Fin.last (m + 2))) = 1 ∧ dm_orig = 1 then 1 - x t else x t
      else if h : ∃ j : Fin (m + 1), d j = c i then
        if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x (c i) else x (c i)
      else x (c i)) = x (c i) := fun i => by
      have h1 : c i ≠ t := hct i
      have h2 : ¬ ∃ j : Fin (m + 1), d j = c i := fun ⟨j, hj⟩ => hcd i j hj.symm
      simp [h1, h2]
    have hpref_iff : ∀ j : Fin (m + 1),
        ctrlPrefixAllOne c j (fun u =>
          if u = t then
            let dm_orig := if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m))
            if x (c (Fin.last (m + 2))) = 1 ∧ dm_orig = 1 then 1 - x t else x t
          else if h : ∃ j' : Fin (m + 1), d j' = u then
            if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x u else x u
          else x u) ↔ ctrlPrefixAllOne c j x := fun j => by
      constructor <;> intro h i hi
      · have h1 := h i hi; dsimp only at h1; rwa [hc_eq i] at h1
      · dsimp only; rw [hc_eq i]; exact h i hi
    have hd_val : ∀ j : Fin (m + 1),
        (if d j = t then
            let dm_orig := if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m))
            if x (c (Fin.last (m + 2))) = 1 ∧ dm_orig = 1 then 1 - x t else x t
          else if h : ∃ j' : Fin (m + 1), d j' = d j then
            if ctrlPrefixAllOne c (Classical.choose h) x then 1 - x (d j) else x (d j)
          else x (d j)) =
        if ctrlPrefixAllOne c j x then 1 - x (d j) else x (d j) := fun j => by
      have hne : d j ≠ t := hdt j
      have hex : ∃ j' : Fin (m + 1), d j' = d j := ⟨j, rfl⟩
      simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
      have hch : Classical.choose hex = j := hd _ _ (Classical.choose_spec hex)
      rw [hch]
    funext u
    dsimp only
    by_cases hut : u = t
    · subst hut
      simp only [↓reduceIte, hc_eq, hd_val]
      set dm_orig := if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m))
      by_cases hcond : x (c (Fin.last (m + 2))) = 1 ∧ dm_orig = 1
      · simp only [hcond]; rcases qbit_cases_s (x u) with h | h <;> simp [h]
      · simp [hcond]
    · simp only [hut, ↓reduceIte]
      by_cases hex : ∃ j : Fin (m + 1), d j = u
      · simp only [hex, ↓reduceDIte, hpref_iff]
        by_cases hp : ctrlPrefixAllOne c (Classical.choose hex) x
        · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with h | h <;> simp [h]
        · simp [hp]
      · simp [hex]

/-- Exact multi-controlled-X permutation `|x⟩ ↦ |x ⊕ (∏_{i < k} x_{c_i}) e_t⟩`. -/
def mcxEquiv {N k : ℕ} (c : Fin k → Fin N) (t : Fin N) (hct : ∀ i, c i ≠ t) :
    QubitVec N ≃ QubitVec N where
  toFun x u := if u = t then (if ∀ i : Fin k, x (c i) = 1 then 1 - x t else x t) else x u
  invFun x u := if u = t then (if ∀ i : Fin k, x (c i) = 1 then 1 - x t else x t) else x u
  left_inv x := funext fun u => by
    by_cases hut : u = t
    · subst hut
      have hall : (∀ i : Fin k, (if c i = u then (if ∀ i', x (c i') = 1 then 1 - x u else x u) else x (c i)) = 1) ↔
          (∀ i : Fin k, x (c i) = 1) := by
        constructor <;> intro h i
        · have hi := h i; rwa [ite_eq_right_iff.mpr fun e => absurd e (hct i)] at hi
        · rw [ite_eq_right_iff.mpr fun e => absurd e (hct i)]; exact h i
      simp only [↓reduceIte, hall]
      by_cases h : ∀ i : Fin k, x (c i) = 1
      · simp only [h]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
      · simp [h]
    · simp [hut]
  right_inv x := funext fun u => by
    by_cases hut : u = t
    · subst hut
      have hall : (∀ i : Fin k, (if c i = u then (if ∀ i', x (c i') = 1 then 1 - x u else x u) else x (c i)) = 1) ↔
          (∀ i : Fin k, x (c i) = 1) := by
        constructor <;> intro h i
        · have hi := h i; rwa [ite_eq_right_iff.mpr fun e => absurd e (hct i)] at hi
        · rw [ite_eq_right_iff.mpr fun e => absurd e (hct i)]; exact h i
      simp only [↓reduceIte, hall]
      by_cases h : ∀ i : Fin k, x (c i) = 1
      · simp only [h]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
      · simp [h]
    · simp [hut]

lemma halfVWord_length {N : ℕ} :
    ∀ (m : ℕ) (c : Fin (m + 3) → Fin N) (d : Fin (m + 1) → Fin N) (t : Fin N)
      (hc : ∀ i j, c i = c j → i = j) (hd : ∀ i j, d i = d j → i = j)
      (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t),
      (halfVWord m c d t hc hd hcd hct hdt).length = 30 * (m + 1)
  | 0, c, d, t, hc, hd, hcd, hct, hdt => by
      simp [halfVWord, toffoliWord_length]
  | m + 1, c, d, t, hc, hd, hcd, hct, hdt => by
      simp only [halfVWord, List.length_append, toffoliWord_length]
      rw [halfVWord_length m]; ring

lemma evalCliffordTWord_halfV {N : ℕ} :
    ∀ (m : ℕ) (c : Fin (m + 3) → Fin N) (d : Fin (m + 1) → Fin N) (t : Fin N)
      (hc : ∀ i j, c i = c j → i = j) (hd : ∀ i j, d i = d j → i = j)
      (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t),
      evalCliffordTWord (halfVWord m c d t hc hd hcd hct hdt) =
        permMat (halfVEquiv c d t hd hcd hct hdt)
  | 0, c, d, t, hc, hd, hcd, hct, hdt => by
      simp only [halfVWord, evalCliffordTWord_append, evalCliffordTWord_toffoli, permMat_mul]
      congr 1; apply Equiv.ext; intro x; funext u
      simp only [Equiv.trans_apply, toffoliEquiv, halfVEquiv, Equiv.coe_fn_mk]
      have h0t : c 0 ≠ t := hct 0
      have h1t : c 1 ≠ t := hct 1
      have hd0t : d 0 ≠ t := hdt 0
      by_cases hut : u = t
      · subst hut
        simp only [↓reduceIte, hdt 0 |>.symm]
        rfl
      · simp only [hut, ↓reduceIte]
        by_cases hud : u = d 0
        · subst hud
          have hex : ∃ j : Fin 1, d j = d 0 := ⟨0, rfl⟩
          simp only [hex, ↓reduceDIte, h0t, h1t, hd0t, ↓reduceIte]
          have hch : Classical.choose hex = 0 := Subsingleton.elim _ _
          have hiff : ctrlPrefixAllOne c (Classical.choose hex) x ↔ x (c 0) = 1 ∧ x (c 1) = 1 := by
            rw [hch]; unfold ctrlPrefixAllOne
            constructor
            · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
            · rintro ⟨h0, h1⟩ i hi; fin_cases i
              · exact h0
              · exact h1
              · simp at hi
          by_cases hc01 : x (c 0) = 1 ∧ x (c 1) = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hc01 h),
                ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc01) h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc01),
                ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc01)]
        · have hnex : ¬ ∃ j : Fin 1, d j = u := fun ⟨j, hj⟩ => hud (by rw [Subsingleton.elim j 0] at hj; exact hj.symm)
          simp [hud, hnex]
  | m + 1, c, d, t, hc, hd, hcd, hct, hdt => by
      simp only [halfVWord, evalCliffordTWord_append, evalCliffordTWord_toffoli]
      rw [evalCliffordTWord_halfV m, permMat_mul, permMat_mul]
      congr 1; apply Equiv.ext; intro x; funext u
      let c_sub : Fin (m + 3) → Fin N := fun i => c i.castSucc
      let d_sub : Fin (m + 1) → Fin N := fun j => d j.castSucc
      let t_sub : Fin N := d (Fin.last (m + 1))
      let c_pen : Fin N := c (Fin.last (m + 2)).castSucc
      let d_pen : Fin N := d (Fin.last m).castSucc
      let c_top : Fin N := c (Fin.last (m + 3))
      -- Evaluate right-to-left: `π1 = toffoli(c_top, t_sub → t)`, `π2 = halfV m`, `π3 = toffoli(c_pen, d_pen → t_sub)`
      let x1 := toffoliEquiv c_top t_sub t (hct (Fin.last (m + 3))) (hdt (Fin.last (m + 1))) x
      let x2 := halfVEquiv c_sub d_sub t_sub
        (fun i j h => Fin.castSucc_injective _ (hd _ _ h))
        (fun i j => hcd i.castSucc j.castSucc)
        (fun i => hcd i.castSucc (Fin.last (m + 1)))
        (fun j h => Fin.castSucc_ne_last j (hd _ _ h)) x1
      let x3 := toffoliEquiv c_pen d_pen t_sub (hcd _ _) (fun h => Fin.castSucc_ne_last (Fin.last m) (hd _ _ h)) x2
      change x3 u = halfVEquiv c d t hd hcd hct hdt x u
      have hx1_ne_t : ∀ v, v ≠ t → x1 v = x v := fun v hv => by simp [x1, toffoliEquiv, hv]
      have hx2_c : ∀ i : Fin (m + 3), x2 (c i.castSucc) = x (c i.castSucc) := fun i => by
        have h1 : c i.castSucc ≠ t_sub := hcd i.castSucc (Fin.last (m + 1))
        have h2 : ¬ ∃ j : Fin (m + 1), d_sub j = c i.castSucc :=
          fun ⟨j, hj⟩ => hcd i.castSucc j.castSucc hj.symm
        simp only [x2, halfVEquiv, Equiv.coe_fn_mk, h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hx1_ne_t _ (hct i.castSucc)
      have hpref_sub : ∀ j : Fin (m + 1), ctrlPrefixAllOne c_sub j x1 ↔ ctrlPrefixAllOne c j.castSucc x := fun j => by
        unfold ctrlPrefixAllOne
        constructor
        · intro h i hi
          have hilt : i.val < m + 3 := by have := j.isLt; omega
          have hi_eq : i = (⟨i.val, hilt⟩ : Fin (m + 3)).castSucc := by ext; rfl
          rw [hi_eq]; have h1 := h ⟨i.val, hilt⟩ hi
          rwa [hx1_ne_t _ (hct _)] at h1
        · intro h i hi
          rw [hx1_ne_t _ (hct _)]
          exact h i.castSucc hi
      by_cases hut : u = t
      · subst hut
        have hne1 : u ≠ t_sub := (hdt (Fin.last (m + 1))).symm
        have hne2 : ¬ ∃ j : Fin (m + 1), d_sub j = u := fun ⟨j, hj⟩ => (hdt j.castSucc) hj
        simp only [x3, toffoliEquiv, Equiv.coe_fn_mk, hne1, ↓reduceIte]
        simp only [x2, halfVEquiv, Equiv.coe_fn_mk, hne1, hne2, ↓reduceIte, ↓reduceDIte]
        simp only [x1, toffoliEquiv, Equiv.coe_fn_mk, ↓reduceIte, c_top, t_sub]
      · by_cases hutsub : u = t_sub
        · subst hutsub
          have hex : ∃ j : Fin (m + 2), d j = t_sub := ⟨Fin.last (m + 1), rfl⟩
          have hch : Classical.choose hex = Fin.last (m + 1) := hd _ _ (Classical.choose_spec hex)
          simp only [halfVEquiv, Equiv.coe_fn_mk, hut, ↓reduceIte, hex, ↓reduceDIte, hch]
          simp only [x3, toffoliEquiv, Equiv.coe_fn_mk, ↓reduceIte]
          have hx2_cpen : x2 c_pen = x c_pen := hx2_c (Fin.last (m + 2))
          have hx2_dpen : x2 d_pen =
              if ctrlPrefixAllOne c (Fin.last m).castSucc x then 1 - x d_pen else x d_pen := by
            have hne : d_pen ≠ t_sub := fun h => Fin.castSucc_ne_last (Fin.last m) (hd _ _ h)
            have hex' : ∃ j : Fin (m + 1), d_sub j = d_pen := ⟨Fin.last m, rfl⟩
            have hch' : Classical.choose hex' = Fin.last m :=
              Fin.castSucc_injective _ (hd _ _ (Classical.choose_spec hex'))
            simp only [x2, halfVEquiv, Equiv.coe_fn_mk, hne, ↓reduceIte, hex', ↓reduceDIte, hch',
              hpref_sub, hx1_ne_t d_pen (hdt _)]
          have hx2_tsub : x2 t_sub =
              if x c_pen = 1 ∧ x d_pen = 1 then 1 - x t_sub else x t_sub := by
            simp only [x2, halfVEquiv, Equiv.coe_fn_mk, ↓reduceIte, c_sub, d_sub,
              hx1_ne_t _ (hct _), hx1_ne_t _ (hdt _), hx1_ne_t t_sub hut]
            rfl
          rw [hx2_cpen, hx2_dpen, hx2_tsub]
          have hlast_iff : ctrlPrefixAllOne c (Fin.last (m + 1)) x ↔
              x c_pen = 1 ∧ ctrlPrefixAllOne c (Fin.last m).castSucc x := by
            unfold ctrlPrefixAllOne
            constructor
            · intro h
              refine ⟨h (Fin.last (m + 2)).castSucc (by simp), fun i hi => h i (by simp at hi ⊢; omega)⟩
            · rintro ⟨hcp, hrest⟩ i hi
              simp only [Fin.val_last] at hi
              by_cases hlt : i.val ≤ m + 1
              · exact hrest i (by simpa using hlt)
              · have heq : i = (Fin.last (m + 2)).castSucc := by ext; simp; omega
                rwa [heq]
          by_cases hcp : x c_pen = 1
          · by_cases hpr : ctrlPrefixAllOne c (Fin.last m).castSucc x
            · have hlast : ctrlPrefixAllOne c (Fin.last (m + 1)) x := hlast_iff.mpr ⟨hcp, hpr⟩
              simp only [hcp, hpr, hlast, ↓reduceIte, true_and]
              rcases qbit_cases_s (x d_pen) with hdp | hdp <;> rcases qbit_cases_s (x t_sub) with hts | hts <;>
                simp [hdp, hts]
            · have hlast : ¬ ctrlPrefixAllOne c (Fin.last (m + 1)) x := fun h => hpr (hlast_iff.mp h).2
              simp only [hcp, hpr, hlast, ↓reduceIte, true_and]
              rcases qbit_cases_s (x d_pen) with hdp | hdp <;> rcases qbit_cases_s (x t_sub) with hts | hts <;>
                simp [hdp, hts]
          · have hlast : ¬ ctrlPrefixAllOne c (Fin.last (m + 1)) x := fun h => hcp (hlast_iff.mp h).1
            simp [hcp, hlast]
        · -- `u ≠ t` and `u ≠ t_sub`
          simp only [x3, toffoliEquiv, Equiv.coe_fn_mk, hutsub, ↓reduceIte]
          simp only [x2, halfVEquiv, Equiv.coe_fn_mk, hut, hutsub, ↓reduceIte, hx1_ne_t u hut]
          by_cases hex_sub : ∃ j : Fin (m + 1), d_sub j = u
          · obtain ⟨j0, hj0⟩ := hex_sub
            have hex_full : ∃ j : Fin (m + 2), d j = u := ⟨j0.castSucc, hj0⟩
            have hch_sub : Classical.choose (⟨j0, hj0⟩ : ∃ j : Fin (m + 1), d_sub j = u) = j0 :=
              Fin.castSucc_injective _ (hd _ _ ((Classical.choose_spec (⟨j0, hj0⟩ : ∃ j, d_sub j = u)).trans hj0.symm))
            have hch_full : Classical.choose hex_full = j0.castSucc :=
              hd _ _ ((Classical.choose_spec hex_full).trans hj0.symm)
            simp only [hex_full, ↓reduceDIte, show (∃ j : Fin (m + 1), d_sub j = u) from ⟨j0, hj0⟩,
              hch_sub, hch_full, hpref_sub]
          · have hnex_full : ¬ ∃ j : Fin (m + 2), d j = u := by
              rintro ⟨j, hj⟩
              revert hj
              refine Fin.lastCases ?_ ?_ j
              · intro hj; exact hutsub hj.symm
              · intro j' hj; exact hex_sub ⟨j', hj⟩
            simp [hex_sub, hnex_full]

lemma dirtyMcxWord_length {N : ℕ} (m : ℕ) (c : Fin (m + 3) → Fin N) (d : Fin (m + 1) → Fin N)
    (t : Fin N) (hc : ∀ i j, c i = c j → i = j) (hd : ∀ i j, d i = d j → i = j)
    (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t) :
    (dirtyMcxWord m c d t hc hd hcd hct hdt).length = 60 * (m + 1) := by
  simp only [dirtyMcxWord, List.length_append, halfVWord_length]; ring

theorem evalCliffordTWord_dirtyMcx {N : ℕ} (m : ℕ) (c : Fin (m + 3) → Fin N)
    (d : Fin (m + 1) → Fin N) (t : Fin N)
    (hc : ∀ i j, c i = c j → i = j) (hd : ∀ i j, d i = d j → i = j)
    (hcd : ∀ i j, c i ≠ d j) (hct : ∀ i, c i ≠ t) (hdt : ∀ j, d j ≠ t) :
    evalCliffordTWord (dirtyMcxWord m c d t hc hd hcd hct hdt) =
      permMat (mcxEquiv c t hct) := by
  simp only [dirtyMcxWord, evalCliffordTWord_append, evalCliffordTWord_halfV, permMat_mul]
  congr 1; apply Equiv.ext; intro x; funext u
  let x1 := halfVEquiv c d t hd hcd hct hdt x
  change halfVEquiv c d t hd hcd hct hdt x1 u = mcxEquiv c t hct x u
  have hx1_c : ∀ i : Fin (m + 3), x1 (c i) = x (c i) := fun i => by
    have h1 : c i ≠ t := hct i
    have h2 : ¬ ∃ j : Fin (m + 1), d j = c i := fun ⟨j, hj⟩ => hcd i j hj.symm
    simp [x1, halfVEquiv, h1, h2]
  have hpref1 : ∀ j : Fin (m + 1), ctrlPrefixAllOne c j x1 ↔ ctrlPrefixAllOne c j x := fun j => by
    unfold ctrlPrefixAllOne; simp_rw [hx1_c]
  have hx1_dm : x1 (d (Fin.last m)) =
      if ctrlPrefixAllOne c (Fin.last m) x then 1 - x (d (Fin.last m)) else x (d (Fin.last m)) := by
    have hne : d (Fin.last m) ≠ t := hdt (Fin.last m)
    have hex : ∃ j : Fin (m + 1), d j = d (Fin.last m) := ⟨Fin.last m, rfl⟩
    have hch : Classical.choose hex = Fin.last m := hd _ _ (Classical.choose_spec hex)
    simp only [x1, halfVEquiv, Equiv.coe_fn_mk, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
  by_cases hut : u = t
  · subst hut
    simp only [halfVEquiv, mcxEquiv, Equiv.coe_fn_mk, ↓reduceIte, hx1_c, hx1_dm]
    have hall_iff : (∀ i : Fin (m + 3), x (c i) = 1) ↔
        x (c (Fin.last (m + 2))) = 1 ∧ ctrlPrefixAllOne c (Fin.last m) x := by
      unfold ctrlPrefixAllOne
      constructor
      · intro h; exact ⟨h _, fun i _ => h i⟩
      · rintro ⟨hlast, hpref⟩ i
        by_cases hlt : i.val ≤ m + 1
        · exact hpref i (by simpa using hlt)
        · have heq : i = Fin.last (m + 2) := by ext; simp; omega
          rwa [heq]
    simp only [x1, halfVEquiv, Equiv.coe_fn_mk, ↓reduceIte]
    by_cases hctop : x (c (Fin.last (m + 2))) = 1
    · by_cases hpr : ctrlPrefixAllOne c (Fin.last m) x
      · have hall : ∀ i : Fin (m + 3), x (c i) = 1 := hall_iff.mpr ⟨hctop, hpr⟩
        simp only [hctop, hpr, hall, ↓reduceIte, true_and]
        rcases qbit_cases_s (x (d (Fin.last m))) with hd0 | hd0 <;>
          rcases qbit_cases_s (x u) with hu | hu <;> simp [hd0, hu]
      · have hall : ¬ ∀ i : Fin (m + 3), x (c i) = 1 := fun h => hpr (hall_iff.mp h).2
        simp only [hctop, hpr, hall, ↓reduceIte, true_and]
        rcases qbit_cases_s (x (d (Fin.last m))) with hd0 | hd0 <;>
          rcases qbit_cases_s (x u) with hu | hu <;> simp [hd0, hu]
    · have hall : ¬ ∀ i : Fin (m + 3), x (c i) = 1 := fun h => hctop (hall_iff.mp h).1
      simp [hctop, hall]
  · simp only [halfVEquiv, mcxEquiv, Equiv.coe_fn_mk, hut, ↓reduceIte]
    by_cases hex : ∃ j : Fin (m + 1), d j = u
    · simp only [hex, ↓reduceDIte, hpref1]
      simp only [x1, halfVEquiv, Equiv.coe_fn_mk, hut, ↓reduceIte, hex, ↓reduceDIte]
      by_cases hp : ctrlPrefixAllOne c (Classical.choose hex) x
      · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
      · simp [hp]
    · simp only [hex, ↓reduceDIte]
      simp [x1, halfVEquiv, hut, hex]

/-- General ABAB dirty-ancilla combination lemma (`Barenco Lemma 7.3`):
    If `πA` flips `b` controlled on `P`, and `πB` flips `t` controlled on `(Q ∧ b)`,
    then `πB ∘ πA ∘ πB ∘ πA` flips `t` controlled on `(P ∧ Q)` and restores `b` identically! -/
private lemma mcx_abab_equiv {N k₁ k₂ : ℕ}
    (cA : Fin k₁ → Fin N) (cB0 : Fin k₂ → Fin N) (t b : Fin N)
    (hbt : b ≠ t) (hAt : ∀ i, cA i ≠ t) (hAb : ∀ i, cA i ≠ b)
    (hBt : ∀ j, cB0 j ≠ t) (hBb : ∀ j, cB0 j ≠ b)
    (cB : Fin (k₂ + 1) → Fin N)
    (hcB_lt : ∀ j : Fin k₂, cB ⟨j.val, by omega⟩ = cB0 j)
    (hcB_last : cB ⟨k₂, by omega⟩ = b)
    (hcB_t : ∀ i, cB i ≠ t)
    (cAll : Fin (k₁ + k₂) → Fin N)
    (hcAll_left : ∀ i : Fin k₁, cAll ⟨i.val, by omega⟩ = cA i)
    (hcAll_right : ∀ j : Fin k₂, cAll ⟨k₁ + j.val, by omega⟩ = cB0 j)
    (hcAll_t : ∀ i, cAll i ≠ t) :
    ((mcxEquiv cB t hcB_t).trans ((mcxEquiv cA b hAb).trans
      ((mcxEquiv cB t hcB_t).trans (mcxEquiv cA b hAb)))) = mcxEquiv cAll t hcAll_t := by
  apply Equiv.ext; intro x; funext u
  have hB_iff : ∀ y : QubitVec N,
      (∀ i : Fin (k₂ + 1), y (cB i) = 1) ↔ ((∀ j : Fin k₂, y (cB0 j) = 1) ∧ y b = 1) := fun y => by
    constructor
    · intro h
      refine ⟨fun j => by rw [← hcB_lt j]; exact h ⟨j.val, by omega⟩, by rw [← hcB_last]; exact h ⟨k₂, by omega⟩⟩
    · rintro ⟨h0, hb⟩ i
      by_cases hi : i.val < k₂
      · have heq : i = ⟨i.val, by omega⟩ := rfl
        have h1 := hcB_lt ⟨i.val, hi⟩
        simpa [h1] using h0 ⟨i.val, hi⟩
      · have heq : i = ⟨k₂, by omega⟩ := by ext; dsimp; omega
        rw [heq, hcB_last]; exact hb
  have hAll_iff : (∀ i : Fin (k₁ + k₂), x (cAll i) = 1) ↔
      ((∀ i : Fin k₁, x (cA i) = 1) ∧ (∀ j : Fin k₂, x (cB0 j) = 1)) := by
    constructor
    · intro h
      refine ⟨fun i => by rw [← hcAll_left i]; exact h ⟨i.val, by omega⟩,
              fun j => by rw [← hcAll_right j]; exact h ⟨k₁ + j.val, by omega⟩⟩
    · rintro ⟨hA, hB⟩ i
      by_cases hi : i.val < k₁
      · have h1 := hcAll_left ⟨i.val, hi⟩
        simpa [h1] using hA ⟨i.val, hi⟩
      · have h1 := hcAll_right ⟨i.val - k₁, by omega⟩
        have heq : (⟨k₁ + (i.val - k₁), by omega⟩ : Fin (k₁ + k₂)) = i := by ext; dsimp; omega
        rw [heq] at h1; rw [h1]; exact hB ⟨i.val - k₁, by omega⟩
  -- Define step states `x1, x2, x3, x4`
  let P : Prop := ∀ i : Fin k₁, x (cA i) = 1
  let Q : Prop := ∀ j : Fin k₂, x (cB0 j) = 1
  have hA1 : ∀ i, (if cA i = t then (if ∀ i', x (cB i') = 1 then 1 - x t else x t) else x (cA i)) = x (cA i) :=
    fun i => ite_eq_right_iff.mpr fun h => absurd h (hAt i)
  have hB1 : ∀ j, (if cB0 j = t then (if ∀ i', x (cB i') = 1 then 1 - x t else x t) else x (cB0 j)) = x (cB0 j) :=
    fun j => ite_eq_right_iff.mpr fun h => absurd h (hBt j)
  have hb1 : (if b = t then (if ∀ i', x (cB i') = 1 then 1 - x t else x t) else x b) = x b :=
    ite_eq_right_iff.mpr fun h => absurd h hbt
  -- Evaluate the 4 steps by direct case analysis on `P, Q, x b, x t`!
  let x1 := mcxEquiv cB t hcB_t x
  let x2 := mcxEquiv cA b hAb x1
  let x3 := mcxEquiv cB t hcB_t x2
  let x4 := mcxEquiv cA b hAb x3
  change x4 u = if u = t then (if ∀ i : Fin (k₁ + k₂), x (cAll i) = 1 then 1 - x t else x t) else x u
  have hx1_u : ∀ v, x1 v = if v = t then (if Q ∧ x b = 1 then 1 - x t else x t) else x v := fun v => by
    simp only [x1, mcxEquiv, Equiv.coe_fn_mk, hB_iff, Q]
  have hx1_A : ∀ i, x1 (cA i) = x (cA i) := fun i => by rw [hx1_u, ite_eq_right_iff.mpr fun h => absurd h (hAt i)]
  have hx1_B : ∀ j, x1 (cB0 j) = x (cB0 j) := fun j => by rw [hx1_u, ite_eq_right_iff.mpr fun h => absurd h (hBt j)]
  have hx1_b : x1 b = x b := by rw [hx1_u, ite_eq_right_iff.mpr fun h => absurd h hbt]
  have hx2_u : ∀ v, x2 v = if v = b then (if P then 1 - x b else x b) else x1 v := fun v => by
    simp only [x2, mcxEquiv, Equiv.coe_fn_mk, hx1_A, hx1_b, P]
  have hx2_A : ∀ i, x2 (cA i) = x (cA i) := fun i => by
    rw [hx2_u, ite_eq_right_iff.mpr fun h => absurd h (hAb i), hx1_A]
  have hx2_B : ∀ j, x2 (cB0 j) = x (cB0 j) := fun j => by
    rw [hx2_u, ite_eq_right_iff.mpr fun h => absurd h (hBb j), hx1_B]
  have hx2_b : x2 b = if P then 1 - x b else x b := by rw [hx2_u, ite_eq_left_iff.mpr fun h => absurd rfl h]
  have hx2_t : x2 t = x1 t := by rw [hx2_u, ite_eq_right_iff.mpr fun h => absurd h.symm hbt]
  have hx3_u : ∀ v, x3 v = if v = t then (if Q ∧ x2 b = 1 then 1 - x1 t else x1 t) else x2 v := fun v => by
    simp only [x3, mcxEquiv, Equiv.coe_fn_mk, hB_iff, hx2_B, hx2_t, Q]
  have hx3_A : ∀ i, x3 (cA i) = x (cA i) := fun i => by
    rw [hx3_u, ite_eq_right_iff.mpr fun h => absurd h (hAt i), hx2_A]
  have hx3_b : x3 b = x2 b := by rw [hx3_u, ite_eq_right_iff.mpr fun h => absurd h hbt]
  have hx4_u : x4 u = if u = b then (if P then 1 - x2 b else x2 b) else x3 u := by
    simp only [x4, mcxEquiv, Equiv.coe_fn_mk, hx3_A, hx3_b, P]
  rw [hx4_u]
  simp only [hAll_iff]
  by_cases hub : u = b
  · subst hub
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_right_iff.mpr (fun h => absurd h hbt), hx2_b]
    by_cases hP : P
    · simp only [hP, ↓reduceIte]; rcases qbit_cases_s (x u) with h | h <;> simp [h]
    · simp [hP]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hub), hx3_u]
    by_cases hut : u = t
    · subst hut
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
        hx1_u, ite_eq_left_iff.mpr (fun h => absurd rfl h), hx2_b]
      by_cases hP : P <;> by_cases hQ : Q <;> rcases qbit_cases_s (x b) with hb | hb <;>
        rcases qbit_cases_s (x u) with hu | hu <;> (dsimp only [P, Q] at hP hQ ⊢; simp [hP, hQ, hb, hu])
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hut), ite_eq_right_iff.mpr (fun h => absurd h hut),
        hx2_u, ite_eq_right_iff.mpr (fun h => absurd h hub), hx1_u, ite_eq_right_iff.mpr (fun h => absurd h hut)]

lemma oneDirtyMcxWord_length_le {N : ℕ} (k : ℕ) (c : Fin k → Fin N) (t b : Fin N)
    (hc : ∀ i j, c i = c j → i = j) (hct : ∀ i, c i ≠ t) (hcb : ∀ i, c i ≠ b) (hbt : b ≠ t) :
    (oneDirtyMcxWord k c t b hc hct hcb hbt).length ≤ 120 * k + 6 := by
  unfold oneDirtyMcxWord
  split_ifs with h0 h1 h2 h3 h4
  · rw [pauliXWord_length]; omega
  · simp
  · rw [toffoliWord_length]; omega
  · dsimp only; rw [dirtyMcxWord_length]; omega
  · dsimp only; simp only [List.length_append, toffoliWord_length, dirtyMcxWord_length]; omega
  · dsimp only; simp only [List.length_append, dirtyMcxWord_length]; omega

theorem evalCliffordTWord_oneDirtyMcx {N : ℕ} (k : ℕ) (c : Fin k → Fin N) (t b : Fin N)
    (hc : ∀ i j, c i = c j → i = j) (hct : ∀ i, c i ≠ t) (hcb : ∀ i, c i ≠ b) (hbt : b ≠ t) :
    evalCliffordTWord (oneDirtyMcxWord k c t b hc hct hcb hbt) = permMat (mcxEquiv c t hct) := by
  unfold oneDirtyMcxWord
  split_ifs with h0 h1 h2 h3 h4
  · subst h0
    rw [evalCliffordTWord_pauliX]; congr 1; apply Equiv.ext; intro x; funext u
    simp only [flipBitEquiv, mcxEquiv, Equiv.coe_fn_mk]
    by_cases hut : u = t
    · subst hut; simp
    · simp [hut]
  · subst h1
    change cnotQubitGate (c ⟨0, by omega⟩) t * 1 = permMat (mcxEquiv c t hct)
    rw [Matrix.mul_one, cnotQubitGate_eq_permMat (c ⟨0, by omega⟩) t (hct ⟨0, by omega⟩)]
    congr 1; apply Equiv.ext; intro x; funext u
    simp only [cnotEquiv, mcxEquiv, Equiv.coe_fn_mk]
    by_cases hut : u = t
    · subst hut
      have hiff : x (c 0) = 1 ↔ ∀ i : Fin 1, x (c i) = 1 :=
        ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩
      by_cases h : x (c 0) = 1
      · simp [h, hiff.mp h]
      · simp [h, show ¬ ∀ i : Fin 1, x (c i) = 1 from fun ha => h (hiff.mpr ha)]
    · simp [hut]
  · subst h2
    rw [evalCliffordTWord_toffoli]; congr 1; apply Equiv.ext; intro x; funext u
    simp only [toffoliEquiv, mcxEquiv, Equiv.coe_fn_mk]
    by_cases hut : u = t
    · subst hut
      have hiff : (x (c 0) = 1 ∧ x (c 1) = 1) ↔ ∀ i : Fin 2, x (c i) = 1 :=
        ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1, fun h => ⟨h 0, h 1⟩⟩
      by_cases h : x (c 0) = 1 ∧ x (c 1) = 1
      · simp [h, hiff.mp h]
      · simp [h, show ¬ ∀ i : Fin 2, x (c i) = 1 from fun ha => h (hiff.mpr ha)]
    · simp [hut]
  · subst h3
    dsimp only; rw [evalCliffordTWord_dirtyMcx]
  · subst h4
    dsimp only
    simp only [evalCliffordTWord_append, evalCliffordTWord_toffoli, evalCliffordTWord_dirtyMcx, permMat_mul]
    congr 1
    let cA : Fin 2 → Fin N := fun i => c ⟨i.val, by omega⟩
    let cB0 : Fin 2 → Fin N := fun j => c ⟨2 + j.val, by omega⟩
    let cB : Fin 3 → Fin N := ![c ⟨2, by omega⟩, c ⟨3, by omega⟩, b]
    have htoA : toffoliEquiv (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) b (hcb _) (hcb _) =
        mcxEquiv cA b (fun i => hcb ⟨i.val, by omega⟩) := by
      apply Equiv.ext; intro x; funext u; simp only [toffoliEquiv, mcxEquiv, Equiv.coe_fn_mk, cA]
      by_cases hub : u = b
      · subst hub
        have hiff : (x (c 0) = 1 ∧ x (c 1) = 1) ↔ ∀ i : Fin 2, x (c ⟨i.val, by omega⟩) = 1 :=
          ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1, fun h => ⟨h 0, h 1⟩⟩
        by_cases h : x (c 0) = 1 ∧ x (c 1) = 1
        · simp [h, hiff.mp h]
        · simp [h, show ¬ ∀ i : Fin 2, x (c ⟨i.val, by omega⟩) = 1 from fun ha => h (hiff.mpr ha)]
      · simp [hub]
    rw [htoA]
    have h4eq := mcx_abab_equiv cA cB0 t b hbt
      (fun i => hct _) (fun i => hcb _) (fun j => hct _) (fun j => hcb _)
      cB (fun j => by fin_cases j <;> rfl) rfl
      (fun i => by fin_cases i <;> first | exact hct _ | exact hbt)
      c (fun i => by rfl) (fun j => by rfl) hct
    simpa [Equiv.trans_assoc, cB] using h4eq
  · -- `k ≥ 5`
    dsimp only
    simp only [evalCliffordTWord_append, evalCliffordTWord_dirtyMcx, permMat_mul]
    congr 1
    let k₁ : ℕ := (k + 1) / 2
    let k₂ : ℕ := k - k₁
    have hk_eq : k₁ + k₂ = k := by omega
    have hk1_eq : (k₁ - 3) + 3 = k₁ := by omega
    have hk2_eq : (k₂ - 2) + 3 = k₂ + 1 := by omega
    let cA : Fin k₁ → Fin N := fun i => c ⟨i.val, by omega⟩
    let cB0 : Fin k₂ → Fin N := fun j => c ⟨k₁ + j.val, by omega⟩
    let cB : Fin (k₂ + 1) → Fin N := fun i => if h : i.val < k₂ then c ⟨k₁ + i.val, by omega⟩ else b
    let cAll : Fin (k₁ + k₂) → Fin N := fun i => c ⟨i.val, by omega⟩
    have hcA_eq : mcxEquiv (fun i : Fin ((k₁ - 3) + 3) => c ⟨i.val, by omega⟩) b (fun i => hcb _) =
        mcxEquiv cA b (fun i => hcb _) := by
      apply Equiv.ext; intro x; funext u; simp only [mcxEquiv, Equiv.coe_fn_mk, cA]
      by_cases hub : u = b
      · subst hub
        have hiff : (∀ i : Fin ((k₁ - 3) + 3), x (c ⟨i.val, by omega⟩) = 1) ↔
            (∀ i : Fin k₁, x (c ⟨i.val, by omega⟩) = 1) :=
          ⟨fun h i => h ⟨i.val, by omega⟩, fun h i => h ⟨i.val, by omega⟩⟩
        simp only [↓reduceIte, hiff]
      · simp [hub]
    have hcB_eq : mcxEquiv (fun i : Fin ((k₂ - 2) + 3) => if h : i.val < k₂ then c ⟨k₁ + i.val, by omega⟩ else b) t
          (fun i => by split_ifs with hi; exact hct _; exact hbt) =
        mcxEquiv cB t (fun i => by dsimp only [cB]; split_ifs with hi; exact hct _; exact hbt) := by
      apply Equiv.ext; intro x; funext u; simp only [mcxEquiv, Equiv.coe_fn_mk, cB]
      by_cases hut : u = t
      · subst hut
        have hiff : (∀ i : Fin ((k₂ - 2) + 3), x (if h : i.val < k₂ then c ⟨k₁ + i.val, by omega⟩ else b) = 1) ↔
            (∀ i : Fin (k₂ + 1), x (if h : i.val < k₂ then c ⟨k₁ + i.val, by omega⟩ else b) = 1) :=
          ⟨fun h i => h ⟨i.val, by omega⟩, fun h i => h ⟨i.val, by omega⟩⟩
        simp only [↓reduceIte, hiff]
      · simp [hut]
    have hcAll_eq : mcxEquiv cAll t (fun i => hct _) = mcxEquiv c t hct := by
      apply Equiv.ext; intro x; funext u; simp only [mcxEquiv, Equiv.coe_fn_mk, cAll]
      by_cases hut : u = t
      · subst hut
        have hiff : (∀ i : Fin (k₁ + k₂), x (c ⟨i.val, by omega⟩) = 1) ↔ (∀ i : Fin k, x (c i) = 1) :=
          ⟨fun h i => h ⟨i.val, by omega⟩, fun h i => h ⟨i.val, by omega⟩⟩
        simp only [↓reduceIte, hiff]
      · simp [hut]
    rw [hcA_eq, hcB_eq, ← hcAll_eq]
    have hstep := mcx_abab_equiv cA cB0 t b hbt
      (fun i => hct _) (fun i => hcb _) (fun j => hct _) (fun j => hcb _)
      cB (fun j => by simp [cB, cB0, j.isLt]) (by simp [cB])
      (fun i => by dsimp only [cB]; split_ifs with hi; exact hct _; exact hbt)
      cAll (fun i => rfl) (fun j => rfl) (fun i => hct _)
    simpa [Equiv.trans_assoc] using hstep

private lemma evalCliffordTWord_H_mcx_H {N k : ℕ} (c : Fin k → Fin N) (t : Fin N) (hct : ∀ i, c i ≠ t) :
    evalCliffordTWord [.H t] * permMat (mcxEquiv c t hct) * evalCliffordTWord [.H t] =
      Matrix.diagonal (fun x : QubitVec N =>
        if (∀ i : Fin k, x (c i) = 1) ∧ x t = 1 then (-1 : ℂ) else 1) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hH_eval : evalCliffordTWord ([.H t] : List (CliffordTGate N)) = liftSingleQubitGate t hadamard1Mat := by
    simp [evalCliffordTWord, evalCliffordTGate]
  rw [hH_eval]
  ext x y
  rw [Matrix.mul_assoc]
  have hL : ∀ (M : Matrix (QubitVec N) (QubitVec N) ℂ),
      (liftSingleQubitGate t hadamard1Mat * M) x y =
      hadamard1Mat (x t) 0 * M (Function.update x t 0) y +
      hadamard1Mat (x t) 1 * M (Function.update x t 1) y := fun M => by
    rw [Matrix.mul_apply]
    have hsupp : ∀ z : QubitVec N,
        z ≠ Function.update x t 0 → z ≠ Function.update x t 1 →
        liftSingleQubitGate t hadamard1Mat x z * M z y = 0 := fun z hz0 hz1 => by
      have hnot : ¬ ∀ j : Fin N, j ≠ t → x j = z j := by
        intro hall
        rcases qbit_cases_s (z t) with hzt | hzt
        · apply hz0; funext j; by_cases hjt : j = t
          · subst hjt; simp [hzt]
          · simp [hjt, (hall j hjt).symm]
        · apply hz1; funext j; by_cases hjt : j = t
          · subst hjt; simp [hzt]
          · simp [hjt, (hall j hjt).symm]
      simp [liftSingleQubitGate, hnot]
    have hne01 : Function.update x t 0 ≠ Function.update x t 1 := fun h => by
      have := congrFun h t; simp at this
    rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x t 0, Function.update x t 1} : Finset (QubitVec N)))]
    · rw [Finset.sum_pair hne01]
      have h0 : ∀ j : Fin N, j ≠ t → x j = Function.update x t 0 j := fun j hj => by simp [hj]
      have h1 : ∀ j : Fin N, j ≠ t → x j = Function.update x t 1 j := fun j hj => by simp [hj]
      simp only [liftSingleQubitGate, Function.update_self]
      rw [ite_eq_left h0, ite_eq_left h1]
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact hsupp z hz.1 hz.2
  have hPM : ∀ z : QubitVec N,
      (permMat (mcxEquiv c t hct) * liftSingleQubitGate t hadamard1Mat) z y =
      liftSingleQubitGate t hadamard1Mat (mcxEquiv c t hct z) y := fun z => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (mcxEquiv c t hct z)]
    · have hinv : mcxEquiv c t hct (mcxEquiv c t hct z) = z := (mcxEquiv c t hct).left_inv z
      simp [permMat, hinv]
    · intro w _ hw
      have hinv_w : mcxEquiv c t hct (mcxEquiv c t hct w) = w := (mcxEquiv c t hct).left_inv w
      have hne : z ≠ mcxEquiv c t hct w := fun h => hw (by rw [h, hinv_w])
      simp [permMat, hne]
    · simp
  rw [hL, hPM, hPM]
  simp only [liftSingleQubitGate, Matrix.diagonal_apply]
  by_cases ho : ∀ j : Fin N, j ≠ t → x j = y j
  · have hmcx_ne : ∀ (b : Qubit) (j : Fin N), j ≠ t → mcxEquiv c t hct (Function.update x t b) j = y j :=
      fun b j hj => by simp [mcxEquiv, hj, ho j hj]
    have hmcx_c : ∀ (b : Qubit) (i : Fin k), Function.update x t b (c i) = x (c i) :=
      fun b i => Function.update_of_ne (hct i) b x
    rw [ite_eq_left (hmcx_ne 0), ite_eq_left (hmcx_ne 1)]
    have hmcx_t : ∀ b : Qubit,
        mcxEquiv c t hct (Function.update x t b) t = if ∀ i : Fin k, x (c i) = 1 then 1 - b else b :=
      fun b => by simp [mcxEquiv, hmcx_c]
    rw [hmcx_t 0, hmcx_t 1]
    have hxy_iff : x = y ↔ x t = y t :=
      ⟨fun h => congrFun h t, fun h => funext fun j => if hj : j = t then hj ▸ h else ho j hj⟩
    by_cases hall : ∀ i : Fin k, x (c i) = 1
    · rw [ite_true_of hall, ite_true_of hall]
      rcases qbit_cases_s (x t) with hxt | hxt <;> rcases qbit_cases_s (y t) with hyt | hyt
      · have hxy : x = y := hxy_iff.mpr (hxt.trans hyt.symm)
        rw [ite_true_of hxy]
        simp only [hxt, hyt, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide,
          show (0 : Qubit) ≠ 1 by decide, and_false, ↓reduceIte, hadamard1Mat, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq2]; norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hxt, hyt] at this; exact absurd this (by decide)
        rw [ite_false_of hxy]
        simp only [hxt, hyt, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide,
          hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul]; ring
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hxt, hyt] at this; exact absurd this (by decide)
        rw [ite_false_of hxy]
        simp only [hxt, hyt, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide,
          hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul]; ring
      · have hxy : x = y := hxy_iff.mpr (hxt.trans hyt.symm)
        rw [ite_true_of hxy]
        simp only [hxt, hyt, hall, show (1 : Qubit) - 0 = 1 by decide,
          show (1 : Qubit) - 1 = 0 by decide, hadamard1Mat, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq2]; norm_num
    · rw [ite_false_of hall, ite_false_of hall]
      have hna : ¬ ((∀ i : Fin k, x (c i) = 1) ∧ x t = 1) := fun h => hall h.1
      rcases qbit_cases_s (x t) with hxt | hxt <;> rcases qbit_cases_s (y t) with hyt | hyt
      · have hxy : x = y := hxy_iff.mpr (hxt.trans hyt.symm)
        rw [ite_true_of hxy, ite_false_of hna]
        simp only [hxt, hyt, hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq2]; norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hxt, hyt] at this; exact absurd this (by decide)
        rw [ite_false_of hxy]
        simp only [hxt, hyt, hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]; ring
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hxt, hyt] at this; exact absurd this (by decide)
        rw [ite_false_of hxy]
        simp only [hxt, hyt, hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]; ring
      · have hxy : x = y := hxy_iff.mpr (hxt.trans hyt.symm)
        rw [ite_true_of hxy, ite_false_of hna]
        simp only [hxt, hyt, hadamard1Mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq2]; norm_num
  · have hxy : x ≠ y := fun h => ho (fun j _ => congrFun h j)
    have hnot : ∀ b : Qubit, ¬ ∀ j : Fin N, j ≠ t → mcxEquiv c t hct (Function.update x t b) j = y j :=
      fun b hall => ho (fun j hj => by simpa [mcxEquiv, hj] using hall j hj)
    simp [hxy, hnot]

/-- Involutive bit-flip permutation on every wire `wires i` with `pat i = 0`. -/
def patternFlipXEquiv {N w : ℕ} (wires : Fin w → Fin N) (pat : Fin w → Qubit)
    (_hwires : ∀ i j, wires i = wires j → i = j) : QubitVec N ≃ QubitVec N where
  toFun x u :=
    if h : ∃ i : Fin w, wires i = u then
      if pat (Classical.choose h) = 0 then 1 - x u else x u
    else x u
  invFun x u :=
    if h : ∃ i : Fin w, wires i = u then
      if pat (Classical.choose h) = 0 then 1 - x u else x u
    else x u
  left_inv x := funext fun u => by
    by_cases h : ∃ i : Fin w, wires i = u
    · simp only [h, ↓reduceDIte]
      by_cases hp : pat (Classical.choose h) = 0
      · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
      · simp [hp]
    · simp [h]
  right_inv x := funext fun u => by
    by_cases h : ∃ i : Fin w, wires i = u
    · simp only [h, ↓reduceDIte]
      by_cases hp : pat (Classical.choose h) = 0
      · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
      · simp [hp]
    · simp [h]

private lemma patternFlipXEquiv_apply_wire {N w : ℕ} (wires : Fin w → Fin N) (pat : Fin w → Qubit)
    (hwires : ∀ i j, wires i = wires j → i = j) (x : QubitVec N) (i : Fin w) :
    patternFlipXEquiv wires pat hwires x (wires i) = if pat i = 0 then 1 - x (wires i) else x (wires i) := by
  have hex : ∃ j : Fin w, wires j = wires i := ⟨i, rfl⟩
  simp only [patternFlipXEquiv, Equiv.coe_fn_mk, hex, ↓reduceDIte]
  rw [hwires _ _ (Classical.choose_spec hex)]

private lemma evalCliffordTWord_patternFlipX {N w : ℕ} (wires : Fin w → Fin N) (pat : Fin w → Qubit)
    (hwires : ∀ i j, wires i = wires j → i = j) :
    evalCliffordTWord (patternFlipXWord wires pat) = permMat (patternFlipXEquiv wires pat hwires) := by
  -- Prove for an arbitrary prefix `L : List (Fin w)` with `L.Nodup`.
  have hgen : ∀ (L : List (Fin w)), L.Nodup →
      evalCliffordTWord (L.flatMap fun i => if pat i = 0 then pauliXWord (wires i) else []) =
      permMat
        ({ toFun := fun (x : QubitVec N) u =>
            if h : ∃ i ∈ L, wires i = u then
              if pat (Classical.choose h) = 0 then 1 - x u else x u
            else x u
           invFun := fun (x : QubitVec N) u =>
            if h : ∃ i ∈ L, wires i = u then
              if pat (Classical.choose h) = 0 then 1 - x u else x u
            else x u
           left_inv := fun x => funext fun u => by
            by_cases h : ∃ i ∈ L, wires i = u
            · simp only [h, ↓reduceDIte]
              by_cases hp : pat (Classical.choose h) = 0
              · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
              · simp [hp]
            · simp [h]
           right_inv := fun x => funext fun u => by
            by_cases h : ∃ i ∈ L, wires i = u
            · simp only [h, ↓reduceDIte]
              by_cases hp : pat (Classical.choose h) = 0
              · simp only [hp, ↓reduceIte]; rcases qbit_cases_s (x u) with hu | hu <;> simp [hu]
              · simp [hp]
            · simp [h] } : QubitVec N ≃ QubitVec N) := by
    intro L hnd
    induction L with
    | nil =>
        simp only [List.flatMap_nil, evalCliffordTWord]
        rw [← permMat_one]; congr 1; apply Equiv.ext; intro x; funext u; simp
    | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, evalCliffordTWord_append, ih hnd.2]
        by_cases hpa : pat a = 0
        · simp only [hpa, ↓reduceIte, evalCliffordTWord_pauliX, permMat_mul]
          congr 1; apply Equiv.ext; intro x; funext u
          simp only [Equiv.trans_apply, flipBitEquiv, Equiv.coe_fn_mk]
          by_cases hua : u = wires a
          · subst hua
            have hnot_rest : ¬ ∃ i ∈ rest, wires i = wires a := fun ⟨i, hi, heq⟩ => hnd.1 (hwires _ _ heq ▸ hi)
            have hex_cons : ∃ i ∈ a :: rest, wires i = wires a := ⟨a, List.mem_cons_self, rfl⟩
            have hch : Classical.choose hex_cons = a := hwires _ _ (Classical.choose_spec hex_cons).2
            rw [Function.update_self, dite_false_of hnot_rest, dite_true_of hex_cons, hch, ite_true_of hpa]
          · rw [Function.update_of_ne hua]
            by_cases hex_r : ∃ i ∈ rest, wires i = u
            · obtain ⟨i0, hi0, hwi0⟩ := hex_r
              have hex_r' : ∃ i ∈ rest, wires i = u := ⟨i0, hi0, hwi0⟩
              have hex_c : ∃ i ∈ a :: rest, wires i = u := ⟨i0, List.mem_cons_of_mem a hi0, hwi0⟩
              have hch_r : Classical.choose hex_r' = i0 :=
                hwires _ _ ((Classical.choose_spec hex_r').2.trans hwi0.symm)
              have hch_c : Classical.choose hex_c = i0 :=
                hwires _ _ ((Classical.choose_spec hex_c).2.trans hwi0.symm)
              rw [dite_true_of hex_r', dite_true_of hex_c, hch_r, hch_c]
            · have hnex_c : ¬ ∃ i ∈ a :: rest, wires i = u := by
                rintro ⟨i, hi, hwi⟩
                rcases List.mem_cons.mp hi with rfl | hir
                · exact hua hwi.symm
                · exact hex_r ⟨i, hir, hwi⟩
              rw [dite_false_of hex_r, dite_false_of hnex_c]
        · simp only [hpa, ↓reduceIte, evalCliffordTWord, Matrix.one_mul]
          congr 1; apply Equiv.ext; intro x; funext u; simp only [Equiv.coe_fn_mk]
          by_cases hua : u = wires a
          · subst hua
            have hnot_rest : ¬ ∃ i ∈ rest, wires i = wires a := fun ⟨i, hi, heq⟩ => hnd.1 (hwires _ _ heq ▸ hi)
            have hex_cons : ∃ i ∈ a :: rest, wires i = wires a := ⟨a, List.mem_cons_self, rfl⟩
            have hch : Classical.choose hex_cons = a := hwires _ _ (Classical.choose_spec hex_cons).2
            rw [dite_false_of hnot_rest, dite_true_of hex_cons, hch, ite_false_of hpa]
          · by_cases hex_r : ∃ i ∈ rest, wires i = u
            · obtain ⟨i0, hi0, hwi0⟩ := hex_r
              have hex_r' : ∃ i ∈ rest, wires i = u := ⟨i0, hi0, hwi0⟩
              have hex_c : ∃ i ∈ a :: rest, wires i = u := ⟨i0, List.mem_cons_of_mem a hi0, hwi0⟩
              have hch_r : Classical.choose hex_r' = i0 :=
                hwires _ _ ((Classical.choose_spec hex_r').2.trans hwi0.symm)
              have hch_c : Classical.choose hex_c = i0 :=
                hwires _ _ ((Classical.choose_spec hex_c).2.trans hwi0.symm)
              rw [dite_true_of hex_r', dite_true_of hex_c, hch_r, hch_c]
            · have hnex_c : ¬ ∃ i ∈ a :: rest, wires i = u := by
                rintro ⟨i, hi, hwi⟩
                rcases List.mem_cons.mp hi with rfl | hir
                · exact hua hwi.symm
                · exact hex_r ⟨i, hir, hwi⟩
              rw [dite_false_of hex_r, dite_false_of hnex_c]
  have hfin := hgen (List.finRange w) (List.nodup_finRange w)
  rw [patternFlipXWord, hfin]; congr 1; apply Equiv.ext; intro x; funext u
  simp only [patternFlipXEquiv, Equiv.coe_fn_mk]
  by_cases hex : ∃ i : Fin w, wires i = u
  · obtain ⟨i0, hi0⟩ := hex
    have hex' : ∃ i : Fin w, wires i = u := ⟨i0, hi0⟩
    have hexL : ∃ i ∈ List.finRange w, wires i = u := ⟨i0, List.mem_finRange i0, hi0⟩
    have hch1 : Classical.choose hexL = i0 := hwires _ _ ((Classical.choose_spec hexL).2.trans hi0.symm)
    have hch2 : Classical.choose hex' = i0 := hwires _ _ ((Classical.choose_spec hex').trans hi0.symm)
    rw [dite_true_of hexL, dite_true_of hex', hch1, hch2]
  · have hnexL : ¬ ∃ i ∈ List.finRange w, wires i = u := fun ⟨i, _, hi⟩ => hex ⟨i, hi⟩
    rw [dite_false_of hnexL, dite_false_of hex]

lemma patternFlipXWord_length_le {N w : ℕ} (wires : Fin w → Fin N) (pat : Fin w → Qubit) :
    (patternFlipXWord wires pat).length ≤ 6 * w := by
  unfold patternFlipXWord
  rw [List.length_flatMap]
  have hle : ∀ i ∈ List.finRange w, (if pat i = 0 then pauliXWord (wires i) else []).length ≤ 6 := fun i _ => by
    split_ifs <;> simp [pauliXWord_length]
  calc (List.map (fun i => (if pat i = 0 then pauliXWord (wires i) else []).length) (List.finRange w)).sum
      ≤ (List.map (fun _ => 6) (List.finRange w)).sum :=
        List.sum_le_sum (fun i hi => by simpa using hle i hi)
    _ = 6 * w := by simp [List.length_finRange]; ring

lemma mczPatternDirtyWord_length_le {N w : ℕ} (hw : 1 ≤ w) (wires : Fin w → Fin N) (pat : Fin w → Qubit)
    (hwires : ∀ i j, wires i = wires j → i = j)
    (hdirty : 4 ≤ w → { b : Fin N // ∀ i, wires i ≠ b }) :
    (mczPatternDirtyWord hw wires pat hwires hdirty).length ≤ 132 * w + 16 := by
  have hx := patternFlipXWord_length_le wires pat
  unfold mczPatternDirtyWord
  simp only [List.length_append]
  split_ifs with h1 h2 h3
  · rw [pauliZWord_length]; omega
  · simp; omega
  · simp [toffoliWord_length]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have hm := oneDirtyMcxWord_length_le (w - 1) (fun i => wires ⟨i.val, by omega⟩) (wires ⟨w - 1, by omega⟩)
      (hdirty (by omega)).val
      (fun i j h => Fin.ext (by have := congrArg Fin.val (hwires _ _ h); simpa using this))
      (fun i h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
      (fun i => (hdirty (by omega)).property ⟨i.val, by omega⟩)
      ((hdirty (by omega)).property ⟨w - 1, by omega⟩).symm
    omega

/-- **Main Exact Reflection Theorem (`evalCliffordTWord_mczPatternDirtyWord`):**
    `mczPatternDirtyWord` realizes the EXACT diagonal phase reflection
    `I - 2 |pat⟩⟨pat|` on `wires`, leaving ALL other wires (including the 1 dirty ancilla!) untouched! -/
theorem evalCliffordTWord_mczPatternDirtyWord {N w : ℕ} (hw : 1 ≤ w) (wires : Fin w → Fin N)
    (pat : Fin w → Qubit) (hwires : ∀ i j, wires i = wires j → i = j)
    (hdirty : 4 ≤ w → { b : Fin N // ∀ i, wires i ≠ b }) :
    evalCliffordTWord (mczPatternDirtyWord hw wires pat hwires hdirty) =
      Matrix.diagonal (fun x : QubitVec N => if ∀ i : Fin w, x (wires i) = pat i then (-1 : ℂ) else 1) := by
  have hconj_diag : ∀ (π : QubitVec N ≃ QubitVec N) (hinv : π.symm = π) (f : QubitVec N → ℂ),
      permMat π * Matrix.diagonal f * permMat π = Matrix.diagonal (fun x => f (π x)) := by
    intro π hinv f; ext x y
    simp only [Matrix.mul_apply, permMat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π y)]
    · simp only [↓reduceIte, mul_one]
      have hππ : ∀ z, π (π z) = z := fun z => by have h1 := π.apply_symm_apply z; rwa [hinv] at h1
      rw [Finset.sum_eq_single (π y)]
      · by_cases hxy : x = y
        · subst hxy; simp [hππ]
        · have hne : x ≠ π (π y) := by rw [hππ]; exact hxy
          simp [hxy, hne]
      · intro z _ hz; simp [hz]
      · simp
    · intro z _ hz; have hne : z ≠ π y := hz; simp [hne]
    · simp
  have hcore :
      evalCliffordTWord (let tgt : Fin N := wires ⟨w - 1, by omega⟩
        if hw1 : w = 1 then pauliZWord tgt
        else if hw2 : w = 2 then
          [.H tgt, .CNOT (wires ⟨0, by omega⟩) tgt
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega), .H tgt]
        else if hw3 : w = 3 then
          [.H tgt] ++ toffoliWord (wires ⟨0, by omega⟩) (wires ⟨1, by omega⟩) tgt
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega) ++ [.H tgt]
        else
          let b := hdirty (by omega)
          let ctrls : Fin (w - 1) → Fin N := fun i => wires ⟨i.val, by omega⟩
          ([.H tgt] : List (CliffordTGate N)) ++ oneDirtyMcxWord (w - 1) ctrls tgt b.val
            (fun i j h => Fin.ext (by have := congrArg Fin.val (hwires _ _ h); simpa using this))
            (fun i h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
            (fun i => b.property ⟨i.val, by omega⟩)
            (b.property ⟨w - 1, by omega⟩).symm ++ [.H tgt]) =
      Matrix.diagonal (fun x : QubitVec N => if ∀ i : Fin w, x (wires i) = 1 then (-1 : ℂ) else 1) := by
    dsimp only
    split_ifs with hw1 hw2 hw3
    · subst hw1
      rw [evalCliffordTWord_pauliZ]
      congr 1; funext x
      have hiff : x (wires 0) = 1 ↔ ∀ i : Fin 1, x (wires i) = 1 :=
        ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩
      by_cases h : x (wires 0) = 1
      · simp [h, hiff.mp h]
      · simp [h, show ¬ ∀ i : Fin 1, x (wires i) = 1 from fun ha => h (hiff.mpr ha)]
    · subst hw2
      have hsplit : ([CliffordTGate.H (wires ⟨1, by omega⟩),
          .CNOT (wires ⟨0, by omega⟩) (wires ⟨1, by omega⟩) _,
          .H (wires ⟨1, by omega⟩)] : List (CliffordTGate N)) =
        [.H (wires 1)] ++ [.CNOT (wires 0) (wires 1) (fun h => absurd (hwires _ _ h) (by decide))] ++ [.H (wires 1)] := rfl
      rw [hsplit, evalCliffordTWord_append, evalCliffordTWord_append]
      have hcnot_eq : evalCliffordTWord ([.CNOT (wires 0) (wires 1) (fun h => absurd (hwires _ _ h) (by decide))] : List (CliffordTGate N)) =
          permMat (mcxEquiv (fun _ : Fin 1 => wires 0) (wires 1) (fun _ h => absurd (hwires _ _ h) (by decide))) := by
        change cnotQubitGate (wires 0) (wires 1) * 1 = _
        rw [Matrix.mul_one, cnotQubitGate_eq_permMat (wires 0) (wires 1) (fun h => absurd (hwires _ _ h) (by decide))]
        congr 1; apply Equiv.ext; intro x; funext u; simp only [cnotEquiv, mcxEquiv, Equiv.coe_fn_mk]
        by_cases hu : u = wires 1
        · subst hu; simp
        · simp [hu]
      rw [hcnot_eq, evalCliffordTWord_H_mcx_H]
      congr 1; funext x
      have hiff : ((∀ _ : Fin 1, x (wires 0) = 1) ∧ x (wires 1) = 1) ↔ ∀ i : Fin 2, x (wires i) = 1 :=
        ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0 0; exact h1, fun h => ⟨fun _ => h 0, h 1⟩⟩
      by_cases h : (∀ _ : Fin 1, x (wires 0) = 1) ∧ x (wires 1) = 1
      · rw [ite_true_of h, ite_true_of (hiff.mp h)]
      · rw [ite_false_of h, ite_false_of (fun ha => h (hiff.mpr ha))]
    · subst hw3
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_toffoli]
      have htof : toffoliEquiv (wires ⟨0, by omega⟩) (wires ⟨1, by omega⟩) (wires ⟨3 - 1, by omega⟩)
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega)
            (fun h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega) =
          mcxEquiv (fun i : Fin 2 => wires ⟨i.val, by omega⟩) (wires ⟨3 - 1, by omega⟩)
            (fun i h => by have := congrArg Fin.val (hwires _ _ h); dsimp at this; omega) := by
        apply Equiv.ext; intro x; funext u; simp only [toffoliEquiv, mcxEquiv, Equiv.coe_fn_mk]
        by_cases hu : u = wires ⟨3 - 1, by omega⟩
        · subst hu
          have hiff : (x (wires ⟨0, by omega⟩) = 1 ∧ x (wires ⟨1, by omega⟩) = 1) ↔
              ∀ i : Fin 2, x (wires ⟨i.val, by omega⟩) = 1 :=
            ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1, fun h => ⟨h 0, h 1⟩⟩
          by_cases h : x (wires ⟨0, by omega⟩) = 1 ∧ x (wires ⟨1, by omega⟩) = 1
          · rw [ite_true_of h, ite_true_of (hiff.mp h)]
          · rw [ite_false_of h, ite_false_of (fun ha => h (hiff.mpr ha))]
        · simp
      rw [htof, evalCliffordTWord_H_mcx_H]
      congr 1; funext x
      have hiff : ((∀ i : Fin 2, x (wires ⟨i.val, by omega⟩) = 1) ∧ x (wires ⟨3 - 1, by omega⟩) = 1) ↔
          ∀ i : Fin 3, x (wires i) = 1 :=
        ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0 0; exact h0 1; exact h1,
         fun h => ⟨fun i => h ⟨i.val, by omega⟩, h 2⟩⟩
      by_cases h : (∀ i : Fin 2, x (wires ⟨i.val, by omega⟩) = 1) ∧ x (wires ⟨3 - 1, by omega⟩) = 1
      · rw [ite_true_of h, ite_true_of (hiff.mp h)]
      · rw [ite_false_of h, ite_false_of (fun ha => h (hiff.mpr ha))]
    · rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_oneDirtyMcx,
        evalCliffordTWord_H_mcx_H]
      congr 1; funext x
      have hiff : ((∀ i : Fin (w - 1), x (wires ⟨i.val, by omega⟩) = 1) ∧ x (wires ⟨w - 1, by omega⟩) = 1) ↔
          ∀ i : Fin w, x (wires i) = 1 := by
        constructor
        · rintro ⟨hpre, hlast⟩ i
          by_cases hi : i.val < w - 1
          · exact hpre ⟨i.val, hi⟩
          · have heq : i = ⟨w - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            rwa [heq]
        · intro h; exact ⟨fun i => h ⟨i.val, by omega⟩, h ⟨w - 1, by omega⟩⟩
      by_cases h : (∀ i : Fin (w - 1), x (wires ⟨i.val, by omega⟩) = 1) ∧ x (wires ⟨w - 1, by omega⟩) = 1
      · rw [ite_true_of h, ite_true_of (hiff.mp h)]
      · rw [ite_false_of h, ite_false_of (fun ha => h (hiff.mpr ha))]
  unfold mczPatternDirtyWord
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_patternFlipX wires pat hwires,
    hcore, hconj_diag _ rfl]
  congr 1; funext x
  have hiff : (∀ i : Fin w, patternFlipXEquiv wires pat hwires x (wires i) = 1) ↔
      (∀ i : Fin w, x (wires i) = pat i) := by
    constructor <;> intro h i
    · have hi := h i
      rw [patternFlipXEquiv_apply_wire] at hi
      rcases qbit_cases_s (pat i) with hp | hp <;> rcases qbit_cases_s (x (wires i)) with hx | hx <;>
        simp_all
    · rw [patternFlipXEquiv_apply_wire, h i]
      rcases qbit_cases_s (pat i) with hp | hp <;> simp [hp]
  by_cases h : ∀ i : Fin w, x (wires i) = pat i
  · simp [h, hiff.mpr h]
  · simp [h, show ¬ ∀ i : Fin w, patternFlipXEquiv wires pat hwires x (wires i) = 1 from fun ha => h (hiff.mp ha)]

/-! ### 2B. Wire Layout & Exact Reflection Matrix Equalities for Corollary L.1 -/

/-- Number of extra scratch qubits in `stage1Qubits n a_H` (`0` when `1 + a_H + n ≤ 3`, `1` otherwise). -/
def stage1ExtraScratch (n a_H : ℕ) : ℕ := stage1Qubits n a_H - (1 + a_H + n)

lemma stage1Qubits_eq_add_scratch (n a_H : ℕ) :
    stage1Qubits n a_H = (1 + a_H + n) + stage1ExtraScratch n a_H := by
  have := stage1Qubits_ge_reg n a_H; unfold stage1ExtraScratch; omega

/-- Canonical wire equivalence packing `(Qubit × (QubitVec a_H × QubitVec n)) × QubitVec (stage1ExtraScratch n a_H)`
    onto `QubitVec (stage1Qubits n a_H)` (`0` = flag, `1..a_H` = ancilla, `1+a_H..a_H+n` = data,
    optional last wire = scratch). -/
def stage1WireEquiv (n a_H : ℕ) :
    (Qubit × (QubitVec a_H × QubitVec n)) × QubitVec (stage1ExtraScratch n a_H) ≃
      QubitVec (stage1Qubits n a_H) where
  toFun p k :=
    if h0 : k.val = 0 then p.1.1
    else if h1 : k.val < 1 + a_H then p.1.2.1 ⟨k.val - 1, by omega⟩
    else if h2 : k.val < 1 + a_H + n then p.1.2.2 ⟨k.val - (1 + a_H), by omega⟩
    else p.2 ⟨k.val - (1 + a_H + n), by have := k.isLt; unfold stage1ExtraScratch; omega⟩
  invFun x :=
    ((x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩,
      (fun i => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩,
       fun j => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)),
     fun s => x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩)
  left_inv p := by
    rcases p with ⟨⟨b, ⟨av, xv⟩⟩, sv⟩
    apply Prod.ext
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · funext i; simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte,
            show 1 + i.val < 1 + a_H by omega, Nat.add_sub_cancel_left]
        · funext j
          have h0 : 1 + a_H + j.val ≠ 0 := by omega
          have h1 : ¬ (1 + a_H + j.val < 1 + a_H) := by omega
          have h2 : 1 + a_H + j.val < 1 + a_H + n := by omega
          simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
    · funext s
      have h0 : 1 + a_H + n + s.val ≠ 0 := by omega
      have h1 : ¬ (1 + a_H + n + s.val < 1 + a_H) := by omega
      have h2 : ¬ (1 + a_H + n + s.val < 1 + a_H + n) := by omega
      simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv x := funext fun k => by
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
    · by_cases h1 : k.val < 1 + a_H
      · simp only [h0, h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      · by_cases h2 : k.val < 1 + a_H + n
        · simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        · simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega

/-- Lift a matrix on `Qubit × (QubitVec a_H × QubitVec n)` to `QubitVec (stage1Qubits n a_H)`
    acting as identity on the optional scratch register. -/
def liftStage1Mat {n a_H : ℕ}
    (M : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ) :
    Matrix (QubitVec (stage1Qubits n a_H)) (QubitVec (stage1Qubits n a_H)) ℂ :=
  fun x y =>
    (M ⊗ₖ (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) (QubitVec (stage1ExtraScratch n a_H)) ℂ))
      ((stage1WireEquiv n a_H).symm x) ((stage1WireEquiv n a_H).symm y)

lemma liftStage1Mat_one (n a_H : ℕ) :
    liftStage1Mat (n := n) (a_H := a_H) 1 = 1 := by
  ext x y; simp only [liftStage1Mat, Matrix.one_kronecker_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, (stage1WireEquiv n a_H).symm.injective.ne h]

lemma liftStage1Mat_mul {n a_H : ℕ}
    (A B : Matrix (Qubit × (QubitVec a_H × QubitVec n)) (Qubit × (QubitVec a_H × QubitVec n)) ℂ) :
    liftStage1Mat (A * B) = liftStage1Mat A * liftStage1Mat B := by
  ext x y
  simp only [liftStage1Mat, Matrix.mul_apply]
  rw [← Equiv.sum_comp (stage1WireEquiv n a_H)]
  have h1 : ∀ z, ((A ⊗ₖ (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) _ ℂ))
      ((stage1WireEquiv n a_H).symm x) ((stage1WireEquiv n a_H).symm (stage1WireEquiv n a_H z))) *
      ((B ⊗ₖ (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) _ ℂ))
      ((stage1WireEquiv n a_H).symm (stage1WireEquiv n a_H z)) ((stage1WireEquiv n a_H).symm y)) =
      (A ⊗ₖ (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) _ ℂ)) ((stage1WireEquiv n a_H).symm x) z *
      (B ⊗ₖ (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) _ ℂ)) z ((stage1WireEquiv n a_H).symm y) := by
    intro z; simp
  simp_rw [h1]
  have hmul := congrFun₂ (Matrix.mul_kronecker_mul A B
    (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) (QubitVec (stage1ExtraScratch n a_H)) ℂ)
    (1 : Matrix (QubitVec (stage1ExtraScratch n a_H)) (QubitVec (stage1ExtraScratch n a_H)) ℂ))
    ((stage1WireEquiv n a_H).symm x) ((stage1WireEquiv n a_H).symm y)
  simpa [Matrix.mul_apply] using hmul

/-- **Exact Clifford+T Realization of `ctrlOnFlag (reflAllZeroMat a_H n)`:** -/
theorem evalCliffordTWord_ctrlReflAllZeroWord (n a_H : ℕ) :
    evalCliffordTWord (ctrlReflAllZeroWord n a_H) =
      liftStage1Mat (ctrlOnFlag (reflAllZeroMat a_H n)) := by
  rw [ctrlReflAllZeroWord, evalCliffordTWord_mczPatternDirtyWord]
  ext x y
  simp only [Matrix.diagonal_apply, liftStage1Mat, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ctrlOnFlag, Matrix.of_apply, reflAllZeroMat, stage1WireEquiv, Equiv.coe_fn_symm_mk]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have hiff : (∀ i : Fin (1 + a_H + n),
        x ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0) ↔
        (x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ = 1 ∧
          ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0 ∧
           (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0)) := by
      constructor
      · intro h
        refine ⟨by simpa using h ⟨0, by omega⟩, funext fun i => ?_, funext fun j => ?_⟩
        · have hi := h ⟨1 + i.val, by omega⟩; simpa using hi
        · have hj := h ⟨1 + a_H + j.val, by omega⟩
          have hne : 1 + a_H + j.val ≠ 0 := by omega
          simpa [hne] using hj
      · rintro ⟨h0, ha, hx⟩ i
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa using h0
        · by_cases hi1 : i.val < 1 + a_H
          · have h1 := congrFun ha ⟨i.val - 1, by omega⟩
            have hidx : (⟨1 + (i.val - 1), by have := stage1Qubits_ge_reg n a_H; omega⟩ : Fin (stage1Qubits n a_H)) =
                ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩ := by ext; dsimp; omega
            rw [hidx] at h1; simpa [hi0] using h1
          · have h2 := congrFun hx ⟨i.val - (1 + a_H), by omega⟩
            have hidx : (⟨1 + a_H + (i.val - (1 + a_H)), by have := stage1Qubits_ge_reg n a_H; omega⟩ :
                Fin (stage1Qubits n a_H)) =
                ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩ := by ext; dsimp; omega
            rw [hidx] at h2; simpa [hi0] using h2
    by_cases hflag : x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ = 1
    · by_cases haz : (fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0 ∧
          (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0
      · have hL := hiff.mpr ⟨hflag, haz⟩
        rw [ite_true_of hL]; simp [hflag, haz]
      · have hL : ¬ ∀ i : Fin (1 + a_H + n),
            x ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0 :=
          fun h => haz (hiff.mp h).2
        rw [ite_false_of hL]; simp [hflag, haz]
    · have hL : ¬ ∀ i : Fin (1 + a_H + n),
          x ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0 :=
        fun h => hflag (hiff.mp h).1
      rw [ite_false_of hL]; simp [hflag]
  · simp only [hxy, ↓reduceIte]
    have hne : (stage1WireEquiv n a_H).symm x ≠ (stage1WireEquiv n a_H).symm y :=
      (stage1WireEquiv n a_H).symm.injective.ne hxy
    by_cases hs : (fun s : Fin (stage1ExtraScratch n a_H) =>
          x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) =
        (fun s : Fin (stage1ExtraScratch n a_H) =>
          y ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩)
    · simp only [hs, ↓reduceIte, mul_one]
      have hne1 : ((x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩,
          ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
           (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)))) ≠
        ((y ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩,
          ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
           (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)))) :=
        fun h => hne (Prod.ext h hs)
      by_cases hf : x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ =
          y ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩
      · have hne2 : ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) ≠
          ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) :=
          fun h => hne1 (Prod.ext hf h)
        simp [hf, hne2]
      · simp [hf]
    · simp [hs]

/-- **Exact Clifford+T Realization of `ctrlOnFlag (reflCleanBlockMat a_H n)`:** -/
theorem evalCliffordTWord_ctrlReflCleanBlockWord (n a_H : ℕ) :
    evalCliffordTWord (ctrlReflCleanBlockWord n a_H) =
      liftStage1Mat (ctrlOnFlag (reflCleanBlockMat a_H n)) := by
  rw [ctrlReflCleanBlockWord, evalCliffordTWord_mczPatternDirtyWord]
  ext x y
  simp only [Matrix.diagonal_apply, liftStage1Mat, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ctrlOnFlag, Matrix.of_apply, reflCleanBlockMat, stage1WireEquiv, Equiv.coe_fn_symm_mk]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have hiff : (∀ i : Fin (1 + a_H),
        x ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0) ↔
        (x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ = 1 ∧
          (fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0) := by
      constructor
      · intro h
        refine ⟨by simpa using h ⟨0, by omega⟩, funext fun i => ?_⟩
        have hi := h ⟨1 + i.val, by omega⟩; simpa using hi
      · rintro ⟨h0, ha⟩ i
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa using h0
        · have h1 := congrFun ha ⟨i.val - 1, by omega⟩
          have hidx : (⟨1 + (i.val - 1), by have := stage1Qubits_ge_reg n a_H; omega⟩ : Fin (stage1Qubits n a_H)) =
              ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩ := by ext; dsimp; omega
          rw [hidx] at h1; simpa [hi0] using h1
    by_cases hflag : x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ = 1
    · by_cases haz : (fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩) = 0
      · have hL := hiff.mpr ⟨hflag, haz⟩; rw [ite_true_of hL]; simp [hflag, haz]
      · have hL : ¬ ∀ i : Fin (1 + a_H),
            x ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0 :=
          fun h => haz (hiff.mp h).2
        rw [ite_false_of hL]; simp [hflag, haz]
    · have hL : ¬ ∀ i : Fin (1 + a_H),
          x ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩ = if i.val = 0 then 1 else 0 :=
        fun h => hflag (hiff.mp h).1
      rw [ite_false_of hL]; simp [hflag]
  · simp only [hxy, ↓reduceIte]
    have hne : (stage1WireEquiv n a_H).symm x ≠ (stage1WireEquiv n a_H).symm y :=
      (stage1WireEquiv n a_H).symm.injective.ne hxy
    by_cases hs : (fun s : Fin (stage1ExtraScratch n a_H) =>
          x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) =
        (fun s : Fin (stage1ExtraScratch n a_H) =>
          y ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩)
    · simp only [hs, ↓reduceIte, mul_one]
      have hne1 : ((x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩,
          ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
           (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)))) ≠
        ((y ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩,
          ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
           (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)))) :=
        fun h => hne (Prod.ext h hs)
      by_cases hf : x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ =
          y ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩
      · have hne2 : ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) ≠
          ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) :=
          fun h => hne1 (Prod.ext hf h)
        simp [hf, hne2]
      · simp [hf]
    · simp [hs]

lemma evalCliffordTWord_flagHWord (n a_H : ℕ) :
    evalCliffordTWord (flagHWord n a_H) = liftStage1Mat (liftFlagGate hadamard1Mat) := by
  simp only [flagHWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
  ext x y
  simp only [liftSingleQubitGate, liftStage1Mat, liftFlagGate, Matrix.kroneckerMap_apply,
    Matrix.one_apply, stage1WireEquiv, Equiv.coe_fn_symm_mk]
  have hiff : (∀ j : Fin (stage1Qubits n a_H), j ≠ ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ → x j = y j) ↔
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
      refine ⟨Prod.ext (funext fun i => h _ (by intro e; have := congrArg Fin.val e; dsimp at this; omega))
          (funext fun j => h _ (by intro e; have := congrArg Fin.val e; dsimp at this; omega)),
        funext fun s => h _ (by intro e; have := congrArg Fin.val e; dsimp at this; omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      have hjne : j.val ≠ 0 := fun e => hj (Fin.ext e)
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
  by_cases ho : ∀ j : Fin (stage1Qubits n a_H), j ≠ ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ → x j = y j
  · rcases hiff.mp ho with ⟨h1, h2⟩
    rw [ite_eq_left ho]
    simp [h1, h2]
  · simp only [ho, ↓reduceIte]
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

lemma evalCliffordTWord_flagZWord (n a_H : ℕ) :
    evalCliffordTWord (flagZWord n a_H) = liftStage1Mat (liftFlagGate pauliZ1Mat) := by
  rw [flagZWord, evalCliffordTWord_pauliZ]
  ext x y
  simp only [Matrix.diagonal_apply, liftStage1Mat, liftFlagGate, Matrix.kroneckerMap_apply,
    pauliZ1Mat, Matrix.one_apply, stage1WireEquiv, Equiv.coe_fn_symm_mk]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hne : (stage1WireEquiv n a_H).symm x ≠ (stage1WireEquiv n a_H).symm y :=
      (stage1WireEquiv n a_H).symm.injective.ne hxy
    by_cases hs : (fun s : Fin (stage1ExtraScratch n a_H) =>
          x ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩) =
        (fun s : Fin (stage1ExtraScratch n a_H) =>
          y ⟨1 + a_H + n + s.val, by have := stage1Qubits_eq_add_scratch n a_H; omega⟩)
    · simp only [hs, ↓reduceIte, mul_one]
      by_cases hf : x ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩ =
          y ⟨0, by have := stage1Qubits_ge_reg n a_H; omega⟩
      · have hne2 : ((fun i : Fin a_H => x ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => x ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) ≠
          ((fun i : Fin a_H => y ⟨1 + i.val, by have := stage1Qubits_ge_reg n a_H; omega⟩),
            (fun j : Fin n => y ⟨1 + a_H + j.val, by have := stage1Qubits_ge_reg n a_H; omega⟩)) :=
          fun h => hne (Prod.ext (Prod.ext hf h) hs)
        simp [hf, hne2]
      · simp [hf]
    · simp [hs]

/-- Exact wire equivalence for Stage 2 pair Copy 1 (`QubitVec (n + 1)`) + Copy 2
    (`Qubit × (QubitVec a_H × QubitVec n)`) on `2 * (n + 1) + a_H` qubits. -/
def pairCopy2WireEquiv (n a_H : ℕ) :
    QubitVec (n + 1) × (Qubit × (QubitVec a_H × QubitVec n)) ≃ QubitVec (2 * (n + 1) + a_H) where
  toFun p k :=
    if h1 : k.val < n + 1 then p.1 ⟨k.val, h1⟩
    else if h2 : k.val = n + 1 then p.2.1
    else if h3 : k.val < n + 2 + a_H then p.2.2.1 ⟨k.val - (n + 2), by omega⟩
    else p.2.2.2 ⟨k.val - (n + 2 + a_H), by omega⟩
  invFun x :=
    (fun i => x ⟨i.val, by omega⟩,
     (x ⟨n + 1, by omega⟩,
      (fun j => x ⟨n + 2 + j.val, by omega⟩,
       fun l => x ⟨n + 2 + a_H + l.val, by omega⟩)))
  left_inv p := by
    rcases p with ⟨c1, ⟨b2, ⟨a2, d2⟩⟩⟩
    apply Prod.ext
    · funext i; simp [i.isLt]
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · funext j
          have h1 : ¬ (n + 2 + j.val < n + 1) := by omega
          have h2 : n + 2 + j.val ≠ n + 1 := by omega
          have h3 : n + 2 + j.val < n + 2 + a_H := by omega
          simp [h1, h2, h3]
        · funext l
          have h1 : ¬ (n + 2 + a_H + l.val < n + 1) := by omega
          have h2 : n + 2 + a_H + l.val ≠ n + 1 := by omega
          have h3 : ¬ (n + 2 + a_H + l.val < n + 2 + a_H) := by omega
          simp [h1, h2, h3]
  right_inv x := funext fun k => by
    by_cases h1 : k.val < n + 1
    · simp [h1]
    · by_cases h2 : k.val = n + 1
      · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; congr 1; exact Fin.ext h2.symm
      · by_cases h3 : k.val < n + 2 + a_H
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega

/-- **Exact Pair-Width Zero-Extra-Qubit Reflection Theorem (`stage2Copy2CtrlReflAllZeroWord`):**
    Borrowing wire `0` of Copy 1 inside `2 * (n + 1) + a_H` qubits realizes
    `I_{Copy1} ⊗ ctrlOnFlag (reflAllZeroMat a_H n)_{Copy2}` EXACTLY (leaving Copy 1's unknown
    quantum state identically undisturbed, with ZERO clean ancillas and `≤ 132*(1+a_H+n) + 16` gates!). -/
theorem evalCliffordTWord_stage2Copy2CtrlReflAllZeroWord (n a_H : ℕ) :
    evalCliffordTWord (stage2Copy2CtrlReflAllZeroWord n a_H) =
      fun x y => ((1 : Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ) ⊗ₖ
          ctrlOnFlag (reflAllZeroMat a_H n))
        ((pairCopy2WireEquiv n a_H).symm x) ((pairCopy2WireEquiv n a_H).symm y) := by
  rw [stage2Copy2CtrlReflAllZeroWord, evalCliffordTWord_mczPatternDirtyWord]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ctrlOnFlag, Matrix.of_apply, reflAllZeroMat, pairCopy2WireEquiv, Equiv.coe_fn_symm_mk]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, one_mul]
    have hiff : (∀ i : Fin (1 + a_H + n),
        x ⟨(n + 1) + i.val, by omega⟩ = if i.val = 0 then 1 else 0) ↔
        (x ⟨n + 1, by omega⟩ = 1 ∧
          ((fun j : Fin a_H => x ⟨n + 2 + j.val, by omega⟩) = 0 ∧
           (fun l : Fin n => x ⟨n + 2 + a_H + l.val, by omega⟩) = 0)) := by
      constructor
      · intro h
        refine ⟨by simpa using h ⟨0, by omega⟩, funext fun j => ?_, funext fun l => ?_⟩
        · have hj := h ⟨1 + j.val, by omega⟩
          have hidx : (⟨(n + 1) + (1 + j.val), by omega⟩ : Fin (2 * (n + 1) + a_H)) = ⟨n + 2 + j.val, by omega⟩ :=
            by ext; dsimp; omega
          rw [hidx] at hj; simpa using hj
        · have hl := h ⟨1 + a_H + l.val, by omega⟩
          have hidx : (⟨(n + 1) + (1 + a_H + l.val), by omega⟩ : Fin (2 * (n + 1) + a_H)) =
              ⟨n + 2 + a_H + l.val, by omega⟩ := by ext; dsimp; omega
          have hne : 1 + a_H + l.val ≠ 0 := by omega
          rw [hidx] at hl; simpa [hne] using hl
      · rintro ⟨h0, ha, hd⟩ i
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa using h0
        · by_cases hi1 : i.val < 1 + a_H
          · have h1 := congrFun ha ⟨i.val - 1, by omega⟩
            have hidx : (⟨n + 2 + (i.val - 1), by omega⟩ : Fin (2 * (n + 1) + a_H)) =
                ⟨(n + 1) + i.val, by omega⟩ := by ext; dsimp; omega
            rw [hidx] at h1; simpa [hi0] using h1
          · have h2 := congrFun hd ⟨i.val - (1 + a_H), by omega⟩
            have hidx : (⟨n + 2 + a_H + (i.val - (1 + a_H)), by omega⟩ : Fin (2 * (n + 1) + a_H)) =
                ⟨(n + 1) + i.val, by omega⟩ := by ext; dsimp; omega
            rw [hidx] at h2; simpa [hi0] using h2
    by_cases hflag : x ⟨n + 1, by omega⟩ = 1
    · by_cases haz : (fun j : Fin a_H => x ⟨n + 2 + j.val, by omega⟩) = 0 ∧
          (fun l : Fin n => x ⟨n + 2 + a_H + l.val, by omega⟩) = 0
      · have hL := hiff.mpr ⟨hflag, haz⟩; rw [ite_true_of hL]; simp [hflag, haz]
      · have hL : ¬ ∀ i : Fin (1 + a_H + n), x ⟨(n + 1) + i.val, by omega⟩ = if i.val = 0 then 1 else 0 :=
          fun h => haz (hiff.mp h).2
        rw [ite_false_of hL]; simp [hflag, haz]
    · have hL : ¬ ∀ i : Fin (1 + a_H + n), x ⟨(n + 1) + i.val, by omega⟩ = if i.val = 0 then 1 else 0 :=
        fun h => hflag (hiff.mp h).1
      rw [ite_false_of hL]; simp [hflag]
  · simp only [hxy, ↓reduceIte]
    have hne : (pairCopy2WireEquiv n a_H).symm x ≠ (pairCopy2WireEquiv n a_H).symm y :=
      (pairCopy2WireEquiv n a_H).symm.injective.ne hxy
    by_cases hc1 : (fun i : Fin (n + 1) => x ⟨i.val, by omega⟩) = (fun i : Fin (n + 1) => y ⟨i.val, by omega⟩)
    · simp only [hc1, ↓reduceIte, one_mul]
      have hne2 : ((x ⟨n + 1, by omega⟩, ((fun j : Fin a_H => x ⟨n + 2 + j.val, by omega⟩),
            (fun l : Fin n => x ⟨n + 2 + a_H + l.val, by omega⟩)))) ≠
          ((y ⟨n + 1, by omega⟩, ((fun j : Fin a_H => y ⟨n + 2 + j.val, by omega⟩),
            (fun l : Fin n => y ⟨n + 2 + a_H + l.val, by omega⟩)))) :=
        fun h => hne (Prod.ext hc1 h)
      by_cases hf : x ⟨n + 1, by omega⟩ = y ⟨n + 1, by omega⟩
      · have hne3 : ((fun j : Fin a_H => x ⟨n + 2 + j.val, by omega⟩),
            (fun l : Fin n => x ⟨n + 2 + a_H + l.val, by omega⟩)) ≠
          ((fun j : Fin a_H => y ⟨n + 2 + j.val, by omega⟩),
            (fun l : Fin n => y ⟨n + 2 + a_H + l.val, by omega⟩)) :=
          fun h => hne2 (Prod.ext hf h)
        simp [hf, hne3]
      · simp [hf]
    · simp [hc1]

/-! ### 2C. Structural Allowed-Oracle Programs (NO Opaque `.knownUnitary`!) -/

/-- **Structural Allowed-Oracle Primitive (`StructuralGradOracleStep`):**
    EVERY non-oracle step is an ACTUAL `List (CliffordTGate (stage1Qubits n a_H))` word — ZERO
    opaque unitaries, ZERO ad-hoc `gateOps` fields! Gate count is literally `word.length`. -/
inductive StructuralGradOracleStep (n a_H : ℕ) (ι : Type) : Type where
  | callU         : StructuralGradOracleStep n a_H ι
  | callUAdj      : StructuralGradOracleStep n a_H ι
  | callUH        : StructuralGradOracleStep n a_H ι
  | callUHAdj     : StructuralGradOracleStep n a_H ι
  | callCtrlUH    : StructuralGradOracleStep n a_H ι
  | callInvSuffix : ι → StructuralGradOracleStep n a_H ι
  | cliffordT     : List (CliffordTGate (stage1Qubits n a_H)) → StructuralGradOracleStep n a_H ι

/-- Exact oracle call count of a `StructuralGradOracleStep`: `1` per oracle call, `0` for Clifford+T words. -/
def StructuralGradOracleStep.oracleCalls {n a_H : ℕ} {ι : Type} : StructuralGradOracleStep n a_H ι → ℕ
  | .cliffordT _ => 0
  | _            => 1

/-- Exact structural Clifford+T gate count: literally `word.length` (0 for oracle calls). -/
def StructuralGradOracleStep.gateCount {n a_H : ℕ} {ι : Type} : StructuralGradOracleStep n a_H ι → ℕ
  | .cliffordT w => w.length
  | _            => 0

/-- Exact unitary semantics on `QubitVec (stage1Qubits n a_H)` for a `StructuralGradOracleStep`. -/
def StructuralGradOracleStep.toUnitary {n a_H : ℕ} {ι : Type}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    StructuralGradOracleStep n a_H ι →
      Matrix (QubitVec (stage1Qubits n a_H)) (QubitVec (stage1Qubits n a_H)) ℂ
  | .callU           => liftStage1Mat ((GradOracleStep.callU : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .callUAdj        => liftStage1Mat ((GradOracleStep.callUAdj : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .callUH          => liftStage1Mat ((GradOracleStep.callUH : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .callUHAdj       => liftStage1Mat ((GradOracleStep.callUHAdj : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .callCtrlUH      => liftStage1Mat ((GradOracleStep.callCtrlUH : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .callInvSuffix s => liftStage1Mat ((GradOracleStep.callInvSuffix s : GradOracleStep n a_H ι).toUnitary U U_H V_suf)
  | .cliffordT w     => evalCliffordTWord w

def sGradProgOracleCalls {n a_H : ℕ} {ι : Type} (prog : List (StructuralGradOracleStep n a_H ι)) : ℕ :=
  (prog.map StructuralGradOracleStep.oracleCalls).sum

def sGradProgGateCount {n a_H : ℕ} {ι : Type} (prog : List (StructuralGradOracleStep n a_H ι)) : ℕ :=
  (prog.map StructuralGradOracleStep.gateCount).sum

/-- Sequential unitary evaluator (first step in list applied FIRST, matching `gradProgEval`). -/
def sGradProgEval {n a_H : ℕ} {ι : Type}
    (prog : List (StructuralGradOracleStep n a_H ι))
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (QubitVec (stage1Qubits n a_H)) (QubitVec (stage1Qubits n a_H)) ℂ :=
  prog.foldl (fun acc step => step.toUnitary U U_H V_suf * acc) 1

lemma sGradProgOracleCalls_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (StructuralGradOracleStep n a_H ι)) :
    sGradProgOracleCalls (p₁ ++ p₂) = sGradProgOracleCalls p₁ + sGradProgOracleCalls p₂ := by
  simp [sGradProgOracleCalls]

lemma sGradProgGateCount_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (StructuralGradOracleStep n a_H ι)) :
    sGradProgGateCount (p₁ ++ p₂) = sGradProgGateCount p₁ + sGradProgGateCount p₂ := by
  simp [sGradProgGateCount]

private lemma sGradProgEval_foldl_mul {n a_H : ℕ} {ι : Type}
    (p : List (StructuralGradOracleStep n a_H ι))
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (init : Matrix (QubitVec (stage1Qubits n a_H)) (QubitVec (stage1Qubits n a_H)) ℂ) :
    p.foldl (fun acc s => s.toUnitary U U_H V_suf * acc) init = sGradProgEval p U U_H V_suf * init := by
  induction p generalizing init with
  | nil => simp [sGradProgEval]
  | cons s rest ih =>
      simp only [List.foldl_cons, sGradProgEval]
      rw [ih, ih (s.toUnitary U U_H V_suf * 1), Matrix.mul_one, Matrix.mul_assoc]

lemma sGradProgEval_append {n a_H : ℕ} {ι : Type}
    (p₁ p₂ : List (StructuralGradOracleStep n a_H ι))
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    sGradProgEval (p₁ ++ p₂) U U_H V_suf =
      sGradProgEval p₂ U U_H V_suf * sGradProgEval p₁ U U_H V_suf := by
  unfold sGradProgEval
  rw [List.foldl_append]
  exact sGradProgEval_foldl_mul p₂ U U_H V_suf _

/-- Structural `prepWProg`: `[callU, callUH]` (`2` oracle calls, `0` Clifford+T gates). -/
def sPrepWProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  [.callU, .callUH]

/-- Structural `ctrlReflUProg` using ACTUAL `ctrlReflAllZeroWord` (`2` oracle calls). -/
def sCtrlReflUProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  [.callUAdj, .cliffordT (ctrlReflAllZeroWord n a_H), .callU]

/-- Structural `ctrlReflPProg` using ACTUAL `ctrlReflCleanBlockWord` (`0` oracle calls). -/
def sCtrlReflPProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  [.cliffordT (ctrlReflCleanBlockWord n a_H)]

/-- Structural `ctrlReflPiProg` (`2` oracle calls). -/
def sCtrlReflPiProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  sCtrlReflUProg n a_H ι ++ sCtrlReflPProg n a_H ι

/-- Structural `ctrlReflWProg` using ACTUAL `ctrlReflAllZeroWord` and `flagZWord` (`4` oracle calls). -/
def sCtrlReflWProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  [.callUHAdj, .callUAdj, .cliffordT (ctrlReflAllZeroWord n a_H), .callU, .callUH,
   .cliffordT (flagZWord n a_H)]

/-- Structural `ctrlGroverProg` (`6` oracle calls, ALL reflections realized as explicit Clifford+T words!). -/
def sCtrlGroverProg (n a_H : ℕ) (ι : Type) : List (StructuralGradOracleStep n a_H ι) :=
  sCtrlReflPiProg n a_H ι ++ sCtrlReflWProg n a_H ι

/-- Structural `ctrlGroverPowProg` (`6 * k` oracle calls). -/
def sCtrlGroverPowProg (n a_H : ℕ) (ι : Type) : ℕ → List (StructuralGradOracleStep n a_H ι)
  | 0 => []
  | k + 1 => sCtrlGroverProg n a_H ι ++ sCtrlGroverPowProg n a_H ι k

/-- Structural Stage 2 single-copy preparation program (`6 * r + 3` oracle calls, ZERO opaque unitaries!). -/
def sStage2CopyPrepProg (n a_H : ℕ) {ι : Type} (r : ℕ) (s : ι) :
    List (StructuralGradOracleStep n a_H ι) :=
  [.cliffordT (flagHWord n a_H), .callU, .callCtrlUH] ++
  sCtrlGroverPowProg n a_H ι r ++
  [.callInvSuffix s]

/-- Structural Stage 2 single-copy preparation for discrete gate appending (`V_s = I`, NO suffix call:
    `6 * r + 2` oracle calls, ZERO opaque unitaries!). -/
def sStage2AppendPrepProg (n a_H : ℕ) (ι : Type) (r : ℕ) :
    List (StructuralGradOracleStep n a_H ι) :=
  [.cliffordT (flagHWord n a_H), .callU, .callCtrlUH] ++
  sCtrlGroverPowProg n a_H ι r

lemma sPrepWProg_spec (n a_H : ℕ) (ι : Type)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    sGradProgOracleCalls (sPrepWProg n a_H ι) = 2 ∧
    sGradProgGateCount (sPrepWProg n a_H ι) = 0 ∧
    sGradProgEval (sPrepWProg n a_H ι) U U_H V_suf =
      liftStage1Mat (gradProgEval (prepWProg n a_H ι) U U_H V_suf) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [sPrepWProg, prepWProg, sGradProgEval, gradProgEval, StructuralGradOracleStep.toUnitary,
    liftStage1Mat_mul]

lemma sCtrlGroverProg_spec (n a_H : ℕ) (ι : Type)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    sGradProgOracleCalls (sCtrlGroverProg n a_H ι) = 6 ∧
    sGradProgGateCount (sCtrlGroverProg n a_H ι) ≤ 400 * (1 + a_H + n) + 60 ∧
    sGradProgEval (sCtrlGroverProg n a_H ι) U U_H V_suf =
      liftStage1Mat (gradProgEval (ctrlGroverProg n a_H ι) U U_H V_suf) := by
  have hlen1 := mczPatternDirtyWord_length_le (w := 1 + a_H + n) (by omega)
    (fun i => ⟨i.val, lt_of_lt_of_le i.isLt (stage1Qubits_ge_reg n a_H)⟩)
    (fun i => if i.val = 0 then 1 else 0)
    (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun h4 => ⟨⟨1 + a_H + n, by unfold stage1Qubits; simp only [show ¬(1 + a_H + n ≤ 3) by omega, ↓reduceIte]; omega⟩,
      fun i h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
  have hlen2 := mczPatternDirtyWord_length_le (w := 1 + a_H) (by omega)
    (fun i => ⟨i.val, lt_of_lt_of_le (by omega) (stage1Qubits_ge_reg n a_H)⟩)
    (fun i => if i.val = 0 then 1 else 0)
    (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun h4 => ⟨⟨1 + a_H + n, by unfold stage1Qubits; simp only [show ¬(1 + a_H + n ≤ 3) by omega, ↓reduceIte]; omega⟩,
      fun i h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
  refine ⟨by simp [sCtrlGroverProg, sCtrlReflPiProg, sCtrlReflUProg, sCtrlReflPProg, sCtrlReflWProg,
      sGradProgOracleCalls, StructuralGradOracleStep.oracleCalls], ?_, ?_⟩
  · simp only [sCtrlGroverProg, sCtrlReflPiProg, sCtrlReflUProg, sCtrlReflPProg, sCtrlReflWProg,
      sGradProgGateCount, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, StructuralGradOracleStep.gateCount, flagZWord, pauliZWord_length]
    change 0 + ((ctrlReflAllZeroWord n a_H).length + (0 + 0)) + ((ctrlReflCleanBlockWord n a_H).length + 0) +
      (0 + (0 + ((ctrlReflAllZeroWord n a_H).length + (0 + (0 + (4 + 0)))))) ≤ 400 * (1 + a_H + n) + 60
    change (ctrlReflAllZeroWord n a_H).length ≤ 132 * (1 + a_H + n) + 16 at hlen1
    change (ctrlReflCleanBlockWord n a_H).length ≤ 132 * (1 + a_H) + 16 at hlen2
    omega
  · rw [sCtrlGroverProg, sCtrlReflPiProg, sCtrlReflUProg, sCtrlReflPProg, sCtrlReflWProg,
      ctrlGroverProg, ctrlReflPiProg, ctrlReflUProg, ctrlReflPProg, ctrlReflWProg,
      sGradProgEval_append, sGradProgEval_append, gradProgEval_append, gradProgEval_append]
    simp only [sGradProgEval, gradProgEval, List.foldl_cons, List.foldl_nil,
      StructuralGradOracleStep.toUnitary, GradOracleStep.toUnitary,
      evalCliffordTWord_ctrlReflAllZeroWord, evalCliffordTWord_ctrlReflCleanBlockWord,
      evalCliffordTWord_flagZWord, liftStage1Mat_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

lemma sCtrlGroverPowProg_spec (n a_H : ℕ) (ι : Type)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) : ∀ k : ℕ,
    sGradProgOracleCalls (sCtrlGroverPowProg n a_H ι k) = 6 * k ∧
    sGradProgGateCount (sCtrlGroverPowProg n a_H ι k) ≤ k * (400 * (1 + a_H + n) + 60) ∧
    sGradProgEval (sCtrlGroverPowProg n a_H ι k) U U_H V_suf =
      liftStage1Mat (gradProgEval (ctrlGroverPowProg n a_H ι k) U U_H V_suf)
  | 0 => ⟨rfl, Nat.zero_le _, by simp [sCtrlGroverPowProg, ctrlGroverPowProg, sGradProgEval,
      gradProgEval, liftStage1Mat_one]⟩
  | k + 1 => by
      have h1 := sCtrlGroverProg_spec n a_H ι U U_H V_suf
      have h2 := sCtrlGroverPowProg_spec n a_H ι U U_H V_suf k
      refine ⟨by rw [sCtrlGroverPowProg, sGradProgOracleCalls_append, h1.1, h2.1]; ring, ?_, ?_⟩
      · rw [sCtrlGroverPowProg, sGradProgGateCount_append]
        calc _ ≤ (400 * (1 + a_H + n) + 60) + k * (400 * (1 + a_H + n) + 60) := Nat.add_le_add h1.2.1 h2.2.1
          _ = (k + 1) * (400 * (1 + a_H + n) + 60) := by ring
      · rw [sCtrlGroverPowProg, ctrlGroverPowProg, sGradProgEval_append, gradProgEval_append,
          h1.2.2, h2.2.2, ← liftStage1Mat_mul]

/-- **Structural Stage 2 Copy-Prep Theorem (`sStage2CopyPrepProg_spec`):**
    Exact `6 * r + 3` oracle calls, structural Clifford+T gate count `≤ 1 + r * (400*(1+a_H+n) + 60)`
    (ZERO opaque unitaries!), and exact matrix equality with `stage2CopyPrepProg`. -/
theorem sStage2CopyPrepProg_spec (n a_H : ℕ) {ι : Type} (r : ℕ) (s : ι)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ) :
    sGradProgOracleCalls (sStage2CopyPrepProg n a_H r s) = 6 * r + 3 ∧
    sGradProgGateCount (sStage2CopyPrepProg n a_H r s) ≤ 1 + r * (400 * (1 + a_H + n) + 60) ∧
    sGradProgEval (sStage2CopyPrepProg n a_H r s) U U_H V_suf =
      liftStage1Mat (gradProgEval (stage2CopyPrepProg n a_H r s) U U_H V_suf) := by
  have hp := sCtrlGroverPowProg_spec n a_H ι U U_H V_suf r
  refine ⟨?_, ?_, ?_⟩
  · rw [sStage2CopyPrepProg, sGradProgOracleCalls_append, sGradProgOracleCalls_append, hp.1]
    change 2 + 6 * r + 1 = 6 * r + 3; omega
  · rw [sStage2CopyPrepProg, sGradProgGateCount_append, sGradProgGateCount_append]
    have hg1 : sGradProgGateCount ([StructuralGradOracleStep.cliffordT (flagHWord n a_H),
        .callU, .callCtrlUH] : List (StructuralGradOracleStep n a_H ι)) = 1 := by
      simp [sGradProgGateCount, StructuralGradOracleStep.gateCount, flagHWord]
    have hg3 : sGradProgGateCount ([StructuralGradOracleStep.callInvSuffix (n := n) (a_H := a_H) s]) = 0 := rfl
    rw [hg1, hg3]; omega
  · rw [sStage2CopyPrepProg, stage2CopyPrepProg, sGradProgEval_append, sGradProgEval_append,
      gradProgEval_append, gradProgEval_append, hp.2.2]
    simp only [sGradProgEval, gradProgEval, List.foldl_cons, List.foldl_nil,
      StructuralGradOracleStep.toUnitary, GradOracleStep.toUnitary, evalCliffordTWord_flagHWord,
      liftStage1Mat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- **Structural Stage 2 Discrete-Appending Copy-Prep Theorem (`sStage2AppendPrepProg_spec`):**
    When `V_s = I`, skips `callInvSuffix` completely: `6 * r + 2` oracle calls, structural gate count
    `≤ 1 + r * (400*(1+a_H+n) + 60)`, and exact unitary equality with `stage2CopyPrepProg` at `V_suf = 1`! -/
theorem sStage2AppendPrepProg_spec (n a_H : ℕ) (r : ℕ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) :
    sGradProgOracleCalls (sStage2AppendPrepProg n a_H PUnit r) = 6 * r + 2 ∧
    sGradProgGateCount (sStage2AppendPrepProg n a_H PUnit r) ≤ 1 + r * (400 * (1 + a_H + n) + 60) ∧
    sGradProgEval (sStage2AppendPrepProg n a_H PUnit r) U U_H (fun _ => 1) =
      liftStage1Mat (gradProgEval (stage2CopyPrepProg n a_H r PUnit.unit) U U_H (fun _ => 1)) := by
  have hp := sCtrlGroverPowProg_spec n a_H PUnit U U_H (fun _ => 1) r
  refine ⟨?_, ?_, ?_⟩
  · rw [sStage2AppendPrepProg, sGradProgOracleCalls_append, hp.1]
    change 2 + 6 * r = 6 * r + 2; omega
  · rw [sStage2AppendPrepProg, sGradProgGateCount_append]
    have hg1 : sGradProgGateCount ([StructuralGradOracleStep.cliffordT (flagHWord n a_H),
        .callU, .callCtrlUH] : List (StructuralGradOracleStep n a_H PUnit)) = 1 := by
      simp [sGradProgGateCount, StructuralGradOracleStep.gateCount, flagHWord]
    rw [hg1]; omega
  · rw [sStage2AppendPrepProg, stage2CopyPrepProg, sGradProgEval_append, gradProgEval_append,
      gradProgEval_append, hp.2.2]
    have hI : gradProgEval ([GradOracleStep.callInvSuffix (n := n) (a_H := a_H) PUnit.unit]) U U_H (fun _ => 1) = 1 := by
      simp [gradProgEval, GradOracleStep.toUnitary]
    rw [hI, Matrix.one_mul]
    simp only [sGradProgEval, gradProgEval, List.foldl_cons, List.foldl_nil,
      StructuralGradOracleStep.toUnitary, GradOracleStep.toUnitary, evalCliffordTWord_flagHWord,
      liftStage1Mat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

end CliffordTReflectionProofs

/-! ## Section 3: Approximation-Oracle Error Transfer & Diagnostic `D5` -/

section ApproxOracleAndD5

/-- Real-valued scalar getters on `GradApproxOracleInput`. -/
def GradApproxOracleInput.T {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ratWordToReal inp.T_w

def GradApproxOracleInput.eps {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ratWordToReal inp.eps_w

def GradApproxOracleInput.beta {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ratWordToReal inp.beta_w

def GradApproxOracleInput.kappa {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ratWordToReal inp.kappa_w

def GradApproxOracleInput.delta {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  ratWordToReal inp.delta_w

/-- True dimensionless scale `L = λ T / ε` (using the EXACT real `inp.lam`, even if irrational!). -/
def GradApproxOracleInput.L {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  inp.lam * inp.T / inp.eps

/-- True residual threshold `τ = ε / (2 β T)`. -/
def GradApproxOracleInput.tau {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  inp.eps / (2 * inp.beta * inp.T)

/-- Rational upper approximation `Λ = (lamApprox p_lam + 1) / 2^p_lam` computed from the oracle. -/
def GradApproxOracleInput.upperLam {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  (approxInputUpperLamNum inp : ℝ) / (2 : ℝ) ^ (approxInputLamPrec inp)

/-- Rational calibration ratio `A = Λ / τ`. -/
def GradApproxOracleInput.A {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in) : ℝ :=
  inp.upperLam / inp.tau

/-- Rational tied coefficient approximation `β̂_{bj} = betaApprox p_beta b j / 2^p_beta`. -/
def GradApproxOracleInput.betaHat {M B_tied w_in : ℕ} (inp : GradApproxOracleInput M B_tied w_in)
    (b : Fin B_tied) (j : Fin M) : ℝ :=
  (inp.betaApprox (approxInputBetaPrec inp) b j : ℝ) / (2 : ℝ) ^ (approxInputBetaPrec inp)

/-- Validity predicate for `GradApproxOracleInput` (arbitrary real `lam > 0` and `betaMat`,
    certified dyadic approximation oracles with polynomial bit cost). -/
structure GradApproxOracleInput.Valid {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) : Prop where
  lam_pos       : 0 < inp.lam
  lam_le_pow    : inp.lam ≤ (2 : ℝ) ^ w_in
  T_num_pos     : 0 < intWordToInt inp.T_w.num
  T_den_pos     : 0 < wordToNat inp.T_w.den
  eps_num_pos   : 0 < intWordToInt inp.eps_w.num
  eps_den_pos   : 0 < wordToNat inp.eps_w.den
  beta_num_pos  : 0 < intWordToInt inp.beta_w.num
  beta_den_pos  : 0 < wordToNat inp.beta_w.den
  kappa_num_pos : 0 < intWordToInt inp.kappa_w.num
  kappa_den_pos : 0 < wordToNat inp.kappa_w.den
  delta_num_pos : 0 < intWordToInt inp.delta_w.num
  delta_den_pos : 0 < wordToNat inp.delta_w.den
  beta_ge1      : 1 ≤ inp.beta
  delta_lt_half : inp.delta < 1 / 2
  beta_row      : ∀ b : Fin B_tied, ∑ j : Fin M, |inp.betaMat b j| ≤ inp.beta
  lamApprox_err : ∀ p : ℕ, |(inp.lamApprox p : ℝ) / (2 : ℝ) ^ p - inp.lam| ≤ 1 / (2 : ℝ) ^ p
  betaApprox_err : ∀ p b j, |(inp.betaApprox p b j : ℝ) / (2 : ℝ) ^ p - inp.betaMat b j| ≤ 1 / (2 : ℝ) ^ p
  oracle_poly   : ∃ (C : ℝ) (d : ℕ), 0 < C ∧
                    ∀ p : ℕ, (inp.oracleBitOps p : ℝ) ≤ C * ((w_in + p + 1 : ℕ) : ℝ) ^ d

private lemma ratWordToReal_pos_of_valid {w : ℕ} {r : RatWord (w + 1)}
    (hn : 0 < intWordToInt r.num) (hd : 0 < wordToNat r.den) : 0 < ratWordToReal r := by
  unfold ratWordToReal
  exact div_pos (Int.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)

private lemma intWordToInt_eq_wordToNat_of_pos {w : ℕ} {x : BitWord (w + 1)}
    (hpos : 0 < intWordToInt x) : (wordToNat x : ℤ) = intWordToInt x :=
  wordToNat_eq_intWordToInt_of_nonneg x hpos.le

private lemma ceil_div_le_self {a b : ℕ} (hb : 0 < b) : (a + b - 1) / b ≤ a := by
  have h1 : a + b - 1 < (a + 1) * b := by
    have hmul : a * 1 ≤ a * b := Nat.mul_le_mul_left a hb
    have hmul2 : (a + 1) * b = a * b + b := by ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr h1)

private lemma resizeRatWord_spec {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) (r : RatWord (w₁ + 1)) :
    intWordToInt (resizeRatWord w₂ r).num = intWordToInt r.num ∧
    wordToNat (resizeRatWord w₂ r).den = wordToNat r.den ∧
    ratWordToReal (resizeRatWord w₂ r) = ratWordToReal r := by
  have h1 : intWordToInt (wireSignExtend w₁ w₂ r.num) = intWordToInt r.num :=
    intWordToInt_wireSignExtend hle r.num
  have h2 : wordToNat (wireResizeWord (w₂ + 1) r.den) = wordToNat r.den :=
    wordToNat_wireResize_of_le (by omega) r.den
  refine ⟨h1, h2, ?_⟩
  unfold ratWordToReal resizeRatWord; rw [h1, h2]

lemma GradApproxOracleInput.Valid.T_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.T := ratWordToReal_pos_of_valid hV.T_num_pos hV.T_den_pos

lemma GradApproxOracleInput.Valid.eps_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.eps := ratWordToReal_pos_of_valid hV.eps_num_pos hV.eps_den_pos

lemma GradApproxOracleInput.Valid.beta_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.beta := ratWordToReal_pos_of_valid hV.beta_num_pos hV.beta_den_pos

lemma GradApproxOracleInput.Valid.kappa_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.kappa := ratWordToReal_pos_of_valid hV.kappa_num_pos hV.kappa_den_pos

lemma GradApproxOracleInput.Valid.delta_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.delta := ratWordToReal_pos_of_valid hV.delta_num_pos hV.delta_den_pos

lemma GradApproxOracleInput.Valid.tau_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.tau := by
  unfold GradApproxOracleInput.tau; have := hV.eps_pos; have := hV.beta_pos; have := hV.T_pos; positivity

lemma GradApproxOracleInput.Valid.L_pos {M B_tied w_in : ℕ} {inp : GradApproxOracleInput M B_tied w_in}
    (hV : inp.Valid) : 0 < inp.L := by
  unfold GradApproxOracleInput.L; have := hV.lam_pos; have := hV.T_pos; have := hV.eps_pos; positivity

/-- **Exact Upper-Approximation Transfer (`approx_upperLam_bounds`):**
    `Λ = (lamApprox p_lam + 1) / 2^p_lam` satisfies `λ ≤ Λ ≤ λ + τ / 256` (`≤ λ + τ / 4`),
    `0 < Λ`, AND `approxInputLamPrec inp ≤ 3 * w_in + 14`! -/
theorem approx_upperLam_bounds {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    inp.lam ≤ inp.upperLam ∧
    inp.upperLam ≤ inp.lam + inp.tau / 256 ∧
    1 / (2 : ℝ) ^ (approxInputLamPrec inp) ≤ inp.tau / 512 ∧
    approxInputLamPrec inp ≤ 3 * w_in + 14 := by
  set p := approxInputLamPrec inp
  have hbn : (wordToNat inp.beta_w.num : ℝ) = (intWordToInt inp.beta_w.num : ℝ) := by
    exact_mod_cast intWordToInt_eq_wordToNat_of_pos hV.beta_num_pos
  have htn : (wordToNat inp.T_w.num : ℝ) = (intWordToInt inp.T_w.num : ℝ) := by
    exact_mod_cast intWordToInt_eq_wordToNat_of_pos hV.T_num_pos
  have hen : (wordToNat inp.eps_w.num : ℝ) = (intWordToInt inp.eps_w.num : ℝ) := by
    exact_mod_cast intWordToInt_eq_wordToNat_of_pos hV.eps_num_pos
  have hbd_pos : 0 < wordToNat inp.beta_w.den := hV.beta_den_pos
  have htd_pos : 0 < wordToNat inp.T_w.den := hV.T_den_pos
  have hed_pos : 0 < wordToNat inp.eps_w.den := hV.eps_den_pos
  have hen_pos : 0 < wordToNat inp.eps_w.num := by
    have := intWordToInt_eq_wordToNat_of_pos hV.eps_num_pos; have := hV.eps_num_pos; omega
  set num := 1024 * wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.eps_w.den
  set den := wordToNat inp.beta_w.den * wordToNat inp.T_w.den * wordToNat inp.eps_w.num
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos hbd_pos htd_pos) hen_pos
  have hmax_den : max 1 den = den := max_eq_right hden_pos
  have hp_ge : (num + den - 1) / den ≤ 2 ^ p :=
    (le_max_right 8 _).trans (by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (max 8 ((num + max 1 den - 1) / max 1 den))
      simpa [p, approxInputLamPrec, num, den, hmax_den] using this)
  have h512_tau : 512 / inp.tau = (num : ℝ) / (den : ℝ) := by
    unfold GradApproxOracleInput.tau GradApproxOracleInput.eps GradApproxOracleInput.beta
      GradApproxOracleInput.T ratWordToReal
    rw [← hbn, ← htn, ← hen]
    dsimp only [num, den]; push_cast
    have h1 : (wordToNat inp.beta_w.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbd_pos.ne'
    have h2 : (wordToNat inp.T_w.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htd_pos.ne'
    have h3 : (wordToNat inp.eps_w.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hed_pos.ne'
    have h4 : (wordToNat inp.eps_w.num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hen_pos.ne'
    field_simp [h1, h2, h3, h4]; ring
  have hnum_le_2p : (num : ℝ) ≤ (den : ℝ) * (2 : ℝ) ^ p := by
    have hnat : num ≤ den * ((num + den - 1) / den) := by
      have h1 := Nat.div_add_mod (num + den - 1) den
      have h2 := Nat.mod_lt (num + den - 1) hden_pos
      omega
    have hnat2 : num ≤ den * 2 ^ p := hnat.trans (Nat.mul_le_mul_left den hp_ge)
    exact_mod_cast hnat2
  have h2p_inv : 1 / (2 : ℝ) ^ p ≤ inp.tau / 512 := by
    have hτ := hV.tau_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    have hdiv : 512 / inp.tau ≤ (2 : ℝ) ^ p := by
      rw [h512_tau, div_le_iff₀ hdenR]; linarith
    rw [div_le_div_iff₀ h2p (by norm_num : (0 : ℝ) < 512)]
    have hmul := (div_le_iff₀ hτ).mp hdiv
    linarith
  have herr := abs_le.mp (hV.lamApprox_err p)
  have hΛ_eq : inp.upperLam = (inp.lamApprox p : ℝ) / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p := by
    unfold GradApproxOracleInput.upperLam approxInputUpperLamNum
    push_cast; rw [add_div]
  have hlo : inp.lam ≤ inp.upperLam := by rw [hΛ_eq]; linarith [herr.1]
  have hhi : inp.upperLam ≤ inp.lam + inp.tau / 256 := by rw [hΛ_eq]; linarith [herr.2, h2p_inv]
  have hp_le : p ≤ 3 * w_in + 14 := by
    have hb_lt : wordToNat inp.beta_w.num < 2 ^ (w_in + 1) := wordToNat_lt _
    have ht_lt : wordToNat inp.T_w.num < 2 ^ (w_in + 1) := wordToNat_lt _
    have he_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
    have hnum_le : num ≤ 2 ^ (3 * w_in + 13) := by
      have h1 : wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.eps_w.den ≤
          2 ^ (w_in + 1) * 2 ^ (w_in + 1) * 2 ^ (w_in + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hb_lt.le ht_lt.le) he_lt.le
      calc num = 1024 * (wordToNat inp.beta_w.num * wordToNat inp.T_w.num * wordToNat inp.eps_w.den) := by
              dsimp only [num]; ring
        _ ≤ 1024 * (2 ^ (w_in + 1) * 2 ^ (w_in + 1) * 2 ^ (w_in + 1)) := Nat.mul_le_mul_left 1024 h1
        _ = 2 ^ (3 * w_in + 13) := by
            rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hdiv_le : (num + den - 1) / den ≤ num := ceil_div_le_self hden_pos
    have hmax_le : max 8 ((num + max 1 den - 1) / max 1 den) ≤ 2 ^ (3 * w_in + 14) := by
      rw [hmax_den]
      refine max_le (by calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (3 * w_in + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)) ?_
      exact hdiv_le.trans (hnum_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hmax_le
  exact ⟨hlo, hhi, h2p_inv, hp_le⟩

/-- When `1 < A = Λ / τ`, we have `Λ ≤ 2 * λ` and `A ≤ 4 * β * L` (exact true `L = λ T / ε`!). -/
theorem approx_A_le_four_beta_L {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) (hA_gt : 1 < inp.A) :
    inp.upperLam ≤ 2 * inp.lam ∧ inp.A ≤ 4 * inp.beta * inp.L := by
  obtain ⟨_, hΛ_hi, _, _⟩ := approx_upperLam_bounds inp hV
  have hτ := hV.tau_pos
  have hΛ_gt_τ : inp.tau < inp.upperLam := (one_lt_div hτ).mp hA_gt
  have hΛ_le : inp.upperLam ≤ 2 * inp.lam := by linarith
  refine ⟨hΛ_le, ?_⟩
  unfold GradApproxOracleInput.A GradApproxOracleInput.tau GradApproxOracleInput.L
  have h1 : inp.upperLam / (inp.eps / (2 * inp.beta * inp.T)) = 2 * inp.beta * (inp.upperLam * inp.T / inp.eps) := by
    have := hV.eps_pos.ne'; have := hV.beta_pos.ne'; have := hV.T_pos.ne'; field_simp
  rw [h1]
  have hmul : inp.upperLam * inp.T / inp.eps ≤ 2 * (inp.lam * inp.T / inp.eps) := by
    have hT := hV.T_pos.le; have hε := hV.eps_pos
    rw [show 2 * (inp.lam * inp.T / inp.eps) = (2 * inp.lam) * inp.T / inp.eps by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ_le hT) hε.le
  have h2 := mul_le_mul_of_nonneg_left hmul (by have := hV.beta_pos; positivity : (0 : ℝ) ≤ 2 * inp.beta)
  linarith

/-- Exact tied-coefficient approximation error bound: `|β̂_{bj} - β_{bj}| ≤ ε / (32 * M * T * Λ)`
    and `p_beta` polynomial in `w_in, M`! -/
theorem approx_betaHat_err_le {M B_tied w_in : ℕ} (hM : 1 ≤ M)
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (b : Fin B_tied) (j : Fin M) :
    |inp.betaHat b j - inp.betaMat b j| ≤ inp.eps / (32 * (M : ℝ) * inp.T * inp.upperLam) ∧
    approxInputBetaPrec inp ≤ 6 * w_in + Nat.clog 2 (max 2 M) + 28 := by
  obtain ⟨hΛ_lo, _, _, hp_lam_le⟩ := approx_upperLam_bounds inp hV
  set p_lam := approxInputLamPrec inp
  set p_beta := approxInputBetaPrec inp
  set q_Λ := approxInputUpperLamNum inp
  have hΛ_pos : 0 < inp.upperLam := lt_of_lt_of_le hV.lam_pos hΛ_lo
  have hqΛ_pos : 0 < q_Λ := Nat.succ_pos _
  have htn : (wordToNat inp.T_w.num : ℝ) = (intWordToInt inp.T_w.num : ℝ) := by
    exact_mod_cast intWordToInt_eq_wordToNat_of_pos hV.T_num_pos
  have hen : (wordToNat inp.eps_w.num : ℝ) = (intWordToInt inp.eps_w.num : ℝ) := by
    exact_mod_cast intWordToInt_eq_wordToNat_of_pos hV.eps_num_pos
  have htd_pos : 0 < wordToNat inp.T_w.den := hV.T_den_pos
  have hed_pos : 0 < wordToNat inp.eps_w.den := hV.eps_den_pos
  have hen_pos : 0 < wordToNat inp.eps_w.num := by
    have := intWordToInt_eq_wordToNat_of_pos hV.eps_num_pos; have := hV.eps_num_pos; omega
  set num := 32 * M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den
  set den := wordToNat inp.T_w.den * 2 ^ p_lam * wordToNat inp.eps_w.num
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos htd_pos (Nat.two_pow_pos p_lam)) hen_pos
  have hmax_den : max 1 den = den := max_eq_right hden_pos
  have hp_ge : (num + den - 1) / den ≤ 2 ^ p_beta := by
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (max 4 ((num + max 1 den - 1) / max 1 den))
    change max 4 ((num + max 1 den - 1) / max 1 den) ≤ 2 ^ p_beta at hclog
    rw [hmax_den] at hclog
    exact (le_max_right 4 _).trans hclog
  have hrat : 32 * (M : ℝ) * inp.T * inp.upperLam / inp.eps = (num : ℝ) / (den : ℝ) := by
    unfold GradApproxOracleInput.T GradApproxOracleInput.eps GradApproxOracleInput.upperLam ratWordToReal
    rw [← htn, ← hen]
    dsimp only [num, den, q_Λ, p_lam]; push_cast
    have h1 : (wordToNat inp.T_w.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htd_pos.ne'
    have h2 : (wordToNat inp.eps_w.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hed_pos.ne'
    have h3 : (wordToNat inp.eps_w.num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hen_pos.ne'
    have h4 : (2 : ℝ) ^ approxInputLamPrec inp ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
  have hnum_le_2p : (num : ℝ) ≤ (den : ℝ) * (2 : ℝ) ^ p_beta := by
    have hnat : num ≤ den * ((num + den - 1) / den) := by
      have h1 := Nat.div_add_mod (num + den - 1) den
      have h2 := Nat.mod_lt (num + den - 1) hden_pos
      omega
    exact_mod_cast hnat.trans (Nat.mul_le_mul_left den hp_ge)
  have h2p_inv : 1 / (2 : ℝ) ^ p_beta ≤ inp.eps / (32 * (M : ℝ) * inp.T * inp.upperLam) := by
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    have hdiv : 32 * (M : ℝ) * inp.T * inp.upperLam / inp.eps ≤ (2 : ℝ) ^ p_beta := by
      rw [hrat, div_le_iff₀ hdenR]; linarith
    have hprod_pos : 0 < 32 * (M : ℝ) * inp.T * inp.upperLam := by
      have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have := hV.T_pos; positivity
    rw [div_le_div_iff₀ (by positivity) hprod_pos]
    have hmul := (div_le_iff₀ hV.eps_pos).mp hdiv
    linarith
  refine ⟨(hV.betaApprox_err p_beta b j).trans h2p_inv, ?_⟩
  -- Bound `p_beta ≤ 6 * w_in + clog 2 (max 2 M) + 28`
  have hqΛ_le : q_Λ ≤ 2 ^ (w_in + p_lam + 2) := by
    have herr := (abs_le.mp (hV.lamApprox_err p_lam)).2
    have h1 : (inp.lamApprox p_lam : ℝ) ≤ inp.lam * (2 : ℝ) ^ p_lam + 1 := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_lam := by positivity
      have := (sub_le_iff_le_add.mp herr)
      have hmul := mul_le_mul_of_nonneg_right this h2p.le
      rw [div_mul_cancel₀ _ h2p.ne', add_mul, one_div, inv_mul_cancel₀ h2p.ne'] at hmul
      linarith
    have h2 : (q_Λ : ℝ) ≤ (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 := by
      dsimp only [q_Λ, approxInputUpperLamNum]; push_cast
      have hmul := mul_le_mul_of_nonneg_right hV.lam_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_lam)
      linarith
    have h3 : (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 ≤ (2 : ℝ) ^ (w_in + p_lam + 2) := by
      rw [← pow_add]
      have hpow4 : (2 : ℝ) ^ (w_in + p_lam + 2) = 4 * (2 : ℝ) ^ (w_in + p_lam) := by
        rw [pow_add]; norm_num; ring
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w_in + p_lam) := one_le_pow₀ (by norm_num)
      linarith
    have h4 : (q_Λ : ℝ) ≤ ((2 ^ (w_in + p_lam + 2) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hM_le : M ≤ 2 ^ Nat.clog 2 (max 2 M) :=
    (le_max_right 2 M).trans (Nat.le_pow_clog (by norm_num) (max 2 M))
  have ht_lt : wordToNat inp.T_w.num < 2 ^ (w_in + 1) := wordToNat_lt _
  have he_lt : wordToNat inp.eps_w.den < 2 ^ (w_in + 1) := wordToNat_lt _
  have hnum_le : num ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 27) := by
    have h1 : M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den ≤
        2 ^ Nat.clog 2 (max 2 M) * 2 ^ (w_in + 1) * 2 ^ (w_in + p_lam + 2) * 2 ^ (w_in + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_le ht_lt.le) hqΛ_le) he_lt.le
    calc num = 32 * (M * wordToNat inp.T_w.num * q_Λ * wordToNat inp.eps_w.den) := by dsimp only [num]; ring
      _ ≤ 2 ^ 5 * (2 ^ Nat.clog 2 (max 2 M) * 2 ^ (w_in + 1) * 2 ^ (w_in + p_lam + 2) * 2 ^ (w_in + 1)) :=
          Nat.mul_le_mul_left 32 h1
      _ = 2 ^ (5 + Nat.clog 2 (max 2 M) + (w_in + 1) + (w_in + p_lam + 2) + (w_in + 1)) := by
          simp only [← pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 27) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv_le : (num + den - 1) / den ≤ num := ceil_div_le_self hden_pos
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  change max 4 ((num + max 1 den - 1) / max 1 den) ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 28)
  rw [hmax_den]
  refine max_le (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (6 * w_in + Nat.clog 2 (max 2 M) + 28) := Nat.pow_le_pow_right (by norm_num) (by omega)) ?_
  exact hdiv_le.trans (hnum_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **Exact `approxInputToFinite` Correspondence:**
    `approxInputToFinite inp` has `.lam = inp.upperLam`, `.T = inp.T`, `.eps = inp.eps`,
    `.beta = inp.beta`, `.kappa = inp.kappa`, `.delta = inp.delta`, `.tau = inp.tau`,
    `.A = inp.A`, and `.betaMat b j = inp.betaHat b j`! -/
theorem approxInputToFinite_fields {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid) :
    (approxInputToFinite inp).lam = inp.upperLam ∧
    (approxInputToFinite inp).T = inp.T ∧
    (approxInputToFinite inp).eps = inp.eps ∧
    (approxInputToFinite inp).beta = inp.beta ∧
    (approxInputToFinite inp).kappa = inp.kappa ∧
    (approxInputToFinite inp).delta = inp.delta ∧
    (approxInputToFinite inp).tau = inp.tau ∧
    (approxInputToFinite inp).A = inp.A ∧
    (∀ b j, (approxInputToFinite inp).betaMat b j = inp.betaHat b j) ∧
    0 < intWordToInt (approxInputToFinite inp).lam_w.num ∧
    0 < wordToNat (approxInputToFinite inp).lam_w.den ∧
    (∀ b j, 0 < wordToNat ((approxInputToFinite inp).beta_mat_w b j).den) := by
  set wf := approxInputFiniteWidth inp
  set p_lam := approxInputLamPrec inp
  set p_beta := approxInputBetaPrec inp
  have hwf_ge : w_in ≤ wf := by dsimp only [wf, approxInputFiniteWidth]; omega
  have hT := resizeRatWord_spec hwf_ge inp.T_w
  have heps := resizeRatWord_spec hwf_ge inp.eps_w
  have hbeta := resizeRatWord_spec hwf_ge inp.beta_w
  have hkap := resizeRatWord_spec hwf_ge inp.kappa_w
  have hdel := resizeRatWord_spec hwf_ge inp.delta_w
  have hqΛ_lt : approxInputUpperLamNum inp < 2 ^ wf := by
    have herr := (abs_le.mp (hV.lamApprox_err p_lam)).2
    have h1 : (inp.lamApprox p_lam : ℝ) ≤ inp.lam * (2 : ℝ) ^ p_lam + 1 := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_lam := by positivity
      have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp herr) h2p.le
      rw [div_mul_cancel₀ _ h2p.ne', add_mul, one_div, inv_mul_cancel₀ h2p.ne'] at hmul
      linarith
    have h2 : (approxInputUpperLamNum inp : ℝ) ≤ (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 := by
      unfold approxInputUpperLamNum; push_cast
      have hmul := mul_le_mul_of_nonneg_right hV.lam_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p_lam)
      linarith
    have h3 : (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_lam + 2 < (2 : ℝ) ^ wf := by
      rw [← pow_add]
      have hle : w_in + p_lam + 2 ≤ wf := by dsimp only [wf, approxInputFiniteWidth]; omega
      have h4 : (2 : ℝ) ^ (w_in + p_lam) + 2 < (2 : ℝ) ^ (w_in + p_lam + 2) := by
        have hpow4 : (2 : ℝ) ^ (w_in + p_lam + 2) = 4 * (2 : ℝ) ^ (w_in + p_lam) := by
          rw [pow_add]; norm_num; ring
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w_in + p_lam) := one_le_pow₀ (by norm_num)
        linarith
      exact lt_of_lt_of_le h4 (pow_le_pow_right₀ (by norm_num) hle)
    have h4 : (approxInputUpperLamNum inp : ℝ) < ((2 ^ wf : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have h2plam_lt : 2 ^ p_lam < 2 ^ (wf + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by dsimp only [wf, approxInputFiniteWidth]; omega)
  have h2pbeta_lt : 2 ^ p_beta < 2 ^ (wf + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by dsimp only [wf, approxInputFiniteWidth]; omega)
  have hlam_num : intWordToInt (approxInputToFinite inp).lam_w.num = (approxInputUpperLamNum inp : ℤ) := by
    change intWordToInt (natToWord (wf + 1) (approxInputUpperLamNum inp)) = (approxInputUpperLamNum inp : ℤ)
    have hn : wordToNat (natToWord (wf + 1) (approxInputUpperLamNum inp)) = approxInputUpperLamNum inp :=
      wordToNat_natToWord_of_lt (lt_trans hqΛ_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    rw [intWordToInt_eq_nat_of_lt_half (w := wf) _ (by rw [hn]; exact hqΛ_lt), hn]
  have hlam_den : wordToNat (approxInputToFinite inp).lam_w.den = 2 ^ p_lam := by
    change wordToNat (natToWord (wf + 1) (2 ^ p_lam)) = 2 ^ p_lam
    exact wordToNat_natToWord_of_lt h2plam_lt
  have hlam_eq : (approxInputToFinite inp).lam = inp.upperLam := by
    unfold GradFiniteInput.lam GradApproxOracleInput.upperLam ratWordToReal
    rw [hlam_num, hlam_den]; push_cast; rfl
  have hT_eq : (approxInputToFinite inp).T = inp.T := by
    change ratWordToReal (resizeRatWord wf inp.T_w) = ratWordToReal inp.T_w; exact hT.2.2
  have heps_eq : (approxInputToFinite inp).eps = inp.eps := by
    change ratWordToReal (resizeRatWord wf inp.eps_w) = ratWordToReal inp.eps_w; exact heps.2.2
  have hbeta_eq : (approxInputToFinite inp).beta = inp.beta := by
    change ratWordToReal (resizeRatWord wf inp.beta_w) = ratWordToReal inp.beta_w; exact hbeta.2.2
  have hkap_eq : (approxInputToFinite inp).kappa = inp.kappa := by
    change ratWordToReal (resizeRatWord wf inp.kappa_w) = ratWordToReal inp.kappa_w; exact hkap.2.2
  have hdel_eq : (approxInputToFinite inp).delta = inp.delta := by
    change ratWordToReal (resizeRatWord wf inp.delta_w) = ratWordToReal inp.delta_w; exact hdel.2.2
  have hbeta_le_pow : inp.beta ≤ (2 : ℝ) ^ w_in := by
    unfold GradApproxOracleInput.beta ratWordToReal
    have hnum_lt : intWordToInt inp.beta_w.num < (2 : ℤ) ^ w_in := by
      have h1 := wordToNat_eq_intWordToInt_of_nonneg inp.beta_w.num hV.beta_num_pos.le
      have h2 := wordToNat_lt_half_of_nonneg inp.beta_w.num hV.beta_num_pos.le
      rw [← h1]; exact_mod_cast h2
    have hden_ge : (1 : ℝ) ≤ (wordToNat inp.beta_w.den : ℝ) := by exact_mod_cast hV.beta_den_pos
    have hnumR : (intWordToInt inp.beta_w.num : ℝ) ≤ (2 : ℝ) ^ w_in := by exact_mod_cast hnum_lt.le
    exact (div_le_self (by exact_mod_cast hV.beta_num_pos.le) hden_ge).trans hnumR
  have hbm_eq : ∀ b j, (approxInputToFinite inp).betaMat b j = inp.betaHat b j := fun b j => by
    have hbj_abs : |inp.betaMat b j| ≤ (2 : ℝ) ^ w_in :=
      ((Finset.single_le_sum (fun j' _ => abs_nonneg (inp.betaMat b j')) (Finset.mem_univ j)).trans
        (hV.beta_row b)).trans hbeta_le_pow
    have happrox_abs : |(inp.betaApprox p_beta b j : ℝ)| ≤ (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_beta + 1 := by
      have herr := hV.betaApprox_err p_beta b j
      have htri := abs_sub_abs_le_abs_sub ((inp.betaApprox p_beta b j : ℝ) / (2 : ℝ) ^ p_beta) (inp.betaMat b j)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_beta := by positivity
      rw [abs_div, abs_of_pos h2p] at htri
      have h1 : |(inp.betaApprox p_beta b j : ℝ)| / (2 : ℝ) ^ p_beta ≤ |inp.betaMat b j| + 1 / (2 : ℝ) ^ p_beta := by
        linarith
      have hmul := (div_le_iff₀ h2p).mp h1
      rw [add_mul, one_div, inv_mul_cancel₀ h2p.ne'] at hmul
      have h2 := mul_le_mul_of_nonneg_right hbj_abs h2p.le
      linarith
    have hlt_wf : |inp.betaApprox p_beta b j| < (2 : ℤ) ^ wf := by
      have h1 : (2 : ℝ) ^ w_in * (2 : ℝ) ^ p_beta + 1 < (2 : ℝ) ^ wf := by
        rw [← pow_add]
        have hle : w_in + p_beta + 2 ≤ wf := by dsimp only [wf, approxInputFiniteWidth]; omega
        have h4 : (2 : ℝ) ^ (w_in + p_beta) + 1 < (2 : ℝ) ^ (w_in + p_beta + 2) := by
          have hpow4 : (2 : ℝ) ^ (w_in + p_beta + 2) = 4 * (2 : ℝ) ^ (w_in + p_beta) := by
            rw [pow_add]; norm_num; ring
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w_in + p_beta) := one_le_pow₀ (by norm_num)
          linarith
        exact lt_of_lt_of_le h4 (pow_le_pow_right₀ (by norm_num) hle)
      have h2 : ((|inp.betaApprox p_beta b j| : ℤ) : ℝ) < (((2 : ℤ) ^ wf : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2
    have hnum_eq : intWordToInt ((approxInputToFinite inp).beta_mat_w b j).num = inp.betaApprox p_beta b j := by
      change intWordToInt (intToWord (wf + 1) (inp.betaApprox p_beta b j)) = inp.betaApprox p_beta b j
      exact intWordToInt_intToWord (w := wf) (by have := (abs_lt.mp hlt_wf).1; omega)
        (by have := (abs_lt.mp hlt_wf).2; omega)
    have hden_eq : wordToNat ((approxInputToFinite inp).beta_mat_w b j).den = 2 ^ p_beta := by
      change wordToNat (natToWord (wf + 1) (2 ^ p_beta)) = 2 ^ p_beta
      exact wordToNat_natToWord_of_lt h2pbeta_lt
    unfold GradFiniteInput.betaMat GradApproxOracleInput.betaHat ratWordToReal
    rw [hnum_eq, hden_eq]; push_cast; rfl
  have htau_eq : (approxInputToFinite inp).tau = inp.tau := by
    unfold GradFiniteInput.tau GradApproxOracleInput.tau; rw [heps_eq, hbeta_eq, hT_eq]
  have hA_eq : (approxInputToFinite inp).A = inp.A := by
    unfold GradFiniteInput.A GradApproxOracleInput.A; rw [hlam_eq, htau_eq]
  refine ⟨hlam_eq, hT_eq, heps_eq, hbeta_eq, hkap_eq, hdel_eq, htau_eq, hA_eq, hbm_eq,
    by rw [hlam_num]; unfold approxInputUpperLamNum; omega,
    by rw [hlam_den]; exact Nat.two_pow_pos _,
    fun b j => by
      change 0 < wordToNat (natToWord (wf + 1) (2 ^ p_beta))
      rw [wordToNat_natToWord_of_lt h2pbeta_lt]; exact Nat.two_pow_pos _⟩

/-- **Approximation-Oracle Early-Exit & Stage-1 Early-Stop Transfer (`approx_early_and_stop_err_le`):**
    1. If `Λ / τ ≤ 1`, then `Δ_H ≤ λ ≤ Λ ≤ τ`, so returning `0` incurs error `≤ ε` against `contTiedTarget`.
    2. If `1 < Λ / τ`, `|t̂ - arcsin(Δ_H / λ)/π| ≤ 1 / (1024 A)`, and `A * t̂ ≤ 1/4`, then `Δ_H < τ`,
       so returning `0` incurs error `≤ ε` against `contTiedTarget`. -/
theorem approx_early_and_stop_err_le {n M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1) (ψ : Ket (QubitVec n))
    (hΔ_le : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.lam)
    (b : Fin B_tied) :
    (inp.A ≤ 1 → |(0 : ℝ) - contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps) ∧
    (∀ t_hat : ℝ, 1 < inp.A → inp.A * t_hat ≤ 1 / 4 →
      |t_hat - Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi| ≤
        1 / (1024 * inp.A) →
      |(0 : ℝ) - contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps) := by
  obtain ⟨hΛ_lo, hΛ_hi, _, _⟩ := approx_upperLam_bounds inp hV
  have hΔ0 := vecNorm_nonneg ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
  have hτ := hV.tau_pos
  have habs := cont_tied_abs_le_of_Delta H H₀ Q hQ inp.betaMat hV.T_pos hV.beta_row ψ b
  have hβTτ : inp.beta * inp.T * inp.tau = inp.eps / 2 := by
    unfold GradApproxOracleInput.tau
    have := hV.beta_pos.ne'; have := hV.T_pos.ne'; field_simp
  constructor
  · intro hA_le
    have hΛ_le_τ : inp.upperLam ≤ inp.tau := (div_le_one hτ).mp hA_le
    rw [zero_sub, abs_neg]
    calc |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b|
        ≤ inp.beta * inp.T * vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := habs
      _ ≤ inp.beta * inp.T * inp.tau :=
          mul_le_mul_of_nonneg_left (hΔ_le.trans (hΛ_lo.trans hΛ_le_τ)) (mul_nonneg hV.beta_pos.le hV.T_pos.le)
      _ = inp.eps / 2 := hβTτ
      _ ≤ inp.eps := by linarith [hV.eps_pos]
  · intro t_hat hA_gt hstop ht_err
    have hcal := (calibration_ratio_deriv_bound hτ hV.lam_pos hΛ_lo (by linarith) hA_gt hΔ0 hΔ_le ht_err).1 hstop
    have hΔ_lt_τ : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) ≤ inp.tau :=
      hcal.1.trans hcal.2.le
    rw [zero_sub, abs_neg]
    calc |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b|
        ≤ inp.beta * inp.T * vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := habs
      _ ≤ inp.beta * inp.T * inp.tau :=
          mul_le_mul_of_nonneg_left hΔ_lt_τ (mul_nonneg hV.beta_pos.le hV.T_pos.le)
      _ = inp.eps / 2 := hβTτ
      _ ≤ inp.eps := by linarith [hV.eps_pos]

/-- **Approximation-Oracle Stage-2 Scale & Precision Transfer (`approx_stage2_scale_err_le`):**
    On the active good calibration branch (`1 < A`, `A * t̂ > 1/4`, `|t̂ - t| ≤ 1/(1024 A)`),
    ANY rational ratio approximation `r_hat` with `|r_hat - calibRatio k t̂| ≤ 1 / (128 A)`
    gives `f_clamped = max (τ/4) (min (2*Λ) (Λ * r_hat))` satisfying:
    1. `|f_clamped - λ * calibRatio k t| ≤ τ / 16` (against the EXACT irrational `λ`!!), AND
    2. `⌈f_clamped / τ⌉ ≤ 4 * β * max 1 (Δ * T / ε) + 2`! -/
theorem approx_stage2_scale_err_le {M B_tied w_in : ℕ}
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (hA_gt : 1 < inp.A) {Δ t_hat r_hat : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ inp.lam)
    (ht_err : |t_hat - Real.arcsin (Δ / inp.lam) / Real.pi| ≤ 1 / (1024 * inp.A))
    (hactive : 1 / 4 < inp.A * t_hat)
    {r : ℕ} (hr_lo : 1 / 4 ≤ ((2 * r + 1 : ℕ) : ℝ) * t_hat)
    (hr_min : ∀ r' < r, ((2 * r' + 1 : ℕ) : ℝ) * t_hat < 1 / 4)
    (hr_err : |r_hat - calibRatio (2 * r + 1) t_hat| ≤ 1 / (128 * inp.A)) :
    let k := 2 * r + 1
    let t := Real.arcsin (Δ / inp.lam) / Real.pi
    let f_clamped := max (inp.tau / 4) (min (2 * inp.upperLam) (inp.upperLam * r_hat))
    let x := max 1 (Δ * inp.T / inp.eps)
    |f_clamped - inp.lam * calibRatio k t| ≤ inp.tau / 16 ∧
    (Nat.ceil (f_clamped / inp.tau) : ℝ) ≤ 4 * inp.beta * x + 2 := by
  intro k t f_clamped x
  obtain ⟨hΛ_lo, hΛ_hi, _, _⟩ := approx_upperLam_bounds inp hV
  have hτ := hV.tau_pos
  have hΛ_pos : 0 < inp.upperLam := lt_of_lt_of_le hV.lam_pos hΛ_lo
  have hcal := (calibration_ratio_deriv_bound hτ hV.lam_pos hΛ_lo (by linarith) hA_gt hΔ0 hΔ_le ht_err).2 hactive
  rcases hcal with ⟨hΔ_ge, h2lt, r₀, ⟨hr0_lo, hr0_min⟩, ⟨hkt_hi, _⟩, hu_bd, hf_range, hf_err_of⟩
  have hr_eq : r = r₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hr0_min r hlt]
    · linarith [hr_min r₀ hgt]
  subst hr_eq
  -- Bound `|calibRatio k t_hat| ≤ 2` using `1/2 ≤ sin(π k t_hat)` from `hu_bd`
  have hsin_ge : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t_hat) :=
    (hu_bd t_hat Set.right_mem_uIcc).1
  have hR_le_two : |calibRatio k t_hat| ≤ 2 := by
    unfold calibRatio
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sin (Real.pi * (k : ℝ) * t_hat)),
      div_le_iff₀ (by linarith : 0 < Real.sin (Real.pi * (k : ℝ) * t_hat))]
    have hsin_le1 : |Real.sin (Real.pi * t_hat)| ≤ 1 := Real.abs_sin_le_one _
    linarith
  have hfraw_t_hat : |inp.upperLam * r_hat - inp.lam * calibRatio k t_hat| ≤ inp.tau / 64 := by
    have hsplit : inp.upperLam * r_hat - inp.lam * calibRatio k t_hat =
        inp.upperLam * (r_hat - calibRatio k t_hat) + (inp.upperLam - inp.lam) * calibRatio k t_hat := by ring
    rw [hsplit]
    have h1 : |inp.upperLam * (r_hat - calibRatio k t_hat)| ≤ inp.tau / 128 := by
      rw [abs_mul, abs_of_pos hΛ_pos]
      calc inp.upperLam * |r_hat - calibRatio k t_hat|
          ≤ inp.upperLam * (1 / (128 * inp.A)) := mul_le_mul_of_nonneg_left hr_err hΛ_pos.le
        _ = inp.tau / 128 := by unfold GradApproxOracleInput.A; field_simp [hΛ_pos.ne', hτ.ne']
    have h2 : |(inp.upperLam - inp.lam) * calibRatio k t_hat| ≤ inp.tau / 128 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hΛ_lo)]
      calc (inp.upperLam - inp.lam) * |calibRatio k t_hat|
          ≤ (inp.tau / 256) * 2 := mul_le_mul (by linarith) hR_le_two (abs_nonneg _) (by positivity)
        _ = inp.tau / 128 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hfraw_t : |inp.upperLam * r_hat - inp.lam * calibRatio k t| ≤ inp.tau / 16 :=
    hf_err_of (inp.upperLam * r_hat) hfraw_t_hat
  have htrue_lo : inp.tau / 4 ≤ inp.lam * calibRatio k t := by linarith [hf_range.1, hΔ_ge, h2lt]
  have htrue_hi : inp.lam * calibRatio k t ≤ 2 * inp.upperLam := by linarith [hf_range.2, hΔ_le, hΛ_lo]
  have hcl_err : |f_clamped - inp.lam * calibRatio k t| ≤ inp.tau / 16 := by
    -- Clamping onto `[a, b]` is 1-Lipschitz around any point in `[a, b]`
    dsimp only [f_clamped]
    have hclamp : ∀ u v a b : ℝ, a ≤ v → v ≤ b → |max a (min b u) - v| ≤ |u - v| := by
      intro u v a b hav hvb
      rcases le_total u a with hua | hua
      · have hmin : min b u = u := min_eq_right (hua.trans (hav.trans hvb))
        rw [hmin, max_eq_left hua, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total u b with hub | hub
        · rw [min_eq_right hub, max_eq_right hua]
        · rw [min_eq_left hub, max_eq_right (hav.trans hvb), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
    exact (hclamp _ _ _ _ htrue_lo htrue_hi).trans hfraw_t
  refine ⟨hcl_err, ?_⟩
  have hft_le : f_clamped ≤ 2 * Δ + inp.tau / 16 := by linarith [(abs_le.mp hcl_err).2, hf_range.2]
  have hdiv_le : f_clamped / inp.tau ≤ 4 * inp.beta * x + 1 / 16 := by
    have h1 : (2 * Δ) / inp.tau = 4 * inp.beta * (Δ * inp.T / inp.eps) := by
      unfold GradApproxOracleInput.tau
      have := hV.beta_pos.ne'; have := hV.T_pos.ne'; have := hV.eps_pos.ne'
      field_simp; ring
    have h2 : 4 * inp.beta * (Δ * inp.T / inp.eps) ≤ 4 * inp.beta * x :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by have := hV.beta_pos; positivity)
    calc f_clamped / inp.tau ≤ (2 * Δ + inp.tau / 16) / inp.tau := div_le_div_of_nonneg_right hft_le hτ.le
      _ = (2 * Δ) / inp.tau + 1 / 16 := by rw [add_div, div_right_comm, div_self hτ.ne']
      _ ≤ 4 * inp.beta * x + 1 / 16 := by linarith
  have hfc_nn : 0 ≤ f_clamped := le_trans (by positivity) (le_max_left _ _)
  have hlt := Nat.ceil_lt_add_one (div_nonneg hfc_nn hτ.le)
  linarith

/-- **Approximation-Oracle Stage-2 Total Tied Error Composition (`approx_stage2_tied_err_le`):**
    Combines ALL FIVE error sources against the exact signed continuous derivative `contTiedTarget`:
    1. Output rounding (`≤ ε / 8`),
    2. Tied coefficient oracle rounding `β̂_{bj}` (`≤ ε / 16`),
    3. Tomography (`≤ 1 / (4 y)`) + clipping + clamped rational scale (`|f_clamped - λ R(t)| ≤ τ / 16`) (`≤ 5/32 ε`),
    4. Continuous Riemann-grid bias (`≤ ε / 8`, or `0` for discrete appending),
    5. Zero-table dyadic grid sampler error (`= 0`) → **total `≤ (15 / 32) * ε < ε`**! -/
theorem approx_stage2_tied_err_le {n M B_tied w_in : ℕ} (hM : 1 ≤ M)
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (_hQ : ∀ j, ‖(Q j).mat‖ ≤ 1) (ψ : Ket (QubitVec n))
    {f_clamped : ℝ} (hf0 : 0 ≤ f_clamped) (hf_le : f_clamped ≤ 2 * inp.upperLam)
    {r y m_grid : ℕ} (hy_ge : f_clamped / inp.tau ≤ (y : ℝ)) (hy_pos : 0 < y)
    {out_val : ℝ} {raw_est : Fin M → ℝ} (b : Fin B_tied)
    (hscale : |f_clamped - inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi)| ≤
      inp.tau / 16)
    (hgrid_target : ∀ j : Fin M,
      |inp.T * (inp.lam * calibRatio (2 * r + 1)
          (Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi)) *
        (max (-1 : ℝ) (min 1 (raw_est j))) -
       inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
         (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))| ≤
      inp.T * f_clamped / (4 * (y : ℝ)))
    (hgrid_bias : |contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b -
      contGridTiedTarget H H₀ Q inp.betaMat inp.T m_grid (MState.pure ψ) b| ≤ inp.eps / 8)
    (hpost : |out_val - ∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * max (-1 : ℝ) (min 1 (raw_est j)))| ≤
      inp.eps / 8) :
    |out_val - contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b| ≤ inp.eps := by
  set t := Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi
  set f_true := inp.lam * calibRatio (2 * r + 1) t
  set clipped : Fin M → ℝ := fun j => max (-1 : ℝ) (min 1 (raw_est j))
  have hclip_abs : ∀ j, |clipped j| ≤ 1 := fun j =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  -- Term 2: `|∑ β̂ T f_clamped clipped - ∑ β T f_clamped clipped| ≤ ε / 16`
  have hbeta_term :
      |∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * clipped j) -
        ∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j)| ≤ inp.eps / 16 := by
    rw [← Finset.sum_sub_distrib]
    have hΛ_pos : 0 < inp.upperLam := lt_of_lt_of_le hV.lam_pos (approx_upperLam_bounds inp hV).1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j : Fin M,
        |inp.betaHat b j * (inp.T * f_clamped * clipped j) -
          inp.betaMat b j * (inp.T * f_clamped * clipped j)| ≤ inp.eps / (16 * (M : ℝ)) := fun j => by
      rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hV.T_pos, abs_of_nonneg hf0]
      have hbh := (approx_betaHat_err_le hM inp hV b j).1
      have hT_pos := hV.T_pos
      have hε_pos := hV.eps_pos
      calc |inp.betaHat b j - inp.betaMat b j| * (inp.T * f_clamped * |clipped j|)
          ≤ (inp.eps / (32 * (M : ℝ) * inp.T * inp.upperLam)) * (inp.T * (2 * inp.upperLam) * 1) := by
            refine mul_le_mul hbh ?_ (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le hT_pos.le) (hclip_abs j) (abs_nonneg _)
              (by positivity)
        _ = inp.eps / (16 * (M : ℝ)) := by
            have := hV.T_pos.ne'; have := hΛ_pos.ne'; have := hMpos.ne'; field_simp; ring
    calc |∑ j : Fin M, (inp.betaHat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * f_clamped * clipped j))|
        ≤ ∑ j : Fin M, |inp.betaHat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * f_clamped * clipped j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin M, inp.eps / (16 * (M : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (M : ℝ) * (inp.eps / (16 * (M : ℝ))) := by simp
      _ = inp.eps / 16 := by field_simp [hMpos.ne']
  -- Term 3: `|∑ β T f_clamped clipped - contGridTiedTarget| ≤ (5/32) ε`
  have hgrid_term :
      |∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j) -
        contGridTiedTarget H H₀ Q inp.betaMat inp.T m_grid (MState.pure ψ) b| ≤ 5 * inp.eps / 32 := by
    unfold contGridTiedTarget
    rw [← Finset.sum_sub_distrib]
    have hβTτ : inp.beta * inp.T * inp.tau = inp.eps / 2 := by
      unfold GradApproxOracleInput.tau
      have := hV.beta_pos.ne'; have := hV.T_pos.ne'; field_simp
    have hfy_le : f_clamped / (4 * (y : ℝ)) ≤ inp.tau / 4 := by
      have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
      have hτ := hV.tau_pos
      have h1 : f_clamped ≤ (y : ℝ) * inp.tau := (div_le_iff₀ hτ).mp hy_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hterm : ∀ j : Fin M,
        |inp.betaMat b j * (inp.T * f_clamped * clipped j) -
          inp.betaMat b j * (inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| ≤
        |inp.betaMat b j| * (5 * inp.T * inp.tau / 16) := fun j => by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have htri : |inp.T * f_clamped * clipped j -
            inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))| ≤
          |inp.T * f_clamped * clipped j - inp.T * f_true * clipped j| +
          |inp.T * f_true * clipped j -
            inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))| :=
        abs_sub_le _ _ _
      have hs1 : |inp.T * f_clamped * clipped j - inp.T * f_true * clipped j| ≤ inp.T * inp.tau / 16 := by
        rw [show inp.T * f_clamped * clipped j - inp.T * f_true * clipped j =
              inp.T * (f_clamped - f_true) * clipped j by ring,
            abs_mul, abs_mul, abs_of_pos hV.T_pos]
        calc inp.T * |f_clamped - f_true| * |clipped j|
            ≤ inp.T * (inp.tau / 16) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hscale hV.T_pos.le) (hclip_abs j) (abs_nonneg _)
                (mul_nonneg hV.T_pos.le (by have := hV.tau_pos; positivity))
          _ = inp.T * inp.tau / 16 := by ring
      have hs2 : |inp.T * f_true * clipped j -
            inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))| ≤
          inp.T * inp.tau / 4 := by
        refine (hgrid_target j).trans ?_
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hfy_le hV.T_pos.le
      linarith
    calc |∑ j : Fin M, (inp.betaMat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j)))) )|
        ≤ ∑ j : Fin M, |inp.betaMat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (contGridSuffix H₀ inp.T m_grid i) (Q j))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |inp.betaMat b j| * (5 * inp.T * inp.tau / 16) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin M, |inp.betaMat b j|) * (5 * inp.T * inp.tau / 16) := (Finset.sum_mul _ _ _).symm
      _ ≤ inp.beta * (5 * inp.T * inp.tau / 16) :=
          mul_le_mul_of_nonneg_right (hV.beta_row b) (by have := hV.T_pos; have := hV.tau_pos; positivity)
      _ = 5 * (inp.beta * inp.T * inp.tau) / 16 := by ring
      _ = 5 * inp.eps / 32 := by rw [hβTτ]; ring
  -- Combine all 4 pieces via triangle inequality (`1/8 + 1/16 + 5/32 + 1/8 = 15/32 < 1`)
  have h1 := abs_sub_le out_val (∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * clipped j))
    (contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b)
  have h2 := abs_sub_le (∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * clipped j))
    (∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j))
    (contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b)
  have h3 := abs_sub_le (∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j))
    (contGridTiedTarget H H₀ Q inp.betaMat inp.T m_grid (MState.pure ψ) b)
    (contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ) b)
  rw [abs_sub_comm] at hgrid_bias
  linarith [hV.eps_pos]

/-! ### 3B. Concrete Diagnostic `D5` (`|+⟩, H = √2 Z, λ = √2, Q = ![Y, Z], row = (1/√2, 0) → -1`) -/

/-- **Concrete Diagnostic `D5` Approximation-Oracle Input (`w_in = 8`, `M = 2`, `B_tied = 1`):**
    Irrational `λ = √2`, irrational tied row `(1/√2, 0)`, rational `T = 1, ε = 1/4, β = 1,
    κ = 1/16, δ = 1/4`, with 100% computable `Nat.sqrt` dyadic oracles! -/
def d5ApproxInput : GradApproxOracleInput 2 1 8 where
  lam          := Real.sqrt 2
  betaMat      := fun _ j => if j = 0 then 1 / Real.sqrt 2 else 0
  T_w          := d5RatWord 1 1
  eps_w        := d5RatWord 1 4
  beta_w       := d5RatWord 1 1
  kappa_w      := d5RatWord 1 16
  delta_w      := d5RatWord 1 4
  lamApprox    := sqrt2Approx
  betaApprox   := fun p _ j => if j = 0 then invSqrt2Approx p else 0
  oracleBitOps := fun p => 16 * (p + 1) ^ 2

/-- 1-qubit `|+⟩` ket (`(1/√2)(|0⟩ + |1⟩)`), prepared by `H |0⟩`. -/
def d5PlusKet : Ket (QubitVec 1) :=
  ⟨fun _ => ((Real.sqrt 2)⁻¹ : ℂ), by
    let e : QubitVec 1 ≃ Qubit := Equiv.funUnique (Fin 1) Qubit
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num⟩

/-- 1-qubit Hadamard unitary on `QubitVec 1` (`d5HadamardU *ᵥ |0⟩ = |+⟩`). -/
def d5HadamardU : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  fun x y => hadamard1Mat (x 0) (y 0)

lemma d5HadamardU_mem_unitary : d5HadamardU ∈ Matrix.unitaryGroup (QubitVec 1) ℂ :=
  mat1OfQubit_mem_unitary hadamard1Mat_mem_unitary

lemma d5HadamardU_mul_zero : unitaryMulKet d5HadamardU d5HadamardU_mem_unitary (zeroQubitKet 1) = d5PlusKet := by
  apply Ket.ext; intro x
  change (d5HadamardU *ᵥ (zeroQubitKet 1).vec) x = d5PlusKet.vec x
  simp only [d5HadamardU, d5PlusKet, Matrix.mulVec, dotProduct, zeroQubitKet_vec]
  rw [Finset.sum_eq_single (0 : QubitVec 1)]
  · simp only [↓reduceIte, mul_one, Pi.zero_apply]
    rcases qbit_cases_s (x 0) with h | h <;> simp [h, hadamard1Mat]
  · intro y _ hy; simp [hy]
  · simp

/-- 1-qubit Pauli-`Y` Hermitian operator on `QubitVec 1`. -/
def pauliY1QubitHerm : HermitianMat (QubitVec 1) ℂ := pauliHerm (fun _ => Pauli1.Y)

/-- Concrete `D5` Hamiltonian `H = √2 · Z` on 1 qubit (irrational `λ = √2`). -/
def d5Ham : HermitianMat (QubitVec 1) ℂ := Real.sqrt 2 • pauliZ1QubitHerm

/-- Concrete `D5` observable list `Q = ![Y, Z]` (`M = 2`). -/
def d5Q : Fin 2 → HermitianMat (QubitVec 1) ℂ := ![pauliY1QubitHerm, pauliZ1QubitHerm]

/-- Exact 0-ancilla block encoding `U_H = Z` of `d5Ham / √2 = Z`. -/
def d5UH : Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ :=
  fun p q => pauliZ1QubitHerm.mat p.2 q.2

lemma d5UH_blockEncoding :
    IsBlockEncoding d5UH (((Real.sqrt 2)⁻¹ : ℝ) • d5Ham.mat) 1 0 := by
  have hZ_u : pauliZ1QubitHerm.mat ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZ1QubitHerm.H.eq]
    simp [pauliZ1QubitHerm]
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hscale : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • d5Ham.mat = pauliZ1QubitHerm.mat := by
    dsimp only [d5Ham]; rw [HermitianMat.mat_smul]
    ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsq_pos.ne', Complex.ofReal_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a1, x1⟩ ⟨a2, x2⟩
    have ha : a1 = a2 := funext fun i => Fin.elim0 i
    subst ha
    have hZ1 := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp hZ_u) x1 x2
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hZ1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, d5UH, Matrix.one_apply, Prod.mk.injEq,
      true_and, Fintype.sum_prod_type]
    have huniq : ∀ (f : QubitVec 0 → ℂ), ∑ a : QubitVec 0, f a = f a1 := fun f => by
      rw [Finset.sum_eq_single a1]
      · intro b _ hb; exfalso; exact hb (funext fun i => Fin.elim0 i)
      · intro h; exact absurd (Finset.mem_univ a1) h
    rw [huniq]; exact hZ1
  · have hzb : zeroBlock d5UH = pauliZ1QubitHerm.mat := by ext x y; rfl
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) • d5Ham.mat) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • d5Ham.mat := by
      ext x y; simp [Complex.real_smul]
    rw [hzb, h1, hscale, Complex.ofReal_one, one_smul, sub_self, norm_zero]

lemma sqrt2Approx_err (p : ℕ) :
    |(sqrt2Approx p : ℝ) / (2 : ℝ) ^ p - Real.sqrt 2| ≤ 1 / (2 : ℝ) ^ p := by
  unfold sqrt2Approx
  set q := Nat.sqrt (2 * 4 ^ p)
  have hq_sq : q * q ≤ 2 * 4 ^ p := Nat.sqrt_le (2 * 4 ^ p)
  have hq_lt : 2 * 4 ^ p < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (2 * 4 ^ p)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hrhs_nn : (0 : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ p := mul_nonneg (Real.sqrt_nonneg 2) h2p.le
  have h4p : (2 * 4 ^ p : ℝ) = (Real.sqrt 2 * (2 : ℝ) ^ p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul, mul_comm p 2, pow_mul]; norm_num
  have hqR_le : (q : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ p := by
    have h1 : (q : ℝ) ^ 2 ≤ (Real.sqrt 2 * (2 : ℝ) ^ p) ^ 2 := by
      rw [← h4p, sq]; exact_mod_cast hq_sq
    nlinarith [Nat.cast_nonneg (α := ℝ) q, hrhs_nn]
  have hqR_gt : Real.sqrt 2 * (2 : ℝ) ^ p < (q : ℝ) + 1 := by
    have h1 : (Real.sqrt 2 * (2 : ℝ) ^ p) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
      rw [← h4p, sq]; exact_mod_cast hq_lt
    nlinarith [Nat.cast_nonneg (α := ℝ) q, hrhs_nn]
  rw [abs_le]
  constructor
  · have h1 : Real.sqrt 2 - 1 / (2 : ℝ) ^ p ≤ (q : ℝ) / (2 : ℝ) ^ p := by
      rw [le_div_iff₀ h2p, sub_mul, one_div, inv_mul_cancel₀ h2p.ne']; linarith
    linarith
  · have h1 : (q : ℝ) / (2 : ℝ) ^ p ≤ Real.sqrt 2 := (div_le_iff₀ h2p).mpr hqR_le
    linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ p by positivity]

lemma invSqrt2Approx_err (p : ℕ) :
    |(invSqrt2Approx p : ℝ) / (2 : ℝ) ^ p - 1 / Real.sqrt 2| ≤ 1 / (2 : ℝ) ^ p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [invSqrt2Approx, ↓reduceIte, Int.cast_one, pow_zero, div_one]
    have hsq1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hinv_le : 1 / Real.sqrt 2 ≤ 1 := by rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]; exact hsq1
    rw [abs_le]; constructor <;> linarith
  · have hp1 : 1 ≤ p := by omega
    simp only [invSqrt2Approx, hp0, ↓reduceIte, Int.cast_natCast]
    set q := Nat.sqrt (2 ^ (2 * p - 1))
    have hq_sq : q * q ≤ 2 ^ (2 * p - 1) := Nat.sqrt_le _
    have hq_lt : 2 ^ (2 * p - 1) < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have htarget : ((2 ^ (2 * p - 1) : ℕ) : ℝ) = ((1 / Real.sqrt 2) * (2 : ℝ) ^ p) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ← pow_mul, mul_comm p 2]
      have hpow : (2 : ℝ) ^ (2 * p) = 2 * (2 : ℝ) ^ (2 * p - 1) := by
        rw [← pow_succ', show 2 * p - 1 + 1 = 2 * p by omega]
      rw [hpow]; ring
    have hqR_le : (q : ℝ) ≤ (1 / Real.sqrt 2) * (2 : ℝ) ^ p := by
      have h1 : (q : ℝ) ^ 2 ≤ ((1 / Real.sqrt 2) * (2 : ℝ) ^ p) ^ 2 := by
        rw [← htarget, sq]; exact_mod_cast hq_sq
      nlinarith [Nat.cast_nonneg (α := ℝ) q, show (0 : ℝ) ≤ (1 / Real.sqrt 2) * (2 : ℝ) ^ p by positivity]
    have hqR_gt : (1 / Real.sqrt 2) * (2 : ℝ) ^ p < (q : ℝ) + 1 := by
      have h1 : ((1 / Real.sqrt 2) * (2 : ℝ) ^ p) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
        rw [← htarget, sq]; exact_mod_cast hq_lt
      nlinarith [Nat.cast_nonneg (α := ℝ) q, show (0 : ℝ) ≤ (1 / Real.sqrt 2) * (2 : ℝ) ^ p by positivity]
    rw [abs_le]
    constructor
    · have h1 : 1 / Real.sqrt 2 - 1 / (2 : ℝ) ^ p ≤ (q : ℝ) / (2 : ℝ) ^ p := by
        rw [le_div_iff₀ h2p, sub_mul, div_mul_cancel₀ _ h2p.ne']; linarith
      linarith
    · have h1 : (q : ℝ) / (2 : ℝ) ^ p ≤ 1 / Real.sqrt 2 := (div_le_iff₀ h2p).mpr hqR_le
      linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ p by positivity]

private lemma d5RatWord_spec {p q : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ 8) (hq0 : 0 < q) (hq : q < 2 ^ 9) :
    0 < intWordToInt (d5RatWord p q).num ∧
    0 < wordToNat (d5RatWord p q).den ∧
    ratWordToReal (d5RatWord p q) = (p : ℝ) / (q : ℝ) := by
  have hpn : wordToNat (natToWord 9 p) = p := wordToNat_natToWord_of_lt (by omega)
  have hpi : intWordToInt (natToWord 9 p) = (p : ℤ) :=
    (intWordToInt_eq_nat_of_lt_half (w := 8) _ (by rw [hpn]; exact hp)).trans (by rw [hpn])
  have hqd : wordToNat (natToWord 9 q) = q := wordToNat_natToWord_of_lt hq
  refine ⟨by change 0 < intWordToInt (natToWord 9 p); rw [hpi]; omega,
    by change 0 < wordToNat (natToWord 9 q); rw [hqd]; omega, ?_⟩
  unfold ratWordToReal d5RatWord; simp only [hpi, hqd]; push_cast; rfl

lemma d5ApproxInput_valid : d5ApproxInput.Valid := by
  have h11 := d5RatWord_spec (p := 1) (q := 1) (by omega) (by norm_num) (by omega) (by norm_num)
  have h14 := d5RatWord_spec (p := 1) (q := 4) (by omega) (by norm_num) (by omega) (by norm_num)
  have h116 := d5RatWord_spec (p := 1) (q := 16) (by omega) (by norm_num) (by omega) (by norm_num)
  have hbeta : d5ApproxInput.beta = 1 := by change ratWordToReal (d5RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  have hdel : d5ApproxInput.delta = 1 / 4 := by change ratWordToReal (d5RatWord 1 4) = 1 / 4; rw [h14.2.2]; norm_num
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ge1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact
    { lam_pos := hsq_pos
      lam_le_pow := by
        have h2 : Real.sqrt 2 ≤ 2 := by
          have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        exact h2.trans (by norm_num)
      T_num_pos := h11.1, T_den_pos := h11.2.1
      eps_num_pos := h14.1, eps_den_pos := h14.2.1
      beta_num_pos := h11.1, beta_den_pos := h11.2.1
      kappa_num_pos := h116.1, kappa_den_pos := h116.2.1
      delta_num_pos := h14.1, delta_den_pos := h14.2.1
      beta_ge1 := by rw [hbeta]
      delta_lt_half := by rw [hdel]; norm_num
      beta_row := fun b => by
        fin_cases b
        change ∑ j : Fin 2, |d5ApproxInput.betaMat 0 j| ≤ d5ApproxInput.beta
        rw [Fin.sum_univ_two, hbeta]
        simp only [d5ApproxInput, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, abs_zero, add_zero,
          abs_of_pos (div_pos one_pos hsq_pos)]
        exact (div_le_one hsq_pos).mpr hsq_ge1
      lamApprox_err := sqrt2Approx_err
      betaApprox_err := fun p b j => by
        fin_cases b; fin_cases j
        · simpa [d5ApproxInput] using invSqrt2Approx_err p
        · change |((0 : ℤ) : ℝ) / (2 : ℝ) ^ p - 0| ≤ 1 / (2 : ℝ) ^ p
          simp only [Int.cast_zero, zero_div, sub_self, abs_zero]; positivity
      oracle_poly := ⟨16, 2, by norm_num, fun p => by
        change ((16 * (p + 1) ^ 2 : ℕ) : ℝ) ≤ 16 * ((8 + p + 1 : ℕ) : ℝ) ^ 2
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) p]⟩ }

/-- Elementary irrationality of `√2`: no rational `q : ℚ` equals `Real.sqrt 2`. -/
lemma sqrt_two_ne_rat : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 2 := by
  intro q hq
  have hsq : ((q : ℝ)) ^ 2 = 2 := by rw [hq, Real.sq_sqrt (by norm_num)]
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hqR, div_pow] at hsq
  have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 := by
    have := (div_eq_iff (pow_ne_zero 2 hden0)).mp hsq; linarith
  have hZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hN : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
    rw [← h1] at hZ; exact_mod_cast hZ
  have hdvd_num : 2 ∣ q.num.natAbs := by
    have hmod : q.num.natAbs % 2 = 0 := by
      have hsq_mod : (q.num.natAbs ^ 2) % 2 = 0 := by rw [hN]; omega
      have h2 := Nat.mul_mod q.num.natAbs q.num.natAbs 2
      rw [← sq, hsq_mod] at h2
      rcases Nat.mod_two_eq_zero_or_one q.num.natAbs with h | h
      · exact h
      · rw [h] at h2; omega
    exact Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd_num
  have hN2 : q.den ^ 2 = 2 * k ^ 2 := by rw [hk] at hN; nlinarith
  have hdvd_den : 2 ∣ q.den := by
    have hmod : q.den % 2 = 0 := by
      have hsq_mod : (q.den ^ 2) % 2 = 0 := by rw [hN2]; omega
      have h2 := Nat.mul_mod q.den q.den 2
      rw [← sq, hsq_mod] at h2
      rcases Nat.mod_two_eq_zero_or_one q.den with h | h
      · exact h
      · rw [h] at h2; omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  have h2dvd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [hcop] at h2dvd
  omega

/-- Elementary irrationality of `1 / √2`: no rational `q : ℚ` equals `1 / Real.sqrt 2`. -/
lemma inv_sqrt_two_ne_rat : ∀ q : ℚ, (q : ℝ) ≠ 1 / Real.sqrt 2 := by
  intro q hq
  apply sqrt_two_ne_rat (2 * q)
  push_cast; rw [hq]
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mul_one_div, div_eq_iff hpos, Real.mul_self_sqrt (by norm_num)]

private lemma pauli1_entry_eval (p : Pauli1) (a b : Qubit) :
    (pauliHerm (fun _ : Fin 1 => p)).mat
      ((Equiv.funUnique (Fin 1) Qubit).symm a)
      ((Equiv.funUnique (Fin 1) Qubit).symm b) = pauli1Mat p a b := by
  rw [pauliHerm_mat, pauliMat_apply, Fin.prod_univ_one]; rfl

/-- **Diagnostic `D5` Concrete Witness (`diagnostic_D5_irrational_sqrt2_witness`, the paper correspondence review):**
    On 1 qubit, `|+⟩ = H|0⟩`, `H = √2 Z` (`λ = √2`, exact 0-ancilla block encoding `U_H = Z`),
    `Q = ![Y, Z]`, tied row `(1/√2, 0)`:
    1. Proves BOTH `λ = √2` AND `β_{0,0} = 1/√2` are **irrational** (`∀ q : ℚ, (q : ℝ) ≠ ...`);
    2. Proves `d5ApproxInput.Valid` with 100% computable `Nat.sqrt` dyadic oracles (`d5ApproxInput.upperLam ∈ [√2, √2 + 1/2048]`);
    3. Proves exact residual `Δ_H = √2`, exact `gradDir H |+⟩ Y = -√2`, exact `gradDir H |+⟩ Z = 0`;
    4. Proves exact continuous (`H₀ = 0, T = 1`) AND discrete-appending `HasDerivAt` equals **`-1`**! -/
theorem diagnostic_D5_irrational_sqrt2_witness :
    (∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.lam) ∧
    (∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.betaMat 0 0) ∧
    d5ApproxInput.Valid ∧
    IsBlockEncoding d5UH (((d5ApproxInput.lam)⁻¹ : ℝ) • d5Ham.mat) 1 0 ∧
    (d5ApproxInput.lam ≤ d5ApproxInput.upperLam ∧ d5ApproxInput.upperLam ≤ d5ApproxInput.lam + d5ApproxInput.tau / 256) ∧
    vecNorm ((d5Ham.mat - ((MState.pure d5PlusKet).exp_val d5Ham : ℂ) • 1) *ᵥ d5PlusKet.vec) = Real.sqrt 2 ∧
    gradDir d5Ham (MState.pure d5PlusKet) pauliY1QubitHerm = -Real.sqrt 2 ∧
    gradDir d5Ham (MState.pure d5PlusKet) pauliZ1QubitHerm = 0 ∧
    contTiedTarget d5Ham 0 d5Q d5ApproxInput.betaMat d5ApproxInput.T (MState.pure d5PlusKet) 0 = -1 ∧
    (let Q_tied : HermitianMat (QubitVec 1) ℂ := ∑ j : Fin 2, d5ApproxInput.betaMat 0 j • d5Q j
     let Uθ : ℝ → Matrix (QubitVec 1) (QubitVec 1) ℂ := fun θ => unitaryEvol ((θ / 2 : ℝ) • Q_tied) 1 * d5HadamardU
     let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := fun _ =>
       Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) d5HadamardU_mem_unitary
     HasDerivAt (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet 1))).exp_val d5Ham) (-1) 0) := by
  have hirr_lam : ∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.lam := sqrt_two_ne_rat
  have hirr_b0 : ∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.betaMat 0 0 := inv_sqrt_two_ne_rat
  have hV := d5ApproxInput_valid
  have hΛ := approx_upperLam_bounds d5ApproxInput hV
  have hT1 : d5ApproxInput.T = 1 := by
    have h11 := d5RatWord_spec (p := 1) (q := 1) (by omega) (by norm_num) (by omega) (by norm_num)
    change ratWordToReal (d5RatWord 1 1) = 1; rw [h11.2.2]; norm_num
  -- Compute exact `E = ⟨+| √2 Z |+⟩ = 0` and `Δ = √2`
  let e1 : QubitVec 1 ≃ Qubit := Equiv.funUnique (Fin 1) Qubit
  have hE : (MState.pure d5PlusKet).exp_val d5Ham = 0 := by
    rw [pure_exp_val_eq_vecInner_re]
    unfold vecInner Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    simp_rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    simp only [d5PlusKet, d5Ham, HermitianMat.mat_smul, Matrix.smul_apply, pauliZ1QubitHerm, e1,
      pauli1_entry_eval, pauli1Mat, Qubit.Z, Complex.real_smul]
    trans (0 : ℂ).re
    · congr 1; simp
    · exact Complex.zero_re
  have hΔ : vecNorm ((d5Ham.mat - ((MState.pure d5PlusKet).exp_val d5Ham : ℂ) • 1) *ᵥ d5PlusKet.vec) = Real.sqrt 2 := by
    rw [hE, Complex.ofReal_zero, zero_smul, sub_zero]
    unfold vecNorm vecNormSq
    rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    have hsq : ∀ b : Qubit,
        ‖(d5Ham.mat *ᵥ d5PlusKet.vec) (e1.symm b)‖ ^ 2 = 1 := fun b => by
      have hv : ∀ b' : Qubit, (d5Ham.mat *ᵥ d5PlusKet.vec) (e1.symm b') = if b' = 0 then 1 else -1 := fun b' => by
        unfold Matrix.mulVec dotProduct
        rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
        rcases qbit_cases_s b' with rfl | rfl <;>
          (simp only [d5PlusKet, d5Ham, HermitianMat.mat_smul, Matrix.smul_apply, pauliZ1QubitHerm, e1,
             pauli1_entry_eval, pauli1Mat, Qubit.Z, Complex.real_smul]; simp)
      rw [hv b]; rcases qbit_cases_s b with rfl | rfl <;> norm_num
    rw [hsq 0, hsq 1]; norm_num
  have hgY : gradDir d5Ham (MState.pure d5PlusKet) pauliY1QubitHerm = -Real.sqrt 2 := by
    rw [gradDir, pure_exp_val_eq_vecInner_re]
    unfold vecInner Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    simp_rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    simp only [d5PlusKet, hermCommutator_mat, d5Ham, pauliY1QubitHerm, pauliZ1QubitHerm,
      HermitianMat.mat_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Complex.real_smul, smul_eq_mul]
    simp_rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_two]
    simp only [e1, pauli1_entry_eval, pauli1Mat, Qubit.Y, Qubit.Z, Matrix.of_apply]
    ring_nf
    simp
    ring
  have hgZ : gradDir d5Ham (MState.pure d5PlusKet) pauliZ1QubitHerm = 0 := by
    rw [gradDir, pure_exp_val_eq_vecInner_re]
    have hcomm0 : (hermCommutator pauliZ1QubitHerm d5Ham).mat = 0 := by
      rw [hermCommutator_mat, d5Ham, HermitianMat.mat_smul, Matrix.mul_smul, Matrix.smul_mul, sub_self, smul_zero]
    rw [hcomm0, Matrix.zero_mulVec, vecInner_zero_right, Complex.zero_re]
  have htarget1 : contTiedTarget d5Ham 0 d5Q d5ApproxInput.betaMat 1 (MState.pure d5PlusKet) 0 = -1 := by
    unfold contTiedTarget
    rw [Fin.sum_univ_two]
    have h0 : ∀ (Q' : HermitianMat (QubitVec 1) ℂ),
        ∫ s in (0 : ℝ)..1, gradDir d5Ham (MState.pure d5PlusKet) (unitaryConjHerm (unitaryEvol 0 (1 - s)) Q') =
        gradDir d5Ham (MState.pure d5PlusKet) Q' := fun Q' => by
      have hU0 : ∀ s : ℝ, unitaryConjHerm (unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) (1 - s)) Q' = Q' := fun s => by
        apply HermitianMat.ext_iff.mpr
        rw [unitaryConjHerm_mat]
        have he : unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) (1 - s) = 1 := by
          unfold unitaryEvol; simp
        rw [he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      simp_rw [hU0, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [h0, h0]
    simp only [d5ApproxInput, d5Q, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_mul, add_zero, hgY]
    have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpos]
  have htarget : contTiedTarget d5Ham 0 d5Q d5ApproxInput.betaMat d5ApproxInput.T (MState.pure d5PlusKet) 0 = -1 := by
    rw [hT1]; exact htarget1
  have hderiv := contTiedTarget_hasDerivAt d5Ham 0 d5Q d5ApproxInput.betaMat 1 d5HadamardU d5HadamardU_mem_unitary 0
  have hUevol : unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) 1 * d5HadamardU = d5HadamardU := by
    have he : unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) 1 = 1 := by unfold unitaryEvol; simp
    rw [he, Matrix.one_mul]
  have hket_eq : unitaryMulKet (unitaryEvol (0 : HermitianMat (QubitVec 1) ℂ) 1 * d5HadamardU)
      (Submonoid.mul_mem _ (unitaryEvol_unitary 0 1) d5HadamardU_mem_unitary) (zeroQubitKet 1) = d5PlusKet := by
    rw [← d5HadamardU_mul_zero]; apply Ket.ext; intro x; simp [unitaryMulKet, hUevol]
  dsimp only at hderiv
  rw [hket_eq, htarget1] at hderiv
  exact ⟨hirr_lam, hirr_b0, hV, d5UH_blockEncoding, ⟨hΛ.1, hΛ.2.1⟩, hΔ, hgY, hgZ, htarget,
    by simpa only [zero_add] using hderiv⟩

end ApproxOracleAndD5

/-! ## Section 4: Discrete Gate Appending, Pauli-to-LocalGate Circuits, & Zero-Oracle Stage 2 -/

section DiscreteAppendAndZeroOracleStage2

/-- Exact signed derivative target for discrete gate appending `U(θ) = exp(-i (θ/2) Q_tied) U_ref`
    (`app_extensions.tex:44–49`): `∑_j β_{bj} g(Q_j)`. -/
def appendTiedTarget {n M B_tied : ℕ}
    (H : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (ρ₀ : MState (QubitVec n)) : Fin B_tied → ℝ :=
  fun b => ∑ j : Fin M, β_mat b j * gradDir H ρ₀ (Q j)

/-- Exact identity: discrete gate appending is the `H₀ = 0, T = 1` specialization of `contTiedTarget`! -/
lemma contTiedTarget_zeroH0_oneT_eq_appendTiedTarget {n M B_tied : ℕ}
    (H : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (ρ₀ : MState (QubitVec n)) (b : Fin B_tied) :
    contTiedTarget H 0 Q β_mat 1 ρ₀ b = appendTiedTarget H Q β_mat ρ₀ b := by
  unfold contTiedTarget appendTiedTarget
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ s : ℝ, unitaryConjHerm (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 - s)) (Q j) = Q j := fun s => by
    apply HermitianMat.ext_iff.mpr
    have he : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 - s) = 1 := by unfold unitaryEvol; simp
    rw [unitaryConjHerm_mat, he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  simp_rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- Exact zero-grid-bias identity at `m_grid = 0, H₀ = 0, T = 1` (`contGridTiedTarget = appendTiedTarget`). -/
lemma contGridTiedTarget_zeroH0_oneT_zeroGrid {n M B_tied : ℕ}
    (H : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ) (ρ₀ : MState (QubitVec n)) (b : Fin B_tied) :
    contGridTiedTarget H 0 Q β_mat 1 0 ρ₀ b = appendTiedTarget H Q β_mat ρ₀ b := by
  unfold contGridTiedTarget appendTiedTarget
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : unitaryConjHerm (contGridSuffix (0 : HermitianMat (QubitVec n) ℂ) 1 0 ⟨0, by norm_num⟩) (Q j) = Q j := by
    apply HermitianMat.ext_iff.mpr
    have he : contGridSuffix (0 : HermitianMat (QubitVec n) ℂ) 1 0 ⟨0, by norm_num⟩ = 1 := by
      unfold contGridSuffix unitaryEvol; simp
    rw [unitaryConjHerm_mat, he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  unfold probExpect
  rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
  · have hp : (finUniformDist (2 ^ 0) (Nat.two_pow_pos 0) ⟨0, by norm_num⟩ : ℝ) = 1 := by
      unfold finUniformDist; simp [ProbDistribution.mk']
    dsimp only; rw [hp, one_mul, h1, one_mul]
  · intro y _ hy; exfalso; exact hy (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Discrete Gate-Appending `HasDerivAt` (`appendTiedTarget_hasDerivAt`):**
    For `U(θ) = exp(-i (θ/2) Q_tied) U_ref`, `d/dθ E(θ)|_{θ=0} = appendTiedTarget H Q β_mat |ψ⟩⟨ψ| b`! -/
theorem appendTiedTarget_hasDerivAt {n M B_tied : ℕ}
    (H : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (β_mat : Fin B_tied → Fin M → ℝ)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (b : Fin B_tied) :
    let Q_tied : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, β_mat b j • Q j
    let Uθ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol Q_tied (θ / 2) * U_ref
    let hUθ : ∀ θ, Uθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
      Submonoid.mul_mem _ (unitaryEvol_unitary Q_tied (θ / 2)) hU_ref
    HasDerivAt
      (fun θ : ℝ => (unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
      (appendTiedTarget H Q β_mat (MState.pure (unitaryMulKet U_ref hU_ref (zeroQubitKet n))) b)
      0 := by
  intro Q_tied Uθ hUθ
  have hc := contTiedTarget_hasDerivAt H 0 Q β_mat 1 U_ref hU_ref b
  have hev_eq : ∀ θ : ℝ, unitaryEvol (0 + (θ / 2 : ℝ) • Q_tied) 1 = unitaryEvol Q_tied (θ / 2) := fun θ => by
    unfold unitaryEvol
    rw [zero_add, HermitianMat.mat_smul]
    congr 1; ext x y; simp [Complex.real_smul]; ring
  have hU0 : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) 1 * U_ref = U_ref := by
    have he : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) 1 = 1 := by unfold unitaryEvol; simp
    rw [he, Matrix.one_mul]
  have hket : unitaryMulKet (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) 1 * U_ref)
      (Submonoid.mul_mem _ (unitaryEvol_unitary 0 1) hU_ref) (zeroQubitKet n) =
      unitaryMulKet U_ref hU_ref (zeroQubitKet n) := by
    apply Ket.ext; intro x; simp [unitaryMulKet, hU0]
  dsimp only at hc
  rw [hket, contTiedTarget_zeroH0_oneT_eq_appendTiedTarget] at hc
  have hst : ∀ θ : ℝ,
      unitaryConjState (Uθ θ) (hUθ θ) (MState.pure (zeroQubitKet n)) =
      unitaryConjState (unitaryEvol ((0 : HermitianMat (QubitVec n) ℂ) + (θ / 2 : ℝ) • Q_tied) 1 * U_ref)
        (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_ref) (MState.pure (zeroQubitKet n)) := fun θ => by
    apply MState.ext; apply HermitianMat.ext_iff.mpr
    simp only [Uθ, hev_eq]
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only; rw [hst θ]

/-! ### 4B. Exact Local-Gate Circuit Realization for Pauli Strings & Flag-Lifted `-Y ⊗ Q_j` -/

private lemma pauli1Mat_mem_unitary (p : Pauli1) : pauli1Mat p ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  cases p <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma negY1Mat_mem_unitary : (-pauli1Mat Pauli1.Y) ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact (Matrix.mem_unitaryGroup_iff).mp (pauli1Mat_mem_unitary .Y)

/-- **Exact `0`-ancilla, `n`-gate `LocalGateCircuitDesc 0 n n` for any `n`-qubit Pauli string `P`!** -/
def pauliToLocalGateCircuit {n : ℕ} (P : PauliString n) : LocalGateCircuitDesc 0 n n where
  gates := (List.finRange n).map fun i =>
    .one ⟨i.val, by omega⟩ (mat1OfQubit (pauli1Mat (P i)))
      (mat1OfQubit_mem_unitary (pauli1Mat_mem_unitary (P i)))
      (fun b => roundNearestMat b (mat1OfQubit (pauli1Mat (P i))))
      (fun b => decodeDyadicMat_roundNearest_err b _)
  hlen := by simp [List.length_finRange]
  haS := Nat.zero_le n

/-- Exact `zeroBlock` equality for `pauliToLocalGateCircuit P`: `zeroBlock (evalLocalCircuit ...) = pauliMat P`! -/
theorem pauliToLocalGateCircuit_zeroBlock {n : ℕ} (P : PauliString n) :
    zeroBlock (evalLocalCircuit (pauliToLocalGateCircuit P)) = (pauliHerm P).mat := by
  have hprod : ∀ (L : List (Fin n)), L.Nodup →
      (L.map fun i => liftSubsetMat (singleEmb (⟨i.val, by omega⟩ : Fin (0 + n))) (mat1OfQubit (pauli1Mat (P i)))).prod =
      Matrix.of fun x y : QubitVec (0 + n) =>
        if ∀ k : Fin n, k ∉ L → x ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩ then
          (L.map fun i => pauli1Mat (P i) (x ⟨i.val, by omega⟩) (y ⟨i.val, by omega⟩)).prod
        else 0 := by
    intro L hnd
    induction L with
    | nil =>
        ext x y; simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Matrix.of_apply]
        have hiff : x = y ↔ ∀ k : Fin n, k ∉ ([] : List (Fin n)) → x ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩ :=
          ⟨fun h _ _ => congrFun h _, fun h => funext fun k => h ⟨k.val, by omega⟩ (by simp)⟩
        by_cases hxy : x = y
        · rw [ite_true_of hxy, ite_true_of (hiff.mp hxy)]
        · rw [ite_false_of hxy, ite_false_of (fun ha => hxy (hiff.mpr ha))]
    | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, ih hnd.2]
        ext x y
        rw [Matrix.mul_apply]
        have hsing : ∀ z : QubitVec (0 + n),
            liftSubsetMat (singleEmb (⟨a.val, by omega⟩ : Fin (0 + n))) (mat1OfQubit (pauli1Mat (P a))) x z =
            if ∀ u : Fin (0 + n), u ≠ ⟨a.val, by omega⟩ → x u = z u then
              pauli1Mat (P a) (x ⟨a.val, by omega⟩) (z ⟨a.val, by omega⟩)
            else 0 := fun z => by
          have hiff : (∀ u : Fin (0 + n), u ∉ Set.range (singleEmb (⟨a.val, by omega⟩ : Fin (0 + n))) → x u = z u) ↔
              (∀ u : Fin (0 + n), u ≠ ⟨a.val, by omega⟩ → x u = z u) := by
            constructor <;> intro h u hu
            · exact h u (fun ⟨_, heq⟩ => hu heq.symm)
            · exact h u (fun heq => hu ⟨0, heq.symm⟩)
          have h0 : singleEmb (⟨a.val, by omega⟩ : Fin (0 + n)) 0 = ⟨a.val, by omega⟩ := rfl
          simp only [liftSubsetMat, mat1OfQubit]
          by_cases hc : ∀ u : Fin (0 + n), u ≠ ⟨a.val, by omega⟩ → x u = z u
          · rw [ite_true_of (hiff.mpr hc), ite_true_of hc, h0]
          · rw [ite_false_of (fun ha => hc (hiff.mp ha)), ite_false_of hc]
        simp_rw [hsing, Matrix.of_apply]
        let z0 : QubitVec (0 + n) := Function.update x ⟨a.val, by omega⟩ (y ⟨a.val, by omega⟩)
        rw [Finset.sum_eq_single z0]
        · have hz0_ne : ∀ u : Fin (0 + n), u ≠ ⟨a.val, by omega⟩ → x u = z0 u := fun u hu => by simp [z0, hu]
          have hz0_a : z0 ⟨a.val, by omega⟩ = y ⟨a.val, by omega⟩ := by simp [z0]
          have hz0_rest : ∀ i ∈ rest, z0 ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := fun i hi => by
            have hne : (⟨i.val, by omega⟩ : Fin (0 + n)) ≠ ⟨a.val, by omega⟩ :=
              fun e => hnd.1 (by have : i = a := Fin.ext (by simpa using congrArg Fin.val e); rwa [← this])
            simp [z0, hne]
          have hiff : (∀ k : Fin n, k ∉ rest → z0 ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩) ↔
              (∀ k : Fin n, k ∉ a :: rest → x ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩) := by
            constructor
            · intro h k hk
              have hka : k ≠ a := fun e => hk (e ▸ List.mem_cons_self)
              have hkr : k ∉ rest := fun hr => hk (List.mem_cons_of_mem a hr)
              have hne : (⟨k.val, by omega⟩ : Fin (0 + n)) ≠ ⟨a.val, by omega⟩ :=
                fun e => hka (Fin.ext (by simpa using congrArg Fin.val e))
              have hk' := h k hkr
              simpa [z0, hne] using hk'
            · intro h k hkr
              by_cases hka : k = a
              · subst hka; exact hz0_a
              · have hne : (⟨k.val, by omega⟩ : Fin (0 + n)) ≠ ⟨a.val, by omega⟩ :=
                  fun e => hka (Fin.ext (by simpa using congrArg Fin.val e))
                simp only [z0, Function.update_of_ne hne]
                exact h k (fun hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hka rfl; exact hkr hr)
          have hmap_eq : List.map (fun i => pauli1Mat (P i) (z0 ⟨i.val, by omega⟩) (y ⟨i.val, by omega⟩)) rest =
              List.map (fun i => pauli1Mat (P i) (x ⟨i.val, by omega⟩) (y ⟨i.val, by omega⟩)) rest :=
            List.map_congr_left fun i hi => by rw [hz0_rest i hi]
          rw [ite_true_of hz0_ne, hz0_a, hmap_eq]
          by_cases hc : ∀ k : Fin n, k ∉ a :: rest → x ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩
          · rw [ite_true_of (hiff.mpr hc), ite_true_of hc]
          · rw [ite_false_of (fun ha => hc (hiff.mp ha)), ite_false_of hc, mul_zero]
        · intro z _ hz
          by_cases hc1 : ∀ u : Fin (0 + n), u ≠ ⟨a.val, by omega⟩ → x u = z u
          · by_cases hc2 : ∀ k : Fin n, k ∉ rest → z ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩
            · exfalso; apply hz; funext u
              by_cases hua : u = ⟨a.val, by omega⟩
              · subst hua; dsimp only [z0]; rw [Function.update_self]; exact hc2 a hnd.1
              · dsimp only [z0]; rw [Function.update_of_ne hua]; exact (hc1 u hua).symm
            · rw [ite_false_of hc2, mul_zero]
          · rw [ite_false_of hc1, zero_mul]
        · simp
  ext x y
  simp only [zeroBlock, evalLocalCircuit, evalLocalCircuitFlat, pauliToLocalGateCircuit, Matrix.of_apply,
    List.map_map, Function.comp_def, evalLocalGate]
  have h1 := congrFun₂ (hprod (List.finRange n) (List.nodup_finRange n))
    (splitAddEquiv 0 n (0, x)) (splitAddEquiv 0 n (0, y))
  simp only [Matrix.of_apply, List.mem_finRange, not_true_eq_false, IsEmpty.forall_iff, implies_true,
    ↓reduceIte] at h1
  rw [h1, pauliHerm_mat, pauliMat_apply]
  have hsp : ∀ (v : QubitVec n) (i : Fin n), splitAddEquiv 0 n (0, v) ⟨i.val, by omega⟩ = v i :=
    fun v i => by simp [splitAddEquiv]
  simp_rw [hsp]
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [← hfin, List.prod_toFinset _ (List.nodup_finRange n)]

/-- Lift wire index `k : Fin (a_Q + n)` into `Fin (a_Q + (n + 1))` by inserting flag wire at index `a_Q`. -/
def liftFlagWireEmb (a_Q n : ℕ) : Fin (a_Q + n) ↪ Fin (a_Q + (n + 1)) where
  toFun k := if k.val < a_Q then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  inj' a b h := by
    dsimp only at h
    split_ifs at h with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Lift a single `LocalGate (a_Q + n)` to `LocalGate (a_Q + (n + 1))` avoiding flag wire `a_Q`. -/
def liftFlagLocalGate {a_Q n : ℕ} : LocalGate (a_Q + n) → LocalGate (a_Q + (n + 1))
  | .one i U hU approx happrox => .one (liftFlagWireEmb a_Q n i) U hU approx happrox
  | .two i j hne U hU approx happrox =>
      .two (liftFlagWireEmb a_Q n i) (liftFlagWireEmb a_Q n j)
        ((liftFlagWireEmb a_Q n).injective.ne hne) U hU approx happrox

/-- **Flag-Lifted Local-Gate Circuit (`liftFlagLocalGateCircuit`):**
    Given ANY `C : LocalGateCircuitDesc a_Q n S_Q` with `zeroBlock (evalLocalCircuit C) = O.mat`,
    produces an explicit `LocalGateCircuitDesc a_Q (n + 1) (S_Q + 1)` realizing
    `liftFlagHerm (negYFlagOp O)` (`(-Y) ⊗ O`) with ONLY `+1` gate (`-Y` on flag wire `a_Q`)
    and ZERO additional ancillas! -/
def liftFlagLocalGateCircuit {a_Q n S_Q : ℕ} (C : LocalGateCircuitDesc a_Q n S_Q) :
    LocalGateCircuitDesc a_Q (n + 1) (S_Q + 1) where
  gates :=
    (.one ⟨a_Q, by omega⟩ (mat1OfQubit (-pauli1Mat Pauli1.Y))
      (mat1OfQubit_mem_unitary negY1Mat_mem_unitary)
      (fun b => roundNearestMat b (mat1OfQubit (-pauli1Mat Pauli1.Y)))
      (fun b => decodeDyadicMat_roundNearest_err b _)) ::
    C.gates.map liftFlagLocalGate
  hlen := by simp [C.hlen]
  haS := Nat.le_succ_of_le C.haS

private lemma liftFlagWireEmb_apply (a_Q n : ℕ) (k : Fin (a_Q + n)) :
    liftFlagWireEmb a_Q n k = if k.val < a_Q then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩ := rfl

theorem liftFlagLocalGateCircuit_zeroBlock {a_Q n S_Q : ℕ}
    (C : LocalGateCircuitDesc a_Q n S_Q) (O : HermitianMat (QubitVec n) ℂ)
    (hO : zeroBlock (evalLocalCircuit C) = O.mat) :
    zeroBlock (evalLocalCircuit (liftFlagLocalGateCircuit C)) = (liftFlagHerm (negYFlagOp O)).mat := by
  have hgate_lift : ∀ (g : LocalGate (a_Q + n)),
      evalLocalGate (liftFlagLocalGate g) = liftSubsetMat (liftFlagWireEmb a_Q n) (evalLocalGate g) := fun g => by
    cases g with
    | one i U hU approx happrox =>
        simp only [liftFlagLocalGate, evalLocalGate]
        ext x y; simp only [liftSubsetMat]
        have hiff : (∀ j : Fin (a_Q + (n + 1)), j ≠ liftFlagWireEmb a_Q n i → x j = y j) ↔
            ((∀ j : Fin (a_Q + (n + 1)), j ∉ Set.range (liftFlagWireEmb a_Q n) → x j = y j) ∧
             (∀ k : Fin (a_Q + n), k ≠ i → x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k))) := by
          constructor
          · intro h
            refine ⟨fun j hj => h j (fun e => hj ⟨i, e.symm⟩),
              fun k hk => h _ ((liftFlagWireEmb a_Q n).injective.ne hk)⟩
          · rintro ⟨h1, h2⟩ j hj
            by_cases hmem : j ∈ Set.range (liftFlagWireEmb a_Q n)
            · obtain ⟨k, rfl⟩ := hmem
              exact h2 k (fun e => hj (congrArg _ e))
            · exact h1 j hmem
        have h1 : (∀ j : Fin (a_Q + (n + 1)), j ∉ Set.range (singleEmb (liftFlagWireEmb a_Q n i)) → x j = y j) ↔
            (∀ j : Fin (a_Q + (n + 1)), j ≠ liftFlagWireEmb a_Q n i → x j = y j) :=
          ⟨fun h j hj => h j (fun ⟨_, e⟩ => hj e.symm), fun h j hj => h j (fun e => hj ⟨0, e.symm⟩)⟩
        have h2 : (∀ k : Fin (a_Q + n), k ∉ Set.range (singleEmb i) →
            x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k)) ↔
            (∀ k : Fin (a_Q + n), k ≠ i → x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k)) :=
          ⟨fun h k hk => h k (fun ⟨_, e⟩ => hk e.symm), fun h k hk => h k (fun e => hk ⟨0, e.symm⟩)⟩
        by_cases hc : ∀ j : Fin (a_Q + (n + 1)), j ≠ liftFlagWireEmb a_Q n i → x j = y j
        · rcases hiff.mp hc with ⟨ha, hb⟩
          rw [ite_true_of (h1.mpr hc), ite_true_of ha, ite_true_of (h2.mpr hb)]
          rfl
        · rw [ite_false_of (fun h => hc (h1.mp h))]
          by_cases ha : ∀ j : Fin (a_Q + (n + 1)), j ∉ Set.range (liftFlagWireEmb a_Q n) → x j = y j
          · rw [ite_true_of ha, ite_false_of (fun hb => hc (hiff.mpr ⟨ha, h2.mp hb⟩))]
          · rw [ite_false_of ha]
    | two i j hne U hU approx happrox =>
        simp only [liftFlagLocalGate, evalLocalGate]
        ext x y; simp only [liftSubsetMat]
        have hiff : (∀ u : Fin (a_Q + (n + 1)), u ≠ liftFlagWireEmb a_Q n i → u ≠ liftFlagWireEmb a_Q n j → x u = y u) ↔
            ((∀ u : Fin (a_Q + (n + 1)), u ∉ Set.range (liftFlagWireEmb a_Q n) → x u = y u) ∧
             (∀ k : Fin (a_Q + n), k ≠ i → k ≠ j → x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k))) := by
          constructor
          · intro h
            refine ⟨fun u hu => h u (fun e => hu ⟨i, e.symm⟩) (fun e => hu ⟨j, e.symm⟩),
              fun k hki hkj => h _ ((liftFlagWireEmb a_Q n).injective.ne hki) ((liftFlagWireEmb a_Q n).injective.ne hkj)⟩
          · rintro ⟨h1, h2⟩ u hui huj
            by_cases hmem : u ∈ Set.range (liftFlagWireEmb a_Q n)
            · obtain ⟨k, rfl⟩ := hmem
              exact h2 k (fun e => hui (congrArg _ e)) (fun e => huj (congrArg _ e))
            · exact h1 u hmem
        have h1 : (∀ u, u ∉ Set.range (pairEmb (liftFlagWireEmb a_Q n i) (liftFlagWireEmb a_Q n j)
              ((liftFlagWireEmb a_Q n).injective.ne hne)) → x u = y u) ↔
            (∀ u, u ≠ liftFlagWireEmb a_Q n i → u ≠ liftFlagWireEmb a_Q n j → x u = y u) := by
          constructor
          · intro h u hui huj; exact h u (fun ⟨r, hr⟩ => by fin_cases r; exact hui hr.symm; exact huj hr.symm)
          · intro h u hu; exact h u (fun e => hu ⟨0, e.symm⟩) (fun e => hu ⟨1, e.symm⟩)
        have h2 : (∀ k, k ∉ Set.range (pairEmb i j hne) → x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k)) ↔
            (∀ k, k ≠ i → k ≠ j → x (liftFlagWireEmb a_Q n k) = y (liftFlagWireEmb a_Q n k)) := by
          constructor
          · intro h k hki hkj; exact h k (fun ⟨r, hr⟩ => by fin_cases r; exact hki hr.symm; exact hkj hr.symm)
          · intro h k hk; exact h k (fun e => hk ⟨0, e.symm⟩) (fun e => hk ⟨1, e.symm⟩)
        have hsub : (fun r : Fin 2 => x (pairEmb (liftFlagWireEmb a_Q n i) (liftFlagWireEmb a_Q n j)
              ((liftFlagWireEmb a_Q n).injective.ne hne) r)) =
            (fun r : Fin 2 => x (liftFlagWireEmb a_Q n (pairEmb i j hne r))) := funext fun r => by fin_cases r <;> rfl
        have hsubY : (fun r : Fin 2 => y (pairEmb (liftFlagWireEmb a_Q n i) (liftFlagWireEmb a_Q n j)
              ((liftFlagWireEmb a_Q n).injective.ne hne) r)) =
            (fun r : Fin 2 => y (liftFlagWireEmb a_Q n (pairEmb i j hne r))) := funext fun r => by fin_cases r <;> rfl
        by_cases hc : ∀ u, u ≠ liftFlagWireEmb a_Q n i → u ≠ liftFlagWireEmb a_Q n j → x u = y u
        · rcases hiff.mp hc with ⟨ha, hb⟩
          rw [ite_true_of (h1.mpr hc), ite_true_of ha, ite_true_of (h2.mpr hb), hsub, hsubY]
        · rw [ite_false_of (fun h => hc (h1.mp h))]
          by_cases ha : ∀ u, u ∉ Set.range (liftFlagWireEmb a_Q n) → x u = y u
          · rw [ite_true_of ha, ite_false_of (fun hb => hc (hiff.mpr ⟨ha, h2.mp hb⟩))]
          · rw [ite_false_of ha]
  have hprod_lift : (C.gates.map fun g => evalLocalGate (liftFlagLocalGate g)).prod =
      liftSubsetMat (liftFlagWireEmb a_Q n) (evalLocalCircuitFlat C) := by
    unfold evalLocalCircuitFlat
    induction C.gates with
    | nil => simp [liftSubsetMat_one]
    | cons g gs ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hgate_lift, ih, ← liftSubsetMat_mul]
  have hnot_mem : ∀ u : Fin (a_Q + (n + 1)), u ∉ Set.range (liftFlagWireEmb a_Q n) ↔ u = ⟨a_Q, by omega⟩ := by
    intro u; constructor
    · intro hu
      by_cases hlt : u.val < a_Q
      · exfalso; refine hu ⟨⟨u.val, by omega⟩, ?_⟩
        rw [liftFlagWireEmb_apply, ite_true_of hlt]
      · by_cases heq : u.val = a_Q
        · exact Fin.ext heq
        · exfalso; refine hu ⟨⟨u.val - 1, by omega⟩, ?_⟩
          rw [liftFlagWireEmb_apply, ite_false_of (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega)
    · rintro rfl ⟨k, hk⟩
      rw [liftFlagWireEmb_apply] at hk
      by_cases hlt : k.val < a_Q
      · rw [ite_true_of hlt] at hk; have := congrArg Fin.val hk; dsimp at this; omega
      · rw [ite_false_of hlt] at hk; have := congrArg Fin.val hk; dsimp at this; omega
  ext x y
  simp only [zeroBlock, evalLocalCircuit, evalLocalCircuitFlat, liftFlagLocalGateCircuit, Matrix.of_apply,
    List.map_cons, List.prod_cons, List.map_map, Function.comp_def]
  rw [hprod_lift, evalLocalGate, Matrix.mul_apply]
  set vx := splitAddEquiv a_Q (n + 1) (0, x)
  set vy := splitAddEquiv a_Q (n + 1) (0, y)
  let vz : QubitVec (a_Q + (n + 1)) := Function.update vx ⟨a_Q, by omega⟩ (vy ⟨a_Q, by omega⟩)
  rw [Finset.sum_eq_single vz]
  · have hflag_x : vx ⟨a_Q, by omega⟩ = x 0 := by simp [vx, splitAddEquiv]
    have hflag_y : vy ⟨a_Q, by omega⟩ = y 0 := by simp [vy, splitAddEquiv]
    have h1_ok : ∀ u : Fin (a_Q + (n + 1)), u ∉ Set.range (singleEmb (⟨a_Q, by omega⟩ : Fin (a_Q + (n + 1)))) →
        vx u = vz u := fun u hu => by
      have hne : u ≠ ⟨a_Q, by omega⟩ := fun e => hu ⟨0, e.symm⟩
      simp [vz, hne]
    have h2_ok : ∀ u : Fin (a_Q + (n + 1)), u ∉ Set.range (liftFlagWireEmb a_Q n) → vz u = vy u := fun u hu => by
      rw [(hnot_mem u).mp hu]; simp [vz]
    have hvz_emb : (fun k : Fin (a_Q + n) => vz (liftFlagWireEmb a_Q n k)) =
        splitAddEquiv a_Q n (0, fun i => x i.succ) := funext fun k => by
      have hne : liftFlagWireEmb a_Q n k ≠ ⟨a_Q, by omega⟩ :=
        fun e => (hnot_mem _).mpr e ⟨k, rfl⟩
      dsimp only [vz]
      rw [Function.update_of_ne hne, liftFlagWireEmb_apply]
      by_cases hk : k.val < a_Q
      · rw [ite_true_of hk]; simp [vx, splitAddEquiv, hk]
      · rw [ite_false_of hk]
        have hna : ¬ (k.val + 1 < a_Q) := by omega
        simp only [vx, splitAddEquiv, Equiv.coe_fn_mk, hk, hna, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    have hvy_emb : (fun k : Fin (a_Q + n) => vy (liftFlagWireEmb a_Q n k)) =
        splitAddEquiv a_Q n (0, fun i => y i.succ) := funext fun k => by
      rw [liftFlagWireEmb_apply]
      by_cases hk : k.val < a_Q
      · rw [ite_true_of hk]; simp [vy, splitAddEquiv, hk]
      · rw [ite_false_of hk]
        have hna : ¬ (k.val + 1 < a_Q) := by omega
        simp only [vy, splitAddEquiv, Equiv.coe_fn_mk, hk, hna, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    simp only [liftSubsetMat, mat1OfQubit]
    rw [ite_true_of h1_ok, ite_true_of h2_ok]
    have hsing0 : singleEmb (⟨a_Q, by omega⟩ : Fin (a_Q + (n + 1))) 0 = ⟨a_Q, by omega⟩ := rfl
    have hvz_aQ : vz ⟨a_Q, by omega⟩ = vy ⟨a_Q, by omega⟩ := by dsimp only [vz]; rw [Function.update_self]
    rw [hsing0, hvz_aQ, hflag_x, hflag_y, hvz_emb, hvy_emb]
    have hO_xy := congrFun₂ hO (fun i => x i.succ) (fun i => y i.succ)
    simp only [zeroBlock, evalLocalCircuit, Matrix.of_apply] at hO_xy
    rw [hO_xy]
    simp only [liftFlagHerm, negYFlagOp, qubitProdEquiv, Equiv.coe_fn_symm_mk]
    change -(pauli1Mat Pauli1.Y (x 0) (y 0)) * O.mat (fun i => x i.succ) (fun i => y i.succ) =
      flagNegY.mat (x 0) (y 0) * O.mat (fun i => x i.succ) (fun i => y i.succ)
    rw [flagNegY_mat]; simp [pauli1Mat]
  · intro z _ hz
    by_cases h1 : ∀ u, u ∉ Set.range (singleEmb (⟨a_Q, by omega⟩ : Fin (a_Q + (n + 1)))) → vx u = z u
    · by_cases h2 : ∀ u, u ∉ Set.range (liftFlagWireEmb a_Q n) → z u = vy u
      · exfalso; apply hz; funext u
        by_cases hua : u = ⟨a_Q, by omega⟩
        · subst hua; dsimp only [vz]; rw [Function.update_self]; exact h2 _ ((hnot_mem _).mpr rfl)
        · dsimp only [vz]; rw [Function.update_of_ne hua]; exact (h1 u (fun ⟨_, e⟩ => hua e.symm)).symm
      · simp only [liftSubsetMat]; rw [ite_false_of h2, mul_zero]
    · simp only [liftSubsetMat]; rw [ite_false_of h1, zero_mul]
  · simp

/-! ### 4C. Exact Dyadic Integer Output of Peeling & Zero-Paper-Oracle Stage 2 General Tomography -/

/-- **Exact Dyadic Integer Identity (`peelingMidAt_eq_div_pow`):**
    `peelingMidAt J traj i = (peelingMidInt J traj i : ℝ) / (2 : ℝ) ^ (2 * J)` and
    `|peelingMidInt J traj i| ≤ 2 ^ (2 * J)` for EVERY trajectory `traj`! -/
theorem peelingMidAt_eq_div_pow {M : ℕ} :
    ∀ (j : ℕ) (hist : Fin j → PeelingSigns M) (i : Fin M),
      peelingMidAt j hist i = (peelingMidInt j hist i : ℝ) / (2 : ℝ) ^ (2 * j) ∧
      |peelingMidInt j hist i| ≤ (2 : ℤ) ^ (2 * j)
  | 0, _, _ => ⟨by simp [peelingMidAt, peelingMidInt], by simp [peelingMidInt]⟩
  | j + 1, hist, i => by
      have ih := peelingMidAt_eq_div_pow j (fun t => hist t.castSucc) i
      refine ⟨?_, ?_⟩
      · simp only [peelingMidAt, peelingNextMid, peelingWidth, signsToReal, peelingMidInt, ih.1]
        have h2pow : (2 : ℝ) ^ (2 * (j + 1)) = 4 * (2 : ℝ) ^ (2 * j) := by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; norm_num; ring
        have h4pow : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        have hne : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
        by_cases hs : hist (Fin.last j) i = true
        · simp only [hs, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
            Int.cast_ofNat, h2pow, div_pow, h4pow]
          field_simp [hne]; ring
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add, Int.cast_add, Int.cast_mul,
            Int.cast_ofNat, Int.cast_pow, h2pow, div_pow, h4pow]
          field_simp [hne]; ring
      · have hsharp : ∀ (k : ℕ) (h : Fin k → PeelingSigns M),
            |peelingMidInt k h i| + (3 : ℤ) ^ k ≤ (2 : ℤ) ^ (2 * k) := fun k => by
          induction k with
          | zero => intro _; simp [peelingMidInt]
          | succ k ihk =>
              intro h
              have h1 := ihk (fun t => h t.castSucc)
              simp only [peelingMidInt]
              have h2k : (2 : ℤ) ^ (2 * (k + 1)) = 4 * (2 : ℤ) ^ (2 * k) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
              have h3k : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ']
              have htri : |4 * peelingMidInt k (fun t => h t.castSucc) i -
                  if h (Fin.last k) i then (3 : ℤ) ^ k else -((3 : ℤ) ^ k)| ≤
                  4 * |peelingMidInt k (fun t => h t.castSucc) i| + (3 : ℤ) ^ k := by
                have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ k := pow_nonneg (by norm_num) k
                by_cases hb : h (Fin.last k) i = true
                · simp only [hb, ↓reduceIte]
                  have hsub := abs_sub (4 * peelingMidInt k (fun t => h t.castSucc) i) ((3 : ℤ) ^ k)
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4), abs_of_nonneg h3nn] at hsub
                  exact hsub
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
                  have hadd := abs_add_le (4 * peelingMidInt k (fun t => h t.castSucc) i) ((3 : ℤ) ^ k)
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4), abs_of_nonneg h3nn] at hadd
                  exact hadd
              linarith
        have hs := hsharp (j + 1) hist
        have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ (j + 1) := pow_nonneg (by norm_num) _
        linarith

/-! ### 4D. Exact Zero-Oracle-Calls Proofs for Stage 2 General Tomography (`perCallOracles = 0`) -/

private lemma costedMap_transcriptOracleCalls_eq_zero {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (extraBits extraQ : ℕ) (P : CostedBatchProtocol d α B)
    (h0 : ∀ τ : P.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (CostedBatchProtocol.costedMap g extraBits extraQ P).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  induction P with
  | halt _ _ _ => rcases τ with ⟨⟩; rfl
  | step k hk m hm Λ g0 o b q next ih =>
      rcases τ with ⟨y, t⟩
      have ho0 : o = 0 := by
        obtain ⟨t0⟩ := costed_transcript_nonempty (next y)
        have h1 := h0 ⟨y, t0⟩
        change o + CostedBatchProtocol.transcriptOracleCalls t0 = 0 at h1; omega
      have hnext0 : ∀ t' : (next y).Transcript, CostedBatchProtocol.transcriptOracleCalls t' = 0 := fun t' => by
        have h1 := h0 ⟨y, t'⟩; change o + CostedBatchProtocol.transcriptOracleCalls t' = 0 at h1; omega
      change o + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [ho0, zero_add]
      exact ih y hnext0 t

private lemma costedBind_transcriptOracleCalls_eq_zero {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (hP : ∀ τ : P.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (hf : ∀ a (τ : (f a).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  rw [CostedBatchProtocol.costedBind_transcriptOracleCalls, hP, hf, add_zero]

private lemma costedSeq_transcriptOracleCalls_eq_zero {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B),
      (∀ i (τ : (Ps i).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0) →
      ∀ τ : (CostedBatchProtocol.costedSeq N Ps).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, _, ⟨⟩ => rfl
  | N + 1, Ps, h0, τ =>
      costedBind_transcriptOracleCalls_eq_zero _ _
        (costedSeq_transcriptOracleCalls_eq_zero N (fun i => Ps i.castSucc) (fun i => h0 i.castSucc))
        (fun _ => costedMap_transcriptOracleCalls_eq_zero _ 0 0 _ (h0 (Fin.last N))) τ

private lemma costedLiftBlock_transcriptOracleCalls_eq_zero {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk)
    (h0 : ∀ τ : P.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (costedLiftBlock K hB P).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  induction P with
  | halt out b q => exact h0 τ
  | step k hk m hm Λ g o b q next ih =>
      rcases τ with ⟨y, t⟩
      have ho0 : o = 0 := by
        obtain ⟨t0⟩ := costed_transcript_nonempty (next y)
        have h1 := h0 ⟨y, t0⟩
        change o + CostedBatchProtocol.transcriptOracleCalls t0 = 0 at h1; omega
      have hnext0 : ∀ t' : (next y).Transcript, CostedBatchProtocol.transcriptOracleCalls t' = 0 := fun t' => by
        have h1 := h0 ⟨y, t'⟩; change o + CostedBatchProtocol.transcriptOracleCalls t' = 0 at h1; omega
      change o + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [ho0, zero_add]
      exact ih y hnext0 t

private lemma costedIterStage_transcriptOracleCalls_eq_zero {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (init : S) : ∀ (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B),
      (∀ k s (τ : (stage k s).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0) →
      ∀ τ : (costedIterStage init L stage).Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, _, ⟨⟩ => rfl
  | L + 1, stage, h0, τ =>
      costedBind_transcriptOracleCalls_eq_zero _ _
        (costedIterStage_transcriptOracleCalls_eq_zero init L (fun k => stage k.castSucc) (fun k => h0 k.castSucc))
        (fun s => h0 (Fin.last L) s) τ

private lemma costedIterLevels_transcriptOracleCalls_eq_zero {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B),
      (∀ j hist (τ : (lvl j hist).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0) →
      ∀ τ : (costedIterLevels J lvl).Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, _, ⟨⟩ => rfl
  | J + 1, lvl, h0, τ =>
      costedBind_transcriptOracleCalls_eq_zero _ _
        (costedIterLevels_transcriptOracleCalls_eq_zero J (fun j => lvl j.castSucc) (fun j => h0 j.castSucc))
        (fun hist => costedMap_transcriptOracleCalls_eq_zero _ 0 0 _ (h0 (Fin.last J) hist)) τ

private lemma costedMedianAmp_transcriptOracleCalls_eq_zero {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    (h0 : ∀ τ : P_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedMap_transcriptOracleCalls_eq_zero _ postBitOps 0 _
    (costedSeq_transcriptOracleCalls_eq_zero (2 * k_med + 1) _ (fun _ => h0)) τ

private lemma forall_proto_ite {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {p : Prop} [Decidable p] {A C : CostedBatchProtocol d Out B}
    {P : CostedBatchProtocol d Out B → Prop}
    (hA : p → P A) (hC : ¬ p → P C) : P (if p then A else C) := by
  split_ifs with hp
  · exact hA hp
  · exact hC hp

private lemma compiledFeedbackPrefixCosted_oracleCalls_eq_zero {d : Type} [Fintype d] [DecidableEq d]
    {r g M B : ℕ} {γ : ℝ} (S : StateIndepFeedbackSpec d r g M B γ)
    (aborted : (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
      WUP.FeedbackInfo.DepPrefix S.StepOut t → Bool)
    (defaultShot : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1), S.ShotVal k.val)
    (compShot : (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) →
      (Fin k.val → Fin M → ℝ) → CostedBatchProtocol d (S.ShotVal k.val) 1)
    (h0 : ∀ k yp (τ : (compShot k yp).Transcript), CostedBatchProtocol.transcriptOracleCalls τ = 0) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (τ : (compiledFeedbackPrefixCosted S aborted defaultShot compShot t ht).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, ⟨⟩ => rfl
  | t + 1, ht, τ =>
      costedBind_transcriptOracleCalls_eq_zero _ _
        (compiledFeedbackPrefixCosted_oracleCalls_eq_zero S aborted defaultShot compShot h0 t (Nat.le_of_succ_le ht))
        (fun h =>
          forall_proto_ite
            (P := fun Q => ∀ τ' : Q.Transcript, CostedBatchProtocol.transcriptOracleCalls τ' = 0)
            (fun _ τ' => by cases τ'; rfl)
            (fun _ τ' =>
              costedMap_transcriptOracleCalls_eq_zero _ 0 0 _
                (fun τ'' => Nat.eq_zero_of_le_zero <|
                  (CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le (S.B_nat t) _ (C := 0)
                    (fun τ''' => (h0 ⟨t, ht⟩ _ τ''').le) τ'').trans (by simp)) τ')) τ

/-- **Exact Zero-Oracle-Calls Theorem for Fresh Stage (`compiledFreshStageCosted_oracleCalls_zero`):**
    When `perCallOracles = 0` (observable circuits compiled as known local Clifford+T gates),
    EVERY transcript of `compiledFreshStageCosted` makes **EXACTLY `0` oracle calls**! -/
theorem compiledFreshStageCosted_oracleCalls_zero {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (perCallGates auxQubits : ℕ)
    (τ : (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 0 auxQubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  generalize hPeq : compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates 0 auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold compiledFreshStageCosted at hPeq; rw [dite_eq_left_of_eq_true (eq_true hξ1)] at hPeq
    subst hPeq; rcases τ with ⟨⟩; rfl
  · unfold compiledFreshStageCosted at hPeq; rw [dite_eq_right_of_eq_false (eq_false hξ1)] at hPeq
    subst hPeq
    refine costedMap_transcriptOracleCalls_eq_zero _ _ 0 _
      (costedMap_transcriptOracleCalls_eq_zero _ _ 0 _
        (compiledFeedbackPrefixCosted_oracleCalls_eq_zero _ _ _ _ (fun j yp τ' => by
          rcases τ' with ⟨_, ⟨⟩⟩
          dsimp only [CostedBatchProtocol.transcriptOracleCalls]
          simp) _ _)) τ

/-- **Exact Zero-Oracle-Calls Theorem for Retained Stage (`sharpRetainedStageCosted_oracleCalls_zero`):**
    When `perCallOracles = 0`, EVERY transcript of `sharpRetainedStageCosted` makes **EXACTLY `0` oracle calls**! -/
theorem sharpRetainedStageCosted_oracleCalls_zero {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (perCallGates auxQubits : ℕ)
    (τ : (sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 0 auxQubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  generalize hPeq : sharpRetainedStageCosted hM X hX256 V hV z p_mid Δ k σ ξ_stage hξ
    perCallGates 0 auxQubits = P at τ ⊢
  by_cases hξ1 : 1 ≤ ξ_stage
  · unfold sharpRetainedStageCosted at hPeq; rw [dite_eq_left_of_eq_true (eq_true hξ1)] at hPeq
    subst hPeq; rcases τ with ⟨⟩; rfl
  · unfold sharpRetainedStageCosted at hPeq; rw [dite_eq_right_of_eq_false (eq_false hξ1)] at hPeq
    subst hPeq
    rcases τ with ⟨c, τ₂⟩
    change 0 + CostedBatchProtocol.transcriptOracleCalls τ₂ = 0
    rw [zero_add]
    dsimp only at τ₂ ⊢
    generalize WUP.WeakMeasurement.keepCrossing _ _ _ = opt at τ₂ ⊢
    cases opt with
    | none => rcases τ₂ with ⟨⟩; rfl
    | some j_star =>
        rcases τ₂ with ⟨_, ⟨⟩⟩
        change _ * (4 * 0) + 0 = 0
        simp

/-- Universal constants for zero-paper-oracle realized General Shadow Tomography. -/
def zeroOracleGenCopyConst : ℝ :=
  max (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ)
      ((44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * 4)

def zeroOracleGenWorkDegOf (fsk : FiniteSynthSpec) : ℕ := fsk.polyDeg + 20

def zeroOracleGenWorkConstOf (fsk : FiniteSynthSpec) : ℝ :=
  (2 : ℝ) ^ (150 : ℕ) * max 1 sharpRetainedStageWorkConst *
    max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
    max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg

def zeroOracleGenWorkDeg : ℕ := zeroOracleGenWorkDegOf unconditionalFiniteSynthSpec

def zeroOracleGenWorkConst : ℝ := zeroOracleGenWorkConstOf unconditionalFiniteSynthSpec

lemma zeroOracleGenCopyConst_ge_one : 1 ≤ zeroOracleGenCopyConst := by
  unfold zeroOracleGenCopyConst; exact le_trans (by norm_num) (le_max_left _ _)

lemma zeroOracleGenWorkConstOf_ge_one (fsk : FiniteSynthSpec) : 1 ≤ zeroOracleGenWorkConstOf fsk := by
  unfold zeroOracleGenWorkConstOf
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (150 : ℕ) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ max 1 sharpRetainedStageWorkConst := le_max_left _ _
  have h3 : (1 : ℝ) ≤ max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) := le_max_left _ _
  have h4 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have h5 : (1 : ℝ) ≤ (16800 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5

private lemma two_pow_mul_le {a b : ℕ} {c : ℝ} (hc : c ≤ (2 : ℝ) ^ a) :
    c * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (a + b) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeroOracleGenWorkConst_ge_one : 1 ≤ zeroOracleGenWorkConst :=
  zeroOracleGenWorkConstOf_ge_one unconditionalFiniteSynthSpec

private lemma zogen_paperLog_le_half_self {x : ℝ} (hx : 4 ≤ x) : paperLog x ≤ x / 2 := by
  unfold paperLog
  refine max_le (by linarith) ?_
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hlog
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have hmul : (x / 2 - 2) * (1 / 2 : ℝ) ≤ (x / 2 - 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hln2 (by linarith)
  linarith

private lemma zogen_paperLog_le_self {x : ℝ} (hx : 1 ≤ x) : paperLog x ≤ x := by
  unfold paperLog
  refine max_le hx ?_
  have h1 := logb_two_le_two_mul hx
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have hmul : (x - 1) * (1 / 2 : ℝ) ≤ (x - 1) * Real.log 2 := mul_le_mul_of_nonneg_left hln2 (by linarith)
  linarith

private lemma zogen_level_poly_bounds {n M S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (_hδ0 : 0 < δ)
    (j : Fin (peelingLevels (min ε (1 / 2)))) :
    let ε' := min ε (1 / 2)
    let J := peelingLevels ε'
    let l := J - 1 - j.val
    let K_j := peelingK M 1 j.val l
    let X_l := peelingX M l
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    let L_g : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))
    4 ≤ Z ∧
    (J : ℝ) ≤ 8 * Z ∧
    (peelingStages M 1 l : ℝ) ≤ 72 * Z ∧
    paperLog (X_l : ℝ) ≤ 36 * Z ∧
    paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (2 : ℝ) / stageTVBudget M 1 ε' j)) ≤ 100 * Z ∧
    (K_j : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 4 ∧
    L_g ≤ 8 * Z := by
  intro ε' J l K_j X_l Z L_g
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hinv1 : 1 / ε' ≤ 2 / ε := by rw [div_le_div_iff₀ hε'0 hε0]; linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hMeps'2 : 2 ≤ (M : ℝ) / ε' := by rw [le_div_iff₀ hε'0]; linarith [min_le_right ε (1 / 2)]
  have hPLδ1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hinvε1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hZ4 : 4 ≤ Z := by dsimp only [Z]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMZ : (M : ℝ) ≤ Z := by dsimp only [Z]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hSZ : (S : ℝ) ≤ Z := by dsimp only [Z]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1Z : ((n + 1 : ℕ) : ℝ) ≤ Z := by dsimp only [Z]; linarith
  have hepsZ : ε⁻¹ ≤ Z := by dsimp only [Z]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hPL_Meps' : paperLog ((M : ℝ) / ε') ≤ 2 * Z := by
    have hle : (M : ℝ) / ε' ≤ 2 * Z ^ 2 := by
      have h1 : (M : ℝ) / ε' ≤ (M : ℝ) * (2 / ε) := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
      have h2 : (M : ℝ) * (2 / ε) = 2 * ((M : ℝ) * ε⁻¹) := by ring
      have h3 : (M : ℝ) * ε⁻¹ ≤ Z * Z := mul_le_mul hMZ hepsZ (by positivity) (by linarith)
      linarith [show Z * Z = Z ^ 2 by ring]
    have hpl1 := WUP.Foundations.paperLog_mono (by positivity) hle
    have hZ2_ge1 : (1 : ℝ) ≤ Z ^ 2 := one_le_pow₀ (by linarith)
    have hpl2 := paperLog_mul_le_add (by norm_num : (1 : ℝ) ≤ 2) hZ2_ge1
    have hpl3 := paperLog_pow_le (by linarith : (1 : ℝ) ≤ Z) 2
    norm_num at hpl3
    have hplZ := zogen_paperLog_le_half_self hZ4
    rw [paperLog_two_eq_one] at hpl2
    linarith only [hpl1, hpl2, hpl3, hplZ, hZ4]
  have hJ_le : (J : ℝ) ≤ 8 * Z := (peelingLevels_le_four_paperLog hM hε'0 hε'1 hMeps'2).trans (by linarith)
  have hAexp : (peelingAExp M l : ℝ) ≤ 36 * Z :=
    (peelingAExp_le_18_paperLog_Meps hM hε'0 hε'1 hMeps'2 j).trans (by linarith)
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hSt_le : (peelingStages M 1 l : ℝ) ≤ 72 * Z := by
    have h1 := (peelingStages_bounds (k_q := 1) le_rfl (kq_le_peelingAExp h1_le_max l)).2.2.1
    rw [Nat.cast_one, div_one] at h1; linarith
  have hPLX : paperLog (X_l : ℝ) ≤ 36 * Z := by
    have hXeq : (X_l : ℝ) = (2 : ℝ) ^ peelingAExp M l := by unfold X_l peelingX; push_cast; rfl
    rw [hXeq]
    have hlog : Real.logb 2 ((2 : ℝ) ^ peelingAExp M l) = (peelingAExp M l : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    unfold paperLog; rw [hlog]
    exact max_le (by linarith) hAexp
  have hPLξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (2 : ℝ) / stageTVBudget M 1 ε' j)) ≤ 100 * Z := by
    have h1 := stageLogArg_le_paperLog_Meps hM hε'0 hε'1 hMeps'2 le_rfl h1_le_max j
    dsimp only at h1; rw [pow_one, Nat.cast_ofNat] at h1; linarith
  have hK_le : (K_j : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 4 := by
    have hf := (peeling_fresh_resource_bounds hM hε'0 hε'1 hMeps'2 le_rfl h1_le_max le_rfl).1 j
    rw [pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one] at hf
    have hPLM : paperLog (M : ℝ) ≤ Z := (zogen_paperLog_le_self hM1).trans hMZ
    have hinv2 : 1 / ε' ^ 2 ≤ 4 * Z ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
      have hZsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ε⁻¹) hepsZ 2
      rw [div_pow, one_pow, show (2 / ε) ^ 2 = 4 * (ε⁻¹) ^ 2 by ring] at hsq
      linarith
    have h1 : (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤ 4 * Z ^ 4 := by
      rw [div_eq_mul_inv, ← one_div]
      have hpm : (paperLog (M : ℝ)) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by have := paperLog_ge_one (M : ℝ); linarith) hPLM 2
      calc (paperLog (M : ℝ)) ^ 2 * (1 / ε' ^ 2) ≤ Z ^ 2 * (4 * Z ^ 2) :=
            mul_le_mul hpm hinv2 (by positivity) (by positivity)
        _ = 4 * Z ^ 4 := by ring
    have hc : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * 4 ≤ (2 : ℝ) ^ (36 : ℕ) := by norm_num
    calc (K_j : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((paperLog (M : ℝ)) ^ 2 / ε' ^ 2) := by
            linarith [hf, show (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
              (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((paperLog (M : ℝ)) ^ 2 / ε' ^ 2) by ring]
      _ ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (4 * Z ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * 4) * Z ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 4 := mul_le_mul_of_nonneg_right hc (by positivity)
  have hLg_le : L_g ≤ 8 * Z := by
    have hprod : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε') ≤ 2 * Z ^ 4 := by
      refine max_le (by have hZ4_ge1 : (1 : ℝ) ≤ Z ^ 4 := one_le_pow₀ (by linarith); linarith) ?_
      rw [div_eq_mul_inv, ← one_div]
      have h1 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) ≤ Z ^ 3 := by
        have ha : (M : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ Z * Z := mul_le_mul hMZ hn1Z (by positivity) (by linarith)
        have hb := mul_le_mul ha hSZ (by positivity) (by positivity)
        linarith [show Z * Z * Z = Z ^ 3 by ring]
      have h2 : 1 / ε' ≤ 2 * Z := hinv1.trans (by rw [div_eq_mul_inv]; linarith)
      calc (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (1 / ε') ≤ Z ^ 3 * (2 * Z) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * Z ^ 4 := by ring
    have hpl1 := WUP.Foundations.paperLog_mono (by positivity) hprod
    have hZ4_ge1 : (1 : ℝ) ≤ Z ^ 4 := one_le_pow₀ (by linarith)
    have hpl2 := paperLog_mul_le_add (by norm_num : (1 : ℝ) ≤ 2) hZ4_ge1
    have hpl3 := paperLog_pow_le (by linarith : (1 : ℝ) ≤ Z) 4
    norm_num at hpl3
    have hplZ := zogen_paperLog_le_self (by linarith : 1 ≤ Z)
    rw [paperLog_two_eq_one] at hpl2
    linarith
  exact ⟨hZ4, hJ_le, hSt_le, hPLX, hPLξ, hK_le, hLg_le⟩

private lemma zogen_shared_bounds {n M S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε ∧ 2 ≤ (M : ℝ) / ε' ∧
    1 / ε' ^ 2 ≤ 4 / ε ^ 2 ∧
    paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) ∧
    4 ≤ Z ∧ (M : ℝ) ≤ Z ∧ (S : ℝ) ≤ Z ∧ (n : ℝ) ≤ Z ∧
    ((2 * k_med + 1 : ℕ) : ℝ) ≤ 22 * Z ∧
    (J : ℝ) ≤ 8 * Z ∧
    (medianPostBitOps M J (2 * k_med + 1) : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Z ^ 4 := by
  intro ε' J k_med Z
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hMeps'2 : 2 ≤ (M : ℝ) / ε' := by rw [le_div_iff₀ hε'0]; linarith [min_le_right ε (1 / 2)]
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hinv1 : 1 / ε' ≤ 2 / ε := by rw [div_le_div_iff₀ hε'0 hε0]; linarith
  have hinv2 : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
    linarith [hsq, show (1 / ε') ^ 2 = 1 / ε' ^ 2 by ring, show (2 / ε) ^ 2 = 4 / ε ^ 2 by ring]
  have hPL' : paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hMeps : (M : ℝ) / ε' ≤ 2 * ((M : ℝ) / ε) := by
      rw [show 2 * ((M : ℝ) / ε) = (M : ℝ) * (2 / ε) by ring, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hlog : Real.logb 2 ((M : ℝ) / ε') ≤ Real.logb 2 ((M : ℝ) / ε) + 1 := by
      calc Real.logb 2 ((M : ℝ) / ε')
          ≤ Real.logb 2 (2 * ((M : ℝ) / ε)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps
        _ = Real.logb 2 2 + Real.logb 2 ((M : ℝ) / ε) := Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 ((M : ℝ) / ε) + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog at hPL1 ⊢
    exact max_le (by linarith only [hPL1]) (by linarith only [hlog, hPL1, le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  have hb_div : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
    have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
      have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
          (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
        unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
      rw [h0]; positivity
    exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) hdummy).2
  have hb_le : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
    hb_div.trans (div_le_self (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity) (paperLog_ge_one _))
  have hZ4 : 4 ≤ Z := by
    dsimp only [Z]; push_cast
    have := paperLog_ge_one (1 / δ); have := (one_le_inv₀ hε0).mpr hε1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMZ : (M : ℝ) ≤ Z := by
    dsimp only [Z]; push_cast
    have := paperLog_ge_one (1 / δ); have := (one_le_inv₀ hε0).mpr hε1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hSZ : (S : ℝ) ≤ Z := by
    dsimp only [Z]; push_cast
    have := paperLog_ge_one (1 / δ); have := (one_le_inv₀ hε0).mpr hε1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnZ : (n : ℝ) ≤ Z := by
    dsimp only [Z]; push_cast
    have := paperLog_ge_one (1 / δ); have := (one_le_inv₀ hε0).mpr hε1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hPLMd_le : paperLog ((M : ℝ) / δ) ≤ 2 * Z := by
    have h1 : (M : ℝ) / δ = (M : ℝ) * (1 / δ) := by ring
    rw [h1]
    have hmul := paperLog_mul_le_add hM1 ((one_le_div hδ0).mpr hδ1)
    have hpm := (zogen_paperLog_le_self hM1).trans hMZ
    have hpd : paperLog (1 / δ) ≤ Z := by
      dsimp only [Z]; push_cast; have := (one_le_inv₀ hε0).mpr hε1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hb_Z : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 22 * Z := hb_le.trans (by linarith)
  have hJ_Z : (J : ℝ) ≤ 8 * Z := by
    have h1 := peelingLevels_le_four_paperLog hM hε'0 hε'1 hMeps'2
    have hepsZ : ε⁻¹ ≤ Z := by dsimp only [Z]; push_cast; have := paperLog_ge_one (1 / δ); linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (M : ℝ) / ε' ≤ 2 * Z ^ 2 := by
      have ha : (M : ℝ) / ε' ≤ (M : ℝ) * (2 / ε) := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
      have hb : (M : ℝ) * ε⁻¹ ≤ Z ^ 2 := by
        have := mul_le_mul hMZ hepsZ (by positivity) (by linarith)
        linarith only [this, show Z * Z = Z ^ 2 by ring]
      linarith [show (M : ℝ) * (2 / ε) = 2 * ((M : ℝ) * ε⁻¹) by ring]
    have hpl1 := WUP.Foundations.paperLog_mono (by positivity) hle
    have hZ2_ge1 : (1 : ℝ) ≤ Z ^ 2 := one_le_pow₀ (by linarith)
    have hpl2 := paperLog_mul_le_add (by norm_num : (1 : ℝ) ≤ 2) hZ2_ge1
    have hpl3 := paperLog_pow_le (by linarith : (1 : ℝ) ≤ Z) 2
    norm_num at hpl3
    have hplZ := zogen_paperLog_le_half_self hZ4
    rw [paperLog_two_eq_one] at hpl2
    linarith only [h1, hpl1, hpl2, hpl3, hplZ, hZ4]
  have hpost_Z : (medianPostBitOps M J (2 * k_med + 1) : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Z ^ 4 := by
    have h1 := medianPostBitOps_le M J (2 * k_med + 1)
    have h2 : ((2 * k_med + 1 : ℕ) : ℝ) + 2 ≤ 24 * Z := by linarith
    have h3 : (J : ℝ) + 1 ≤ 9 * Z := by linarith
    calc (medianPostBitOps M J (2 * k_med + 1) : ℝ)
        ≤ Z * (22 * Z) * (24 * Z) * (9 * Z) := by
          refine h1.trans ?_; gcongr
      _ = 4752 * Z ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ (15 : ℕ) * Z ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hε'0, hε'1, hε'le, hMeps'2, hinv2, hPL', hb_div, hZ4, hMZ, hSZ, hnZ, hb_Z, hJ_Z, hpost_Z⟩

private lemma zogen_ring_ret (a b c d p z : ℝ) :
    (72 * z) * (a * z * (36 * z) ^ 3 * (100 * z) ^ 2 * (p * b * c * d)) =
    ((72 * 36 ^ 3 * 100 ^ 2 : ℝ) * p) * a * b * c * (z ^ 7 * d) := by ring

private lemma zogen_ring_fresh (a b c d p z : ℝ) :
    (72 * z) * (a * (2 : ℝ) ^ 3 * z * (36 * z) ^ 5 * (100 * z) ^ 2 * (p * b * c * d)) =
    ((72 * 8 * 100 ^ 2 * 36 ^ 5 : ℝ) * p) * a * b * c * (z ^ 9 * d) := by ring

private lemma zogen_ring_mul5 (k p a b c d z : ℝ) :
    (k * z) * (p * a * b * c * d) = (k * p) * a * b * c * (z * d) := by ring

private lemma zogen_ring_mul6_m (k p a b c d z : ℝ) :
    (k * z) * (p * a * b * c * d) = (k * p) * a * 1 * b * c * (z * d) := by ring

private lemma zogen_ring_mul6_l (k p a b c d z : ℝ) :
    (k * z) * (p * a * b * c * d) = (k * p) * 1 * a * b * c * (z * d) := by ring

private lemma zogen_level_gate_poly_bound (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε Z : ℝ}
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (j : Fin (peelingLevels (min ε (1 / 2))))
    (Sj : RealizedLevelSampler (ε := min ε (1 / 2)) fsk C O 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val))
    (hZ4 : 4 ≤ Z) (hMZ : (M : ℝ) ≤ Z) (hSZ : (S : ℝ) ≤ Z) (hnZ : (n : ℝ) ≤ Z)
    (hPLX : paperLog (peelingX M (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ) ≤ 36 * Z)
    (hK_le : (peelingK M 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 4)
    (hLg_le : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / min ε (1 / 2))) ≤ 8 * Z) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let g_j : ℕ := Sj.w_idx.length + 12 * Sj.q_M
    (g_j : ℝ) + ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
        (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
  intro ε' J g_j
  have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have h16800 : (1 : ℝ) ≤ (16800 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
  have hC16 : (1 : ℝ) ≤ max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg := one_le_mul_of_one_le_of_one_le hC1 h16800
  have hg_poly : (g_j : ℝ) ≤
      (2 : ℝ) ^ (90 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
    have hg := Sj.hgate_actual
    have hsqrtK_le : Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) * Z ^ 2 := by
      calc Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ)
          ≤ Real.sqrt ((2 : ℝ) ^ (36 : ℕ) * Z ^ 4) := Real.sqrt_le_sqrt hK_le
        _ = Real.sqrt (((2 : ℝ) ^ (18 : ℕ) * Z ^ 2) ^ 2) := by congr 1; ring
        _ = (2 : ℝ) ^ (18 : ℕ) * Z ^ 2 := Real.sqrt_sq (by positivity)
    have hKnMS : (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (n : ℝ) +
        Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (M : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) * Z ^ 5 := by
      have ha : (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 5 := by
        calc _ ≤ ((2 : ℝ) ^ (36 : ℕ) * Z ^ 4) * Z := mul_le_mul hK_le hnZ (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (36 : ℕ) * Z ^ 5 := by ring
      have hb : Real.sqrt (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (M : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) * Z ^ 4 := by
        calc _ ≤ ((2 : ℝ) ^ (18 : ℕ) * Z ^ 2) * Z * Z := by gcongr
          _ = (2 : ℝ) ^ (18 : ℕ) * Z ^ 4 := by ring
      have hZ45 : Z ^ 4 ≤ Z ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
      have hZ5nn : (0 : ℝ) ≤ Z ^ 5 := by positivity
      linarith only [ha, hb, hZ45, hZ5nn]
    have hLpow : (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (fsk.polyDeg + 3) ≤
        (8 * Z) ^ (fsk.polyDeg + 3) :=
      pow_le_pow_left₀ (by have := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')); linarith) hLg_le _
    have h8pow : (8 * Z) ^ (fsk.polyDeg + 3) = (8 : ℝ) ^ fsk.polyDeg * 512 * Z ^ (fsk.polyDeg + 3) := by
      rw [mul_pow, pow_add]; norm_num
    have h1520_8 : (1520 : ℝ) ^ fsk.polyDeg * (8 : ℝ) ^ fsk.polyDeg ≤ (16800 : ℝ) ^ fsk.polyDeg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hZ89 : Z ^ (fsk.polyDeg + 8) ≤ Z ^ (fsk.polyDeg + 9) := pow_le_pow_right₀ (by linarith) (by omega)
    have hPLnn : 0 ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) := by
      have := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')); linarith
    have hw_idx_le : (Sj.w_idx.length : ℝ) ≤
        (2 : ℝ) ^ (88 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
      calc (Sj.w_idx.length : ℝ)
          ≤ (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
              ((2 : ℝ) ^ (37 : ℕ) * Z ^ 5) * ((8 : ℝ) ^ fsk.polyDeg * 512 * Z ^ (fsk.polyDeg + 3)) := by
            refine hg.trans ?_; rw [← h8pow]; gcongr
        _ = ((2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (37 : ℕ) * 512) * max 1 fsk.constC *
              ((1520 : ℝ) ^ fsk.polyDeg * (8 : ℝ) ^ fsk.polyDeg) * (Z ^ 5 * Z ^ (fsk.polyDeg + 3)) := by ring
        _ ≤ (2 : ℝ) ^ (88 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
            have hcoef : (2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (37 : ℕ) * 512 ≤ (2 : ℝ) ^ (88 : ℕ) := by
              rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← pow_add, ← pow_add]
            have hZeq : Z ^ 5 * Z ^ (fsk.polyDeg + 3) = Z ^ (fsk.polyDeg + 8) := by
              rw [← pow_add]; congr 1; omega
            rw [hZeq]; gcongr
    have hqM_le : (12 * (Sj.q_M : ℝ)) ≤
        (2 : ℝ) ^ (88 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
      have hclog : Sj.q_M ≤ M := by
        rw [Sj.hqM_eq]; exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
      have h12M : 12 * (Sj.q_M : ℝ) ≤ 12 * Z := by
        have hcast : (Sj.q_M : ℝ) ≤ (M : ℝ) := by exact_mod_cast hclog
        linarith only [hcast, hMZ]
      have hZpow : Z ≤ Z ^ (fsk.polyDeg + 9) := by
        calc Z = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ (fsk.polyDeg + 9) := pow_le_pow_right₀ (by linarith) (by omega)
      have h288 : (12 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg := by
        have h2 : (12 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) :=
          (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have hmul : (2 : ℝ) ^ (88 : ℕ) * 1 ≤ (2 : ℝ) ^ (88 : ℕ) * (max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg) :=
          mul_le_mul_of_nonneg_left hC16 (by positivity)
        rw [mul_one, ← mul_assoc] at hmul
        exact h2.trans hmul
      calc 12 * (Sj.q_M : ℝ) ≤ 12 * Z := h12M
        _ ≤ ((2 : ℝ) ^ (88 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg) * Z ^ (fsk.polyDeg + 9) :=
            mul_le_mul h288 hZpow (by linarith) (by positivity)
    have hg_eq : (g_j : ℝ) = (Sj.w_idx.length : ℝ) + 12 * (Sj.q_M : ℝ) := by
      dsimp only [g_j]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hg_eq]
    have h90 : (2 : ℝ) ^ (90 : ℕ) = 4 * (2 : ℝ) ^ (88 : ℕ) := by
      rw [show (90 : ℕ) = 2 + 88 by omega, pow_add, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    rw [h90, mul_assoc, mul_assoc, mul_assoc]
    have hnn : 0 ≤ (2 : ℝ) ^ (88 : ℕ) * (max 1 fsk.constC * ((16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9))) := by
      positivity
    rw [mul_assoc, mul_assoc] at hw_idx_le hqM_le
    linarith only [hw_idx_le, hqM_le, hnn]
  have hnK1 : (n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1 ≤ (2 : ℝ) ^ (37 : ℕ) * Z ^ 5 := by
    have ha : (n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * Z ^ 5 := by
      calc _ ≤ Z * ((2 : ℝ) ^ (36 : ℕ) * Z ^ 4) := mul_le_mul hnZ hK_le (Nat.cast_nonneg _) (by linarith)
        _ = (2 : ℝ) ^ (36 : ℕ) * Z ^ 5 := by ring
    have h1Z5 : (1 : ℝ) ≤ Z ^ 5 := one_le_pow₀ (by linarith)
    linarith only [ha, h1Z5]
  have hX2 : (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 ≤ 1296 * Z ^ 2 := by
    have hsq := pow_le_pow_left₀ (by have := paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ); linarith) hPLX 2
    linarith only [hsq, show (36 * Z) ^ 2 = 1296 * Z ^ 2 by ring]
  have hmid : ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
      (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (48 : ℕ) * Z ^ 7 := by
    calc _ ≤ ((2 : ℝ) ^ (37 : ℕ) * Z ^ 5) * (1296 * Z ^ 2) := mul_le_mul hnK1 hX2 (by positivity) (by positivity)
      _ = (1296 * (2 : ℝ) ^ (37 : ℕ)) * Z ^ 7 := by ring
      _ ≤ (2 : ℝ) ^ (48 : ℕ) * Z ^ 7 :=
          mul_le_mul_of_nonneg_right (two_pow_mul_le (a := 11) (b := 37) (by norm_num)) (by positivity)
  have hZ79 : Z ^ 7 ≤ Z ^ (fsk.polyDeg + 9) := pow_le_pow_right₀ (by linarith) (by omega)
  have hZ19 : Z ≤ Z ^ (fsk.polyDeg + 9) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (fsk.polyDeg + 9) := pow_le_pow_right₀ (by linarith) (by omega)
  have h19 : (1 : ℝ) ≤ Z ^ (fsk.polyDeg + 9) := one_le_pow₀ (by linarith)
  have hrest : ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
      (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (90 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
    have ha : ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
        (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
        ((2 : ℝ) ^ (48 : ℕ) + 2) * Z ^ (fsk.polyDeg + 9) := by
      linarith only [hmid, hZ79, hMZ, hZ19, h19]
    have hb : (2 : ℝ) ^ (48 : ℕ) + 2 ≤ (2 : ℝ) ^ (90 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg := by
      have h2a : (2 : ℝ) ^ (48 : ℕ) ≤ (2 : ℝ) ^ (89 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) :=
        (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : (2 : ℝ) ^ (48 : ℕ) + 2 ≤ (2 : ℝ) ^ (90 : ℕ) := by
        rw [show (90 : ℕ) = 1 + 89 by omega, pow_add, pow_one]; linarith only [h2a, h2b]
      have hmul : (2 : ℝ) ^ (90 : ℕ) * 1 ≤ (2 : ℝ) ^ (90 : ℕ) * (max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg) :=
        mul_le_mul_of_nonneg_left hC16 (by positivity)
      rw [mul_one, ← mul_assoc] at hmul
      exact h2.trans hmul
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h91 : (2 : ℝ) ^ (91 : ℕ) = 2 * (2 : ℝ) ^ (90 : ℕ) := by
    rw [show (91 : ℕ) = 1 + 90 by omega, pow_add, pow_one]
  rw [h91, mul_assoc, mul_assoc, mul_assoc]
  rw [mul_assoc, mul_assoc] at hg_poly hrest
  linarith only [hg_poly, hrest]

private noncomputable def zogenRetB (M : ℕ) (ε' : ℝ) : ℕ :=
  Finset.univ.sup (fun j : Fin (peelingLevels ε') =>
    (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ) /
        (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (peelingLevels ε' - 1 - j.val))

private lemma zogenRetB_ge (M : ℕ) (ε' : ℝ) (j : Fin (peelingLevels ε')) :
    (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ) /
        (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (peelingLevels ε' - 1 - j.val) ≤ zogenRetB M ε' :=
  Finset.le_sup (f := fun j : Fin (peelingLevels ε') =>
    (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (peelingX M (peelingLevels ε' - 1 - j.val) : ℝ) : ℝ) /
        (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (peelingLevels ε' - 1 - j.val)) (Finset.mem_univ j)

private noncomputable def zogenRetStageProto (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (j : Fin (peelingLevels ε')) (hist : Fin j.val → PeelingSigns M)
    (k : Fin (peelingStages M 1 (peelingLevels ε' - 1 - j.val))) (σ : PeelingSigns M) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) (zogenRetB M ε') :=
  costedLiftBlock (peelingK M 1 j.val (peelingLevels ε' - 1 - j.val)) (zogenRetB_ge M ε' j)
    (sharpRetainedStageCosted hM (peelingX M (peelingLevels ε' - 1 - j.val))
      (peelingX_ge_bounds M (peelingLevels ε' - 1 - j.val)).2.1
      (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
      (peelingDelta M 1 j.val (peelingLevels ε' - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc)

private noncomputable def zogenRetLvlProto (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (j : Fin (peelingLevels ε')) (hist : Fin j.val → PeelingSigns M) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) (zogenRetB M ε') :=
  costedIterStage (fun _ => true) (peelingStages M 1 (peelingLevels ε' - 1 - j.val))
    (zogenRetStageProto fsk hM h1_le_max C O S_lvl j hist)

private noncomputable def zogenRetProtoOne (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val)) :
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε') → PeelingSigns M) (zogenRetB M ε') :=
  costedIterLevels (peelingLevels ε') (zogenRetLvlProto fsk hM h1_le_max C O S_lvl)

private lemma zogen_ret_oracleCalls_zero (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (τ : (zogenRetProtoOne fsk hM h1_le_max C O S_lvl).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedIterLevels_transcriptOracleCalls_eq_zero _ _ (fun j _ =>
    costedIterStage_transcriptOracleCalls_eq_zero _ _ _ (fun _ _ =>
      costedLiftBlock_transcriptOracleCalls_eq_zero _ (zogenRetB_ge M ε' j) _
        (sharpRetainedStageCosted_oracleCalls_zero hM _ _ _ _ _ _ _ _ _ _ _ _ _))) τ

private lemma zogen_ret_work_le (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ Z : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels (min ε (1 / 2)))) →
      RealizedLevelSampler (ε := min ε (1 / 2)) fsk C O 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val))
    (hZ_eq : Z = ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ))
    (hZ4 : 4 ≤ Z) (hMZ : (M : ℝ) ≤ Z)
    (hb_Z : ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤ 22 * Z)
    (hJ_Z : (peelingLevels (min ε (1 / 2)) : ℝ) ≤ 8 * Z)
    (hpost_Z : (medianPostBitOps M (peelingLevels (min ε (1 / 2)))
      (2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1) : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Z ^ 4)
    (h1le_g : ∀ j : Fin (peelingLevels (min ε (1 / 2))),
      (((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
        ((n : ℝ) * (peelingK M 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ) + 1) *
          (paperLog (peelingX M (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9)) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let P_r_one := zogenRetProtoOne fsk hM h1_le_max C O S_lvl
    ∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk := by
  intro ε' J k_med P_r_one τ
  have hW_one : ∀ τ' : P_r_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ' : ℝ) ≤
        (2 : ℝ) ^ (132 : ℕ) * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
          (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 17) := fun τ' => by
    let W_lvl : ℝ := (2 : ℝ) ^ (129 : ℕ) * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
      (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 16)
    have hsum : (CostedBatchProtocol.transcriptWork τ' : ℝ) ≤ ∑ _j : Fin J, W_lvl := by
      refine costedIterLevels_work_real_le J _ (fun _ => W_lvl) (fun _ => by positivity) (fun j hist τ_lvl => ?_) τ'
      obtain ⟨_, _, hSt_le, hPLX, hPLξ, _, _⟩ := zogen_level_poly_bounds (n := n) hM hS hε0 hε1 hδ0 j
      rw [← hZ_eq] at hSt_le hPLX hPLξ
      have hPLξ' : paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j)) ≤ 100 * Z := by
        refine (WUP.Foundations.paperLog_mono (by positivity) (max_le (le_max_left _ _) ?_)).trans hPLξ
        have hpos : 0 ≤ (M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j := by
          have := stageTVBudget_pos hM le_rfl h1_le_max (ε := ε') j; positivity
        exact (le_mul_of_one_le_right hpos (by norm_num : (1 : ℝ) ≤ 2)).trans (by rw [div_mul_eq_mul_div]; exact le_max_right _ _)
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
        (zogenRetStageProto fsk hM h1_le_max C O S_lvl j hist)
        (fun _ => sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j))) ^ 2 *
          ((((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
            ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1))
        (fun k σ τ_st => by
          have hw := costedLiftBlock_work_real_le _ (zogenRetB_ge M ε' j) _
            (sharpRetainedStageCosted_work_le hM (peelingX M (J - 1 - j.val)) (peelingX_ge_bounds M _).2.1
              (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
              (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) τ_st
          exact hw.trans_eq (by push_cast; ring)) τ_lvl
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hst
      refine hst.trans ?_
      have hSr : sharpRetainedStageWorkConst ≤ max 1 sharpRetainedStageWorkConst := le_max_right _ _
      have hplX_nn : 0 ≤ paperLog (peelingX M (J - 1 - j.val) : ℝ) := by
        linarith [paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)]
      have hplξ_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j)) := by
        linarith [paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j))]
      have hX3 : (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 ≤ (36 * Z) ^ 3 :=
        pow_le_pow_left₀ hplX_nn hPLX 3
      have hξ2 : (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j))) ^ 2 ≤ (100 * Z) ^ 2 :=
        pow_le_pow_left₀ hplξ_nn hPLξ' 2
      have hSr0 : 0 ≤ sharpRetainedStageWorkConst := le_trans zero_le_one sharpRetainedStageWorkConst_ge_one
      set p91 : ℝ := (2 : ℝ) ^ (91 : ℕ)
      calc _ ≤ (72 * Z) * (max 1 sharpRetainedStageWorkConst * Z * (36 * Z) ^ 3 * (100 * Z) ^ 2 *
            (p91 * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9))) := by
            have h1 := h1le_g j
            have hprod : sharpRetainedStageWorkConst * (M : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 *
                (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j))) ^ 2 *
                ((((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
                  ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
                  (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1) ≤
                max 1 sharpRetainedStageWorkConst * Z * (36 * Z) ^ 3 * (100 * Z) ^ 2 *
                  (p91 * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9)) := by
              gcongr
            exact mul_le_mul hSt_le hprod (by positivity) (by positivity)
        _ = ((72 * 36 ^ 3 * 100 ^ 2 : ℝ) * p91) * max 1 sharpRetainedStageWorkConst *
              max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * (Z ^ 7 * Z ^ (fsk.polyDeg + 9)) :=
            zogen_ring_ret _ _ _ _ _ _
        _ ≤ W_lvl := by
            dsimp only [W_lvl, p91]
            have hc : (72 * 36 ^ 3 * 100 ^ 2 : ℝ) * (2 : ℝ) ^ (91 : ℕ) ≤ (2 : ℝ) ^ (129 : ℕ) :=
              two_pow_mul_le (a := 38) (b := 91) (by norm_num)
            have hZeq : Z ^ 7 * Z ^ (fsk.polyDeg + 9) = Z ^ (fsk.polyDeg + 16) := by rw [← pow_add]; congr 1; omega
            rw [hZeq]; gcongr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    set p129 : ℝ := (2 : ℝ) ^ (129 : ℕ)
    calc (J : ℝ) * W_lvl ≤ (8 * Z) * W_lvl := mul_le_mul_of_nonneg_right hJ_Z (by positivity)
      _ = (8 * p129) * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
            (16800 : ℝ) ^ fsk.polyDeg * (Z * Z ^ (fsk.polyDeg + 16)) :=
          zogen_ring_mul5 8 p129 _ _ _ _ _
      _ = (2 : ℝ) ^ (132 : ℕ) * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
            (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 17) := by
          have h1 : (8 : ℝ) * p129 = (2 : ℝ) ^ (132 : ℕ) := by
            dsimp only [p129]; rw [show (132 : ℕ) = 3 + 129 by omega, pow_add]; norm_num
          have h2 : Z * Z ^ (fsk.polyDeg + 16) = Z ^ (fsk.polyDeg + 17) := by
            rw [← pow_succ', show fsk.polyDeg + 16 + 1 = fsk.polyDeg + 17 by omega]
          rw [h1, h2]
  have hw := costedMedianAmp_work_real_le k_med P_r_one (medianPostBitOps M J (2 * k_med + 1)) hW_one τ
  have hF1 : (1 : ℝ) ≤ max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) := le_max_left _ _
  have hSr1 : (1 : ℝ) ≤ max 1 sharpRetainedStageWorkConst := le_max_left _ _
  have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have h16800 : (1 : ℝ) ≤ (16800 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
  have hZ18 : Z ^ (fsk.polyDeg + 18) ≤ Z ^ zeroOracleGenWorkDegOf fsk :=
    pow_le_pow_right₀ (by linarith) (by unfold zeroOracleGenWorkDegOf; omega)
  have hZ4p : Z ^ 4 ≤ Z ^ zeroOracleGenWorkDegOf fsk :=
    pow_le_pow_right₀ (by linarith) (by unfold zeroOracleGenWorkDegOf; omega)
  have ht1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (132 : ℕ) * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
      (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 17)) ≤
      (2 : ℝ) ^ (138 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
    set p132 : ℝ := (2 : ℝ) ^ (132 : ℕ)
    calc _ ≤ (22 * Z) * (p132 * max 1 sharpRetainedStageWorkConst * max 1 fsk.constC *
          (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 17)) :=
          mul_le_mul_of_nonneg_right hb_Z (by positivity)
      _ = (22 * p132) * max 1 sharpRetainedStageWorkConst * 1 * max 1 fsk.constC *
          (16800 : ℝ) ^ fsk.polyDeg * (Z * Z ^ (fsk.polyDeg + 17)) :=
          zogen_ring_mul6_m 22 p132 _ _ _ _ _
      _ ≤ (2 : ℝ) ^ (138 : ℕ) * max 1 sharpRetainedStageWorkConst *
          max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
          have hc : (22 : ℝ) * p132 ≤ (2 : ℝ) ^ (138 : ℕ) :=
            two_pow_mul_le (a := 6) (b := 132) (by norm_num)
          have hZeq : Z * Z ^ (fsk.polyDeg + 17) = Z ^ (fsk.polyDeg + 18) := by
            rw [← pow_succ', show fsk.polyDeg + 17 + 1 = fsk.polyDeg + 18 by omega]
          rw [hZeq]; gcongr
  have ht2 : (medianPostBitOps M J (2 * k_med + 1) : ℝ) ≤
      (2 : ℝ) ^ (138 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
    refine hpost_Z.trans ?_
    have hbig : (2 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (138 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg := by
      have h1 : (1 : ℝ) ≤ max 1 sharpRetainedStageWorkConst *
          max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hSr1 hF1) hC1) h16800
      have h2 : (2 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (138 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (138 : ℕ))
      rw [mul_one] at hmul
      refine h2.trans (hmul.trans_eq ?_)
      simp only [mul_assoc]
    exact mul_le_mul hbig hZ4p (by positivity) (by positivity)
  have h150 : (2 : ℝ) ^ (150 : ℕ) = 4096 * (2 : ℝ) ^ (138 : ℕ) := by
    rw [show (150 : ℕ) = 12 + 138 by omega, pow_add]; norm_num
  unfold zeroOracleGenWorkConstOf
  rw [h150, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc] at ht1 ht2
  have hnn : 0 ≤ (2 : ℝ) ^ (138 : ℕ) * (max 1 sharpRetainedStageWorkConst *
      (max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
      (max 1 fsk.constC * ((16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk)))) := by positivity
  linarith only [hw, ht1, ht2, hnn]

private noncomputable def zogenRetIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepStepsSpec (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoffSpec T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
    (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K)

private lemma zogen_ret_fail_le (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (S_lvl : (j : Fin (peelingLevels (min ε (1 / 2)))) →
      RealizedLevelSampler (ε := min ε (1 / 2)) fsk C O 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let P_r_one := zogenRetProtoOne fsk hM h1_le_max C O S_lvl
    probEvent ((costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ := by
  intro ε' J k_med P_r_one
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ' =>
    zogenRetIdealStageK (peelingX M (J - 1 - j.val)) (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ ρ'
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ' =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
  have htv : tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) := by
    have h1 := costedIterLevels_tvLe J (zogenRetLvlProto fsk hM h1_le_max C O S_lvl)
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * stageTVBudget M 1 ε' j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          (zogenRetStageProto fsk hM h1_le_max C O S_lvl j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M 1 ε' j)
          (fun k σ ρ'' => costedLiftBlock_tvLe (peelingK M 1 j.val (J - 1 - j.val)) (zogenRetB_ge M ε' j) _ _
            (sharpRetainedStageCosted_tvLe hM (peelingX M (J - 1 - j.val))
              (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z
              (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact (h1.trans (sum_stageTVBudget_le hM le_rfl h1_le_max)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [sq_nonneg (M : ℝ)]))
  have hideal : probEvent (idealLaw ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (10 * (M : ℝ) ^ 2) := by
    let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_lvl j).q_D)) := fun j i =>
      (samplerPOVM ((S_lvl j).V_real i) ((S_lvl j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (J - 1 - j.val))
    refine peeling_multi_level_fail_le hM hε'0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
      ρ O hO_norm (fun j => Fin (2 ^ (S_lvl j).q_D)) p_read (fun j => (S_lvl j).z)
      (fun j => (S_lvl j).hcouple ρ) (fun j hist k σ => idealStageK j hist k σ ρ) ?_
    intro j hist k σ
    dsimp only [idealStageK, zogenRetIdealStageK]
    let l : ℕ := J - 1 - j.val
    have hw := peelingLevels_width_bounds hε'0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hK_bd := peelingK_bounds hε'0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
    rw [pow_one]
    exact mistake_contraction_step_retained hM hw.2.1 hw.2.2 (q := 2) le_rfl hX_bd.2.1 hX_bd.2.2
      (by simpa [peelingDelta, J, l, ε'] using hK_bd.2.1) ρ O hO_norm (p_read j) (S_lvl j).z ((S_lvl j).hcouple ρ)
      (peelingMidAt j.val hist) k.val σ _
      (fun i => (compiledEffect_bounds (S_lvl j).V_real (S_lvl j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
      (fun i => (compiledEffect_bounds (S_lvl j).V_real (S_lvl j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
      (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_lvl j).V_real (S_lvl j).hV_u _ _ _ _ _ _ i)
  exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_r_one (medianPostBitOps M J (2 * k_med + 1))
    ρ (fun i => ρ.exp_val (O i)) (idealLaw ρ) hideal htv

/-- **Zero-Paper-Oracle Realized Retained General Shadow Tomography (`thm_main2_realized_zero_oracles_retained`):** -/
theorem thm_main2_realized_zero_oracles_retained (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    ∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r),
      (∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_r : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (122 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' J k_med Z
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  obtain ⟨hε'0, hε'1, _hε'le, hMeps'2, hinv2, hPL', hb_div, hZ4, hMZ, hSZ, hnZ, hb_Z, hJ_Z, hpost_Z⟩ :=
    zogen_shared_bounds (n := n) hM hS hε0 hε1 hδ0 hδ1
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  let S_lvl : (j : Fin J) → RealizedLevelSampler (ε := ε') fsk C O 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε'0 hε'1 hMeps'2
      le_rfl h1_le_max fsk C O hO_norm hO_zb j)
  have h1le_g : ∀ j : Fin J,
      (((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
        ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
        (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := fun j => by
    obtain ⟨_, _, _, hPLX, _, hK_le, hLg_le⟩ := zogen_level_poly_bounds (n := n) hM hS hε0 hε1 hδ0 j
    exact zogen_level_gate_poly_bound fsk C O j (S_lvl j) hZ4 hMZ hSZ hnZ hPLX hK_le hLg_le
  let B_r : ℕ := zogenRetB M ε'
  let sp_of : Fin J → SharpRetainedSpaceBreakdown := fun j =>
    sharpRetainedStageSpaceOf n M (peelingK M 1 j.val (J - 1 - j.val))
      (peelingX M (J - 1 - j.val)) (S_lvl j).w_anc (stageTVBudget M 1 ε' j)
  let dataWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).dataQubits)
  let extraAuxWidth : ℕ := Finset.univ.sup (fun j : Fin J => (sp_of j).extraAuxQubits)
  let P_r_one := zogenRetProtoOne fsk hM h1_le_max C O S_lvl
  let P_r := costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))
  have hO_one : ∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
    zogen_ret_oracleCalls_zero fsk hM h1_le_max C O S_lvl
  have hO_amp : ∀ τ : P_r.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
    costedMedianAmp_transcriptOracleCalls_eq_zero k_med P_r_one _ hO_one
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε'0 hε'1 hMeps'2
  have hB_r : (B_r : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by
    refine (nat_sup_cast_le _
      (C := (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2)
      (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_).trans ?_
    · set l := J - 1 - j.val
      have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
      have hh : (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
          1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
        rw [h128]; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
      have hB' : (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
          2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
        (Nat.cast_nonneg (peelingK M 1 j.val l))
      have hrew : (((Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
          peelingK M 1 j.val l : ℕ) : ℝ) =
          (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
          (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) *
          (peelingK M 1 j.val l : ℝ) := by push_cast; ring
      rw [hrew]; exact hmul.trans (hr_b j)
    · have hC : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ zeroOracleGenCopyConst := by
        unfold zeroOracleGenCopyConst; refine le_trans (by norm_num) (le_max_left _ _)
      calc (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2
          = ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
        _ ≤ ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
        _ ≤ zeroOracleGenCopyConst * ((paperLog (M : ℝ)) ^ 4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_right hC (by have := paperLog_ge_one (M : ℝ); positivity)
        _ = _ := by ring
  have hQ_one : ∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth := fun τ =>
    costedIterLevels_peakQubits_le J _ (dataWidth + extraAuxWidth) (fun j hist τ_lvl =>
      costedIterStage_peakQubits_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
        _ (dataWidth + extraAuxWidth) (fun k σ τ_st =>
          costedLiftBlock_peakQubits_le (peelingK M 1 j.val (J - 1 - j.val)) (zogenRetB_ge M ε' j) _
            (fun τ_in => (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
              (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z
              (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc).1 τ_in |>.trans
              (Nat.add_le_add (Finset.le_sup (f := fun j : Fin J => (sp_of j).dataQubits) (Finset.mem_univ j))
                (Finset.le_sup (f := fun j : Fin J => (sp_of j).extraAuxQubits) (Finset.mem_univ j)))) τ_st) τ_lvl) τ
  have hdat : (dataWidth : ℝ) ≤ (2 : ℝ) ^ (122 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
    refine (nat_sup_cast_le _
      (C := (2 : ℝ) ^ (120 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2))
      (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_).trans ?_
    · have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
        (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z
        (fun _ => 0) 0 0 (fun _ => true)
        (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
        ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc).2.1
      rw [sharpRetainedDataQubitConst, Nat.cast_mul] at hsp
      have hK_bd := hr_b j
      have hK_mul : (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 ≤
          (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 := by
        have hT_ge_pl : paperLog (peelingX M (J - 1 - j.val) : ℝ) ≤ (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) := by
          have hX1 : (1 : ℝ) ≤ (peelingX M (J - 1 - j.val) : ℝ) := by
            have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1
            exact_mod_cast (by omega : 1 ≤ peelingX M (J - 1 - j.val))
          have hlog_nn : 0 ≤ Real.logb 2 (peelingX M (J - 1 - j.val) : ℝ) := Real.logb_nonneg one_lt_two hX1
          unfold paperLog keepStepsSpec WUP.WeakMeasurement.keepSteps
          have hceil := Nat.le_ceil (3 * Real.logb 2 (peelingX M (J - 1 - j.val) : ℝ))
          rw [Nat.cast_add, Nat.cast_ofNat]
          exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (3 * Real.logb 2 (peelingX M (J - 1 - j.val) : ℝ)))])
            (by linarith)
        have hPL2 : (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 ≤
            (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
            (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) := by
          have h0 : 0 ≤ paperLog (peelingX M (J - 1 - j.val) : ℝ) := by
            have := paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ); linarith
          nlinarith only [h0, hT_ge_pl]
        have h1 := mul_le_mul_of_nonneg_right hPL2 (Nat.cast_nonneg (peelingK M 1 j.val (J - 1 - j.val)))
        have h2 : (peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 =
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by ring
        rw [h2]; exact h1.trans hK_bd
      have hprod_le : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by
        have h1 : (10241 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
        have h2 : (262146 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
        have h3 : (18504 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
        have h4 : (40 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
        have h5 : (18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) := by norm_num
        calc _ ≤ (2 : ℝ) ^ (14 : ℕ) * (2 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (15 : ℕ) * (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (17 : ℕ) := by gcongr
          _ = (2 : ℝ) ^ (87 : ℕ) := by simp only [← pow_add]
      have h33_87 : (2 : ℝ) ^ (33 : ℕ) * (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (120 : ℕ) := by
        rw [show (120 : ℕ) = 33 + 87 by omega, pow_add]
        exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      refine hsp.trans ?_
      calc (2 : ℝ) ^ (33 : ℕ) * ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) *
              (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2)
          = (2 : ℝ) ^ (33 : ℕ) * (n : ℝ) *
              ((peelingK M 1 j.val (J - 1 - j.val) : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (33 : ℕ) * (n : ℝ) *
              ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2) :=
            mul_le_mul_of_nonneg_left hK_mul (by positivity)
        _ = ((2 : ℝ) ^ (33 : ℕ) * (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ)) *
              ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (120 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2) :=
            mul_le_mul_of_nonneg_right h33_87 (by have := paperLog_ge_one (M : ℝ); positivity)
    · set p120 : ℝ := (2 : ℝ) ^ (120 : ℕ)
      have hp122 : (2 : ℝ) ^ (122 : ℕ) = p120 * 4 := by
        dsimp only [p120]; rw [show (122 : ℕ) = 120 + 2 by omega, pow_add]; norm_num
      have hpl4_nn : 0 ≤ (paperLog (M : ℝ)) ^ 4 := by have := paperLog_ge_one (M : ℝ); positivity
      calc p120 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2)
          = (p120 * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
        _ ≤ (p120 * (n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (p120 * 4) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
        _ = (2 : ℝ) ^ (122 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by rw [hp122]
  have haux : (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
    refine (nat_sup_cast_le _
      (C := (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε')))
      (by have := paperLog_ge_one ((M : ℝ) / ε'); positivity) fun j => ?_).trans ?_
    · have hsp := (sharpRetainedStageCosted_space_le hM (peelingX M (J - 1 - j.val))
        (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z
        (fun _ => 0) 0 0 (fun _ => true)
        (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
        ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc).2.2
      rw [sharpRetainedExtraAuxConst] at hsp
      have haux_j := (S_lvl j).haux_actual
      have hlogξ := stageLogArg_le_paperLog_Meps hM hε'0 hε'1 hMeps'2 le_rfl h1_le_max j
      have hlogξ' : paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j)) ≤
          50 * paperLog ((M : ℝ) / ε') := by
        refine (WUP.Foundations.paperLog_mono (by positivity) (max_le (le_max_left _ _) ?_)).trans hlogξ
        have hpos : 0 ≤ (M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j := by
          have := stageTVBudget_pos hM le_rfl h1_le_max (ε := ε') j; positivity
        exact (le_mul_of_one_le_right hpos (by norm_num : (1 : ℝ) ≤ ((2 ^ 1 : ℕ) : ℝ))).trans (by
          rw [div_mul_eq_mul_div]; exact le_max_right _ _)
      have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε') := paperLog_ge_one _
      have hinner : ((S_lvl j).w_anc : ℝ) + (M : ℝ) +
          paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε' j)) ≤
          (2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε')) := by
        linarith [haux_j, hlogξ', hPL1, Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) M]
      have h54 : (2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ (16 : ℕ) = (2 : ℝ) ^ (70 : ℕ) := by rw [← pow_add]
      refine hsp.trans ?_
      calc (2 : ℝ) ^ (54 : ℕ) * _
          ≤ (2 : ℝ) ^ (54 : ℕ) * ((2 : ℝ) ^ (16 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε'))) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (2 : ℝ) ^ (70 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε')) := by rw [← mul_assoc, h54]
    · have hinner : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') ≤ 2 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) := by
        linarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) M, hPL']
      have h71 : (2 : ℝ) ^ (70 : ℕ) * 2 = (2 : ℝ) ^ (71 : ℕ) := by
        rw [show (71 : ℕ) = 70 + 1 by omega, pow_add, pow_one]
      calc (2 : ℝ) ^ (70 : ℕ) * _ ≤ (2 : ℝ) ^ (70 : ℕ) * (2 * _) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (2 : ℝ) ^ (71 : ℕ) * _ := by rw [← mul_assoc, h71]
  have hC_one : ∀ τ : P_r_one.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 := fun τ => by
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J _ _ (fun j hist τ_lvl => ?_) τ
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
        (zogenRetStageProto fsk hM h1_le_max C O S_lvl j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le _ (zogenRetB_ge M ε' j) _
          (sharpRetainedStageCosted_copies_real_le hM (peelingX M (J - 1 - j.val)) (peelingX_ge_bounds M _).2.1
            (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
            (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
            (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
            ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  have hC_amp : ∀ τ : P_r.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := fun τ => by
    have hc := costedMedianAmp_copies_real_le k_med P_r_one (medianPostBitOps M J (2 * k_med + 1)) hC_one τ
    have hC_eps : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 ≤
        (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by
      calc _ = ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (1 / ε' ^ 2) := by ring
        _ ≤ ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = _ := by ring
    have hC_le : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) ≤ zeroOracleGenCopyConst := by
      unfold zeroOracleGenCopyConst; exact le_max_left _ _
    have hplMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := by linarith [paperLog_ge_one ((M : ℝ) / δ)]
    refine hc.trans ?_
    calc ((2 * k_med + 1 : ℕ) : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) :=
          mul_le_mul hb_div hC_eps (by positivity) (by positivity)
      _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) := by
          have hpow : (paperLog (M : ℝ)) ^ 5 = (paperLog (M : ℝ)) ^ 4 * paperLog (M : ℝ) := by ring
          rw [hpow, show (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
              ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
                ((paperLog (M : ℝ)) ^ 4 * paperLog (M : ℝ)) / ε ^ 2) =
              (paperLog (M : ℝ) / paperLog (M : ℝ)) *
              ((44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
                ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2)) by ring,
            div_self hPLM_pos.ne', one_mul]
      _ ≤ zeroOracleGenCopyConst * ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = _ := by ring
  exact ⟨B_r, dataWidth, extraAuxWidth, P_r_one, hO_one, hO_amp, hB_r,
    fun τ => costedMedianAmp_peakQubits_le k_med P_r_one _ hQ_one τ, hdat, haux, hC_amp,
    zogen_ret_work_le fsk hM hS hε0 hε1 hδ0 h1_le_max C O S_lvl rfl hZ4 hMZ hb_Z hJ_Z hpost_Z h1le_g,
    zogen_ret_fail_le fsk hM hε0 hδ0 hδ1 h1_le_max C O hO_norm S_lvl⟩

private noncomputable def zogenFreshB (M : ℕ) (ε' : ℝ) : ℕ :=
  Finset.univ.sup (fun j : Fin (peelingLevels ε') => peelingK M 1 j.val (peelingLevels ε' - 1 - j.val))

private lemma zogenFreshB_ge (M : ℕ) (ε' : ℝ) (j : Fin (peelingLevels ε')) :
    1 * peelingK M 1 j.val (peelingLevels ε' - 1 - j.val) ≤ zogenFreshB M ε' := by
  rw [one_mul]
  exact Finset.le_sup (f := fun j : Fin (peelingLevels ε') =>
    peelingK M 1 j.val (peelingLevels ε' - 1 - j.val)) (Finset.mem_univ j)

private noncomputable def zogenFreshStageProto (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (j : Fin (peelingLevels ε')) (hist : Fin j.val → PeelingSigns M)
    (k : Fin (peelingStages M 1 (peelingLevels ε' - 1 - j.val))) (σ : PeelingSigns M) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) (zogenFreshB M ε') :=
  costedLiftBlock (peelingK M 1 j.val (peelingLevels ε' - 1 - j.val)) (zogenFreshB_ge M ε' j)
    (compiledFreshStageCosted hM 2 (peelingX M (peelingLevels ε' - 1 - j.val)) le_rfl
      (peelingX_ge_bounds M (peelingLevels ε' - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (peelingLevels ε' - 1 - j.val)).2.1; omega)
      (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
      (peelingDelta M 1 j.val (peelingLevels ε' - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc)

private noncomputable def zogenFreshLvlProto (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (j : Fin (peelingLevels ε')) (hist : Fin j.val → PeelingSigns M) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) (zogenFreshB M ε') :=
  costedIterStage (fun _ => true) (peelingStages M 1 (peelingLevels ε' - 1 - j.val))
    (zogenFreshStageProto fsk hM h1_le_max C O S_lvl j hist)

private noncomputable def zogenFreshProtoOne (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val)) :
    CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε') → PeelingSigns M) (zogenFreshB M ε') :=
  costedIterLevels (peelingLevels ε') (zogenFreshLvlProto fsk hM h1_le_max C O S_lvl)

private lemma zogen_fresh_oracleCalls_zero (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε' : ℝ}
    (hM : 1 ≤ M) (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels ε')) →
      RealizedLevelSampler (ε := ε') fsk C O 1 j.val (peelingLevels ε' - 1 - j.val))
    (τ : (zogenFreshProtoOne fsk hM h1_le_max C O S_lvl).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  costedIterLevels_transcriptOracleCalls_eq_zero _ _ (fun j _ =>
    costedIterStage_transcriptOracleCalls_eq_zero _ _ _ (fun _ _ =>
      costedLiftBlock_transcriptOracleCalls_eq_zero _ (zogenFreshB_ge M ε' j) _
        (compiledFreshStageCosted_oracleCalls_zero hM 2 _ le_rfl _ _ _ _ _ _ _ _ _ _ _ _ _))) τ

private lemma zogen_fresh_work_le (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ Z : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (S_lvl : (j : Fin (peelingLevels (min ε (1 / 2)))) →
      RealizedLevelSampler (ε := min ε (1 / 2)) fsk C O 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val))
    (hZ_eq : Z = ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ))
    (hZ4 : 4 ≤ Z) (hMZ : (M : ℝ) ≤ Z)
    (hb_Z : ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤ 22 * Z)
    (hJ_Z : (peelingLevels (min ε (1 / 2)) : ℝ) ≤ 8 * Z)
    (hpost_Z : (medianPostBitOps M (peelingLevels (min ε (1 / 2)))
      (2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1) : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Z ^ 4)
    (h1le_g : ∀ j : Fin (peelingLevels (min ε (1 / 2))),
      (((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
        ((n : ℝ) * (peelingK M 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ) + 1) *
          (paperLog (peelingX M (peelingLevels (min ε (1 / 2)) - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9)) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let P_f_one := zogenFreshProtoOne fsk hM h1_le_max C O S_lvl
    ∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk := by
  intro ε' J k_med P_f_one τ
  have hW_one : ∀ τ' : P_f_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ' : ℝ) ≤
        (2 : ℝ) ^ (143 : ℕ) * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 19) := fun τ' => by
    let W_lvl : ℝ := (2 : ℝ) ^ (140 : ℕ) * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
      max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 18)
    have hsum : (CostedBatchProtocol.transcriptWork τ' : ℝ) ≤ ∑ _j : Fin J, W_lvl := by
      refine costedIterLevels_work_real_le J _ (fun _ => W_lvl) (fun _ => by positivity) (fun j hist τ_lvl => ?_) τ'
      obtain ⟨_, _, hSt_le, hPLX, hPLξ, _, _⟩ := zogen_level_poly_bounds (n := n) hM hS hε0 hε1 hδ0 j
      rw [← hZ_eq] at hSt_le hPLX hPLξ
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
        (zogenFreshStageProto fsk hM h1_le_max C O S_lvl j hist)
        (fun _ => freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (2 : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (2 : ℝ) / stageTVBudget M 1 ε' j))) ^ 2 *
          ((((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) + (M : ℝ) + 1))
        (fun k σ τ_st => by
          have hw := costedLiftBlock_work_real_le _ (zogenFreshB_ge M ε' j) _
            (compiledFreshStageCosted_work_le hM 2 (peelingX M (J - 1 - j.val)) le_rfl
              (peelingX_ge_bounds M _).2.2 (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
              (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
              (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) τ_st
          exact hw.trans_eq (by push_cast; ring)) τ_lvl
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hst
      refine hst.trans ?_
      have hF_le : freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh ≤
          max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) := le_max_right _ _
      have hplX_nn : 0 ≤ paperLog (peelingX M (J - 1 - j.val) : ℝ) := by
        linarith [paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)]
      have hplξ_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * 2 / stageTVBudget M 1 ε' j)) := by
        linarith [paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * 2 / stageTVBudget M 1 ε' j))]
      have hX5 : (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 5 ≤ (36 * Z) ^ 5 :=
        pow_le_pow_left₀ hplX_nn hPLX 5
      have hξ2 : (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * 2 / stageTVBudget M 1 ε' j))) ^ 2 ≤ (100 * Z) ^ 2 :=
        pow_le_pow_left₀ hplξ_nn hPLξ 2
      have hg_add : (((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) + (M : ℝ) + 1 ≤
          (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := by
        have h1 := h1le_g j
        have hnn : 0 ≤ ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 := by positivity
        linarith
      have hCf0 : 0 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh :=
        mul_nonneg (le_trans zero_le_one freshStageWorkConst_ge_one)
          (le_trans zero_le_one freshL2EngineSpec_of_feedbackInfo.hC_fresh)
      set p91 : ℝ := (2 : ℝ) ^ (91 : ℕ)
      calc _ ≤ (72 * Z) * (max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) * (2 : ℝ) ^ 3 *
            Z * (36 * Z) ^ 5 * (100 * Z) ^ 2 *
            (p91 * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9))) := by
            have hprod_le : freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (2 : ℝ) ^ 3 * (M : ℝ) *
                (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 5 *
                (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * 2 / stageTVBudget M 1 ε' j))) ^ 2 *
                ((((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) + (M : ℝ) + 1) ≤
                max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) * (2 : ℝ) ^ 3 * Z * (36 * Z) ^ 5 *
                  (100 * Z) ^ 2 * (p91 * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9)) := by
              gcongr
            exact mul_le_mul hSt_le hprod_le (by positivity) (by positivity)
        _ = ((72 * 8 * 100 ^ 2 * 36 ^ 5 : ℝ) * p91) *
              max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
              max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * (Z ^ 9 * Z ^ (fsk.polyDeg + 9)) :=
            zogen_ring_fresh _ _ _ _ _ _
        _ ≤ W_lvl := by
            dsimp only [W_lvl, p91]
            have hc1 : (72 * 8 * 100 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (23 : ℕ) := by norm_num
            have hc2 : (36 ^ 5 : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
            have hc12 : (72 * 8 * 100 ^ 2 * 36 ^ 5 : ℝ) ≤ (2 : ℝ) ^ (49 : ℕ) := by
              rw [show (49 : ℕ) = 23 + 26 by omega, pow_add]; gcongr
            have hc : (72 * 8 * 100 ^ 2 * 36 ^ 5 : ℝ) * (2 : ℝ) ^ (91 : ℕ) ≤ (2 : ℝ) ^ (140 : ℕ) :=
              two_pow_mul_le (a := 49) (b := 91) hc12
            have hZeq : Z ^ 9 * Z ^ (fsk.polyDeg + 9) = Z ^ (fsk.polyDeg + 18) := by rw [← pow_add]; congr 1; omega
            rw [hZeq]; gcongr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    set p140 : ℝ := (2 : ℝ) ^ (140 : ℕ)
    calc (J : ℝ) * W_lvl ≤ (8 * Z) * W_lvl := mul_le_mul_of_nonneg_right hJ_Z (by positivity)
      _ = (8 * p140) * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
            max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * (Z * Z ^ (fsk.polyDeg + 18)) :=
          zogen_ring_mul5 8 p140 _ _ _ _ _
      _ = (2 : ℝ) ^ (143 : ℕ) * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
            max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 19) := by
          have h1 : (8 : ℝ) * p140 = (2 : ℝ) ^ (143 : ℕ) := by
            dsimp only [p140]; rw [show (143 : ℕ) = 3 + 140 by omega, pow_add]; norm_num
          have h2 : Z * Z ^ (fsk.polyDeg + 18) = Z ^ (fsk.polyDeg + 19) := by
            rw [← pow_succ', show fsk.polyDeg + 18 + 1 = fsk.polyDeg + 19 by omega]
          rw [h1, h2]
  have hw := costedMedianAmp_work_real_le k_med P_f_one (medianPostBitOps M J (2 * k_med + 1)) hW_one τ
  have hF1 : (1 : ℝ) ≤ max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) := le_max_left _ _
  have hSr1 : (1 : ℝ) ≤ max 1 sharpRetainedStageWorkConst := le_max_left _ _
  have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have h16800 : (1 : ℝ) ≤ (16800 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
  have hZ4p : Z ^ 4 ≤ Z ^ zeroOracleGenWorkDegOf fsk :=
    pow_le_pow_right₀ (by linarith) (by unfold zeroOracleGenWorkDegOf; omega)
  have ht1 : ((2 * k_med + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (143 : ℕ) *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 19)) ≤
      (2 : ℝ) ^ (148 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
    set p143 : ℝ := (2 : ℝ) ^ (143 : ℕ)
    calc _ ≤ (22 * Z) * (p143 * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 19)) :=
          mul_le_mul_of_nonneg_right hb_Z (by positivity)
      _ = (22 * p143) * 1 * max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * (Z * Z ^ (fsk.polyDeg + 19)) :=
          zogen_ring_mul6_l 22 p143 _ _ _ _ _
      _ ≤ (2 : ℝ) ^ (148 : ℕ) * max 1 sharpRetainedStageWorkConst *
          max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
          have hc : (22 : ℝ) * p143 ≤ (2 : ℝ) ^ (148 : ℕ) :=
            two_pow_mul_le (a := 5) (b := 143) (by norm_num)
          have hZeq : Z * Z ^ (fsk.polyDeg + 19) = Z ^ zeroOracleGenWorkDegOf fsk := by
            rw [← pow_succ']; unfold zeroOracleGenWorkDegOf; congr 1
          rw [hZeq]; gcongr
  have ht2 : (medianPostBitOps M J (2 * k_med + 1) : ℝ) ≤
      (2 : ℝ) ^ (148 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk := by
    refine hpost_Z.trans ?_
    have hbig : (2 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (148 : ℕ) * max 1 sharpRetainedStageWorkConst *
        max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
        max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg := by
      have h1 : (1 : ℝ) ≤ max 1 sharpRetainedStageWorkConst *
          max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
          max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hSr1 hF1) hC1) h16800
      have h2 : (2 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (148 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (148 : ℕ))
      rw [mul_one] at hmul
      refine h2.trans (hmul.trans_eq ?_)
      simp only [mul_assoc]
    exact mul_le_mul hbig hZ4p (by positivity) (by positivity)
  have h150 : (2 : ℝ) ^ (150 : ℕ) = 4 * (2 : ℝ) ^ (148 : ℕ) := by
    rw [show (150 : ℕ) = 2 + 148 by omega, pow_add]; norm_num
  unfold zeroOracleGenWorkConstOf
  rw [h150, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc] at ht1 ht2
  have hnn : 0 ≤ (2 : ℝ) ^ (148 : ℕ) * (max 1 sharpRetainedStageWorkConst *
      (max 1 (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) *
      (max 1 fsk.constC * ((16800 : ℝ) ^ fsk.polyDeg * Z ^ zeroOracleGenWorkDegOf fsk)))) := by positivity
  linarith only [hw, ht1, ht2, hnn]

private noncomputable def zogenFreshIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := freshL2EngineSpec_of_feedbackInfo.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2) (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2; rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  (protoMapOut (nextPeelingSigns σ) eng.proto).protocolLaw (ρ ⊗ᴹ^ K)

private lemma zogen_fresh_fail_le (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h1_le_max : 2 ^ 1 ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (S_lvl : (j : Fin (peelingLevels (min ε (1 / 2)))) →
      RealizedLevelSampler (ε := min ε (1 / 2)) fsk C O 1 j.val (peelingLevels (min ε (1 / 2)) - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let P_f_one := zogenFreshProtoOne fsk hM h1_le_max C O S_lvl
    probEvent ((costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ := by
  intro ε' J k_med P_f_one
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ' =>
    zogenFreshIdealStageK hM 2 (peelingX M (J - 1 - j.val)) le_rfl
      (peelingX_ge_bounds M _).2.2 (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
      (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ ρ'
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ' =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
  have htv : tvDist (P_f_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) := by
    have h1 := costedIterLevels_tvLe J (zogenFreshLvlProto fsk hM h1_le_max C O S_lvl)
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * stageTVBudget M 1 ε' j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          (zogenFreshStageProto fsk hM h1_le_max C O S_lvl j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M 1 ε' j)
          (fun k σ ρ'' => costedLiftBlock_tvLe (peelingK M 1 j.val (J - 1 - j.val)) (zogenFreshB_ge M ε' j) _ _
            (compiledFreshStageCosted_tvLe hM 2 (peelingX M (J - 1 - j.val)) le_rfl
              (peelingX_ge_bounds M _).2.2 (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
              (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
              (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
              (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
              ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact (h1.trans (sum_stageTVBudget_le hM le_rfl h1_le_max)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [sq_nonneg (M : ℝ)]))
  have hideal : probEvent (idealLaw ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (10 * (M : ℝ) ^ 2) := by
    let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_lvl j).q_D)) := fun j i =>
      (samplerPOVM ((S_lvl j).V_real i) ((S_lvl j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (J - 1 - j.val))
    refine peeling_multi_level_fail_le hM hε'0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
      ρ O hO_norm (fun j => Fin (2 ^ (S_lvl j).q_D)) p_read (fun j => (S_lvl j).z)
      (fun j => (S_lvl j).hcouple ρ) (fun j hist k σ => idealStageK j hist k σ ρ) ?_
    intro j hist k σ
    dsimp only [idealStageK, zogenFreshIdealStageK]
    let l : ℕ := J - 1 - j.val
    have hw := peelingLevels_width_bounds hε'0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hK_bd := peelingK_bounds hε'0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
    unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
      (h := fun s => stagePotential (p_read j) (S_lvl j).z (peelingMidAt j.val hist)
        (peelingDelta M 1 j.val l) (k.val + 1) (signsToReal s))]
    exact (mistake_contraction_step_fresh hM hw.2.1 hw.2.2 le_rfl hX_bd.2.1 hX_bd.2.2
      (by simpa only [peelingDelta, J, l, ε', pow_one] using hK_bd.2.1) ρ O hO_norm (p_read j) (S_lvl j).z ((S_lvl j).hcouple ρ)
      (peelingMidAt j.val hist) k.val σ _
      (fun i => (compiledEffect_bounds (S_lvl j).V_real (S_lvl j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
      (fun i => (compiledEffect_bounds (S_lvl j).V_real (S_lvl j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
      (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_lvl j).V_real (S_lvl j).hV_u _ _ _ _ _ _ i) _).2
  exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_f_one (medianPostBitOps M J (2 * k_med + 1))
    ρ (fun i => ρ.exp_val (O i)) (idealLaw ρ) hideal htv

/-- **Zero-Paper-Oracle Realized Fresh General Shadow Tomography (`thm_main2_realized_zero_oracles_fresh`):** -/
theorem thm_main2_realized_zero_oracles_fresh (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    ∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (∀ τ : P_f_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_f : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' J k_med Z
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  obtain ⟨hε'0, hε'1, _hε'le, hMeps'2, hinv2, hPL', hb_div, hZ4, hMZ, hSZ, hnZ, hb_Z, hJ_Z, hpost_Z⟩ :=
    zogen_shared_bounds (n := n) hM hS hε0 hε1 hδ0 hδ1
  have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  let S_lvl : (j : Fin J) → RealizedLevelSampler (ε := ε') fsk C O 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε'0 hε'1 hMeps'2
      le_rfl h1_le_max fsk C O hO_norm hO_zb j)
  have h1le_g : ∀ j : Fin J,
      (((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M : ℕ) : ℝ) +
        ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
        (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
      (2 : ℝ) ^ (91 : ℕ) * max 1 fsk.constC * (16800 : ℝ) ^ fsk.polyDeg * Z ^ (fsk.polyDeg + 9) := fun j => by
    obtain ⟨_, _, _, hPLX, _, hK_le, hLg_le⟩ := zogen_level_poly_bounds (n := n) hM hS hε0 hε1 hδ0 j
    exact zogen_level_gate_poly_bound fsk C O j (S_lvl j) hZ4 hMZ hSZ hnZ hPLX hK_le hLg_le
  let B_f : ℕ := zogenFreshB M ε'
  let P_f_one := zogenFreshProtoOne fsk hM h1_le_max C O S_lvl
  let P_f := costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))
  have hO_one : ∀ τ : P_f_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
    zogen_fresh_oracleCalls_zero fsk hM h1_le_max C O S_lvl
  have hO_amp : ∀ τ : P_f.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
    costedMedianAmp_transcriptOracleCalls_eq_zero k_med P_f_one _ hO_one
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε'0 hε'1 hMeps'2 le_rfl h1_le_max
    freshL2EngineSpec_of_feedbackInfo.hC_fresh
  have hB_f : (B_f : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 := by
    have h1 : (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 :=
      nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => by
        have hj := hf_b j
        rwa [pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one] at hj
    have hC : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ zeroOracleGenCopyConst := by
      unfold zeroOracleGenCopyConst; refine le_trans (by norm_num) (le_max_left _ _)
    refine h1.trans ?_
    calc _ = ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      _ ≤ ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by ring
      _ ≤ zeroOracleGenCopyConst * ((paperLog (M : ℝ)) ^ 2 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hC (by have := paperLog_ge_one (M : ℝ); positivity)
      _ = _ := by ring
  have hQ_one : ∀ τ : P_f_one.Transcript,
      (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
        (2 : ℝ) ^ (37 : ℕ) *
          ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := fun τ => by
    have hQ_nn : 0 ≤ (2 : ℝ) ^ (35 : ℕ) *
        ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) := by
      have := paperLog_ge_one ((M : ℝ) / ε'); have := paperLog_ge_one (M : ℝ); positivity
    have h35 : (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
        (2 : ℝ) ^ (35 : ℕ) *
          ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) := by
      refine costedIterLevels_peakQubits_real_le J _ hQ_nn (fun j hist τ_lvl =>
        costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          _ hQ_nn (fun k σ τ_st => ?_) τ_lvl) τ
      have hq_st := costedLiftBlock_peakQubits_real_le _ (zogenFreshB_ge M ε' j) _
        (compiledFreshStageCosted_peakQubits_le hM 2 (peelingX M (J - 1 - j.val)) le_rfl
          (peelingX_ge_bounds M _).2.2 (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
          (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
          (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
          (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
          ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) τ_st
      have hK_j := hf_b j
      rw [pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one] at hK_j
      have hnK : ((n * peelingK M 1 j.val (J - 1 - j.val) : ℕ) : ℝ) ≤
          (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) := by
        rw [Nat.cast_mul]; calc _ ≤ (n : ℝ) * ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2) :=
          mul_le_mul_of_nonneg_left hK_j (Nat.cast_nonneg n)
          _ = _ := by ring
      have hlogξ := stageLogArg_le_paperLog_Meps hM hε'0 hε'1 hMeps'2 le_rfl h1_le_max j
      dsimp only at hlogξ; rw [pow_one, Nat.cast_ofNat] at hlogξ
      have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε') := paperLog_ge_one _
      have haux_j := (S_lvl j).haux_actual
      have hterm_nn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 := by
        have := paperLog_ge_one (M : ℝ); positivity
      have hc1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
      have hc2 : (75 * 450 + 3264 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
      have h1 := mul_le_mul_of_nonneg_right hc1 hterm_nn
      have h2 := mul_le_mul_of_nonneg_right hc2 (by linarith : 0 ≤ paperLog ((M : ℝ) / ε'))
      exact hq_st.trans (by linarith [hnK, haux_j, hlogξ, hPL1, h1, h2, Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) M])
    refine h35.trans ?_
    have hn_term : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤ 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      calc _ = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
        _ ≤ ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = _ := by ring
    have hsum : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      linarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) M, paperLog_ge_one ((M : ℝ) / ε), hPL', hn_term]
    have h37 : (2 : ℝ) ^ (35 : ℕ) * 4 = (2 : ℝ) ^ (37 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (35 : ℕ) * _ ≤ (2 : ℝ) ^ (35 : ℕ) * (4 * _) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (2 : ℝ) ^ (37 : ℕ) * _ := by rw [← mul_assoc, h37]
  have hC_one : ∀ τ : P_f_one.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (2 : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 := fun τ => by
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (2 : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J _ _ (fun j hist τ_lvl => ?_) τ
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
        (zogenFreshStageProto fsk hM h1_le_max C O S_lvl j hist)
        (fun _ => freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (2 : ℝ)) ^ 2 *
          (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 * (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun k σ τ_st => costedLiftBlock_copies_real_le _ (zogenFreshB_ge M ε' j) _
          (compiledFreshStageCosted_copies_real_le hM 2 (peelingX M (J - 1 - j.val)) le_rfl
            (peelingX_ge_bounds M _).2.2 (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
            (S_lvl j).V_real (S_lvl j).hV_u (S_lvl j).z (peelingMidAt j.val hist)
            (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
            (stageTVBudget M 1 ε' j) (stageTVBudget_pos hM le_rfl h1_le_max j)
            ((S_lvl j).w_idx.length + 12 * (S_lvl j).q_M) 0 (S_lvl j).w_anc) τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hf_c' := hf_c; dsimp only at hf_c'
    rw [pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, one_pow, mul_one] at hf_c'
    exact hsum.trans hf_c'
  have hC_amp : ∀ τ : P_f.Transcript,
      (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 := fun τ => by
    have hc := costedMedianAmp_copies_real_le k_med P_f_one (medianPostBitOps M J (2 * k_med + 1)) hC_one τ
    have hCf_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
      le_trans zero_le_one freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hC_eps : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (2 : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 ≤
        (4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          4 * (paperLog (M : ℝ)) ^ 6 / ε ^ 2 := by
      calc _ = ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            4 * (paperLog (M : ℝ)) ^ 6) * (1 / ε' ^ 2) := by ring
        _ ≤ ((2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            4 * (paperLog (M : ℝ)) ^ 6) * (4 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = _ := by ring
    have hC_le : (44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
        freshL2EngineSpec_of_feedbackInfo.C_fresh * 4 ≤ zeroOracleGenCopyConst := by
      unfold zeroOracleGenCopyConst; exact le_max_right _ _
    have hplMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := by linarith [paperLog_ge_one ((M : ℝ) / δ)]
    refine hc.trans ?_
    calc ((2 * k_med + 1 : ℕ) : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            4 * (paperLog (M : ℝ)) ^ 6 / ε ^ 2) := mul_le_mul hb_div hC_eps (by positivity) (by positivity)
      _ = ((44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * 4) *
            ((paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) := by
          have hpow : (paperLog (M : ℝ)) ^ 6 = (paperLog (M : ℝ)) ^ 5 * paperLog (M : ℝ) := by ring
          rw [hpow, show (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
              ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
                4 * ((paperLog (M : ℝ)) ^ 5 * paperLog (M : ℝ)) / ε ^ 2) =
              (paperLog (M : ℝ) / paperLog (M : ℝ)) *
              (((44 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * 4) *
                ((paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2)) by ring,
            div_self hPLM_pos.ne', one_mul]
      _ ≤ zeroOracleGenCopyConst * ((paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = _ := by ring
  exact ⟨B_f, P_f_one, hO_one, hO_amp, hB_f,
    fun τ => costedMedianAmp_peakQubits_real_le k_med P_f_one _ hQ_one τ, hC_amp,
    zogen_fresh_work_le fsk hM hS hε0 hε1 hδ0 h1_le_max C O S_lvl rfl hZ4 hMZ hb_Z hJ_Z hpost_Z h1le_g,
    zogen_fresh_fail_le fsk hM hε0 hδ0 hδ1 h1_le_max C O hO_norm S_lvl⟩

/-- **Parametric Zero-Paper-Oracle Realized General Shadow Tomography (`thm_main2_realized_zero_oracles_for`):**
    Combines retained and fresh branches for ANY `fsk : FiniteSynthSpec`. -/
theorem thm_main2_realized_zero_oracles_for (fsk : FiniteSynthSpec) {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    (∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r),
      (∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_r : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (122 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    (∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (∀ τ : P_f_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_f : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConstOf fsk * Z ^ zeroOracleGenWorkDegOf fsk) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) :=
  ⟨thm_main2_realized_zero_oracles_retained fsk hn hM haS hS hε0 hε1 hδ0 hδ1 C O hO_norm hO_zb,
   thm_main2_realized_zero_oracles_fresh fsk hn hM haS hS hε0 hε1 hδ0 hδ1 C O hO_norm hO_zb⟩

/-- **Unified Zero-Paper-Oracle Realized General Shadow Tomography (`thm_main2_realized_zero_oracles`):**
    Instantiates `thm_main2_realized_zero_oracles_for` at `unconditionalFiniteSynthSpec`! -/
theorem thm_main2_realized_zero_oracles {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let Z : ℝ := ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    (∃ (B_r dataWidth extraAuxWidth : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r),
      (∀ τ : P_r_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_r : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptPeakQubits τ ≤ dataWidth + extraAuxWidth) ∧
      (dataWidth : ℝ) ≤ (2 : ℝ) ^ (122 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) ∧
      (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε)) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConst * Z ^ zeroOracleGenWorkDeg) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_r_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    (∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (∀ τ : P_f_one.Transcript, CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        CostedBatchProtocol.transcriptOracleCalls τ = 0) ∧
      (B_f : ℝ) ≤ zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          zeroOracleGenCopyConst * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : (costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ zeroOracleGenWorkConst * Z ^ zeroOracleGenWorkDeg) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent ((costedMedianAmp k_med P_f_one (medianPostBitOps M J (2 * k_med + 1))).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) :=
  thm_main2_realized_zero_oracles_for unconditionalFiniteSynthSpec hn hM haS hS hε0 hε1 hδ0 hδ1 C O hO_norm hO_zb

end DiscreteAppendAndZeroOracleStage2

end

end WUP.ADAPTGradients
