import WUP.FermionicPool.Table3Row12FullList
import WUP.FermionicPool.Table3Row12Selection
import WUP.UnconditionalMain
import WUP.ADAPTGradients.CompiledStage1

/-!
# Table 3 Unified Compiled Protocols — Rows 1, 2, & 3 (`WUP.FermionicPool.Table3Compiled`)

Unified, 100% zero-premise, fully compiled end-to-end capstone for **Table 3**
(`sec_summary.tex:212–233`, `app_selection.tex`, `app_gradients.tex`, the implementation review
Item 13):

1. **Section 1 — Exact `(n + 1)`-Qubit Clifford+T Reversed-Shift Flag Circuit (`revShiftFlagWord`):**
   - `flagYPrepWord b`: exact 3-gate Clifford+T circuit (`S† H` or `S H` on wire `0`) preparing
     `|-y⟩` / `|+y⟩` from `|0⟩`.
   - `shiftDataWord w`: embeds any `n`-qubit Clifford+T word onto wires `1..n` of `QubitVec (n + 1)`.
   - `revShiftFlagWord c P bl`: exact `≤ 8n + 5`-gate ancilla-free Clifford+T circuit realizing
     the reversed-shift flag isometry `revShiftFlagIso c P bl` on `|0⟩ ⊗ |y⟩` up to global phase
     (`revShiftFlagWord_realizes_iso`, ZERO Solovay–Kitaev error).
2. **Section 2 — Costed Isometry-Mixture Pullback (`costedPullbackProtocol`) & Dyadic Weight TV:**
   - Exact `CostedBatchProtocol` pullback charging `k * prepGatesPerCopy` Clifford+T gates,
     `k * prepBitOpsPerCopy` dyadic sampling bit-ops, and `postBitOps` final classical bit-ops,
     preserving `.toProtocol = pullbackProtocol ...`, `transcriptCopies`, `transcriptPeakQubits`,
     and `transcriptOracleCalls` identically.
   - Exact TV perturbation bound `pullbackProtocol_weight_perturb_le` (`≤ N_max * tvDist p₁ p₂`)
     via `WUP.ADAPTGradients.protocol_transcriptLaw_mixMState_tvDist_le`.
3. **Section 3 — Unconditional Compiled Row 3 (`table3_row3_large_batch_compiled`):**
   - 100% zero-premise instantiation of `WUP.thm_main_general_fully_unconditional` (Branch 1,
     retained unseeded) on `n + 1` qubits pulled back through exact `pBits`-bit dyadic weights
     (`dyadicRoundDist`) + exact Clifford+T reversed-shift flag circuits (`revShiftFlagWord`).
   - ONE single `CostedBatchProtocol` achieving `O(L^2 (paperLog n)^4 paperLog(n/δ))` copies,
     batch `B ≤ O(L^2 (paperLog n)^4)`, polynomial peak qubits, polynomial total work, and
     `≥ 1 - δ` Born-rule accuracy simultaneously for BOTH the signed full list (`≤ ε / 2`) AND
     the `ε`-optimal selected gate (`argmaxCandidate`) on the **EXACT SAME transcript distribution**.
4. **Section 4 — Unified Per-Row Table 3 Headline Theorems:**
   - `table3_row1_single_copy_compiled` (Row 1, `B = 1`, peak width `≤ n`, `0` oracles, poly work)
   - `table3_row2_two_copy_compiled` (Row 2, `B = 2`, peak width `≤ 2n`, `0` oracles, poly work)
   - `table3_row3_large_batch_compiled` (Row 3, `B ≤ O(L^2 (paperLog n)^4)`, 100% unconditional)
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations WUP.ADAPTGradients
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Exact `(n + 1)`-Qubit Clifford+T Reversed-Shift Flag Circuit -/

section ReversedShiftFlagClifford

/-- Exact 3-gate Clifford+T circuit on wire `0` of `n + 1` qubits preparing `|-y⟩` (`b = true`,
    `S† H = T† T† H`) or `|+y⟩` (`b = false`, `S H = T T H`) from `|0⟩`. -/
def flagYPrepWord {n : ℕ} (b : Bool) : List (CliffordTGate (n + 1)) :=
  if b then [.Tdag 0, .Tdag 0, .H 0] else [.T 0, .T 0, .H 0]

lemma flagYPrepWord_length {n : ℕ} (b : Bool) : (flagYPrepWord (n := n) b).length = 3 := by
  cases b <;> rfl

private lemma sGate1Mat_mul_hadamard1Mat_col0 (a : Qubit) :
    (sGate1Mat * hadamard1Mat) a 0 = ketPosY.vec a := by
  fin_cases a <;>
    simp [sGate1Mat, hadamard1Mat, ketPosY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sDagGate1Mat_mul_hadamard1Mat_col0 (a : Qubit) :
    (sDagGate1Mat * hadamard1Mat) a 0 = ketNegY.vec a := by
  fin_cases a <;>
    simp [sDagGate1Mat, hadamard1Mat, ketNegY, Matrix.mul_apply, Fin.sum_univ_two]

lemma flagYPrepWord_apply_zero {n : ℕ} (b : Bool) (v : QubitVec (n + 1)) (y : QubitVec n) :
    evalCliffordTWord (flagYPrepWord b) v (Fin.cons 0 y) =
      if (fun i : Fin n => v i.succ) = y then
        (if b then ketNegY else ketPosY).vec (v 0)
      else 0 := by
  have hiff : (∀ j : Fin (n + 1), j ≠ 0 → v j = Fin.cons (α := fun _ => Qubit) (0 : Qubit) y j) ↔
      (fun i : Fin n => v i.succ) = y := by
    constructor
    · intro h; funext i; simpa using h i.succ (Fin.succ_ne_zero i)
    · intro h j hj
      exact Fin.cases (fun hj0 => False.elim (hj0 rfl)) (fun i _ => by simpa using congrFun h i) j hj
  cases b with
  | false =>
      have hmat : evalCliffordTWord (flagYPrepWord (n := n) false) =
          liftSingleQubitGate (0 : Fin (n + 1)) (sGate1Mat * hadamard1Mat) := by
        simp only [flagYPrepWord, Bool.false_eq_true, ↓reduceIte, evalCliffordTWord,
          evalCliffordTGate, Matrix.mul_one, ← Matrix.mul_assoc,
          liftSingleQubitGate_mul, tGate1Mat_mul_self]
      rw [hmat]
      simp only [liftSingleQubitGate, Bool.false_eq_true, ↓reduceIte, Fin.cons_zero]
      by_cases heq : (fun i : Fin n => v i.succ) = y
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
        exact sGate1Mat_mul_hadamard1Mat_col0 (v 0)
      · rw [ite_eq_right (fun h => heq (hiff.mp h)), ite_eq_right heq]
  | true =>
      have hmat : evalCliffordTWord (flagYPrepWord (n := n) true) =
          liftSingleQubitGate (0 : Fin (n + 1)) (sDagGate1Mat * hadamard1Mat) := by
        simp only [flagYPrepWord, ↓reduceIte, evalCliffordTWord,
          evalCliffordTGate, Matrix.mul_one, ← Matrix.mul_assoc,
          liftSingleQubitGate_mul, tDagGate1Mat_mul_self]
      rw [hmat]
      simp only [liftSingleQubitGate, ↓reduceIte, Fin.cons_zero]
      by_cases heq : (fun i : Fin n => v i.succ) = y
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
        exact sDagGate1Mat_mul_hadamard1Mat_col0 (v 0)
      · rw [ite_eq_right (fun h => heq (hiff.mp h)), ite_eq_right heq]

/-- Embedding of `n` data qubits onto wires `1 .. n` of `n + 1` qubits (leaving flag wire `0` untouched). -/
def shiftDataEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

/-- Embed an `n`-qubit Clifford+T word onto wires `1 .. n` of `QubitVec (n + 1)`. -/
def shiftDataWord {n : ℕ} (w : List (CliffordTGate n)) : List (CliffordTGate (n + 1)) :=
  embedCliffordTWord (shiftDataEmb n) w

@[simp]
lemma shiftDataWord_length {n : ℕ} (w : List (CliffordTGate n)) :
    (shiftDataWord w).length = w.length :=
  embedCliffordTWord_length (shiftDataEmb n) w

private lemma shiftDataGate_apply {n : ℕ} (g : CliffordTGate n) (v x : QubitVec (n + 1)) :
    evalCliffordTGate (embedCliffordTGate (shiftDataEmb n) g) v x =
      if v 0 = x 0 then evalCliffordTGate g (fun i => v i.succ) (fun i => x i.succ) else 0 := by
  have hiff : ∀ i : Fin n,
      (∀ j : Fin (n + 1), j ≠ i.succ → v j = x j) ↔
      (v 0 = x 0 ∧ ∀ k : Fin n, k ≠ i → v k.succ = x k.succ) := fun i => by
    constructor
    · intro h
      refine ⟨h 0 (Fin.succ_ne_zero i).symm, fun k hk => h k.succ fun heq => hk (Fin.succ_injective n heq)⟩
    · rintro ⟨h0, hs⟩ j hj
      exact Fin.cases (fun _ => h0) (fun k hkj => hs k fun hk => hkj (congrArg Fin.succ hk)) j hj
  cases g with
  | H i =>
      simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, shiftDataEmb, Function.Embedding.coeFn_mk]
      by_cases h0 : v 0 = x 0 <;> by_cases hs : ∀ k : Fin n, k ≠ i → v k.succ = x k.succ
      · rw [ite_eq_left ((hiff i).mpr ⟨h0, hs⟩), ite_eq_left h0, ite_eq_left hs]
      · rw [ite_eq_right (fun h => hs ((hiff i).mp h).2), ite_eq_left h0, ite_eq_right hs]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
  | T i =>
      simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, shiftDataEmb, Function.Embedding.coeFn_mk]
      by_cases h0 : v 0 = x 0 <;> by_cases hs : ∀ k : Fin n, k ≠ i → v k.succ = x k.succ
      · rw [ite_eq_left ((hiff i).mpr ⟨h0, hs⟩), ite_eq_left h0, ite_eq_left hs]
      · rw [ite_eq_right (fun h => hs ((hiff i).mp h).2), ite_eq_left h0, ite_eq_right hs]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
  | Tdag i =>
      simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, shiftDataEmb, Function.Embedding.coeFn_mk]
      by_cases h0 : v 0 = x 0 <;> by_cases hs : ∀ k : Fin n, k ≠ i → v k.succ = x k.succ
      · rw [ite_eq_left ((hiff i).mpr ⟨h0, hs⟩), ite_eq_left h0, ite_eq_left hs]
      · rw [ite_eq_right (fun h => hs ((hiff i).mp h).2), ite_eq_left h0, ite_eq_right hs]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
      · rw [ite_eq_right (fun h => h0 ((hiff i).mp h).1), ite_eq_right h0]
  | CNOT c t hne =>
      simp only [embedCliffordTGate, evalCliffordTGate, cnotQubitGate, shiftDataEmb, Function.Embedding.coeFn_mk]
      by_cases h0 : v 0 = x 0
      · rw [ite_eq_left h0]
        by_cases hs : (∀ k : Fin n, k ≠ t → v k.succ = x k.succ) ∧
            v t.succ = if x c.succ = 1 then 1 - x t.succ else x t.succ
        · rw [ite_eq_left ⟨(hiff t).mpr ⟨h0, hs.1⟩, hs.2⟩, ite_eq_left hs]
        · rw [ite_eq_right (fun h => hs ⟨((hiff t).mp h.1).2, h.2⟩), ite_eq_right hs]
      · rw [ite_eq_right (fun h => h0 ((hiff t).mp h.1).1), ite_eq_right h0]

lemma shiftDataWord_apply {n : ℕ} (w : List (CliffordTGate n)) (v x : QubitVec (n + 1)) :
    evalCliffordTWord (shiftDataWord w) v x =
      if v 0 = x 0 then evalCliffordTWord w (fun i => v i.succ) (fun i => x i.succ) else 0 := by
  induction w generalizing v with
  | nil =>
      simp only [shiftDataWord, embedCliffordTWord, List.map_nil, evalCliffordTWord, Matrix.one_apply]
      by_cases h0 : v 0 = x 0
      · rw [ite_eq_left h0]
        by_cases hs : (fun i : Fin n => v i.succ) = (fun i : Fin n => x i.succ)
        · have hvx : v = x := funext (Fin.cases h0 (congrFun hs))
          rw [ite_eq_left hvx, ite_eq_left hs]
        · have hvx : v ≠ x := fun h => hs (funext fun i => congrFun h i.succ)
          rw [ite_eq_right hvx, ite_eq_right hs]
      · have hvx : v ≠ x := fun h => h0 (congrFun h 0)
        rw [ite_eq_right hvx, ite_eq_right h0]
  | cons g gs ih =>
      have hcons : shiftDataWord (g :: gs) = embedCliffordTGate (shiftDataEmb n) g :: shiftDataWord gs := rfl
      rw [hcons, evalCliffordTWord, evalCliffordTWord, Matrix.mul_apply, Matrix.mul_apply]
      have hterm : ∀ z : QubitVec (n + 1),
          evalCliffordTGate (embedCliffordTGate (shiftDataEmb n) g) v z *
            evalCliffordTWord (shiftDataWord gs) z x =
          (if v 0 = z 0 ∧ z 0 = x 0 then
            evalCliffordTGate g (fun i => v i.succ) (fun i => z i.succ) *
              evalCliffordTWord gs (fun i => z i.succ) (fun i => x i.succ)
          else 0) := by
        intro z
        rw [shiftDataGate_apply, ih z]
        by_cases h1 : v 0 = z 0 <;> by_cases h2 : z 0 = x 0 <;> simp [h1, h2]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (qubitProdEquiv n), Fintype.sum_prod_type]
      by_cases h0 : v 0 = x 0
      · rw [ite_eq_left h0]
        have hq : ∀ q : Qubit,
            ∑ y : QubitVec n,
              (if v 0 = (qubitProdEquiv n (q, y)) 0 ∧ (qubitProdEquiv n (q, y)) 0 = x 0 then
                evalCliffordTGate g (fun i => v i.succ) (fun i => (qubitProdEquiv n (q, y)) i.succ) *
                  evalCliffordTWord gs (fun i => (qubitProdEquiv n (q, y)) i.succ) (fun i => x i.succ)
              else 0) =
            if q = v 0 then
              ∑ y : QubitVec n, evalCliffordTGate g (fun i => v i.succ) y *
                evalCliffordTWord gs y (fun i => x i.succ)
            else 0 := by
          intro q
          simp only [qubitProdEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
          by_cases hqv : q = v 0
          · subst hqv; simp [h0]
          · have hne : ¬ (v 0 = q ∧ q = x 0) := fun h => hqv h.1.symm
            simp [hne, hqv]
        simp_rw [hq]
        simp
      · rw [ite_eq_right h0]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun y _ => ?_
        simp only [qubitProdEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
        have hne : ¬ (v 0 = q ∧ q = x 0) := fun h => h0 (h.1.trans h.2)
        simp [hne]

/-- Exact `(n + 1)`-qubit ancilla-free Clifford+T circuit realizing the reversed-shift flag
    isometry `revShiftFlagIso c P bl` on `|0⟩ ⊗ |y⟩` (`≤ 8n + 5` elementary gates, ZERO SK error). -/
def revShiftFlagWord {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) : List (CliffordTGate (n + 1)) :=
  flagYPrepWord bl.1 ++ shiftDataWord (pauliExpPi4Word (P bl.2) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)))

lemma revShiftFlagWord_length_le {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) :
    (revShiftFlagWord c P bl).length ≤ 8 * n + 5 := by
  unfold revShiftFlagWord
  rw [List.length_append, flagYPrepWord_length, shiftDataWord_length]
  have h := pauliExpPi4Word_length_le (P bl.2) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2))
  omega

/-- **Exact Clifford+T Realization of `revShiftFlagIso` (`revShiftFlagWord_realizes_iso`):**
    For EVERY `(b, l) : Bool × Fin T_H`, `revShiftFlagWord c P (b, l)` uses at most `8n + 5`
    elementary Clifford+T gates on `n + 1` qubits (ZERO ancillas beyond the 1 flag qubit) and
    realizes `revShiftFlagIso c P (b, l)` up to an exact global phase `e^{iφ}`! -/
theorem revShiftFlagWord_realizes_iso {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) :
    ∃ φ : ℝ, ∀ (v : QubitVec (n + 1)) (y : QubitVec n),
      Complex.exp (Complex.I * (φ : ℂ)) *
        evalCliffordTWord (revShiftFlagWord c P bl) v (Fin.cons 0 y) =
      revShiftFlagIso c P bl v y := by
  have hs : WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2) = 1 ∨
      WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2) = -1 := by
    have hb : WUP.LowerBounds.boolSign bl.1 = 1 ∨ WUP.LowerBounds.boolSign bl.1 = -1 := by
      cases bl.1 <;> simp [WUP.LowerBounds.boolSign]
    have hc : coeffSign (c bl.2) = 1 ∨ coeffSign (c bl.2) = -1 := by
      unfold coeffSign; split_ifs <;> simp
    rcases hb with h1 | h1 <;> rcases hc with h2 | h2 <;> simp [h1, h2]
  obtain ⟨φ, hφ⟩ := pauliExpPi4Word_spec (P bl.2) hs
  have hrev_eq : reversedShiftUnitary (pauliHerm (P bl.2)) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)) =
      revShiftUnit (c bl.2) (P bl.2) bl.1 := by
    unfold reversedShiftUnitary revShiftUnit
    congr 1; ring
  rw [hrev_eq] at hφ
  refine ⟨φ, fun v y => ?_⟩
  unfold revShiftFlagWord
  rw [evalCliffordTWord_append, Matrix.mul_apply]
  have hterm : ∀ x : QubitVec (n + 1),
      evalCliffordTWord (flagYPrepWord bl.1) v x *
        evalCliffordTWord (shiftDataWord (pauliExpPi4Word (P bl.2)
          (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)))) x (Fin.cons 0 y) =
      if x = Fin.cons 0 (fun i => v i.succ) then
        (if bl.1 then ketNegY else ketPosY).vec (v 0) *
          evalCliffordTWord (pauliExpPi4Word (P bl.2) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)))
            (fun i => v i.succ) y
      else 0 := by
    intro x
    rw [shiftDataWord_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hx0 : x 0 = 0
    · rw [ite_eq_left hx0]
      have hx_cons : x = Fin.cons 0 (fun i => x i.succ) := funext (Fin.cases hx0 fun _ => rfl)
      conv_lhs => rw [hx_cons]
      rw [flagYPrepWord_apply_zero]
      by_cases hxs : (fun i : Fin n => v i.succ) = (fun i : Fin n => x i.succ)
      · have hxeq : x = Fin.cons 0 (fun i => v i.succ) := by rw [hx_cons, hxs]
        rw [ite_eq_left hxs, ite_eq_left hxeq]
        simp only [Fin.cons_succ, ← hxs]
      · have hxne : x ≠ Fin.cons 0 (fun i => v i.succ) := fun h => hxs (funext fun i => by
          have := congrFun h i.succ; simpa using this.symm)
        rw [ite_eq_right hxs, zero_mul, ite_eq_right hxne]
    · have hxne : x ≠ Fin.cons 0 (fun i => v i.succ) := fun h => hx0 (by simpa using congrFun h 0)
      rw [ite_eq_right hx0, mul_zero, ite_eq_right hxne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hentry := congrFun₂ hφ (fun i => v i.succ) y
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry
  rw [show Complex.exp (Complex.I * (φ : ℂ)) *
        ((if bl.1 then ketNegY else ketPosY).vec (v 0) *
          evalCliffordTWord (pauliExpPi4Word (P bl.2) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)))
            (fun i => v i.succ) y) =
      (if bl.1 then ketNegY else ketPosY).vec (v 0) *
        (Complex.exp (Complex.I * (φ : ℂ)) *
          evalCliffordTWord (pauliExpPi4Word (P bl.2) (WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2)))
            (fun i => v i.succ) y) by ring,
    hentry]
  rfl

end ReversedShiftFlagClifford

/-! ## Section 2: Costed Isometry-Mixture Pullback & Dyadic Weight TV Perturbation -/

section CostedPullback

/-- Exact costed pullback of a `CostedBatchProtocol` on `d₂` through a convex mixture of
    isometries `Φ(ρ) = ∑ α, p(α) K_α ρ K_α†`, charging `k * prepGatesPerCopy` elementary gates
    and `k * prepBitOpsPerCopy` dyadic sampling bit-ops per `k`-copy step plus `postBitOps` at halt. -/
def costedPullbackProtocol {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (prepGatesPerCopy prepBitOpsPerCopy postBitOps : ℕ) :
    CostedBatchProtocol d₂ Out₁ B → CostedBatchProtocol d₁ Out₂ B
  | .halt out b q => .halt (fOut out) (b + postBitOps) q
  | .step k hk m hm Λ g o b q next =>
      .step k hk m hm (pullbackPOVM p K hK Λ)
        (g + k * prepGatesPerCopy) o (b + k * prepBitOpsPerCopy) q
        (fun y => costedPullbackProtocol p K hK fOut prepGatesPerCopy prepBitOpsPerCopy postBitOps (next y))

lemma costedPullbackProtocol_toProtocol {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (prepG prepB postB : ℕ) :
    ∀ P : CostedBatchProtocol d₂ Out₁ B,
      (costedPullbackProtocol p K hK fOut prepG prepB postB P).toProtocol =
        pullbackProtocol p K hK fOut P.toProtocol
  | .halt _ _ _ => rfl
  | .step k hk m hm Λ _ _ _ _ next => by
      change AdaptiveBatchProtocol.step k hk m hm (pullbackPOVM p K hK Λ)
        (fun y => (costedPullbackProtocol p K hK fOut prepG prepB postB (next y)).toProtocol) =
        AdaptiveBatchProtocol.step k hk m hm (pullbackPOVM p K hK Λ)
          (fun y => pullbackProtocol p K hK fOut (next y).toProtocol)
      congr 1; funext y
      exact costedPullbackProtocol_toProtocol p K hK fOut prepG prepB postB (next y)

lemma costedPullbackProtocol_counters {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (prepG prepB postB : ℕ) :
    ∀ (P : CostedBatchProtocol d₂ Out₁ B)
      (τ : (costedPullbackProtocol p K hK fOut prepG prepB postB P).Transcript),
      ∃ τ₀ : P.Transcript,
        CostedBatchProtocol.transcriptCopies τ = CostedBatchProtocol.transcriptCopies τ₀ ∧
        CostedBatchProtocol.transcriptPeakQubits τ = CostedBatchProtocol.transcriptPeakQubits τ₀ ∧
        CostedBatchProtocol.transcriptOracleCalls τ = CostedBatchProtocol.transcriptOracleCalls τ₀ ∧
        CostedBatchProtocol.transcriptWork τ =
          CostedBatchProtocol.transcriptWork τ₀ +
            CostedBatchProtocol.transcriptCopies τ₀ * (prepG + prepB) + postB
  | .halt _ b q, PUnit.unit => ⟨PUnit.unit, rfl, rfl, rfl, by
      change (0 + 0 + (b + postB)) = (0 + 0 + b) + 0 * (prepG + prepB) + postB
      omega⟩
  | .step k _ _ _ _ g o b q next, ⟨y, t⟩ => by
      obtain ⟨t₀, hcop, hpk, hor, hwk⟩ :=
        costedPullbackProtocol_counters p K hK fOut prepG prepB postB (next y) t
      refine ⟨⟨y, t₀⟩, ?_, ?_, ?_, ?_⟩
      · change k + CostedBatchProtocol.transcriptCopies t = k + CostedBatchProtocol.transcriptCopies t₀
        rw [hcop]
      · change max q (CostedBatchProtocol.transcriptPeakQubits t) =
          max q (CostedBatchProtocol.transcriptPeakQubits t₀)
        rw [hpk]
      · change o + CostedBatchProtocol.transcriptOracleCalls t = o + CostedBatchProtocol.transcriptOracleCalls t₀
        rw [hor]
      · unfold CostedBatchProtocol.transcriptWork at hwk ⊢
        change (g + k * prepG + CostedBatchProtocol.transcriptGates t) +
            (o + CostedBatchProtocol.transcriptOracleCalls t) +
            (b + k * prepB + CostedBatchProtocol.transcriptBitOps t) =
          (g + CostedBatchProtocol.transcriptGates t₀ +
            (o + CostedBatchProtocol.transcriptOracleCalls t₀) +
            (b + CostedBatchProtocol.transcriptBitOps t₀)) +
          (k + CostedBatchProtocol.transcriptCopies t₀) * (prepG + prepB) + postB
        have hmul : (k + CostedBatchProtocol.transcriptCopies t₀) * (prepG + prepB) =
            k * prepG + k * prepB + CostedBatchProtocol.transcriptCopies t₀ * (prepG + prepB) := by ring
        omega

lemma isoMixtureState_eq_mixMState {ι d₁ d₂ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (ρ : MState d₁) :
    isoMixtureState p K hK ρ =
      mixMState p (fun α => isoMixtureState (ProbDistribution.constant α) K hK ρ) := by
  apply MState.ext_m
  ext x y
  change (isoMixtureMat p K ρ) x y =
    (mixMState p (fun α => isoMixtureState (ProbDistribution.constant α) K hK ρ)).m x y
  simp only [mixMState_m, isoMixtureMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  change (K α * ρ.m * (K α)ᴴ) x y =
    (∑ β : ι, ((ProbDistribution.constant α β : ℝ) : ℂ) • (K β * ρ.m * (K β)ᴴ)) x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ProbDistribution.constant]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ α))

/-- Exact total-variation stability of `pullbackProtocol` under replacing ideal mixture weights
    `p₂` by dyadic weights `p₁`: error is at most `N_max * tvDist p₁ p₂`. -/
lemma pullbackProtocol_weight_perturb_le {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] {B N_max : ℕ}
    (p₁ p₂ : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (P : AdaptiveBatchProtocol d₂ Out₁ B)
    (hcap : ∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ N_max)
    (ρ : MState d₁) (E : Out₂ → Prop) [DecidablePred E] :
    |protocolEventProb (pullbackProtocol p₁ K hK fOut P) ρ E -
     protocolEventProb (pullbackProtocol p₂ K hK fOut P) ρ E| ≤
      (N_max : ℝ) * tvDist p₁ p₂ := by
  rw [pullbackProtocol_event_prob, pullbackProtocol_event_prob,
    isoMixtureState_eq_mixMState p₁, isoMixtureState_eq_mixMState p₂]
  unfold protocolEventProb
  exact (abs_event_diff_le_tvDist _ _ _).trans
    (protocol_transcriptLaw_mixMState_tvDist_le P p₁ p₂
      (fun α => isoMixtureState (ProbDistribution.constant α) K hK ρ) hcap)

lemma gradDir_eq_gradVal {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ρ : MState d) (Q : HermitianMat d ℂ) :
    gradDir H ρ Q = gradVal H ρ Q := by
  unfold gradDir gradVal
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, MState.mat_M, hermCommutator_mat, Matrix.mul_smul]

end CostedPullback

/-! ## Section 3: Unconditional Compiled Table 3 Row 3 (`table3_row3_large_batch_compiled`) -/

section Row3Compiled

private lemma row3_log_bounds {n M : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hM_le : M ≤ 2 * (2 * n) ^ 4) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    paperLog (M : ℝ) ≤ 9 * paperLog (n : ℝ) ∧
    paperLog ((M : ℝ) / (δ / 2)) ≤ 10 * paperLog ((n : ℝ) / δ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_r : (M : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 : (M : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 4 := by exact_mod_cast hM_le
    linarith only [h1, show 2 * (2 * (n : ℝ)) ^ 4 = 32 * (n : ℝ) ^ 4 by ring]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog32 : paperLog 32 = 5 := by
    rw [paperLog_eq_logb (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog64 : paperLog 64 = 6 := by
    rw [paperLog_eq_logb (by norm_num), show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hpln_ge1 : (1 : ℝ) ≤ paperLog (n : ℝ) := paperLog_ge_one _
  have hplM : paperLog (M : ℝ) ≤ 9 * paperLog (n : ℝ) := by
    have h1 := paperLog_mono hM_pos hM_r
    have h2 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 32) (one_le_pow₀ hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4)
    have h3 : paperLog ((n : ℝ) ^ 4) ≤ 4 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le hn_ge1 4
    linarith only [h1, h2, h3, hlog32, hpln_ge1]
  have hplMd : paperLog ((M : ℝ) / (δ / 2)) ≤ 10 * paperLog ((n : ℝ) / δ) := by
    have hdiv_le : (M : ℝ) / (δ / 2) ≤ (64 * (n : ℝ) ^ 3) * ((n : ℝ) / δ) := by
      have hrew : (64 * (n : ℝ) ^ 3) * ((n : ℝ) / δ) = (32 * (n : ℝ) ^ 4) / (δ / 2) := by
        field_simp [hδ0.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hM_r (div_nonneg hδ0.le zero_le_two)
    have h1 := paperLog_mono (div_pos hM_pos (div_pos hδ0 zero_lt_two)) hdiv_le
    have h64n3 : (1 : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
      linarith
    have hnd : (1 : ℝ) ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have h2 := paperLog_mul_le h64n3 hnd
    have h3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 64) (one_le_pow₀ hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3)
    have h4 : paperLog ((n : ℝ) ^ 3) ≤ 3 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le hn_ge1 3
    have hmono_n : paperLog (n : ℝ) ≤ paperLog ((n : ℝ) / δ) :=
      paperLog_mono (by linarith) (by rw [le_div_iff₀ hδ0]; nlinarith only [hn2, hδ0, hδ1])
    have hplnd_ge1 : (1 : ℝ) ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    linarith only [h1, h2, h3, h4, hlog64, hmono_n, hplnd_ge1]
  exact ⟨hplM, hplMd⟩

private lemma row3_dyadic_slack_and_bits {T_H N_max : ℕ} {δ X C_copy : ℝ}
    (p : ProbDistribution (Bool × Fin T_H))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN_pos : 0 < C_copy)
    (hX_ge1 : 1 ≤ X) (hTH_le_X : (T_H : ℝ) ≤ X) (hpld_le_X : paperLog (1 / δ) ≤ X)
    (hN_X7 : (N_max : ℝ) ≤ 48 * C_copy * X ^ 7) :
    ∃ (pBits : ℕ) (pDyad : ProbDistribution (Bool × Fin T_H)),
      (∀ bl, ∃ k : ℕ, (pDyad bl : ℝ) = (k : ℝ) / (2 : ℝ) ^ pBits) ∧
      (N_max : ℝ) * tvDist pDyad p ≤ δ / 2 ∧
      (pBits : ℝ) ≤ 100 * (C_copy + 1) * X := by
  let pBits : ℕ := Nat.clog 2 (Nat.ceil (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ)) + 1
  let pDyad : ProbDistribution (Bool × Fin T_H) := dyadicRoundDist p pBits
  refine ⟨pBits, pDyad, fun bl => let ⟨k, _, hk⟩ := dyadicRoundDist_is_dyadic p pBits bl; ⟨k, hk⟩, ?_, ?_⟩
  · have hcard : (Fintype.card (Bool × Fin T_H) : ℝ) = 2 * (T_H : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have h1 := dyadicRoundDist_tvDist_le p pBits
    rw [hcard] at h1
    have hpow_ge : 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ ≤ (2 : ℝ) ^ pBits := by
      set A : ℝ := 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ
      have hA_le_c : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hc_le_2 : (Nat.ceil A : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil A)) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil A)
      have h2_le : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil A)) ≤ (2 : ℝ) ^ pBits := by
        dsimp only [pBits]; rw [pow_succ]; linarith [pow_nonneg (zero_le_two (α := ℝ)) (Nat.clog 2 (Nat.ceil A))]
      linarith only [hA_le_c, hc_le_2, h2_le]
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ pBits := pow_pos zero_lt_two pBits
    have hinv_le : (2 : ℝ) ^ (-(pBits : ℝ)) ≤ δ / (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div, div_le_div_iff₀ h2p_pos (by positivity)]
      rw [one_mul]
      have hmul := mul_le_mul_of_nonneg_left hpow_ge hδ0.le
      have hsimp : δ * (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ) =
          2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) := mul_div_cancel₀ _ hδ0.ne'
      linarith only [hmul, hsimp]
    calc (N_max : ℝ) * tvDist pDyad p
        ≤ (N_max : ℝ) * ((2 * (T_H : ℝ)) * (2 : ℝ) ^ (-(pBits : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N_max)
      _ ≤ ((N_max : ℝ) + 1) * ((2 * (T_H : ℝ) + 1) * (δ / (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1)))) := by
          apply mul_le_mul (by linarith)
            (mul_le_mul (by linarith) hinv_le (Real.rpow_nonneg zero_le_two _) (by positivity))
            (by positivity) (by positivity)
      _ = δ / 2 := by
          have h1ne : (N_max : ℝ) + 1 ≠ 0 := by positivity
          have h2ne : 2 * (T_H : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1ne, h2ne]
  · dsimp only [pBits]
    rw [Nat.cast_add, Nat.cast_one]
    set A : ℝ := 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ
    have hA_ge2 : (2 : ℝ) ≤ A := by
      dsimp only [A]; rw [le_div_iff₀ hδ0]
      have h1 : (1 : ℝ) ≤ ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) N_max, Nat.cast_nonneg (α := ℝ) T_H]
      nlinarith only [h1, hδ0, hδ1]
    have hceil_le : (Nat.ceil A : ℝ) ≤ 600 * (C_copy + 1) * X ^ 8 * (1 / δ) := by
      have h1 : (Nat.ceil A : ℝ) ≤ 2 * A := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ A), hA_ge2]
      have hN1 : (N_max : ℝ) + 1 ≤ 49 * (C_copy + 1) * X ^ 7 := by
        have h1X7 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ hX_ge1
        nlinarith only [hN_X7, h1X7, hCN_pos]
      have hT1 : 2 * (T_H : ℝ) + 1 ≤ 3 * X := by linarith only [hTH_le_X, hX_ge1]
      have hA_le : A ≤ 294 * (C_copy + 1) * X ^ 8 * (1 / δ) := by
        dsimp only [A]; rw [div_eq_mul_inv, one_div]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hN1 zero_le_two) hT1
          (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hδ0.le)
        linarith only [hm2, show 2 * (49 * (C_copy + 1) * X ^ 7) * (3 * X) * δ⁻¹ =
          294 * (C_copy + 1) * X ^ 8 * δ⁻¹ by ring]
      linarith only [h1, hA_le, show 2 * (294 * (C_copy + 1) * X ^ 8 * (1 / δ)) =
        588 * (C_copy + 1) * X ^ 8 * (1 / δ) by ring,
        show 0 ≤ (C_copy + 1) * X ^ 8 * (1 / δ) by positivity]
    have hclog := nat_clog2_le_paperLog_add_one (Nat.ceil A)
    have hmono := paperLog_mono (lt_of_lt_of_le (by linarith : (0 : ℝ) < 2) (hA_ge2.trans (Nat.le_ceil A))) hceil_le
    have h1X8 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX_ge1
    have hC1 : (1 : ℝ) ≤ C_copy + 1 := by linarith
    have h600 : (1 : ℝ) ≤ 600 * (C_copy + 1) * X ^ 8 := by nlinarith only [hC1, h1X8]
    have hm1 := paperLog_mul_le h600 (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
    have hm2 := paperLog_mul_le (by nlinarith only [hC1] : (1 : ℝ) ≤ 600 * (C_copy + 1)) h1X8
    have hm3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 600) hC1
    have hlog600 : paperLog 600 ≤ 10 := by
      have h1 := paperLog_mono (by norm_num : (0 : ℝ) < 600) (by norm_num : (600 : ℝ) ≤ 1024)
      have h2 : paperLog 1024 = 10 := by
        rw [paperLog_eq_logb (by norm_num), show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith only [h1, h2]
    have hplC := paperLog_le_two_mul hC1
    have hplX8 : paperLog (X ^ 8) ≤ 8 * paperLog X := by simpa using paperLog_pow_le hX_ge1 8
    have hplX := paperLog_le_two_mul hX_ge1
    have hC_le_CX : C_copy + 1 ≤ (C_copy + 1) * X := by nlinarith only [hC1, hX_ge1]
    have hX_le_CX : X ≤ (C_copy + 1) * X := by nlinarith only [hC1, hX_ge1]
    linarith only [hclog, hmono, hm1, hm2, hm3, hlog600, hplC, hplX8, hplX, hpld_le_X, hC_le_CX, hX_le_CX, hX_ge1]

private lemma row3_peak_qubits_le {n M pk : ℕ} {η L X : ℝ}
    (hM1 : 1 ≤ M) (hL_pos : 0 < L) (hη_eq : η = 1 / (4 * L))
    (hX_ge1 : 1 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hL_le_X : L ≤ X)
    (hM_X4 : (M : ℝ) ≤ 32 * X ^ 4) (hplM_18X : paperLog (M : ℝ) ≤ 18 * X)
    (hpk0 : (pk : ℝ) ≤ WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
      (((1 : ℕ) : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 +
        ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2)) :
    (pk : ℝ) ≤ (max 1 WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) * 10 ^ 8) * X ^ 7 := by
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by rw [hη_eq]; field_simp [hL_pos.ne']; ring
  have hQ_le : WUP.GeneralTomography.retainedStageQubitConst ≤
      max 1 WUP.GeneralTomography.retainedStageQubitConst := le_max_right _ _
  have h1_X7 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ hX_ge1
  have hplMη_le : paperLog ((M : ℝ) / η) ≤ 18 * X := by
    have hdiv : (M : ℝ) / η = 4 * L * (M : ℝ) := by rw [hη_eq]; field_simp [hL_pos.ne']
    rw [hdiv]
    have h128 : 4 * L * (M : ℝ) ≤ 128 * X ^ 5 := by
      have hm := mul_le_mul_of_nonneg_left hM_X4 (by positivity : (0 : ℝ) ≤ 4 * L)
      have hm2 := mul_le_mul_of_nonneg_right hL_le_X (show (0 : ℝ) ≤ 128 * X ^ 4 by positivity)
      linarith only [hm, hm2, show 4 * L * (32 * X ^ 4) = L * (128 * X ^ 4) by ring,
        show X * (128 * X ^ 4) = 128 * X ^ 5 by ring]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hmono := paperLog_mono (by positivity) h128
    have hmul := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 128) (one_le_pow₀ hX_ge1 : (1 : ℝ) ≤ X ^ 5)
    have hlog128 : paperLog 128 = 7 := by
      rw [paperLog_eq_logb (by norm_num), show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h5 : paperLog (X ^ 5) ≤ 5 * paperLog X := by simpa using paperLog_pow_le hX_ge1 5
    have hX2 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, hmul, hlog128, h5, hX2, hX_ge1]
  have hterm_M : (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 ≤ 10368 * X ^ 7 := by
    have hsq : (paperLog ((M : ℝ) / η)) ^ 2 ≤ (18 * X) ^ 2 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplMη_le 2
    have hm := mul_le_mul hM_X4 hsq (sq_nonneg _) (by positivity)
    have hX67 : X ^ 6 ≤ X ^ 7 := by
      have : X ^ 7 = X ^ 6 * X := by ring
      nlinarith only [this, hX_ge1, pow_nonneg hX_nn 6]
    linarith only [hm, hX67, show (32 * X ^ 4) * (18 * X) ^ 2 = 10368 * X ^ 6 by ring]
  have hterm_n : ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ 4 * 10 ^ 6 * X ^ 7 := by
    rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (18 * X) ^ 4 := pow_le_pow_left₀ (paperLog_pos _).le hplM_18X 4
    have hL2 : 16 * L ^ 2 ≤ 16 * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_X 2) (by norm_num)
    have hm1 := mul_le_mul hn1_le hpow4 (pow_nonneg (paperLog_pos _).le 4) (by positivity)
    have hm2 := mul_le_mul hm1 hL2 (by positivity) (by positivity)
    have hnn7 : 0 ≤ X ^ 7 := pow_nonneg hX_nn 7
    linarith only [hm2, hnn7,
      show (2 * X * (18 * X) ^ 4) * (16 * X ^ 2) = 3359232 * X ^ 7 by ring,
      show 4 * (10 : ℝ) ^ 6 * X ^ 7 = 4000000 * X ^ 7 by ring]
  have hinner : ((1 : ℕ) : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 +
      ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ 10 ^ 8 * X ^ 7 := by
    rw [Nat.cast_one]
    have hnn7 : 0 ≤ X ^ 7 := pow_nonneg hX_nn 7
    linarith only [h1_X7, hterm_M, hterm_n, hnn7]
  have hinner_nn : 0 ≤ ((1 : ℕ) : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 +
      ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := by
    have : (0 : ℝ) ≤ (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 := by positivity
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := by positivity
    linarith
  have hcomb := mul_le_mul
    (mul_le_mul_of_nonneg_right hQ_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ)))
    hinner hinner_nn (by
      have h1 : (0 : ℝ) ≤ max 1 WUP.GeneralTomography.retainedStageQubitConst := le_trans zero_le_one (le_max_left _ _)
      positivity)
  calc (pk : ℝ)
      ≤ WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
          (((1 : ℕ) : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / η)) ^ 2 +
            ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2) := hpk0
    _ ≤ max 1 WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) * (10 ^ 8 * X ^ 7) := hcomb
    _ = (max 1 WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) * 10 ^ 8) * X ^ 7 := by ring

private lemma row3_work_partA_le {n M wk0 : ℕ} {η L δ X : ℝ}
    (hL_pos : 0 < L) (hη_eq : η = 1 / (4 * L))
    (hX_ge4 : 4 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hL_le_X : L ≤ X)
    (hM_X4 : (M : ℝ) ≤ 32 * X ^ 4) (hplMd_30X : paperLog ((M : ℝ) / (δ / 2)) ≤ 30 * X)
    (hw0 : (wk0 : ℝ) ≤ WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
      (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) *
      (paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
      ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
        (solovayKitaevInstance.polyDeg + 14)) :
    let C_W_base : ℝ := max 1 WUP.GeneralTomography.retainedStageWorkConst *
      max 1 solovayKitaevInstance.constC * (16800 : ℝ) ^ solovayKitaevInstance.polyDeg *
      (2 : ℝ) ^ (196 : ℕ)
    (wk0 : ℝ) ≤ C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * 10 ^ 10 *
      X ^ (solovayKitaevInstance.polyDeg + 26) := by
  intro C_W_base
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by rw [hη_eq]; field_simp [hL_pos.ne']; ring
  have hplMd3 : (paperLog ((M : ℝ) / (δ / 2))) ^ 3 ≤ 27000 * X ^ 3 := by
    have h := pow_le_pow_left₀ (paperLog_pos _).le hplMd_30X 3
    linarith only [h, show (30 * X) ^ 3 = 27000 * X ^ 3 by ring]
  have hM2η : (M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η ≤ 4096 * X ^ 9 := by
    have hrew : (M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η = 4 * L * (M : ℝ) ^ 2 := by
      rw [hη_eq]; push_cast; field_simp [hL_pos.ne']
    rw [hrew]
    have hM2 : (M : ℝ) ^ 2 ≤ (32 * X ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_X4 2
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL_le_X (by norm_num : (0 : ℝ) ≤ 4)) hM2
      (sq_nonneg _) (by positivity)
    linarith only [hm, show (4 * X) * (32 * X ^ 4) ^ 2 = 4096 * X ^ 9 by ring]
  have hMnη2 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2 ≤ 1024 * X ^ 9 := by
    rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
    have hL2 : 16 * L ^ 2 ≤ 16 * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_X 2) (by norm_num)
    have hm1 := mul_le_mul hM_X4 hn1 (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hL2 (by positivity) (by positivity)
    have hX79 : X ^ 7 ≤ X ^ 9 := by
      have : X ^ 9 = X ^ 7 * X ^ 2 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 2), pow_nonneg hX_nn 7]
    linarith only [hm2, hX79, show (32 * X ^ 4 * (2 * X)) * (16 * X ^ 2) = 1024 * X ^ 7 by ring]
  have hLgate_le : paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η)) ≤ 20 * X := by
    have harg : max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η) ≤ 256 * X ^ 6 := by
      apply max_le
      · have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ hX_ge1
        linarith
      · have hrew : (M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η =
            4 * L * (M : ℝ) * ((n + 2 : ℕ) : ℝ) := by
          rw [hη_eq]; push_cast; field_simp [hL_pos.ne']; ring
        rw [hrew]
        have hn2X : ((n + 2 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge4]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_le_X (by norm_num : (0 : ℝ) ≤ 4)) hM_X4
          (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul hm1 hn2X (Nat.cast_nonneg _) (by positivity)
        linarith only [hm2, show (4 * X * (32 * X ^ 4)) * (2 * X) = 256 * X ^ 6 by ring]
    have hmono := paperLog_mono (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) harg
    have hmul := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 256) (one_le_pow₀ hX_ge1 : (1 : ℝ) ≤ X ^ 6)
    have hlog256 : paperLog 256 = 8 := by
      rw [paperLog_eq_logb (by norm_num), show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h6 : paperLog (X ^ 6) ≤ 6 * paperLog X := by simpa using paperLog_pow_le hX_ge1 6
    have hX2 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, hmul, hlog256, h6, hX2, hX_ge1]
  have hLgate_pow : (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
        (solovayKitaevInstance.polyDeg + 14) ≤
      (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * X ^ (solovayKitaevInstance.polyDeg + 14) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (paperLog_pos _).le hLgate_le _
  have hC_le : WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
        (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) ≤ C_W_base := by
    dsimp only [C_W_base]
    have h1 : WUP.GeneralTomography.retainedStageWorkConst ≤ max 1 WUP.GeneralTomography.retainedStageWorkConst :=
      le_max_right _ _
    have h2 : (0 : ℝ) ≤ max 1 solovayKitaevInstance.constC *
        (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) := by
      have : (0 : ℝ) ≤ max 1 solovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
      positivity
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith only [this,
      show WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
          (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) =
        WUP.GeneralTomography.retainedStageWorkConst * (max 1 solovayKitaevInstance.constC *
          (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ)) by ring,
      show max 1 WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
          (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) =
        max 1 WUP.GeneralTomography.retainedStageWorkConst * (max 1 solovayKitaevInstance.constC *
          (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ)) by ring]
  have hC_W_nn : 0 ≤ C_W_base := by
    dsimp only [C_W_base]
    have : (0 : ℝ) ≤ max 1 WUP.GeneralTomography.retainedStageWorkConst := le_trans zero_le_one (le_max_left _ _)
    have : (0 : ℝ) ≤ max 1 solovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hprod1 : (paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
        ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
          (solovayKitaevInstance.polyDeg + 14) ≤
      (27000 * 5120 : ℝ) * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
        X ^ (solovayKitaevInstance.polyDeg + 26) := by
    have hmid : (M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2 ≤ 5120 * X ^ 9 := by
      linarith only [hM2η, hMnη2]
    have hm1 := mul_le_mul hplMd3 hmid (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hLgate_pow (pow_nonneg (paperLog_pos _).le _) (by positivity)
    have hpow_eq : X ^ 3 * X ^ 9 * X ^ (solovayKitaevInstance.polyDeg + 14) =
        X ^ (solovayKitaevInstance.polyDeg + 26) := by
      rw [← pow_add, ← pow_add,
        show 3 + 9 + (solovayKitaevInstance.polyDeg + 14) = solovayKitaevInstance.polyDeg + 26 by omega]
    calc _ ≤ (27000 * X ^ 3 * (5120 * X ^ 9)) *
            ((20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * X ^ (solovayKitaevInstance.polyDeg + 14)) := hm2
      _ = (27000 * 5120 : ℝ) * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
            (X ^ 3 * X ^ 9 * X ^ (solovayKitaevInstance.polyDeg + 14)) := by ring
      _ = _ := by rw [hpow_eq]
  have hprod1_nn : 0 ≤ (paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
        ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
          (solovayKitaevInstance.polyDeg + 14) := by
    have h1 : 0 ≤ (paperLog ((M : ℝ) / (δ / 2))) ^ 3 := pow_nonneg (paperLog_pos _).le 3
    have h2 : 0 ≤ (M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2 := by
      have : 0 < η := by rw [hη_eq]; positivity
      positivity
    have h3 : 0 ≤ (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
        (solovayKitaevInstance.polyDeg + 14) := pow_nonneg (paperLog_pos _).le _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hfull := mul_le_mul hC_le hprod1 hprod1_nn hC_W_nn
  have hnnW : 0 ≤ C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
      X ^ (solovayKitaevInstance.polyDeg + 26) :=
    mul_nonneg (mul_nonneg hC_W_nn (by positivity)) (pow_nonneg hX_nn _)
  calc (wk0 : ℝ)
      ≤ (WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
          (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ)) *
        ((paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
          ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
            (solovayKitaevInstance.polyDeg + 14)) := by
        linarith only [hw0,
          show WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
              (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) *
              (paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
              ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
                (solovayKitaevInstance.polyDeg + 14) =
            (WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
              (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ)) *
            ((paperLog ((M : ℝ) / (δ / 2))) ^ 3 *
              ((M : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / η))) ^
                (solovayKitaevInstance.polyDeg + 14)) by ring]
    _ ≤ C_W_base * ((27000 * 5120 : ℝ) * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
          X ^ (solovayKitaevInstance.polyDeg + 26)) := hfull
    _ ≤ C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * 10 ^ 10 *
          X ^ (solovayKitaevInstance.polyDeg + 26) := by
        linarith only [hnnW,
          show C_W_base * ((27000 * 5120 : ℝ) * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
              X ^ (solovayKitaevInstance.polyDeg + 26)) =
            (27000 * 5120 : ℝ) * (C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
              X ^ (solovayKitaevInstance.polyDeg + 26)) by ring,
          show C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * 10 ^ 10 *
              X ^ (solovayKitaevInstance.polyDeg + 26) =
            (10 ^ 10 : ℝ) * (C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) *
              X ^ (solovayKitaevInstance.polyDeg + 26)) by ring]

private lemma row3_work_partB_le {n T_H pBits cop D_work : ℕ} {X C_copy : ℝ}
    (hD : 9 ≤ D_work) (hCN_pos : 0 < C_copy) (hX_ge1 : 1 ≤ X)
    (hn_le_X : (n : ℝ) ≤ X) (hTH_le_X : (T_H : ℝ) ≤ X)
    (hpBits_le : (pBits : ℝ) ≤ 100 * (C_copy + 1) * X)
    (hcop_X7 : (cop : ℝ) ≤ 48 * (C_copy + 1) * X ^ 7) :
    (cop : ℝ) * (((8 * n + 5 : ℕ) : ℝ) + ((16 * (2 * T_H + 1) * (pBits + 1) : ℕ) : ℝ)) +
        ((64 * (2 * n) ^ 4 : ℕ) : ℝ) ≤
      (C_copy + 1) ^ 2 * 10 ^ 10 * X ^ D_work := by
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hprep_le : ((8 * n + 5 : ℕ) : ℝ) + ((16 * (2 * T_H + 1) * (pBits + 1) : ℕ) : ℝ) ≤
      5000 * (C_copy + 1) * X ^ 2 := by
    push_cast
    have h1 : 8 * (n : ℝ) + 5 ≤ 13 * X := by linarith only [hn_le_X, hX_ge1]
    have h2 : 2 * (T_H : ℝ) + 1 ≤ 3 * X := by linarith only [hTH_le_X, hX_ge1]
    have h3 : (pBits : ℝ) + 1 ≤ 101 * (C_copy + 1) * X := by
      have : (1 : ℝ) ≤ (C_copy + 1) * X := by nlinarith only [hCN_pos, hX_ge1]
      linarith only [hpBits_le, this]
    have hm := mul_le_mul h2 h3 (by positivity) (by positivity)
    have h13 : 13 * X ≤ 13 * (C_copy + 1) * X ^ 2 := by
      have : X ≤ (C_copy + 1) * X ^ 2 := by
        have h12 : X ≤ X ^ 2 := by nlinarith only [hX_ge1]
        nlinarith only [h12, hCN_pos, hX_ge1]
      linarith only [this]
    have hnn2 : 0 ≤ (C_copy + 1) * X ^ 2 := by positivity
    linarith only [h1, hm, h13, hnn2,
      show 16 * (3 * X * (101 * (C_copy + 1) * X)) = 4848 * ((C_copy + 1) * X ^ 2) by ring]
  have hpost_le : ((64 * (2 * n) ^ 4 : ℕ) : ℝ) ≤ 1024 * X ^ 4 := by
    push_cast
    have hn4 : (n : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 4
    linarith only [hn4, show 64 * (2 * (n : ℝ)) ^ 4 = 1024 * (n : ℝ) ^ 4 by ring]
  have hX9_D : X ^ 9 ≤ X ^ D_work := pow_le_pow_right₀ hX_ge1 hD
  have hX4_D : X ^ 4 ≤ X ^ D_work := pow_le_pow_right₀ hX_ge1 (by omega)
  have hm := mul_le_mul hcop_X7 hprep_le (by positivity) (by positivity)
  have hC1sq : (1 : ℝ) ≤ (C_copy + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hpost_D : 1024 * X ^ 4 ≤ 1024 * (C_copy + 1) ^ 2 * X ^ D_work := by
    have h1 := mul_le_mul_of_nonneg_left hX4_D (by norm_num : (0 : ℝ) ≤ 1024)
    have h2 := mul_le_mul_of_nonneg_right hC1sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024) (pow_nonneg hX_nn D_work))
    linarith only [h1, h2]
  have hprod_D : (48 * (C_copy + 1) * X ^ 7) * (5000 * (C_copy + 1) * X ^ 2) ≤
      240000 * (C_copy + 1) ^ 2 * X ^ D_work := by
    have h1 := mul_le_mul_of_nonneg_left hX9_D (show (0 : ℝ) ≤ 240000 * (C_copy + 1) ^ 2 by positivity)
    linarith only [h1,
      show (48 * (C_copy + 1) * X ^ 7) * (5000 * (C_copy + 1) * X ^ 2) =
        240000 * (C_copy + 1) ^ 2 * X ^ 9 by ring]
  have hnnD : 0 ≤ (C_copy + 1) ^ 2 * X ^ D_work := mul_nonneg (sq_nonneg _) (pow_nonneg hX_nn D_work)
  linarith only [hm, hprod_D, hpost_le, hpost_D, hnnD]

private lemma row3_pauli_decomp {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    ∃ (cP : Fin (Fintype.card H.ι) → ℝ) (PP : Fin (Fintype.card H.ι) → PauliString n),
      (∑ k : Fin (Fintype.card H.ι), |cP k| = H.lambdaH) ∧
      (0 < ∑ k : Fin (Fintype.card H.ι), |cP k|) ∧
      ((0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
        ∑ k : Fin (Fintype.card H.ι), cP k • pauliHerm (PP k) = H.mat) := by
  classical
  have hH_terms : ∀ a : H.ι, ∃ (σ : ℝ) (P : PauliString n),
      (σ = 1 ∨ σ = -1) ∧ majoranaWord n (H.supp a) = (σ : ℂ) • pauliMat P :=
    fun a => majoranaWord_eq_sign_pauliMat n (H.supp a)
  choose σH PH hσH hWH using hH_terms
  let T_H := Fintype.card H.ι
  let eι : Fin T_H ≃ H.ι := (Fintype.equivFin H.ι).symm
  let cP : Fin T_H → ℝ := fun k => H.coeff (eι k) * σH (eι k)
  let PP : Fin T_H → PauliString n := fun k => PH (eι k)
  have hlam_eq : ∑ k : Fin T_H, |cP k| = H.lambdaH := by
    unfold cP FermionicObjective.lambdaH
    have habs : ∀ k : Fin T_H, |H.coeff (eι k) * σH (eι k)| = |H.coeff (eι k)| := fun k => by
      rw [abs_mul]; rcases hσH (eι k) with h1 | h1 <;> simp [h1]
    simp_rw [habs]
    exact Equiv.sum_comp eι (fun a => |H.coeff a|)
  have hlam_pos : 0 < ∑ k : Fin T_H, |cP k| := by rwa [hlam_eq]
  have hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ k : Fin T_H, cP k • pauliHerm (PP k) = H.mat := by
    rw [zero_smul, zero_add]
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum]
    simp only [FermionicObjective.mat, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      pauliHerm_mat, majoranaWordHerm_mat]
    rw [← Equiv.sum_comp eι (fun a => H.coeff a • majoranaWord n (H.supp a))]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext x y
    simp only [cP, PP, hWH (eι k), Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  exact ⟨cP, PP, hlam_eq, hlam_pos, hH_eq⟩

private def row3AllWords (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ : Finset (Fin (2 * n))).powersetCard 2 ∪
    (Finset.univ : Finset (Fin (2 * n))).powersetCard 4

private lemma row3_majorana_lifted_props {n : ℕ} (T : Finset (Fin (2 * n))) :
    let baseObs : HermitianMat (QubitVec n) ℂ := majoranaWordHerm n T
    let liftedObs : HermitianMat (QubitVec (n + 1)) ℂ := liftFlagHerm (negYFlagOp baseObs)
    let liftedBE : Matrix (QubitVec 0 × QubitVec (n + 1)) (QubitVec 0 × QubitVec (n + 1)) ℂ :=
      liftFlagBlockEnc (unitaryZeroAncBlockEnc baseObs.mat)
    ‖liftedObs.mat‖ ≤ 1 ∧
    liftedBE ∈ Matrix.unitaryGroup (QubitVec 0 × QubitVec (n + 1)) ℂ ∧
    zeroBlock liftedBE = liftedObs.mat := by
  intro baseObs liftedObs liftedBE
  have hbase_u : baseObs.mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, baseObs.H.eq]
    exact majoranaWord_sq_one n T
  have hnorm : ‖liftedObs.mat‖ ≤ 1 :=
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (unitary_l2_opNorm_le_one hbase_u)
  have hBE : IsBlockEncoding liftedBE liftedObs.mat 1 0 :=
    liftFlagBlockEnc_isBlockEncoding baseObs _
      (unitaryZeroAncBlockEnc_isBlockEncoding baseObs (majoranaWord_sq_one n T))
  refine ⟨hnorm, hBE.1, ?_⟩
  have h2 := hBE.2
  rw [Complex.ofReal_one, one_smul] at h2
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm

private lemma row3_allWords_lifted {n : ℕ} (hn : 2 ≤ n) :
    ∃ (allWords : Finset (Finset (Fin (2 * n)))) (M : ℕ) (eWords : Fin M ≃ allWords)
      (liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ)
      (liftedBE : Fin M → Matrix (QubitVec 0 × QubitVec (n + 1)) (QubitVec 0 × QubitVec (n + 1)) ℂ),
      1 ≤ M ∧ M ≤ 2 * (2 * n) ^ 4 ∧
      (∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords) ∧
      (∀ idx : Fin M, liftedObs idx = liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1))) ∧
      (∀ idx : Fin M, ‖(liftedObs idx).mat‖ ≤ 1) ∧
      (∀ idx : Fin M, liftedBE idx ∈ Matrix.unitaryGroup (QubitVec 0 × QubitVec (n + 1)) ℂ) ∧
      (∀ idx : Fin M, zeroBlock (liftedBE idx) = (liftedObs idx).mat) := by
  have hM1 : 1 ≤ (row3AllWords n).card := by
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n))) ∈ row3AllWords n := by
      apply Finset.mem_union_left
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)]
    exact Finset.card_pos.mpr ⟨_, hpair⟩
  have hM_le : (row3AllWords n).card ≤ 2 * (2 * n) ^ 4 := by
    have h2 : ((Finset.univ : Finset (Fin (2 * n))).powersetCard 2).card ≤ (2 * n) ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hc : (2 * n).choose 2 ≤ (2 * n) ^ 2 := Nat.choose_le_pow (2 * n) 2
      have hsq : (2 * n) ^ 2 ≤ (2 * n) ^ 4 := by
        have h1 : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
        calc (2 * n) ^ 2 = (2 * n) ^ 2 * 1 := by ring
          _ ≤ (2 * n) ^ 2 * (2 * n) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = (2 * n) ^ 4 := by ring
      omega
    have h4 : ((Finset.univ : Finset (Fin (2 * n))).powersetCard 4).card ≤ (2 * n) ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow (2 * n) 4
    exact (Finset.card_union_le _ _).trans (by omega)
  have hmem : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ row3AllWords n := by
    intro T hTcard
    rcases hTcard with h2 | h4
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
  let eWords : Fin (row3AllWords n).card ≃ row3AllWords n :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (row3AllWords n))).symm
  refine ⟨row3AllWords n, (row3AllWords n).card, eWords,
    fun idx => liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1)),
    fun idx => liftFlagBlockEnc (unitaryZeroAncBlockEnc (majoranaWordHerm n (eWords idx).1).mat),
    hM1, hM_le, hmem, fun _ => rfl,
    fun idx => (row3_majorana_lifted_props (eWords idx).1).1,
    fun idx => (row3_majorana_lifted_props (eWords idx).1).2.1,
    fun idx => (row3_majorana_lifted_props (eWords idx).1).2.2⟩

private lemma row3_accuracy_core {n M B_r N_max prepG prepB postB : ℕ} {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ η : ℝ} (hε : 0 < ε) (hη_eq : η = 1 / (4 * (H.lambdaH / ε)))
    (cP : Fin (Fintype.card H.ι) → ℝ) (PP : Fin (Fintype.card H.ι) → PauliString n)
    (hlam_eq : ∑ k : Fin (Fintype.card H.ι), |cP k| = H.lambdaH)
    (hlam_pos : 0 < ∑ k : Fin (Fintype.card H.ι), |cP k|)
    (hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ k : Fin (Fintype.card H.ι), cP k • pauliHerm (PP k) = H.mat)
    (allWords : Finset (Finset (Fin (2 * n)))) (eWords : Fin M ≃ allWords)
    (hallMem : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords)
    (liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ)
    (hlifted_eq : ∀ idx : Fin M, liftedObs idx = liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1)))
    (P_r : CostedBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) B_r)
    (hN_cap : ∀ τ₀ : P_r.toProtocol.Transcript, AdaptiveBatchProtocol.transcriptCopies τ₀ ≤ N_max)
    (pDyad : ProbDistribution (Bool × Fin (Fintype.card H.ι)))
    (htv_slack : (N_max : ℝ) * tvDist pDyad (revShiftJointDist cP hlam_pos) ≤ δ / 2)
    (hFail_raw : ∀ σ : MState (QubitVec (n + 1)),
      probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => ∃ i : Fin M, η < |CostedBatchProtocol.transcriptOut τ i - σ.exp_val (liftedObs i)|) ≤ δ / 2)
    (ρ : MState (QubitVec n)) :
    let wordEst : (Fin M → ℝ) → Finset (Fin (2 * n)) → ℝ := fun raw T =>
      if hT : T ∈ allWords then H.lambdaH * raw (eWords.symm ⟨T, hT⟩) else 0
    let fOut : (Fin M → ℝ) → (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc := fun raw =>
      let gEst := signedExcGradOfWords (wordEst raw)
      (gEst, argmaxCandidate hne gEst)
    let P_row3 := costedPullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
      fOut prepG prepB postB P_r
    1 - δ ≤ probEvent (P_row3.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
      (∀ c : ExcitationCandidate n isOcc,
        |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
      (∀ c : ExcitationCandidate n isOcc,
        |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  classical
  intro wordEst fOut P_row3
  let Egood : (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc → Prop := fun out =>
    (∀ c : ExcitationCandidate n isOcc, |out.1 c - c.grad H ρ| ≤ ε / 2) ∧
    (∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |(out.2).grad H ρ| + ε)
  have hto : P_row3.toProtocol =
      pullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol :=
    costedPullbackProtocol_toProtocol _ _ _ _ _ _ _ P_r
  change 1 - δ ≤ probEvent (P_row3.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ))
  rw [probEvent_protocol_eq hto _ Egood]
  change 1 - δ ≤ protocolEventProb
    (pullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol) ρ Egood
  have hpert := pullbackProtocol_weight_perturb_le pDyad (revShiftJointDist cP hlam_pos)
    (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol hN_cap ρ Egood
  have hlow := (abs_sub_le_iff.mp (hpert.trans htv_slack)).2
  have hideal : 1 - δ / 2 ≤ protocolEventProb
      (pullbackProtocol (revShiftJointDist cP hlam_pos) (revShiftFlagIso cP PP)
        (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol) ρ Egood := by
    rw [pullbackProtocol_event_prob, ← liftFlagState_revShiftFlagState_eq_isoMixture cP PP hlam_pos ρ]
    unfold protocolEventProb
    let sigmaFlag : MState (Qubit × QubitVec n) := revShiftFlagState cP PP hlam_pos ρ
    have hrev := direct_reverse_shift_identity (0 : ℝ) cP PP hlam_pos ρ
    have hSigma_exp : ∀ D : HermitianMat (QubitVec n) ℂ,
        sigmaFlag.exp_val (negYFlagOp D) = gradVal H.mat ρ D / H.lambdaH := by
      intro D
      have h2 := hrev.2.1 D
      rw [hH_eq, hlam_eq, gradDir_eq_gradVal] at h2
      exact h2
    have hsucc : 1 - δ / 2 ≤ probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
        (fun τ => ∀ idx : Fin M,
          |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)| ≤ η) := by
      have hf := hFail_raw (liftFlagState sigmaFlag)
      have hcompl : 1 - probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
          (fun τ => ∀ idx : Fin M,
            |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)| ≤ η) =
          probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
            (fun τ => ∃ idx : Fin M,
              η < |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)|) := by
        rw [← probEvent_compl]; congr 1; funext τ; apply propext
        simp only [not_forall, not_le]
      linarith only [hf, hcompl]
    refine hsucc.trans (probEvent_mono _ fun τ hraw => ?_)
    have hwords : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |wordEst (AdaptiveBatchProtocol.transcriptOut τ) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4 := by
      intro T hTcard
      have hTmem : T ∈ allWords := hallMem T hTcard
      dsimp only [wordEst]
      rw [dite_eq_left hTmem]
      set idx := eWords.symm ⟨T, hTmem⟩
      have hTeq : (eWords idx).1 = T := congrArg Subtype.val (Equiv.apply_symm_apply eWords ⟨T, hTmem⟩)
      have hexp : (liftFlagState sigmaFlag).exp_val (liftedObs idx) =
          gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH := by
        rw [hlifted_eq idx, hTeq, liftFlagState_exp_val]
        exact hSigma_exp (majoranaWordHerm n T)
      have hdiff : H.lambdaH * AdaptiveBatchProtocol.transcriptOut τ idx - gradVal H.mat ρ (majoranaWordHerm n T) =
          H.lambdaH * (AdaptiveBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)) := by
        rw [hexp]; field_simp [hlam.ne']
      rw [hdiff, abs_mul, abs_of_pos hlam]
      have hmul := mul_le_mul_of_nonneg_left (hraw idx) hlam.le
      have hsimp : H.lambdaH * η = ε / 4 := by
        rw [hη_eq]; field_simp [hlam.ne', hε.ne']
      linarith only [hmul, hsimp]
    have hlist : ∀ c : ExcitationCandidate n isOcc,
        |signedExcGradOfWords (wordEst (AdaptiveBatchProtocol.transcriptOut τ)) c - c.grad H ρ| ≤ ε / 2 := fun c => by
      have h := signedExcGradOfWords_err_le H ρ (wordEst (AdaptiveBatchProtocol.transcriptOut τ))
        (div_nonneg hε.le (by norm_num)) hwords c
      linarith only [h]
    exact ⟨hlist, argmaxCandidate_eps_optimal hne _ _ hlist⟩
  linarith only [hlow, hideal]

private def row3C_B_raw : ℝ := (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ)
private def row3C_N_raw : ℝ := (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ)
private def row3C_batch : ℝ := 104976 * row3C_B_raw
private def row3C_copy : ℝ := 1049760 * row3C_N_raw
private def row3C_space : ℝ := max 1 WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) * 10 ^ 8
private def row3C_W_base : ℝ := max 1 WUP.GeneralTomography.retainedStageWorkConst *
  max 1 solovayKitaevInstance.constC * (16800 : ℝ) ^ solovayKitaevInstance.polyDeg *
  (2 : ℝ) ^ (196 : ℕ)
private def row3C_work : ℝ := row3C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * 10 ^ 10 +
  (row3C_copy + 1) ^ 2 * 10 ^ 10

/-- **Table 3 Row 3 — 100% Unconditional Compiled Large-Batch Full-List + `ε`-Optimal Selection:**
    Zero-premise compiled instantiation of `WUP.thm_main_general_fully_unconditional` (Branch 1,
    retained unseeded) on `n + 1` qubits pulled back through exact `pBits`-bit dyadic weights
    (`dyadicRoundDist`, `dyadicRoundDist_is_dyadic`) and exact `≤ 8n + 5`-gate ancilla-free
    Clifford+T reversed-shift flag circuits (`revShiftFlagWord_realizes_iso`).

    ONE single `CostedBatchProtocol` achieves `O(L^2 (paperLog n)^4 paperLog(n / δ))` copies,
    batch `B ≤ O(L^2 (paperLog n)^4)`, polynomial peak qubits, polynomial total executed work,
    and `≥ 1 - δ` Born-rule accuracy simultaneously for BOTH the signed full gradient list (`≤ ε/2`)
    AND the `ε`-optimal selected candidate (`argmaxCandidate`) on the **EXACT SAME transcript
    distribution**. -/
theorem table3_row3_large_batch_compiled :
    ∃ (C_copy C_batch C_space C_work : ℝ) (D_space D_work : ℕ),
      0 < C_copy ∧ 0 < C_batch ∧ 0 < C_space ∧ 0 < C_work ∧
      ∀ {n : ℕ} (_hn : 2 ≤ n) {isOcc : Fin n → Bool}
        (_hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
        (H : FermionicObjective n) (_hlam : 0 < H.lambdaH)
        {ε δ : ℝ} (_hε : 0 < ε) (_hL : 1 ≤ H.lambdaH / ε) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
        let L := H.lambdaH / ε
        let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
        ∃ (B : ℕ)
          (P : CostedBatchProtocol (QubitVec n)
            ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) B)
          (pBits : ℕ) (pDyad : ProbDistribution (Bool × Fin (Fintype.card H.ι))),
          (∀ bl, ∃ k : ℕ, (pDyad bl : ℝ) = (k : ℝ) / (2 : ℝ) ^ pBits) ∧
          (B : ℝ) ≤ C_batch * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          (∀ τ : P.Transcript, (P.transcriptCopies τ : ℝ) ≤
            C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) ∧
          (∀ τ : P.Transcript, (P.transcriptPeakQubits τ : ℝ) ≤ C_space * X ^ D_space) ∧
          (∀ τ : P.Transcript, (P.transcriptWork τ : ℝ) ≤ C_work * X ^ D_work) ∧
          ∀ ρ : MState (QubitVec n),
            1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              (∀ c : ExcitationCandidate n isOcc,
                |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
              (∀ c : ExcitationCandidate n isOcc,
                |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  have hCBraw_pos : 0 < row3C_B_raw := by unfold row3C_B_raw; positivity
  have hCNraw_pos : 0 < row3C_N_raw := by unfold row3C_N_raw; positivity
  have hCB_pos : 0 < row3C_batch := by unfold row3C_batch; positivity
  have hCN_pos : 0 < row3C_copy := by unfold row3C_copy; positivity
  have hCS_pos : 0 < row3C_space := by
    unfold row3C_space
    have h1 : (0 : ℝ) < max 1 WUP.GeneralTomography.retainedStageQubitConst := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hCWbase_pos : 0 < row3C_W_base := by
    unfold row3C_W_base
    have h1 : (0 : ℝ) < max 1 WUP.GeneralTomography.retainedStageWorkConst := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : (0 : ℝ) < max 1 solovayKitaevInstance.constC := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hCW_pos : 0 < row3C_work := by unfold row3C_work; positivity
  refine ⟨row3C_copy, row3C_batch, row3C_space, row3C_work, 7, solovayKitaevInstance.polyDeg + 26,
    hCN_pos, hCB_pos, hCS_pos, hCW_pos, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hδ0 hδ1 L X
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < L := by linarith
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_le1 : δ / 2 ≤ 1 := by linarith
  obtain ⟨cP, PP, hlam_eq, hlam_pos, hH_eq⟩ := row3_pauli_decomp H hlam
  obtain ⟨allWords, M, eWords, liftedObs, liftedBE, hM1, hM_le, hallMem, hlifted_eq,
    hlifted_norm, hlifted_u, hlifted_zb⟩ := row3_allWords_lifted hn
  let η : ℝ := 1 / (4 * L)
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  have hmain := (WUP.thm_main_general_fully_unconditional (n := n + 1) (M := M) (a := 0) (S := 1)
    (ε := η) (δ := δ / 2) (by omega) hM1 (by omega) le_rfl hη0 hη1 hδ2_pos hδ2_le1
    liftedObs hlifted_norm liftedBE hlifted_u hlifted_zb).1
  rcases hmain with ⟨B_r, _, _, P_r, _, _, hB_raw, _, hCop_raw, hWork_raw, hPeak_raw, hFail_raw⟩
  obtain ⟨hplM, hplMd⟩ := row3_log_bounds hn hM1 hM_le hδ0 hδ1
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by
    dsimp only [η]; field_simp [hL_pos.ne']; ring
  have hB_bd : (B_r : ℝ) ≤ row3C_batch * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by
    have hB_raw' : (B_r : ℝ) ≤ row3C_B_raw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := hB_raw
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hdiv : (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ (9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right hpow4 (by positivity)
    have hm := mul_le_mul_of_nonneg_left hdiv hCBraw_pos.le
    have hrew1 : row3C_B_raw * ((paperLog (M : ℝ)) ^ 4 / η ^ 2) = row3C_B_raw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := by ring
    have hrew2 : row3C_B_raw * ((9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2)) =
        row3C_batch * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by unfold row3C_batch; ring
    linarith only [hB_raw', hm, hrew1, hrew2]
  have hCop_bd : ∀ τ₀ : P_r.Transcript,
      (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        row3C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by
    intro τ₀
    have hCop_raw' : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        row3C_N_raw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := hCop_raw τ₀
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hprod : (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 ≤
        ((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpow4 hplMd (paperLog_pos _).le (pow_nonneg (by have := paperLog_pos (n : ℝ); positivity) 4))
        (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCNraw_pos.le
    have hrew1 : row3C_N_raw * ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2) =
        row3C_N_raw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := by ring
    have hrew2 : row3C_N_raw * (((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2)) =
        row3C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by unfold row3C_copy; ring
    linarith only [hCop_raw', hm, hrew1, hrew2]
  have hpld_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hX_ge4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hTH_le_X : (Fintype.card H.ι : ℝ) ≤ X := by dsimp only [X]; linarith
  have hL_le_X : L ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hpld_le_X : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hpln_le_2X : paperLog (n : ℝ) ≤ 2 * X :=
    (paperLog_le_two_mul (by linarith : (1 : ℝ) ≤ (n : ℝ))).trans (by linarith only [hn_le_X])
  have hplnd_le_3X : paperLog ((n : ℝ) / δ) ≤ 3 * X := by
    have hmul := paperLog_mul_le (by linarith : (1 : ℝ) ≤ (n : ℝ))
      (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
    rw [mul_one_div] at hmul
    linarith only [hmul, hpln_le_2X, hpld_le_X]
  have hM_X4 : (M : ℝ) ≤ 32 * X ^ 4 := by
    have h1 : (M : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
      have h2 : (M : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 4 := by exact_mod_cast hM_le
      linarith only [h2, show 2 * (2 * (n : ℝ)) ^ 4 = 32 * (n : ℝ) ^ 4 by ring]
    have hn4 : (n : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 4
    linarith only [h1, hn4]
  obtain ⟨N_max, hN_cap, hN_le_real⟩ : ∃ N_max : ℕ,
      (∀ τ₀ : P_r.toProtocol.Transcript, AdaptiveBatchProtocol.transcriptCopies τ₀ ≤ N_max) ∧
      (N_max : ℝ) ≤ row3C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) :=
    ⟨Nat.floor (row3C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)),
     fun τ₀ => Nat.le_floor (hCop_bd τ₀),
     Nat.floor_le (by have := paperLog_pos (n : ℝ); have := paperLog_pos ((n : ℝ) / δ); positivity)⟩
  have hN_X7 : (N_max : ℝ) ≤ 48 * row3C_copy * X ^ 7 := by
    have hL2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
    have hpln4 : (paperLog (n : ℝ)) ^ 4 ≤ (2 * X) ^ 4 := pow_le_pow_left₀ (paperLog_pos _).le hpln_le_2X 4
    have hprod := mul_le_mul (mul_le_mul hL2 hpln4 (pow_nonneg (paperLog_pos _).le 4) (sq_nonneg X))
      hplnd_le_3X (paperLog_pos _).le (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCN_pos.le
    linarith only [hN_le_real, hm,
      show row3C_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) =
        row3C_copy * (L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) by ring,
      show row3C_copy * (X ^ 2 * (2 * X) ^ 4 * (3 * X)) = 48 * row3C_copy * X ^ 7 by ring]
  obtain ⟨pBits, pDyad, hpDyad_is, htv_slack, hpBits_le⟩ :=
    row3_dyadic_slack_and_bits (revShiftJointDist cP hlam_pos) hδ0 hδ1 hCN_pos hX_ge1 hTH_le_X hpld_le_X hN_X7
  let wordEst : (Fin M → ℝ) → Finset (Fin (2 * n)) → ℝ := fun raw T =>
    if hT : T ∈ allWords then H.lambdaH * raw (eWords.symm ⟨T, hT⟩) else 0
  let fOut : (Fin M → ℝ) → (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc := fun raw =>
    let gEst := signedExcGradOfWords (wordEst raw)
    (gEst, argmaxCandidate hne gEst)
  let prepG : ℕ := 8 * n + 5
  let prepB : ℕ := 16 * (2 * Fintype.card H.ι + 1) * (pBits + 1)
  let postB : ℕ := 64 * (2 * n) ^ 4
  let P_row3 : CostedBatchProtocol (QubitVec n)
      ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) B_r :=
    costedPullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
      fOut prepG prepB postB P_r
  refine ⟨B_r, P_row3, pBits, pDyad, hpDyad_is, hB_bd, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨τ₀, hcop, _, _, _⟩ :=
      costedPullbackProtocol_counters pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
        fOut prepG prepB postB P_r τ
    rw [hcop]; exact hCop_bd τ₀
  · intro τ
    obtain ⟨τ₀, _, hpk, _, _⟩ :=
      costedPullbackProtocol_counters pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
        fOut prepG prepB postB P_r τ
    rw [hpk]
    exact row3_peak_qubits_le hM1 hL_pos rfl hX_ge1 hn_le_X hL_le_X hM_X4
      (by linarith only [hplM, hpln_le_2X]) (hPeak_raw τ₀)
  · intro τ
    obtain ⟨τ₀, _, _, _, hwk⟩ :=
      costedPullbackProtocol_counters pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
        fOut prepG prepB postB P_r τ
    have hwk_r : (CostedBatchProtocol.transcriptWork τ : ℝ) =
        (CostedBatchProtocol.transcriptWork τ₀ : ℝ) +
          ((CostedBatchProtocol.transcriptCopies τ₀ : ℝ) * ((prepG : ℝ) + (prepB : ℝ)) + (postB : ℝ)) := by
      rw [hwk, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, add_assoc]
    have hPartA : (CostedBatchProtocol.transcriptWork τ₀ : ℝ) ≤
        row3C_W_base * (20 : ℝ) ^ (solovayKitaevInstance.polyDeg + 14) * 10 ^ 10 *
          X ^ (solovayKitaevInstance.polyDeg + 26) :=
      row3_work_partA_le hL_pos rfl hX_ge4 hn_le_X hL_le_X hM_X4
        (by linarith only [hplMd, hplnd_le_3X]) (hWork_raw τ₀)
    have hcop_X7 : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤ 48 * (row3C_copy + 1) * X ^ 7 := by
      have h1 : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hN_cap τ₀
      have hX7 : 0 ≤ X ^ 7 := pow_nonneg (by linarith) 7
      linarith only [h1, hN_X7, hX7]
    have hPartB := row3_work_partB_le (D_work := solovayKitaevInstance.polyDeg + 26) (by omega) hCN_pos hX_ge1
      hn_le_X hTH_le_X hpBits_le hcop_X7
    rw [hwk_r, row3C_work, add_mul]
    exact add_le_add hPartA hPartB
  · intro ρ
    exact row3_accuracy_core hne H hlam hε rfl cP PP hlam_eq hlam_pos hH_eq
      allWords eWords hallMem liftedObs hlifted_eq P_r hN_cap pDyad htv_slack hFail_raw ρ

end Row3Compiled

/-! ## Section 4: Unified Per-Row Table 3 Headline Theorems (Rows 1, 2, & 3) -/

section Table3Headlines

/-- **Table 3 Row 1 Unified Compiled Theorem (`B = 1`, peak width `≤ n`, `0` oracles, poly work):**
    Packs BOTH the compiled full signed gradient list + `ε`-optimal argmax protocol on the
    **EXACT SAME transcript distribution** (`O(n^2 L^2 paperLog((2 + s) / δ))` copies) AND the
    dedicated single-copy selection protocol (`O(n^2 L^2 paperLog(1 / δ))` copies). -/
theorem table3_row1_single_copy_compiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    (∃ P_list : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) 1,
      (∀ τ : P_list.Transcript, (P_list.transcriptCopies τ : ℝ) ≤
        2 * 10 ^ 10 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) ∧
      (∀ τ : P_list.Transcript, P_list.transcriptPeakQubits τ ≤ n) ∧
      (∀ τ : P_list.Transcript, P_list.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P_list.Transcript, (P_list.transcriptWork τ : ℝ) ≤ 10 ^ 32 * X ^ 9) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P_list.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          (∀ c : ExcitationCandidate n isOcc,
            |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
          (∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε))) ∧
    (∃ P_sel : CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 1,
      (∀ τ : P_sel.Transcript, (P_sel.transcriptCopies τ : ℝ) ≤
        2 * 10 ^ 14 * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) ∧
      (∀ τ : P_sel.Transcript, P_sel.transcriptPeakQubits τ ≤ n) ∧
      (∀ τ : P_sel.Transcript, P_sel.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P_sel.Transcript, (P_sel.transcriptWork τ : ℝ) ≤ 10 ^ 39 * X ^ 11) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P_sel.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut τ).grad H ρ| + ε)) :=
  ⟨row1FullListCompiled hn hne H hlam hε hL hδ0 hδ1,
   row1SelectionCompiled hn hne H hlam hε hL hδ0 hδ1⟩

/-- **Table 3 Row 2 Unified Compiled Theorem (`B = 2`, peak width `≤ 2n`, `0` oracles, poly work):**
    Packs BOTH the compiled two-copy full signed gradient list + `ε`-optimal argmax protocol on the
    **EXACT SAME transcript distribution** (`O(s^2 L^2 paperLog(n / δ))` copies, `s = min(n, L)`)
    AND the dedicated two-copy selection protocol (`O(s^2 L^2 paperLog(n / (s * δ)))` copies). -/
theorem table3_row2_two_copy_compiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    (∃ P_list : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) 2,
      (∀ τ : P_list.Transcript, (P_list.transcriptCopies τ : ℝ) ≤
        10 ^ 10 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) ∧
      (∀ τ : P_list.Transcript, P_list.transcriptPeakQubits τ ≤ 2 * n) ∧
      (∀ τ : P_list.Transcript, P_list.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P_list.Transcript, (P_list.transcriptWork τ : ℝ) ≤ 10 ^ 31 * X ^ 9) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P_list.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          (∀ c : ExcitationCandidate n isOcc,
            |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
          (∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε))) ∧
    (∃ P_sel : CostedBatchProtocol (QubitVec n) (ExcitationCandidate n isOcc) 2,
      (∀ τ : P_sel.Transcript, (P_sel.transcriptCopies τ : ℝ) ≤
        2 * 10 ^ 15 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / (s * δ))) ∧
      (∀ τ : P_sel.Transcript, P_sel.transcriptPeakQubits τ ≤ 2 * n) ∧
      (∀ τ : P_sel.Transcript, P_sel.transcriptOracleCalls τ = 0) ∧
      (∀ τ : P_sel.Transcript, (P_sel.transcriptWork τ : ℝ) ≤ 10 ^ 41 * X ^ 11) ∧
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ probEvent (P_sel.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ c : ExcitationCandidate n isOcc,
            |c.grad H ρ| ≤ |(AdaptiveBatchProtocol.transcriptOut τ).grad H ρ| + ε)) :=
  ⟨row2FullListCompiled hn hne H hlam hε hL hδ0 hδ1,
   row2SelectionCompiled hn hne H hlam hε hL hδ0 hδ1⟩

end Table3Headlines

end WUP.FermionicPool
