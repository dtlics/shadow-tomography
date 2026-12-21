import WUP.FermionicPool.Table3TableauCore
import WUP.FermionicPool.Table3Compiled
import WUP.GeneralTomography.CompiledSubroutines
import WUP.GeneralTomography.CompiledMain2Realized

/-!
# Table 3 Pure-Clifford Invariant, Linear-Size `D4` Block Encodings & Realized Row 3 Core
(`WUP.FermionicPool.Table3StructuralCore`)

Foundation module closing the pure-Clifford quantum invariant (`POOL`), the `D4` three-wire
local-gate diagnostic (`S = 1` impossibility + explicit `S = n + 1` linear-size witness), and
realized-circuit Table 3 Row 3 (the paper correspondence review **POOL** & **D4**):

1. **Section 1 — Pure-Clifford Gate Algebra & Retained `IsPureClifford` Invariant (`POOL`):**
   - `PureCliffordGate q`: explicit pure-Clifford syntax (`H | S | Sdag | CNOT`, **ZERO** standalone
     `T`/`Tdag` gates!) with compiler `PureCliffordGate.toCliffordTWord` and exact equivalence
     `isPureClifford_iff_exists_pureCliffordGateList`.
   - Closure lemmas `IsPureClifford.embed`, `IsPureClifford.inv`, `pauliExpPi4Word_pureClifford`,
     `majoranaShiftWord_pureClifford`, `bellBasisCliffordT_pureClifford`, `revShiftFlagWord_pureClifford`.
   - **`commutingPauliDiag_pureClifford_exists`** & **`commutingMajorana_pureCliffordRealization`**:
     retain `IsPureClifford w` AND explicit parity mask `(sgn, mask)` in the exported type!
   - `groupTableau_correct` proves the joint law for the computed word and masks.
     `groupTableau_steps` bounds generation, including signed row conversion.
   - **`pureCliffordGroupWord`**, **`pureCliffordBellWord`**, **`pureCliffordMatchWord`**:
     explicit pure-Clifford witnesses (`IsPureClifford`, `≤ n` / `≤ 2n` qubits, `≤ 4n²+8n+2` / `≤ 18n+4`
     gates) with exact Born-rule TV bounds against `shiftedGroupPOVM`, `shiftedBellPOVM`, and
     `randomMatchingPOVM`.
2. **Section 2 — Linear-Size `S = n + 1` `LocalGateCircuitDesc` & Diagnostic `D4` Closure:**
   - Exact zero-error `DyadicMat 1` encodings for every signed single-qubit Pauli `±I, ±X, ±Y, ±Z`.
   - **`liftedMajoranaLocalCircuitDesc n T : LocalGateCircuitDesc 0 (n + 1) (n + 1)`**:
     exact `a = 0`, `S = n + 1` one-qubit local-gate circuit realizing
     `liftFlagHerm (negYFlagOp (majoranaWordHerm n T))` with **zero** block-encoding error
     (`zeroBlock_evalLocalCircuit_liftedMajorana`).
   - **`regression_D4_three_wire_flip_and_S1_impossibility`**: for ALL `n ≥ 2` (plus `n = 2`
     instantiation `regression_D4_n2`), proves:
     (a) `majoranaWord n {0, 2} = pauliMat (Y₀ X₁)`,
     (b) the `-Y`-flagged observable flips ALL THREE wires `{0, 1, 2}` on every basis state,
     (c) **NO** `LocalGateCircuitDesc 0 (n + 1) 1` (`S = 1`) can realize it,
     (d) `liftedMajoranaLocalCircuitDesc n {0, 2}` DOES realize it in `n + 1` local gates!
3. **Section 3 — Realized-Circuit Table 3 Row 3 (`table3_row3_realized_circuits_compiled`):**
   - Wires `liftedMajoranaLocalCircuitDesc` (`a = 0, S = n + 1` — zero `S = 1` matrix shortcut!)
     directly into `WUP.GeneralTomography.thm_main2_of_realized_circuits` (Branch 1, retained `q = 2`)
     pulled back through exact `pBits`-bit dyadic weights and `revShiftFlagWord` (`IsPureClifford`),
     achieving `B ≤ O(L² log⁴ n)`, copies `≤ O(L² log⁴ n log(n/δ))`, sharp peak width, separated
     polynomial `transcriptGates` and `transcriptWork`, and simultaneous `≥ 1 - δ` signed full list
     (`≤ ε / 2`) + `ε`-optimal `argmaxCandidate` on ONE transcript distribution!
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations WUP.ADAPTGradients WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Pure-Clifford Gate Algebra & Retained `IsPureClifford` Invariant -/

section PureCliffordRetained

/-- Explicit pure-Clifford elementary gate alphabet (`H`, `S`, `S†`, `CNOT` — **ZERO** `T` gates). -/
inductive PureCliffordGate (q : ℕ) where
  | H (i : Fin q) : PureCliffordGate q
  | S (i : Fin q) : PureCliffordGate q
  | Sdag (i : Fin q) : PureCliffordGate q
  | CNOT (c t : Fin q) (hne : c ≠ t) : PureCliffordGate q

/-- Canonical compilation of a single `PureCliffordGate` into `CliffordTGate` (`S ↦ [T, T]`, `S† ↦ [T†, T†]`). -/
def PureCliffordGate.toCliffordT {q : ℕ} : PureCliffordGate q → List (CliffordTGate q)
  | .H i => [.H i]
  | .S i => [.T i, .T i]
  | .Sdag i => [.Tdag i, .Tdag i]
  | .CNOT c t hne => [.CNOT c t hne]

/-- Canonical compilation of a pure-Clifford word into `List (CliffordTGate q)`. -/
def PureCliffordGate.wordToCliffordT {q : ℕ} (cw : List (PureCliffordGate q)) : List (CliffordTGate q) :=
  cw.flatMap PureCliffordGate.toCliffordT

/-- Alias matching the v26 specification name `IsPureCliffordWord`. -/
abbrev IsPureCliffordWord {q : ℕ} (w : List (CliffordTGate q)) : Prop :=
  IsPureClifford w

/-- Exact characterization: `IsPureClifford w` holds if and only if `w` is compiled from a
    `List (PureCliffordGate q)` (strictly `H, S, S†, CNOT` — ZERO standalone `T`/`T†` gates). -/
theorem isPureClifford_iff_exists_pureCliffordGateList {q : ℕ} (w : List (CliffordTGate q)) :
    IsPureClifford w ↔ ∃ cw : List (PureCliffordGate q), PureCliffordGate.wordToCliffordT cw = w := by
  constructor
  · intro hw
    induction hw with
    | nil => exact ⟨[], rfl⟩
    | H i _ ih =>
        rcases ih with ⟨cw, rfl⟩
        exact ⟨.H i :: cw, rfl⟩
    | S i _ ih =>
        rcases ih with ⟨cw, rfl⟩
        exact ⟨.S i :: cw, rfl⟩
    | Sdag i _ ih =>
        rcases ih with ⟨cw, rfl⟩
        exact ⟨.Sdag i :: cw, rfl⟩
    | CNOT c t hne _ ih =>
        rcases ih with ⟨cw, rfl⟩
        exact ⟨.CNOT c t hne :: cw, rfl⟩
  · rintro ⟨cw, rfl⟩
    induction cw with
    | nil => exact .nil
    | cons g gs ih =>
        cases g with
        | H i => exact .H i ih
        | S i => exact .S i ih
        | Sdag i => exact .Sdag i ih
        | CNOT c t hne => exact .CNOT c t hne ih

/-- Every `IsPureClifford` word has an EVEN number of `T` gates and an EVEN number of `Tdag` gates
    (every `T` appears only in adjacent `S = [T, T]` pairs; every `Tdag` only in `S† = [T†, T†]`). -/
lemma IsPureClifford.even_T_and_Tdag_counts {q : ℕ} {w : List (CliffordTGate q)}
    (hw : IsPureClifford w) :
    Even (w.countP (fun g => match g with | .T _ => true | _ => false)) ∧
    Even (w.countP (fun g => match g with | .Tdag _ => true | _ => false)) := by
  induction hw with
  | nil => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | H _ _ ih => simpa using ih
  | S _ _ ih =>
      rcases ih with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      exact ⟨⟨k₁ + 1, by simp; omega⟩, ⟨k₂, by simp; omega⟩⟩
  | Sdag _ _ ih =>
      rcases ih with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      exact ⟨⟨k₁, by simp; omega⟩, ⟨k₂ + 1, by simp; omega⟩⟩
  | CNOT _ _ _ _ ih => simpa using ih

/-- Negative sanity check: a single `T` gate `[.T i]` is NOT pure Clifford. -/
lemma single_T_not_isPureClifford {q : ℕ} (i : Fin q) :
    ¬ IsPureClifford ([.T i] : List (CliffordTGate q)) := by
  intro h
  have ⟨⟨k, hk⟩, _⟩ := h.even_T_and_Tdag_counts
  simp at hk
  omega

/-- Negative sanity check: a single `T†` gate `[.Tdag i]` is NOT pure Clifford. -/
lemma single_Tdag_not_isPureClifford {q : ℕ} (i : Fin q) :
    ¬ IsPureClifford ([.Tdag i] : List (CliffordTGate q)) := by
  intro h
  have ⟨_, ⟨k, hk⟩⟩ := h.even_T_and_Tdag_counts
  simp at hk
  omega

/-- Embedding a pure-Clifford word along any wire injection preserves `IsPureClifford`. -/
lemma IsPureClifford.embed {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) {w : List (CliffordTGate q₁)}
    (hw : IsPureClifford w) :
    IsPureClifford (embedCliffordTWord f w) := by
  induction hw with
  | nil => exact .nil
  | H i _ ih => exact .H (f i) ih
  | S i _ ih => exact .S (f i) ih
  | Sdag i _ ih => exact .Sdag (f i) ih
  | CNOT c t hne _ ih => exact .CNOT (f c) (f t) (fun h => hne (f.injective h)) ih

/-- Reversing/inverting a pure-Clifford word (`cliffordTWordInv`) preserves `IsPureClifford`. -/
lemma IsPureClifford.inv {q : ℕ} {w : List (CliffordTGate q)} (hw : IsPureClifford w) :
    IsPureClifford (cliffordTWordInv w) := by
  induction hw with
  | nil => exact .nil
  | @H i ws _ ih =>
      unfold cliffordTWordInv at ih ⊢
      simp only [List.map_cons, cliffordTGateInv, List.reverse_cons]
      exact ih.append (.H i .nil)
  | @S i ws _ ih =>
      unfold cliffordTWordInv at ih ⊢
      simp only [List.map_cons, cliffordTGateInv, List.reverse_cons, List.append_assoc]
      exact ih.append (.Sdag i .nil)
  | @Sdag i ws _ ih =>
      unfold cliffordTWordInv at ih ⊢
      simp only [List.map_cons, cliffordTGateInv, List.reverse_cons, List.append_assoc]
      exact ih.append (.S i .nil)
  | @CNOT c t hne ws _ ih =>
      unfold cliffordTWordInv at ih ⊢
      simp only [List.map_cons, cliffordTGateInv, List.reverse_cons]
      exact ih.append (.CNOT c t hne .nil)

/-- Every `π/4` Pauli shift word `pauliExpPi4Word P s` is strictly pure Clifford (`0` standalone `T` gates). -/
lemma pauliExpPi4Word_pureClifford {n : ℕ} (P : PauliString n) (s : ℝ) :
    IsPureClifford (pauliExpPi4Word P s) := by
  unfold pauliExpPi4Word
  split_ifs with h h0
  · exact ((singlePauliToZ_pureClifford P _).inv.append (.Sdag _ .nil)).append (singlePauliToZ_pureClifford P _)
  · exact ((singlePauliToZ_pureClifford P _).inv.append (.S _ .nil)).append (singlePauliToZ_pureClifford P _)
  · exact .nil

/-- Every Majorana reversed-shift word `majoranaShiftWord n S s` is strictly pure Clifford. -/
lemma majoranaShiftWord_pureClifford (n : ℕ) (S : Finset (Fin (2 * n))) (s : ℝ) :
    IsPureClifford (majoranaShiftWord n S s) :=
  pauliExpPi4Word_pureClifford _ _

/-- The 2-copy Bell basis-change circuit `bellBasisCliffordT n` (`2n` gates, `H` + `CNOT`) is strictly pure Clifford. -/
lemma bellBasisCliffordT_pureClifford (n : ℕ) :
    IsPureClifford (bellBasisCliffordT n) := by
  unfold bellBasisCliffordT
  have haux : ∀ ks : List (Fin n), IsPureClifford (bellBasisCliffordAux n ks) := by
    intro ks
    induction ks with
    | nil => exact .nil
    | cons k rest ih =>
        unfold bellBasisCliffordAux
        exact .H _ (.CNOT _ _ _ ih)
  exact haux (List.finRange n)

/-- The Row 3 `(n + 1)`-qubit reversed-shift flag word `revShiftFlagWord` is strictly pure Clifford. -/
lemma revShiftFlagWord_pureClifford {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) :
    IsPureClifford (revShiftFlagWord c P bl) := by
  unfold revShiftFlagWord flagYPrepWord shiftDataWord
  have hflag : IsPureClifford (if bl.1 then ([.Tdag 0, .Tdag 0, .H 0] : List (CliffordTGate (n + 1)))
      else [.T 0, .T 0, .H 0]) := by
    cases bl.1
    · exact .S 0 (.H 0 .nil)
    · exact .Sdag 0 (.H 0 .nil)
  exact hflag.append ((pauliExpPi4Word_pureClifford _ _).embed (shiftDataEmb n))

private lemma pauliSymplectic_eq_zero_of_comm {n : ℕ} (P Q : PauliString n)
    (hcomm : pauliMat P * pauliMat Q = pauliMat Q * pauliMat P) :
    pauliSymplectic P Q = 0 := by
  have hca := pauliMat_comm_or_anticomm P Q
  rcases (show pauliSymplectic P Q = 0 ∨ pauliSymplectic P Q = 1 by
    have hlt : (pauliSymplectic P Q).val < 2 := ZMod.val_lt _
    by_cases h0 : (pauliSymplectic P Q).val = 0
    · exact Or.inl (ZMod.val_injective 2 (by simpa using h0))
    · exact Or.inr (ZMod.val_injective 2 (by change (pauliSymplectic P Q).val = 1; omega))) with h0 | h1
  · exact h0
  · rw [h1] at hca
    simp only [ZMod.val_one, pow_one, neg_smul, one_smul] at hca
    have h2 : pauliMat Q * pauliMat P = -(pauliMat Q * pauliMat P) := hcomm.symm.trans hca
    have hzero : pauliMat Q * pauliMat P = 0 := by
      ext x y
      have hxy := congrFun (congrFun h2 x) y
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hxy ⊢
      have h2z : (2 : ℂ) * (pauliMat Q * pauliMat P) x y = 0 := by linear_combination hxy
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
    have huQ : pauliMat Q ∈ Matrix.unitaryGroup (QubitVec n) ℂ := pauliMat_unitary Q
    have huP : pauliMat P ∈ Matrix.unitaryGroup (QubitVec n) ℂ := pauliMat_unitary P
    have h1eq : (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = 0 := by
      have hmul : (pauliMat Q)ᴴ * (pauliMat Q * pauliMat P) * (pauliMat P)ᴴ = 0 := by
        rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
      rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp huQ,
        Matrix.one_mul, ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).mp huP] at hmul
      exact hmul
    have hdiag := congrFun (congrFun h1eq (fun _ => 0)) (fun _ => 0)
    simp at hdiag

/-- **Simultaneous Ancilla-Free Pure-Clifford Diagonalization (`commutingPauliDiag_pureClifford_exists`):**
    Strengthening of `commutingPauliDiag_exists` retaining **`IsPureClifford w`** directly in the
    exported existential type (`≤ 4n²` gates, 0 ancillas, 0 standalone `T` gates)! -/
theorem commutingPauliDiag_pureClifford_exists :
    ∀ (n k : ℕ) (P : Fin k → PauliString n)
      (_hcomm : ∀ r s : Fin k, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r)),
      ∃ (w : List (CliffordTGate n)) (sgn : Fin k → ℝ) (mask : Fin k → Fin n → Bool),
        IsPureClifford w ∧
        w.length ≤ 4 * n ^ 2 ∧
        (∀ r, sgn r = 1 ∨ sgn r = -1) ∧
        ∀ r : Fin k,
          evalCliffordTWord w * pauliMat (P r) * (evalCliffordTWord w)ᴴ =
            (sgn r : ℂ) • diagZMat (mask r)
  | 0, k, P, _ => by
      refine ⟨[], fun _ => 1, fun _ _ => false, .nil, by simp, fun _ => Or.inl rfl, fun r => ?_⟩
      ext x y
      have hxy : x = y := funext fun j => j.elim0
      subst hxy
      simp [evalCliffordTWord, pauliMat_apply, diagZMat]
  | n + 1, k, P, hcomm => by
      by_cases hallZ : ∀ r : Fin k, P r 0 = .I ∨ P r 0 = .Z
      · have hcomm' : ∀ r s : Fin k,
            pauliMat (fun j : Fin n => P r j.succ) * pauliMat (fun j : Fin n => P s j.succ) =
            pauliMat (fun j : Fin n => P s j.succ) * pauliMat (fun j : Fin n => P r j.succ) := by
          intro r s
          have hsym : pauliSymplectic (P r) (P s) = 0 := pauliSymplectic_eq_zero_of_comm (P r) (P s) (hcomm r s)
          have hsym0 : pauli1Symplectic (P r 0) (P s 0) = 0 := by
            rcases hallZ r with h1 | h1 <;> rcases hallZ s with h2 | h2 <;>
              simp [h1, h2, pauli1Symplectic, pauli1X, pauli1Z]
          have hsym' : pauliSymplectic (fun j : Fin n => P r j.succ) (fun j : Fin n => P s j.succ) = 0 := by
            unfold pauliSymplectic at hsym ⊢
            rw [Fin.sum_univ_succ, hsym0, zero_add] at hsym
            exact hsym
          rw [pauliMat_comm_or_anticomm, hsym']; simp
        obtain ⟨w', sgn', mask', hw'_pure, hw'_len, hsgn', hdiag'⟩ :=
          commutingPauliDiag_pureClifford_exists n k (fun r j => P r j.succ) hcomm'
        refine ⟨shiftCliffordTWord w', sgn', fun r => Fin.cons (decide (P r 0 = .Z)) (mask' r),
          hw'_pure.embed _, ?_, hsgn',
          fun r => shiftCliffordTWord_conj_pauli w' (P r) (hallZ r) (sgn' r) (mask' r) (hdiag' r)⟩
        rw [shiftCliffordTWord, embedCliffordTWord_length]
        have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
        omega
      · push Not at hallZ
        rcases hallZ with ⟨r₀, hneI, _hneZ⟩
        set w₀ := singlePauliToZ (P r₀) 0
        set U₀ := evalCliffordTWord w₀
        have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := evalCliffordTWord_mem_unitary w₀
        have hU₀L : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₀_mem
        have hPure : IsPureClifford w₀ := singlePauliToZ_pureClifford (P r₀) 0
        choose s₀ Q hs₀ hQ using fun r : Fin k => hPure.conj_pauli (P r)
        have hQr₀ : U₀ * pauliMat (P r₀) * U₀ᴴ = pauliMat (singleZPauli (n + 1) 0) :=
          singlePauliToZ_conj (P r₀) 0 hneI
        have hQ_comm : ∀ r s : Fin k, pauliMat (Q r) * pauliMat (Q s) = pauliMat (Q s) * pauliMat (Q r) := by
          intro r s
          have h1 : (s₀ r : ℂ) • pauliMat (Q r) * ((s₀ s : ℂ) • pauliMat (Q s)) =
              (s₀ s : ℂ) • pauliMat (Q s) * ((s₀ r : ℂ) • pauliMat (Q r)) := by
            rw [← hQ r, ← hQ s]
            calc U₀ * pauliMat (P r) * U₀ᴴ * (U₀ * pauliMat (P s) * U₀ᴴ)
                = U₀ * pauliMat (P r) * (U₀ᴴ * U₀) * pauliMat (P s) * U₀ᴴ := by simp only [Matrix.mul_assoc]
              _ = U₀ * (pauliMat (P r) * pauliMat (P s)) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U₀ * (pauliMat (P s) * pauliMat (P r)) * U₀ᴴ := by rw [hcomm r s]
              _ = U₀ * pauliMat (P s) * (U₀ᴴ * U₀) * pauliMat (P r) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U₀ * pauliMat (P s) * U₀ᴴ * (U₀ * pauliMat (P r) * U₀ᴴ) := by simp only [Matrix.mul_assoc]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
          have hne0 : (s₀ r : ℂ) * (s₀ s : ℂ) ≠ 0 := by
            rcases hs₀ r with hr | hr <;> rcases hs₀ s with hs | hs <;> simp [hr, hs]
          rw [mul_comm (s₀ s : ℂ) (s₀ r : ℂ)] at h1
          exact smul_right_injective _ hne0 h1
        have hQ_zero : ∀ r : Fin k, Q r 0 = .I ∨ Q r 0 = .Z := by
          intro r
          have hcommZ0 : pauliMat (Q r) * pauliMat (singleZPauli (n + 1) 0) =
              pauliMat (singleZPauli (n + 1) 0) * pauliMat (Q r) := by
            have h1 : (s₀ r : ℂ) • pauliMat (Q r) * pauliMat (singleZPauli (n + 1) 0) =
                pauliMat (singleZPauli (n + 1) 0) * ((s₀ r : ℂ) • pauliMat (Q r)) := by
              rw [← hQ r, ← hQr₀]
              calc U₀ * pauliMat (P r) * U₀ᴴ * (U₀ * pauliMat (P r₀) * U₀ᴴ)
                  = U₀ * (pauliMat (P r) * pauliMat (P r₀)) * U₀ᴴ := by
                    calc _ = U₀ * pauliMat (P r) * (U₀ᴴ * U₀) * pauliMat (P r₀) * U₀ᴴ := by simp only [Matrix.mul_assoc]
                      _ = _ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = U₀ * (pauliMat (P r₀) * pauliMat (P r)) * U₀ᴴ := by rw [hcomm r r₀]
                _ = U₀ * pauliMat (P r₀) * U₀ᴴ * (U₀ * pauliMat (P r) * U₀ᴴ) := by
                    calc _ = U₀ * pauliMat (P r₀) * (U₀ᴴ * U₀) * pauliMat (P r) * U₀ᴴ := by
                          rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                      _ = _ := by simp only [Matrix.mul_assoc]
            simp only [Matrix.smul_mul, Matrix.mul_smul] at h1
            have hne0 : (s₀ r : ℂ) ≠ 0 := by rcases hs₀ r with hr | hr <;> simp [hr]
            exact smul_right_injective _ hne0 h1
          have hsym : pauliSymplectic (Q r) (singleZPauli (n + 1) 0) = 0 :=
            pauliSymplectic_eq_zero_of_comm (Q r) (singleZPauli (n + 1) 0) hcommZ0
          unfold pauliSymplectic at hsym
          rw [Fin.sum_univ_succ] at hsym
          have htail0 : ∑ j : Fin n, pauli1Symplectic (Q r j.succ) (singleZPauli (n + 1) 0 j.succ) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [singleZPauli, pauli1Symplectic, pauli1X, pauli1Z]
          rw [htail0, add_zero] at hsym
          cases hq : Q r 0 <;> simp [hq, singleZPauli, pauli1Symplectic, pauli1X, pauli1Z] at hsym ⊢
        have hQ_tail_comm : ∀ r s : Fin k,
            pauliMat (fun j : Fin n => Q r j.succ) * pauliMat (fun j : Fin n => Q s j.succ) =
            pauliMat (fun j : Fin n => Q s j.succ) * pauliMat (fun j : Fin n => Q r j.succ) := by
          intro r s
          have hsym : pauliSymplectic (Q r) (Q s) = 0 := pauliSymplectic_eq_zero_of_comm (Q r) (Q s) (hQ_comm r s)
          have hsym0 : pauli1Symplectic (Q r 0) (Q s 0) = 0 := by
            rcases hQ_zero r with h1 | h1 <;> rcases hQ_zero s with h2 | h2 <;>
              simp [h1, h2, pauli1Symplectic, pauli1X, pauli1Z]
          have hsym' : pauliSymplectic (fun j : Fin n => Q r j.succ) (fun j : Fin n => Q s j.succ) = 0 := by
            unfold pauliSymplectic at hsym ⊢
            rw [Fin.sum_univ_succ, hsym0, zero_add] at hsym; exact hsym
          rw [pauliMat_comm_or_anticomm, hsym']; simp
        obtain ⟨w', sgn', mask', hw'_pure, hw'_len, hsgn', hdiag'⟩ :=
          commutingPauliDiag_pureClifford_exists n k (fun r j => Q r j.succ) hQ_tail_comm
        refine ⟨shiftCliffordTWord w' ++ w₀, fun r => s₀ r * sgn' r,
          fun r => Fin.cons (decide (Q r 0 = .Z)) (mask' r),
          (hw'_pure.embed _).append hPure, ?_, ?_, fun r => ?_⟩
        · rw [List.length_append, shiftCliffordTWord, embedCliffordTWord_length]
          have hw₀ : w₀.length ≤ 4 * (n + 1) := singlePauliToZ_length_le (P r₀) 0
          have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
          rw [h1]; omega
        · intro r; rcases hs₀ r with h1 | h1 <;> rcases hsgn' r with h2 | h2 <;> simp [h1, h2]
        · rw [evalCliffordTWord_append, Matrix.conjTranspose_mul]
          calc evalCliffordTWord (shiftCliffordTWord w') * U₀ * pauliMat (P r) *
                (U₀ᴴ * (evalCliffordTWord (shiftCliffordTWord w'))ᴴ)
              = evalCliffordTWord (shiftCliffordTWord w') * (U₀ * pauliMat (P r) * U₀ᴴ) *
                  (evalCliffordTWord (shiftCliffordTWord w'))ᴴ := by simp only [Matrix.mul_assoc]
            _ = (s₀ r : ℂ) • (evalCliffordTWord (shiftCliffordTWord w') * pauliMat (Q r) *
                  (evalCliffordTWord (shiftCliffordTWord w'))ᴴ) := by
                rw [hQ r, Matrix.mul_smul, Matrix.smul_mul]
            _ = (s₀ r : ℂ) • ((sgn' r : ℂ) • diagZMat (Fin.cons (decide (Q r 0 = .Z)) (mask' r))) := by
                rw [shiftCliffordTWord_conj_pauli w' (Q r) (hQ_zero r) (sgn' r) (mask' r) (hdiag' r)]
            _ = ((s₀ r * sgn' r : ℝ) : ℂ) • diagZMat _ := by rw [smul_smul]; push_cast; rfl

/-- Explicit XOR-parity readout from a raw `n`-qubit computational-basis measurement `x : QubitVec n`,
    given an initial sign bit `flip : Bool` (`true` for `-1`, `false` for `+1`) and bit-mask `mask`. -/
def maskParityReadout {n : ℕ} (flip : Bool) (mask : Fin n → Bool) (x : QubitVec n) : Bool :=
  let parityOdd : Bool :=
    (List.finRange n).foldl (fun acc j => xor acc (mask j && decide (x j = 1))) flip
  !parityOdd

private def boolSignR (b : Bool) : ℝ := if b then -1 else 1

private lemma foldl_xor_eq_prod_pm {n : ℕ} (mask : Fin n → Bool) (x : QubitVec n) :
    ∀ (l : List (Fin n)) (init : Bool),
      boolSignR (l.foldl (fun acc j => xor acc (mask j && decide (x j = 1))) init) =
        boolSignR init * (l.map fun j => if mask j ∧ x j = 1 then (-1 : ℝ) else 1).prod
  | [], init => by simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
  | j :: rest, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [foldl_xor_eq_prod_pm mask x rest (xor init (mask j && decide (x j = 1)))]
      cases init <;> cases mask j <;> by_cases hxj : x j = 1 <;> simp [boolSignR, hxj]

lemma maskParityReadout_eq_decide {n : ℕ} (flip : Bool) (mask : Fin n → Bool) (x : QubitVec n) :
    maskParityReadout flip mask x =
      decide (((if flip then (-1 : ℝ) else 1) *
        ∏ j : Fin n, if mask j ∧ x j = 1 then (-1 : ℝ) else 1) = 1) := by
  have hprod_list : (∏ j : Fin n, if mask j ∧ x j = 1 then (-1 : ℝ) else 1) =
      ((List.finRange n).map fun j => if mask j ∧ x j = 1 then (-1 : ℝ) else 1).prod := by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1; ext j; simp
  have hfold := foldl_xor_eq_prod_pm mask x (List.finRange n) flip
  change maskParityReadout flip mask x =
      decide (boolSignR flip * (∏ j : Fin n, if mask j ∧ x j = 1 then (-1 : ℝ) else 1) = 1)
  rw [hprod_list, ← hfold]
  unfold maskParityReadout
  cases (List.finRange n).foldl (fun acc j => xor acc (mask j && decide (x j = 1))) flip <;>
    norm_num [boolSignR]

/-- A signed diagonalization and an XOR readout implement the entire joint law. -/
lemma GroupTableau.realizes {n k : ℕ}
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (w : List (CliffordTGate n)) (flip : Fin k → Bool) (mask : Fin k → Fin n → Bool)
    (hd : GroupTableau.Spec G (w, flip, mask)) :
    ∀ (σ : MState (QubitVec n)) (y : Fin k → Bool),
      (probMap (fun x r => maskParityReadout (flip r) (mask r) x)
        ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w)
          (stdBasisPOVM (QubitVec n))).measure σ) y : ℝ) =
      ((commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
        (fun r => majoranaWord_sq_one n (G r)) hcomm).measure σ y : ℝ) := by
  intro σ y
  refine diagUnit_realizes_commutingInvolutionPOVM (evalCliffordTWord w)
    (evalCliffordTWord_mem_unitary w) (fun r => majoranaWordHerm n (G r))
    (fun r => majoranaWord_sq_one n (G r)) hcomm (fun x r => maskParityReadout (flip r) (mask r) x) ?_ σ y
  intro r
  have hdiag : evalCliffordTWord w * majoranaWord n (G r) * (evalCliffordTWord w)ᴴ =
      ((if flip r then -1 else 1 : ℝ) : ℂ) • diagZMat (mask r) := hd.2.2 r
  rw [majoranaWordHerm_mat, hdiag]
  ext x z
  simp only [Matrix.smul_apply, diagZMat, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, maskParityReadout_eq_decide]
    have hprod_pm : (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = 1 ∨
        (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = -1 := by
      have hsub : ∀ s : Finset (Fin n),
          (∏ j ∈ s, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = 1 ∨
          (∏ j ∈ s, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = -1 := by
        intro s; induction s using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            split_ifs <;> rcases ih with h | h <;> simp [h]
      exact hsub Finset.univ
    have hcast : (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℂ) else 1) =
        ((∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [hcast]
    cases h : flip r <;> rcases hprod_pm with he | he <;> norm_num [he]
  · simp [hxz]

/-- Exact joint measurement by the generated word with its own sign bits and masks. -/
theorem groupTableau_correct {n k : ℕ}
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r)) :
    IsPureClifford (groupTableau G).val.1 ∧
    (groupTableau G).val.1.length ≤ 4 * n ^ 2 ∧
    ∀ (σ : MState (QubitVec n)) (y : Fin k → Bool),
      (probMap (fun x r => maskParityReadout ((groupTableau G).val.2.1 r)
        ((groupTableau G).val.2.2 r) x)
        ((directUnitaryPOVM (evalCliffordTWord (groupTableau G).val.1)
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure σ) y : ℝ) =
      ((commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
        (fun r => majoranaWord_sq_one n (G r)) hcomm).measure σ y : ℝ) := by
  have hd := groupTableau_diag G hcomm
  exact ⟨hd.1, hd.2.1, GroupTableau.realizes G hcomm _ _ _ hd⟩

/-- **Pure-Clifford Diagonalization Realization of Any Commuting Majorana Family (`POOL`):**
    Retains BOTH **`IsPureClifford w`** (ZERO standalone `T` gates!) AND explicit XOR-parity mask
    `(flip, mask)` in the exported type (`≤ 4n²` gates, 0 ancillas, 0 quantum error)! -/
theorem commutingMajorana_pureCliffordRealization {n k : ℕ}
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r)) :
    ∃ (w : List (CliffordTGate n)) (flip : Fin k → Bool) (mask : Fin k → Fin n → Bool),
      IsPureClifford w ∧
      w.length ≤ 4 * n ^ 2 ∧
      ∀ (σ : MState (QubitVec n)) (y : Fin k → Bool),
        (probMap (fun x r => maskParityReadout (flip r) (mask r) x)
          ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w)
            (stdBasisPOVM (QubitVec n))).measure σ) y : ℝ) =
        ((commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
          (fun r => majoranaWord_sq_one n (G r)) hcomm).measure σ y : ℝ) := by
  exact ⟨(groupTableau G).val.1, (groupTableau G).val.2.1, (groupTableau G).val.2.2,
    groupTableau_correct G hcomm⟩

/-- Explicit pure-Clifford single-copy shifted-group step word (`≤ 4n² + 8n + 2` gates, `IsPureClifford`). -/
def pureCliffordGroupWord {n k : ℕ} (H : FermionicObjective n)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (a : H.ι) : List (CliffordTGate n) :=
  (groupTableau G).val.1 ++
    majoranaShiftWord n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))

lemma pureCliffordGroupWord_pureClifford {n k : ℕ} (H : FermionicObjective n)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (a : H.ι) :
    IsPureClifford (pureCliffordGroupWord H G hcomm a) := by
  unfold pureCliffordGroupWord
  have hw := (groupTableau_correct G hcomm).1
  exact hw.append (majoranaShiftWord_pureClifford n _ _)

lemma pureCliffordGroupWord_length_le {n k : ℕ} (H : FermionicObjective n)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (a : H.ι) :
    (pureCliffordGroupWord H G hcomm a).length ≤ 4 * n ^ 2 + 8 * n + 2 := by
  unfold pureCliffordGroupWord
  rw [List.length_append]
  have h1 := (groupTableau_correct G hcomm).2.1
  have h2 := majoranaShiftWord_length_le n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))
  omega

/-- Explicit pure-Clifford two-copy shifted-Bell step word (`≤ 18n + 4` gates on `2n` qubits, `IsPureClifford`). -/
def pureCliffordBellWord {n : ℕ} (H : FermionicObjective n) (a b : H.ι) : List (CliffordTGate (2 * n)) :=
  bellBasisCliffordT n ++
    leftCliffordTWord (majoranaShiftWord n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))) ++
    rightCliffordTWord (majoranaShiftWord n (H.supp b) (FermionicObjective.coeffSign (H.coeff b)))

lemma pureCliffordBellWord_pureClifford {n : ℕ} (H : FermionicObjective n) (a b : H.ι) :
    IsPureClifford (pureCliffordBellWord H a b) := by
  unfold pureCliffordBellWord leftCliffordTWord rightCliffordTWord
  exact ((bellBasisCliffordT_pureClifford n).append
    ((majoranaShiftWord_pureClifford n _ _).embed _)).append
    ((majoranaShiftWord_pureClifford n _ _).embed _)

lemma pureCliffordBellWord_length_le {n : ℕ} (H : FermionicObjective n) (a b : H.ι) :
    (pureCliffordBellWord H a b).length ≤ 18 * n + 4 := by
  unfold pureCliffordBellWord leftCliffordTWord rightCliffordTWord
  rw [List.length_append, List.length_append, bellBasisCliffordT_length,
    embedCliffordTWord_length, embedCliffordTWord_length]
  have h1 := majoranaShiftWord_length_le n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))
  have h2 := majoranaShiftWord_length_le n (H.supp b) (FermionicObjective.coeffSign (H.coeff b))
  omega

/-- Explicit pure-Clifford single-copy random-matching step word (`≤ 4n² + 8n + 2` gates, `IsPureClifford`). -/
def pureCliffordMatchWord {n : ℕ} (H : FermionicObjective n)
    (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool) : List (CliffordTGate n) :=
  let π := fisherYatesEquiv (2 * n) tup
  let sgn : ℝ := if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)
  Classical.choose (commutingMajorana_pureCliffordRealization (permPair π) (permPair_words_comm π)) ++
    majoranaShiftWord n (H.supp a) sgn

lemma pureCliffordMatchWord_pureClifford {n : ℕ} (H : FermionicObjective n)
    (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool) :
    IsPureClifford (pureCliffordMatchWord H tup a b) := by
  unfold pureCliffordMatchWord
  have hw := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (commutingMajorana_pureCliffordRealization (permPair (fisherYatesEquiv (2 * n) tup))
      (permPair_words_comm (fisherYatesEquiv (2 * n) tup)))))).1
  exact hw.append (majoranaShiftWord_pureClifford n _ _)

lemma pureCliffordMatchWord_length_le {n : ℕ} (H : FermionicObjective n)
    (tup : FisherYatesTuple (2 * n)) (a : H.ι) (b : Bool) :
    (pureCliffordMatchWord H tup a b).length ≤ 4 * n ^ 2 + 8 * n + 2 := by
  unfold pureCliffordMatchWord
  rw [List.length_append]
  have h1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (commutingMajorana_pureCliffordRealization (permPair (fisherYatesEquiv (2 * n) tup))
      (permPair_words_comm (fisherYatesEquiv (2 * n) tup)))))).2.1
  have h2 := majoranaShiftWord_length_le n (H.supp a)
    (if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a))
  omega

/-- Pure-Clifford raw POVM for a shifted commuting-group shot (uses `pureCliffordGroupWord` with
    explicit `IsPureClifford` witness and explicit XOR-parity mask readout). -/
def pureCliffordShiftedGroupRawPOVM {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (pBits : ℕ) :
    POVM (Fin (Fintype.card (H.ι × QubitVec n))) (Fin 1 → QubitVec n) :=
  randomizedSinglePOVM (dyadicRoundDist (H.indexTermDist i hi) pBits)
    (fun a =>
      let wTot := pureCliffordGroupWord H G hcomm a
      ⟨evalCliffordTWord wTot, evalCliffordTWord_mem_unitary wTot⟩)
    (fun _ => stdBasisPOVM (QubitVec n))

/-- Explicit XOR-parity decoder paired with `pureCliffordShiftedGroupRawPOVM`. -/
def pureCliffordShiftedGroupDecode {n k : ℕ} (H : FermionicObjective n)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (idx : Fin (Fintype.card (H.ι × QubitVec n))) :
    Fin (Fintype.card (H.ι × (Fin k → Bool))) :=
  let flip := (groupTableau G).val.2.1
  let mask := (groupTableau G).val.2.2
  let ax := (Fintype.equivFin (H.ι × QubitVec n)).symm idx
  (Fintype.equivFin (H.ι × (Fin k → Bool))) (ax.1, fun r => maskParityReadout (flip r) (mask r) ax.2)

lemma pureCliffordShiftedGroup_tvDist_le {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist
      (probMap (pureCliffordShiftedGroupDecode H G hcomm)
        ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)))
      ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) ≤
      (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let wDiag := (groupTableau G).val.1
  let flip := (groupTableau G).val.2.1
  let mask := (groupTableau G).val.2.2
  have hreal := (groupTableau_correct G hcomm).2.2
  let readout : QubitVec n → Fin k → Bool := fun x r => maskParityReadout (flip r) (mask r) x
  let eRaw := (Fintype.equivFin (H.ι × QubitVec n)).symm
  let eOut := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm
  let pDyad := dyadicRoundDist (H.indexTermDist i hi) pBits
  let pIdeal := H.indexTermDist i hi
  let σ : H.ι → MState (QubitVec n) := fun a =>
    reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
  let ΛG := commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
    (fun r => majoranaWord_sq_one n (G r)) hcomm
  have hPush : ∀ idx : Fin (Fintype.card (H.ι × (Fin k → Bool))),
      (probMap (pureCliffordShiftedGroupDecode H G hcomm)
        ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)) idx : ℝ) =
      (probBind pDyad (fun a => ΛG.measure (σ a)) (eOut idx) : ℝ) := by
    intro idx
    rw [probMap_apply]
    set a := (eOut idx).1
    set y := (eOut idx).2
    have hEqSum :
        ∑ j ∈ Finset.univ.filter (fun j => pureCliffordShiftedGroupDecode H G hcomm j = idx),
          ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
        (pDyad a : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
          ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
            (stdBasisPOVM (QubitVec n))).measure (σ a) x : ℝ) := by
      have hterm : ∀ j : Fin (Fintype.card (H.ι × QubitVec n)),
          ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
          (pDyad (eRaw j).1 : ℝ) *
            ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
              (stdBasisPOVM (QubitVec n))).measure (σ (eRaw j).1) (eRaw j).2 : ℝ) := by
        intro j
        unfold pureCliffordShiftedGroupRawPOVM
        rw [randomizedSinglePOVM_measure_eq]
        change (pDyad (eRaw j).1 : ℝ) *
            ((stdBasisPOVM (QubitVec n)).measure
              (ρ.uConj ⟨evalCliffordTWord (wDiag ++ majoranaShiftWord n (H.supp (eRaw j).1)
                (FermionicObjective.coeffSign (H.coeff (eRaw j).1))),
                evalCliffordTWord_mem_unitary _⟩) (eRaw j).2 : ℝ) = _
        congr 1
        have h1 : ((stdBasisPOVM (QubitVec n)).measure
              (ρ.uConj ⟨evalCliffordTWord (wDiag ++ majoranaShiftWord n (H.supp (eRaw j).1)
                (FermionicObjective.coeffSign (H.coeff (eRaw j).1))),
                evalCliffordTWord_mem_unitary _⟩) (eRaw j).2 : ℝ) =
            ((directUnitaryPOVM
              (evalCliffordTWord wDiag * evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1)
                (FermionicObjective.coeffSign (H.coeff (eRaw j).1))))
              (Submonoid.mul_mem _ (evalCliffordTWord_mem_unitary wDiag) (evalCliffordTWord_mem_unitary _))
              (stdBasisPOVM (QubitVec n))).measure ρ (eRaw j).2 : ℝ) := by
          rw [directUnitaryPOVM_measure_eq, ← evalCliffordTWord_append]; rfl
        rw [h1, directUnitaryPOVM_uConj_compose _ _
          (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)]
        obtain ⟨φ, hφ⟩ := majoranaShiftWord_spec n (H.supp (eRaw j).1)
          (FermionicObjective.coeffSign_cases (H.coeff (eRaw j).1))
        have hst := mstate_uConj_phase_eq
          ⟨evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1)
            (FermionicObjective.coeffSign (H.coeff (eRaw j).1))), evalCliffordTWord_mem_unitary _⟩
          ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp (eRaw j).1))
            (FermionicObjective.coeffSign (H.coeff (eRaw j).1)), unitaryEvol_unitary _ _⟩ φ hφ ρ
        rw [hst]; rfl
      simp_rw [hterm]
      rw [Finset.mul_sum]
      have hdec_pair : ∀ j, pureCliffordShiftedGroupDecode H G hcomm j = idx →
          ((eRaw j).1, readout (eRaw j).2) = (a, y) := fun j hdec => by
        have h0 := congrArg eOut hdec
        dsimp only [pureCliffordShiftedGroupDecode, eOut] at h0
        rw [Equiv.symm_apply_apply] at h0
        exact h0
      refine Finset.sum_bij (fun j _ => (eRaw j).2) ?_ ?_ ?_ ?_
      · intro j hj
        have hpair := hdec_pair j (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hpair).2⟩
      · intro j₁ h1 j₂ h2 heq
        have hp1 := hdec_pair j₁ (Finset.mem_filter.mp h1).2
        have hp2 := hdec_pair j₂ (Finset.mem_filter.mp h2).2
        exact eRaw.injective (Prod.ext ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm) heq)
      · intro x hx
        refine ⟨eRaw.symm (a, x), ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrx : readout x = y := (Finset.mem_filter.mp hx).2
        simp only [pureCliffordShiftedGroupDecode, eRaw, Equiv.apply_symm_apply]
        change (Fintype.equivFin (H.ι × (Fin k → Bool))) (a, readout x) = idx
        rw [hrx]
        exact eOut.symm_apply_apply idx
      · intro j hj
        have hp := hdec_pair j (Finset.mem_filter.mp hj).2
        rw [(Prod.mk.inj hp).1]
    rw [hEqSum]
    have hmap : ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
        ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σ a) x : ℝ) =
        (probMap readout ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σ a)) y : ℝ) := (probMap_apply _ _ _).symm
    rw [hmap, hreal (σ a) y]; rfl
  have hIdeal : ∀ idx : Fin (Fintype.card (H.ι × (Fin k → Bool))),
      ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1) idx : ℝ) =
      (probBind pIdeal (fun a => ΛG.measure (σ a)) (eOut idx) : ℝ) := fun idx => by
    unfold shiftedGroupPOVM; rw [randomizedSinglePOVM_measure_eq]; rfl
  have htv_eq :
      tvDist (probMap (pureCliffordShiftedGroupDecode H G hcomm)
        ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)))
        ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) =
      tvDist (probBind pDyad (fun a => ΛG.measure (σ a)))
        (probBind pIdeal (fun a => ΛG.measure (σ a))) := by
    unfold tvDist; congr 1
    simp_rw [hPush, hIdeal]
    exact Equiv.sum_comp eOut (fun ay =>
      |(probBind pDyad (fun a => ΛG.measure (σ a)) ay : ℝ) -
        (probBind pIdeal (fun a => ΛG.measure (σ a)) ay : ℝ)|)
  rw [htv_eq]
  exact (tvDist_probBind_left pDyad pIdeal _).trans (dyadicRoundDist_tvDist_le pIdeal pBits)

/-- Pure-Clifford raw POVM for a random-matching shot (uses `pureCliffordMatchWord` with explicit
    `IsPureClifford` witness and explicit XOR-parity mask readout). -/
def pureCliffordRandomMatchingRawPOVM {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) :
    POVM (Fin (Fintype.card ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n))) (Fin 1 → QubitVec n) :=
  let pTerm := dyadicRoundDist (objectiveTermDist H hlam) pBits
  let pJoint : ProbDistribution (FisherYatesTuple (2 * n) × (H.ι × Bool)) :=
    probBind (dyadicFisherYatesDist (2 * n) pBits) fun _ => probBind pTerm fun _ => fairBoolDist
  randomizedSinglePOVM pJoint
    (fun tab =>
      let wTot := pureCliffordMatchWord H tab.1 tab.2.1 tab.2.2
      ⟨evalCliffordTWord wTot, evalCliffordTWord_mem_unitary wTot⟩)
    (fun _ => stdBasisPOVM (QubitVec n))

/-- Explicit XOR-parity decoder paired with `pureCliffordRandomMatchingRawPOVM`. -/
def pureCliffordRandomMatchingDecode {n : ℕ} (H : FermionicObjective n)
    (idx : Fin (Fintype.card ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n))) :
    Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
  let raw := (Fintype.equivFin ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n)).symm idx
  let π := fisherYatesEquiv (2 * n) raw.1.1
  let hspec := commutingMajorana_pureCliffordRealization (permPair π) (permPair_words_comm π)
  let flip := Classical.choose (Classical.choose_spec hspec)
  let mask := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec))
  (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))
    ((π, raw.1.2), fun r => maskParityReadout (flip r) (mask r) raw.2)

lemma pureCliffordRandomMatching_tvDist_le {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist
      (probMap (pureCliffordRandomMatchingDecode H)
        ((pureCliffordRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)))
      ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) ≤
      ((Fintype.card H.ι : ℝ) + (2 * (n : ℝ)) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let eRaw := (Fintype.equivFin ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n)).symm
  let eOut := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
  let pTermDyad := dyadicRoundDist (objectiveTermDist H hlam) pBits
  let pTermIdeal := objectiveTermDist H hlam
  let pJointDyad : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
    probBind (dyadicPermDist n pBits) fun _ => probBind pTermDyad fun _ => fairBoolDist
  let pJointIdeal : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
    probBind (uniformPermDist n) fun _ => probBind pTermIdeal fun _ => fairBoolDist
  let σOf : Equiv.Perm (Fin (2 * n)) × (H.ι × Bool) → MState (QubitVec n) := fun cfg =>
    let a := cfg.2.1
    let sgn : ℝ := if cfg.2.2 then FermionicObjective.coeffSign (H.coeff a)
      else -FermionicObjective.coeffSign (H.coeff a)
    reversedShiftState (majoranaWordHerm n (H.supp a)) sgn ρ
  have hsgn_cases : ∀ (a : H.ι) (b : Bool),
      (if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)) = 1 ∨
      (if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)) = -1 := by
    intro a b
    cases b <;> rcases FermionicObjective.coeffSign_cases (H.coeff a) with h | h <;> simp [h]
  have hPush : ∀ idx : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))),
      (probMap (pureCliffordRandomMatchingDecode H)
        ((pureCliffordRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)) idx : ℝ) =
      (probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) (eOut idx) : ℝ) := by
    intro idx
    set π := (eOut idx).1.1
    set ab := (eOut idx).1.2
    set y := (eOut idx).2
    set fy₀ := (fisherYatesEquiv (2 * n)).symm π
    let hspec := commutingMajorana_pureCliffordRealization (permPair π) (permPair_words_comm π)
    let wDiag := Classical.choose hspec
    let flip := Classical.choose (Classical.choose_spec hspec)
    let mask := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec))
    let readout : QubitVec n → Fin n → Bool := fun x r => maskParityReadout (flip r) (mask r) x
    have hreal := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))).2.2
    rw [probMap_apply]
    have hfy_prob : (dyadicPermDist n pBits π : ℝ) = (dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) := by
      unfold dyadicPermDist
      rw [probMap_apply]
      have hfilt : Finset.univ.filter (fun t : FisherYatesTuple (2 * n) =>
          fisherYatesEquiv (2 * n) t = π) = {fy₀} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fy₀]
        exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
      rw [hfilt, Finset.sum_singleton]
    have hterm : ∀ j,
        ((pureCliffordRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
        ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
          ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) *
          ((directUnitaryPOVM
              (evalCliffordTWord (Classical.choose (commutingMajorana_pureCliffordRealization
                (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
                (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))))
              (evalCliffordTWord_mem_unitary _)
              (stdBasisPOVM (QubitVec n))).measure
            (σOf (fisherYatesEquiv (2 * n) (eRaw j).1.1, (eRaw j).1.2)) (eRaw j).2 : ℝ) := by
      intro j
      unfold pureCliffordRandomMatchingRawPOVM
      rw [randomizedSinglePOVM_measure_eq]
      change ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
          ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) * _ = _
      congr 1
      set wD := Classical.choose (commutingMajorana_pureCliffordRealization
        (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
        (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))
      set sgn : ℝ := if (eRaw j).1.2.2 then FermionicObjective.coeffSign (H.coeff (eRaw j).1.2.1)
        else -FermionicObjective.coeffSign (H.coeff (eRaw j).1.2.1)
      have h1 : ((stdBasisPOVM (QubitVec n)).measure
          (ρ.uConj ⟨evalCliffordTWord (wD ++ majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn),
            evalCliffordTWord_mem_unitary _⟩) (eRaw j).2 : ℝ) =
          ((directUnitaryPOVM (evalCliffordTWord wD *
            evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn))
            (Submonoid.mul_mem _ (evalCliffordTWord_mem_unitary wD)
              (evalCliffordTWord_mem_unitary _))
            (stdBasisPOVM (QubitVec n))).measure ρ (eRaw j).2 : ℝ) := by
        rw [directUnitaryPOVM_measure_eq, ← evalCliffordTWord_append]; rfl
      change ((stdBasisPOVM (QubitVec n)).measure
          (ρ.uConj ⟨evalCliffordTWord (wD ++ majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn),
            evalCliffordTWord_mem_unitary _⟩) (eRaw j).2 : ℝ) = _
      rw [h1, directUnitaryPOVM_uConj_compose _ _
        (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)]
      obtain ⟨φ, hφ⟩ := majoranaShiftWord_spec n (H.supp (eRaw j).1.2.1)
        (hsgn_cases (eRaw j).1.2.1 (eRaw j).1.2.2)
      have hst := mstate_uConj_phase_eq
        ⟨evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn), evalCliffordTWord_mem_unitary _⟩
        ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp (eRaw j).1.2.1)) sgn, unitaryEvol_unitary _ _⟩
        φ hφ ρ
      rw [hst]; rfl
    simp_rw [hterm]
    have hEqSum :
        ∑ j ∈ Finset.univ.filter (fun j => pureCliffordRandomMatchingDecode H j = idx),
          ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
            ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) *
          ((directUnitaryPOVM
              (evalCliffordTWord (Classical.choose (commutingMajorana_pureCliffordRealization
                (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
                (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))))
              (evalCliffordTWord_mem_unitary _)
              (stdBasisPOVM (QubitVec n))).measure
            (σOf (fisherYatesEquiv (2 * n) (eRaw j).1.1, (eRaw j).1.2)) (eRaw j).2 : ℝ) =
        ((dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) *
          ((pTermDyad ab.1 : ℝ) * (fairBoolDist ab.2 : ℝ))) *
          ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
            ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
              (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab)) x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (eRaw j).2) ?_ ?_ ?_ ?_
      · intro j hj
        have hp := congrArg eOut (Finset.mem_filter.mp hj).2
        simp only [pureCliffordRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp
        have hπ : fisherYatesEquiv (2 * n) (eRaw j).1.1 = π := congrArg (fun z => z.1.1) hp
        have hy := congrArg Prod.snd hp
        dsimp only at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        let gRo : Equiv.Perm (Fin (2 * n)) → QubitVec n → Fin n → Bool := fun π' x r =>
          let hs' := commutingMajorana_pureCliffordRealization (permPair π') (permPair_words_comm π')
          maskParityReadout (Classical.choose (Classical.choose_spec hs') r)
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hs')) r) x
        exact (congrFun (congrArg gRo hπ) (eRaw j).2).symm.trans hy
      · intro j₁ h1 j₂ h2 heq
        have hp1 := congrArg eOut (Finset.mem_filter.mp h1).2
        have hp2 := congrArg eOut (Finset.mem_filter.mp h2).2
        simp only [pureCliffordRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp1 hp2
        have hπ1 : fisherYatesEquiv (2 * n) (eRaw j₁).1.1 = π := congrArg (fun z => z.1.1) hp1
        have hπ2 : fisherYatesEquiv (2 * n) (eRaw j₂).1.1 = π := congrArg (fun z => z.1.1) hp2
        have hab1 : (eRaw j₁).1.2 = ab := congrArg (fun z => z.1.2) hp1
        have hab2 : (eRaw j₂).1.2 = ab := congrArg (fun z => z.1.2) hp2
        exact eRaw.injective (Prod.ext (Prod.ext ((fisherYatesEquiv (2 * n)).injective (hπ1.trans hπ2.symm))
          (hab1.trans hab2.symm)) heq)
      · intro x hx
        refine ⟨eRaw.symm ((fy₀, ab), x), ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrx : readout x = y := (Finset.mem_filter.mp hx).2
        let fRaw : (FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n →
            Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
          fun raw =>
            let π' := fisherYatesEquiv (2 * n) raw.1.1
            let hs' := commutingMajorana_pureCliffordRealization (permPair π') (permPair_words_comm π')
            let fl' := Classical.choose (Classical.choose_spec hs')
            let mk' := Classical.choose (Classical.choose_spec (Classical.choose_spec hs'))
            (Fintype.equivFin _) ((π', raw.1.2), fun r => maskParityReadout (fl' r) (mk' r) raw.2)
        have h1 : pureCliffordRandomMatchingDecode H (eRaw.symm ((fy₀, ab), x)) = fRaw ((fy₀, ab), x) :=
          congrArg fRaw (eRaw.apply_symm_apply ((fy₀, ab), x))
        let gPerm : Equiv.Perm (Fin (2 * n)) →
            Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
          fun π' =>
            let hs' := commutingMajorana_pureCliffordRealization (permPair π') (permPair_words_comm π')
            let fl' := Classical.choose (Classical.choose_spec hs')
            let mk' := Classical.choose (Classical.choose_spec (Classical.choose_spec hs'))
            (Fintype.equivFin _) ((π', ab), fun r => maskParityReadout (fl' r) (mk' r) x)
        have h2 : fRaw ((fy₀, ab), x) = gPerm π :=
          congrArg gPerm (Equiv.apply_symm_apply (fisherYatesEquiv (2 * n)) π)
        rw [h1, h2]
        change (Fintype.equivFin _) ((π, ab), readout x) = idx
        rw [hrx]
        exact eOut.symm_apply_apply idx
      · intro j hj
        have hp := congrArg eOut (Finset.mem_filter.mp hj).2
        simp only [pureCliffordRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp
        have hπ : fisherYatesEquiv (2 * n) (eRaw j).1.1 = π := congrArg (fun z => z.1.1) hp
        have hfy : (eRaw j).1.1 = fy₀ := by
          dsimp only [fy₀]; rw [← hπ, Equiv.symm_apply_apply]
        have hab' : (eRaw j).1.2 = ab := congrArg (fun z => z.1.2) hp
        rw [hfy, hab']
        let gProb : Equiv.Perm (Fin (2 * n)) → ℝ := fun π' =>
          (dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) * ((pTermDyad ab.1 : ℝ) * (fairBoolDist ab.2 : ℝ)) *
            ((directUnitaryPOVM (evalCliffordTWord (Classical.choose
                (commutingMajorana_pureCliffordRealization (permPair π') (permPair_words_comm π'))))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure (σOf (π', ab)) (eRaw j).2 : ℝ)
        exact congrArg gProb (Equiv.apply_symm_apply (fisherYatesEquiv (2 * n)) π)
    rw [hEqSum, ← hfy_prob]
    have hmap : ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
        ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab)) x : ℝ) =
        (probMap readout ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab))) y : ℝ) := (probMap_apply _ _ _).symm
    rw [hmap, hreal (σOf (π, ab)) y]
    rfl
  have hIdeal : ∀ idx : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))),
      ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) idx : ℝ) =
      (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) (eOut idx) : ℝ) := fun idx => by
    unfold randomMatchingPOVM; rw [randomizedSinglePOVM_measure_eq]; rfl
  have htv_eq :
      tvDist (probMap (pureCliffordRandomMatchingDecode H)
        ((pureCliffordRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)))
        ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) =
      tvDist (probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)))
        (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg))) := by
    unfold tvDist; congr 1
    simp_rw [hPush, hIdeal]
    exact Equiv.sum_comp eOut (fun z =>
      |(probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) z : ℝ) -
        (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) z : ℝ)|)
  rw [htv_eq]
  refine (tvDist_probBind_left pJointDyad pJointIdeal _).trans ?_
  have hprod1 := tvDist_probProd2_le (dyadicPermDist n pBits) (uniformPermDist n)
    (probBind pTermDyad fun _ => fairBoolDist) (probBind pTermIdeal fun _ => fairBoolDist)
  have hprod2 := tvDist_probProd2_le pTermDyad pTermIdeal fairBoolDist fairBoolDist
  have hfair0 : tvDist fairBoolDist fairBoolDist = 0 := by unfold tvDist; simp
  have hp1 := dyadicPermDist_tvDist_le n pBits
  have hp2 := dyadicRoundDist_tvDist_le pTermIdeal pBits
  linarith [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring]

end PureCliffordRetained

/-! ## Section 2: Linear-Size `S = n + 1` `LocalGateCircuitDesc` & Diagnostic `D4` Closure -/

section LinearSizeLocalCircuitAndD4

/-- Exact real part (in `{-1, 0, 1}`) of `pauli1Mat p a b`. -/
def pauli1ReInt (p : Pauli1) (a b : Qubit) : ℤ :=
  match p with
  | .I => if a = b then 1 else 0
  | .X => if a ≠ b then 1 else 0
  | .Y => 0
  | .Z => if a = b then (if a = 0 then 1 else -1) else 0

/-- Exact imaginary part (in `{-1, 0, 1}`) of `pauli1Mat p a b`. -/
def pauli1ImInt (p : Pauli1) (a b : Qubit) : ℤ :=
  match p with
  | .Y => if a = b then 0 else (if a = 0 then -1 else 1)
  | _ => 0

lemma pauli1Mat_eq_re_im_int (p : Pauli1) (a b : Qubit) :
    pauli1Mat p a b = ((pauli1ReInt p a b : ℝ) : ℂ) + Complex.I * ((pauli1ImInt p a b : ℝ) : ℂ) := by
  cases p <;> fin_cases a <;> fin_cases b <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, pauli1ReInt, pauli1ImInt]

/-- Exact `b`-bit `DyadicMat 1` encoding of `(s : ℂ) • pauli1Mat p` (`s ∈ {1, -1}`),
    achieving **ZERO** approximation error at every bit precision `b : ℕ`! -/
def signedPauli1Dyadic (s : ℤ) (p : Pauli1) (b : ℕ) : DyadicMat 1 :=
  fun x y => (s * pauli1ReInt p (x 0) (y 0) * (2 : ℤ) ^ b, s * pauli1ImInt p (x 0) (y 0) * (2 : ℤ) ^ b)

lemma decodeDyadicMat_signedPauli1Dyadic (s : ℤ) (p : Pauli1) (b : ℕ) (x y : QubitVec 1) :
    decodeDyadicMat b (signedPauli1Dyadic s p b) x y =
      ((s : ℝ) : ℂ) * pauli1Mat p (x 0) (y 0) := by
  unfold decodeDyadicMat decodeDyadicEntry signedPauli1Dyadic
  rw [pauli1Mat_eq_re_im_int p (x 0) (y 0)]
  have hpow : ((2 : ℝ) ^ b) * (2 : ℝ) ^ (-(b : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  have h1 : (((s * pauli1ReInt p (x 0) (y 0) * (2 : ℤ) ^ b : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) =
      (s : ℝ) * (pauli1ReInt p (x 0) (y 0) : ℝ) := by
    push_cast
    calc (s : ℝ) * (pauli1ReInt p (x 0) (y 0) : ℝ) * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))
        = (s : ℝ) * (pauli1ReInt p (x 0) (y 0) : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))) := by ring
      _ = (s : ℝ) * (pauli1ReInt p (x 0) (y 0) : ℝ) := by rw [hpow, mul_one]
  have h2 : (((s * pauli1ImInt p (x 0) (y 0) * (2 : ℤ) ^ b : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℝ))) =
      (s : ℝ) * (pauli1ImInt p (x 0) (y 0) : ℝ) := by
    push_cast
    calc (s : ℝ) * (pauli1ImInt p (x 0) (y 0) : ℝ) * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))
        = (s : ℝ) * (pauli1ImInt p (x 0) (y 0) : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ))) := by ring
      _ = (s : ℝ) * (pauli1ImInt p (x 0) (y 0) : ℝ) := by rw [hpow, mul_one]
  rw [h1, h2]
  push_cast
  ring

/-- Single-qubit `LocalGate N` applying `(s : ℂ) • pauli1Mat p` (`s ∈ {1, -1}`) on wire `i`,
    with exact zero-error finite dyadic descriptions at every precision `b`. -/
def signedPauliLocalGate {N : ℕ} (i : Fin N) (s : ℤ) (hs : s = 1 ∨ s = -1) (p : Pauli1) :
    LocalGate N :=
  LocalGate.one i
    (mat1OfQubit (((s : ℝ) : ℂ) • pauli1Mat p))
    (mat1OfQubit_mem_unitary (by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, pauli1Mat_hermitian, pauli1Mat_sq_one]
      rcases hs with rfl | rfl <;> simp))
    (signedPauli1Dyadic s p)
    (fun b x y => by
      rw [decodeDyadicMat_signedPauli1Dyadic s p b x y]
      change ‖((s : ℝ) : ℂ) * pauli1Mat p (x 0) (y 0) - (((s : ℝ) : ℂ) • pauli1Mat p) (x 0) (y 0)‖ ≤ _
      simp only [Matrix.smul_apply, smul_eq_mul, sub_self, norm_zero]
      positivity)

lemma evalLocalGate_signedPauliLocalGate {N : ℕ} (i : Fin N) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (p : Pauli1) (x y : QubitVec N) :
    evalLocalGate (signedPauliLocalGate i s hs p) x y =
      if ∀ j : Fin N, j ≠ i → x j = y j then ((s : ℝ) : ℂ) * pauli1Mat p (x i) (y i) else 0 := by
  simp only [evalLocalGate, signedPauliLocalGate, liftSubsetMat, mat1OfQubit, Matrix.smul_apply,
    smul_eq_mul]
  have hiff : (∀ j : Fin N, j ∉ Set.range (singleEmb i) → x j = y j) ↔ ∀ j : Fin N, j ≠ i → x j = y j := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨r, hr⟩; exact hj hr.symm)
    · intro h j hj; exact h j (fun heq => hj ⟨0, heq.symm⟩)
  by_cases h : ∀ j : Fin N, j ≠ i → x j = y j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma singleQubitProd_apply {N : ℕ} (G : Fin N → Matrix Qubit Qubit ℂ) :
    ∀ (ks : List (Fin N)), ks.Nodup →
      ∀ (x y : QubitVec N),
        (ks.map fun i => liftSubsetMat (singleEmb i) (mat1OfQubit (G i))).prod x y =
          if ∀ j : Fin N, j ∉ ks → x j = y j then ∏ k ∈ ks.toFinset, G k (x k) (y k) else 0
  | [], _, x, y => by
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil, not_false_eq_true,
        forall_const, List.toFinset_nil, Finset.prod_empty]
      by_cases h : x = y
      · subst h; simp
      · have hnot : ¬ ∀ j : Fin N, x j = y j := fun hf => h (funext hf)
        simp [h, hnot]
  | k :: rest, hnd, x, y => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      have hterm : ∀ z : QubitVec N,
          liftSubsetMat (singleEmb k) (mat1OfQubit (G k)) x z *
            (rest.map fun i => liftSubsetMat (singleEmb i) (mat1OfQubit (G i))).prod z y =
          if z = Function.update x k (z k) ∧ (∀ j : Fin N, j ∉ rest → z j = y j) then
            G k (x k) (z k) * ∏ r ∈ rest.toFinset, G r (z r) (y r)
          else 0 := by
        intro z
        rw [singleQubitProd_apply G rest hnd.2 z y]
        have hlift : liftSubsetMat (singleEmb k) (mat1OfQubit (G k)) x z =
            if z = Function.update x k (z k) then G k (x k) (z k) else 0 := by
          simp only [liftSubsetMat, mat1OfQubit]
          have hiff : (∀ j : Fin N, j ∉ Set.range (singleEmb k) → x j = z j) ↔
              z = Function.update x k (z k) := by
            constructor
            · intro h; funext j
              by_cases hjk : j = k
              · subst hjk; simp
              · rw [Function.update_of_ne hjk]; exact (h j (by rintro ⟨_, hr⟩; exact hjk hr.symm)).symm
            · intro hz j hj
              have hjk : j ≠ k := fun h => hj ⟨0, h.symm⟩
              have := congrFun hz j
              rw [Function.update_of_ne hjk] at this
              exact this.symm
          by_cases hz : z = Function.update x k (z k)
          · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]; rfl
          · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz]
        rw [hlift]
        by_cases h1 : z = Function.update x k (z k) <;>
          by_cases h2 : ∀ j : Fin N, j ∉ rest → z j = y j
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
      simp_rw [hterm]
      by_cases hrest : ∀ j : Fin N, j ∉ k :: rest → x j = y j
      · rw [ite_eq_left hrest, List.toFinset_cons, Finset.prod_insert (by simp [List.mem_toFinset, hnd.1])]
        have huniq : ∀ z : QubitVec N,
            (z = Function.update x k (z k) ∧ ∀ j : Fin N, j ∉ rest → z j = y j) ↔
            z = Function.update x k (y k) := by
          intro z; constructor
          · rintro ⟨hz, hr⟩
            have hzk : z k = y k := hr k hnd.1
            rw [hz, hzk]
          · intro hz; subst hz
            refine ⟨by simp, fun j hj => ?_⟩
            by_cases hjk : j = k
            · subst hjk; simp
            · rw [Function.update_of_ne hjk]; exact hrest j (by simp [hjk, hj])
        have hrew : ∀ z : QubitVec N,
            (if z = Function.update x k (z k) ∧ ∀ j : Fin N, j ∉ rest → z j = y j then
              G k (x k) (z k) * ∏ r ∈ rest.toFinset, G r (z r) (y r) else 0) =
            if z = Function.update x k (y k) then
              G k (x k) (y k) * ∏ r ∈ rest.toFinset, G r (x r) (y r) else 0 := by
          intro z
          by_cases hz : z = Function.update x k (y k)
          · rw [ite_eq_left ((huniq z).mpr hz), ite_eq_left hz, hz, Function.update_self]
            congr 1; refine Finset.prod_congr rfl fun r hr => ?_
            have hrk : r ≠ k := fun h => hnd.1 (h ▸ List.mem_toFinset.mp hr)
            rw [Function.update_of_ne hrk]
          · rw [ite_eq_right (mt (huniq z).mp hz), ite_eq_right hz]
        simp_rw [hrew]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [ite_eq_right hrest]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hnot : ¬ (z = Function.update x k (z k) ∧ ∀ j : Fin N, j ∉ rest → z j = y j) := by
          rintro ⟨hz, hr⟩
          apply hrest; intro j hj
          simp only [List.mem_cons, not_or] at hj
          have h1 := congrFun hz j
          rw [Function.update_of_ne hj.1] at h1
          exact h1.symm.trans (hr j hj.2)
        rw [ite_eq_right hnot]

/-- **Linear-Size `S = n + 1` Local-Gate Block Encoding of Any Lifted Majorana Observable (`D4`):**
    Uses `a = 0` ancillas and `S = n + 1` single-qubit Pauli gates on `n + 1` wires:
    - wire `0`: `(majoranaWordSign n T) • (-Y)` (encoding the `-Y` flag AND exact `±1` Majorana sign),
    - wire `j + 1` (`j : Fin n`): `majoranaWordPauli n T j`.
    Eliminates the `S = 1` matrix shortcut (`D4`) with ZERO block-encoding error and ZERO ancillas! -/
def liftedMajoranaLocalCircuitDesc (n : ℕ) (T : Finset (Fin (2 * n))) :
    LocalGateCircuitDesc 0 (n + 1) (n + 1) where
  gates :=
    let sInt : ℤ := if majoranaWordSign n T = 1 then -1 else 1
    have hsInt : sInt = 1 ∨ sInt = -1 := by dsimp [sInt]; split_ifs <;> simp
    signedPauliLocalGate (0 : Fin (0 + (n + 1))) sInt hsInt .Y ::
      (List.finRange n).map fun j =>
        signedPauliLocalGate (⟨j.val + 1, by omega⟩ : Fin (0 + (n + 1))) 1 (Or.inl rfl)
          (majoranaWordPauli n T j)
  hlen := by simp
  haS := Nat.zero_le _

lemma liftedMajoranaLocalCircuitDesc_length (n : ℕ) (T : Finset (Fin (2 * n))) :
    (liftedMajoranaLocalCircuitDesc n T).gates.length = n + 1 := by
  simp [liftedMajoranaLocalCircuitDesc]

/-- **Exact Zero-Block Equality for `liftedMajoranaLocalCircuitDesc`:**
    `zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n T)) =
      (liftFlagHerm (negYFlagOp (majoranaWordHerm n T))).mat` (EXACT, 0 error!). -/
theorem zeroBlock_evalLocalCircuit_liftedMajorana (n : ℕ) (T : Finset (Fin (2 * n))) :
    zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n T)) =
      (liftFlagHerm (negYFlagOp (majoranaWordHerm n T))).mat := by
  let sInt : ℤ := if majoranaWordSign n T = 1 then -1 else 1
  have hsInt_eq : ((sInt : ℝ) : ℂ) = -(majoranaWordSign n T : ℂ) := by
    dsimp only [sInt]
    rcases majoranaWordSign_cases n T with h | h <;> simp [h]
  let G : Fin (0 + (n + 1)) → Matrix Qubit Qubit ℂ := fun k =>
    if hk : k.val = 0 then ((sInt : ℝ) : ℂ) • pauli1Mat .Y
    else pauli1Mat (majoranaWordPauli n T ⟨k.val - 1, by omega⟩)
  have hmap_eq : (liftedMajoranaLocalCircuitDesc n T).gates.map evalLocalGate =
      (List.finRange (0 + (n + 1))).map fun k => liftSubsetMat (singleEmb k) (mat1OfQubit (G k)) := by
    have hfin : List.finRange (0 + (n + 1)) =
        (0 : Fin (0 + (n + 1))) :: (List.finRange n).map (fun j => ⟨j.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => ext; simp
        | succ m => ext; simp
    rw [hfin]
    simp only [liftedMajoranaLocalCircuitDesc, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [evalLocalGate, signedPauliLocalGate, G]; rfl
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, evalLocalGate, signedPauliLocalGate, G, Nat.succ_ne_zero, ↓reduceDIte]
      have hsub : j.val + 1 - 1 = j.val := by omega
      simp [hsub]
  ext v₁ v₂
  have hsplit : ∀ (z : QubitVec 0) (v : QubitVec (n + 1)),
      splitAddEquiv 0 (n + 1) (z, v) = (fun k : Fin (0 + (n + 1)) => v ⟨k.val, by omega⟩) :=
    fun z v => funext fun k => by simp [splitAddEquiv]
  simp only [zeroBlock_apply, evalLocalCircuit, evalLocalCircuitFlat, hmap_eq]
  rw [singleQubitProd_apply G (List.finRange (0 + (n + 1))) (List.nodup_finRange _)]
  have hall : ∀ j : Fin (0 + (n + 1)), j ∉ List.finRange (0 + (n + 1)) →
      splitAddEquiv 0 (n + 1) (0, v₁) j = splitAddEquiv 0 (n + 1) (0, v₂) j :=
    fun j hj => False.elim (hj (List.mem_finRange j))
  rw [ite_eq_left hall, List.toFinset_finRange, hsplit, hsplit]
  have hprod_split :
      (∏ k : Fin (0 + (n + 1)), G k (v₁ ⟨k.val, by omega⟩) (v₂ ⟨k.val, by omega⟩)) =
      G 0 (v₁ 0) (v₂ 0) * ∏ j : Fin n, G ⟨j.val + 1, by omega⟩ (v₁ j.succ) (v₂ j.succ) := by
    let e0 : Fin (n + 1) ≃ Fin (0 + (n + 1)) :=
      { toFun := fun k => ⟨k.val, by omega⟩
        invFun := fun k => ⟨k.val, by omega⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    rw [← Equiv.prod_comp e0, Fin.prod_univ_succ]
    rfl
  rw [hprod_split]
  have h0 : G 0 (v₁ 0) (v₂ 0) = (majoranaWordSign n T : ℂ) * (-pauli1Mat .Y) (v₁ 0) (v₂ 0) := by
    simp only [G, Fin.val_zero, ↓reduceDIte, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, hsInt_eq]
    ring
  have htail : (∏ j : Fin n, G ⟨j.val + 1, by omega⟩ (v₁ j.succ) (v₂ j.succ)) =
      pauliMat (majoranaWordPauli n T) (fun j => v₁ j.succ) (fun j => v₂ j.succ) := by
    rw [pauliMat_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [G, Nat.succ_ne_zero, ↓reduceDIte]
    have hsub : j.val + 1 - 1 = j.val := by omega
    simp [hsub]
  rw [h0, htail]
  change (majoranaWordSign n T : ℂ) * (-pauli1Mat .Y) (v₁ 0) (v₂ 0) *
      pauliMat (majoranaWordPauli n T) (fun j => v₁ j.succ) (fun j => v₂ j.succ) =
    (-pauli1Mat .Y) (v₁ 0) (v₂ 0) * majoranaWord n T (fun j => v₁ j.succ) (fun j => v₂ j.succ)
  rw [majoranaWord_eq_sign_pauli n T, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The Majorana index pair `{0, 2}` for Diagnostic `D4` (`n ≥ 2`). -/
def d4WordSupp {n : ℕ} (hn : 2 ≤ n) : Finset (Fin (2 * n)) :=
  {⟨0, by omega⟩, ⟨2, by omega⟩}

/-- The 3-wire bit-flip map flipping computational bits `0, 1, 2` on `QubitVec (n + 1)` (`n ≥ 2`). -/
def d4Flip012 {n : ℕ} (u : QubitVec (n + 1)) : QubitVec (n + 1) :=
  fun k => if k.val < 3 then 1 - u k else u k

lemma majoranaWord_d4WordSupp {n : ℕ} (hn : 2 ≤ n) :
    majoranaWord n (d4WordSupp hn) =
      pauliMat (Function.update (Function.update (fun _ : Fin n => Pauli1.I) ⟨0, by omega⟩ .Y)
        ⟨1, by omega⟩ .X) := by
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hcard : (d4WordSupp hn).card = 2 := Finset.card_pair hne
  have hsort : (d4WordSupp hn).sort (· ≤ ·) = [⟨0, by omega⟩, ⟨2, by omega⟩] := by
    have hlen : ((d4WordSupp hn).sort (· ≤ ·)).length = 2 := by
      rw [Finset.length_sort, hcard]
    have hnd : ((d4WordSupp hn).sort (· ≤ ·)).Nodup := (d4WordSupp hn).sort_nodup (· ≤ ·)
    have hst : ((d4WordSupp hn).sort (· ≤ ·)).Pairwise (· ≤ ·) := (d4WordSupp hn).pairwise_sort (· ≤ ·)
    cases hl : (d4WordSupp hn).sort (· ≤ ·) with
    | nil => simp [hl] at hlen
    | cons a rest =>
        cases rest with
        | nil => simp [hl] at hlen
        | cons b rest' =>
            cases rest' with
            | cons _ _ => simp [hl] at hlen
            | nil =>
                have ha : a ∈ d4WordSupp hn := (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
                have hb : b ∈ d4WordSupp hn := (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
                rw [hl, List.nodup_cons] at hnd
                rw [hl, List.pairwise_cons] at hst
                have hab_le : a ≤ b := hst.1 b (by simp)
                have hab_ne : a ≠ b := fun h => hnd.1 (by simp [h])
                simp only [d4WordSupp, Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact False.elim (hab_ne rfl)
                · rfl
                · exfalso; exact absurd hab_le (by simp [Fin.le_def])
                · exact False.elim (hab_ne rfl)
  unfold majoranaWord
  rw [hcard, hsort]
  simp only [majoranaPhase, show (2 * (2 - 1) / 2) % 2 = 1 by decide, ↓reduceIte,
    majoranaListProd, Matrix.mul_one, majoranaMat]
  ext x y
  rw [Matrix.smul_apply, pauliMat_mul_apply, pauliMat_apply, smul_eq_mul]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h01 : pauli1Mat .X (x i0) (y i0) = (pauli1Mat .X * pauli1Mat .Z) (x i0) (y i0) → True := fun _ => trivial
  have hXZ : pauli1Mat .X * pauli1Mat .Z = (-Complex.I) • pauli1Mat .Y := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hp0 : ∀ j : Fin n, majoranaPauli n ⟨0, by omega⟩ j = if j = i0 then .X else .I := fun j => by
    unfold majoranaPauli
    by_cases hj : j = i0
    · subst hj; simp [i0]
    · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, hval]
  have hp2 : ∀ j : Fin n, majoranaPauli n ⟨2, by omega⟩ j =
      if j = i0 then .Z else if j = i1 then .X else .I := fun j => by
    unfold majoranaPauli
    by_cases h0 : j = i0
    · subst h0; simp [i0]
    · by_cases h1 : j = i1
      · subst h1; simp [i0, i1, h0]
      · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
        have hnotlt : ¬ (j.val < 2 / 2) := by omega
        have hnot1 : j.val ≠ 2 / 2 := by omega
        simp [h0, h1, hnotlt, hnot1]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
  have hf0 : (pauli1Mat (majoranaPauli n ⟨0, by omega⟩ i0) * pauli1Mat (majoranaPauli n ⟨2, by omega⟩ i0)) (x i0) (y i0) =
      (-Complex.I) * pauli1Mat .Y (x i0) (y i0) := by
    rw [hp0 i0, hp2 i0, ite_eq_left rfl, ite_eq_left rfl, hXZ, Matrix.smul_apply, smul_eq_mul]
  have hf1 : (pauli1Mat (majoranaPauli n ⟨0, by omega⟩ i1) * pauli1Mat (majoranaPauli n ⟨2, by omega⟩ i1)) (x i1) (y i1) =
      pauli1Mat .X (x i1) (y i1) := by
    rw [hp0 i1, hp2 i1, ite_eq_right hi01.symm, ite_eq_right hi01.symm, ite_eq_left rfl, pauli1Mat, Matrix.one_mul]
  have hfrest : ∀ j ∈ (Finset.univ.erase i0).erase i1,
      (pauli1Mat (majoranaPauli n ⟨0, by omega⟩ j) * pauli1Mat (majoranaPauli n ⟨2, by omega⟩ j)) (x j) (y j) =
      pauli1Mat (Function.update (Function.update (fun _ : Fin n => Pauli1.I) i0 .Y) i1 .X j) (x j) (y j) := by
    intro j hj
    have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [hp0 j, hp2 j, ite_eq_right hj0, ite_eq_right hj0, ite_eq_right hj1, Function.update_of_ne hj1, Function.update_of_ne hj0,
      pauli1Mat, Matrix.one_mul]
  rw [hf0, hf1, Finset.prod_congr rfl hfrest, Function.update_of_ne hi01, Function.update_self, Function.update_self]
  have hi_cancel : Complex.I * (-Complex.I) = 1 := by simp
  calc Complex.I * ((-Complex.I * pauli1Mat .Y (x i0) (y i0)) *
        (pauli1Mat .X (x i1) (y i1) *
          ∏ j ∈ (Finset.univ.erase i0).erase i1,
            pauli1Mat (Function.update (Function.update (fun _ => Pauli1.I) i0 .Y) i1 .X j) (x j) (y j)))
      = (Complex.I * (-Complex.I)) * (pauli1Mat .Y (x i0) (y i0) *
        (pauli1Mat .X (x i1) (y i1) *
          ∏ j ∈ (Finset.univ.erase i0).erase i1,
            pauli1Mat (Function.update (Function.update (fun _ => Pauli1.I) i0 .Y) i1 .X j) (x j) (y j))) := by ring
    _ = _ := by rw [hi_cancel, one_mul]

/-- **Diagnostic `D4` Closure (`regression_D4_three_wire_flip_and_S1_impossibility`):**
    For EVERY `n ≥ 2` and `T02 = {0, 2}`:
    1. `majoranaWord n {0, 2} = Y₀ X₁` (exact Jordan–Wigner Pauli string),
    2. On EVERY computational basis state `u : QubitVec (n + 1)`, the `-Y`-flagged observable
       `A := (liftFlagHerm (negYFlagOp (majoranaWordHerm n {0, 2}))).mat` flips ALL THREE distinct
       wires `{0, 1, 2}` (`‖A (d4Flip012 u) u‖ = 1` and `(filter (d4Flip012 u k ≠ u k)).card = 3`),
    3. **Impossibility of `S = 1`:** NO `LocalGateCircuitDesc 0 (n + 1) 1` (single 1- or 2-qubit gate)
       can realize `A` as `zeroBlock (evalLocalCircuit C)`,
    4. **Explicit Linear-Size Witness:** `liftedMajoranaLocalCircuitDesc n {0, 2}` has `a = 0`,
       `gates.length = n + 1` (`3` gates at `n = 2`), and realizes `A` with ZERO error! -/
theorem regression_D4_three_wire_flip_and_S1_impossibility {n : ℕ} (hn : 2 ≤ n) :
    let A := (liftFlagHerm (negYFlagOp (majoranaWordHerm n (d4WordSupp hn)))).mat
    (∀ u : QubitVec (n + 1),
      (Finset.univ.filter (fun k : Fin (n + 1) => d4Flip012 u k ≠ u k)).card = 3 ∧
      ‖A (d4Flip012 u) u‖ = 1) ∧
    (¬ ∃ C : LocalGateCircuitDesc 0 (n + 1) 1, zeroBlock (evalLocalCircuit C) = A) ∧
    ((liftedMajoranaLocalCircuitDesc n (d4WordSupp hn)).gates.length = n + 1 ∧
      zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n (d4WordSupp hn))) = A) := by
  intro A
  have hflip_ne : ∀ (u : QubitVec (n + 1)) (k : Fin (n + 1)), k.val < 3 → d4Flip012 u k ≠ u k := by
    intro u k hk
    simp only [d4Flip012, hk, ↓reduceIte]
    generalize u k = q; fin_cases q <;> decide
  have hcard3 : ∀ u : QubitVec (n + 1),
      (Finset.univ.filter (fun k : Fin (n + 1) => d4Flip012 u k ≠ u k)).card = 3 := by
    intro u
    let k0 : Fin (n + 1) := ⟨0, by omega⟩
    let k1 : Fin (n + 1) := ⟨1, by omega⟩
    let k2 : Fin (n + 1) := ⟨2, by omega⟩
    have hset : Finset.univ.filter (fun k : Fin (n + 1) => d4Flip012 u k ≠ u k) = {k0, k1, k2} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_cases hk : k.val < 3
        · have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        · exfalso; apply hne; simp [d4Flip012, hk]
      · rintro (rfl | rfl | rfl) <;> exact hflip_ne u _ (by simp [k0, k1, k2])
    rw [hset]
    have h01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    have h02 : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
    have h12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hnorm1 : ∀ u : QubitVec (n + 1), ‖A (d4Flip012 u) u‖ = 1 := by
    intro u
    change ‖(-pauli1Mat .Y) (d4Flip012 u 0) (u 0) *
      majoranaWord n (d4WordSupp hn) (fun j => d4Flip012 u j.succ) (fun j => u j.succ)‖ = 1
    rw [majoranaWord_d4WordSupp hn, pauliMat_apply]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∏ j ∈ (Finset.univ.erase i0).erase i1,
        pauli1Mat (Function.update (Function.update (fun _ : Fin n => Pauli1.I) i0 .Y) i1 .X j)
          (d4Flip012 u j.succ) (u j.succ) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hge3 : ¬ ((j.succ : Fin (n + 1)).val < 3) := by
        have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        simp only [Fin.val_succ]; omega
      rw [Function.update_of_ne hj1, Function.update_of_ne hj0]
      have hge3' : ¬ (j.val + 1 < 3) := by simpa [Fin.val_succ] using hge3
      have hfix : d4Flip012 u j.succ = u j.succ := by simp [d4Flip012, hge3']
      rw [hfix]
      simp [pauli1Mat]
    rw [hrest, mul_one, Function.update_of_ne hi01, Function.update_self, Function.update_self]
    have h0 : d4Flip012 u 0 = 1 - u 0 := by simp [d4Flip012]
    have h1 : d4Flip012 u i0.succ = 1 - u i0.succ := by simp [d4Flip012, i0]
    have h2 : d4Flip012 u i1.succ = 1 - u i1.succ := by simp [d4Flip012, i1]
    rw [h0, h1, h2]
    generalize u 0 = q0; generalize u i0.succ = q1; generalize u i1.succ = q2
    fin_cases q0 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y]
  refine ⟨fun u => ⟨hcard3 u, hnorm1 u⟩, ?_,
    liftedMajoranaLocalCircuitDesc_length n (d4WordSupp hn),
    zeroBlock_evalLocalCircuit_liftedMajorana n (d4WordSupp hn)⟩
  -- Impossibility of any `S = 1` local-gate circuit (`LocalGateCircuitDesc 0 (n + 1) 1`)
  rintro ⟨C, hzb⟩
  let u0 : QubitVec (n + 1) := fun _ => 0
  let v0 : QubitVec (n + 1) := d4Flip012 u0
  have hflat : ∀ x y : QubitVec (n + 1),
      evalLocalCircuitFlat C (fun k : Fin (0 + (n + 1)) => x ⟨k.val, by omega⟩)
        (fun k : Fin (0 + (n + 1)) => y ⟨k.val, by omega⟩) = A x y := by
    intro x y
    have h1 := congrFun (congrFun hzb x) y
    simp only [zeroBlock_apply, evalLocalCircuit] at h1
    have hs : ∀ (z : QubitVec 0) (w : QubitVec (n + 1)),
        splitAddEquiv 0 (n + 1) (z, w) = fun k : Fin (0 + (n + 1)) => w ⟨k.val, by omega⟩ :=
      fun z w => funext fun k => by simp [splitAddEquiv]
    rwa [hs _ x, hs _ y] at h1
  have hA_ne : A v0 u0 ≠ 0 := by
    intro h0; have hn1 := hnorm1 u0; rw [h0, norm_zero] at hn1; norm_num at hn1
  have hA_eq_zero : A v0 u0 = 0 := by
    rw [← hflat v0 u0]
    have hlen := C.hlen
    cases hgs : C.gates with
    | nil =>
        simp only [evalLocalCircuitFlat, hgs, List.map_nil, List.prod_nil, Matrix.one_apply]
        have hne : (fun k : Fin (0 + (n + 1)) => v0 ⟨k.val, by omega⟩) ≠
            (fun k : Fin (0 + (n + 1)) => u0 ⟨k.val, by omega⟩) := fun heq =>
          hflip_ne u0 ⟨0, by omega⟩ (by simp) (congrFun heq ⟨0, by omega⟩)
        rw [ite_eq_right hne]
    | cons g rest =>
        rw [hgs] at hlen
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst hrest
        simp only [evalLocalCircuitFlat, hgs, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, Matrix.mul_one]
        cases g with
        | one i U _ _ _ =>
            let k : Fin (0 + (n + 1)) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hki : k ≠ i := by
              intro h; have hv := congrArg Fin.val h
              dsimp only [k] at hv; split_ifs at hv with hi0 <;> simp only at hv <;> omega
            have hk_lt3 : k.val < 3 := by dsimp only [k]; split_ifs <;> simp only <;> omega
            simp only [evalLocalGate, liftSubsetMat]
            have hnot : ¬ ∀ j : Fin (0 + (n + 1)), j ∉ Set.range (singleEmb i) →
                v0 ⟨j.val, by omega⟩ = u0 ⟨j.val, by omega⟩ := by
              intro hall
              exact hflip_ne u0 ⟨k.val, by omega⟩ hk_lt3 (hall k (by rintro ⟨_, hr⟩; exact hki hr.symm))
            rw [ite_eq_right hnot]
        | two i j hne U _ _ _ =>
            let k : Fin (0 + (n + 1)) :=
              if i.val ≠ 0 ∧ j.val ≠ 0 then ⟨0, by omega⟩
              else if i.val ≠ 1 ∧ j.val ≠ 1 then ⟨1, by omega⟩
              else ⟨2, by omega⟩
            have hki : k ≠ i := by
              intro h; have hv := congrArg Fin.val h
              have hij : i.val ≠ j.val := fun hval => hne (Fin.ext hval)
              dsimp only [k] at hv; split_ifs at hv <;> simp only at hv <;> omega
            have hkj : k ≠ j := by
              intro h; have hv := congrArg Fin.val h
              have hij : i.val ≠ j.val := fun hval => hne (Fin.ext hval)
              dsimp only [k] at hv; split_ifs at hv <;> simp only at hv <;> omega
            have hk_lt3 : k.val < 3 := by dsimp only [k]; split_ifs <;> simp only <;> omega
            simp only [evalLocalGate, liftSubsetMat]
            have hnot : ¬ ∀ r : Fin (0 + (n + 1)), r ∉ Set.range (pairEmb i j hne) →
                v0 ⟨r.val, by omega⟩ = u0 ⟨r.val, by omega⟩ := by
              intro hall
              apply hflip_ne u0 ⟨k.val, by omega⟩ hk_lt3
              refine hall k ?_
              rintro ⟨idx, hidx⟩
              fin_cases idx
              · exact hki hidx.symm
              · exact hkj hidx.symm
            rw [ite_eq_right hnot]
  exact hA_ne hA_eq_zero

/-- Concrete `n = 2` specialization of `D4` (`3`-qubit flagged observable, `S = 1` impossible,
    `S = 3` exact linear-size realization). -/
theorem regression_D4_n2 :
    let A := (liftFlagHerm (negYFlagOp (majoranaWordHerm 2 (d4WordSupp (le_refl 2))))).mat
    (∀ u : QubitVec 3,
      (Finset.univ.filter (fun k : Fin 3 => d4Flip012 u k ≠ u k)).card = 3 ∧
      ‖A (d4Flip012 u) u‖ = 1) ∧
    (¬ ∃ C : LocalGateCircuitDesc 0 3 1, zeroBlock (evalLocalCircuit C) = A) ∧
    ((liftedMajoranaLocalCircuitDesc 2 (d4WordSupp (le_refl 2))).gates.length = 3 ∧
      zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc 2 (d4WordSupp (le_refl 2)))) = A) :=
  regression_D4_three_wire_flip_and_S1_impossibility (le_refl 2)

end LinearSizeLocalCircuitAndD4

/-! ## Section 3: Realized-Circuit Table 3 Row 3 (`S = n + 1`, ZERO `S = 1` Matrix Shortcut) -/

section Row3RealizedCircuits

private def row3RealC_B_raw : ℝ := (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ)
private def row3RealC_N_raw : ℝ := (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ)
private def row3RealC_batch : ℝ := 104976 * row3RealC_B_raw
private def row3RealC_copy : ℝ := 1049760 * row3RealC_N_raw
private def row3RealC_space : ℝ := (2 : ℝ) ^ (89 : ℕ) * 10 ^ 8
private def row3RealC_W_base : ℝ :=
  max 1 sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
    (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ)
private def row3RealC_work : ℝ :=
  row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) * 10 ^ 10 +
    (row3RealC_copy + 1) ^ 2 * 10 ^ 10

private lemma row3Real_allWords_circuits {n : ℕ} (hn : 2 ≤ n) :
    ∃ (allWords : Finset (Finset (Fin (2 * n)))) (M : ℕ) (eWords : Fin M ≃ allWords)
      (C : Fin M → LocalGateCircuitDesc 0 (n + 1) (n + 1))
      (liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ),
      1 ≤ M ∧ M ≤ 2 * (2 * n) ^ 4 ∧
      (∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords) ∧
      (∀ idx : Fin M, (C idx).gates.length = n + 1) ∧
      (∀ idx : Fin M, liftedObs idx = liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1))) ∧
      (∀ idx : Fin M, ‖(liftedObs idx).mat‖ ≤ 1) ∧
      (∀ idx : Fin M, zeroBlock (evalLocalCircuit (C idx)) = (liftedObs idx).mat) := by
  let allWords : Finset (Finset (Fin (2 * n))) :=
    (Finset.univ : Finset (Fin (2 * n))).powersetCard 2 ∪
      (Finset.univ : Finset (Fin (2 * n))).powersetCard 4
  have hM1 : 1 ≤ allWords.card := by
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n))) ∈ allWords := by
      apply Finset.mem_union_left
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)]
    exact Finset.card_pos.mpr ⟨_, hpair⟩
  have hM_le : allWords.card ≤ 2 * (2 * n) ^ 4 := by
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
  let eWords : Fin allWords.card ≃ allWords :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allWords)).symm
  have hnorm : ∀ T : Finset (Fin (2 * n)),
      ‖(liftFlagHerm (negYFlagOp (majoranaWordHerm n T))).mat‖ ≤ 1 := fun T => by
    have hbase_u : (majoranaWordHerm n T).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (majoranaWordHerm n T).H.eq]
      exact majoranaWord_sq_one n T
    exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (unitary_l2_opNorm_le_one hbase_u)
  refine ⟨allWords, allWords.card, eWords,
    fun idx => liftedMajoranaLocalCircuitDesc n (eWords idx).1,
    fun idx => liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1)),
    hM1, hM_le, ?_, fun idx => liftedMajoranaLocalCircuitDesc_length n (eWords idx).1,
    fun _ => rfl, fun idx => hnorm (eWords idx).1,
    fun idx => zeroBlock_evalLocalCircuit_liftedMajorana n (eWords idx).1⟩
  intro T hTcard
  rcases hTcard with h2 | h4
  · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)

private lemma row3Real_log_bounds {n M : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hM1 : 1 ≤ M)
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
    have h1 := WUP.Foundations.paperLog_mono hM_pos hM_r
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
    have h1 := WUP.Foundations.paperLog_mono (div_pos hM_pos (div_pos hδ0 zero_lt_two)) hdiv_le
    have h64n3 : (1 : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
      linarith
    have hnd : (1 : ℝ) ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have h2 := paperLog_mul_le h64n3 hnd
    have h3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 64) (one_le_pow₀ hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3)
    have h4 : paperLog ((n : ℝ) ^ 3) ≤ 3 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le hn_ge1 3
    have hmono_n : paperLog (n : ℝ) ≤ paperLog ((n : ℝ) / δ) :=
      WUP.Foundations.paperLog_mono (by linarith) (by rw [le_div_iff₀ hδ0]; nlinarith only [hn2, hδ0, hδ1])
    have hplnd_ge1 : (1 : ℝ) ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    linarith only [h1, h2, h3, h4, hlog64, hmono_n, hplnd_ge1]
  exact ⟨hplM, hplMd⟩

private lemma row3Real_space_le {n M dataWidth extraAuxWidth pk : ℕ} {η L X : ℝ}
    (hM1 : 1 ≤ M) (hL_pos : 0 < L) (hη_eq : η = 1 / (4 * L))
    (hX_ge1 : 1 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hL_le_X : L ≤ X)
    (hM_X4 : (M : ℝ) ≤ 32 * X ^ 4) (hplM_18X : paperLog (M : ℝ) ≤ 18 * X)
    (hpk : pk ≤ dataWidth + extraAuxWidth)
    (hdata : (dataWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2))
    (haux : (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (71 : ℕ) * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / η))) :
    (pk : ℝ) ≤ row3RealC_space * X ^ 7 := by
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by rw [hη_eq]; field_simp [hL_pos.ne']; ring
  have hplMη_le : paperLog ((M : ℝ) / η) ≤ 18 * X := by
    have hdiv : (M : ℝ) / η = 4 * L * (M : ℝ) := by rw [hη_eq]; field_simp [hL_pos.ne']
    rw [hdiv]
    have h128 : 4 * L * (M : ℝ) ≤ 128 * X ^ 5 := by
      have hm := mul_le_mul_of_nonneg_left hM_X4 (by positivity : (0 : ℝ) ≤ 4 * L)
      have hm2 := mul_le_mul_of_nonneg_right hL_le_X (show (0 : ℝ) ≤ 128 * X ^ 4 by positivity)
      linarith only [hm, hm2, show 4 * L * (32 * X ^ 4) = L * (128 * X ^ 4) by ring,
        show X * (128 * X ^ 4) = 128 * X ^ 5 by ring]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hmono := WUP.Foundations.paperLog_mono (by positivity) h128
    have hmul := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 128) (one_le_pow₀ hX_ge1 : (1 : ℝ) ≤ X ^ 5)
    have hlog128 : paperLog 128 = 7 := by
      rw [paperLog_eq_logb (by norm_num), show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h5 : paperLog (X ^ 5) ≤ 5 * paperLog X := by simpa using paperLog_pow_le hX_ge1 5
    have hX2 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, hmul, hlog128, h5, hX2, hX_ge1]
  have hterm_data : ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ 4 * 10 ^ 6 * X ^ 7 := by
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
  have hterm_aux : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / η) ≤ 100 * X ^ 7 := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
    have hX17 : X ≤ X ^ 7 := by
      have : X ^ 7 = X * X ^ 6 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 6), hX_nn]
    have hX47 : X ^ 4 ≤ X ^ 7 := by
      have : X ^ 7 = X ^ 4 * X ^ 3 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 3), pow_nonneg hX_nn 4]
    linarith only [hn1_le, hM_X4, hplMη_le, hX17, hX47, pow_nonneg hX_nn 7]
  have hpow71 : (2 : ℝ) ^ (71 : ℕ) ≤ (2 : ℝ) ^ (89 : ℕ) :=
    pow_le_pow_right₀ one_le_two (by decide)
  have hdata2 : (dataWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (4 * 10 ^ 6 * X ^ 7) :=
    hdata.trans (mul_le_mul_of_nonneg_left hterm_data (by positivity))
  have haux2 : (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (100 * X ^ 7) :=
    haux.trans (mul_le_mul hpow71 hterm_aux
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (paperLog_pos _).le)
      (by positivity))
  have hpk_r : (pk : ℝ) ≤ (dataWidth : ℝ) + (extraAuxWidth : ℝ) := by exact_mod_cast hpk
  have hnn : 0 ≤ (2 : ℝ) ^ (89 : ℕ) * X ^ 7 := mul_nonneg (by positivity) (pow_nonneg hX_nn 7)
  unfold row3RealC_space
  linarith only [hpk_r, hdata2, haux2, hnn,
    show (2 : ℝ) ^ (89 : ℕ) * (4 * 10 ^ 6 * X ^ 7) = 4000000 * ((2 : ℝ) ^ (89 : ℕ) * X ^ 7) by ring,
    show (2 : ℝ) ^ (89 : ℕ) * (100 * X ^ 7) = 100 * ((2 : ℝ) ^ (89 : ℕ) * X ^ 7) by ring,
    show (2 : ℝ) ^ (89 : ℕ) * 10 ^ 8 * X ^ 7 = 100000000 * ((2 : ℝ) ^ (89 : ℕ) * X ^ 7) by ring]

private lemma row3Real_work_partA_le {n M wk0 : ℕ} {η L δ X : ℝ}
    (hL_pos : 0 < L) (hη_eq : η = 1 / (4 * L))
    (hX_ge4 : 4 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hL_le_X : L ≤ X)
    (hM_X4 : (M : ℝ) ≤ 32 * X ^ 4) (hplMd_30X : paperLog ((M : ℝ) / (δ / 2)) ≤ 30 * X)
    (hw0 : (wk0 : ℝ) ≤
      sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
        (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
        (paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
        ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
          (finiteSolovayKitaevInstance.polyDeg + 13)) :
    (wk0 : ℝ) ≤ row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) * 10 ^ 10 *
      X ^ (finiteSolovayKitaevInstance.polyDeg + 25) := by
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by rw [hη_eq]; field_simp [hL_pos.ne']; ring
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
  have hplMd2 : (paperLog ((M : ℝ) / (δ / 2))) ^ 2 ≤ 900 * X ^ 2 := by
    have h := pow_le_pow_left₀ (paperLog_pos _).le hplMd_30X 2
    linarith only [h, show (30 * X) ^ 2 = 900 * X ^ 2 by ring]
  have hM2Sη : (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η ≤ 8192 * X ^ 10 := by
    have hrew : (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η = 4 * L * (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
      rw [hη_eq]; field_simp [hL_pos.ne']
    rw [hrew]
    have hM2 : (M : ℝ) ^ 2 ≤ (32 * X ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_X4 2
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_le_X (by norm_num : (0 : ℝ) ≤ 4)) hM2
      (sq_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hn1_le (Nat.cast_nonneg _) (by positivity)
    linarith only [hm2, show ((4 * X) * (32 * X ^ 4) ^ 2) * (2 * X) = 8192 * X ^ 10 by ring]
  have hMnη2 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2 ≤ 1024 * X ^ 10 := by
    rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
    have hL2 : 16 * L ^ 2 ≤ 16 * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_X 2) (by norm_num)
    have hm1 := mul_le_mul hM_X4 hn1_le (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hL2 (by positivity) (by positivity)
    have hX710 : X ^ 7 ≤ X ^ 10 := by
      have : X ^ 10 = X ^ 7 * X ^ 3 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 3), pow_nonneg hX_nn 7]
    linarith only [hm2, hX710, show (32 * X ^ 4 * (2 * X)) * (16 * X ^ 2) = 1024 * X ^ 7 by ring]
  have hLgate_le : paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η)) ≤ 22 * X := by
    have harg : max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η) ≤ 512 * X ^ 7 := by
      apply max_le
      · have : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ hX_ge1
        linarith
      · have hrew : (M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η =
            4 * L * (M : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
          rw [hη_eq]; field_simp [hL_pos.ne']
        rw [hrew]
        have hn2X : ((n + 2 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge4]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_le_X (by norm_num : (0 : ℝ) ≤ 4)) hM_X4
          (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul hm1 hn2X (Nat.cast_nonneg _) (by positivity)
        have hm3 := mul_le_mul hm2 hn1_le (Nat.cast_nonneg _) (by positivity)
        linarith only [hm3, show (4 * X * (32 * X ^ 4) * (2 * X)) * (2 * X) = 512 * X ^ 7 by ring]
    have hmono := WUP.Foundations.paperLog_mono (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) harg
    have hmul := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 512) (one_le_pow₀ hX_ge1 : (1 : ℝ) ≤ X ^ 7)
    have hlog512 : paperLog 512 = 9 := by
      rw [paperLog_eq_logb (by norm_num), show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h7 : paperLog (X ^ 7) ≤ 7 * paperLog X := by simpa using paperLog_pow_le hX_ge1 7
    have hX2 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, hmul, hlog512, h7, hX2, hX_ge4]
  have hLgate_pow : (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
        (finiteSolovayKitaevInstance.polyDeg + 13) ≤
      (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) * X ^ (finiteSolovayKitaevInstance.polyDeg + 13) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (paperLog_pos _).le hLgate_le _
  have hC_le : sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
        (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) ≤ row3RealC_W_base := by
    unfold row3RealC_W_base
    have h1 : sharpRetainedStageWorkConst ≤ max 1 sharpRetainedStageWorkConst := le_max_right _ _
    have h2 : (0 : ℝ) ≤ max 1 finiteSolovayKitaevInstance.constC *
        (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) := by
      have : (0 : ℝ) ≤ max 1 finiteSolovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
      positivity
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith only [this,
      show sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
          (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) =
        sharpRetainedStageWorkConst * (max 1 finiteSolovayKitaevInstance.constC *
          (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ)) by ring,
      show max 1 sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
          (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) =
        max 1 sharpRetainedStageWorkConst * (max 1 finiteSolovayKitaevInstance.constC *
          (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ)) by ring]
  have hC_W_nn : 0 ≤ row3RealC_W_base := by
    unfold row3RealC_W_base
    have : (0 : ℝ) ≤ max 1 sharpRetainedStageWorkConst := le_trans zero_le_one (le_max_left _ _)
    have : (0 : ℝ) ≤ max 1 finiteSolovayKitaevInstance.constC := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hmid : (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2 ≤ 9216 * X ^ 10 := by
    linarith only [hM2Sη, hMnη2]
  have hprod1 : (paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
        ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
          (finiteSolovayKitaevInstance.polyDeg + 13) ≤
      (900 * 9216 : ℝ) * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
        X ^ (finiteSolovayKitaevInstance.polyDeg + 25) := by
    have hm1 := mul_le_mul hplMd2 hmid (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hLgate_pow (pow_nonneg (paperLog_pos _).le _) (by positivity)
    have hpow_eq : X ^ 2 * X ^ 10 * X ^ (finiteSolovayKitaevInstance.polyDeg + 13) =
        X ^ (finiteSolovayKitaevInstance.polyDeg + 25) := by
      rw [← pow_add, ← pow_add,
        show 2 + 10 + (finiteSolovayKitaevInstance.polyDeg + 13) =
          finiteSolovayKitaevInstance.polyDeg + 25 by omega]
    calc _ ≤ (900 * X ^ 2 * (9216 * X ^ 10)) *
            ((22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
              X ^ (finiteSolovayKitaevInstance.polyDeg + 13)) := hm2
      _ = (900 * 9216 : ℝ) * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
            (X ^ 2 * X ^ 10 * X ^ (finiteSolovayKitaevInstance.polyDeg + 13)) := by ring
      _ = _ := by rw [hpow_eq]
  have hprod1_nn : 0 ≤ (paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
        ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
          (finiteSolovayKitaevInstance.polyDeg + 13) :=
    mul_nonneg (mul_nonneg (pow_nonneg (paperLog_pos _).le 2) (by positivity)) (pow_nonneg (paperLog_pos _).le _)
  have hfull := mul_le_mul hC_le hprod1 hprod1_nn hC_W_nn
  have hnnW : 0 ≤ row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
      X ^ (finiteSolovayKitaevInstance.polyDeg + 25) :=
    mul_nonneg (mul_nonneg hC_W_nn (by positivity)) (pow_nonneg hX_nn _)
  calc (wk0 : ℝ)
      ≤ (sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
          (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ)) *
        ((paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
          ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
            (finiteSolovayKitaevInstance.polyDeg + 13)) := by
        linarith only [hw0,
          show sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
              (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
              (paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
              ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
                (finiteSolovayKitaevInstance.polyDeg + 13) =
            (sharpRetainedStageWorkConst * max 1 finiteSolovayKitaevInstance.constC *
              (16800 : ℝ) ^ finiteSolovayKitaevInstance.polyDeg * (2 : ℝ) ^ (180 : ℕ)) *
            ((paperLog ((M : ℝ) / (δ / 2))) ^ 2 *
              ((M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) / η + (M : ℝ) * ((n + 1 : ℕ) : ℝ) / η ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / η))) ^
                (finiteSolovayKitaevInstance.polyDeg + 13)) by ring]
    _ ≤ row3RealC_W_base * ((900 * 9216 : ℝ) * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
          X ^ (finiteSolovayKitaevInstance.polyDeg + 25)) := hfull
    _ ≤ row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) * 10 ^ 10 *
          X ^ (finiteSolovayKitaevInstance.polyDeg + 25) := by
        linarith only [hnnW,
          show row3RealC_W_base * ((900 * 9216 : ℝ) * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
              X ^ (finiteSolovayKitaevInstance.polyDeg + 25)) =
            (900 * 9216 : ℝ) * (row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
              X ^ (finiteSolovayKitaevInstance.polyDeg + 25)) by ring,
          show row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) * 10 ^ 10 *
              X ^ (finiteSolovayKitaevInstance.polyDeg + 25) =
            (10 ^ 10 : ℝ) * (row3RealC_W_base * (22 : ℝ) ^ (finiteSolovayKitaevInstance.polyDeg + 13) *
              X ^ (finiteSolovayKitaevInstance.polyDeg + 25)) by ring]

private lemma row3Real_pauli_decomp {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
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

private lemma row3Real_dyadic_slack_and_bits {T_H N_max : ℕ} {δ X C_copy : ℝ}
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
    have hmono := WUP.Foundations.paperLog_mono (lt_of_lt_of_le (by linarith : (0 : ℝ) < 2) (hA_ge2.trans (Nat.le_ceil A))) hceil_le
    have h1X8 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX_ge1
    have hC1 : (1 : ℝ) ≤ C_copy + 1 := by linarith
    have h600 : (1 : ℝ) ≤ 600 * (C_copy + 1) * X ^ 8 := by nlinarith only [hC1, h1X8]
    have hm1 := paperLog_mul_le h600 (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
    have hm2 := paperLog_mul_le (by nlinarith only [hC1] : (1 : ℝ) ≤ 600 * (C_copy + 1)) h1X8
    have hm3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 600) hC1
    have hlog600 : paperLog 600 ≤ 10 := by
      have h1 := WUP.Foundations.paperLog_mono (by norm_num : (0 : ℝ) < 600) (by norm_num : (600 : ℝ) ≤ 1024)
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

private lemma row3Real_work_partB_le {n T_H pBits cop D_work : ℕ} {X C_copy : ℝ}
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

private lemma row3Real_accuracy_core {n M B_r N_max prepG prepB postB : ℕ} {isOcc : Fin n → Bool}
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

/-- **Table 3 Row 3 — Realized Linear-Size `S = n + 1` Local-Gate Block Encodings (`D4` Discharged):**
    Replaces the `S = 1` matrix shortcut in `Table3Compiled.lean` with our genuine `a = 0, S = n + 1`
    `LocalGateCircuitDesc` block encodings (`liftedMajoranaLocalCircuitDesc`) wired directly into
    `WUP.GeneralTomography.thm_main2_of_realized_circuits` (Branch 1, retained `q = 2`), pulled back
    through exact `pBits`-bit dyadic weights and pure-Clifford reversed-shift flag words
    (`revShiftFlagWord_pureClifford`, `≤ 8n + 5` gates)! -/
theorem table3_row3_realized_circuits_compiled :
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
          (pBits : ℕ) (pDyad : ProbDistribution (Bool × Fin (Fintype.card H.ι)))
          (cP : Fin (Fintype.card H.ι) → ℝ) (PP : Fin (Fintype.card H.ι) → PauliString n),
          (∀ bl, IsPureClifford (revShiftFlagWord cP PP bl) ∧ (revShiftFlagWord cP PP bl).length ≤ 8 * n + 5) ∧
          (∀ T : Finset (Fin (2 * n)),
            (liftedMajoranaLocalCircuitDesc n T).gates.length = n + 1 ∧
            zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n T)) =
              (liftFlagHerm (negYFlagOp (majoranaWordHerm n T))).mat) ∧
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
  have hCBraw_pos : 0 < row3RealC_B_raw := by unfold row3RealC_B_raw; positivity
  have hCNraw_pos : 0 < row3RealC_N_raw := by unfold row3RealC_N_raw; positivity
  have hCB_pos : 0 < row3RealC_batch := by unfold row3RealC_batch; positivity
  have hCN_pos : 0 < row3RealC_copy := by unfold row3RealC_copy; positivity
  have hCS_pos : 0 < row3RealC_space := by unfold row3RealC_space; positivity
  have hCWbase_pos : 0 < row3RealC_W_base := by
    unfold row3RealC_W_base
    have h1 : (0 : ℝ) < max 1 sharpRetainedStageWorkConst := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : (0 : ℝ) < max 1 finiteSolovayKitaevInstance.constC := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hCW_pos : 0 < row3RealC_work := by unfold row3RealC_work; positivity
  refine ⟨row3RealC_copy, row3RealC_batch, row3RealC_space, row3RealC_work, 7,
    finiteSolovayKitaevInstance.polyDeg + 25, hCN_pos, hCB_pos, hCS_pos, hCW_pos, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hδ0 hδ1 L X
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < L := by linarith
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_le1 : δ / 2 ≤ 1 := by linarith
  obtain ⟨cP, PP, hlam_eq, hlam_pos, hH_eq⟩ := row3Real_pauli_decomp H hlam
  obtain ⟨allWords, M, eWords, C_circ, liftedObs, hM1, hM_le, hallMem, _hClen, hlifted_eq,
    hlifted_norm, hC_zb⟩ := row3Real_allWords_circuits hn
  let η : ℝ := 1 / (4 * L)
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  -- Invoke realized-circuit `thm_main2_of_realized_circuits` with `a = 0, S = n + 1, k_q = 1`!
  have hmain := (thm_main2_of_realized_circuits (n := n + 1) (M := M) (a := 0) (S := n + 1) (k_q := 1)
    (ε := η) (δ := δ / 2) (by omega) hM1 (Nat.zero_le _) (by omega) hη0 hη1 hδ2_pos hδ2_le1
    le_rfl (by simp) C_circ liftedObs hlifted_norm hC_zb).1
  rcases hmain with ⟨_, B_r, dataWidth, extraAuxWidth, _, _, P_r, _, hB_raw, _, hPeak_raw,
    hData_raw, hAux_raw, _, _, _, hCop_raw, _, hWork_raw, hFail_raw⟩
  obtain ⟨hplM, hplMd⟩ := row3Real_log_bounds hn hM1 hM_le hδ0 hδ1
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by
    dsimp only [η]; field_simp [hL_pos.ne']; ring
  have hB_bd : (B_r : ℝ) ≤ row3RealC_batch * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by
    have hB_raw' : (B_r : ℝ) ≤ row3RealC_B_raw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := hB_raw
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hdiv : (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ (9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right hpow4 (by positivity)
    have hm := mul_le_mul_of_nonneg_left hdiv hCBraw_pos.le
    have hrew1 : row3RealC_B_raw * ((paperLog (M : ℝ)) ^ 4 / η ^ 2) =
        row3RealC_B_raw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := by ring
    have hrew2 : row3RealC_B_raw * ((9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2)) =
        row3RealC_batch * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by unfold row3RealC_batch; ring
    linarith only [hB_raw', hm, hrew1, hrew2]
  have hCop_bd : ∀ τ₀ : P_r.Transcript,
      (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        row3RealC_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by
    intro τ₀
    have hCop_raw' : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        row3RealC_N_raw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := hCop_raw τ₀
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hprod : (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 ≤
        ((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpow4 hplMd (paperLog_pos _).le (pow_nonneg (by have := paperLog_pos (n : ℝ); positivity) 4))
        (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCNraw_pos.le
    have hrew1 : row3RealC_N_raw * ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2) =
        row3RealC_N_raw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := by ring
    have hrew2 : row3RealC_N_raw * (((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2)) =
        row3RealC_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by unfold row3RealC_copy; ring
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
      (N_max : ℝ) ≤ row3RealC_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) :=
    ⟨Nat.floor (row3RealC_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)),
     fun τ₀ => Nat.le_floor (hCop_bd τ₀),
     Nat.floor_le (by have := paperLog_pos (n : ℝ); have := paperLog_pos ((n : ℝ) / δ); positivity)⟩
  have hN_X7 : (N_max : ℝ) ≤ 48 * row3RealC_copy * X ^ 7 := by
    have hL2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
    have hpln4 : (paperLog (n : ℝ)) ^ 4 ≤ (2 * X) ^ 4 := pow_le_pow_left₀ (paperLog_pos _).le hpln_le_2X 4
    have hprod := mul_le_mul (mul_le_mul hL2 hpln4 (pow_nonneg (paperLog_pos _).le 4) (sq_nonneg X))
      hplnd_le_3X (paperLog_pos _).le (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCN_pos.le
    linarith only [hN_le_real, hm,
      show row3RealC_copy * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) =
        row3RealC_copy * (L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) by ring,
      show row3RealC_copy * (X ^ 2 * (2 * X) ^ 4 * (3 * X)) = 48 * row3RealC_copy * X ^ 7 by ring]
  obtain ⟨pBits, pDyad, hpDyad_is, htv_slack, hpBits_le⟩ :=
    row3Real_dyadic_slack_and_bits (revShiftJointDist cP hlam_pos) hδ0 hδ1 hCN_pos hX_ge1 hTH_le_X hpld_le_X hN_X7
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
  refine ⟨B_r, P_row3, pBits, pDyad, cP, PP,
    fun bl => ⟨revShiftFlagWord_pureClifford cP PP bl, revShiftFlagWord_length_le cP PP bl⟩,
    fun T => ⟨liftedMajoranaLocalCircuitDesc_length n T, zeroBlock_evalLocalCircuit_liftedMajorana n T⟩,
    hpDyad_is, hB_bd, ?_, ?_, ?_, ?_⟩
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
    exact row3Real_space_le hM1 hL_pos rfl hX_ge1 hn_le_X hL_le_X hM_X4
      (by linarith only [hplM, hpln_le_2X]) (hPeak_raw τ₀) hData_raw hAux_raw
  · intro τ
    obtain ⟨τ₀, _, _, _, hwk⟩ :=
      costedPullbackProtocol_counters pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
        fOut prepG prepB postB P_r τ
    have hwk_r : (CostedBatchProtocol.transcriptWork τ : ℝ) =
        (CostedBatchProtocol.transcriptWork τ₀ : ℝ) +
          ((CostedBatchProtocol.transcriptCopies τ₀ : ℝ) * ((prepG : ℝ) + (prepB : ℝ)) + (postB : ℝ)) := by
      rw [hwk, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, add_assoc]
    have hPartA := row3Real_work_partA_le hL_pos rfl hX_ge4 hn_le_X hL_le_X hM_X4
      (by linarith only [hplMd, hplnd_le_3X]) (hWork_raw τ₀)
    have hcop_X7 : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤ 48 * (row3RealC_copy + 1) * X ^ 7 := by
      have h1 : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hN_cap τ₀
      have hX7 : 0 ≤ X ^ 7 := pow_nonneg (by linarith) 7
      linarith only [h1, hN_X7, hX7]
    have hPartB := row3Real_work_partB_le (D_work := finiteSolovayKitaevInstance.polyDeg + 25)
      (by omega) hCN_pos hX_ge1 hn_le_X hTH_le_X hpBits_le hcop_X7
    rw [hwk_r, row3RealC_work, add_mul]
    exact add_le_add hPartA hPartB
  · intro ρ
    exact row3Real_accuracy_core hne H hlam hε rfl cP PP hlam_eq hlam_pos hH_eq
      allWords eWords hallMem liftedObs hlifted_eq P_r hN_cap pDyad htv_slack hFail_raw ρ

end Row3RealizedCircuits

end WUP.FermionicPool
