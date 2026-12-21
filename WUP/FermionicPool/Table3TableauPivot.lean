import WUP.FermionicPool.Table3TableauPivotInvariant
import WUP.FermionicPool.Table3TableauConj

/-!
# Deterministic simultaneous Clifford diagonalization

Each of n rounds scans k rows, enables the gates for the selected pivot,
propagates every signed row, and removes the leading coordinate. The signs
are composed with one XOR per row. The last output comprises the word and
one signed parity mask for each original row.
-/

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations

variable {n k : ℕ}

abbrev TableauDiagResult (n k : ℕ) :=
  List (CliffordTGate n) × (Fin k → Bool) × (Fin k → Fin n → Bool)

private def tableauJoin (w : List (CliffordTGate (n + 1)))
    (rows : Fin k → Bool × PauliString (n + 1)) (tail : TableauDiagResult n k) :
    BitComp (TableauDiagResult (n + 1) k) :=
  (BitComp.mapFin k fun r =>
    (bXor (rows r).1 (tail.2.1 r)).bind fun sign =>
    (pauli1EqBit ((rows r).2 0) .Z).map fun head => (sign, head)).map fun out =>
    (shiftCliffordTWord tail.1 ++ w, fun r => (out r).1, fun r => Fin.cons (out r).2 (tail.2.2 r))

private lemma tableauJoin_val (w : List (CliffordTGate (n + 1)))
    (rows : Fin k → Bool × PauliString (n + 1)) (tail : TableauDiagResult n k) :
    (tableauJoin w rows tail).val =
      (shiftCliffordTWord tail.1 ++ w, fun r => xor (rows r).1 (tail.2.1 r),
        fun r => Fin.cons (decide ((rows r).2 0 = .Z)) (tail.2.2 r)) := by
  simp only [tableauJoin, BitComp.map_val, BitComp.mapFin_val, BitComp.bind_val,
    pauli1EqBit_val, bXor]

private lemma tableauJoin_steps (w : List (CliffordTGate (n + 1)))
    (rows : Fin k → Bool × PauliString (n + 1)) (tail : TableauDiagResult n k) :
    (tableauJoin w rows tail).steps = k * 6 := by
  simp [tableauJoin, BitComp.mapFin_steps_eq, bXor, pauli1EqBit_steps]

/-- Compile the complete measurement, including each signed parity mask.
The algorithm is total. Only the semantic theorem assumes commutation. -/
def tableauDiag {k : ℕ} : {n : ℕ} → (Fin k → PauliString n) → BitComp (TableauDiagResult n k)
  | 0, _ => BitComp.pure ([], fun _ => false, fun _ _ => false)
  | n + 1, P =>
      (tableauPivot P).bind fun w =>
      (BitComp.mapFin k fun r => tableauConj w (P r)).bind fun rows =>
      (tableauDiag (n := n) (fun r j => (rows r).2 j.succ)).bind (tableauJoin w rows)

private lemma tableauDiag_val_succ (P : Fin k → PauliString (n + 1)) :
    (tableauDiag P).val =
      (tableauJoin (tableauPivot P).val (fun r => (tableauConj (tableauPivot P).val (P r)).val)
        (tableauDiag (n := n) (fun r j => (tableauConj (tableauPivot P).val (P r)).val.2 j.succ)).val).val := by
  rw [tableauDiag]
  simp only [BitComp.bind_val]
  rw [show (BitComp.mapFin k (fun r => tableauConj (tableauPivot P).val (P r))).val =
      (fun r => (tableauConj (tableauPivot P).val (P r)).val) from
      funext (BitComp.mapFin_val k _)]

/-- Cubic in the number of wires and linear in the number of rows,
including when there are no active pivots. -/
theorem tableauDiag_steps (P : Fin k → PauliString n) :
    (tableauDiag P).steps ≤ 11000 * n ^ 3 * (k + 1) := by
  induction n with
  | zero => simp [tableauDiag]
  | succ n ih =>
    rw [tableauDiag]
    simp only [BitComp.bind_steps, tableauPivot_steps, tableauJoin_steps]
    have hc : (BitComp.mapFin k fun r => tableauConj (tableauPivot P).val (P r)).steps ≤
        k * (1000 * (n + 1 + 1) * (4 * (n + 1) + 1)) := by
      refine BitComp.mapFin_steps_le _ _ _ fun r => (tableauConj_steps _ _).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (tableauPivot_length P) _)
    refine (Nat.add_le_add le_rfl (Nat.add_le_add hc (Nat.add_le_add (ih _) le_rfl))).trans ?_
    ring_nf
    omega

theorem tableauDiag_steps_le (P : Fin k → PauliString n) :
    (tableauDiag P).steps ≤ 1000000 * (n + k + 1) ^ 6 := by
  refine (tableauDiag_steps P).trans ?_
  calc
    _ ≤ 1000000 * (n + k + 1) ^ 3 * (n + k + 1) := by gcongr <;> omega
    _ = 1000000 * (n + k + 1) ^ 4 := by ring
    _ ≤ _ := by gcongr; omega


private lemma tableauCompose (w : List (CliffordTGate (n + 1))) (v : List (CliffordTGate n))
    (P Q : PauliString (n + 1)) (a b : Bool) (mask : Fin n → Bool)
    (hd : Q 0 = .I ∨ Q 0 = .Z)
    (hw : evalCliffordTWord w * pauliMat P * (evalCliffordTWord w)ᴴ =
      ((if a then -1 else 1 : ℝ) : ℂ) • pauliMat Q)
    (hv : evalCliffordTWord v * pauliMat (fun j : Fin n => Q j.succ) * (evalCliffordTWord v)ᴴ =
      ((if b then -1 else 1 : ℝ) : ℂ) • diagZMat mask) :
    evalCliffordTWord (shiftCliffordTWord v ++ w) * pauliMat P *
      (evalCliffordTWord (shiftCliffordTWord v ++ w))ᴴ =
        ((if xor a b then -1 else 1 : ℝ) : ℂ) • diagZMat (Fin.cons (decide (Q 0 = .Z)) mask) := by
  rw [evalCliffordTWord_append, Matrix.conjTranspose_mul]
  set U := evalCliffordTWord (shiftCliffordTWord v)
  set V := evalCliffordTWord w
  rw [show U * V * pauliMat P * (Vᴴ * Uᴴ) = U * (V * pauliMat P * Vᴴ) * Uᴴ by
    simp only [Matrix.mul_assoc]]
  rw [hw, Matrix.mul_smul, Matrix.smul_mul,
    shiftCliffordTWord_conj_pauli v Q hd ((if b then -1 else 1 : ℝ) : ℂ) mask hv, smul_smul]
  cases a <;> cases b <;> simp

/-- Exact simultaneous diagonalization by the emitted word and masks,
with no auxiliaries, no unpaired phase gates and at most 4n² gates. -/
theorem tableauDiag_spec (P : Fin k → PauliString n)
    (hcomm : ∀ r s, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r)) :
    IsPureClifford (tableauDiag P).val.1 ∧
    (tableauDiag P).val.1.length ≤ 4 * n ^ 2 ∧
    ∀ r, evalCliffordTWord (tableauDiag P).val.1 * pauliMat (P r) *
      (evalCliffordTWord (tableauDiag P).val.1)ᴴ =
        ((if (tableauDiag P).val.2.1 r then -1 else 1 : ℝ) : ℂ) •
          diagZMat ((tableauDiag P).val.2.2 r) := by
  induction n with
  | zero =>
    simp only [tableauDiag, BitComp.pure_val]
    refine ⟨.nil, by simp, fun r => ?_⟩
    ext x y
    have hxy : x = y := funext fun j => j.elim0
    subst hxy
    simp [evalCliffordTWord, pauliMat_apply, diagZMat]
  | succ n ih =>
    let w := (tableauPivot P).val
    let rows := fun r => (tableauConj w (P r)).val
    let Q := fun r => (rows r).2
    let tail : Fin k → PauliString n := fun r j => Q r j.succ
    have hw : IsPureClifford w := tableauPivot_pure P
    have hq := fun r => tableauConj_spec hw (P r)
    obtain ⟨hd, ht⟩ := tableauPivot_invariant P Q
      (fun r => if (rows r).1 then -1 else 1) hcomm
      (by intro r; split <;> simp) hq
    obtain ⟨hv, hl, hi⟩ := ih tail ht
    rw [tableauDiag_val_succ, tableauJoin_val]
    refine ⟨(hv.tableau_embed _).append hw, ?_, fun r => ?_⟩
    · rw [List.length_append, shiftCliffordTWord, embedCliffordTWord_length]
      have hp := tableauPivot_length P
      change (tableauDiag tail).val.1.length + (tableauPivot P).val.length ≤ _
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
      omega
    · exact tableauCompose w (tableauDiag tail).val.1 (P r) (Q r)
        (rows r).1 ((tableauDiag tail).val.2.1 r) ((tableauDiag tail).val.2.2 r)
        (hd r) (hq r) (hi r)

end WUP.FermionicPool
