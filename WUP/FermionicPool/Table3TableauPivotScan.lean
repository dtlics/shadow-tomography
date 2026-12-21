import WUP.FermionicPool.Table3CliffordCore
import WUP.Foundations.BitCost

/-!
# Choosing and compiling one tableau pivot

In a two-bit Pauli encoding a non-diagonal leading letter is exactly a set X bit.
The scan routes the entire first such row to the local Clifford compiler. In the
absence of such a row it returns the identity, for which no gate is enabled.
-/

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations

private def pivotMux (sel : Bool) (p q : Pauli1) : BitComp Pauli1 :=
  (bMux sel (pauli1XBool p) (pauli1XBool q)).bind fun x =>
  (bMux sel (pauli1ZBool p) (pauli1ZBool q)).map fun z =>
    match x, z with
    | false, false => .I
    | false, true => .Z
    | true, false => .X
    | true, true => .Y

private lemma pivotMux_val (sel : Bool) (p q : Pauli1) :
    (pivotMux sel p q).val = if sel then p else q := by
  cases sel <;> cases p <;> cases q <;> rfl

variable {n k : ℕ}

/-- Priority scan. Each candidate routes two bits on every wire. -/
def tableauPivotScan (P : Fin k → PauliString (n + 1)) :
    List (Fin k) → BitComp (PauliString (n + 1))
  | [] => BitComp.pure fun _ => .I
  | r :: rs =>
    (tableauPivotScan P rs).bind fun prev =>
      BitComp.mapFin (n + 1) fun j => pivotMux (pauli1XBool (P r 0)) (P r j) (prev j)

lemma tableauPivotScan_steps (P : Fin k → PauliString (n + 1)) (rs : List (Fin k)) :
    (tableauPivotScan P rs).steps = rs.length * ((n + 1) * 2) := by
  induction rs with
  | nil => simp [tableauPivotScan]
  | cons r rs ih =>
    simp only [tableauPivotScan, BitComp.bind_steps, ih, BitComp.mapFin_steps_eq,
      List.length_cons, Nat.succ_mul]
    simp [pivotMux, bMux, Nat.succ_mul]

lemma tableauPivotScan_spec (P : Fin k → PauliString (n + 1)) (rs : List (Fin k)) :
    ((tableauPivotScan P rs).val = (fun _ => .I) ∧
      ∀ r ∈ rs, P r 0 = .I ∨ P r 0 = .Z) ∨
    ∃ r, (tableauPivotScan P rs).val = P r ∧ P r 0 ≠ .I := by
  induction rs with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons r rs ih =>
    have hv : (tableauPivotScan P (r :: rs)).val =
        if pauli1XBool (P r 0) then P r else (tableauPivotScan P rs).val := by
      funext j
      simp only [tableauPivotScan, BitComp.bind_val, BitComp.mapFin_val, pivotMux_val]
      split <;> rfl
    rw [hv]
    split
    · rename_i hx
      exact .inr ⟨r, rfl, fun h => by rw [h] at hx; contradiction⟩
    · rename_i hx
      rcases ih with ⟨he, hd⟩ | h
      · left
        refine ⟨he, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · cases ha : P i 0 <;> simp [ha, pauli1XBool] at hx ⊢
        · exact hd i hi
      · exact .inr h

/-- Fixed wire slots. OR enables the CNOT on a non-pivot support wire.
The X bit enables H, and X AND Z enables both adjoint phase slots.
Indices and the omission of the self-CNOT are fixed by the wiring. -/
def tableauPivotSlots (q j : Fin n) (p : Pauli1) :
    BitComp (List (CliffordTGate n) × List (CliffordTGate n)) :=
  (bOr (pauli1XBool p) (pauli1ZBool p)).bind fun supp =>
  (bAnd (pauli1XBool p) (pauli1ZBool p)).map fun phase =>
    ((if h : j ≠ q then if supp then [.CNOT j q h] else [] else []),
      (if pauli1XBool p then [.H j] else []) ++
      (if phase then [.Tdag j, .Tdag j] else []))

lemma tableauPivotSlots_val (q j : Fin n) (p : Pauli1) :
    (tableauPivotSlots q j p).val =
      ((if h : j ≠ q ∧ p ≠ .I then [.CNOT j q h.1] else []), basisToZGate p j) := by
  by_cases h : j = q <;> cases p <;>
    simp [tableauPivotSlots, bOr, bAnd, pauli1XBool, pauli1ZBool, basisToZGate, h]

def tableauPivotEmit (P : PauliString n) (q : Fin n) :
    List (Fin n) → BitComp (List (CliffordTGate n) × List (CliffordTGate n))
  | [] => BitComp.pure ([], [])
  | j :: js =>
    (tableauPivotSlots q j (P j)).bind fun here =>
    (tableauPivotEmit P q js).map fun tail =>
      (here.1 ++ tail.1, here.2 ++ tail.2)

lemma tableauPivotEmit_val (P : PauliString n) (q : Fin n) (js : List (Fin n)) :
    (tableauPivotEmit P q js).val = (cnotLadderAux P q js, pauliBasisToZAux P js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [tableauPivotEmit, BitComp.bind_val, BitComp.map_val, tableauPivotSlots_val,
      ih, cnotLadderAux, pauliBasisToZAux]

lemma tableauPivotEmit_steps (P : PauliString n) (q : Fin n) (js : List (Fin n)) :
    (tableauPivotEmit P q js).steps = js.length * 2 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [tableauPivotEmit, BitComp.bind_steps, BitComp.map_steps, ih, List.length_cons]
    change 2 + js.length * 2 = _
    omega

/-- A fixed sequence of CNOT, H and paired adjoint phase slots, projected
to the ordered list of enabled gates. -/
def tableauSingleToZ (P : PauliString n) (q : Fin n) : BitComp (List (CliffordTGate n)) :=
  (tableauPivotEmit P q (List.finRange n)).map fun words => words.1 ++ words.2

lemma tableauSingleToZ_val (P : PauliString n) (q : Fin n) :
    (tableauSingleToZ P q).val = singlePauliToZ P q := by
  simp only [tableauSingleToZ, BitComp.map_val, tableauPivotEmit_val, singlePauliToZ]

lemma tableauSingleToZ_steps (P : PauliString n) (q : Fin n) :
    (tableauSingleToZ P q).steps = n * 2 := by
  simp only [tableauSingleToZ, BitComp.map_steps, tableauPivotEmit_steps, List.length_finRange]

def tableauPivot (P : Fin k → PauliString (n + 1)) : BitComp (List (CliffordTGate (n + 1))) :=
  (tableauPivotScan P (List.finRange k)).bind fun row => tableauSingleToZ row 0

lemma tableauPivot_steps (P : Fin k → PauliString (n + 1)) :
    (tableauPivot P).steps = k * ((n + 1) * 2) + (n + 1) * 2 := by
  simp only [tableauPivot, BitComp.bind_steps, tableauPivotScan_steps, List.length_finRange,
    tableauSingleToZ_steps]

lemma tableauPivot_length (P : Fin k → PauliString (n + 1)) :
    (tableauPivot P).val.length ≤ 4 * (n + 1) := by
  simp only [tableauPivot, BitComp.bind_val, tableauSingleToZ_val]
  exact singlePauliToZ_length_le _ _

lemma tableauPivot_pure (P : Fin k → PauliString (n + 1)) :
    IsPureClifford (tableauPivot P).val := by
  simp only [tableauPivot, BitComp.bind_val, tableauSingleToZ_val]
  exact singlePauliToZ_pureClifford _ _

private lemma singlePauliToZ_identity (q : Fin n) :
    singlePauliToZ (fun _ => .I) q = [] := by
  unfold singlePauliToZ
  generalize List.finRange n = js
  induction js with
  | nil => rfl
  | cons j js ih => simpa [cnotLadderAux, pauliBasisToZAux, basisToZGate] using ih

lemma tableauPivot_spec (P : Fin k → PauliString (n + 1)) :
    ((tableauPivot P).val = [] ∧ ∀ r, P r 0 = .I ∨ P r 0 = .Z) ∨
    ∃ r, (tableauPivot P).val = singlePauliToZ (P r) 0 ∧ P r 0 ≠ .I := by
  simp only [tableauPivot, BitComp.bind_val, tableauSingleToZ_val]
  rcases tableauPivotScan_spec P (List.finRange k) with ⟨h, hd⟩ | ⟨r, h, hr⟩
  · rw [h, singlePauliToZ_identity]
    exact .inl ⟨rfl, fun r => hd r (List.mem_finRange r)⟩
  · rw [h]
    exact .inr ⟨r, rfl, hr⟩

end WUP.FermionicPool
