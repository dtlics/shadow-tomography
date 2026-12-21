import WUP.FermionicPool.Table3CliffordCore
import WUP.Foundations.BitCost

/-!
# Signed Pauli row propagation for the Table 3 Clifford compiler

A row is one sign bit and two bits (X,Z) per wire. Gate addresses are one-hot
masks. The circuit reads and writes a row by multiplexing across *all* wires.
The word is in matrix-product order, so the tail acts first. The computation
uses no matrix operations. Only the correctness statement and the final
interpretation of the sign use scalars.
-/

namespace WUP.FermionicPool
open WUP.Foundations Matrix
variable {n : ℕ}

namespace TableauRow

def label (x z : Bool) : Pauli1 :=
  if x then (if z then .Y else .X) else (if z then .Z else .I)

lemma label_bits (p : Pauli1) : label (pauli1XBool p) (pauli1ZBool p) = p := by
  cases p <;> rfl

def select (s : Bool) (p q : Pauli1) : BitComp Pauli1 :=
  (bMux s (pauli1XBool p) (pauli1XBool q)).bind fun x =>
    (bMux s (pauli1ZBool p) (pauli1ZBool q)).map fun z => label x z

lemma select_val (s : Bool) (p q : Pauli1) :
    (select s p q).val = if s then p else q := by
  cases s <;> simp [select, bMux, label_bits]

def read (i : Fin n) (P : PauliString n) : BitComp Pauli1 :=
  BitComp.iter n .I fun j acc => select (decide (j = i)) (P j) acc

lemma read_val (i : Fin n) (P : PauliString n) : (read i P).val = P i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp [read, BitComp.iter, select_val]
    | cast j =>
      have h : Fin.last n ≠ j.castSucc := by
        intro he
        have hh : n = j.val := congrArg Fin.val he
        omega
      simp only [read, BitComp.iter, BitComp.bind_val, select_val, h,
        decide_false, Bool.false_eq_true, ite_false, Fin.castSucc_inj]
      exact ih j (fun k => P k.castSucc)

lemma read_steps (i : Fin n) (P : PauliString n) : (read i P).steps ≤ n * 2 :=
  BitComp.iter_steps_le n Pauli1.I (fun j acc => select (decide (j = i)) (P j) acc) 2
    (fun _ _ => le_rfl)

def write (i : Fin n) (p : Pauli1) (P : PauliString n) : BitComp (PauliString n) :=
  BitComp.mapFin n fun j => select (decide (j = i)) p (P j)

lemma write_val (i : Fin n) (p : Pauli1) (P : PauliString n) :
    (write i p P).val = Function.update P i p := by
  funext j
  by_cases hj : j = i <;> simp [write, BitComp.mapFin_val, select_val, hj]

lemma write_steps (i : Fin n) (p : Pauli1) (P : PauliString n) :
    (write i p P).steps ≤ n * 2 :=
  BitComp.mapFin_steps_le n (fun j => select (decide (j = i)) p (P j)) 2
    (fun _ => le_rfl)

/-- H interchanges the two bits and negates Y. -/
def hCell (p : Pauli1) : BitComp (Bool × Pauli1) :=
  (bAnd (pauli1XBool p) (pauli1ZBool p)).map fun d =>
    (d, label (pauli1ZBool p) (pauli1XBool p))

/-- Both S and its inverse toggle Z on X. The inverse negates X instead of Y. -/
def sCell (inv : Bool) (p : Pauli1) : BitComp (Bool × Pauli1) :=
  (bXor (pauli1ZBool p) (pauli1XBool p)).bind fun z =>
    (bXor (pauli1ZBool p) inv).bind fun test =>
      (bAnd (pauli1XBool p) test).map fun d => (d, label (pauli1XBool p) z)

/-- CNOT negates XZ and YY. Its two XORs update Z on the control and X on the target. -/
def cxCell (p q : Pauli1) : BitComp (Bool × Pauli1 × Pauli1) :=
  (bXor (pauli1ZBool p) (pauli1ZBool q)).bind fun z =>
    (bXor (pauli1XBool p) (pauli1XBool q)).bind fun x =>
      (bEq (pauli1ZBool p) (pauli1XBool q)).bind fun same =>
        (bAnd (pauli1XBool p) (pauli1ZBool q)).bind fun both =>
          (bAnd both same).map fun d =>
            (d, label (pauli1XBool p) z, label x (pauli1ZBool q))

abbrev Row (n : ℕ) := Bool × PauliString n

def single (i : Fin n) (cell : Pauli1 → BitComp (Bool × Pauli1)) (r : Row n) :
    BitComp (Row n) :=
  (read i r.2).bind fun p =>
    (cell p).bind fun a =>
      (bXor r.1 a.1).bind fun s =>
        (write i a.2 r.2).map fun P => (s, P)

def cx (c t : Fin n) (r : Row n) : BitComp (Row n) :=
  (read c r.2).bind fun p =>
    (read t r.2).bind fun q =>
      (cxCell p q).bind fun a =>
        (bXor r.1 a.1).bind fun s =>
          (write c a.2.1 r.2).bind fun P =>
            (write t a.2.2 P).map fun Q => (s, Q)

lemma single_steps (i : Fin n) (cell : Pauli1 → BitComp (Bool × Pauli1)) (r : Row n)
    (hc : ∀ p, (cell p).steps ≤ 3) :
    (single i cell r).steps ≤ n * 4 + 4 := by
  simp only [single, BitComp.bind_steps, BitComp.map_steps]
  have h := Nat.add_le_add (read_steps i r.2) (Nat.add_le_add (hc (read i r.2).val)
    (Nat.add_le_add (le_refl 1) (write_steps i (cell (read i r.2).val).val.2 r.2)))
  exact h.trans (by omega)

lemma cx_steps (c t : Fin n) (r : Row n) : (cx c t r).steps ≤ n * 8 + 7 := by
  simp only [cx, BitComp.bind_steps, BitComp.map_steps]
  let a := (cxCell (read c r.2).val (read t r.2).val).val
  have h := Nat.add_le_add (read_steps c r.2) (Nat.add_le_add (read_steps t r.2)
    (Nat.add_le_add (le_refl 6) (Nat.add_le_add (le_refl 1) (Nat.add_le_add
      (write_steps c a.2.1 r.2) (write_steps t a.2.2 (write c a.2.1 r.2).val)))))
  exact h.trans (by omega)

/-- In the pure Clifford grammar each T or T† begins a two-gate token.
Only this grammar is used by the compiler. -/
def run (P : PauliString n) : List (CliffordTGate n) → BitComp (Row n)
  | [] => BitComp.pure (false, P)
  | .H i :: ws => (run P ws).bind (single i hCell)
  | .T i :: _ :: ws => (run P ws).bind (single i (sCell false))
  | .Tdag i :: _ :: ws => (run P ws).bind (single i (sCell true))
  | .CNOT c t _ :: ws => (run P ws).bind (cx c t)
  | [.T _] | [.Tdag _] => BitComp.pure (false, P)

lemma run_steps (P : PauliString n) (w : List (CliffordTGate n)) :
    (run P w).steps ≤ (n * 8 + 7) * w.length := by
  have hH (i : Fin n) (r : Row n) : (single i hCell r).steps ≤ n * 8 + 7 :=
    (single_steps i hCell r (fun _ => show 1 ≤ 3 by decide)).trans (by omega)
  have hS (i : Fin n) (b : Bool) (r : Row n) : (single i (sCell b) r).steps ≤ n * 8 + 7 :=
    (single_steps i (sCell b) r (fun _ => le_rfl)).trans (by omega)
  induction w using run.induct <;>
    simp only [run, List.length_cons, List.length_nil, BitComp.pure_steps,
      BitComp.bind_steps, Nat.mul_succ, Nat.mul_zero]
  case case2 => exact Nat.add_le_add (by assumption) (hH _ _)
  case case3 => exact Nat.le_trans (Nat.add_le_add (by assumption) (hS _ _ _)) (Nat.le_add_right _ _)
  case case4 => exact Nat.le_trans (Nat.add_le_add (by assumption) (hS _ _ _)) (Nat.le_add_right _ _)
  case case5 => exact Nat.add_le_add (by assumption) (cx_steps _ _ _)
  all_goals exact Nat.zero_le _

noncomputable section

def phase (b : Bool) : ℂ := ((if b then -1 else 1 : ℝ) : ℂ)

lemma phase_xor (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> simp [phase]

def denote (r : Row n) := phase r.1 • pauliMat r.2

lemma single_spec (i : Fin n) (cell : Pauli1 → BitComp (Bool × Pauli1))
    (G : Matrix Qubit Qubit ℂ)
    (h : ∀ p, G * pauli1Mat p * Gᴴ =
      phase (cell p).val.1 • pauli1Mat (cell p).val.2) (r : Row n) :
    liftSingleQubitGate i G * denote r * (liftSingleQubitGate i G)ᴴ =
      denote (single i cell r).val := by
  simp only [single, denote, BitComp.bind_val, BitComp.map_val, read_val, write_val,
    bXor, phase_xor]
  rw [Matrix.mul_smul, Matrix.smul_mul,
    liftSingleQubitGate_conj_pauli i G r.2 _ _ (h (r.2 i)), smul_smul]

lemma hCell_spec (p : Pauli1) :
    hadamard1Mat * pauli1Mat p * hadamard1Matᴴ =
      phase (hCell p).val.1 • pauli1Mat (hCell p).val.2 := by
  rw [hadamard1_conj_pauli1]
  cases p <;> rfl

lemma sCell_spec (p : Pauli1) :
    sGate1Mat * pauli1Mat p * sGate1Matᴴ =
      phase (sCell false p).val.1 • pauli1Mat (sCell false p).val.2 := by
  rw [sGate1_conj_pauli1]
  cases p <;> rfl

lemma sdCell_spec (p : Pauli1) :
    sDagGate1Mat * pauli1Mat p * sDagGate1Matᴴ =
      phase (sCell true p).val.1 • pauli1Mat (sCell true p).val.2 := by
  rw [sDagGate1_conj_pauli1]
  cases p <;> rfl

lemma cxCell_spec (p q : Pauli1) :
    phase (cxCell p q).val.1 = (cnotConjSign2 p q : ℂ) ∧
    (cxCell p q).val.2 = cnotConjPauli2 p q := by
  cases p <;> cases q <;> exact ⟨rfl, rfl⟩

lemma cx_spec {c t : Fin n} (hne : c ≠ t) (r : Row n) :
    cnotQubitGate c t * denote r * (cnotQubitGate c t)ᴴ =
      denote (cx c t r).val := by
  simp only [cx, denote, BitComp.bind_val, BitComp.map_val, read_val, write_val,
    bXor, phase_xor, (cxCell_spec _ _).1, (cxCell_spec _ _).2]
  rw [Matrix.mul_smul, Matrix.smul_mul, cnotQubitGate_conj_pauli hne r.2, smul_smul]

private lemma compose {A B M N K : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hB : B * M * Bᴴ = N) (hA : A * N * Aᴴ = K) :
    (A * B) * M * (A * B)ᴴ = K := by
  rw [← hA, ← hB, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma run_spec {w : List (CliffordTGate n)} (hw : IsPureClifford w) (P : PauliString n) :
    evalCliffordTWord w * pauliMat P * (evalCliffordTWord w)ᴴ = denote (run P w).val := by
  induction hw with
  | nil => simp [evalCliffordTWord, run, denote, phase]
  | @H i ws _ ih =>
    simp only [evalCliffordTWord, evalCliffordTGate, run, BitComp.bind_val]
    exact compose ih (single_spec i hCell _ hCell_spec _)
  | @S i ws _ ih =>
    simp only [evalCliffordTWord, evalCliffordTGate, ← Matrix.mul_assoc,
      liftSingleQubitGate_mul, tGate1Mat_mul_self, run, BitComp.bind_val]
    exact compose ih (single_spec i (sCell false) _ sCell_spec _)
  | @Sdag i ws _ ih =>
    simp only [evalCliffordTWord, evalCliffordTGate, ← Matrix.mul_assoc,
      liftSingleQubitGate_mul, tDagGate1Mat_mul_self, run, BitComp.bind_val]
    exact compose ih (single_spec i (sCell true) _ sdCell_spec _)
  | @CNOT c t hne ws _ ih =>
    simp only [evalCliffordTWord, evalCliffordTGate, run, BitComp.bind_val]
    exact compose ih (cx_spec hne _)

end
end TableauRow

/-- Signed Pauli image. True denotes a minus sign. -/
def tableauConj (w : List (CliffordTGate n)) (P : PauliString n) :
    BitComp (Bool × PauliString n) := TableauRow.run P w

theorem tableauConj_spec {w : List (CliffordTGate n)} (hw : IsPureClifford w)
    (P : PauliString n) :
    evalCliffordTWord w * pauliMat P * (evalCliffordTWord w)ᴴ =
      ((if (tableauConj w P).val.1 then -1 else 1 : ℝ) : ℂ) •
        pauliMat (tableauConj w P).val.2 :=
  TableauRow.run_spec hw P

theorem tableauConj_steps (w : List (CliffordTGate n)) (P : PauliString n) :
    (tableauConj w P).steps ≤ 1000 * (n + 1) * (w.length + 1) :=
  (TableauRow.run_steps P w).trans (Nat.mul_le_mul (by omega) (by omega))

end WUP.FermionicPool
