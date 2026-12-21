import WUP.FermionicPool.Table3TableauMaj
import WUP.FermionicPool.Table3TableauPivotScan

/-! Static objective shifts for the Table 3 samplers. A mask of all ones is
the uniform first-pivot implementation. A one-hot input can instead reproduce
a particular pre-existing table byte for byte. -/
namespace WUP.FermionicPool.ObjectiveSource
open WUP.Foundations Matrix
variable {n : ℕ}
set_option maxHeartbeats 1000000

def scan (P : PauliString n) (allow : Fin n → Bool) : List (Fin n) → BitComp (Option (Fin n))
  | [] => BitComp.pure none
  | q :: l =>
    (bOr (pauli1XBool (P q)) (pauli1ZBool (P q))).bind fun active =>
    (bAnd active (allow q)).bind fun take =>
      if take then BitComp.pure (some q) else scan P allow l

lemma scan_steps (P : PauliString n) (allow : Fin n → Bool) (l : List (Fin n)) :
    (scan P allow l).steps ≤ l.length * 2 := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    simp only [scan, BitComp.bind_steps, bOr, bAnd, List.length_cons]
    split
    · rw [BitComp.pure_steps]; omega
    · omega

lemma scan_spec (P : PauliString n) (allow : Fin n → Bool) (l : List (Fin n)) :
    match (scan P allow l).val with
    | none => ∀ q ∈ l, allow q → P q = .I
    | some q => allow q = true ∧ P q ≠ .I := by
  induction l with
  | nil => simp [scan]
  | cons q l ih =>
    have hx : (pauli1XBool (P q) || pauli1ZBool (P q)) = decide (P q ≠ .I) := by
      cases P q <;> rfl
    simp only [scan, BitComp.bind_val, bOr, bAnd, hx, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : P q ≠ .I ∧ allow q = true
    · rw [ite_eq_left h]; exact ⟨h.2,h.1⟩
    · rw [ite_eq_right h]
      cases he : (scan P allow l).val <;> rw [he] at ih
      · intro j hj ha
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Classical.byContradiction fun hn => h ⟨hn,ha⟩
        · exact ih _ hj ha
      · exact ih

def emit (P : PauliString n) (neg : Bool) : Option (Fin n) → BitComp (List (CliffordTGate n))
  | none => BitComp.pure []
  | some q => (tableauSingleToZ P q).map fun w =>
      cliffordTWordInv w ++ (if neg then [.T q,.T q] else [.Tdag q,.Tdag q]) ++ w

def shift (S : Finset (Fin (2*n))) (neg : Bool) (allow : Fin n → Bool) :
    BitComp (List (CliffordTGate n)) :=
  (table3MajCompBit n S).bind fun a =>
  (bXor neg a.1).bind fun sign =>
  (scan a.2 allow (List.finRange n)).bind (emit a.2 sign)

lemma shift_steps (S : Finset (Fin (2*n))) (neg : Bool) (allow : Fin n → Bool) :
    (shift S neg allow).steps ≤ 1000001*(n+1)^5 := by
  have he (P : PauliString n) (s : Bool) (o : Option (Fin n)) :
      (emit P s o).steps ≤ n*2 := by
    cases o <;> simp [emit, tableauSingleToZ_steps]
  let a := (table3MajCompBit n S).val
  have h := scan_steps a.2 allow (List.finRange n)
  rw [List.length_finRange] at h
  simp only [shift, BitComp.bind_steps, bXor]
  apply (Nat.add_le_add (table3MajCompBit_steps n S)
    (Nat.add_le_add_left (Nat.add_le_add h (he _ _ _)) 1)).trans
  nlinarith [Nat.zero_le (n^5), Nat.zero_le (n^4), Nat.zero_le (n^3)]

noncomputable def pivotMask (S : Finset (Fin (2*n))) : Fin n → Bool :=
  if h : ∃ q, majoranaWordPauli n S q ≠ .I then fun j => decide (j = Classical.choose h)
  else fun _ => false

noncomputable def signed (b : Bool) : ℝ := if b then -1 else 1

noncomputable def word (P : PauliString n) (s : ℝ) : Option (Fin n) → List (CliffordTGate n)
  | none => []
  | some q =>
    let w := singlePauliToZ P q
    cliffordTWordInv w ++ (if 0 ≤ s then [.Tdag q,.Tdag q] else [.T q,.T q]) ++ w

lemma shift_val (S : Finset (Fin (2*n))) (neg : Bool) (allow : Fin n → Bool) :
    (shift S neg allow).val = word (majoranaWordPauli n S) (signed neg * majoranaWordSign n S)
      (scan (majoranaWordPauli n S) allow (List.finRange n)).val := by
  have h : (signed (table3MajCompBit n S).val.1, (table3MajCompBit n S).val.2) =
      (majoranaWordSign n S, majoranaWordPauli n S) := table3MajComp_val n S
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  simp only [shift, BitComp.bind_val, h₂, ← h₁, bXor]
  cases (scan (majoranaWordPauli n S) allow (List.finRange n)).val with
  | none => rfl
  | some q =>
    rw [emit, BitComp.map_val, tableauSingleToZ_val, word]
    cases neg <;> cases (table3MajCompBit n S).val.1 <;> norm_num [signed]

lemma shift_exact (S : Finset (Fin (2*n))) (neg : Bool) :
    (shift S neg (pivotMask S)).val = majoranaShiftWord n S (if neg then -1 else 1) := by
  rw [shift_val, majoranaShiftWord, pauliExpPi4Word]
  have h := scan_spec (majoranaWordPauli n S) (pivotMask S) (List.finRange n)
  cases he : (scan (majoranaWordPauli n S) (pivotMask S) (List.finRange n)).val <;>
    rw [he] at h
  · split
    · rename_i hex
      exact False.elim (Classical.choose_spec hex (h _ (List.mem_finRange _)
        (by simp [pivotMask, hex])))
    · rfl
  · rename_i q
    have ha := h.1
    split
    · rename_i hex
      simp [pivotMask, hex] at ha
      subst q
      rfl
    · exact False.elim (by rename_i hn; exact hn ⟨q,h.2⟩)


def assemble {d : ℕ} (supports : Fin d → Finset (Fin (2*n))) (neg : Fin d → Bool)
    (pivots : Fin d → Fin n → Bool) : BitComp (Fin d → List (CliffordTGate n)) :=
  BitComp.mapFin d fun a => shift (supports a) (neg a) (pivots a)

noncomputable def shifts (H : FermionicObjective n) :
    BitComp (Fin (Fintype.card H.ι) → List (CliffordTGate n)) :=
  let e := (Fintype.equivFin H.ι).symm
  assemble (fun a => H.supp (e a)) (fun a => decide (H.coeff (e a) < 0))
    (fun a => pivotMask (H.supp (e a)))

lemma shifts_val (H : FermionicObjective n) :
    (shifts H).val = fun a => majoranaShiftWord n (H.supp ((Fintype.equivFin H.ι).symm a))
      (FermionicObjective.coeffSign (H.coeff ((Fintype.equivFin H.ι).symm a))) := by
  funext a
  simp only [shifts, assemble, BitComp.mapFin_val, shift_exact, FermionicObjective.coeffSign,
    decide_eq_true_eq]
  split <;> split <;> first | rfl | linarith

lemma shifts_steps (H : FermionicObjective n) :
    (shifts H).steps ≤ Fintype.card H.ι * (1000001*(n+1)^5) :=
  BitComp.mapFin_steps_le _ _ _ fun _ => shift_steps _ _ _

end WUP.FermionicPool.ObjectiveSource
