import WUP.PauliTomography.UniformDirect
import WUP.PauliTomography.UniformPauliInput
import WUP.PauliTomography.StructuralRunPilot

/-! # Direct shots from packed labels

The first n words contain the public two-bit digits. The next n words
are populated with the standard basis measurement. The same program works
for every Pauli and every record at fixed n.
-/
namespace WUP.PauliTomography.UniformDirect
open WUP.Foundations WUP.InfoGain WUP.GeneralTomography UniformPilot
open scoped HermitianMat

variable {n L : ℕ}

def shotWidth (n : ℕ) := 3*n+8
def shotRegs (n : ℕ) := 16*n+16
abbrev Shot (n : ℕ) := SRamState (shotRegs n+1) (2*n) (shotWidth n)

def frame (d : Fin n → ℕ) (x : QubitVec n) : Shot n :=
  sramInitState _ _ _ fun j =>
    if h : j.val < n then sramWrap _ (d ⟨_,h⟩)
    else sramWrap _ (x ⟨j.val-n, by omega⟩).val

def count (n : ℕ) : NatExpr :=
  total fun j : Fin n =>
    .mul (.le (.const 1) (.load j.val)) (.load (n+j.val))

def parity (n : ℕ) : NatExpr :=
  .sub (count n) (.mul (.const 2) (.div (count n) (.const 2)))

/-- The instruction decoder has a fixed three-way dispatch. -/
def dispatch (j : Fin n) : NatExpr :=
  .mux (.eq (.load j.val) (.const 1)) (.const 1)
    (.mux (.eq (.load j.val) (.const 2)) (.const 2) (.const 0))

def run (e : NatExpr) (s : Shot n) : ℕ :=
  ((execSRam (e.compile (shotRegs n) (2*n) (shotWidth n) 0)
    (fun _ => false) s).1.regs (NatExpr.slot _ 0)).val

def outcome (d : Fin n → ℕ) (x : QubitVec n) : Qubit :=
  boolToQubit (run (parity n) (frame d x) == 1)

def gate (d : Fin n → ℕ) (j : Fin n) : List (CliffordTGate n) :=
  match run (dispatch j) (frame d (fun _ => 0)) with
  | 1 => [.H j]
  | 2 => [.H j,.Tdag j,.Tdag j]
  | _ => []

def emitAux (d : Fin n → ℕ) : (k : ℕ) → k ≤ n → List (CliffordTGate n)
  | 0, _ => []
  | k+1,h => gate d ⟨k,h⟩ ++ emitAux d k (Nat.le_of_succ_le h)

def emit (d : Fin n → ℕ) := emitAux d n le_rfl

lemma count_size (n : ℕ) : (count n).size ≤ 1+n*(5+1) :=
  total_size _ (fun _ => le_rfl)

lemma parity_size (n : ℕ) : (parity n).size ≤ shotRegs n := by
  have := count_size n
  simp only [parity,NatExpr.size,shotRegs]; omega

lemma dispatch_size (j : Fin n) : (dispatch j).size ≤ shotRegs n := by
  simp only [dispatch,NatExpr.size,shotRegs]; omega

def shotProgram (n : ℕ) (e : NatExpr) :=
  e.compile (shotRegs n) (2*n) (shotWidth n) 0

def shotOps (n : ℕ) :=
  sramWorstBitOps (shotProgram n (parity n)) +
    ∑ j : Fin n, sramWorstBitOps (shotProgram n (dispatch j))

theorem shot_cost (n : ℕ) :
    shotOps n ≤ (1+n)*shotRegs n*NatExpr.unitCost (2*n) (shotWidth n) := by
  have h (e : NatExpr) (he : e.size ≤ shotRegs n) :
      sramWorstBitOps (shotProgram n e) ≤ shotRegs n * NatExpr.unitCost (2*n) (shotWidth n) :=
    (NatExpr.compile_cost e _ _ _ _).2.trans (Nat.mul_le_mul_right _ he)
  unfold shotOps
  refine (Nat.add_le_add (h _ (parity_size n))
    (Finset.sum_le_sum fun j _ => h _ (dispatch_size j))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

def cells (s : Shot n) (k : ℕ) := (s.readMemNat k).val

lemma cells_digit (P : PauliString n) (x : QubitVec n) (j : Fin n) :
    cells (frame (fun i => pauliDigit (P i)) x) j.val = pauliDigit (P j) := by
  have hn : 0 < 2*n := by have := j.isLt; omega
  have hj : j.val < 2*n := by omega
  simp only [cells,frame,sramInitState,SRamState.readMemNat,dite_eq_left hn,
    Nat.mod_eq_of_lt hj,dite_eq_left j.isLt,Fin.eta]
  exact sramWrap_val_of_lt ((pauliDigit_lt _).trans_le (by
    have := Nat.lt_two_pow_self (n := shotWidth n)
    unfold shotWidth at *; omega))

lemma cells_raw (d : Fin n → ℕ) (x : QubitVec n) (j : Fin n) :
    cells (frame d x) (n+j.val) = (x j).val := by
  have hn : 0 < 2*n := by have := j.isLt; omega
  have hj : n+j.val < 2*n := by omega
  simp only [cells,frame,sramInitState,SRamState.readMemNat,dite_eq_left hn,
    Nat.mod_eq_of_lt hj,dite_eq_right (by omega : ¬ n+j.val < n),Nat.add_sub_cancel_left,Fin.eta]
  exact sramWrap_val_of_lt (by
    have := Nat.lt_two_pow_self (n := shotWidth n)
    have : (x j).val < 2 := (x j).isLt
    unfold shotWidth at *; omega)

lemma run_eval (e : NatExpr) (s : Shot n) (he : e.size ≤ shotRegs n)
    (hs : e.span ≤ 2*n) (hp : e.peak (cells s) ≤ shotWidth n) :
    run e s = e.eval (cells s) :=
  (NatExpr.compile_spec e (cells s) (fun _ => false) s (fun _ => rfl) 0
    (by simpa using he) (by unfold shotWidth; omega)
    ((show e.span ≤ shotWidth n by unfold shotWidth; omega).trans_lt Nat.lt_two_pow_self)
    (hp.trans_lt Nat.lt_two_pow_self)).2.2.1

lemma gate_eq (P : PauliString n) (j : Fin n) :
    gate (fun i => pauliDigit (P i)) j = pauli1BasisWord j (P j) := by
  unfold gate
  rw [run_eval _ _ (dispatch_size j) (by simp [dispatch,NatExpr.span]; omega)]
  · simp only [dispatch,NatExpr.eval,cells_digit]
    cases P j <;> rfl
  · simp only [dispatch,NatExpr.peak,NatExpr.eval,cells_digit,shotWidth]
    cases P j <;> norm_num [pauliDigit]

theorem emit_eq (P : PauliString n) :
    emit (fun i => pauliDigit (P i)) = pauliBasisChangeWord P := by
  suffices ∀ (k : ℕ) (h : k ≤ n), emitAux (fun i => pauliDigit (P i)) k h =
      pauliBasisChangeWordAux P k h from this n le_rfl
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih => intro h; rw [emitAux,pauliBasisChangeWordAux,ih,gate_eq]

theorem outcome_eq (P : PauliString n) (x : QubitVec n) :
    outcome (fun i => pauliDigit (P i)) x = pauliSupportParityBit P x := by
  let s := frame (fun i => pauliDigit (P i)) x
  have hb : (count n).peak (cells s) ≤ n*3 ∧ (count n).span ≤ 2*n := by
    apply total_bound
    intro i
    simp only [NatExpr.peak,NatExpr.span,NatExpr.eval,s,cells_digit,cells_raw]
    have := pauliDigit_lt (P i)
    have : (x i).val < 2 := (x i).isLt
    split <;> simp only [one_mul,zero_mul] <;> omega
  have he := (count n).eval_le_peak (cells s)
  have hp : (parity n).peak (cells s) ≤ shotWidth n := by
    simp only [parity,NatExpr.peak,NatExpr.eval,shotWidth]; omega
  have hs : (parity n).span ≤ 2*n := by simp only [parity,NatExpr.span]; omega
  have hc : (count n).eval (cells s) =
      (Finset.univ.filter fun i : Fin n => P i ≠ Pauli1.I ∧ x i = 1).card := by
    rw [count,total_eval,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [NatExpr.eval,s,cells_digit,cells_raw]
    generalize x i = q; cases P i <;> fin_cases q <;> decide
  unfold outcome pauliSupportParityBit
  rw [run_eval _ s (parity_size n) hs hp]
  simp only [parity,NatExpr.eval,hc,← Nat.mod_eq_sub_mul_div]


theorem measured_cert (P : PauliString n) :
    ResetTreeCert (pauliDirectStep P) 1 (3*n) (2*n) (1+n) := by
  let d := fun i => pauliDigit (P i)
  have h : ResetCert (Equiv.refl _) (pauliPOVM P) (3*n) (2*n) n :=
    (ResetEffects.word (Equiv.refl _) (emit d) (outcome d)
      (fun b => ((pauliPOVM P).mats b).mat) (by
        intro b x y
        dsimp only [d]
        rw [emit_eq,det_direct_entry]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [outcome_eq]
        by_cases hz : pauliSupportParityBit P z = b <;> simp [hz])).mono
      (by unfold d; rw [emit_eq]; exact pauliBasisChangeWord_length_le _) (by omega) le_rfl
  exact singleCopyStep_resetTreeCert (bits := 1) (pauliPOVM P) h (by decide)

theorem direct_cert (labels : Fin L → PauliString n) (K : ℕ) :
    ResetTreeCert (direct labels K) (L*(K*1)) (L*(K*(3*n))) (2*n) (L*(K*(1+n))) := by
  apply ResetTreeCert.map
  apply ResetTreeCert.seq
  exact fun i => (measured_cert (labels i)).repeat K

/-- Counts a fresh basis dispatch on each shot, even though the label
is unchanged throughout the row. The final tally is run once per row. -/
def directOps (n L K : ℕ) :=
  L * (K * shotOps n + sramWorstBitOps (machine K))

theorem directOps_bound (n L K : ℕ) :
    directOps n L K ≤ L * (K * ((1+n)*shotRegs n*NatExpr.unitCost (2*n) (shotWidth n))
      + regs K * NatExpr.unitCost K (width K)) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (shot_cost n)) (machine_cost K).2.1)

end WUP.PauliTomography.UniformDirect

