import WUP.FermionicPool.Table3ObjectiveSource

/-! Uniform generation of an equivalent shift with no input pivot mask. -/
namespace WUP.FermionicPool.ObjectiveSource
open WUP.Foundations Matrix
variable {n : ℕ}
set_option maxHeartbeats 1000000

private lemma pivotZ (q : Fin n) (s : ℝ) :
    pauliExpPi4Word (singleZPauli n q) s =
      (if 0 ≤ s then [.Tdag q, .Tdag q] else [.T q, .T q]) := by
  have h : ∃ j, singleZPauli n q j ≠ .I := ⟨q, by simp [singleZPauli]⟩
  have hq : Classical.choose h = q := by
    by_contra hh
    apply Classical.choose_spec h
    exact ite_eq_right hh
  have hz : singlePauliToZ (singleZPauli n q) q = [] := by
    unfold singlePauliToZ
    generalize List.finRange n = js
    induction js with
    | nil => rfl
    | cons j js ih =>
      by_cases hj : j = q <;>
        simpa [cnotLadderAux, pauliBasisToZAux, singleZPauli, hj, basisToZGate] using ih
  rw [pauliExpPi4Word, dite_eq_left h, hq]
  simp [hz, cliffordTWordInv]

private lemma word_spec (P : PauliString n) (q : Fin n) (hq : P q ≠ .I)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (word P s (some q)) =
      reversedShiftUnitary (pauliHerm P) s := by
  obtain ⟨φ,hφ⟩ := pauliExpPi4Word_spec (singleZPauli n q) hs
  rw [pivotZ] at hφ
  refine ⟨φ, ?_⟩
  let U := evalCliffordTWord (singlePauliToZ P q)
  have hu : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
  have hc : Uᴴ * pauliMat (singleZPauli n q) * U = pauliMat P := by
    rw [← singlePauliToZ_conj P q hq]
    change Uᴴ * (U * pauliMat P * Uᴴ) * U = _
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  simp only [word, evalCliffordTWord_append, evalCliffordTWord_inv]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hφ]
  unfold reversedShiftUnitary
  rw [unitaryEvol_involution (pauliHerm (singleZPauli n q)) (pauliMat_sq_one _),
    unitaryEvol_involution (pauliHerm P) (pauliMat_sq_one _)]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, pauliHerm_mat]
  unfold U at hc hu
  rw [hu, hc]

theorem shift_spec (S : Finset (Fin (2*n))) (neg : Bool) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) •
      evalCliffordTWord (shift S neg (fun _ => true)).val =
      reversedShiftUnitary (majoranaWordHerm n S) (signed neg) := by
  rw [shift_val]
  have h := scan_spec (majoranaWordPauli n S) (fun _ => true) (List.finRange n)
  have hs : signed neg = 1 ∨ signed neg = -1 := by cases neg <;> simp [signed]
  cases he : (scan (majoranaWordPauli n S) (fun _ => true) (List.finRange n)).val with
  | none =>
    rw [he] at h
    have hn : ¬ ∃ q, majoranaWordPauli n S q ≠ .I := by
      rintro ⟨j,hj⟩
      exact hj (h j (List.mem_finRange _) rfl)
    simpa [majoranaShiftWord, pauliExpPi4Word, hn, word] using majoranaShiftWord_spec n S hs
  | some q =>
    rw [he] at h
    have hσ := majoranaWordSign_cases n S
    have hm : signed neg * majoranaWordSign n S = 1 ∨ signed neg * majoranaWordSign n S = -1 := by
      rcases hs with hh | hh <;> rcases hσ with e | e <;> simp [hh,e]
    obtain ⟨φ,hφ⟩ := word_spec (majoranaWordPauli n S) q h.2 hm
    refine ⟨φ,hφ.trans ?_⟩
    unfold reversedShiftUnitary
    rw [unitaryEvol_involution (pauliHerm _) (pauliMat_sq_one _),
      unitaryEvol_involution (majoranaWordHerm n S) (majoranaWord_sq_one n S)]
    simp only [pauliHerm_mat, majoranaWordHerm_mat, majoranaWord_eq_sign_pauli n S]
    rcases hσ with e | e <;> simp [e, Real.cos_neg, Real.sin_neg]

theorem shift_length (S : Finset (Fin (2*n))) (neg : Bool) (allow : Fin n → Bool) :
    (shift S neg allow).val.length ≤ 8*n+2 := by
  rw [shift_val]
  cases (scan (majoranaWordPauli n S) allow (List.finRange n)).val with
  | none => simp [word]
  | some q =>
    have := singlePauliToZ_length_le (majoranaWordPauli n S) q
    simp only [word, List.length_append, cliffordTWordInv_length]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega


private lemma inv_pure {w : List (CliffordTGate n)} (hw : IsPureClifford w) :
    IsPureClifford (cliffordTWordInv w) := by
  induction hw with
  | nil => exact .nil
  | H i _ ih =>
    simpa [cliffordTWordInv, cliffordTGateInv] using ih.append (.H i .nil)
  | S i _ ih =>
    simpa [cliffordTWordInv, cliffordTGateInv] using ih.append (.Sdag i .nil)
  | Sdag i _ ih =>
    simpa [cliffordTWordInv, cliffordTGateInv] using ih.append (.S i .nil)
  | CNOT c t h _ ih =>
    simpa [cliffordTWordInv, cliffordTGateInv] using ih.append (.CNOT c t h .nil)

theorem shift_pure (S : Finset (Fin (2*n))) (neg : Bool) (allow : Fin n → Bool) :
    IsPureClifford (shift S neg allow).val := by
  rw [shift_val]
  cases (scan (majoranaWordPauli n S) allow (List.finRange n)).val with
  | none => exact .nil
  | some q =>
    have h := singlePauliToZ_pureClifford (majoranaWordPauli n S) q
    simp only [word]
    split
    · exact ((inv_pure h).append (.Sdag q .nil)).append h
    · exact ((inv_pure h).append (.S q .nil)).append h

end WUP.FermionicPool.ObjectiveSource
