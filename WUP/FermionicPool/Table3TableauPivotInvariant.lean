import WUP.FermionicPool.Table3TableauPivotScan

/-! # The invariant after one round of tableau elimination -/

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations

/-- Embedding a pure-Clifford word along any wire injection preserves `IsPureClifford`. -/
lemma IsPureClifford.tableau_embed {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) {w : List (CliffordTGate q₁)}
    (hw : IsPureClifford w) :
    IsPureClifford (embedCliffordTWord f w) := by
  induction hw with
  | nil => exact .nil
  | H i _ ih => exact .H (f i) ih
  | S i _ ih => exact .S (f i) ih
  | Sdag i _ ih => exact .Sdag (f i) ih
  | CNOT c t hne _ ih => exact .CNOT (f c) (f t) (fun h => hne (f.injective h)) ih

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

/-- The leading wire is diagonal after conjugation, so dropping it
preserves commutation of the remaining rows. This covers the empty
pivot word as well as an active pivot. -/
lemma tableauPivot_invariant {n k : ℕ} (P Q : Fin k → PauliString (n + 1))
    (s₀ : Fin k → ℝ)
    (hcomm : ∀ r s, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r))
    (hs₀ : ∀ r, s₀ r = 1 ∨ s₀ r = -1)
    (hQ : ∀ r, evalCliffordTWord (tableauPivot P).val * pauliMat (P r) *
      (evalCliffordTWord (tableauPivot P).val)ᴴ = (s₀ r : ℂ) • pauliMat (Q r)) :
    (∀ r, Q r 0 = .I ∨ Q r 0 = .Z) ∧
    ∀ r s, pauliMat (fun j : Fin n => Q r j.succ) * pauliMat (fun j : Fin n => Q s j.succ) =
      pauliMat (fun j : Fin n => Q s j.succ) * pauliMat (fun j : Fin n => Q r j.succ) := by
  set w₀ := (tableauPivot P).val
  set U₀ := evalCliffordTWord w₀
  have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := evalCliffordTWord_mem_unitary w₀
  have hU₀L : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₀_mem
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
        rw [← hQ r]
        rcases tableauPivot_spec P with ⟨hw, hd⟩ | ⟨r₀, hw, hneI⟩
        · have hs : pauliSymplectic (P r) (singleZPauli (n + 1) 0) = 0 := by
            unfold pauliSymplectic
            rw [Fin.sum_univ_succ]
            have ht : ∑ j : Fin n, pauli1Symplectic (P r j.succ) (singleZPauli (n + 1) 0 j.succ) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [singleZPauli, pauli1Symplectic, pauli1X, pauli1Z]
            rcases hd r with hr | hr <;> simp [ht, hr, singleZPauli, pauli1Symplectic, pauli1X, pauli1Z]
          simp only [U₀, w₀, hw, evalCliffordTWord, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          rw [pauliMat_comm_or_anticomm, hs]
          simp
        have hQr₀ : U₀ * pauliMat (P r₀) * U₀ᴴ = pauliMat (singleZPauli (n + 1) 0) := by
          unfold U₀ w₀
          rw [hw]
          exact singlePauliToZ_conj (P r₀) 0 hneI
        rw [← hQr₀]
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
  exact ⟨hQ_zero, hQ_tail_comm⟩

end WUP.FermionicPool
