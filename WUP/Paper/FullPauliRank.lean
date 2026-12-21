import WUP.Foundations.Quantum

/-! The full Pauli list in Table 1 and the Pauli gate appendix. -/
namespace WUP.Paper.FullPauliRank
open WUP.Foundations

/-- The two local generators at each site, indexed by a Boolean. -/
def generator {n : ℕ} (i : Fin n) (b : Bool) : PauliString n :=
  fun k => if k = i then (if b then .X else .Z) else .I

/-- Reversing the order of X and Z in the columns gives an identity minor. -/
private lemma pairing {n : ℕ} (i j : Fin n) (b c : Bool) :
    pauliSymplectic (generator i b) (generator j (!c)) =
      if (i, b) = (j, c) then 1 else 0 := by
  unfold pauliSymplectic
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> cases b <;> cases c <;>
      simp [generator, h, pauli1Symplectic, pauli1X, pauli1Z]
  · intro k _ hk
    simp [generator, hk, pauli1Symplectic, pauli1X, pauli1Z]
  · simp

/-- Single-site generators suffice, regardless of ordering or repetitions. -/
theorem rank_of_generators {n M : ℕ} (P : Fin M → PauliString n)
    (h : ∀ i b, ∃ a, P a = generator i b) :
    (pauliCommMatrix P).rank = 2 * n := by
  choose f hf using h
  let r : Fin n × Bool → Fin M := fun p => f p.1 p.2
  let s : Fin n × Bool → Fin M := fun p => f p.1 (!p.2)
  have minor : (pauliCommMatrix P).submatrix r s = 1 := by
    ext ⟨i,b⟩ ⟨j,c⟩
    simp only [Matrix.submatrix_apply, r, s, pauliCommMatrix, Matrix.of_apply,
      hf, pairing, Matrix.one_apply]
  refine le_antisymm ((pauliCommMatrix_rank_le P).trans (min_le_left _ _)) ?_
  have lower := Matrix.rank_submatrix_le (pauliCommMatrix P) r s
  rw [minor, Matrix.rank_one] at lower
  simpa [Nat.mul_comm] using lower

/-- Theorem 1 uses half the binary rank. For any exhaustive list this is n. -/
theorem rank_of_surjective {n M : ℕ} (P : Fin M → PauliString n)
    (h : Function.Surjective P) :
    (pauliCommMatrix P).rank = 2 * n ∧ (pauliCommMatrix P).rank / 2 = n := by
  have hr := rank_of_generators P (fun i b => h (generator i b))
  exact ⟨hr, by omega⟩

/-- Every enumeration of the 4^n strings realizes the full-list parameters. -/
theorem full_list {n : ℕ} (P : Fin (4 ^ n) ≃ PauliString n) :
    (pauliCommMatrix P).rank = 2 * n ∧ (pauliCommMatrix P).rank / 2 = n :=
  rank_of_surjective P P.surjective

/-- The full-list specialization is inhabited for each number of qubits. -/
theorem exists_full_list (n : ℕ) :
    ∃ P : Fin (4 ^ n) ≃ PauliString n,
      (pauliCommMatrix P).rank = 2 * n ∧ (pauliCommMatrix P).rank / 2 = n := by
  have hc : Fintype.card (PauliString n) = 4 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Pauli1 = 4 by decide]
  exact ⟨(Fintype.equivFinOfCardEq hc).symm, full_list _⟩

end WUP.Paper.FullPauliRank
