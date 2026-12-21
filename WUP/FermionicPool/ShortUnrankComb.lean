import WUP.FermionicPool.ShortUnrankDefs

/-! The binomial split in app_pool_lower, with mode b processed first in b+1 modes.
The inverse adds back the size of the unoccupied block on each occupied mode. -/

namespace WUP.FermionicPool.ShortUnrank

open WUP.Foundations

def occupations (n a r : ℕ) : QubitVec n :=
  fun i => if bits n a r i.val then 1 else 0

def rank : (n : ℕ) → ℕ → QubitVec n → ℕ
  | 0, _, _ => 0
  | b+1, a, x =>
    if x (Fin.last b) = 1 then
      Nat.choose b a + rank b (a-1) (fun i => x i.castSucc)
    else rank b a (fun i => x i.castSucc)

private lemma count_last {b : ℕ} (x : QubitVec (b+1)) :
    occCount x = occCount (n := b) (fun i => x i.castSucc) +
      (if x (Fin.last b) = 1 then 1 else 0) := by
  simp only [occCount, Finset.card_filter, Fin.sum_univ_castSucc]

lemma occupations_spec (n a r : ℕ) (hr : r < Nat.choose n a) :
    occCount (occupations n a r) = a ∧ rank n a (occupations n a r) = r := by
  induction n generalizing a r with
  | zero =>
    cases a with
    | zero =>
      simp at hr
      simp [occCount, rank, hr]
    | succ a => simp at hr
  | succ b ih =>
    rw [count_last, rank]
    by_cases h : Nat.choose b a ≤ r
    · have ha : 0 < a := by
        by_contra! he
        have hz : a = 0 := by omega
        simp [hz] at h hr
        omega
      have hlt : r - Nat.choose b a < Nat.choose b (a-1) := by
        cases a with
        | zero => omega
        | succ a =>
          rw [Nat.choose_succ_succ] at hr
          simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hr ⊢
          omega
      have htail : (fun i : Fin b => occupations (b+1) a r i.castSucc) =
          occupations b (a-1) (r - Nat.choose b a) := by
        funext i
        simp [occupations, bits, ne_of_lt i.isLt, h]
      have hlast : occupations (b+1) a r (Fin.last b) = 1 := by
        simp [occupations, bits, h]
      obtain ⟨hc, hrank⟩ := ih _ _ hlt
      rw [htail, ite_eq_left hlast, ite_eq_left hlast, hc, hrank]
      constructor <;> omega
    · have htail : (fun i : Fin b => occupations (b+1) a r i.castSucc) =
          occupations b a r := by
        funext i
        simp [occupations, bits, ne_of_lt i.isLt, h]
      have hlast : occupations (b+1) a r (Fin.last b) ≠ 1 := by
        simp [occupations, bits, h]
      rw [htail, ite_eq_right hlast, ite_eq_right hlast, Nat.add_zero]
      exact ih a r (lt_of_not_ge h)

def unrank (n : ℕ) (r : Fin (Nat.choose n (n/2))) : HalfFilled n :=
  ⟨occupations n (n/2) r.val, (occupations_spec _ _ _ r.isLt).1⟩

lemma rank_unrank (n : ℕ) (r : Fin (Nat.choose n (n/2))) :
    rank n (n/2) (unrank n r).val = r.val :=
  (occupations_spec _ _ _ r.isLt).2

noncomputable def equiv (n : ℕ) : Fin (Nat.choose n (n/2)) ≃ HalfFilled n :=
  Equiv.ofBijective (unrank n) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_fin, card_halfFilled]⟩
    intro r s h
    apply Fin.ext
    rw [← rank_unrank n r, ← rank_unrank n s, h])

lemma equiv_apply (n : ℕ) (r : Fin (Nat.choose n (n/2))) (i : Fin n) :
    (equiv n r).val i = if bits n (n/2) r.val i.val then 1 else 0 := rfl

lemma equiv_symm_val (n : ℕ) (x : HalfFilled n) :
    ((equiv n).symm x).val = rank n (n/2) x.val := by
  have h : unrank n ((equiv n).symm x) = x := (equiv n).apply_symm_apply x
  rw [← rank_unrank n ((equiv n).symm x), h]

end WUP.FermionicPool.ShortUnrank

