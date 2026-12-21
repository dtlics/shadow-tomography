import WUP.Foundations
import Mathlib.Data.Finset.Sort

open WUP.Foundations

namespace Finset

def pauliActiveOrder {m : ℕ} (s : Finset (Fin m)) : s ≃ Fin s.card :=
  (s.orderIsoOfFin rfl).toEquiv.symm

def pauliDigit : Pauli1 → ℕ
  | .I => 0
  | .X => 1
  | .Y => 2
  | .Z => 3

private def pauliLex (n : ℕ) : LinearOrder (PauliString n) := LinearOrder.lift'
    (fun p => List.ofFn (fun i => pauliDigit (p i))) (by
      intro p q h
      have he := List.ofFn_injective h
      funext i
      have hi : pauliDigit (p i) = pauliDigit (q i) := congrFun he i
      cases h1 : p i <;> cases h2 : q i <;> simp [h1,h2,pauliDigit] at hi ⊢)
 
def pauliLabelOrder {n : ℕ} (s : Finset (PauliString n)) : s ≃ Fin s.card :=
  letI := pauliLex n
  (s.orderIsoOfFin rfl).toEquiv.symm

theorem pauliLabelOrder_strictMono {n : ℕ} (s : Finset (PauliString n))
    (i j : Fin s.card) (h : i < j) :
    List.ofFn (fun k => pauliDigit ((s.pauliLabelOrder.symm i).val k)) <
      List.ofFn (fun k => pauliDigit ((s.pauliLabelOrder.symm j).val k)) := by
  letI := pauliLex n
  exact (s.orderIsoOfFin rfl).strictMono h

theorem pauliActiveOrder_strictMono {m : ℕ} (s : Finset (Fin m))
    (i j : Fin s.card) (h : i < j) :
    (s.pauliActiveOrder.symm i).val < (s.pauliActiveOrder.symm j).val :=
  (s.orderIsoOfFin rfl).strictMono h

end Finset

namespace Fintype

private def splitRows {m : ℕ} (r : Fin (m+1) → ℕ) :
    (Σ i, Fin (r i)) ≃ Fin (r 0) ⊕ (Σ j : Fin m, Fin (r j.succ)) where
  toFun x := Fin.cases (motive := fun i => Fin (r i) → _) Sum.inl
    (fun j k => Sum.inr ⟨j,k⟩) x.1 x.2
  invFun
    | .inl k => ⟨0,k⟩
    | .inr ⟨j,k⟩ => ⟨j.succ,k⟩
  left_inv := by
    rintro ⟨i,k⟩; cases i using Fin.cases <;> simp
  right_inv := by
    rintro (k|⟨j,k⟩) <;> simp

def pauliRowOrder : {m : ℕ} → (r : Fin m → ℕ) → (Σ i, Fin (r i)) ≃ Fin (∑ i, r i)
  | 0, r =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun k => False.elim (by have h := k.isLt; simp at h)
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun k => False.elim (by have h := k.isLt; simp at h) }
  | m+1, r =>
    (splitRows r).trans ((Equiv.sumCongr (Equiv.refl _) (pauliRowOrder (fun j : Fin m => r j.succ))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ r).symm)))

def pauliRowsOfCardEq {m t : ℕ} {r : Fin m → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) : (Σ i, Fin (r i)) ≃ Fin t :=
  (pauliRowOrder r).trans (finCongr (by simpa [Fintype.card_sigma] using h))

end Fintype

