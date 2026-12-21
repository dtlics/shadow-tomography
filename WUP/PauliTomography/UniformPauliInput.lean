import WUP.Foundations.Quantum

namespace WUP.PauliTomography
open WUP.Foundations

/-- Two-bit row-major public input. -/
def pauliDigit : Pauli1 → ℕ
  | .I => 0
  | .X => 1
  | .Y => 2
  | .Z => 3

lemma pauliDigit_lt (p : Pauli1) : pauliDigit p < 4 := by cases p <;> decide

lemma pauliDigit_injective : Function.Injective pauliDigit := by
  intro p q
  cases p <;> cases q <;> decide

def pauliMemSpec {n M : ℕ} (P : Fin M → PauliString n) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin M) (j : Fin n), mem (base+(i.val*n+j.val)) = pauliDigit (P i j)

end WUP.PauliTomography
