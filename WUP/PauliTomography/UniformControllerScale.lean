import WUP.PauliTomography.UniformDispatchBounds
import WUP.PauliTomography.UniformPublicCost
import WUP.PauliTomography.StructuralMain1OutputPoly

/-! One polynomial scale for the memory and all adaptive subroutines. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations Schedule
variable {n M E F : ℕ}
set_option maxHeartbeats 2000000

def measure (n M E F : ℕ) := n + M + 2^E + F

def envelope (P : Fin M → PauliString n) (E F : ℕ) :=
  400002 + measure n M E F + 2^(E+2) + Finset.univ.sup (output (ofInput P E F))

theorem envelope_ge (P : Fin M → PauliString n) (E F : ℕ) :
    measure n M E F ≤ envelope P E F := by unfold envelope; generalize (2:ℕ)^(E+2) = x; omega

theorem dispatch (hM : 2 ≤ M) (P : Fin M → PauliString n) (E F : ℕ)
    (he : 1 ≤ E) : Dispatch (envelope P E F) (ofInput P E F) := by
  apply dispatch_of_fields hM P E F he
  · unfold envelope; generalize (2:ℕ)^(E+2) = x; omega
  · unfold envelope measure; generalize (2:ℕ)^(E+2) = x; generalize (2:ℕ)^E = y; omega
  · unfold envelope; generalize (2:ℕ)^(E+2) = x; omega
  · intro i
    have := Finset.le_sup (f := output (ofInput P E F)) (Finset.mem_univ i)
    unfold envelope; generalize (2:ℕ)^(E+2) = x; omega


theorem envelope_poly : ∃ A d : ℕ, ∀ {n M : ℕ}, 2 ≤ M →
    ∀ (P : Fin M → PauliString n) (E F : ℕ), 1 ≤ E →
      envelope P E F ≤ A * (measure n M E F + 1)^d := by
  obtain ⟨A,d,h⟩ := output_poly
  refine ⟨400007+A,d+1,?_⟩
  intro n M hM P E F he
  let x := measure n M E F
  have hc : Finset.univ.sup (output (ofInput P E F)) ≤ A*(x+1)^d :=
    Finset.sup_le (fun i _ => h hM P E F he i)
  have hl : 2^(E+2) ≤ x*4 := by
    rw [pow_add]
    exact Nat.mul_le_mul_right 4 (by unfold x measure; omega)
  have hx : x+1 ≤ (x+1)^(d+1) := le_self_pow₀ (by omega) (by omega)
  have hd : A*(x+1)^d ≤ A*(x+1)^(d+1) := Nat.mul_le_mul_left A
    (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.le_succ d))
  change 400002+x+2^(E+2)+Finset.univ.sup (output (ofInput P E F)) ≤ (400007+A)*(x+1)^(d+1)
  rw [Nat.add_mul]
  exact Nat.add_le_add (by omega) (hc.trans hd)

end WUP.PauliTomography.UniformPublic

