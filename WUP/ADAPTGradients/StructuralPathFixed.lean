import WUP.ADAPTGradients.StructuralPathTerms
import WUP.ADAPTGradients.StructuralL1Oracle

/-! Input programs for the three efficiently computable scalars per rotation.
Each program is fixed before precision is selected. The promises concern only
approximation accuracy. Work is computed from the code and its clock. -/
namespace WUP.ADAPTGradients.PathSource
open WUP.Foundations L1Oracle
set_option maxHeartbeats 1200000

section Fixed

structure Terms (M : ℕ) where
  regs : ℕ
  widthDegree : ℕ
  clockDegree : ℕ
  code : Fin M → Fin 3 → Code (regs+3)

variable {M n w R : ℕ} (t : Terms M)

/-- Charge both arms of every test, all immediate words and register addresses.
Storage is distinct from maximum executed instructions. No table indexed by
random histories is a primitive input. -/
def sourceBits {k : ℕ} : Code k → ℕ
  | .seq x y => 8 + sourceBits x + sourceBits y
  | .ifNz _ x y => 8 + Nat.clog 2 k + sourceBits x + sourceBits y
  | .const _ z | .shl _ _ z | .shr _ _ z =>
    16 + 4*Nat.clog 2 k + 2*Nat.clog 2 (z+1)
  | _ => 8 + 4*Nat.clog 2 k

def Terms.inputBits :=
  32 + 2*(t.regs + t.widthDegree + t.clockDegree) +
    ∑ i : Fin M, ∑ j : Fin 3, sourceBits (t.code i j)

def Terms.word (p : ℕ) (i : Fin M) (j : Fin 3) :=
  signed t.widthDegree t.clockDegree p (t.code i j)

def Terms.cost (p : ℕ) :=
  t.inputBits + ∑ i : Fin M, ∑ j : Fin 3, 2 * sramWorstBitOps
    (program t.widthDegree t.clockDegree p (t.code i j))

def Terms.length := ∑ i : Fin M, ∑ j : Fin 3, ((t.code i j).size + 3) * 128 * 2^(t.clockDegree+2*(t.widthDegree+1))
def Terms.degree := t.clockDegree + 2 * (t.widthDegree + 1)

theorem Terms.cost_bound (p : ℕ) : t.cost p ≤ t.inputBits + t.length * (p+1)^t.degree := by
  unfold Terms.cost Terms.length Terms.degree
  apply Nat.add_le_add_left
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (Nat.mul_le_mul_left 2 (program_spec _ _ _ _).2).trans (le_of_eq (by ring))

def Terms.core : TermsCore M :=
  ⟨t.word,t.inputBits,t.cost,t.length,t.degree,t.cost_bound⟩

end Fixed
end WUP.ADAPTGradients.PathSource
