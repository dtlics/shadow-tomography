import WUP.Foundations.StructuralCostModel
namespace WUP.PauliTomography
inductive NatExpr where
  | const (n : ℕ)
  | load (i : ℕ)
  | add (x y : NatExpr)
  | mul (x y : NatExpr)
  | sub (x y : NatExpr)
  | le (x y : NatExpr)
  | eq (x y : NatExpr)
  | div (x y : NatExpr)
  | sqrt (x : NatExpr)
  | mux (c t e : NatExpr)

namespace NatExpr

def eval (mem : ℕ → ℕ) : NatExpr → ℕ
  | .const n => n
  | .load i => mem i
  | .add x y => eval mem x + eval mem y
  | .mul x y => eval mem x * eval mem y
  | .sub x y => eval mem x - eval mem y
  | .le x y => if eval mem x ≤ eval mem y then 1 else 0
  | .eq x y => if eval mem x = eval mem y then 1 else 0
  | .div x y => eval mem x / eval mem y
  | .sqrt x => Nat.sqrt (eval mem x)
  | .mux c t e => if eval mem c ≠ 0 then eval mem t else eval mem e

def size : NatExpr → ℕ
  | .const _ => 1
  | .load _ => 1
  | .add x y => size x + size y + 1
  | .mul x y => size x + size y + 1
  | .sub x y => size x + size y + 1
  | .le x y => size x + size y + 1
  | .eq x y => size x + size y + 1
  | .div x y => size x + size y + 1
  | .sqrt x => size x + 1
  | .mux c t e => size c + size t + size e + 1

def span : NatExpr → ℕ
  | .const _ => 0
  | .load i => i + 1
  | .add x y => max (span x) (span y)
  | .mul x y => max (span x) (span y)
  | .sub x y => max (span x) (span y)
  | .le x y => max (span x) (span y)
  | .eq x y => max (span x) (span y)
  | .div x y => max (span x) (span y)
  | .sqrt x => span x
  | .mux c t e => max (max (span c) (span t)) (span e)

def peak (mem : ℕ → ℕ) : NatExpr → ℕ
  | .const n => n
  | .load i => mem i
  | .add x y => max (max (peak mem x) (peak mem y)) (eval mem (.add x y))
  | .mul x y => max (max (peak mem x) (peak mem y)) (eval mem (.mul x y))
  | .sub x y => max (max (peak mem x) (peak mem y)) (eval mem (.sub x y))
  | .le x y => max (max (peak mem x) (peak mem y)) (eval mem (.le x y))
  | .eq x y => max (max (peak mem x) (peak mem y)) (eval mem (.eq x y))
  | .div x y => max (max (peak mem x) (peak mem y)) (eval mem (.div x y))
  | .sqrt x => max (peak mem x) (eval mem (.sqrt x))
  | .mux c t e => max (max (max (peak mem c) (peak mem t)) (peak mem e)) (eval mem (.mux c t e))

def literal : NatExpr → ℕ
  | .const n => n
  | .load _ => 0
  | .add x y => max (literal x) (literal y)
  | .mul x y => max (literal x) (literal y)
  | .sub x y => max (literal x) (literal y)
  | .le x y => max (literal x) (literal y)
  | .eq x y => max (literal x) (literal y)
  | .div x y => max (literal x) (literal y)
  | .sqrt x => literal x
  | .mux c t e => max (max (literal c) (literal t)) (literal e)

theorem size_pos (x : NatExpr) : 0 < x.size := by
  cases x <;> simp [size]

theorem eval_le_peak (x : NatExpr) (mem : ℕ → ℕ) : x.eval mem ≤ x.peak mem := by
  cases x <;> simp only [peak] <;> first | exact le_max_right _ _ | exact le_rfl

end NatExpr
end WUP.PauliTomography
