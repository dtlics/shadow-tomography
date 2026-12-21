import WUP.FermionicPool.PoolCircuits

namespace WUP.FermionicPool.ShortUnrank

abbrev width (n : ℕ) := n + 1
abbrev total (n : ℕ) := 20*n + 60

def bits : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | b+1,a,r,i =>
    let c := Nat.choose b a
    if i = b then decide (c ≤ r)
    else if c ≤ r then bits b (a-1) (r-c) i else bits b a r i

def input (n Q r : ℕ) : Fin Q → Bool :=
  fun i => if n ≤ i.val ∧ i.val < n + (n+1) then r.testBit (i.val - n) else false

def output (n Q : ℕ) (x : Fin n → Bool) : Fin Q → Bool :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

def Reg (n Q : ℕ) (hQ : total n ≤ Q) (s : Fin Q → Bool) (a r : ℕ) : Prop :=
  readReg (n + width n) (width n) (by unfold total at hQ; unfold width; omega) s = a ∧
  readReg n (width n) (by unfold total at hQ; unfold width; omega) s = r ∧
  (∀ i : Fin Q, n + 2 * width n ≤ i.val → s i = false)

end WUP.FermionicPool.ShortUnrank
