import WUP.FermionicPool.Table3CliffordCore
namespace WUP.FermionicPool
noncomputable section

structure EmpiricalScore (N : ℕ) where
  count : ℕ
  le : count ≤ N
  pos : Fin count → Bool

variable {N n : ℕ}

def EmpiricalScore.mean (s : EmpiricalScore N) : ℝ :=
  (s.count : ℝ)⁻¹ * ∑ i, if s.pos i then (1 : ℝ) else -1

end
end WUP.FermionicPool
