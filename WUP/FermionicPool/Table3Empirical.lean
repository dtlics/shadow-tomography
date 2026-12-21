import WUP.FermionicPool.Table3ScoreBase
import WUP.FermionicPool.Table3Preload
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section

variable {N n : ℕ}

abbrev Rows12Scores (N n : ℕ) := PreloadWord n → Fin 4 → EmpiricalScore N

def scoreWeight (H : FermionicObjective n) (useMatching : Bool)
    (T : PreloadWord n) (j : Fin 4) : ℝ :=
  if useMatching then (if j = 0 then H.lambdaH else 0)
  else if h : j.val < T.val.card then
    H.commonWeight (T.val.orderEmbOfFin rfl ⟨j.val,h⟩)
  else 0

lemma scoreWeight_nonneg (H : FermionicObjective n) (useMatching : Bool)
    (T : PreloadWord n) (j : Fin 4) : 0 ≤ scoreWeight H useMatching T j := by
  unfold scoreWeight
  split_ifs <;> first | exact le_rfl | exact H.lambdaH_nonneg | exact H.commonWeight_nonneg _

lemma scoreWeight_le_lambdaH (H : FermionicObjective n) (useMatching : Bool)
    (T : PreloadWord n) (j : Fin 4) : scoreWeight H useMatching T j ≤ H.lambdaH := by
  unfold scoreWeight
  split_ifs <;> first | exact le_rfl | exact H.lambdaH_nonneg | exact H.commonWeight_le_lambdaH _

def scoreEstimate (H : FermionicObjective n) (useMatching : Bool) (s : Rows12Scores N n)
    (T : PreloadWord n) : ℝ :=
  ∑ j, scoreWeight H useMatching T j * (s T j).mean

end
end WUP.FermionicPool
