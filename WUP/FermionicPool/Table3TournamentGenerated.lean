import WUP.FermionicPool.Table3TournamentGeneratedBudget
import WUP.FermionicPool.Table3TournamentGeneratedLift
import WUP.FermionicPool.Table3TournamentDecode

/-! # Finite measurement planning for the adaptive tournament -/
namespace WUP.FermionicPool.Tournament

def planLibrary : PlanLibrary where
  freq := freqWork
  single := singleDecodeWork
  group := groupDecodeWork
  split := freqPlan
  small := singleDecode
  decode := groupDecode

theorem planLibrary_work (n : ℕ) : planLibrary.indexWork n = indexPlanWork n := rfl

end WUP.FermionicPool.Tournament
