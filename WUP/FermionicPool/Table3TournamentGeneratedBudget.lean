import WUP.FermionicPool.Table3TournamentGeneratedLibrary
import WUP.FermionicPool.Table3TournamentFreq
import WUP.FermionicPool.Table3TournamentDecodeCore

/-! # Per-index charge for generating and decoding both matching tables -/
namespace WUP.FermionicPool.Tournament

def indexPlanWork (n : ℕ) :=
  maskWork n + (smallWork n + (singleDecodeWork n +
    (freqWork n + ((linkWork n + groupDecodeWork n) + (linkWork n + groupDecodeWork n)))))

end WUP.FermionicPool.Tournament
