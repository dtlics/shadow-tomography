import WUP.FermionicPool.Table3MatchingDecoder
import WUP.FermionicPool.Table3MatchingRouting
import WUP.FermionicPool.Table3MatchingPermutation

namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule MatchingRouting

namespace MatchPack
variable {n : ℕ}

/-- Raw records store the Fisher–Yates digits. The equivalence in the schedule
outcome type is a label for these digits, never a runtime permutation oracle. -/
def digitRoute (u : FisherYatesTuple (2*n)) (T : Finset (Fin (2*n))) (b : Bool)
    (y : BitWord n) : BitComp (Bool × Bool) :=
  (fromDigits (2*n) u).bind fun x => route x (GroupRouting.mask T) b y

lemma digitRoute_steps (u : FisherYatesTuple (2*n)) (T : Finset (Fin (2*n))) (b : Bool)
    (y : BitWord n) : (digitRoute u T b y).steps ≤ 512*(2*n+1)^8 := by
  unfold digitRoute
  rw [BitComp.bind_steps]
  refine (Nat.add_le_add (fromDigits_steps u) (route_steps _ _ _ _)).trans ?_
  ring_nf
  omega

def shotRoute : Route n := fun π T b y =>
  digitRoute ((fisherYatesEquiv (2*n)).symm π) T b y

lemma shotRoute_raw (u : FisherYatesTuple (2*n)) (T : Finset (Fin (2*n))) (b : Bool)
    (y : BitWord n) :
    shotRoute (fisherYatesEquiv (2*n) u) T b y = digitRoute u T b y := by
  simp only [shotRoute, Equiv.symm_apply_apply]

lemma shotRoute_spec (π : Equiv.Perm (Fin (2*n))) (T : Finset (Fin (2*n))) (b : Bool)
    (y : BitWord n) : (shotRoute π T b y).val =
      (decide (permCovers π T), decide ((if b then (1:ℝ) else -1) * matchingReadout π T y = 1)) := by
  simp only [shotRoute, digitRoute, BitComp.bind_val, fromDigits_val, Equiv.apply_symm_apply]
  exact route_spec π T b y

end MatchPack

end WUP.FermionicPool
