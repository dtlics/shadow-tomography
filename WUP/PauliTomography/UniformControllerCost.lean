import WUP.PauliTomography.UniformEndpointCosts
import WUP.PauliTomography.UniformRunCost
import WUP.PauliTomography.UniformRetryPath
import WUP.PauliTomography.UniformRetryKernels
import WUP.PauliTomography.UniformChildCost
import WUP.PauliTomography.UniformGroupCost

/-! # Composing the classical costs

Every retry node is charged for a full group operation, a transition and
both boundary batches. The cold charge is also included once per round.
The resulting bound tolerates execution of both sides of a scalar test.
-/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations UniformKernel UniformRetry
set_option maxHeartbeats 2000000

def stageBudget (U : ℕ) :=
  UniformGroups.groupBudget U + coldBudget U (childBudget U) +
    transitionCost U (childBudget U) + finalBudget U (childBudget U)

theorem stage_poly : UniformPair.Poly stageBudget :=
  ((UniformGroups.groupBudget_poly.add (coldBudget_poly childBudget_poly)).add
    fullTransition_poly).add (finalBudget_poly childBudget_poly)

/-- The dimensions have the order used by the endpoint programs. -/
def workBound (U n M E F Λ L e R V T K b D : ℕ) :=
  overhead n M E F Λ +
    b * (ownCost n M L e V T K + outerBudget L R T (stageBudget U)) +
    UniformMedian.overhead (b/2) M D

private structure Size where
  U : ℕ
  n : ℕ
  M : ℕ
  E : ℕ
  F : ℕ
  L : ℕ
  e : ℕ
  R : ℕ
  V : ℕ
  T : ℕ
  K : ℕ
  b : ℕ
  D : ℕ
  hn : n ≤ U
  hM : M ≤ U
  hE : E ≤ U
  hF : F ≤ U
  hL : L ≤ U
  he : 2^e ≤ U
  hR : 2^R ≤ U
  hV : V ≤ U
  hT : T ≤ U
  hK : K ≤ U
  hb : b ≤ U
  hD : D ≤ U

private theorem outer_poly :
    FitsPoly Size.U (fun i => outerBudget i.L i.R i.T (stageBudget i.U)) := by
  obtain ⟨A,d,h⟩ := outerBudget_poly
  have x := FitsPoly.self Size.U
  have hx : FitsPoly Size.U (fun i => stageBudget i.U) := by
    obtain ⟨a,e,hx⟩ := stage_poly
    exact ⟨a,e,fun i => hx i.U⟩
  have main := (FitsPoly.const Size.U A).mul ((x.add (FitsPoly.const Size.U 1)).pow d)
  have aux := x.mul (hx.add (((FitsPoly.const Size.U 3).mul (x.pow 3)).mul hx))
  exact (main.add aux).mono fun i => h i.U i.L i.R i.T i.hL i.hR i.hT _

private theorem own_poly :
    FitsPoly Size.U (fun i => ownCost i.n i.M i.L i.e i.V i.T i.K) := by
  obtain ⟨A,d,h⟩ := ownCost_poly
  exact ⟨A,d,fun i => h i.U i.n i.M i.L i.e i.V i.T i.K i.hn i.hM i.hL i.he i.hV i.hT i.hK⟩

theorem workBound_poly (Λ : ℕ) :
    ∃ A d : ℕ, ∀ U n M E F L e R V T K b D : ℕ,
      n ≤ U → M ≤ U → E ≤ U → F ≤ U → L ≤ U → 2^e ≤ U → 2^R ≤ U →
      V ≤ U → T ≤ U → K ≤ U → b ≤ U → D ≤ U →
      workBound U n M E F Λ L e R V T K b D ≤ A*(U+1)^d := by
  have x := FitsPoly.self Size.U
  have hm := x.mono Size.hM
  have prep := overhead_poly Λ (x.mono Size.hn) hm (x.mono Size.hE) (x.mono Size.hF)
  have rep := (x.mono Size.hb).mul (own_poly.add outer_poly)
  have med := UniformMedian.overhead_poly (x.mono (fun i => (Nat.div_le_self i.b 2).trans i.hb))
    hm (x.mono Size.hD)
  obtain ⟨A,d,h⟩ := (prep.add rep).add med
  exact ⟨A,d,fun U n M E F L e R V T K b D hn hM hE hF hL he hR hV hT hK hb hD =>
    h ⟨U,n,M,E,F,L,e,R,V,T,K,b,D,hn,hM,hE,hF,hL,he,hR,hV,hT,hK,hb,hD⟩⟩

end WUP.PauliTomography.UniformPublic
