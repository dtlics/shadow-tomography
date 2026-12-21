import WUP.Foundations.StructuralCostModel

/-! Finite adaptive measurement trees for fresh shots. The depth parameter counts
all measurement bits, including discarded work wires, and all random bits. -/
noncomputable section

namespace WUP.GeneralTomography
open WUP.Foundations

inductive FreshTree (n B : ℕ) (Out : Type) where
  | halt (x : Out)
  | measure (s : RealizedQuantumStep n B) (next : QubitVec s.stepLiveQubits → FreshTree n B Out)
  | coin (q : ℕ) (next : BitWord (q + 1) → FreshTree n B Out)

namespace FreshTree
variable {n B : ℕ} {Out : Type}

def law [Fintype Out] [DecidableEq Out] :
    FreshTree n B Out → MState (QubitVec n) → ProbDistribution Out
  | .halt x, _ => ProbDistribution.constant x
  | .measure s next, ρ =>
      probMap Prod.snd (probBind (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) (fun y => law (next y) ρ))
  | .coin q next, ρ =>
      probMap Prod.snd (probBind (ramUnifBitWordDist (q+1)) (fun y => law (next y) ρ))

def Bounds : FreshTree n B Out → ℕ → ℕ → ℕ → ℕ → Prop
  | .halt _, _, _, _, _ => True
  | .measure s next, C, G, Q, D =>
      s.k ≤ C ∧ s.stepGateCount ≤ G ∧ s.stepLiveQubits ≤ Q ∧ s.stepLiveQubits ≤ D ∧
        ∀ y, Bounds (next y) (C - s.k) (G - s.stepGateCount) Q (D - s.stepLiveQubits)
  | .coin q next, C, G, Q, D =>
      q + 1 ≤ D ∧ ∀ y, Bounds (next y) C G Q (D - (q + 1))

end FreshTree
end WUP.GeneralTomography
