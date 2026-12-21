import WUP.GeneralTomography.FullStatementChecks
import WUP.GeneralTomography.StructuralGateSource
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
namespace GateRecipe
variable {N N' : ℕ}
lemma Supplies.rewire {P : GateMachine} {L : ℕ} {r : GateRecipe N} {g : LocalGate N}
    (h : Supplies P L r g) (e : Fin N ↪ Fin N') :
    Supplies P (L + 2*Nat.clog 2 N') (r.rewire e) (g.rewire e) := by
  cases h with
  | one h => exact .one (by simp only [bits] at h ⊢; omega)
  | two h => exact .two (by simp only [bits] at h ⊢; omega)


end GateRecipe
def SourceCircuit.pad {a n S : ℕ} (c : SourceCircuit a n S) : SourceCircuit S n S where
  gates := c.gates.map (GateRecipe.rewire (offsetEmb (S+n) (S-a) (a+n) (by have := c.haS; omega)))
  hlen := by simpa using c.hlen
  haS := le_rfl

theorem SourceCircuit.Supplies.pad {a n S : ℕ} {P : GateMachine} {L : ℕ}
    {c : SourceCircuit a n S} {C : LocalGateCircuitDesc a n S}
    (h : c.Supplies P L C) :
    c.pad.Supplies P (L + 2*Nat.clog 2 (S+n)) C.padToBudget := by
  let e := offsetEmb (S+n) (S-a) (a+n) (by have := c.haS; omega)
  change List.Forall₂ _ (c.gates.map (GateRecipe.rewire e)) (C.gates.map (LocalGate.rewire e))
  unfold SourceCircuit.Supplies at h
  generalize c.gates = xs, C.gates = ys at h ⊢
  induction h with
  | nil => exact .nil
  | cons h₁ _ ih => exact .cons (h₁.rewire e) ih

end WUP.GeneralTomography
