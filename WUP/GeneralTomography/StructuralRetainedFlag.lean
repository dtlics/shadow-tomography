import WUP.GeneralTomography.StructuralRetainedLayout

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

abbrev retainedFlagWork (M P N q : ℕ) := 32 * (M + P + N + q + 1)
abbrev retainedFlagWidth (M P N q : ℕ) := retainedFlagWork M P N q + (N + (q + (M + P)))
def retainedFlagCost (M P N q : ℕ) := 100000 * (M + P + 1) * (N + q + Nat.clog 2 (M + P + 1) + 1)^2

def retainedFlagPack (M P N q : ℕ) (g : QubitVec (retainedFlagWork M P N q)) (f : QubitVec N)
    (a : Fin (2 ^ q)) (b : BankBits M P) : QubitVec (retainedFlagWidth M P N q) :=
  splitAddEquiv _ _ (g, splitAddEquiv _ _ (f, splitAddEquiv _ _
    ((qubitVecEquivFin q).symm a, retainedBankEquiv M P b)))

def retainedDecr (M P N q : ℕ) (a : Fin (2 ^ q)) (b : BankBits M P) :=
  if h : a.val < M then runDecrement M P N b ⟨a.val,h⟩ else none

def RetainedFlag (M P N q : ℕ) : Prop :=
  ∃ (w₁ w₂ : List (CliffordTGate (retainedFlagWidth M P N q)))
    (π σ : Equiv.Perm (QubitVec (retainedFlagWidth M P N q))),
    w₁.length ≤ retainedFlagCost M P N q ∧ w₂.length ≤ retainedFlagCost M P N q ∧
    evalCliffordTWord w₁ = permMat π ∧ evalCliffordTWord w₂ = permMat σ ∧
    ∀ a b, ∃ g f,
      π (retainedFlagPack M P N q 0 0 a b) = retainedFlagPack M P N q g f a b ∧
      ((retainedDecr M P N q a b = none ∧ f = 0) ∨
        ∃ (b' : BankBits M P) (k : Fin N), retainedDecr M P N q a b = some (b', k.val + 1) ∧
          f = (fun j => if j = k then 1 else 0) ∧
          σ (retainedFlagPack M P N q g f a b) = retainedFlagPack M P N q 0 0 a b')

end WUP.GeneralTomography
