import WUP.FermionicPool.Table3SRamLib

namespace WUP.FermionicPool
open WUP.Foundations

/-- Classical postprocessing in the same structural protocol language as the shots. -/
def realizedDetRAM (n B : ℕ) {R M W : ℕ} (p : SRamProg R M W) :
    RealizedProtocol n B R M W := .runSRam p .halt

/-- A coin-free postprocessor compiles to a single halt carrying the actual execution cost. -/
theorem realizedDetRAM_spec (n B : ℕ) {R M W : ℕ} (p : SRamProg R M W)
    (hp : sramMaxCoins p = 0) :
    let P := realizedDetRAM n B p
    isPureCliffordStatic P ∧ (∀ st, AllExecutedCircuitsPureClifford P st) ∧
    P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧
    P.worstBitOps = sramWorstBitOps p ∧ ∀ st, P.toCosted st =
      .halt (sramFinalState p (fun _ => false) st) (sramBitOps p (fun _ => false) st) 0 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [realizedDetRAM, isPureCliffordStatic]
  · intro st
    simp [realizedDetRAM, AllExecutedCircuitsPureClifford, AllExecutedCircuitsPureCliffordK, hp]
  · intro st
    simp only [realizedDetRAM, RealizedProtocol.toCosted, RealizedProtocol.toCostedK, hp, if_true]
    rfl

end WUP.FermionicPool
