import WUP.FermionicPool.Table3BitController

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical

variable {n B : ℕ} {A Out : Type}

theorem IsPureCliffordRealizedTree.bindCosted {P : CostedBatchProtocol (QubitVec n) A B}
    (h : IsPureCliffordRealizedTree P) (K : A → CostedBatchProtocol (QubitVec n) Out B)
    (hK : ∀ a, IsPureCliffordRealizedTree (K a)) : IsPureCliffordRealizedTree (costedBind P K) := by
  induction h with
  | haltLeaf x b => exact pureEntry b (hK x)
  | bindRealized Q st hs hd next _ ih =>
    rw [decisionBind_assoc]
    exact .bindRealized Q st hs hd _ (fun s => ih s K hK)

end WUP.FermionicPool
