import WUP.FermionicPool.Table3ShotCompiler
import WUP.FermionicPool.Table3GroupShots
import WUP.FermionicPool.Table3BellShots
import WUP.FermionicPool.Table3MatchingShots

/-!
# Pure-Clifford measurement compilation of Table 3 schedules

Every group, Bell and matching measurement is implemented by a finite RAM program and
an ancilla-free dynamic circuit. The theorem bounds the compiled transcript costs and
transfers event probabilities. The continuation function and terminal classical charge
come from the schedule. Implementing those classical computations needs separate proofs.
-/

namespace WUP.FermionicPool
open WUP.Foundations

theorem pureShotLibrary : PureShotLibrary :=
  ⟨@realizedGroupShot_exists, @realizedBellShot_exists, @realizedMatchShot_exists⟩

namespace Table3Schedule

noncomputable def toPureCliffordRealized {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (pBits : ℕ) : CostedBatchProtocol (QubitVec n) Out B :=
  S.toPureCliffordRealizedWith pureShotLibrary pBits

/-- Pure measurement tree, resource bounds and uniform event transfer, all for one protocol. -/
theorem toPureCliffordRealized_sound {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (pBits : ℕ) (hp : 1 ≤ pBits)
    {N_max M_obs Post_max : ℕ} (hB : S.Bounded N_max M_obs Post_max) :
    ShotTreeSound (Fintype.card H.ι) pBits N_max M_obs Post_max
      (S.toPureCliffordRealized pBits) S.toIdeal :=
  toPureCliffordRealizedWith_sound pureShotLibrary S pBits hp hB

end Table3Schedule
end WUP.FermionicPool
