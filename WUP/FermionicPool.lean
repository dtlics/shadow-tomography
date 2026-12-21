import WUP.FermionicPool.Upper
import WUP.FermionicPool.Lower

/-!
# Fermionic Pool Estimation & Selection (`WUP.FermionicPool`)

Unified re-export of all certified fermionic-pool and spin-parity qubit-pool modules
(Theorem `thm:pool` / Appendix K and Appendix J.4):
- `WUP.FermionicPool.Upper` (transitively re-exporting `UpperCore`, `UpperFullList`, and
  `UpperSelection`): Appendix K.1–K.4 upper bounds for full-list fermionic pool estimation
  and top-operator selection, plus Appendix J.4 (`app_qubits.tex`) spin-parity qubit pool
  upper and lower bounds (`qubit_pool_local_shadows_ub`, `qubit_pool_unrestricted_lb`,
  `qubit_pool_complete_group_ub`, `qubit_pool_complete_group_lb`).
- `WUP.FermionicPool.Lower` (transitively re-exporting `LowerCore`, `LowerMoments`,
  `LowerStopping`, and `LowerBatches`): Appendix K.5–K.6 adaptive multi-copy fermionic
  pool lower bounds (`prop_pool_batches`) and polynomial-size elementary reversible
  preparation circuits (`DickeGate` + `WUP.LowerBounds.RealGate`, `evalRealCircuit_matchedPhaseCircuit`,
  `ShortCircuitUniformHF`, `pool_short_prep_circuits`).
-/
