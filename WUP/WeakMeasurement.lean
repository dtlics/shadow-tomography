import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.RetainedBatch
import WUP.WeakMeasurement.CountSketch

/-!
# Weak Measurement Engine (`WUP.WeakMeasurement`)

Unified re-export of all certified weak-measurement modules (Appendices A, B, and F):
- `WUP.WeakMeasurement.Core`: Appendix A core lemmas (`lem_var_energy`, `lem_dispersion`,
  `lem_start_pulse`, `lem_step_inductive`, `lem_block_drift`, `lem_step_drift`,
  `thm_fresh_protocol`).
- `WUP.WeakMeasurement.RetainedBatch` (re-exporting `RetainedBatchCore` and
  `RetainedBatchProtocol`): Appendix B concrete retained-batch protocol (`lem_spread_floor`,
  `keep_step_ineq`, `keep_step_ineq_start`, `retainedBatchRisk_bound`, `thm_keep`),
  Appendix B.3 (`optional_linear_field_variance`), and Appendix B.4
  (`mixed_orbit_uncertainty_real_paulis`).
- `WUP.WeakMeasurement.CountSketch`: Appendix F CountSketch hashed probes and
  finite-precision ψ-coin weak measurement (`prop_countsketch`, `psiCoinProbRat`).
-/
