import WUP.PauliTomography.Core
import WUP.PauliTomography.PairAndCompile
import WUP.PauliTomography.MainCore
import WUP.PauliTomography.MainIdeal
import WUP.PauliTomography.CompiledCore
import WUP.PauliTomography.CompiledTree
import WUP.PauliTomography.CompiledMain
import WUP.PauliTomography.PairNoCapCore
import WUP.PauliTomography.PairRetryTree
import WUP.PauliTomography.PairNoCap

/-!
# Pauli Shadow Tomography (`WUP.PauliTomography`)

Umbrella module re-exporting the complete formalization of Pauli shadow tomography:
- **Core & Pair/Compile Infrastructure:** `WUP.PauliTomography.Core`,
  `WUP.PauliTomography.PairAndCompile` (Appendix E.1–E.3, Appendix G.1–G.2, §4).
- **Main Ideal Pipeline:** `WUP.PauliTomography.MainCore` (`prop_one_transition`,
  `lem_retry_tree`, `prop_pauli_run`) and `WUP.PauliTomography.MainIdeal`
  (**Main Theorem 1 — Ideal**, `thm_main_pauli_ideal`, matching `WUP.ADAPTGradients.PauliTomoOracle`).
- **Compiled Clifford+T Pipeline (`SolovayKitaevSpec` only, 0 extra ancillas, `≤ 2 n` live qubits):**
  `WUP.PauliTomography.CompiledCore`, `WUP.PauliTomography.CompiledTree`, and
  `WUP.PauliTomography.CompiledMain` (**Main Theorem 1 — Compiled**,
  `thm_main_pauli_compiled_resources` and `thm_main_pauli_compiled`, matching
  `WUP.ADAPTGradients.PauliTomoCompiledOracle`).
- **Full Two-Copy No-Cap Proposition (Appendix E.4, Proposition E.4):**
  `WUP.PauliTomography.PairNoCapCore`, `WUP.PauliTomography.PairRetryTree`, and
  `WUP.PauliTomography.PairNoCap` (`prop_pair_one_transition`, `lem_pair_retry_tree`,
  `prop_pair_run`, `prop_pair_nocap`, `pair_nocap_register_width_le`).
-/
