import WUP.LowerBounds.Core
import WUP.LowerBounds.PauliSigns
import WUP.LowerBounds.GeneralWeyl

/-!
# Information-Theoretic Lower Bounds (Appendix I: `WUP.LowerBounds`)

Unified re-export of all Appendix I lower-bound modules:
- `WUP.LowerBounds.Core`: Weyl tensor-moment partial-permutation bound (`subsec:weyl`),
  symmetric-transfer `lem_sym_transfer` (`lem:sym-transfer`, `app_symmetric.tex`),
  and batch-adaptive KL/TV chain-rule tools.
- `WUP.LowerBounds.PauliSigns`: commuting total-copy lower bound (`app_batch.tex:2–25`),
  Proposition I.1 (`prop_sign_kl`, `prop:sign-kl`), Corollary I.2 (`cor_pair_benchmark`,
  `cor:pair-benchmark`), and Appendix I.1b anticommuting / tensor-product benchmarks.
- `WUP.LowerBounds.GeneralWeyl` (re-exporting `GeneralWeylCore` & `GeneralWeylBatch`):
  Proposition I.4 (`prop_weyl`, `prop:weyl`, `app_batch.tex:61–226`) for both mixed and
  unknown real pure states with explicit `O(ε⁻² log³ M)`-gate `RealGate` circuits and
  the polylogarithmic-copy batch-size lower bound `prop_weyl_polylog_batch_lb`.
-/
