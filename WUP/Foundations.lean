import WUP.Foundations.Quantum
import WUP.Foundations.ProbInfo

/-!
# WUP Shared Foundations (`WUP.Foundations`)

Unified Wave 0 re-export combining:
- `WUP.Foundations.Quantum`: multi-qubit Pauli strings, binary commutation matrix
  (even rank `2d ≤ min(2n, M)`), anticommutation uncertainty (`eq:sign-anticomm`),
  Jordan-Wigner Majorana & fermionic operators with CARs, unitary/Heisenberg
  evolution and Duhamel perturbation bounds, block encodings (`def:block-encoding`),
  and quantum tests / loss operator (`eq:loss-operator`) / minimax uncertainty floor.
- `WUP.Foundations.ProbInfo`: paper log convention, finite probability &
  concentration (Markov, Hoeffding, Chernoff, Azuma-Hoeffding, Lemma G.2 median
  amplification), classical divergences (`kl_clipped_bound`, Pinsker, Hellinger,
  DPI, chain rules), genuine `AdaptiveBatchProtocol` over `MState`/`POVM`, and
  explicit external specs `SolovayKitaevSpec` and `CoherentGradOracleSpec`.
-/
