# The One and the Many

**Polynomial-Time Shadow Tomography** · Dantong Li · Lean 4.35.0

How many copies of an unknown quantum state are needed to estimate the means of a list of observables? This Lean formalization covers the paper’s polynomial-time algorithms for Pauli strings and for observables supplied by circuits, together with the underlying measurement bounds, lower bounds and applications to gradients.

[Main theorems](MainTheorems.lean) · [Paper to Lean](docs/Results.md) · [Proof guide](docs/README.md) · [Verification](docs/verification.md) · [Citation](CITATION.cff)

## Main results

Let $M$ be the number of observables, $n$ the number of qubits, $\varepsilon$ the target error and $\delta$ the failure probability. For circuit observables, $S$ bounds the size of each supplied circuit.

| Result | Total copies, up to constants | Largest batch |
| --- | --- | --- |
| [Theorem 1 · Pauli strings](WUP/Paper/MainPauli.lean#L25-L61) | $\varepsilon^{-4}\log M\log(M/\delta)$ | $2$ |
| [Theorem 2 · retained batch](WUP/Paper/MainGeneral.lean#L79-L89) | $\varepsilon^{-2}\log^4 M\log(M/\delta)$ | $O(\varepsilon^{-2}\log^4 M)$ |
| [Theorem 2 · fresh batches](WUP/Paper/MainGeneral.lean#L90-L99) | $\varepsilon^{-2}\log^5 M\log(M/\delta)$ | $O(\varepsilon^{-2}\log^2 M)$ |

The Pauli protocol uses at most $2n$ live qubits, including its workspace. The fresh-batch circuit protocol uses $O(S+n\varepsilon^{-2}\log^2 M)$ live qubits. The [joint statement of Theorem 2](WUP/Paper/MainGeneral.lean#L64-L136) gives both choices of protocol with the same input model.

## Reading the proofs

The [numbered index](docs/Results.md) follows the arXiv submission. Each entry links to the Lean source and explains any specialization, additional hypotheses or difference in construction. The [Lean index](Paper.lean) lets you jump to declarations from an editor.

| Topic | Guide |
| --- | --- |
| Fresh and retained measurements, information gain | [Appendices A–D](docs/feedback.md) |
| Pauli signs, shared probes, precision and amplification | [Appendices E–G](docs/pauli.md) |
| Empirical tests, interval search and space bounds | [Appendix H](docs/general.md) |
| Adaptive lower bounds and fermionic uncertainty | [Appendices I and K](docs/bounds.md) |
| Sample comparisons and applications to gradients | [Tables 1–4](docs/tables.md) and [further arguments](docs/arguments.md) |

## Build

Install [Lean with elan](https://lean-lang.org/install/). The repository pins Lean 4.35.0 and the exact dependency revisions.

```sh
git clone https://github.com/dtlics/shadow-tomography.git
cd shadow-tomography
lake exe cache get
lake build
```

To inspect just the two main results, build their imports and print the Lean types and their axiom dependencies.

```sh
lake build WUP.Paper.MainPauli WUP.Paper.MainGeneral
lake env lean MainTheorems.lean
```

The full project is large. On a memory-constrained machine, set `LEAN_NUM_THREADS` before starting Lake. See [verification](docs/verification.md) for the whole-library axiom check and kernel replay.

## Using the library

```lean
import WUP

#check WUP.Paper.main_pauli
#check WUP.Paper.main_general
```

The namespace `WUP` comes from an earlier title of the manuscript. The library uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [QuantumInfo from Physlib](https://github.com/leanprover-community/physlib).
