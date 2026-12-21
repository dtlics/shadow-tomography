# The One and the Many

**Polynomial-Time Shadow Tomography** · Dantong Li · Lean 4

How many copies of an unknown quantum state are needed to estimate the means of a list of observables? This repository formalizes two polynomial-time algorithms from the paper. Both give simultaneous accuracy for the whole list.

[Main theorems](MainTheorems.lean) · [Guide to the proofs](docs/README.md) · [Lean library](WUP/) · [Citation](CITATION.cff)

## Main results

Let $M$ be the number of observables, $n$ the number of qubits, $\varepsilon$ the target error and $\delta$ the failure probability. For circuit observables, $S$ bounds the size of each supplied circuit.

| Result | Total copies, up to constants | Largest batch |
| --- | --- | --- |
| [Theorem 1 · Pauli strings](WUP/PauliTomography/UniformPulseTracedTotal.lean#L35-L66) | $\varepsilon^{-4}\log M\log(M/\delta)$ | $2$ |
| [Theorem 2 · retained batch](WUP/GeneralTomography/TracedMainGeneral.lean#L19-L62) | $\varepsilon^{-2}\log^4 M\log(M/\delta)$ | $O(\varepsilon^{-2}\log^4 M)$ |
| [Theorem 2 · fresh batches](WUP/GeneralTomography/StructuralSpaceTracedMainCore.lean#L18-L58) | $\varepsilon^{-2}\log^5 M\log(M/\delta)$ | $O(\varepsilon^{-2}\log^2 M)$ |

The Pauli protocol uses at most $2n$ live qubits, including its workspace. The fresh-batch circuit protocol uses $O(S+n\varepsilon^{-2}\log^2 M)$ live qubits. The [joint statement of Theorem 2](WUP/GeneralTomography/TracedMainGeneral.lean#L43-L62) gives both choices of protocol with the same input model.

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
lake build WUP.PauliTomography.UniformPulseTracedTotal WUP.GeneralTomography.TracedMainGeneral
lake env lean MainTheorems.lean
```

The full project is large. On a memory-constrained machine, set `LEAN_NUM_THREADS` before starting Lake. The [guide](docs/README.md) explains the resource definitions, the paper's numbering and the scope of the formalization.

## Using the library

```lean
import WUP

#check WUP.PauliTomography.UniformPublic.main_uniform_total_traced
#check WUP.GeneralTomography.thm_main_general_traced
```

The namespace `WUP` comes from an earlier title of the manuscript. The library uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [QuantumInfo from Physlib](https://github.com/leanprover-community/physlib).
