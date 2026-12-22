# Guide to the formalization

[Project overview](../README.md) · [Paper to Lean](Results.md) · [Lean index](../Paper.lean) · [Verification](verification.md)

Use the [numbered index](Results.md) to find a result by its page or theorem number. The [two main statements](../MainTheorems.lean) are a shorter route for readers interested in the algorithms. In a Lean editor, use Go to Definition on a declaration and hover over a symbol to see its type.

## What the main statements say

In [Theorem 1](../WUP/Paper/MainPauli.lean#L25-L61), the protocol is chosen from the list and the requested precision. The final quantifier ranges over all input states. The single success event asks for every entry of the output list to be accurate at once. The [sharper copy cap](../WUP/PauliTomography/UniformPulseTracedTotal.lean#L35-L66) depends on half the binary rank of the [Pauli anticommutation matrix](../WUP/Foundations/Quantum.lean#L553-L558). Bounding that rank by the list length gives the paper's general estimate. The reset certificate bounds the live quantum registers throughout a run.

[Theorem 2](../WUP/Paper/MainGeneral.lean#L64-L136) fixes an efficient description model before the problem size varies. The supplied circuits implement the requested observables as zero blocks. One construction [retains a batch](../WUP/GeneralTomography/TracedMainGeneral.lean#L19-L41) for successive readings. The other takes [fresh batches](../WUP/GeneralTomography/StructuralSpaceTracedMainCore.lean#L18-L58) and controls peak space. These are two different algorithms. Each has its own accuracy and resource guarantees.

## Where to start reading

| Topic | Source |
| --- | --- |
| Main statements and results specific to the submitted version | [Paper](../WUP/Paper/) |
| Quantum states, gates, classical bit costs and measurement protocols | [Foundations](../WUP/Foundations/) |
| The underlying experiment and its risk | [Weak measurement](../WUP/WeakMeasurement/) |
| Reuse, replay and information gain | [Information gain](../WUP/InfoGain.lean) and [feedback](../WUP/FeedbackInfo/) |
| Pauli estimation, schedules and finite controllers | [Pauli tomography](../WUP/PauliTomography/) |
| Block encodings, search, retained and fresh circuits | [General tomography](../WUP/GeneralTomography/) |
| Adaptive transcripts and lower bounds | [Lower bounds](../WUP/LowerBounds/) |
| Derivative estimation and selection | [Fermionic pool](../WUP/FermionicPool/) and [gradients](../WUP/ADAPTGradients/) |

## Relating the library to the paper

The source tree is organized by topic. For example, the proof of [I.1](bounds.md#lemma-i1) combines the measurable protocol in the lower-bound library with an identification of relative entropy using Mathlib. The proof of [E.3](pauli.md#proposition-e3) gives the survivor-only allocation and distinguishes the finite controller used by Theorem 1. The [tables](tables.md) use the submitted numbering even where the underlying identifiers still start with `table3`.

## Interpreting a verification claim

Lean checks the propositions, definitions and proofs in this repository. The correspondence between a mathematical assertion in the manuscript and a Lean declaration is a separate reading of those statements. Some bounds follow by specializing a stronger result or combining several declarations. Earlier proof variants and additional results are retained in the library. The names and section numbers in historical comments can differ from those in [arXiv:2612.32995v1](https://arxiv.org/abs/2612.32995v1).

The work bounds count mathematical operations in the stated access models. They include finite bit operations and quantum gates where the paper charges both. They presuppose the specified representations of known inputs and the stated efficient circuit evaluators. The project does not extract a stand-alone implementation for a particular quantum computer. Comparisons that rely on prior literature retain those hypotheses.

The permitted standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The two commands `#print axioms` in [MainTheorems.lean](../MainTheorems.lean) make the dependencies of the main results directly inspectable.
