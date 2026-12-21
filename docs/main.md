# Main results

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

Both estimates are simultaneous over the requested list. The paper takes $M\ge 2$, $0<\varepsilon<1$ and $0<\delta<1/2$. In Lean, [`paperLog`](../WUP/Foundations/ProbInfo.lean#L61-L62) is the base-two logarithm clipped below at one.

[Theorem 1](#theorem-1) · [Theorem 2](#theorem-2)

## Theorem 1

**Triply efficient shadow tomography for arbitrary Pauli lists** · p. 3 · [Lean index](../Paper.lean#L14)

The algorithm takes a list of $M\ge 2$ Pauli strings and two precision parameters. It chooses one protocol that works for every state. With probability at least $1-\delta$, **all** errors are at most $\varepsilon$.

The sharper copy bound is $O(\varepsilon^{-4}\log(2+d)\log(M/\delta))$, where $2d$ is the binary rank of the anticommutation matrix. Since $2d\le M$, this implies the printed rate. The reset certificate limits each measurement to two fresh copies and the entire live register to $2n$ qubits. The work bound covers the controller, synthesis, and gates along every path.

**Lean statement** · [`WUP.Paper.main_pauli`](../WUP/Paper/MainPauli.lean#L25-L61)

<details>
<summary>Supporting declarations (9)</summary>

- [`WUP.Foundations.paperLog`](../WUP/Foundations/ProbInfo.lean#L61-L62)
- [`WUP.PauliTomography.UniformPublic.main_uniform_total_traced`](../WUP/PauliTomography/UniformPulseTracedTotal.lean#L35-L66)
- [`WUP.Foundations.pauliCommMatrix_rank_spec`](../WUP/Foundations/Quantum.lean#L553-L558)
- [`WUP.PauliTomography.UniformPublic.dyadic_bounds`](../WUP/PauliTomography/UniformPublicDyadic.lean#L17-L29)
- [`WUP.PauliTomography.UniformPublic.compiled_spec`](../WUP/PauliTomography/UniformPublic.lean#L310-L338)
- [`WUP.Foundations.ResetTreeCert`](../WUP/Foundations/StructuralResetTrees.lean#L118-L120)
- [`WUP.PauliTomography.UniformPublic.run_audit`](../WUP/PauliTomography/UniformVoteAudit.lean#L75-L112)
- [`WUP.PauliTomography.UniformPublic.transcriptCost`](../WUP/PauliTomography/UniformGlobalCost.lean#L15-L25)
- [`WUP.PauliTomography.PulseTrace.history`](../WUP/PauliTomography/UniformPulseTracedHistory.lean#L16-L22)

</details>

## Theorem 2

**Polynomial-time shadow tomography** · p. 4 · [Lean index](../Paper.lean#L26)

Fix an input evaluator for the supplied circuits. Each circuit has the requested Hermitian observable as its zero block. The constants in the work bounds may depend on that evaluator. The statements choose a protocol before quantifying over the unknown state.

* **Retained batch.** Reuse gives $O(\varepsilon^{-2}\log^4 M\log(M/\delta))$ copies in batches of size $O(\varepsilon^{-2}\log^4 M)$.
* **Fresh batches.** The filtered construction at $q=2$ gives $O(\varepsilon^{-2}\log^5 M\log(M/\delta))$ copies, batches of size $O(\varepsilon^{-2}\log^2 M)$, and $O(S+n\varepsilon^{-2}\log^2 M)$ live qubits.

Each protocol has simultaneous accuracy and polynomial work. The formal statements record the cost of generating the finite circuits as well as running them.

**Lean statement** · [`WUP.Paper.main_general`](../WUP/Paper/MainGeneral.lean#L64-L136)

<details>
<summary>Supporting declarations (18)</summary>

- [`WUP.GeneralTomography.InputModel`](../WUP/GeneralTomography/StructuralGatePoly.lean#L14-L18)
- [`WUP.Paper.RetainedTrace`](../WUP/Paper/MainGeneral.lean#L25-L39)
- [`WUP.Paper.FreshTrace`](../WUP/Paper/MainGeneral.lean#L41-L60)
- [`WUP.GeneralTomography.thm_main_general_traced`](../WUP/GeneralTomography/TracedMainGeneral.lean#L43-L62)
- [`WUP.GeneralTomography.TracedRetainedResult`](../WUP/GeneralTomography/TracedMainGeneral.lean#L19-L41)
- [`WUP.GeneralTomography.TracedSpaceResult`](../WUP/GeneralTomography/StructuralSpaceTracedMain.lean#L9)
- [`WUP.GeneralTomography.SpaceResultWithTrace`](../WUP/GeneralTomography/StructuralSpaceTracedMainCore.lean#L18-L58)
- [`WUP.GeneralTomography.StructuralRetainedResult`](../WUP/GeneralTomography/StructuralMain2Core.lean#L39-L52)
- [`WUP.GeneralTomography.thm_traced_source_retained_main`](../WUP/GeneralTomography/StructuralRetainedTracedMain.lean#L78-L114)
- [`WUP.GeneralTomography.thm_traced_source_space_main`](../WUP/GeneralTomography/StructuralSpaceTracedMain.lean#L11-L23)
- [`WUP.GeneralTomography.thm_main_general_source`](../WUP/GeneralTomography/StructuralGateGeneral.lean#L13-L73)
- [`WUP.GeneralTomography.Main2FiniteResult`](../WUP/GeneralTomography/StructuralMain2Finite.lean#L13-L32)
- [`WUP.GeneralTomography.StructuralAmpResult`](../WUP/GeneralTomography/StructuralAmplification.lean#L101-L114)
- [`WUP.GeneralTomography.thm_source_retained_H3`](../WUP/GeneralTomography/StructuralGateRetained.lean#L13-L43)
- [`WUP.GeneralTomography.thm_source_space_H8`](../WUP/GeneralTomography/StructuralGateSpace.lean#L76-L134)
- [`WUP.GeneralTomography.InputModel.Supplies`](../WUP/GeneralTomography/StructuralGatePoly.lean#L34-L36)
- [`WUP.GeneralTomography.thm_traced_source_retained_H3`](../WUP/GeneralTomography/StructuralRetainedTracedH3.lean#L99-L139)
- [`WUP.GeneralTomography.structural_amplify`](../WUP/GeneralTomography/StructuralAmplification.lean#L116-L172)

</details>

[Back to the paper index](Results.md)
