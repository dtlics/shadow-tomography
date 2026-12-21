# Tables

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

These are consequences and applications of the library results. The first two tables also compare with the literature. The links here distinguish the new arguments from the cited bounds.

[Table 1](#table-1) · [Table 2](#table-2) · [Table 3](#table-3) · [Table 4](#table-4)

## Table 1

**Pauli lists** · p. 3 · [Lean index](../Paper.lean#L291)

At constant confidence, Theorem 1 gives $O(\varepsilon^{-4}\log^2 M)$ copies with batch size two. For all $4^n$ strings the binary rank is exactly $2n$. The full-list corollary gives $O(\varepsilon^{-4}n\log(2n))$ at success probability $2/3$.

The rank proof needs only the single-site $X$ and $Z$ generators. The other algorithms in the table are literature comparisons.

**Lean statement** · [`WUP.Paper.main_pauli_full_list`](../WUP/Paper/MainPauli.lean#L83-L126)

<details>
<summary>Supporting declarations (8)</summary>

- [`WUP.Paper.FullPauliRank.full_list`](../WUP/Paper/FullPauliRank.lean#L46-L49)
- [`WUP.Paper.FullPauliRank.rank_of_surjective`](../WUP/Paper/FullPauliRank.lean#L39-L44)
- [`WUP.Paper.FullPauliRank.rank_of_generators`](../WUP/Paper/FullPauliRank.lean#L23-L37)
- [`WUP.Paper.FullPauliRank.exists_full_list`](../WUP/Paper/FullPauliRank.lean#L51-L57)
- [`WUP.PauliTomography.UniformPublic.main_uniform_total_traced`](../WUP/PauliTomography/UniformPulseTracedTotal.lean#L35-L66)
- [`WUP.Foundations.pauliCommMatrix_rank_spec`](../WUP/Foundations/Quantum.lean#L553-L558)
- [`WUP.PauliTomography.pauli_countsketch_width_le_two_n`](../WUP/PauliTomography/PairAndCompile.lean#L4243-L4275)
- [`WUP.PauliTomography.UniformKernel.compiled_readout_cert`](../WUP/PauliTomography/UniformKernelReadout.lean#L57-L65)

</details>

## Table 2

**General observables** · p. 4 · [Lean index](../Paper.lean#L302)

Set $q=2$ and use constant confidence. The new fresh and retained rows give $O(\varepsilon^{-2}\log^6 M)$ and $O(\varepsilon^{-2}\log^5 M)$ copies. Their batch sizes are $O(\varepsilon^{-2}\log^2 M)$ and $O(\varepsilon^{-2}\log^4 M)$.

For the fixed-list implementation of the noisy-averages comparison, see [Appendix G](arguments.md#noisy-averages). Its continuous statistical guarantee comes from Chen et al. The remaining comparison rows cite prior work.

**Lean statement** · [`WUP.GeneralTomography.thm_traced_source_generatedFresh_H3`](../WUP/Paper/H3.lean#L464-L540)

<details>
<summary>Supporting declarations (6)</summary>

- [`WUP.GeneralTomography.thm_traced_source_retained_H3`](../WUP/GeneralTomography/StructuralRetainedTracedH3.lean#L99-L139)
- [`WUP.GeneralTomography.thm_main_general_source`](../WUP/GeneralTomography/StructuralGateGeneral.lean#L13-L73)
- [`WUP.GeneralTomography.thm_traced_source_generatedFresh_H5`](../WUP/GeneralTomography/StructuralSynthesisTracedFresh.lean#L32-L108)
- [`WUP.GeneralTomography.thm_source_space_H8`](../WUP/GeneralTomography/StructuralGateSpace.lean#L76-L134)
- [`WUP.GeneralTomography.retainedRunCost`](../WUP/GeneralTomography/StructuralMain2Core.lean#L15-L18)
- [`WUP.GeneralTomography.structuralFreshGates`](../WUP/GeneralTomography/StructuralFreshH5.lean#L34-L39)

</details>

## Table 3

**Full fermionic pool at fixed accuracy ratio** · p. 15 · [Lean index](../Paper.lean#L311)

Fix $L=\lambda_H/\varepsilon\ge192$ and $\delta=1/3$ in Table 4. Then $s=\min(n,L)$ is eventually constant. Both the signed list and the choice of one gate take $\Theta(n^2)$ expected copies with single-copy measurements and $\Theta(\log n)$ with pairs.

The proof uses the upper and lower bounds for the full pool. The library name `table3` predates the separate constant-confidence table.

**Lean statement** · [`WUP.FermionicPool.table3_uniform_work_traced`](../WUP/FermionicPool/Table3RetainedTraced.lean#L86-L106)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.LowerBounds.table3_signed_and_selection_short_measurable`](../WUP/FermionicPool/FullStatementChecks.lean#L55-L86)
- [`WUP.LowerBounds.prop_pool_batches_short_elem_measurable`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L831)

</details>

## Table 4

**Full fermionic pool with variable accuracy and confidence** · p. 59 · [Lean index](../Paper.lean#L316)

For a known even objective of at most two-body order, take $L=\lambda_H/\varepsilon\ge192$, $s=\min(n,L)$ and $0<\delta\le 1/3$. Both $L$ and $1/\delta$ are polynomially bounded in $n$.

| Copies per measurement | All signed derivatives | Select one gate |
| --- | --- | --- |
| One | $\Theta(n^2L^2\log(s/\delta))$ | $\Theta(n^2L^2\log(1/\delta))$ |
| At most two | $\Theta(s^2L^2\log(n/\delta))$ | $\Theta(s^2L^2\log(n/(s\delta)))$ |

For either task, arbitrary batches still require $\Omega(L^2\log(n/\delta))$ copies. The retained upper bound is $O(L^2\log^4 n\log(n/\delta))$ with batches of size $O(L^2\log^4 n)$.

The upper bounds hold pathwise and therefore in expectation. The work bounds use the number of supplied terms and their representation. Integer coefficients incur a preparation cost polynomial in their bit width. General coefficients need rounded sampling data or an evaluator with the specified precision.

**Lean statement** · [`WUP.FermionicPool.table3_uniform_work_traced`](../WUP/FermionicPool/Table3RetainedTraced.lean#L86-L106)

<details>
<summary>Supporting declarations (20)</summary>

- [`WUP.LowerBounds.table3_signed_and_selection_short_measurable`](../WUP/FermionicPool/FullStatementChecks.lean#L55-L86)
- [`WUP.LowerBounds.prop_pool_batches_short_elem_measurable`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L831)
- [`WUP.FermionicPool.RetainedRow.Result.traced`](../WUP/FermionicPool/Table3RetainedTraced.lean#L57-L84)
- [`WUP.FermionicPool.GroupOrder.packedShot_exists`](../WUP/FermionicPool/Table3GroupOrderShot.lean#L62-L107)
- [`WUP.FermionicPool.GroupOrder.packedSingletonShot_exists`](../WUP/FermionicPool/Table3GroupOrderSingleton.lean#L33-L64)
- [`WUP.FermionicPool.generatedShot_transcript`](../WUP/FermionicPool/Table3GroupTrace.lean#L9-L39)
- [`WUP.FermionicPool.CDFObjective.init_exact`](../WUP/FermionicPool/Table3CDFObjective.lean#L100-L103)
- [`WUP.FermionicPool.CDFObjective.init_steps`](../WUP/FermionicPool/Table3CDFObjective.lean#L106-L110)
- [`WUP.FermionicPool.CDFObjective.index_exact`](../WUP/FermionicPool/Table3CDFObjective.lean#L57-L67)
- [`WUP.FermionicPool.CDFObjective.objective_exact`](../WUP/FermionicPool/Table3CDFObjective.lean#L69-L78)
- [`WUP.FermionicPool.CDFObjective.Scaled`](../WUP/FermionicPool/Table3CDFObjective.lean#L48)
- [`WUP.FermionicPool.CDFBits.weights_steps`](../WUP/FermionicPool/Table3CDFBits.lean#L135-L141)
- [`WUP.FermionicPool.CDFInteger.weight_eq`](../WUP/FermionicPool/Table3CDFInteger.lean#L58-L73)
- [`WUP.FermionicPool.WorkBound.indexPlanWork_bound`](../WUP/FermionicPool/Table3WorkMajorant.lean#L145-L150)
- [`WUP.FermionicPool.table3_uniform_work`](../WUP/FermionicPool/Table3UniformWork.lean#L42-L71)
- [`WUP.FermionicPool.BoundedControllers`](../WUP/FermionicPool/Table3UniformWork.lean#L25-L31)
- [`WUP.FermionicPool.RetainedRow.Result`](../WUP/FermionicPool/Table3RetainedCore.lean#L791-L850)
- [`WUP.FermionicPool.poolGateEquiv_grad`](../WUP/FermionicPool/FullStatementChecks.lean#L127-L145)
- [`WUP.FermionicPool.Tournament.paidRound`](../WUP/FermionicPool/Table3TournamentRecords.lean#L43-L56)
- [`WUP.FermionicPool.finiteSqrtPartition`](../WUP/FermionicPool/Table3FiniteGroups.lean#L37)

</details>

[Back to the paper index](Results.md)
