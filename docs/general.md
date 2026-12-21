# General observables

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

Appendix H turns empirical tests into a simultaneous estimation protocol. The parameter `k_q` is the base-two logarithm of the dyadic search parameter $q$.

[Lemma H.1](#lemma-h1) · [Lemma H.2](#lemma-h2) · [Proposition H.3](#proposition-h3) · [Definition H.4](#definition-h4) · [Lemma H.5](#lemma-h5) · [Lemma H.6](#lemma-h6) · [Lemma H.7](#lemma-h7) · [Theorem H.8](#theorem-h8)

## Lemma H.1

**Empirical tests** · p. 43 · [Lean index](../Paper.lean#L161)

For dyadic $K,X\ge 2$, each reading is coupled to the empirical spectral mean within $1/(2\sqrt K)$ except with probability at most $1/X$. Both effects of a Boolean predicate on labels and readings have exact indexed block encodings.

The separate-circuit bound is $\widetilde O(Kn+\sqrt K\,MS)$. For a supplied selector of $\Xi$ gates, use $S'=1+\lfloor2\Xi/M\rfloor$ to obtain $\widetilde O(Kn+\sqrt K(\Xi+M))$. The layout preserves the label, returns its clean scratch and acts as the identity on padded labels. At most $2\Xi$ auxiliary wires are touched. The workspace bound counts the actual active wires.

Use the unconditional finite synthesis instance, set both accuracy exponents for the predicate to zero, and tabulate it on the dyadic outputs.

**Lean statement** · [`WUP.GeneralTomography.Supplied.lem_h1_selector_cost`](../WUP/Paper/H1.lean#L3474-L3527)

<details>
<summary>Supporting declarations (7)</summary>

- [`WUP.GeneralTomography.Supplied.lem_h1_coherent_indexed_effect`](../WUP/Paper/H1.lean#L3008-L3082)
- [`WUP.GeneralTomography.Supplied.Selector`](../WUP/Paper/H1.lean#L47-L60)
- [`WUP.GeneralTomography.Supplied.selectorBudget`](../WUP/Paper/H1.lean#L40-L45)
- [`WUP.GeneralTomography.lem_h1_coherent_indexed_effect`](../WUP/GeneralTomography/IndexedCoherentEffect.lean#L1832-L1912)
- [`WUP.GeneralTomography.lem_h1_coherent_indexed_effect_polynomial`](../WUP/GeneralTomography/FullStatementChecks.lean#L148-L230)
- [`WUP.GeneralTomography.evalCliffordTWord_coherentIndexedEffectWord`](../WUP/GeneralTomography/IndexedCoherentEffect.lean#L1627)
- [`WUP.GeneralTomography.unconditionalFiniteSynthSpec`](../WUP/GeneralTomography/CompiledEffectsPeeling.lean#L87-L90)

</details>

## Lemma H.2

**An alarm after a prediction** · p. 44 · [Lean index](../Paper.lean#L171)

Losing a covered mean at commitment forces the final potential to be at least $15/16$. At each stage the potential is at most the old potential divided by $2q$, plus the number of errors of size at least $7/32$ and $2M/X$.

The quantum version uses the H.1 coupling. The alarm probabilities refer to the implemented effects. Strict threshold comparisons also specify what happens at a tie.

**Lean statement** · [`WUP.BlockEncoding.lem_interval_stage`](../WUP/BlockEncoding.lean#L8228-L8260)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.BlockEncoding.lem_interval_stage_quantum`](../WUP/BlockEncoding.lean#L8263-L8296)
- [`WUP.BlockEncoding.stageNextSign`](../WUP/BlockEncoding.lean#L7869-L7871)

</details>

## Proposition H.3

**One run** · p. 45 · [Lean index](../Paper.lean#L176)

For dyadic $2\le q\le M$, the fresh search uses $O(q^2\varepsilon^{-2}\log^6 M/\log^2 q)$ copies in batches of size $O(\varepsilon^{-2}\log^2 M/\log q)$. At $q=2$, retention uses $O(\varepsilon^{-2}\log^5 M)$ copies with $O(\varepsilon^{-2}\log^4 M)$ in a batch. Both finite protocols meet the failure bound $1/(10M^2)$.

The fresh proof bounds ideal failure by $1/(20M^2)$ and adds at most $1/(20M^2)$ in total variation. The level exponent uses $12+3\lceil\log_2 M\rceil+\ell$. The paper uses 13 as its constant term. A sharper contraction gives the same guarantee with 12.

**Lean statement** · [`WUP.GeneralTomography.thm_traced_source_generatedFresh_H3`](../WUP/Paper/H3.lean#L464-L540)

<details>
<summary>Supporting declarations (12)</summary>

- [`WUP.GeneralTomography.thm_traced_source_retained_H3`](../WUP/GeneralTomography/StructuralRetainedTracedH3.lean#L99-L139)
- [`WUP.GeneralTomography.peelingAExp`](../WUP/GeneralTomography/Peeling.lean#L2842-L2844)
- [`WUP.GeneralTomography.mistake_contraction_step_fresh_H3`](../WUP/Paper/H3.lean#L23)
- [`WUP.GeneralTomography.peeling_multi_level_fail_le_H3`](../WUP/Paper/H3.lean#L187)
- [`WUP.GeneralTomography.thm_freshIdealProcessOfRealized_fail_le_H3`](../WUP/Paper/H3.lean#L425-L458)
- [`WUP.GeneralTomography.thm_source_retained_H3`](../WUP/GeneralTomography/StructuralGateRetained.lean#L13-L43)
- [`WUP.GeneralTomography.RetainedOneBounds`](../WUP/GeneralTomography/StructuralMain2Core.lean#L23-L37)
- [`WUP.GeneralTomography.retainedRunCost`](../WUP/GeneralTomography/StructuralMain2Core.lean#L15-L18)
- [`WUP.GeneralTomography.h3Protocol_spec`](../WUP/GeneralTomography/StructuralRetainedProtocol.lean#L67)
- [`WUP.GeneralTomography.thm_freshIdealProcessOfRealized_fail_le`](../WUP/GeneralTomography/StructuralFreshH5Ideal.lean#L59-L92)
- [`WUP.GeneralTomography.peeling_fresh_resource_bounds`](../WUP/GeneralTomography/Peeling.lean#L3483)
- [`WUP.GeneralTomography.thm_source_generatedFresh_H5`](../WUP/GeneralTomography/StructuralFreshGeneratedSource.lean#L14-L77)

</details>

## Definition H.4

**Block encoding** · p. 45 · [Lean index](../Paper.lean#L191)

`IsBlockEncoding` requires a unitary and the inequality $\|A-\alpha U_{00}\|\le\eta$ in operator norm. Specialize the auxiliary index type to the bit strings on $a$ qubits. Both auxiliary indices in `zeroBlock` are fixed to zero.

**Lean statement** · [`WUP.Foundations.IsBlockEncoding`](../WUP/Foundations/Quantum.lean#L1283-L1288)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.Foundations.zeroBlock`](../WUP/Foundations/Quantum.lean#L1204-L1206)
- [`WUP.Foundations.zeroBlock_apply`](../WUP/Foundations/Quantum.lean#L1208-L1210)

</details>

## Lemma H.5

**Circuit complexity of one run** · p. 45 · [Lean index](../Paper.lean#L196)

The finite fresh search approximates the ideal sign history within $1/(20M^2)$ in total variation. Every path uses $\widetilde O(q^2(M^2S/\varepsilon+Mn/\varepsilon^2))$ Clifford+T gates and $M+O(S+\log(M/\varepsilon))$ qubits beyond the batch.

Subtract the data register from `structuralFreshWidth` to read off the overhead. The trace covers source queries, circuit generation, feedback arithmetic, execution and aborts. The H.3 refinement sharpens failure for this same circuit.

**Lean statement** · [`WUP.GeneralTomography.thm_traced_source_generatedFresh_H5`](../WUP/GeneralTomography/StructuralSynthesisTracedFresh.lean#L32-L108)

<details>
<summary>Supporting declarations (6)</summary>

- [`WUP.GeneralTomography.thm_traced_source_generatedFresh_H3`](../WUP/Paper/H3.lean#L464-L540)
- [`WUP.GeneralTomography.thm_source_generatedFresh_H5`](../WUP/GeneralTomography/StructuralFreshGeneratedSource.lean#L14-L77)
- [`WUP.GeneralTomography.freshIdealProcessOfRealized`](../WUP/GeneralTomography/StructuralFreshH5Ideal.lean#L11-L26)
- [`WUP.GeneralTomography.structuralFreshGates`](../WUP/GeneralTomography/StructuralFreshH5.lean#L34-L39)
- [`WUP.GeneralTomography.structuralFreshWidth`](../WUP/GeneralTomography/StructuralFreshH5.lean#L21-L23)
- [`WUP.GeneralTomography.structuralFreshCopies`](../WUP/GeneralTomography/StructuralFreshH5.lean#L29-L32)

</details>

## Lemma H.6

**Products** · p. 45 · [Lean index](../Paper.lean#L205)

A shared workspace and a counter with $\lceil\log_2(m+1)\rceil$ bits encode a product of $m$ zero blocks with one use of each unitary. Incrementing on a nonzero workspace prevents a rejected branch from returning to zero.

The other gates cost $O(m(a+\log(2m)))$. The auxiliary space is $O(a+\log(2m))$. The exact bound counts calls to the supplied unitaries. The compiled version separately accounts for synthesis and its error.

**Lean statement** · [`WUP.BlockEncoding.lem_reusable_product`](../WUP/BlockEncoding.lean#L712-L747)

<details>
<summary>Supporting declarations (4)</summary>

- [`WUP.BlockEncoding.reusableProdUnitary`](../WUP/BlockEncoding.lean#L390-L396)
- [`WUP.GeneralTomography.DFS.finite_average`](../WUP/GeneralTomography/StructuralDFS.lean#L442-L496)
- [`WUP.GeneralTomography.DFS.rot_null`](../WUP/GeneralTomography/StructuralDFS.lean#L177-L180)
- [`WUP.GeneralTomography.lem_compiled_reusable_product`](../WUP/GeneralTomography/CompiledCleanSim.lean#L1612-L1661)

</details>

## Lemma H.7

**Clean simulation** · p. 46 · [Lean index](../Paper.lean#L212)

For a Hermitian zero block $A$, take $r=\max(1,\lceil2|t|\rceil)$ and $m=\lceil2\log_2(4r/\xi)\rceil$. The construction simulates $e^{-itA}$ to vector error $\xi$ using $O(rm)$ controlled calls and inverses, $O(rm(a+\log m))$ other gates and $O(a+\log m)$ clean qubits.

The comparison includes the returned workspace and arbitrary finite reference systems. The query theorem accepts real time, including the rational times of the paper. Local synthesis has its own precision budget.

**Lean statement** · [`WUP.BlockEncoding.lem_clean_sim`](../WUP/BlockEncoding.lean#L1996)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.BlockEncoding.cleanSimStepUnitary`](../WUP/BlockEncoding.lean#L1979-L1986)
- [`WUP.GeneralTomography.lem_compiled_clean_sim`](../WUP/GeneralTomography/CompiledCleanSim.lean#L3200)

</details>

## Theorem H.8

**Space for general observables** · p. 47 · [Lean index](../Paper.lean#L217)

The filtered algorithm uses $O(q^2\varepsilon^{-2}\log^5 M\log(M/\delta)/\log^2 q)$ copies, batches of size $O(\varepsilon^{-2}\log^2 M/\log q)$, and $O(S+n\varepsilon^{-2}\log^2 M/\log q)$ live qubits.

The Lean parameter `k_q` is $\log_2 q$. The polynomial work bound covers the pilot and feedback controller. Set `k_q` to one for the fresh construction of Theorem 2. The sharper gate count in H.5 concerns a different construction.

**Lean statement** · [`WUP.GeneralTomography.thm_traced_source_space_main`](../WUP/GeneralTomography/StructuralSpaceTracedMain.lean#L11-L23)

<details>
<summary>Supporting declarations (9)</summary>

- [`WUP.GeneralTomography.SpaceResultWithTrace`](../WUP/GeneralTomography/StructuralSpaceTracedMainCore.lean#L18-L58)
- [`WUP.GeneralTomography.thm_source_space_H8`](../WUP/GeneralTomography/StructuralGateSpace.lean#L76-L134)
- [`WUP.GeneralTomography.FiniteSpaceResult`](../WUP/GeneralTomography/StructuralSpaceFiniteAmp.lean#L7-L24)
- [`WUP.GeneralTomography.SpaceFiniteTrace`](../WUP/GeneralTomography/StructuralSpaceFiniteRun.lean#L47-L61)
- [`WUP.GeneralTomography.StructuralAmpResult`](../WUP/GeneralTomography/StructuralAmplification.lean#L101-L114)
- [`WUP.GeneralTomography.spaceWidthRate`](../WUP/GeneralTomography/StructuralSpaceH8Rates.lean#L17-L18)
- [`WUP.GeneralTomography.pilotTrace_budget`](../WUP/GeneralTomography/StructuralSpaceTraced.lean#L116-L130)
- [`WUP.GeneralTomography.spaceAmplifiedCopies`](../WUP/GeneralTomography/StructuralSpaceH8Rates.lean#L20-L22)
- [`WUP.GeneralTomography.slotTrace_budget`](../WUP/GeneralTomography/StructuralSpaceTraced.lean#L132-L151)

</details>

[Back to the paper index](Results.md)
