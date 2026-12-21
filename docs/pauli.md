# Pauli measurements

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

Appendices E–G cover the ideal voting protocol, shared probes, finite implementation and amplification. See also the [finite pointer construction](arguments.md#noisy-averages) in Appendix G.

[Proposition E.1](#proposition-e1) · [Lemma E.2](#lemma-e2) · [Proposition E.3](#proposition-e3) · [Proposition F.1](#proposition-f1) · [Lemma G.1](#lemma-g1) · [Lemma G.2](#lemma-g2)

## Proposition E.1

**Progress in one attempt** · p. 37 · [Lean index](../Paper.lean#L109)

Given a successful pilot, the expected number of missed positions in an attempt is at most $(m+\mathcal D)/32$. This applies to a doubling $u=2t$ and to a jump $u>2t$ when $mt^2\ge c_1^2d/16$.

The proof keeps the saved comparisons and their total excess charge. On a jump, central dephasing preserves the tested means and bounds the replay information by $2d\ln 2$. Positions may repeat a label.

**Lean statement** · [`WUP.PauliTomography.prop_one_transition`](../WUP/PauliTomography/MainCore.lean#L3872)

<details>
<summary>Supporting declarations (4)</summary>

- [`WUP.PauliTomography.slotReplayState_pauli_dephase_holevo`](../WUP/PauliTomography/MainCore.lean#L1819)
- [`WUP.PauliTomography.central_pauli_dephasing_holevo`](../WUP/PauliTomography/Core.lean#L2266)
- [`WUP.PauliTomography.rescaled_ratio_bias`](../WUP/PauliTomography/Core.lean#L821-L881)
- [`WUP.PauliTomography.bell_comparison_charge_tail`](../WUP/PauliTomography/Core.lean#L504)

</details>

## Lemma E.2

**One round** · p. 38 · [Lean index](../Paper.lean#L116)

For $\nu=\sqrt H$, the recursive round misses at most $2^{-2\nu}m_0$ positions in expectation. The copy bound $11N\nu^3$ includes the final readings. The large-list branch supplies the restrictions on $n$, the precision and the initial number of positions.

**Lean statement** · [`WUP.PauliTomography.lem_retry_tree`](../WUP/PauliTomography/MainCore.lean#L6957)

## Proposition E.3

**One run** · p. 38 · [Lean index](../Paper.lean#L119)

The ideal protocol uses $O(\varepsilon^{-4}J\log(2+d))$ copies on every transcript. The probability that any original label fails is at most $4\cdot 2^{-8J}$.

For the printed rule, `SurvivingLabels` sums weights only over labels surviving the pilot. Rounding up gives at most $2M_0$ positions. An empty survivor set terminates immediately. The contraction estimate controls the chance of too few votes.

The separate finite controller behind Theorem 1 includes inactive labels in the denominator and advances their counters automatically. It assigns them no positions. The two allocations can differ, and each has its own proof of the required bounds.

**Lean statement** · [`WUP.PauliTomography.SurvivingLabels.prop_surviving_run`](../WUP/Paper/SurvivingLabels.lean#L295)

<details>
<summary>Supporting declarations (7)</summary>

- [`WUP.PauliTomography.SurvivingLabels.allocation`](../WUP/Paper/SurvivingLabels.lean#L53-L66)
- [`WUP.PauliTomography.SurvivingLabels.contraction`](../WUP/Paper/SurvivingLabels.lean#L84-L124)
- [`WUP.PauliTomography.SurvivingLabels.positions_eq`](../WUP/Paper/SurvivingLabels.lean#L44-L51)
- [`WUP.PauliTomography.prop_pauli_run`](../WUP/PauliTomography/MainCore.lean#L8722)
- [`WUP.PauliTomography.pauliPosCountInt_eq_pauliPositionCount`](../WUP/PauliTomography/StructuralMain1AndE4Core.lean#L1360-L1417)
- [`WUP.PauliTomography.UniformRetry.alloc`](../WUP/PauliTomography/UniformVote.lean#L32-L36)
- [`WUP.PauliTomography.UniformRetry.update`](../WUP/PauliTomography/UniformVote.lean#L26-L30)

</details>

## Proposition F.1

**Reading with shared probes** · p. 39 · [Lean index](../Paper.lean#L129)

The construction uses $4k$ reset probes for the logical tests. Averaging the random choices preserves the unread data channel. The normalized bias is bounded by $2u^2\sqrt{q_i}$, the field change by $u^2W$, and the sub-Gaussian variance proxy by four.

For feedback at doublings, the one-slot observer keeps the logical probes. Centering the tests changes the field only by a scalar. For several slots, the least admissible power of four and the $8k$-qubit cap give the alternative information bound in D.1.

**Lean statement** · [`WUP.WeakMeasurement.reading_with_shared_probes`](../WUP/Paper/SharedProbes.lean#L64-L84)

<details>
<summary>Supporting declarations (13)</summary>

- [`WUP.WeakMeasurement.SharedProbeEstimates`](../WUP/Paper/SharedProbes.lean#L36-L62)
- [`WUP.WeakMeasurement.shared_probe_schedule`](../WUP/Paper/SharedProbes.lean#L19-L34)
- [`WUP.WeakMeasurement.shared_probe_feedback_alternatives`](../WUP/Paper/SharedProbes.lean#L87-L126)
- [`WUP.WeakMeasurement.hashed_readout_and_field`](../WUP/WeakMeasurement/CountSketch.lean#L5036)
- [`WUP.WeakMeasurement.hashed_slot_prediction_and_subgaussian`](../WUP/WeakMeasurement/CountSketch.lean#L6710-L6810)
- [`WUP.WeakMeasurement.shared_probe_feedback_field`](../WUP/Paper/F1.lean#L20-L55)
- [`WUP.Foundations.QuantumTest.test_D_ge_R_sq`](../WUP/Foundations/Quantum.lean#L1549-L1592)
- [`WUP.WeakMeasurement.countsketch_intertwining`](../WUP/WeakMeasurement/CountSketch.lean#L1541-L1632)
- [`WUP.WeakMeasurement.sum_trajKraus_state`](../WUP/WeakMeasurement/CountSketch.lean#L3811-L3901)
- [`WUP.WeakMeasurement.hashedYOut_subgaussian_mixture`](../WUP/WeakMeasurement/CountSketch.lean#L6537)
- [`WUP.WeakMeasurement.shared_probe_one_slot_replay`](../WUP/Paper/F1.lean#L57-L67)
- [`WUP.WeakMeasurement.shared_probe_drift_moment`](../WUP/Paper/F1.lean#L69-L88)
- [`WUP.WeakMeasurement.hashed_dimension_holevo_bound`](../WUP/WeakMeasurement/CountSketch.lean#L7022-L7069)

</details>

## Lemma G.1

**Gate synthesis** · p. 42 · [Lean index](../Paper.lean#L145)

At fixed arity, $O(p)$ bits per entry suffice for operator error $2^{-p}$ up to a global phase. The Clifford+T word needs no additional qubits. The gate count and the deterministic computation on the supplied bits are polynomial in $p$.

Fixed controls are included before synthesis. The caller supplies the entry approximations. The work trace accounts for finite arithmetic and operand widths.

**Lean statement** · [`WUP.Foundations.SKTrace.gate_synthesis_traced`](../WUP/Foundations/SKTraceControlled.lean#L59-L98)

<details>
<summary>Supporting declarations (7)</summary>

- [`WUP.Foundations.SKTrace.MFit.of_unitary`](../WUP/Foundations/SKTraceInput.lean#L20-L30)
- [`WUP.Foundations.SKTrace.Executed`](../WUP/Foundations/SKTraceEvents.lean#L69-L76)
- [`WUP.Foundations.SKTrace.Op.program_spec`](../WUP/Foundations/SKTraceMachine.lean#L145-L213)
- [`WUP.Foundations.SKTrace.upgrade_budget`](../WUP/Foundations/SKTraceBudget.lean#L99-L130)
- [`WUP.Foundations.SKTrace.certify_of_approx`](../WUP/Foundations/SKTraceBudget.lean#L56-L62)
- [`WUP.Foundations.SKTrace.bitCap_uniform`](../WUP/Foundations/SKTraceBudget.lean#L77-L92)
- [`WUP.Foundations.finiteSynth_uniform_spec`](../WUP/Foundations/FiniteSolovayKitaev.lean#L3337)

</details>

## Lemma G.2

**Amplifying one run** · p. 42 · [Lean index](../Paper.lean#L155)

With $b=2k+1$ independent runs and list failure probability at most $p<1/4$ per run, the coordinatewise medians fail with probability at most $2^{2k}p^{k+1}$.

A strict majority of successful lists puts every median in its target interval. This costs no additional factor of $M$, and the individual laws may differ.

**Lean statement** · [`WUP.Foundations.lem_median_amp_coordwise`](../WUP/Foundations/ProbInfo.lean#L1158-L1209)

<details>
<summary>Supporting declarations (1)</summary>

- [`WUP.Foundations.lem_median_amp`](../WUP/Foundations/ProbInfo.lean#L961-L1029)

</details>

[Back to the paper index](Results.md)
