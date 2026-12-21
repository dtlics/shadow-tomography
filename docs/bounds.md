# Lower bounds and applications

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

Appendix I studies adaptive protocols with classical memory between batches. Appendix K specializes the lower bounds to gate selection and estimation for the full excitation pool.

[Lemma I.1](#lemma-i1) · [Proposition I.2](#proposition-i2) · [Corollary I.3](#corollary-i3) · [Lemma I.4](#lemma-i4) · [Proposition I.5](#proposition-i5) · [Lemma K.1](#lemma-k1) · [Proposition K.2](#proposition-k2)

## Lemma I.1

**From one batch to an adaptive transcript** · p. 48 · [Lean index](../Paper.lean#L231)

Suppose every measurement on $2B$ copies has average relative entropy at most $h$, measured **from the reference to the alternative**. The average for the full stopped transcript is at most $Nh/B$. Only the reference needs a finite expected copy budget $N$.

The general statement uses `InformationTheory.klDiv` from Mathlib for both the single-batch premise and the stopped transcript. The proof identifies the variational formula with this definition, including infinite divergence, and integrates the pointwise divergence over the alternatives. It requires measurable outcome probabilities for finite measurements, almost sure termination at the reference, and almost sure termination for almost every alternative. The single-batch premise needs only finite-outcome measurements.

For finite priors, `extendedDiscreteKL` assigns infinity on a support failure. Padding derives absolute continuity for the shorter measurements. Zero-weight labels incur no charge.

**Lean statement** · [`WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_mathlib`](../WUP/Paper/I1Mathlib.lean#L83-L113)

<details>
<summary>Supporting declarations (23)</summary>

- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.stoppedLaw`](../WUP/Paper/I1Mathlib.lean#L34-L37)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.outputKL_eq_klDiv`](../WUP/Paper/I1Mathlib.lean#L60-L73)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.extendedDiscreteKL_eq_klDiv`](../WUP/Paper/I1Discrete.lean#L45-L69)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.klDiv_eq_iSup_entropyTest`](../WUP/Paper/I1Variational.lean#L60-L93)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_measure`](../WUP/Paper/I1Measure.lean#L254-L283)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.outputKL`](../WUP/Paper/I1Measure.lean#L36-L38)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.EntropyTest`](../WUP/Paper/I1Measure.lean#L20-L25)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.tree_average_kl`](../WUP/Paper/I1Tree.lean#L198-L248)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.stopped_truncation`](../WUP/Paper/I1Stop.lean#L36-L49)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.finite_tree_tendsto`](../WUP/Paper/I1Approx.lean#L101-L115)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.finite_event_span`](../WUP/Paper/I1Span.lean#L10-L37)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.countable_subfamily_sup`](../WUP/Paper/I1Dense.lean#L23-L50)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.lintegral_iSup_bound`](../WUP/Paper/I1Sup.lean#L9-L45)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_finite`](../WUP/Paper/I1Finite.lean#L76-L121)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.averageDiscreteKL`](../WUP/Paper/I1Finite.lean#L16-L19)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.extendedDiscreteKL`](../WUP/Paper/I1Finite.lean#L12-L14)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.support_of_averageDiscreteKL_le`](../WUP/Paper/I1Finite.lean#L21-L31)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.support_of_padded_support`](../WUP/Paper/I1Finite.lean#L48-L74)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_reference`](../WUP/Paper/I1.lean#L225-L232)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.measurable_to_finite_transfer_if_finite`](../WUP/Paper/I1.lean#L16-L96)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.jointOutputKL`](../WUP/LowerBounds/MeasurableTranscriptKL.lean#L47-L55)
- [`WUP.LowerBounds.MeasurableAdaptiveProtocol.withStoppedTranscript_props`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L126-L142)
- [`WUP.LowerBounds.adaptive_batch_kl_reduction`](../WUP/LowerBounds/Core.lean#L513-L588)

</details>

## Proposition I.2

**Pauli signs with known magnitudes** · p. 49 · [Lean index](../Paper.lean#L257)

For $M\ge2$, $0<\varepsilon\le 1/4$ and $0<\delta<1/2$, a list on at most $M$ qubits requires expected copies of order at least

$$
\varepsilon^{-2}\log(M/\delta)\max\{1,\min(M,\varepsilon^{-2})/B\}.
$$

All Pauli magnitudes are identical across the sign family, including those outside the requested list. The list and family are chosen before the batch cap and the protocol.

**Lean statement** · [`WUP.LowerBounds.prop_sign_kl_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L3502-L3537)

## Corollary I.3

**Optimal copy count with pairs** · p. 50 · [Lean index](../Paper.lean#L260)

In the range of I.2 the minimax expected copy count is $\Theta(\varepsilon^{-2}\min(M,\varepsilon^{-2})\log(M/\delta))$ for adaptive pairs given the list and adaptive single-copy measurements given all magnitudes.

The lower bound uses $B=2$ or $B=1$ in the same family. The upper bounds work for every list. The single-copy algorithm may depend on the supplied magnitudes. This is a sample benchmark with unrestricted computation.

**Lean statement** · [`WUP.LowerBounds.cor_pair_benchmark_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L3539-L3619)

<details>
<summary>Supporting declarations (1)</summary>

- [`WUP.LowerBounds.prop_sign_kl_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L3502-L3537)

</details>

## Lemma I.4

**Fresh symmetric batches** · p. 52 · [Lean index](../Paper.lean#L264)

One draw of eigenbasis signs fixes a pure state for the entire run. The mean of any Hermitian contraction is preserved and its variance is at most $2h$ for $h=\|\rho\|$.

For a protocol with a pathwise cap of $m$ copies, the averaged stopped transcript differs from the fresh symmetric supply by at most $3m^2h/2$ in total variation when $m^2h\le 2$. The stopping time and earlier observations are included.

**Lean statement** · [`WUP.LowerBounds.lem_sym_transfer_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L4986)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.LowerBounds.lem_sym_transfer_stopped_transcript_measurable_linear`](../WUP/LowerBounds/FullStatementChecks.lean#L197-L213)
- [`WUP.LowerBounds.lem_sym_transfer_real_stopped_transcript_measurable_linear`](../WUP/LowerBounds/FullStatementChecks.lean#L215-L231)

</details>

## Proposition I.5

**General observables** · p. 53 · [Lean index](../Paper.lean#L269)

Set $R=M\varepsilon^2/\ln M$. For $R\ge e^{100}$ and $0<\varepsilon\le 1/4$, some list of $M$ real symmetric involutions requires $\Omega(\varepsilon^{-2}R^{2/5}\ln(1/\delta))$ expected copies at batch cap $\lfloor\ln R/(360\varepsilon^2)\rfloor$.

The construction uses at most $10\ln M$ data qubits. The theorem includes the real pure-state promise at $1/M\le\delta\le 1/3$. The second declaration gives the asymptotic obstruction for polylogarithmic sample overhead.

**Lean statement** · [`WUP.LowerBounds.prop_weyl_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L6074)

<details>
<summary>Supporting declarations (1)</summary>

- [`WUP.LowerBounds.prop_weyl_polylog_batch_lb_measurable`](../WUP/LowerBounds/FullStatementChecks.lean#L16)

</details>

## Lemma K.1

**A heavy commuting group** · p. 60 · [Lean index](../Paper.lean#L273)

Delete the shared Majorana index and pad each remaining singleton with the same two formal vertices. For any nonnegative weights, the weighted sums of squared expectations and of squared assigned components are each at most $6W$.

Here $W$ is the greatest matching weight obtained by scanning each vertex link in decreasing weight order. The extra vertices preserve the intersection rule. They are combinatorial labels, so the operators still act on the original $n$ qubits.

**Lean statement** · [`WUP.FermionicPool.lem_triple_padded`](../WUP/Paper/K1Padding.lean#L280-L331)

<details>
<summary>Supporting declarations (6)</summary>

- [`WUP.FermionicPool.lem_triple_mixed`](../WUP/Paper/K1.lean#L295)
- [`WUP.FermionicPool.mixed_cubic_square_identity`](../WUP/Paper/K1.lean#L24)
- [`WUP.FermionicPool.mixed_link_bound`](../WUP/Paper/K1.lean#L185)
- [`WUP.FermionicPool.lem_triple`](../WUP/FermionicPool/UpperCore.lean#L2686)
- [`WUP.FermionicPool.maxGreedyMatchingWeight`](../WUP/FermionicPool/UpperCore.lean#L2491-L2495)
- [`WUP.FermionicPool.FermionicObjective.componentZ`](../WUP/FermionicPool/UpperCore.lean#L1536-L1543)

</details>

## Proposition K.2

**How many copies must interact?** · p. 64 · [Lean index](../Paper.lean#L282)

For $H=\lambda_H Z_0$, even magnitude estimation and selection with a gap of at least $4\varepsilon$ need $\Omega(L^2\log(n/\delta)+N_2/B)$ expected copies. The two values of $N_2$ are the corresponding pair rates in Table 4. Separate bounds cover single copies.

The constants are uniform for sufficiently large even $n$ once the polynomial growth exponent is fixed. The strengthened input promise permits real half-filled states with uniform basis probabilities and short preparation circuits. The protocol receives copies of the state.

**Lean statement** · [`WUP.LowerBounds.prop_pool_batches_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L6802)

<details>
<summary>Supporting declarations (4)</summary>

- [`WUP.LowerBounds.prop_pool_batches_short_elem_measurable`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L831)
- [`WUP.LowerBounds.IsPoolGapSelectProtocolMeasurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L6745-L6757)
- [`WUP.FermionicPool.HasPoolGap`](../WUP/FermionicPool/LowerBatches.lean#L857-L862)
- [`WUP.FermionicPool.poolGateEquiv_grad`](../WUP/FermionicPool/FullStatementChecks.lean#L127-L145)

</details>

[Back to the paper index](Results.md)
