# Paper to Lean

[Project](../README.md) · [Proof guide](README.md) · [Lean index](../Paper.lean) · [Verification](verification.md)

This index follows *The One and the Many: Polynomial-Time Shadow Tomography* ([arXiv:2612.32995v1](https://arxiv.org/abs/2612.32995v1)). It covers 32 numbered results, Definition H.4, all four tables, and six further arguments. Each page number links to the corresponding page of the published PDF.

Select a result for its hypotheses, the connection to the paper and supporting declarations. The last column opens a principal declaration directly. Several results use more than one proof.

## Main results

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Theorem 1](main.md#theorem-1) | [3](https://arxiv.org/pdf/2612.32995v1#page=3) | Triply efficient shadow tomography for arbitrary Pauli lists | [`main_pauli`](../WUP/Paper/MainPauli.lean#L25-L61) |
| [Theorem 2](main.md#theorem-2) | [4](https://arxiv.org/pdf/2612.32995v1#page=4) | Polynomial-time shadow tomography | [`main_general`](../WUP/Paper/MainGeneral.lean#L64-L136) |

## Feedback and reuse

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Theorem A.1](feedback.md#theorem-a1) | [17](https://arxiv.org/pdf/2612.32995v1#page=17) | Two forms of feedback | [`thm_l2_engine_fresh`](../WUP/FeedbackInfo.lean#L1469-L1493) |
| [Lemma A.2](feedback.md#lemma-a2) | [18](https://arxiv.org/pdf/2612.32995v1#page=18) | Readout and replay | [`lem_conservation`](../WUP/WeakMeasurement/Core.lean#L3348-L3380) |
| [Lemma A.3](feedback.md#lemma-a3) | [19](https://arxiv.org/pdf/2612.32995v1#page=19) | Loss after a pulse | [`lem_update`](../WUP/WeakMeasurement/Core.lean#L3777) |
| [Lemma A.4](feedback.md#lemma-a4) | [20](https://arxiv.org/pdf/2612.32995v1#page=20) | Starting without a prediction | [`lem_start_pulse_measure`](../WUP/WeakMeasurement/AnalyticRefinements.lean#L515) |
| [Lemma A.5](feedback.md#lemma-a5) | [20](https://arxiv.org/pdf/2612.32995v1#page=20) | Occupation bound | [`lem_occupation_ae`](../WUP/FeedbackInfo/OccupationAE.lean#L142) |
| [Lemma B.1](feedback.md#lemma-b1) | [22](https://arxiv.org/pdf/2612.32995v1#page=22) | Uncertainty across registers | [`spread_floor_attained`](../WUP/FeedbackInfo/FullStatementChecks.lean#L105-L116) |
| [Proposition C.1](feedback.md#proposition-c1) | [24](https://arxiv.org/pdf/2612.32995v1#page=24) | How much reuse the loss argument needs | [`prop_reuse_pauli`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L53) |
| [Proposition C.2](feedback.md#proposition-c2) | [27](https://arxiv.org/pdf/2612.32995v1#page=27) | A run from an arbitrary first reading | [`prop_feedback_rates_general_measurable`](../WUP/FeedbackInfo/ScopeClosures.lean#L4053) |
| [Lemma D.1](feedback.md#lemma-d1) | [30](https://arxiv.org/pdf/2612.32995v1#page=30) | Feedback from saved observations | [`lem_feedback_noise_measurable`](../WUP/FeedbackInfo/ScopeClosuresNoise.lean#L3126) |
| [Lemma D.2](feedback.md#lemma-d2) | [31](https://arxiv.org/pdf/2612.32995v1#page=31) | What one replay can teach | [`lem_gain_quad_form`](../WUP/InfoGain.lean#L2707-L2786) |

## Pauli measurements

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Proposition E.1](pauli.md#proposition-e1) | [37](https://arxiv.org/pdf/2612.32995v1#page=37) | Progress in one attempt | [`prop_one_transition`](../WUP/PauliTomography/MainCore.lean#L3872) |
| [Lemma E.2](pauli.md#lemma-e2) | [38](https://arxiv.org/pdf/2612.32995v1#page=38) | One round | [`lem_retry_tree`](../WUP/PauliTomography/MainCore.lean#L6957) |
| [Proposition E.3](pauli.md#proposition-e3) | [38](https://arxiv.org/pdf/2612.32995v1#page=38) | One run | [`prop_surviving_run`](../WUP/Paper/SurvivingLabels.lean#L295) |
| [Proposition F.1](pauli.md#proposition-f1) | [39](https://arxiv.org/pdf/2612.32995v1#page=39) | Reading with shared probes | [`reading_with_shared_probes`](../WUP/Paper/SharedProbes.lean#L64-L84) |
| [Lemma G.1](pauli.md#lemma-g1) | [42](https://arxiv.org/pdf/2612.32995v1#page=42) | Gate synthesis | [`gate_synthesis_traced`](../WUP/Foundations/SKTraceControlled.lean#L59-L98) |
| [Lemma G.2](pauli.md#lemma-g2) | [42](https://arxiv.org/pdf/2612.32995v1#page=42) | Amplifying one run | [`lem_median_amp_coordwise`](../WUP/Foundations/ProbInfo.lean#L1158-L1209) |

## General observables

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Lemma H.1](general.md#lemma-h1) | [43](https://arxiv.org/pdf/2612.32995v1#page=43) | Empirical tests | [`lem_h1_selector_cost`](../WUP/Paper/H1.lean#L3474-L3527) |
| [Lemma H.2](general.md#lemma-h2) | [44](https://arxiv.org/pdf/2612.32995v1#page=44) | An alarm after a prediction | [`lem_interval_stage`](../WUP/BlockEncoding.lean#L8228-L8260) |
| [Proposition H.3](general.md#proposition-h3) | [45](https://arxiv.org/pdf/2612.32995v1#page=45) | One run | [`thm_traced_source_generatedFresh_H3`](../WUP/Paper/H3.lean#L464-L540) |
| [Definition H.4](general.md#definition-h4) | [45](https://arxiv.org/pdf/2612.32995v1#page=45) | Block encoding | [`IsBlockEncoding`](../WUP/Foundations/Quantum.lean#L1283-L1288) |
| [Lemma H.5](general.md#lemma-h5) | [45](https://arxiv.org/pdf/2612.32995v1#page=45) | Circuit complexity of one run | [`thm_traced_source_generatedFresh_H5`](../WUP/GeneralTomography/StructuralSynthesisTracedFresh.lean#L32-L108) |
| [Lemma H.6](general.md#lemma-h6) | [45](https://arxiv.org/pdf/2612.32995v1#page=45) | Products | [`lem_reusable_product`](../WUP/BlockEncoding.lean#L712-L747) |
| [Lemma H.7](general.md#lemma-h7) | [46](https://arxiv.org/pdf/2612.32995v1#page=46) | Clean simulation | [`lem_clean_sim`](../WUP/BlockEncoding.lean#L1996) |
| [Theorem H.8](general.md#theorem-h8) | [47](https://arxiv.org/pdf/2612.32995v1#page=47) | Space for general observables | [`thm_traced_source_space_main`](../WUP/GeneralTomography/StructuralSpaceTracedMain.lean#L11-L23) |

## Lower bounds and applications

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Lemma I.1](bounds.md#lemma-i1) | [48](https://arxiv.org/pdf/2612.32995v1#page=48) | From one batch to an adaptive transcript | [`adaptive_batch_kl_reduction_mathlib`](../WUP/Paper/I1Mathlib.lean#L83-L113) |
| [Proposition I.2](bounds.md#proposition-i2) | [49](https://arxiv.org/pdf/2612.32995v1#page=49) | Pauli signs with known magnitudes | [`prop_sign_kl_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L3502-L3537) |
| [Corollary I.3](bounds.md#corollary-i3) | [50](https://arxiv.org/pdf/2612.32995v1#page=50) | Optimal copy count with pairs | [`cor_pair_benchmark_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L3539-L3619) |
| [Lemma I.4](bounds.md#lemma-i4) | [52](https://arxiv.org/pdf/2612.32995v1#page=52) | Fresh symmetric batches | [`lem_sym_transfer_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L4986) |
| [Proposition I.5](bounds.md#proposition-i5) | [53](https://arxiv.org/pdf/2612.32995v1#page=53) | General observables | [`prop_weyl_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L6074) |
| [Lemma K.1](bounds.md#lemma-k1) | [60](https://arxiv.org/pdf/2612.32995v1#page=60) | A heavy commuting group | [`lem_triple_padded`](../WUP/Paper/K1Padding.lean#L280-L331) |
| [Proposition K.2](bounds.md#proposition-k2) | [64](https://arxiv.org/pdf/2612.32995v1#page=64) | How many copies must interact? | [`prop_pool_batches_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L6802) |

## Tables

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Table 1](tables.md#table-1) | [3](https://arxiv.org/pdf/2612.32995v1#page=3) | Pauli lists | [`main_pauli_full_list`](../WUP/Paper/MainPauli.lean#L83-L126) |
| [Table 2](tables.md#table-2) | [4](https://arxiv.org/pdf/2612.32995v1#page=4) | General observables | [`thm_traced_source_generatedFresh_H3`](../WUP/Paper/H3.lean#L464-L540) |
| [Table 3](tables.md#table-3) | [15](https://arxiv.org/pdf/2612.32995v1#page=15) | Full fermionic pool at fixed accuracy ratio | [`table3_uniform_work_traced`](../WUP/FermionicPool/Table3RetainedTraced.lean#L86-L106) |
| [Table 4](tables.md#table-4) | [59](https://arxiv.org/pdf/2612.32995v1#page=59) | Full fermionic pool with variable accuracy and confidence | [`table3_uniform_work_traced`](../WUP/FermionicPool/Table3RetainedTraced.lean#L86-L106) |

## Further arguments

| Paper | Page | Topic | Lean |
| --- | ---: | --- | --- |
| [Probe compression](arguments.md#probe-compression) | [45](https://arxiv.org/pdf/2612.32995v1#page=45) | Compressing the alarm workspace | [`multiPulse_adjacentLayer_compression_err_le`](../WUP/GeneralTomography/SharpRetainedH3.lean#L1278) |
| [Noisy averages](arguments.md#noisy-averages) | [42](https://arxiv.org/pdf/2612.32995v1#page=42) | A finite circuit for the continuous pointer | [`localQuery_success`](../WUP/Paper/PointerGates.lean#L399-L418) |
| [Trial gradients](arguments.md#trial-gradients) | [55](https://arxiv.org/pdf/2612.32995v1#page=55) | Circuit gradients from trial copies | [`abbas_commutator_identity`](../WUP/ADAPTGradients/Identities.lean#L538-L594) |
| [Qubit pools](arguments.md#qubit-pools) | [57](https://arxiv.org/pdf/2612.32995v1#page=57) | The cost of resolving complete groups | [`qubit_pool_local_shadows_ub`](../WUP/FermionicPool/Upper.lean#L440) |
| [Pool algorithms](arguments.md#pool-algorithms) | [59](https://arxiv.org/pdf/2612.32995v1#page=59) | Estimation and gate selection | [`generatedShot_transcript`](../WUP/FermionicPool/Table3GroupTrace.lean#L9-L39) |
| [Coherent access](arguments.md#coherent-access) | [68](https://arxiv.org/pdf/2612.32995v1#page=68) | Gradients with coherent access to the trial state | [`grad_residual_norm_identity`](../WUP/ADAPTGradients/ResidualAmp.lean#L406) |
