# Feedback and reuse

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

Appendices A–D develop the loss identities, the register inequality and the information bounds used to control feedback.

[Theorem A.1](#theorem-a1) · [Lemma A.2](#lemma-a2) · [Lemma A.3](#lemma-a3) · [Lemma A.4](#lemma-a4) · [Lemma A.5](#lemma-a5) · [Lemma B.1](#lemma-b1) · [Proposition C.1](#proposition-c1) · [Proposition C.2](#proposition-c2) · [Lemma D.1](#lemma-d1) · [Lemma D.2](#lemma-d2)

## Theorem A.1

**Two forms of feedback** · p. 17 · [Lean index](../Paper.lean#L49)

The fresh protocol uses $O((\gamma\eta)^{-2}\log^3 X)$ sequential copies. Its squared replay drift is bounded in expectation by $\eta[V_\omega-v+\gamma(V_\omega+M/X)]$. The probability of a readout error exceeding $\sqrt\eta/32$ about replay is at most $1/X$ per coordinate.

For retention, use `thm_keep` with $T$ equal to `keepSteps X` and $B=\lceil 1+65536T/\gamma\rceil$. The batch has $Bh$ copies. Taking $\gamma=1$ and $h=\lceil 20T/\eta\rceil$ gives risk at most $\eta V+1/X$. The nonnegative case uses the unshifted tests and strength $\min(256/\eta,128MX)$. These are ideal experiments.

**Lean statement** · [`WUP.FeedbackInfo.thm_l2_engine_fresh`](../WUP/FeedbackInfo.lean#L1469-L1493)

<details>
<summary>Supporting declarations (3)</summary>

- [`WUP.WeakMeasurement.thm_keep`](../WUP/WeakMeasurement/RetainedBatch.lean#L3217)
- [`WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe`](../WUP/FeedbackInfo.lean#L1495-L1516)
- [`WUP.Foundations.minVariance_le_totalVar`](../WUP/Foundations/Quantum.lean#L1790-L1795)

</details>

## Lemma A.2

**Readout and replay** · p. 18 · [Lean index](../Paper.lean#L55)

The normalized mean differs from replay by at most $u^2\langle R_i^2\rangle_\sigma/2$. The field change is at most $u^2\sum_i\operatorname{Var}_\sigma(R_i)$. The conditional prediction bound centers the sign at $\sin(2uc_i)$ and averages over the other signs with their own marginal law.

The unread channel averages the branch unitaries over the fair signs. The supporting stop inequalities include integrable nonincreasing densities on $(0,1]$.

**Lean statement** · [`WUP.WeakMeasurement.lem_conservation`](../WUP/WeakMeasurement/Core.lean#L3348-L3380)

<details>
<summary>Supporting declarations (5)</summary>

- [`WUP.WeakMeasurement.cov_identity_amplitude`](../WUP/WeakMeasurement/Core.lean#L587-L603)
- [`WUP.WeakMeasurement.cov_identity_conserve`](../WUP/WeakMeasurement/Core.lean#L605-L680)
- [`WUP.FeedbackInfo.nonincreasing_stop_work_open_left`](../WUP/FeedbackInfo/EndpointStop.lean#L7-L75)
- [`WUP.FeedbackInfo.lem_conservation_any_nonincreasing_density`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L1716)
- [`WUP.WeakMeasurement.lem_conservation_power_law`](../WUP/WeakMeasurement/AnalyticRefinements.lean#L1991-L2008)

</details>

## Lemma A.3

**Loss after a pulse** · p. 19 · [Lean index](../Paper.lean#L63)

The loss identity includes the endpoint penalty, the running penalty and the correlation with the change during the pulse. Lean proves versions for operators and scalar predictions. The stopping time is $U^{1/\lambda}$ for uniform $U$. The identity holds for all positive $\lambda$, including the range $0<\lambda\le 1$ used for the loss bound.

**Lean statement** · [`WUP.WeakMeasurement.lem_update`](../WUP/WeakMeasurement/Core.lean#L3777)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.WeakMeasurement.lem_update_operator`](../WUP/WeakMeasurement/Core.lean#L3949-L3970)
- [`WUP.WeakMeasurement.lem_update_scalar`](../WUP/WeakMeasurement/Core.lean#L3972-L4039)

</details>

## Lemma A.4

**Starting without a prediction** · p. 20 · [Lean index](../Paper.lean#L68)

For $0\le t\le 1$ and a symmetric random Hermitian $G$, the averaged Heisenberg displacement under $\kappa G+\kappa^2F$ has norm at most $2\kappa^2(\|\mathbb E G^2\|+\|F\|)\|A\|$.

Symmetry means equality in law of $G$ and $-G$. The expectation is taken before the norm. The measure formulation allows continuous distributions with finite second moment.

**Lean statement** · [`WUP.WeakMeasurement.lem_start_pulse_measure`](../WUP/WeakMeasurement/AnalyticRefinements.lean#L515)

<details>
<summary>Supporting declarations (1)</summary>

- [`WUP.WeakMeasurement.lem_start_pulse`](../WUP/WeakMeasurement/Core.lean#L4281)

</details>

## Lemma A.5

**Occupation bound** · p. 20 · [Lean index](../Paper.lean#L72)

For nearest-level evolution starting in level zero, the norm in levels at least $m$ is bounded by $(at)^m/\sqrt{m!}$ when the upward block into level $m$ has norm at most $a\sqrt m$.

The time-dependent version takes an absolutely continuous solution. The differential equation and block bounds need only hold almost everywhere. The piecewise-constant result applies directly to pulse sequences.

**Lean statement** · [`WUP.FeedbackInfo.lem_occupation_ae`](../WUP/FeedbackInfo/OccupationAE.lean#L142)

<details>
<summary>Supporting declarations (3)</summary>

- [`WUP.FeedbackInfo.lem_occupation_time_dependent`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L879)
- [`WUP.WeakMeasurement.lem_occupation_piecewise`](../WUP/WeakMeasurement/AnalyticRefinements.lean#L842)
- [`WUP.WeakMeasurement.lem_occupation`](../WUP/WeakMeasurement/Core.lean#L4789-L4846)

</details>

## Lemma B.1

**Uncertainty across registers** · p. 22 · [Lean index](../Paper.lean#L78)

Let $v$ be the least single-register total variance. For $B\ge 2$ the spread operator satisfies $J\succeq(1-2/B)vI$ and its smallest eigenvalue is at most $(1-1/B)v$.

The proof supplies a minimizing state. The definition of $J$ uses the differences between averages of squares and squares of averages on separate registers.

**Lean statement** · [`WUP.FeedbackInfo.spread_floor_attained`](../WUP/FeedbackInfo/FullStatementChecks.lean#L105-L116)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.WeakMeasurement.lem_spread_floor`](../WUP/WeakMeasurement/RetainedBatchCore.lean#L1219)
- [`WUP.FeedbackInfo.minRegVar_attained`](../WUP/FeedbackInfo/FullStatementChecks.lean#L10-L42)

</details>

## Proposition C.1

**How much reuse the loss argument needs** · p. 24 · [Lean index](../Paper.lean#L83)

For a causal scalar predictor that uses each previous mean in at most $d$ later predictions, the construction gives Pauli tests with variance excess one. Loss-preserving moves force squared drift at least $1/(d+1)$ for every convex average.

The reuse count is the number of nonzero later entries in each column of the expanded predictor. The obstruction concerns the information provided by the loss argument.

**Lean statement** · [`WUP.FeedbackInfo.prop_reuse_pauli`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L53)

## Proposition C.2

**A run from an arbitrary first reading** · p. 27 · [Lean index](../Paper.lean#L86)

The one-run estimates bound both expected squared drifts by $O((g/r)(V_\omega-v+\gamma W)+\|\beta_0\|^2)$. The final tail about the conditional average is at most $2\exp(-\Omega(Bsu_\star^2\theta^2))$ per coordinate.

With absolute bias constant $C_\beta$, use $u_\star^2\le\gamma/(8192(1+C_\beta)r)$ and $B\ge\Lambda s$. The threshold for $\Lambda$ depends on the fixed noise, moment and information bounds. The measurable formulation allows general public magnitudes with the required coupling and conditional independence.

**Lean statement** · [`WUP.FeedbackInfo.prop_feedback_rates_general_measurable`](../WUP/FeedbackInfo/ScopeClosures.lean#L4053)

<details>
<summary>Supporting declarations (5)</summary>

- [`WUP.FeedbackInfo.prop_feedback_rates`](../WUP/FeedbackInfo/Rates.lean#L507)
- [`WUP.FeedbackInfo.feedbackGeneralLambda`](../WUP/FeedbackInfo/Coupling.lean#L3511-L3516)
- [`WUP.FeedbackInfo.prop_feedback_rates_mixed_floor`](../WUP/FeedbackInfo/StatRefinements.lean#L3260)
- [`WUP.FeedbackInfo.FeedbackProtocol.measCoupledYPast`](../WUP/FeedbackInfo/ScopeClosures.lean#L487-L493)
- [`WUP.FeedbackInfo.prop_feedback_rates_general_averaged_canonical`](../WUP/FeedbackInfo/RatesGeneralAveraged.lean#L3267)

</details>

## Lemma D.1

**Feedback from saved observations** · p. 30 · [Lean index](../Paper.lean#L94)

Under the schedule and moment hypotheses, the correlation with signed noise has magnitude $O(\gamma\sqrt{(A+\gamma^2D)D/\Lambda})$.

The public record can have a general probability law. The proof uses independent fair signs and causal replays. At each step it accepts either a uniform stop with field coefficient $32\xi^2/\gamma$ up to a scalar, or the averaged information bound.

**Lean statement** · [`WUP.FeedbackInfo.lem_feedback_noise_measurable`](../WUP/FeedbackInfo/ScopeClosuresNoise.lean#L3126)

<details>
<summary>Supporting declarations (2)</summary>

- [`WUP.FeedbackInfo.feedback_martingale_remainder_measurable`](../WUP/FeedbackInfo/ScopeClosuresNoise.lean#L3781)
- [`WUP.FeedbackInfo.prop_feedback_rates_general_measurable`](../WUP/FeedbackInfo/ScopeClosures.lean#L4053)

</details>

## Lemma D.2

**What one replay can teach** · p. 31 · [Lean index](../Paper.lean#L99)

Risk and gain are positive semidefinite quadratic forms. The gain on signs is twice the expected drop in Hamming error. Separate bounds control it by Holevo information and by the change under a uniform field stop.

The proof also bounds the correlation with independent fair signs and gives the update inequality for a conditional test. The target for the field estimate is fixed before the random stop.

**Lean statement** · [`WUP.InfoGain.lem_gain_quad_form`](../WUP/InfoGain.lean#L2707-L2786)

<details>
<summary>Supporting declarations (5)</summary>

- [`WUP.FeedbackInfo.replayGain_eq_twice_hamming_drop_public`](../WUP/FeedbackInfo/FullStatementChecks.lean#L91-L103)
- [`WUP.FeedbackInfo.lem_gain_information_rademacher_measurable`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L2042-L2088)
- [`WUP.FeedbackInfo.lem_gain_holevo_bound_measurable`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L2090-L2107)
- [`WUP.FeedbackInfo.lem_gain_entropy_prediction_measurable`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L2109-L2190)
- [`WUP.FeedbackInfo.lem_gain_target_update_public_measurable`](../WUP/FeedbackInfo/ScopeClosuresCore.lean#L2700-L2730)

</details>

[Back to the paper index](Results.md)
