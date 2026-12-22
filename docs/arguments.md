# Further arguments

[All results](Results.md) · [Lean index](../Paper.lean) · [Proof guide](README.md)

These six entries collect supporting arguments in [arXiv:2612.32995v1](https://arxiv.org/abs/2612.32995v1) that have no separate theorem number.

[Probe compression](#probe-compression) · [Noisy averages](#noisy-averages) · [Trial gradients](#trial-gradients) · [Qubit pools](#qubit-pools) · [Pool algorithms](#pool-algorithms) · [Coherent access](#coherent-access)

## Probe compression

**Compressing the alarm workspace** · p. 45 · [Lean index](../Paper.lean#L341)

Appendix B describes a compressed register for the retained simulation. Appendix H uses it for the alarm tests. At constant strength the construction uses two layers with $O(M+\log X)$ bits each and $\widetilde O(M)$ indexed calls per stage.

The proof bounds the vector error of the projected evolution, identifies the reduced state of the two registers and gives the run-length encoding. The finite retained construction uses these estimates in the one-run resource bound.

**Lean statement** · [`WUP.GeneralTomography.multiPulse_adjacentLayer_compression_err_le`](../WUP/GeneralTomography/SharpRetainedH3.lean#L1278)

<details>
<summary>Supporting declarations (3)</summary>

- [`WUP.GeneralTomography.run_length_counter_compression`](../WUP/GeneralTomography/GatesCore.lean#L3408)
- [`WUP.GeneralTomography.twoBankRunState_eq_projected_partialTrace`](../WUP/GeneralTomography/SharpRetainedH3Core.lean#L4621)
- [`WUP.GeneralTomography.thm_structural_retained_H3_single_run`](../WUP/GeneralTomography/StructuralRetainedH3.lean#L62-L72)

</details>

## Noisy averages

**A finite circuit for the continuous pointer** · p. 42 · [Lean index](../Paper.lean#L347)

The fixed-list comparison in Appendix G starts with the continuous measurement from Chen et al. The finite circuit has to reproduce the disturbance of the retained state as well as its visible outputs.

1. A Hadamard test gives accepting probability $(1+\mu_i)/2$. The count is computed coherently across the enlarged copies.
2. On each grid cell, two orthonormal functions represent every translated pointer. Their inner products give the integrated instrument, including the conditional state needed for the next query.
3. The coefficient algorithm supplies the finite synthesis input. The full word includes the test layers, preparation, uncomputation and readout. The tests use a common padded workspace.
4. For $m$ adaptive queries the precision `queryBits m N S` makes the total variation error of the whole record less than $1/30$.

The **external premise** is a continuous law with the indicated bin masses and success probability at least $9/10$. The rounded and compiled law succeeds with probability at least $13/15$, hence above $2/3$. The proof supplies the finite implementation used for the comparison. The statistical bound of Chen et al. remains an input.

**Lean statement** · [`WUP.NoisyAverages.localQuery_success`](../WUP/Paper/PointerGates.lean#L399-L418)

<details>
<summary>Supporting declarations (21)</summary>

- [`WUP.NoisyAverages.localQuery_event`](../WUP/Paper/PointerGates.lean#L374-L397)
- [`WUP.NoisyAverages.localQuery_length`](../WUP/Paper/PointerGates.lean#L364-L372)
- [`WUP.NoisyAverages.queryWord_read`](../WUP/Paper/PointerGates.lean#L95-L105)
- [`WUP.NoisyAverages.batchWord_eval`](../WUP/Paper/PointerGates.lean#L141-L152)
- [`WUP.NoisyAverages.batchWord_error`](../WUP/Paper/PointerGates.lean#L334-L350)
- [`WUP.NoisyAverages.compiled_from_bin_mass`](../WUP/Paper/PointerAdaptive.lean#L377-L396)
- [`WUP.NoisyAverages.exists_pointerRate`](../WUP/Paper/PointerRate.lean#L36-L88)
- [`WUP.NoisyAverages.pointerTest_mean`](../WUP/Paper/PointerTest.lean#L163-L171)
- [`WUP.NoisyAverages.compiledPointerTest_spec`](../WUP/Paper/PointerTest.lean#L177-L201)
- [`WUP.NoisyAverages.pointer_expansion`](../WUP/Paper/PointerBins.lean#L232-L241)
- [`WUP.NoisyAverages.wavefunction_inner`](../WUP/Paper/PointerBins.lean#L269-L285)
- [`WUP.NoisyAverages.wave_adaptive_eq`](../WUP/Paper/PointerInstrument.lean#L188-L196)
- [`WUP.NoisyAverages.continuousRecord_eq`](../WUP/Paper/PointerInstrument.lean#L227-L247)
- [`WUP.NoisyAverages.coeff_norm`](../WUP/Paper/PointerNorm.lean#L115-L120)
- [`WUP.NoisyAverages.coefficient_total_bound`](../WUP/Paper/PointerNumeric.lean#L451-L465)
- [`WUP.NoisyAverages.pointer_entries`](../WUP/Paper/PointerEntries.lean#L290-L311)
- [`WUP.NoisyAverages.attach_kraus`](../WUP/Paper/PointerCount.lean#L406-L422)
- [`WUP.NoisyAverages.pointer_compile`](../WUP/Paper/PointerCompile.lean#L79-L98)
- [`WUP.NoisyAverages.readK_complete`](../WUP/Paper/PointerReadout.lean#L76-L82)
- [`WUP.NoisyAverages.pointer_event_tv`](../WUP/Paper/PointerAdaptive.lean#L338-L347)
- [`WUP.NoisyAverages.recordBits_error`](../WUP/Paper/PointerAdaptive.lean#L313-L321)

</details>

## Trial gradients

**Circuit gradients from trial copies** · p. 55 · [Lean index](../Paper.lean#L371)

Appendix J gives observables for circuit derivatives and a reversed-shift construction for mixed trial copies. Independent shifts prepare each copy. For Pauli directions, the pair protocol uses at most $2n$ live qubits.

With a shared suffix of cost $\Xi$, the retained sweep costs $\widetilde O(m\Xi\beta L+mn(\beta L)^2)$ gates per run plus shifting and state preparation. The proof uses efficiently specified coefficients and clean known layers. Amplification yields $O((\beta L)^2\log^4 m\log(m/\delta))$ copies. For individual excitations set $\beta=2$ and $m\le8p$.

**Lean statement** · [`WUP.ADAPTGradients.abbas_commutator_identity`](../WUP/ADAPTGradients/Identities.lean#L538-L594)

<details>
<summary>Supporting declarations (16)</summary>

- [`WUP.ADAPTGradients.direct_block_encoding_commutator`](../WUP/ADAPTGradients/Identities.lean#L665)
- [`WUP.ADAPTGradients.grad_swap_identity`](../WUP/ADAPTGradients/Identities.lean#L495-L536)
- [`WUP.ADAPTGradients.thm_trial_copy_grad_general_retained`](../WUP/ADAPTGradients/GradientsAndPaths.lean#L3834)
- [`WUP.ADAPTGradients.structuralSweepFinite`](../WUP/ADAPTGradients/StructuralSweepFinite.lean#L13-L95)
- [`WUP.ADAPTGradients.SweepFinite.protocol_success`](../WUP/ADAPTGradients/StructuralSweepFiniteRun.lean#L75-L115)
- [`WUP.ADAPTGradients.SweepFinite.protocol_resources`](../WUP/ADAPTGradients/StructuralSweepFiniteRun.lean#L49-L73)
- [`WUP.ADAPTGradients.structuralSweepPhase`](../WUP/ADAPTGradients/StructuralSweepPhase.lean#L62-L88)
- [`WUP.ADAPTGradients.structuralSweepPhaseRun`](../WUP/ADAPTGradients/StructuralSweepPhase.lean#L30-L60)
- [`WUP.ADAPTGradients.direct_reverse_shift_identity`](../WUP/ADAPTGradients/Identities.lean#L963-L1045)
- [`WUP.ADAPTGradients.grad_tied_rule`](../WUP/ADAPTGradients/Identities.lean#L1047)
- [`WUP.ADAPTGradients.structuralTrial`](../WUP/ADAPTGradients/StructuralTrial.lean#L51-L150)
- [`WUP.ADAPTGradients.thm_TRIAL_structural_end_to_end`](../WUP/ADAPTGradients/PaperClaimsClosure.lean#L945-L973)
- [`WUP.ADAPTGradients.thm_trial_copy_grad_all_gaps`](../WUP/ADAPTGradients/GradientsAndPaths.lean#L4024)
- [`WUP.ADAPTGradients.structuralSweep`](../WUP/ADAPTGradients/StructuralSweep.lean#L15-L65)
- [`WUP.ADAPTGradients.SweepGradientResult`](../WUP/ADAPTGradients/StructuralSweepAmplify.lean#L80-L110)
- [`WUP.GeneralTomography.sweepRunWork`](../WUP/ADAPTGradients/StructuralSweepCost.lean#L22-L25)

</details>

## Qubit pools

**The cost of resolving complete groups** · p. 57 · [Lean index](../Paper.lean#L390)

For $L\ge4$ and $0<\delta\le1/3$, the full Pauli-word pool needs $\Theta(L^2\log(n/\delta))$ expected copies for either a signed list or an $\varepsilon$-optimal choice of gate. Resolving complete groups introduces a factor of $n$.

The restricted lower bound requires measuring every nonzero commutator in the chosen group, allowing refinements and adaptive choices. It makes no claim for arbitrary subsets. The Lean witnesses use a fixed reference signal of magnitude $3\varepsilon/2$. The paper uses a maximally mixed reference. Both proofs introduce a signal of magnitude $3\varepsilon$ at a new label.

**Lean statement** · [`WUP.FermionicPool.qubit_pool_local_shadows_ub`](../WUP/FermionicPool/Upper.lean#L440)

<details>
<summary>Supporting declarations (7)</summary>

- [`WUP.FermionicPool.qubit_pool_complete_group_ub`](../WUP/FermionicPool/Upper.lean#L3035)
- [`WUP.FermionicPool.qubit_pool_resolving_complete_group_ub_lb`](../WUP/FermionicPool/PoolAndWeylTight.lean#L1284)
- [`WUP.LowerBounds.qubit_pool_unrestricted_lb_measurable`](../WUP/LowerBounds/MeasurableTransfer.lean#L7160)
- [`WUP.LowerBounds.qubit_pool_unrestricted_signed_list_lb_exact_eps_measurable`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L1303-L1373)
- [`WUP.LowerBounds.qubit_pool_complete_group_signed_list_lb_exact_eps_measurable`](../WUP/LowerBounds/FullScopeClosures.lean#L490-L544)
- [`WUP.LowerBounds.qubit_pool_complete_group_selection_lb_measurable`](../WUP/LowerBounds/FullScopeClosures.lean#L546-L587)
- [`WUP.LowerBounds.CompleteGroupCompatibleMeasurable`](../WUP/LowerBounds/FullScopeClosuresCore.lean#L1419-L1432)

</details>

## Pool algorithms

**Estimation and gate selection** · p. 59 · [Lean index](../Paper.lean#L400)

Appendix K gives list estimators and dedicated selection procedures. Each small-batch controller provides its transcript, gate, copy and bit costs. The first two rows of Table 4 use Clifford measurements on at most $2n$ qubits.

The controller handles singletons and triples separately. Its adaptive grouping computes a common Clifford word, signs and parity masks. The proofs charge the grouping tables, generation of shifts, sampling, rounding and postprocessing per execution. The retained algorithm has its own error and rounding allocation.

**Lean statement** · [`WUP.FermionicPool.generatedShot_transcript`](../WUP/FermionicPool/Table3GroupTrace.lean#L9-L39)

<details>
<summary>Supporting declarations (32)</summary>

- [`WUP.FermionicPool.Table3Schedule.strictShotTree_exists`](../WUP/FermionicPool/Table3AdaptiveController.lean#L71-L133)
- [`WUP.FermionicPool.realizedGroupShot_slack`](../WUP/FermionicPool/Table3GroupShots.lean#L104)
- [`WUP.FermionicPool.groupInit_steps_reserved`](../WUP/FermionicPool/Table3GroupInit.lean#L24-L40)
- [`WUP.FermionicPool.GroupLoad.load_val`](../WUP/FermionicPool/Table3GroupRAM.lean#L89-L100)
- [`WUP.FermionicPool.GroupLoad.emit_val`](../WUP/FermionicPool/Table3GroupLoad.lean#L55-L63)
- [`WUP.FermionicPool.groupTableau_correct`](../WUP/FermionicPool/Table3StructuralCore.lean#L455-L470)
- [`WUP.FermionicPool.groupTableau_diag`](../WUP/FermionicPool/Table3TableauCore.lean#L35-L41)
- [`WUP.FermionicPool.groupTableau_steps`](../WUP/FermionicPool/Table3TableauCore.lean#L30-L33)
- [`WUP.FermionicPool.tableauDiag_spec`](../WUP/FermionicPool/Table3TableauPivot.lean#L107-L145)
- [`WUP.FermionicPool.tableauDiag_steps`](../WUP/FermionicPool/Table3TableauPivot.lean#L62-L77)
- [`WUP.FermionicPool.GroupOrder.packedShot_exists`](../WUP/FermionicPool/Table3GroupOrderShot.lean#L62-L107)
- [`WUP.FermionicPool.GroupOrder.packedSingletonShot_exists`](../WUP/FermionicPool/Table3GroupOrderSingleton.lean#L33-L64)
- [`WUP.FermionicPool.GroupOrder.scoreBank_unpack`](../WUP/FermionicPool/Table3GroupOrderScores.lean#L40-L50)
- [`WUP.FermionicPool.GroupOrder.singleton_law`](../WUP/FermionicPool/Table3GroupOrderController.lean#L68-L84)
- [`WUP.FermionicPool.GroupOrder.mask_steps`](../WUP/FermionicPool/Table3GroupOrderSharp.lean#L50-L54)
- [`WUP.FermionicPool.ObjectiveSource.shifts_val`](../WUP/FermionicPool/Table3ObjectiveSource.lean#L129-L135)
- [`WUP.FermionicPool.ObjectiveSource.shift_spec`](../WUP/FermionicPool/Table3ObjectiveSourceUniform.lean#L53-L78)
- [`WUP.FermionicPool.ObjectiveSource.shift_length`](../WUP/FermionicPool/Table3ObjectiveSourceUniform.lean#L80-L88)
- [`WUP.FermionicPool.Tournament.captured_exists`](../WUP/FermionicPool/Table3TournamentSamples.lean#L28-L38)
- [`WUP.FermionicPool.Tournament.PlanLibrary.seqLift`](../WUP/FermionicPool/Table3TournamentGeneratedLift.lean#L54-L73)
- [`WUP.FermionicPool.Tournament.freqPlan`](../WUP/FermionicPool/Table3TournamentFreq.lean#L54-L57)
- [`WUP.FermionicPool.Tournament.singleDecode`](../WUP/FermionicPool/Table3TournamentDecode.lean#L15-L31)
- [`WUP.FermionicPool.Tournament.groupDecode`](../WUP/FermionicPool/Table3TournamentDecode.lean#L63-L90)
- [`WUP.FermionicPool.Tournament.stagePoly_includes_plans`](../WUP/FermionicPool/Table3TournamentPoly.lean#L129-L136)
- [`WUP.FermionicPool.table3_uniform_work`](../WUP/FermionicPool/Table3UniformWork.lean#L42-L71)
- [`WUP.FermionicPool.ControllerGuarantee`](../WUP/FermionicPool/Table3Controllers.lean#L12-L19)
- [`WUP.FermionicPool.Rows12Spec`](../WUP/FermionicPool/Table3Rows12Core.lean#L109-L120)
- [`WUP.FermionicPool.PackedListController`](../WUP/FermionicPool/Table3PackedList.lean#L14-L32)
- [`WUP.FermionicPool.Table3Controller.Run.toTranscript`](../WUP/FermionicPool/Table3TraceComplete.lean#L12-L33)
- [`WUP.FermionicPool.Tournament.paidRound_exists`](../WUP/FermionicPool/Table3TournamentRecords.lean#L61-L115)
- [`WUP.FermionicPool.DecisionRound.tournIndexLift`](../WUP/FermionicPool/Table3TournamentEmpirical.lean#L54-L83)
- [`WUP.FermionicPool.RetainedRow.Result`](../WUP/FermionicPool/Table3RetainedCore.lean#L791-L850)

</details>

## Coherent access

**Gradients with coherent access to the trial state** · p. 68 · [Lean index](../Paper.lean#L435)

Appendix L counts calls to a pure-state preparation unitary $U$ and its inverse. Put $A=\beta\lambda_H/\varepsilon>1$ and $x=\max(1,\beta\Delta_H/\varepsilon)$, with $\Delta_H$ the standard deviation of the objective.

Pauli directions use $O(Ax^3\log m\log(m/\delta))$ calls on pairs. General directions use $O(Ax\log^4 m\log(m/\delta))$ calls with $O(x^2\log^4 m)$ retained states. The accuracy and query bounds hold on the same event.

Specialize the compiled theorems to an identity suffix and scale each tied row by $1/\beta$ with the outer factor $\beta$. The normalized objective and general directions have known block encodings. The controlled Grover construction uses four ordinary preparation or inverse queries.

**Lean statement** · [`WUP.ADAPTGradients.grad_residual_norm_identity`](../WUP/ADAPTGradients/ResidualAmp.lean#L406)

<details>
<summary>Supporting declarations (6)</summary>

- [`WUP.ADAPTGradients.grover_residual_aa_identity`](../WUP/ADAPTGradients/ResidualAmp.lean#L1524)
- [`WUP.ADAPTGradients.uncontrolledCtrlGroverSteps_evalUnitary`](../WUP/ADAPTGradients/UnifiedPropL2.lean#L245-L259)
- [`WUP.ADAPTGradients.uncontrolledCtrlGroverSteps_queryCount`](../WUP/ADAPTGradients/UnifiedPropL2.lean#L239-L243)
- [`WUP.ADAPTGradients.cor_adapt_uccsd_compiled_full`](../WUP/ADAPTGradients/CompiledRuns.lean#L3186-L3242)
- [`WUP.ADAPTGradients.cor_adapt_uccsd_compiled_general_retained_full`](../WUP/ADAPTGradients/CompiledRuns.lean#L3302-L3345)
- [`WUP.Foundations.finiteSolovayKitaevInstance`](../WUP/Foundations/FiniteSolovayKitaev.lean#L4080-L4082)

</details>

[Back to the paper index](Results.md)
