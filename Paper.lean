import WUP

/-!
# The One and the Many

An index to the arXiv submission. Use Go to Definition on a name to open
its proof. Each group starts with a principal declaration. Supporting
declarations can occur in several groups. See `docs/Results.md` for the
correspondence, hypotheses and manuscript page numbers.
-/

/-! ## Main results -/

-- Theorem 1. Triply efficient shadow tomography for arbitrary Pauli lists (p. 3)
#check WUP.Paper.main_pauli
#check WUP.Foundations.paperLog
#check WUP.PauliTomography.UniformPublic.main_uniform_total_traced
#check WUP.Foundations.pauliCommMatrix_rank_spec
#check WUP.PauliTomography.UniformPublic.dyadic_bounds
#check WUP.PauliTomography.UniformPublic.compiled_spec
#check WUP.Foundations.ResetTreeCert
#check WUP.PauliTomography.UniformPublic.run_audit
#check WUP.PauliTomography.UniformPublic.transcriptCost
#check WUP.PauliTomography.PulseTrace.history

-- Theorem 2. Polynomial-time shadow tomography (p. 4)
#check WUP.Paper.main_general
#check WUP.GeneralTomography.InputModel
#check WUP.Paper.RetainedTrace
#check WUP.Paper.FreshTrace
#check WUP.GeneralTomography.thm_main_general_traced
#check WUP.GeneralTomography.TracedRetainedResult
#check WUP.GeneralTomography.TracedSpaceResult
#check WUP.GeneralTomography.SpaceResultWithTrace
#check WUP.GeneralTomography.StructuralRetainedResult
#check WUP.GeneralTomography.thm_traced_source_retained_main
#check WUP.GeneralTomography.thm_traced_source_space_main
#check WUP.GeneralTomography.thm_main_general_source
#check WUP.GeneralTomography.Main2FiniteResult
#check WUP.GeneralTomography.StructuralAmpResult
#check WUP.GeneralTomography.thm_source_retained_H3
#check WUP.GeneralTomography.thm_source_space_H8
#check WUP.GeneralTomography.InputModel.Supplies
#check WUP.GeneralTomography.thm_traced_source_retained_H3
#check WUP.GeneralTomography.structural_amplify

/-! ## Feedback and reuse -/

-- Theorem A.1. Two forms of feedback (p. 17)
#check WUP.FeedbackInfo.thm_l2_engine_fresh
#check WUP.WeakMeasurement.thm_keep
#check WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe
#check WUP.Foundations.minVariance_le_totalVar

-- Lemma A.2. Readout and replay (p. 18)
#check WUP.WeakMeasurement.lem_conservation
#check WUP.WeakMeasurement.cov_identity_amplitude
#check WUP.WeakMeasurement.cov_identity_conserve
#check WUP.FeedbackInfo.nonincreasing_stop_work_open_left
#check WUP.FeedbackInfo.lem_conservation_any_nonincreasing_density
#check WUP.WeakMeasurement.lem_conservation_power_law

-- Lemma A.3. Loss after a pulse (p. 19)
#check WUP.WeakMeasurement.lem_update
#check WUP.WeakMeasurement.lem_update_operator
#check WUP.WeakMeasurement.lem_update_scalar

-- Lemma A.4. Starting without a prediction (p. 20)
#check WUP.WeakMeasurement.lem_start_pulse_measure
#check WUP.WeakMeasurement.lem_start_pulse

-- Lemma A.5. Occupation bound (p. 20)
#check WUP.FeedbackInfo.lem_occupation_ae
#check WUP.FeedbackInfo.lem_occupation_time_dependent
#check WUP.WeakMeasurement.lem_occupation_piecewise
#check WUP.WeakMeasurement.lem_occupation

-- Lemma B.1. Uncertainty across registers (p. 22)
#check WUP.FeedbackInfo.spread_floor_attained
#check WUP.WeakMeasurement.lem_spread_floor
#check WUP.FeedbackInfo.minRegVar_attained

-- Proposition C.1. How much reuse the loss argument needs (p. 24)
#check WUP.FeedbackInfo.prop_reuse_pauli

-- Proposition C.2. A run from an arbitrary first reading (p. 27)
#check WUP.FeedbackInfo.prop_feedback_rates_general_measurable
#check WUP.FeedbackInfo.prop_feedback_rates
#check WUP.FeedbackInfo.feedbackGeneralLambda
#check WUP.FeedbackInfo.prop_feedback_rates_mixed_floor
#check WUP.FeedbackInfo.FeedbackProtocol.measCoupledYPast
#check WUP.FeedbackInfo.prop_feedback_rates_general_averaged_canonical

-- Lemma D.1. Feedback from saved observations (p. 30)
#check WUP.FeedbackInfo.lem_feedback_noise_measurable
#check WUP.FeedbackInfo.feedback_martingale_remainder_measurable
#check WUP.FeedbackInfo.prop_feedback_rates_general_measurable

-- Lemma D.2. What one replay can teach (p. 31)
#check WUP.InfoGain.lem_gain_quad_form
#check WUP.FeedbackInfo.replayGain_eq_twice_hamming_drop_public
#check WUP.FeedbackInfo.lem_gain_information_rademacher_measurable
#check WUP.FeedbackInfo.lem_gain_holevo_bound_measurable
#check WUP.FeedbackInfo.lem_gain_entropy_prediction_measurable
#check WUP.FeedbackInfo.lem_gain_target_update_public_measurable

/-! ## Pauli measurements -/

-- Proposition E.1. Progress in one attempt (p. 37)
#check WUP.PauliTomography.prop_one_transition
#check WUP.PauliTomography.slotReplayState_pauli_dephase_holevo
#check WUP.PauliTomography.central_pauli_dephasing_holevo
#check WUP.PauliTomography.rescaled_ratio_bias
#check WUP.PauliTomography.bell_comparison_charge_tail

-- Lemma E.2. One round (p. 38)
#check WUP.PauliTomography.lem_retry_tree

-- Proposition E.3. One run (p. 38)
#check WUP.PauliTomography.SurvivingLabels.prop_surviving_run
#check WUP.PauliTomography.SurvivingLabels.allocation
#check WUP.PauliTomography.SurvivingLabels.contraction
#check WUP.PauliTomography.SurvivingLabels.positions_eq
#check WUP.PauliTomography.prop_pauli_run
#check WUP.PauliTomography.pauliPosCountInt_eq_pauliPositionCount
#check WUP.PauliTomography.UniformRetry.alloc
#check WUP.PauliTomography.UniformRetry.update

-- Proposition F.1. Reading with shared probes (p. 39)
#check WUP.WeakMeasurement.reading_with_shared_probes
#check WUP.WeakMeasurement.SharedProbeEstimates
#check WUP.WeakMeasurement.shared_probe_schedule
#check WUP.WeakMeasurement.shared_probe_feedback_alternatives
#check WUP.WeakMeasurement.hashed_readout_and_field
#check WUP.WeakMeasurement.hashed_slot_prediction_and_subgaussian
#check WUP.WeakMeasurement.shared_probe_feedback_field
#check WUP.Foundations.QuantumTest.test_D_ge_R_sq
#check WUP.WeakMeasurement.countsketch_intertwining
#check WUP.WeakMeasurement.sum_trajKraus_state
#check WUP.WeakMeasurement.hashedYOut_subgaussian_mixture
#check WUP.WeakMeasurement.shared_probe_one_slot_replay
#check WUP.WeakMeasurement.shared_probe_drift_moment
#check WUP.WeakMeasurement.hashed_dimension_holevo_bound

-- Lemma G.1. Gate synthesis (p. 42)
#check WUP.Foundations.SKTrace.gate_synthesis_traced
#check WUP.Foundations.SKTrace.MFit.of_unitary
#check WUP.Foundations.SKTrace.Executed
#check WUP.Foundations.SKTrace.Op.program_spec
#check WUP.Foundations.SKTrace.upgrade_budget
#check WUP.Foundations.SKTrace.certify_of_approx
#check WUP.Foundations.SKTrace.bitCap_uniform
#check WUP.Foundations.finiteSynth_uniform_spec

-- Lemma G.2. Amplifying one run (p. 42)
#check WUP.Foundations.lem_median_amp_coordwise
#check WUP.Foundations.lem_median_amp

/-! ## General observables -/

-- Lemma H.1. Empirical tests (p. 43)
#check WUP.GeneralTomography.Supplied.lem_h1_selector_cost
#check WUP.GeneralTomography.Supplied.lem_h1_coherent_indexed_effect
#check WUP.GeneralTomography.Supplied.Selector
#check WUP.GeneralTomography.Supplied.selectorBudget
#check WUP.GeneralTomography.lem_h1_coherent_indexed_effect
#check WUP.GeneralTomography.lem_h1_coherent_indexed_effect_polynomial
#check WUP.GeneralTomography.evalCliffordTWord_coherentIndexedEffectWord
#check WUP.GeneralTomography.unconditionalFiniteSynthSpec

-- Lemma H.2. An alarm after a prediction (p. 44)
#check WUP.BlockEncoding.lem_interval_stage
#check WUP.BlockEncoding.lem_interval_stage_quantum
#check WUP.BlockEncoding.stageNextSign

-- Proposition H.3. One run (p. 45)
#check WUP.GeneralTomography.thm_traced_source_generatedFresh_H3
#check WUP.GeneralTomography.thm_traced_source_retained_H3
#check WUP.GeneralTomography.peelingAExp
#check WUP.GeneralTomography.mistake_contraction_step_fresh_H3
#check WUP.GeneralTomography.peeling_multi_level_fail_le_H3
#check WUP.GeneralTomography.thm_freshIdealProcessOfRealized_fail_le_H3
#check WUP.GeneralTomography.thm_source_retained_H3
#check WUP.GeneralTomography.RetainedOneBounds
#check WUP.GeneralTomography.retainedRunCost
#check WUP.GeneralTomography.h3Protocol_spec
#check WUP.GeneralTomography.thm_freshIdealProcessOfRealized_fail_le
#check WUP.GeneralTomography.peeling_fresh_resource_bounds
#check WUP.GeneralTomography.thm_source_generatedFresh_H5

-- Definition H.4. Block encoding (p. 45)
#check WUP.Foundations.IsBlockEncoding
#check WUP.Foundations.zeroBlock
#check WUP.Foundations.zeroBlock_apply

-- Lemma H.5. Circuit complexity of one run (p. 45)
#check WUP.GeneralTomography.thm_traced_source_generatedFresh_H5
#check WUP.GeneralTomography.thm_traced_source_generatedFresh_H3
#check WUP.GeneralTomography.thm_source_generatedFresh_H5
#check WUP.GeneralTomography.freshIdealProcessOfRealized
#check WUP.GeneralTomography.structuralFreshGates
#check WUP.GeneralTomography.structuralFreshWidth
#check WUP.GeneralTomography.structuralFreshCopies

-- Lemma H.6. Products (p. 45)
#check WUP.BlockEncoding.lem_reusable_product
#check WUP.BlockEncoding.reusableProdUnitary
#check WUP.GeneralTomography.DFS.finite_average
#check WUP.GeneralTomography.DFS.rot_null
#check WUP.GeneralTomography.lem_compiled_reusable_product

-- Lemma H.7. Clean simulation (p. 46)
#check WUP.BlockEncoding.lem_clean_sim
#check WUP.BlockEncoding.cleanSimStepUnitary
#check WUP.GeneralTomography.lem_compiled_clean_sim

-- Theorem H.8. Space for general observables (p. 47)
#check WUP.GeneralTomography.thm_traced_source_space_main
#check WUP.GeneralTomography.SpaceResultWithTrace
#check WUP.GeneralTomography.thm_source_space_H8
#check WUP.GeneralTomography.FiniteSpaceResult
#check WUP.GeneralTomography.SpaceFiniteTrace
#check WUP.GeneralTomography.StructuralAmpResult
#check WUP.GeneralTomography.spaceWidthRate
#check WUP.GeneralTomography.pilotTrace_budget
#check WUP.GeneralTomography.spaceAmplifiedCopies
#check WUP.GeneralTomography.slotTrace_budget

/-! ## Lower bounds and applications -/

-- Lemma I.1. From one batch to an adaptive transcript (p. 48)
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_mathlib
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.stoppedLaw
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.outputKL_eq_klDiv
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.extendedDiscreteKL_eq_klDiv
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.klDiv_eq_iSup_entropyTest
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_measure
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.outputKL
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.EntropyTest
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.tree_average_kl
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.stopped_truncation
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.finite_tree_tendsto
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.finite_event_span
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.countable_subfamily_sup
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.lintegral_iSup_bound
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_finite
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.averageDiscreteKL
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.extendedDiscreteKL
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.support_of_averageDiscreteKL_le
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.support_of_padded_support
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.adaptive_batch_kl_reduction_reference
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.measurable_to_finite_transfer_if_finite
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.jointOutputKL
#check WUP.LowerBounds.MeasurableAdaptiveProtocol.withStoppedTranscript_props
#check WUP.LowerBounds.adaptive_batch_kl_reduction

-- Proposition I.2. Pauli signs with known magnitudes (p. 49)
#check WUP.LowerBounds.prop_sign_kl_measurable

-- Corollary I.3. Optimal copy count with pairs (p. 50)
#check WUP.LowerBounds.cor_pair_benchmark_measurable
#check WUP.LowerBounds.prop_sign_kl_measurable

-- Lemma I.4. Fresh symmetric batches (p. 52)
#check WUP.LowerBounds.lem_sym_transfer_measurable
#check WUP.LowerBounds.lem_sym_transfer_stopped_transcript_measurable_linear
#check WUP.LowerBounds.lem_sym_transfer_real_stopped_transcript_measurable_linear

-- Proposition I.5. General observables (p. 53)
#check WUP.LowerBounds.prop_weyl_measurable
#check WUP.LowerBounds.prop_weyl_polylog_batch_lb_measurable

-- Lemma K.1. A heavy commuting group (p. 60)
#check WUP.FermionicPool.lem_triple_padded
#check WUP.FermionicPool.lem_triple_mixed
#check WUP.FermionicPool.mixed_cubic_square_identity
#check WUP.FermionicPool.mixed_link_bound
#check WUP.FermionicPool.lem_triple
#check WUP.FermionicPool.maxGreedyMatchingWeight
#check WUP.FermionicPool.FermionicObjective.componentZ

-- Proposition K.2. How many copies must interact? (p. 64)
#check WUP.LowerBounds.prop_pool_batches_measurable
#check WUP.LowerBounds.prop_pool_batches_short_elem_measurable
#check WUP.LowerBounds.IsPoolGapSelectProtocolMeasurable
#check WUP.FermionicPool.HasPoolGap
#check WUP.FermionicPool.poolGateEquiv_grad

/-! ## Tables -/

-- Table 1. Pauli lists (p. 3)
#check WUP.Paper.main_pauli_full_list
#check WUP.Paper.FullPauliRank.full_list
#check WUP.Paper.FullPauliRank.rank_of_surjective
#check WUP.Paper.FullPauliRank.rank_of_generators
#check WUP.Paper.FullPauliRank.exists_full_list
#check WUP.PauliTomography.UniformPublic.main_uniform_total_traced
#check WUP.Foundations.pauliCommMatrix_rank_spec
#check WUP.PauliTomography.pauli_countsketch_width_le_two_n
#check WUP.PauliTomography.UniformKernel.compiled_readout_cert

-- Table 2. General observables (p. 4)
#check WUP.GeneralTomography.thm_traced_source_generatedFresh_H3
#check WUP.GeneralTomography.thm_traced_source_retained_H3
#check WUP.GeneralTomography.thm_main_general_source
#check WUP.GeneralTomography.thm_traced_source_generatedFresh_H5
#check WUP.GeneralTomography.thm_source_space_H8
#check WUP.GeneralTomography.retainedRunCost
#check WUP.GeneralTomography.structuralFreshGates

-- Table 3. Full fermionic pool at fixed accuracy ratio (p. 15)
#check WUP.FermionicPool.table3_uniform_work_traced
#check WUP.LowerBounds.table3_signed_and_selection_short_measurable
#check WUP.LowerBounds.prop_pool_batches_short_elem_measurable

-- Table 4. Full fermionic pool with variable accuracy and confidence (p. 59)
#check WUP.FermionicPool.table3_uniform_work_traced
#check WUP.LowerBounds.table3_signed_and_selection_short_measurable
#check WUP.LowerBounds.prop_pool_batches_short_elem_measurable
#check WUP.FermionicPool.RetainedRow.Result.traced
#check WUP.FermionicPool.GroupOrder.packedShot_exists
#check WUP.FermionicPool.GroupOrder.packedSingletonShot_exists
#check WUP.FermionicPool.generatedShot_transcript
#check WUP.FermionicPool.CDFObjective.init_exact
#check WUP.FermionicPool.CDFObjective.init_steps
#check WUP.FermionicPool.CDFObjective.index_exact
#check WUP.FermionicPool.CDFObjective.objective_exact
#check WUP.FermionicPool.CDFObjective.Scaled
#check WUP.FermionicPool.CDFBits.weights_steps
#check WUP.FermionicPool.CDFInteger.weight_eq
#check WUP.FermionicPool.WorkBound.indexPlanWork_bound
#check WUP.FermionicPool.table3_uniform_work
#check WUP.FermionicPool.BoundedControllers
#check WUP.FermionicPool.RetainedRow.Result
#check WUP.FermionicPool.poolGateEquiv_grad
#check WUP.FermionicPool.Tournament.paidRound
#check WUP.FermionicPool.finiteSqrtPartition

/-! ## Further arguments -/

-- Probe compression. Compressing the alarm workspace (p. 45)
#check WUP.GeneralTomography.multiPulse_adjacentLayer_compression_err_le
#check WUP.GeneralTomography.run_length_counter_compression
#check WUP.GeneralTomography.twoBankRunState_eq_projected_partialTrace
#check WUP.GeneralTomography.thm_structural_retained_H3_single_run

-- Noisy averages. A finite circuit for the continuous pointer (p. 42)
#check WUP.NoisyAverages.localQuery_success
#check WUP.NoisyAverages.localQuery_event
#check WUP.NoisyAverages.localQuery_length
#check WUP.NoisyAverages.queryWord_read
#check WUP.NoisyAverages.batchWord_eval
#check WUP.NoisyAverages.batchWord_error
#check WUP.NoisyAverages.compiled_from_bin_mass
#check WUP.NoisyAverages.exists_pointerRate
#check WUP.NoisyAverages.pointerTest_mean
#check WUP.NoisyAverages.compiledPointerTest_spec
#check WUP.NoisyAverages.pointer_expansion
#check WUP.NoisyAverages.wavefunction_inner
#check WUP.NoisyAverages.wave_adaptive_eq
#check WUP.NoisyAverages.continuousRecord_eq
#check WUP.NoisyAverages.coeff_norm
#check WUP.NoisyAverages.coefficient_total_bound
#check WUP.NoisyAverages.pointer_entries
#check WUP.NoisyAverages.attach_kraus
#check WUP.NoisyAverages.pointer_compile
#check WUP.NoisyAverages.readK_complete
#check WUP.NoisyAverages.pointer_event_tv
#check WUP.NoisyAverages.recordBits_error

-- Trial gradients. Circuit gradients from trial copies (p. 55)
#check WUP.ADAPTGradients.abbas_commutator_identity
#check WUP.ADAPTGradients.direct_block_encoding_commutator
#check WUP.ADAPTGradients.grad_swap_identity
#check WUP.ADAPTGradients.thm_trial_copy_grad_general_retained
#check WUP.ADAPTGradients.structuralSweepFinite
#check WUP.ADAPTGradients.SweepFinite.protocol_success
#check WUP.ADAPTGradients.SweepFinite.protocol_resources
#check WUP.ADAPTGradients.structuralSweepPhase
#check WUP.ADAPTGradients.structuralSweepPhaseRun
#check WUP.ADAPTGradients.direct_reverse_shift_identity
#check WUP.ADAPTGradients.grad_tied_rule
#check WUP.ADAPTGradients.structuralTrial
#check WUP.ADAPTGradients.thm_TRIAL_structural_end_to_end
#check WUP.ADAPTGradients.thm_trial_copy_grad_all_gaps
#check WUP.ADAPTGradients.structuralSweep
#check WUP.ADAPTGradients.SweepGradientResult
#check WUP.GeneralTomography.sweepRunWork

-- Qubit pools. The cost of resolving complete groups (p. 57)
#check WUP.FermionicPool.qubit_pool_local_shadows_ub
#check WUP.FermionicPool.qubit_pool_complete_group_ub
#check WUP.FermionicPool.qubit_pool_resolving_complete_group_ub_lb
#check WUP.LowerBounds.qubit_pool_unrestricted_lb_measurable
#check WUP.LowerBounds.qubit_pool_unrestricted_signed_list_lb_exact_eps_measurable
#check WUP.LowerBounds.qubit_pool_complete_group_signed_list_lb_exact_eps_measurable
#check WUP.LowerBounds.qubit_pool_complete_group_selection_lb_measurable
#check WUP.LowerBounds.CompleteGroupCompatibleMeasurable

-- Pool algorithms. Estimation and gate selection (p. 59)
#check WUP.FermionicPool.generatedShot_transcript
#check WUP.FermionicPool.Table3Schedule.strictShotTree_exists
#check WUP.FermionicPool.realizedGroupShot_slack
#check WUP.FermionicPool.groupInit_steps_reserved
#check WUP.FermionicPool.GroupLoad.load_val
#check WUP.FermionicPool.GroupLoad.emit_val
#check WUP.FermionicPool.groupTableau_correct
#check WUP.FermionicPool.groupTableau_diag
#check WUP.FermionicPool.groupTableau_steps
#check WUP.FermionicPool.tableauDiag_spec
#check WUP.FermionicPool.tableauDiag_steps
#check WUP.FermionicPool.GroupOrder.packedShot_exists
#check WUP.FermionicPool.GroupOrder.packedSingletonShot_exists
#check WUP.FermionicPool.GroupOrder.scoreBank_unpack
#check WUP.FermionicPool.GroupOrder.singleton_law
#check WUP.FermionicPool.GroupOrder.mask_steps
#check WUP.FermionicPool.ObjectiveSource.shifts_val
#check WUP.FermionicPool.ObjectiveSource.shift_spec
#check WUP.FermionicPool.ObjectiveSource.shift_length
#check WUP.FermionicPool.Tournament.captured_exists
#check WUP.FermionicPool.Tournament.PlanLibrary.seqLift
#check WUP.FermionicPool.Tournament.freqPlan
#check WUP.FermionicPool.Tournament.singleDecode
#check WUP.FermionicPool.Tournament.groupDecode
#check WUP.FermionicPool.Tournament.stagePoly_includes_plans
#check WUP.FermionicPool.table3_uniform_work
#check WUP.FermionicPool.ControllerGuarantee
#check WUP.FermionicPool.Rows12Spec
#check WUP.FermionicPool.PackedListController
#check WUP.FermionicPool.Table3Controller.Run.toTranscript
#check WUP.FermionicPool.Tournament.paidRound_exists
#check WUP.FermionicPool.DecisionRound.tournIndexLift
#check WUP.FermionicPool.RetainedRow.Result

-- Coherent access. Gradients with coherent access to the trial state (p. 68)
#check WUP.ADAPTGradients.grad_residual_norm_identity
#check WUP.ADAPTGradients.grover_residual_aa_identity
#check WUP.ADAPTGradients.uncontrolledCtrlGroverSteps_evalUnitary
#check WUP.ADAPTGradients.uncontrolledCtrlGroverSteps_queryCount
#check WUP.ADAPTGradients.cor_adapt_uccsd_compiled_full
#check WUP.ADAPTGradients.cor_adapt_uccsd_compiled_general_retained_full
#check WUP.Foundations.finiteSolovayKitaevInstance
