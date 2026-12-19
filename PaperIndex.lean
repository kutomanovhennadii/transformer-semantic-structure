import LTIntRelease

/- Paper index. Distinct declarations are queried once in first paper-number order. -/

-- Paper 1: partial.
#print axioms LTIntRelease.LTabs.A01.State
#print axioms LTIntRelease.LTabs.A01.FamilyState
#print axioms LTIntRelease.LTabs.A01.Profile
#print axioms LTIntRelease.LTabs.A01.ParamFamily
#print axioms LTIntRelease.LTabs.A01.ParamFamily.admissible
#print axioms LTIntRelease.LTabs.A01.ParamFamily.eval
#print axioms LTIntRelease.LTabs.A01.FixedInstance
#print axioms LTIntRelease.LTabs.A01.fixed_instance_parameters
#print axioms LTIntRelease.LTabs.A01.admissibleComp
-- Paper 2: full.
#print axioms LTIntRelease.LTabs.A01.restrictPrefix
#print axioms LTIntRelease.LTabs.A01.DependsOnOn
#print axioms LTIntRelease.LTabs.A01.PrefixConsistentOn
-- Paper 3: partial.
#print axioms LTIntRelease.LTabs.A01.depends_iff_factor
#print axioms LTIntRelease.LTabs.A01.consistent_implies_causal
#print axioms LTIntRelease.LTabs.A01.causal_not_consistent
#print axioms LTIntRelease.LTabs.A01.depends_comp
#print axioms LTIntRelease.LTabs.A01.causal_comp
#print axioms LTIntRelease.LTabs.A01.depends_sum
#print axioms LTIntRelease.LTabs.A01.causal_add
#print axioms LTIntRelease.LTabs.A01.depends_parallel
#print axioms LTIntRelease.LTabs.A01.causal_parallel
#print axioms LTIntRelease.LTabs.A01.consistent_comp
#print axioms LTIntRelease.LTabs.A01.consistent_add
#print axioms LTIntRelease.LTabs.A01.consistent_parallel
#print axioms LTIntRelease.LTabs.A01.no_path_no_dependence
#print axioms LTIntRelease.LTabs.A01.depends_run
-- Paper 4: partial.
#print axioms LTIntRelease.LTabs.A03.PositionHead
#print axioms LTIntRelease.LTabs.A03.head_prefix
#print axioms LTIntRelease.LTabs.A03.RelativeAction
#print axioms LTIntRelease.LTabs.A03.relative_orthogonal
-- Paper 5: partial.
#print axioms LTIntRelease.LTabs.A04.Normalizer
#print axioms LTIntRelease.LTabs.A04.Normalizer.Symmetric
#print axioms LTIntRelease.LTabs.A04.ProbRow
#print axioms LTIntRelease.LTabs.A04.mass
#print axioms LTIntRelease.LTabs.A04.weight
#print axioms LTIntRelease.LTabs.A04.soft
#print axioms LTIntRelease.LTabs.A04.avg
#print axioms LTIntRelease.LTabs.A04.weight_prob
#print axioms LTIntRelease.LTabs.A04.soft_prob
-- Paper 6: partial.
#print axioms LTIntRelease.LTabs.A04.atomic
#print axioms LTIntRelease.LTabs.A04.atomic_singleton
#print axioms LTIntRelease.LTabs.A04.atomic_integral
#print axioms LTIntRelease.LTabs.A04.normalized_density
#print axioms LTIntRelease.LTabs.A04.normalized_atom_integral
#print axioms LTIntRelease.LTabs.A04.weight_scale
#print axioms LTIntRelease.LTabs.A04.kernel
-- Paper 7: partial.
#print axioms LTIntRelease.LTabs.A03.actual_bos_scratch
#print axioms LTIntRelease.LTabs.A03.actual_bos_distinguishes
-- Paper 8: partial.
#print axioms LTIntRelease.LTabs.A04.trace_output_bridge
#print axioms LTIntRelease.LTabs.A04.trace_shared_value
#print axioms LTIntRelease.LTabs.A04.trace_shared_key
#print axioms LTIntRelease.LTabs.A04.copySlots
#print axioms LTIntRelease.LTabs.A06.actual_attention_sum
#print axioms LTIntRelease.LTabs.A06.actual_block_composition
-- Paper 9: full.
#print axioms LTIntRelease.LTabs.A02.changeStep
#print axioms LTIntRelease.LTabs.A02.changeDomain
#print axioms LTIntRelease.LTabs.A02.changeDomain_image
-- Paper 10: full.
#print axioms LTIntRelease.LTabs.A02.BiCausal
#print axioms LTIntRelease.LTabs.A02.PrefixCompatible
#print axioms LTIntRelease.LTabs.A01.CausalBridgeOn
-- Paper 11: partial.
#print axioms LTIntRelease.LTabs.A02.Reparam
#print axioms LTIntRelease.LTabs.A02.jointChange
#print axioms LTIntRelease.LTabs.A02.jointChangeDomain
#print axioms LTIntRelease.LTabs.A02.jointChange_apply
#print axioms LTIntRelease.LTabs.A02.jointChangeDomain_iff
#print axioms LTIntRelease.LTabs.A02.jointChange_run
-- Paper 12: partial.
#print axioms LTIntRelease.LTabs.A02.CoordinateAgreementOn
#print axioms LTIntRelease.LTabs.A02.CoordinateAgreement
#print axioms LTIntRelease.LTabs.A02.ParameterSymmetry
#print axioms LTIntRelease.LTabs.A02.FunctionalAgreement
-- Paper 13: partial.
#print axioms LTIntRelease.LTabs.A02.transportedNorm
#print axioms LTIntRelease.LTabs.A02.transportedDist
#print axioms LTIntRelease.LTabs.A02.reparamDist
-- Paper 14: partial.
#print axioms LTIntRelease.LTabs.A08.Compatible
#print axioms LTIntRelease.LTabs.A08.compatible_chain
#print axioms LTIntRelease.LTabs.A08.compatible_pair
#print axioms LTIntRelease.LTabs.A08.runTyped
#print axioms LTIntRelease.LTabs.A08.runTyped_compatible
-- Paper 15: full.
-- Paper 16: full.
#print axioms LTIntRelease.LTabs.A01.diagramDefect
#print axioms LTIntRelease.LTabs.A01.aligned_step_defect
-- Paper 17: full.
#print axioms LTIntRelease.LTabs.A01.commute_run_of_zero_defect
#print axioms LTIntRelease.LTabs.A01.readout_agreement
#print axioms LTIntRelease.LTabs.A01.diagramDefect_zero_iff
-- Paper 18: partial.
#print axioms LTIntRelease.LTabs.A08.Preserves
#print axioms LTIntRelease.LTabs.A08.Invariant
-- Paper 19: partial.
#print axioms LTIntRelease.LTabs.A08.orbitRel
#print axioms LTIntRelease.LTabs.A08.orbit_equivalence
#print axioms LTIntRelease.LTabs.A08.observationRel
#print axioms LTIntRelease.LTabs.A08.orbit_in_fiber
#print axioms LTIntRelease.LTabs.A08.same_orbit_iff_stabilizes
#print axioms LTIntRelease.LTabs.A08.stabilizer_mul
#print axioms LTIntRelease.LTabs.A08.stabilizer_inv
-- Paper 20: partial.
#print axioms LTIntRelease.LTabs.A08.jointKernel
#print axioms LTIntRelease.LTabs.A08.jointKernel_mem
-- Paper 21: partial.
#print axioms LTIntRelease.LTabs.A08.curve_tangent_neutral
#print axioms LTIntRelease.LTabs.A08.orbit_curve_neutral
#print axioms LTIntRelease.LTabs.A08.curve_neutral_iff
-- Paper 22: full.
#print axioms LTIntRelease.LTabs.A08.residual_add_iff
-- Paper 23: partial.
#print axioms LTIntRelease.LTabs.A08.radial
#print axioms LTIntRelease.LTabs.A08.radial_pair_pos_iff
#print axioms LTIntRelease.LTabs.A08.rms_zero_iff
-- Paper 24: full.
#print axioms LTIntRelease.LTabs.A08.centerProjection
#print axioms LTIntRelease.LTabs.A08.meanSquare
#print axioms LTIntRelease.LTabs.A08.mean_square_properties
#print axioms LTIntRelease.LTabs.A08.center_idempotent
#print axioms LTIntRelease.LTabs.A08.centered_nontrivial
#print axioms LTIntRelease.LTabs.A08.centered_one_empty
#print axioms LTIntRelease.LTabs.A08.centered_positive_iff
#print axioms LTIntRelease.LTabs.A08.centered_zero_iff
-- Paper 25: full.
#print axioms LTIntRelease.LTabs.A01.jacobianState
#print axioms LTIntRelease.LTabs.A01.jacobianParam
#print axioms LTIntRelease.LTabs.A01.derivativeBlock
#print axioms LTIntRelease.LTabs.A01.block
#print axioms LTIntRelease.LTabs.A01.coord
#print axioms LTIntRelease.LTabs.A01.injectCoord
-- Paper 26: partial.
#print axioms LTIntRelease.LTabs.A01.forbidden_block_zero
#print axioms LTIntRelease.LTabs.A01.causalFactor
#print axioms LTIntRelease.LTabs.A01.causalFactor_eval
#print axioms LTIntRelease.LTabs.A01.causal_factor_contDiffOn
#print axioms LTIntRelease.LTabs.A01.zero_blocks_imply_depends_connected
#print axioms LTIntRelease.LTabs.A01.selected_image_open
-- Paper 27: partial.
#print axioms LTIntRelease.LTabs.A01.derivative_run
#print axioms LTIntRelease.LTabs.A01.diffRun
#print axioms LTIntRelease.LTabs.A01.differentialStep
#print axioms LTIntRelease.LTabs.A01.differentialStep_apply
#print axioms LTIntRelease.LTabs.A01.linProp
#print axioms LTIntRelease.LTabs.A01.runOn
#print axioms LTIntRelease.LTabs.A01.stackJ
#print axioms LTIntRelease.LTabs.A01.stackK
#print axioms LTIntRelease.LTabs.A01.common_param_forcing
#print axioms LTIntRelease.LTabs.A01.derivative_param_run
#print axioms LTIntRelease.LTabs.A01.sourceContribution_eq_sourceAt
#print axioms LTIntRelease.LTabs.A01.sourceAt_transport
#print axioms LTIntRelease.LTabs.A01.propagate
-- Paper 28: partial.
#print axioms LTIntRelease.LTabs.A01.block_linProp_path_sum
#print axioms LTIntRelease.LTabs.A01.forbidden_path_block_zero
#print axioms LTIntRelease.LTabs.A01.pathBlock
#print axioms LTIntRelease.LTabs.A01.reach
-- Paper 29: full.
#print axioms LTIntRelease.LTabs.A01.segment
#print axioms LTIntRelease.LTabs.A01.averageDerivative
#print axioms LTIntRelease.LTabs.A01.averageDerivative_block
-- Paper 30: partial.
#print axioms LTIntRelease.LTabs.A01.exact_increment
#print axioms LTIntRelease.LTabs.A01.averageDerivative_norm_le
#print axioms LTIntRelease.LTabs.A01.exact_increment_norm_le
#print axioms LTIntRelease.LTabs.A01.averageDerivative_self
#print axioms LTIntRelease.LTabs.A01.averageDerivative_causal
#print axioms LTIntRelease.LTabs.A01.joint_state_causal
-- Paper 31: partial.
#print axioms LTIntRelease.LTabs.A01.jointAverage
#print axioms LTIntRelease.LTabs.A01.stateAverage
#print axioms LTIntRelease.LTabs.A01.paramAverage
#print axioms LTIntRelease.LTabs.A01.joint_increment
#print axioms LTIntRelease.LTabs.A01.stateAverage_integral
#print axioms LTIntRelease.LTabs.A01.paramAverage_integral
#print axioms LTIntRelease.LTabs.A01.joint_partial_bound
-- Paper 32: partial.
#print axioms LTIntRelease.LTabs.A01.rectanglePoint
#print axioms LTIntRelease.LTabs.A01.mixedDerivative
#print axioms LTIntRelease.LTabs.A01.mixed_increment
#print axioms LTIntRelease.LTabs.A01.mixed_increment_integral
#print axioms LTIntRelease.LTabs.A01.mixed_increment_bound
#print axioms LTIntRelease.LTabs.A01.parallelogram
#print axioms LTIntRelease.LTabs.A01.two_direction_mixed_integral
#print axioms LTIntRelease.LTabs.A01.two_direction_mixed_bound
-- Paper 33: full.
#print axioms LTIntRelease.LTabs.A04.zeroWeight
#print axioms LTIntRelease.LTabs.A04.extend_row
#print axioms LTIntRelease.LTabs.A04.avg_sub
#print axioms LTIntRelease.LTabs.A04.avg_sub_left
#print axioms LTIntRelease.LTabs.A04.avg_sub_right
#print axioms LTIntRelease.LTabs.A04.union_difference
#print axioms LTIntRelease.LTabs.A04.center_zero
#print axioms LTIntRelease.LTabs.A04.zero_weight_mass
#print axioms LTIntRelease.LTabs.A04.union_rate_mass
-- Paper 34: full.
#print axioms LTIntRelease.LTabs.A04.kernel_hasFDerivAt
#print axioms LTIntRelease.LTabs.A04.attend_hasFDerivAt
#print axioms LTIntRelease.LTabs.A04.soft_hasFDerivAt
#print axioms LTIntRelease.LTabs.A04.outputCLM
#print axioms LTIntRelease.LTabs.A04.outputCLM_centered
#print axioms LTIntRelease.LTabs.A04.rateCLM
-- Paper 35: partial.
#print axioms LTIntRelease.LTabs.A04.output_delta
#print axioms LTIntRelease.LTabs.A04.affine_delta
#print axioms LTIntRelease.LTabs.A04.affine_hasFDerivAt
-- Paper 36: partial.
#print axioms LTIntRelease.LTabs.A04.shared_parameter_deriv
#print axioms LTIntRelease.LTabs.A04.shared_single_sum
#print axioms LTIntRelease.LTabs.A04.shared_deriv_block
-- Paper 37: partial.
#print axioms LTIntRelease.LTabs.A06.Intervention
-- Paper 38: partial.
#print axioms LTIntRelease.LTabs.A06.intervention_comp_dom
#print axioms LTIntRelease.LTabs.A06.intervention_comp_assoc
#print axioms LTIntRelease.LTabs.A06.intervention_identity_left
#print axioms LTIntRelease.LTabs.A06.intervention_identity_right
#print axioms LTIntRelease.LTabs.A06.end_closed
-- Paper 39: partial.
#print axioms LTIntRelease.LTabs.A06.assignSlot
#print axioms LTIntRelease.LTabs.A06.assignSlot_comm
#print axioms LTIntRelease.LTabs.A06.assignSlot_last
#print axioms LTIntRelease.LTabs.A06.restricted_slot_comm
#print axioms LTIntRelease.LTabs.A06.runWord
#print axioms LTIntRelease.LTabs.A06.runWord_perm
-- Paper 40: full.
#print axioms LTIntRelease.LTabs.A06.gateSum
-- Paper 41: full.
#print axioms LTIntRelease.LTabs.A06.gateSum_keep
#print axioms LTIntRelease.LTabs.A06.gateSum_remove
#print axioms LTIntRelease.LTabs.A06.gateSum_delta
#print axioms LTIntRelease.LTabs.A06.gate_contDiffOn
-- Paper 42: partial.
#print axioms LTIntRelease.LTabs.A06.admissibleObservation
#print axioms LTIntRelease.LTabs.A06.partialCube
-- Paper 43: full.
#print axioms LTIntRelease.LTabs.A06.interaction
#print axioms LTIntRelease.LTabs.A06.interaction_reconstruct
#print axioms LTIntRelease.LTabs.A06.interaction_unique
#print axioms LTIntRelease.LTabs.A06.interaction_empty
#print axioms LTIntRelease.LTabs.A06.interaction_singleton
#print axioms LTIntRelease.LTabs.A06.interaction_pair
#print axioms LTIntRelease.LTabs.A06.interaction_additive_iff
-- Paper 44: full.
#print axioms LTIntRelease.LTabs.A09.transport
#print axioms LTIntRelease.LTabs.A09.transport_dom
#print axioms LTIntRelease.LTabs.A09.transport_act
-- Paper 45: full.
#print axioms LTIntRelease.LTabs.A09.chain
#print axioms LTIntRelease.LTabs.A09.transport_comp
#print axioms LTIntRelease.LTabs.A09.transport_identity
#print axioms LTIntRelease.LTabs.A09.transport_chain
-- Paper 46: partial.
#print axioms LTIntRelease.LTabs.A09.internalObs
#print axioms LTIntRelease.LTabs.A09.goodConfigs
-- Paper 47: full.
#print axioms LTIntRelease.LTabs.A09.minCard
#print axioms LTIntRelease.LTabs.A09.cardMinimal
#print axioms LTIntRelease.LTabs.A09.inclusionMinimal
-- Paper 48: full.
#print axioms LTIntRelease.LTabs.A09.config_observation
#print axioms LTIntRelease.LTabs.A09.minCard_transport
#print axioms LTIntRelease.LTabs.A09.card_sets_transport
#print axioms LTIntRelease.LTabs.A09.cardMinimal_transport
#print axioms LTIntRelease.LTabs.A09.inclusionMinimal_transport
#print axioms LTIntRelease.LTabs.A09.cardFiberEquiv
-- Paper 49: full.
#print axioms LTIntRelease.LTabs.A09.constant_change
#print axioms LTIntRelease.LTabs.A09.zero_change
#print axioms LTIntRelease.LTabs.A09.projectionChange
#print axioms LTIntRelease.LTabs.A09.projection_idempotent_change
#print axioms LTIntRelease.LTabs.A09.complement_change
-- Paper 50: full.
#print axioms LTIntRelease.LTabs.A09.mean_change
#print axioms LTIntRelease.LTabs.A09.mean_law_change
-- Paper 51: partial.
#print axioms LTIntRelease.LTabs.A09.paired_observation_law
#print axioms LTIntRelease.LTabs.A09.joint_observation_law
-- Paper 52: not formalized.
-- Paper 53: full.
#print axioms LTIntRelease.LTabs.A07.Greedy
#print axioms LTIntRelease.LTabs.A07.strictRegion
#print axioms LTIntRelease.LTabs.A07.strict_choice
#print axioms LTIntRelease.LTabs.A07.strict_unique
#print axioms LTIntRelease.LTabs.A07.pointKernel
#print axioms LTIntRelease.LTabs.A07.pointKernel_valid
-- Paper 54: partial.
#print axioms LTIntRelease.LTabs.A07.Kernel
-- Paper 55: full.
#print axioms LTIntRelease.LTabs.A07.margin
#print axioms LTIntRelease.LTabs.A07.competitors
#print axioms LTIntRelease.LTabs.A07.minMargin
-- Paper 56: partial.
#print axioms LTIntRelease.LTabs.A07.margin_delta
#print axioms LTIntRelease.LTabs.A07.strict_after_pair_bound
#print axioms LTIntRelease.LTabs.A07.margin_after_uniform_bound
#print axioms LTIntRelease.LTabs.A07.minMargin_after_uniform_bound
#print axioms LTIntRelease.LTabs.A07.minMargin_pos_iff
-- Paper 57: full.
#print axioms LTIntRelease.LTabs.A07.softmaxT
-- Paper 58: partial.
#print axioms LTIntRelease.LTabs.A10.joint
#print axioms LTIntRelease.LTabs.A10.joint_fst
#print axioms LTIntRelease.LTabs.A10.randomRun
#print axioms LTIntRelease.LTabs.A10.trace_measurable
#print axioms LTIntRelease.LTabs.A10.joint_law
-- Paper 59: partial.
#print axioms LTIntRelease.LTabs.A10.finiteKernel
#print axioms LTIntRelease.LTabs.A10.padKernel
#print axioms LTIntRelease.LTabs.A10.protocolActive
#print axioms LTIntRelease.LTabs.A10.pad_normalized
#print axioms LTIntRelease.LTabs.A10.protocol_pathJoint_legal
#print axioms LTIntRelease.LTabs.A10.protocol_context_step
-- Paper 60: full.
#print axioms LTIntRelease.LTabs.A10.joint_event
#print axioms LTIntRelease.LTabs.A10.joint_snd_mixture
#print axioms LTIntRelease.LTabs.A10.pathJoint
#print axioms LTIntRelease.LTabs.A10.pathJoint_probability
#print axioms LTIntRelease.LTabs.A10.pathJoint_first
#print axioms LTIntRelease.LTabs.A10.pathJoint_rectangle
#print axioms LTIntRelease.LTabs.A10.pathJoint_prefix
#print axioms LTIntRelease.LTabs.A10.termination_record_law
#print axioms LTIntRelease.LTabs.A10.histMass_append
#print axioms LTIntRelease.LTabs.A10.prefix_extension_sum
-- Paper 61: full.
#print axioms LTIntRelease.LTabs.A10.posterior
#print axioms LTIntRelease.LTabs.A10.posterior_apply
#print axioms LTIntRelease.LTabs.A10.posterior_probability
#print axioms LTIntRelease.LTabs.A10.posterior_transition
#print axioms LTIntRelease.LTabs.A10.posterior_update
#print axioms LTIntRelease.LTabs.A10.marginalKernel
#print axioms LTIntRelease.LTabs.A10.prefixProb
#print axioms LTIntRelease.LTabs.A10.marginal_fallback_invariant
-- Paper 62: full.
#print axioms LTIntRelease.LTabs.A10.path_tv_product
#print axioms LTIntRelease.LTabs.A10.product_to_sum
#print axioms LTIntRelease.LTabs.A10.product_nonneg
-- Paper 63: partial.
#print axioms LTIntRelease.LTabs.A11.LocalContract
#print axioms LTIntRelease.LTabs.A11.ScoreContract
#print axioms LTIntRelease.LTabs.A11.ClassContract
#print axioms LTIntRelease.LTabs.A11.Stack
#print axioms LTIntRelease.LTabs.A11.Primitive
#print axioms LTIntRelease.LTabs.A11.step
-- Paper 64: full.
#print axioms LTIntRelease.LTabs.A11.Interpolation.finite_exact
#print axioms LTIntRelease.LTabs.A11.Interpolation.finite_numeric
#print axioms LTIntRelease.LTabs.A11.Interpolation.finite_labels
#print axioms LTIntRelease.LTabs.A11.NumericClassContract
-- Paper 65: partial.
#print axioms LTIntRelease.LTabs.A11.Modern.modernStack
#print axioms LTIntRelease.LTabs.A11.Modern.modern_contract_witness
#print axioms LTIntRelease.LTabs.A11.Modern.modern_numeric_class_contract
#print axioms LTIntRelease.LTabs.A11.ParameterProfile.member_parameter_witness
#print axioms LTIntRelease.LTabs.A11.ParameterProfile.family_C1
-- Paper 66: partial.
#print axioms LTIntRelease.LTInt.P01.Signature
-- Paper 67: partial.
#print axioms LTIntRelease.LTInt.P01.Scheme
#print axioms LTIntRelease.LTInt.P01.Scheme.instances
#print axioms LTIntRelease.LTInt.P01.Scheme.graph
-- Paper 68: full.
#print axioms LTIntRelease.LTInt.P01.Scheme.app
#print axioms LTIntRelease.LTInt.P01.scheme_application
-- Paper 69: full.
#print axioms LTIntRelease.LTInt.P01.composeScheme
#print axioms LTIntRelease.LTInt.P01.parameter_scheme_comp
-- Paper 70: partial.
-- Paper 71: full.
#print axioms LTIntRelease.LTInt.P01.jointImage
#print axioms LTIntRelease.LTInt.P01.jointSubstitutions
#print axioms LTIntRelease.LTInt.P01.joint_image_nonempty
-- Paper 72: full.
#print axioms LTIntRelease.LTInt.P01.joint_substitution_image
#print axioms LTIntRelease.LTInt.P01.independent_substitution_product
#print axioms LTIntRelease.LTInt.P01.independent_restricted_product
-- Paper 73: full.
#print axioms LTIntRelease.LTInt.P01.joinOut_global_iff
#print axioms LTIntRelease.LTInt.P01.project_join_interfaces
-- Paper 74: full.
#print axioms LTIntRelease.LTInt.P01.interface_context_invariant
#print axioms LTIntRelease.LTInt.P01.interface_test_complete
#print axioms LTIntRelease.LTInt.P01.repeated_encapsulation
-- Paper 75: full.
#print axioms LTIntRelease.LTInt.P01R.variable_elimination_gen
#print axioms LTIntRelease.LTInt.P01R.variable_elimination
#print axioms LTIntRelease.LTInt.P01R.sumOut_biUnion_prod
#print axioms LTIntRelease.LTInt.P01R.blockSum
#print axioms LTIntRelease.LTInt.P01R.reducedSum
#print axioms LTIntRelease.LTInt.P01R.marginal
-- Paper 76: partial.
#print axioms LTIntRelease.LTInt.P01R.marginal_sufficient
#print axioms LTIntRelease.LTInt.P01R.marginal_necessary
-- Paper 77: full.
#print axioms LTIntRelease.LTInt.P01R.overlap_identity
#print axioms LTIntRelease.LTInt.P01R.overlap_local_factors
-- Paper 78: full.
#print axioms LTIntRelease.LTInt.P01.Level
#print axioms LTIntRelease.LTInt.P01.Generated
#print axioms LTIntRelease.LTInt.P01.ClosedFamily
-- Paper 79: full.
#print axioms LTIntRelease.LTInt.P01.generated_initial
#print axioms LTIntRelease.LTInt.P01.level_step
#print axioms LTIntRelease.LTInt.P01.level_mono
#print axioms LTIntRelease.LTInt.P01.generated_closed
#print axioms LTIntRelease.LTInt.P01.generated_least
#print axioms LTIntRelease.LTInt.P01.generated_induction
-- Paper 80: partial.
#print axioms LTIntRelease.LTInt.P01.Acyclic
#print axioms LTIntRelease.LTInt.P01.RankSpec
#print axioms LTIntRelease.LTInt.P01.PathLength
-- Paper 81: partial.
#print axioms LTIntRelease.LTInt.P01.dependency_order
#print axioms LTIntRelease.LTInt.P01.rank_strict
#print axioms LTIntRelease.LTInt.P01.path_length_bound
#print axioms LTIntRelease.LTInt.P01.rank_attained
#print axioms LTIntRelease.LTInt.P01.rank_longest_path
#print axioms LTIntRelease.LTInt.P01.rank_unique
-- Paper 82: partial.
-- Paper 83: partial.
#print axioms LTIntRelease.LTInt.P01.LanguageInterface
#print axioms LTIntRelease.LTInt.P01.meanings
#print axioms LTIntRelease.LTInt.P01.languageOf
#print axioms LTIntRelease.LTInt.P01.denObj
#print axioms LTIntRelease.LTInt.P01.denRel
#print axioms LTIntRelease.LTInt.P01.TrueAtom
-- Paper 84: full.
#print axioms LTIntRelease.LTInt.P01.IsContext
#print axioms LTIntRelease.LTInt.P01.ContextEquiv
#print axioms LTIntRelease.LTInt.P01.contextEquiv_setoid
#print axioms LTIntRelease.LTInt.P01.frame
-- Paper 85: full.
#print axioms LTIntRelease.LTInt.P01.contextEquiv_strong
#print axioms LTIntRelease.LTInt.P01.contextEquiv_defined
#print axioms LTIntRelease.LTInt.P01.contextEquiv_greatest
#print axioms LTIntRelease.LTInt.P01.quotient_operation_wellDefined
#print axioms LTIntRelease.LTInt.P01.contextEquiv_observe
-- Paper 86: full.
#print axioms LTIntRelease.LTInt.P01.sufficient_iff_kernel
#print axioms LTIntRelease.LTInt.P01.sufficient_factor_exists_unique
#print axioms LTIntRelease.LTInt.P01.factor_surjective
#print axioms LTIntRelease.LTInt.P01.sufficient_card_bound
-- Paper 87: full.
#print axioms LTIntRelease.LTInt.P01.finer_context_equiv
#print axioms LTIntRelease.LTInt.P01.observation_factor_surjective
#print axioms LTIntRelease.LTInt.P01.observation_factor_preserves
#print axioms LTIntRelease.LTInt.P01.observationFactor
-- Paper 88: full.
#print axioms LTIntRelease.LTInt.P01R.IsContextN
#print axioms LTIntRelease.LTInt.P01R.Graded
#print axioms LTIntRelease.LTInt.P01R.GradedRec
-- Paper 89: partial.
#print axioms LTIntRelease.LTInt.P01R.isContext_depth
#print axioms LTIntRelease.LTInt.P01R.isContextN_succ_inv
#print axioms LTIntRelease.LTInt.P01R.isContextN_strict
#print axioms LTIntRelease.LTInt.P01R.graded_none_some
-- Paper 90: full.
#print axioms LTIntRelease.LTInt.P01R.graded_succ_iff
#print axioms LTIntRelease.LTInt.P01R.gradedRec_iff_graded
#print axioms LTIntRelease.LTInt.P01R.contextEquiv_iff_forall_graded
-- Paper 91: full.
#print axioms LTIntRelease.LTInt.P01R.graded_congr
#print axioms LTIntRelease.LTInt.P01R.graded_defined
#print axioms LTIntRelease.LTInt.P01R.graded_congr_defined
-- Paper 92: full.
#print axioms LTIntRelease.LTInt.P01R.stable_forever
#print axioms LTIntRelease.LTInt.P01R.stable_contextEquiv
#print axioms LTIntRelease.LTInt.P01R.kappa_strict
#print axioms LTIntRelease.LTInt.P01R.contextEquiv_iff_graded_bound
#print axioms LTIntRelease.LTInt.P01R.DepthExample.depth_bound_attained
#print axioms LTIntRelease.LTInt.P01R.graded_succ_le
#print axioms LTIntRelease.LTInt.P01R.stableAt_of_some
-- Paper 93: full.
#print axioms LTIntRelease.LTInt.P01R.ContextSystem
#print axioms LTIntRelease.LTInt.P01R.KEquiv
-- Paper 94: full.
#print axioms LTIntRelease.LTInt.P01R.sufficient_iff_elementary
#print axioms LTIntRelease.LTInt.P01R.kEquiv_bounded_iff
#print axioms LTIntRelease.LTInt.P01R.boundedSystem_sufficient
#print axioms LTIntRelease.LTInt.P01R.boundedSystem_finite
-- Paper 95: partial.
#print axioms LTIntRelease.LTInt.P01R.sepSystem_card
#print axioms LTIntRelease.LTInt.P01R.sepSystem_separates
#print axioms LTIntRelease.LTInt.P01R.signature_eq_iff_kEquiv
#print axioms LTIntRelease.LTInt.P01R.signature_eq_iff
-- Paper 96: partial.
#print axioms LTIntRelease.LTInt.P01R.signature
-- Paper 97: partial.
#print axioms LTIntRelease.LTInt.P01.TrueLaw
#print axioms LTIntRelease.LTInt.P01.path_sound
#print axioms LTIntRelease.LTInt.P01.useLaw_sound
-- Paper 98: full.
#print axioms LTIntRelease.LTInt.P01.relComp_intro
#print axioms LTIntRelease.LTInt.P01.relComp_assoc
-- Paper 99: partial.
#print axioms LTIntRelease.LTInt.P01.Law
#print axioms LTIntRelease.LTInt.P01.describeLaw
-- Paper 100: partial.
#print axioms LTIntRelease.LTInt.P01R.cyl
#print axioms LTIntRelease.LTInt.P01R.cylP
#print axioms LTIntRelease.LTInt.P01R.contP
#print axioms LTIntRelease.LTInt.P01R.PosPrefix
-- Paper 101: partial.
#print axioms LTIntRelease.LTInt.P01R.prefixStep
-- Paper 102: partial.
#print axioms LTIntRelease.LTInt.P01R.push
#print axioms LTIntRelease.LTInt.P01R.push_comp
#print axioms LTIntRelease.LTInt.P01R.push_eq_of_finer
-- Paper 103: partial.
#print axioms LTIntRelease.LTInt.P01R.condP
#print axioms LTIntRelease.LTInt.P01R.resMass
-- Paper 104: full.
#print axioms LTIntRelease.LTInt.P01R.refine_law
#print axioms LTIntRelease.LTInt.P01R.refine_horizon
#print axioms LTIntRelease.LTInt.P01R.genProb_eq
#print axioms LTIntRelease.LTInt.P01R.genProb_prefix
-- Paper 105: partial.
#print axioms LTIntRelease.LTInt.P01R.DependsOn
#print axioms LTIntRelease.LTInt.P01R.sumOut
-- Paper 106: full.
#print axioms LTIntRelease.LTInt.P01R.block_factorization
#print axioms LTIntRelease.LTInt.P01R.block_continuation_law
-- Paper 107: full.
#print axioms LTIntRelease.LTInt.P01R.block_composition
#print axioms LTIntRelease.LTInt.P01R.constructor_mass
-- Paper 108: partial.
#print axioms LTIntRelease.LTInt.P01R.fragOp
#print axioms LTIntRelease.LTInt.P01R.tot
-- Paper 109: full.
#print axioms LTIntRelease.LTInt.P01R.fragOp_comp
#print axioms LTIntRelease.LTInt.P01R.fragOp_projective
#print axioms LTIntRelease.LTInt.P01R.projective_sum_undefined
-- Paper 110: full.
#print axioms LTIntRelease.LTInt.P01R.graphMat
#print axioms LTIntRelease.LTInt.P01R.massAct
-- Paper 111: full.
#print axioms LTIntRelease.LTInt.P01R.massAct_point
#print axioms LTIntRelease.LTInt.P01R.massAct_total
#print axioms LTIntRelease.LTInt.P01R.massAct_comp
#print axioms LTIntRelease.LTInt.P01R.massActBool
#print axioms LTIntRelease.LTInt.P01R.massActBool_spec
#print axioms LTIntRelease.LTInt.P01R.massAct_indep
-- Paper 112: partial.
#print axioms LTIntRelease.LTInt.P01R.Mass
#print axioms LTIntRelease.LTInt.P01R.massObs
#print axioms LTIntRelease.LTInt.P01R.scaleMass
#print axioms LTIntRelease.LTInt.P01R.Homogeneous
#print axioms LTIntRelease.LTInt.P01R.kernel_homogeneous
#print axioms LTIntRelease.LTInt.P01R.likelihood_homogeneous
#print axioms LTIntRelease.LTInt.P01R.multilinear_homogeneous
-- Paper 113: full.
#print axioms LTIntRelease.LTInt.P01R.mass_congruence_homogeneous
#print axioms LTIntRelease.LTInt.P01R.sum_separates
#print axioms LTIntRelease.LTInt.P01R.mass_congruence_sum
-- Paper 114: full.
-- Paper 115: partial.
#print axioms LTIntRelease.LTInt.P01R.fragOp_identification
#print axioms LTIntRelease.LTInt.P01R.fragOp_identification_finite
#print axioms LTIntRelease.LTInt.P01R.rowSums_not_identified
-- Paper 116: partial.
#print axioms LTIntRelease.LTInt.P01R.predictive_factor_iff
-- Paper 117: full.
#print axioms LTIntRelease.LTInt.P01R.predictive_factor_unique
#print axioms LTIntRelease.LTInt.P01R.predictive_factor_card
#print axioms LTIntRelease.LTInt.P01R.predictive_factor_entropy
-- Paper 118: partial.
#print axioms LTIntRelease.LTInt.P01R.attr_sub_ctx
#print axioms LTIntRelease.LTInt.P01R.ctx_sub_law
#print axioms LTIntRelease.LTInt.P01R.law_sub_ctx
#print axioms LTIntRelease.LTInt.P01R.three_equiv_incomparable
-- Paper 119: partial.
#print axioms LTIntRelease.LTInt.P01R.linear_identifiability
#print axioms LTIntRelease.LTInt.P01R.pinvV_left_inv
#print axioms LTIntRelease.LTInt.P01R.norm_pinvV_le
#print axioms LTIntRelease.LTInt.P01R.pinvV_least_squares
#print axioms LTIntRelease.LTInt.P01R.pinvV
-- Paper 120: partial.
#print axioms LTIntRelease.LTInt.P01R.possTypes
#print axioms LTIntRelease.LTInt.P01R.admFill
#print axioms LTIntRelease.LTInt.P01R.featSupp
#print axioms LTIntRelease.LTInt.P01R.typeMass
#print axioms LTIntRelease.LTInt.P01R.postType
#print axioms LTIntRelease.LTInt.P01R.condLaw
#print axioms LTIntRelease.LTInt.P01R.typeMass_eq_sum
-- Paper 121: partial.
#print axioms LTIntRelease.LTInt.P01R.admFill_strict_example
-- Paper 122: partial.
#print axioms LTIntRelease.LTInt.P01R.resMass_mono
#print axioms LTIntRelease.LTInt.P01R.possTypes_mono
#print axioms LTIntRelease.LTInt.P01R.admFill_mono
#print axioms LTIntRelease.LTInt.P01R.featSupp_mono
#print axioms LTIntRelease.LTInt.P01R.exact_type_persists
#print axioms LTIntRelease.LTInt.P01R.cyl_append_subset
#print axioms LTIntRelease.LTInt.P01R.future_mixture
#print axioms LTIntRelease.LTInt.P01R.refine_restrict
#print axioms LTIntRelease.LTInt.P01R.refine_bayes
#print axioms LTIntRelease.LTInt.P01R.future_close
-- Paper 123: full.
#print axioms LTIntRelease.LTInt.P01R.early_recognition_stable
-- Paper 124: full.
#print axioms LTIntRelease.LTInt.P01R.type_tests_close
#print axioms LTIntRelease.LTInt.P01R.type_tests_unique
-- Paper 125: partial.
#print axioms LTIntRelease.LTInt.P01R.late_contrast
#print axioms LTIntRelease.LTInt.P01R.late_contrast_exists
#print axioms LTIntRelease.LTInt.P01R.late_contrast_exists_late
-- Paper 126: full.
-- Paper 127: partial.
#print axioms LTIntRelease.LTInt.P01R.cylP_sum_next
#print axioms LTIntRelease.LTInt.P01R.cylP_mono
-- Paper 128: partial.
#print axioms LTIntRelease.LTInt.P01R.ladderUnit
#print axioms LTIntRelease.LTInt.P01R.nestingMultiplicity
#print axioms LTIntRelease.LTInt.P01R.ladderTruncate
-- Paper 129: partial.
#print axioms LTIntRelease.LTInt.P01R.ladder_mass_marginal
#print axioms LTIntRelease.LTInt.P01R.ladder_mass_lower_ge
#print axioms LTIntRelease.LTInt.P01R.ladder_truncate
-- Paper 130: partial.
#print axioms LTIntRelease.LTInt.P01R.positiveRefinements
-- Paper 131: partial.
#print axioms LTIntRelease.LTInt.P01R.refinements_mono
#print axioms LTIntRelease.LTInt.P01R.refinements_count_le
#print axioms LTIntRelease.LTInt.P01R.ladder_conditional_factor
-- Paper 132: full.
#print axioms LTIntRelease.LTInt.P01R.next_mixture
-- Paper 133: partial.
#print axioms LTIntRelease.LTInt.P01R.interpretation
#print axioms LTIntRelease.LTInt.P01R.interpreted
#print axioms LTIntRelease.LTInt.P01R.interpreted_sum
#print axioms LTIntRelease.LTInt.P04.interpretation_joint_marginal
#print axioms LTIntRelease.LTInt.P04.interpretation_normalized
#print axioms LTIntRelease.LTInt.P04.interpretation_nonneg
-- Paper 134: partial.
#print axioms LTIntRelease.LTInt.P01R.dmax_close
#print axioms LTIntRelease.LTInt.P01R.classes_recovered
#print axioms LTIntRelease.LTInt.P01R.classes_threshold_sharp
-- Paper 135: partial.
#print axioms LTIntRelease.LTInt.P01R.InVU
#print axioms LTIntRelease.LTInt.P01R.InVV
#print axioms LTIntRelease.LTInt.P01R.InH0
#print axioms LTIntRelease.LTInt.P01R.H0sub
#print axioms LTIntRelease.LTInt.P01R.Centered
#print axioms LTIntRelease.LTInt.P01R.ip
#print axioms LTIntRelease.LTInt.P01R.IsHES
#print axioms LTIntRelease.LTInt.P01R.IsDegree
#print axioms LTIntRelease.LTInt.P01R.hes_unique
-- Paper 136: partial.
#print axioms LTIntRelease.LTInt.P01R.contrast_iff_cond
#print axioms LTIntRelease.LTInt.P01R.contrast_pythagoras
#print axioms LTIntRelease.LTInt.P01R.contrast_best_additive
#print axioms LTIntRelease.LTInt.P01R.decomp_independent
#print axioms LTIntRelease.LTInt.P01R.finrank_H0
#print axioms LTIntRelease.LTInt.P01R.decomp_exists
#print axioms LTIntRelease.LTInt.P01R.VU_orth_VV
#print axioms LTIntRelease.LTInt.P01R.order_degree_independent
-- Paper 137: partial.
-- Paper 138: full.
#print axioms LTIntRelease.LTInt.P01R.cmi
-- Paper 139: full.
#print axioms LTIntRelease.LTInt.P01R.cmi_nonneg
#print axioms LTIntRelease.LTInt.P01R.cmi_eq_zero_iff
#print axioms LTIntRelease.LTInt.P01R.cmi_data_processing
#print axioms LTIntRelease.LTInt.P01R.cmi_chain
#print axioms LTIntRelease.LTInt.P01R.demand_zero_of_kernel
#print axioms LTIntRelease.LTInt.P01R.cmi_eq_zero_of_fun
-- Paper 140: partial.
#print axioms LTIntRelease.LTInt.P01R.Distinguishes
#print axioms LTIntRelease.LTInt.P01R.Demanded
#print axioms LTIntRelease.LTInt.P01R.fullsig_functional_complete
-- Paper 141: partial.
#print axioms LTIntRelease.LTInt.P01R.separating_system
#print axioms LTIntRelease.LTInt.P01R.results_determined
-- Paper 142: partial.
#print axioms LTIntRelease.LTInt.P01.Rule
#print axioms LTIntRelease.LTInt.P01.Derives
#print axioms LTIntRelease.LTInt.P01.DerivesSeq
#print axioms LTIntRelease.LTInt.P01.denRel_relOfWord
#print axioms LTIntRelease.LTInt.P01.append_denote
#print axioms LTIntRelease.LTInt.P01.conj_true_iff
#print axioms LTIntRelease.LTInt.P01.trueNamed_iff
-- Paper 143: partial.
#print axioms LTIntRelease.LTInt.P01.finite_bounded_list
#print axioms LTIntRelease.LTInt.P01.finite_word
#print axioms LTIntRelease.LTInt.P01.finite_long_word
#print axioms LTIntRelease.LTInt.P01.finite_obj
#print axioms LTIntRelease.LTInt.P01.finite_rel
#print axioms LTIntRelease.LTInt.P01.finite_atom
#print axioms LTIntRelease.LTInt.P01.finite_conj
#print axioms LTIntRelease.LTInt.P01.finite_semantic_carriers
#print axioms LTIntRelease.LTInt.P01.finite_bounded_strings
#print axioms LTIntRelease.LTInt.P01.rule_rhs_bound
-- Paper 144: partial.
#print axioms LTIntRelease.LTInt.P01.canonNP_length
#print axioms LTIntRelease.LTInt.P01.canonNP_bound
#print axioms LTIntRelease.LTInt.P01.canonWord_length_bound
#print axioms LTIntRelease.LTInt.P01.canonRel_bound
#print axioms LTIntRelease.LTInt.P01.canonProp_bound
#print axioms LTIntRelease.LTInt.P01.canonLaw_bound
#print axioms LTIntRelease.LTInt.P01.canonConjList_bound
#print axioms LTIntRelease.LTInt.P01.bound_333
-- Paper 145: partial.
#print axioms LTIntRelease.LTInt.P01.wordDen_append
#print axioms LTIntRelease.LTInt.P01.relword_comp_denote
#print axioms LTIntRelease.LTInt.P01.describeLaw_typed
#print axioms LTIntRelease.LTInt.P01.appendObj
#print axioms LTIntRelease.LTInt.P01.relCompPartial
#print axioms LTIntRelease.LTInt.P01.singletonConj
#print axioms LTIntRelease.LTInt.P01.joinConj
#print axioms LTIntRelease.LTInt.P01.path
#print axioms LTIntRelease.LTInt.P01.useLaw
-- Paper 146: not formalized.
-- Paper 147: not formalized.
-- Paper 148: not formalized.
-- Paper 149: not formalized.
-- Paper 150: partial.
#print axioms LTIntRelease.LTInt.P01R.fullsig_answer
#print axioms LTIntRelease.LTInt.P01R.fullsig_val_determined
#print axioms LTIntRelease.LTInt.P01R.fullsig_demanded
#print axioms LTIntRelease.LTInt.P01R.textSig_injective
#print axioms LTIntRelease.LTInt.P01R.td_type_unique
#print axioms LTIntRelease.LTInt.P01R.td_heq
#print axioms LTIntRelease.LTInt.P01R.term_decomp_unique
#print axioms LTIntRelease.LTInt.P01R.deriv_unique
-- Paper 151: not formalized.
-- Paper 152: not formalized.
-- Paper 153: partial.
#print axioms LTIntRelease.LTInt.P03.fiberAlgebra
#print axioms LTIntRelease.LTInt.P03.fiberFunctionEquiv
#print axioms LTIntRelease.LTInt.P03.coefficientTable_range_eq_span
#print axioms LTIntRelease.LTInt.P03.affineAugmented_range_eq
#print axioms LTIntRelease.LTInt.P03.SameFibers
#print axioms LTIntRelease.LTInt.P03.fiberSpace
#print axioms LTIntRelease.LTInt.P03.coordinates
#print axioms LTIntRelease.LTInt.P03.affineSpace
-- Paper 154: partial.
#print axioms LTIntRelease.LTInt.P03.dependentFlag_iff_steps
#print axioms LTIntRelease.LTInt.P03.triangular_transport_complete
#print axioms LTIntRelease.LTInt.P03.state_table_causal_complete
#print axioms LTIntRelease.LTInt.P03.augmented_prefix_preserves_constant
#print axioms LTIntRelease.LTInt.P03.augmented_transport_affine
-- Paper 155: full.
#print axioms LTIntRelease.LTInt.P03.fiberAlgebra_eq_adjoin
#print axioms LTIntRelease.LTInt.P03.fiberAlgebra_eq_affineAdjoin
#print axioms LTIntRelease.LTInt.P03.primitiveFiberIdempotent_iff
#print axioms LTIntRelease.LTInt.P03.fiberSpace_finrank
#print axioms LTIntRelease.LTInt.P03.affineSpace_finrank_bounds
#print axioms LTIntRelease.LTInt.P03.affinePrefix_growth
-- Paper 156: full.
#print axioms LTIntRelease.LTInt.P03.rangeEquiv_iff
#print axioms LTIntRelease.LTInt.P03.fiber_eq_iff
#print axioms LTIntRelease.LTInt.P03.prefix_range_equiv_complete
-- Paper 157: not formalized.
-- Paper 158: full.
#print axioms LTIntRelease.LTInt.P03.reader_iff
-- Paper 159: full.
#print axioms LTIntRelease.LTInt.P03.joint_reader_flags
#print axioms LTIntRelease.LTInt.P03.linear_range_equiv_of_ker
#print axioms LTIntRelease.LTInt.P03.extend_reader_equiv
#print axioms LTIntRelease.LTInt.P03.joint_flag_complete
-- Paper 160: full.
#print axioms LTIntRelease.LTInt.P03.relativeFlag_transition
-- Paper 161: partial.
#print axioms LTIntRelease.LTInt.P03.relative_flag_transport
#print axioms LTIntRelease.LTInt.P03.relativeFlag_transition_apply
#print axioms LTIntRelease.LTInt.P03.relativeFlag_transition_comp
#print axioms LTIntRelease.LTInt.P03.relativeFlag_kernel_cokernel
#print axioms LTIntRelease.LTInt.P03.relativeFlag_rank_balance
-- Paper 162: partial.
#print axioms LTIntRelease.LTInt.P03.equal_range_transport
-- Paper 163: not formalized.
-- Paper 164: partial.
#print axioms LTIntRelease.LTInt.P03.shared_channel_position_complete
-- Paper 165: not formalized.
-- Paper 166: partial.
#print axioms LTIntRelease.LTInt.P03.anchorShear_comp
#print axioms LTIntRelease.LTInt.P03.anchorShear_inverse
#print axioms LTIntRelease.LTInt.P03.joint_shift_orbit
#print axioms LTIntRelease.LTInt.P03.anchorShift_projected_complete
#print axioms LTIntRelease.LTInt.P03.anchorShift_preserves_observation
#print axioms LTIntRelease.LTInt.P03R.shear_comp
#print axioms LTIntRelease.LTInt.P03R.shear_orbit_iff
#print axioms LTIntRelease.LTInt.P03R.exists_comp_iff_ker_le
-- Paper 167: partial.
#print axioms LTIntRelease.LTInt.P03.nonlinear_anchor_affine_rank_change
#print axioms LTIntRelease.LTInt.P03.three_point_nonaffine
#print axioms LTIntRelease.LTInt.P03.nonlinear_three_points
-- Paper 168: partial.
#print axioms LTIntRelease.LTInt.P03.readerForgotten_not_transitive
#print axioms LTIntRelease.LTInt.P03.outer_product_minor
#print axioms LTIntRelease.LTInt.P03.single_reader_rank_obstruction
-- Paper 169: partial.
#print axioms LTIntRelease.LTInt.P03.causal_saturation_eq
#print axioms LTIntRelease.LTInt.P03.translation_conjugate
#print axioms LTIntRelease.LTInt.P03.squareZeroStep_comp
#print axioms LTIntRelease.LTInt.P03.squareZeroStep_inverse
-- Paper 170: not formalized.
-- Paper 171: full.
#print axioms LTIntRelease.LTInt.P03.continuous_constant_on_closure
-- Paper 172: partial.
#print axioms LTIntRelease.LTInt.P03.quotient_homeomorph_iff
#print axioms LTIntRelease.LTInt.P03.quotient_homeomorph_unique
#print axioms LTIntRelease.LTInt.P03.prefix_full_diagram_complete
#print axioms LTIntRelease.LTInt.P03.full_diagram_cancel
#print axioms LTIntRelease.LTInt.P03.flow_fiber_diagram_complete
-- Paper 173: not formalized.
-- Paper 174: not formalized.
-- Paper 175: not formalized.
-- Paper 176: partial.
#print axioms LTIntRelease.LTInt.P03.mutual_factor_inverse
#print axioms LTIntRelease.LTInt.P03.regular_mutual_factor_complete
-- Paper 177: not formalized.
-- Paper 178: partial.
#print axioms LTIntRelease.LTInt.P03.fiberIdeal_filtration
-- Paper 179: partial.
#print axioms LTIntRelease.LTInt.P03.fiber_ideal_transport
#print axioms LTIntRelease.LTInt.P03.cubic_ninth_ideals_ne
#print axioms LTIntRelease.LTInt.P03.intrinsic_second_transport
-- Paper 180: partial.
#print axioms LTIntRelease.LTInt.P03.parameter_lift_cocycle
#print axioms LTIntRelease.LTInt.P03.parameter_lift_continuous
-- Paper 181: full.
#print axioms LTIntRelease.LTInt.P03.finite_constraint_span
#print axioms LTIntRelease.LTInt.P03.constraint_kernel_eq
#print axioms LTIntRelease.LTInt.P03.finite_independent_constraints
-- Paper 182: partial.
#print axioms LTIntRelease.LTInt.P03.velocity_factors_iff
-- Paper 183: full.
#print axioms LTIntRelease.LTInt.P03.relativeResidual_complete
#print axioms LTIntRelease.LTInt.P03.relativeResidual_finrank
#print axioms LTIntRelease.LTInt.P03.affineResidual_finrank
-- Paper 184: partial.
#print axioms LTIntRelease.LTInt.P03.relative_zero_iff
#print axioms LTIntRelease.LTInt.P03.relative_nonzero_iff
#print axioms LTIntRelease.LTInt.P03.contrast_kernel
#print axioms LTIntRelease.LTInt.P03.quotientImage_complete
-- Paper 185: partial.
#print axioms LTIntRelease.LTInt.P03R.contrastL
#print axioms LTIntRelease.LTInt.P03R.contrastL_eq_zero_iff
#print axioms LTIntRelease.LTInt.P03R.contrastL_const
-- Paper 186: partial.
#print axioms LTIntRelease.LTInt.P03.injective_fiber_comparison
#print axioms LTIntRelease.LTInt.P03.flag_iff_steps
-- Paper 187: partial.
#print axioms LTIntRelease.LTInt.P03.rankOneResidual_zero
#print axioms LTIntRelease.LTInt.P03.rankOneResidual_collapse
#print axioms LTIntRelease.LTInt.P03.collapse_no_left_inverse
#print axioms LTIntRelease.LTInt.P03.opposite_block_order_same_terminal
#print axioms LTIntRelease.LTInt.P03.residual_collision_witness
#print axioms LTIntRelease.LTInt.P03.witness_zero
#print axioms LTIntRelease.LTInt.P03.witness_e1
#print axioms LTIntRelease.LTInt.P03.witness_e2
#print axioms LTIntRelease.LTInt.P03.witness_no_reversible
-- Paper 188: partial.
#print axioms LTIntRelease.LTInt.P03R.contrast_readings_finrank_le
-- Paper 189: not formalized.
-- Paper 190: not formalized.
-- Paper 191: not formalized.
-- Paper 192: full.
#print axioms LTIntRelease.LTInt.P03R.rmsNorm
#print axioms LTIntRelease.LTInt.P03R.rmsNorm_stabilizer
#print axioms LTIntRelease.LTInt.P03R.rmsNorm_isometry
#print axioms LTIntRelease.LTInt.P03R.rmsNorm_eq_zero_iff
-- Paper 193: not formalized.
-- Paper 194: partial.
-- Paper 195: full.
#print axioms LTIntRelease.LTInt.P03.operationalCommonSetoid
-- Paper 196: full.
#print axioms LTIntRelease.LTInt.P03.fiber_le_iff
#print axioms LTIntRelease.LTInt.P03.operationalCommon_surjective
#print axioms LTIntRelease.LTInt.P03.operationalCommon_fibers
#print axioms LTIntRelease.LTInt.P03.operationalCommon_kernel_iff
#print axioms LTIntRelease.LTInt.P03.operationalCommon_universal
#print axioms LTIntRelease.LTInt.P03.operationalCommon_space
#print axioms LTIntRelease.LTInt.P03.operationalCommon_algebra
#print axioms LTIntRelease.LTInt.P03.operationalCommon
-- Paper 197: partial.
#print axioms LTIntRelease.LTInt.P03.operationalCommon_finrank
#print axioms LTIntRelease.LTInt.P03.operationalCandidate_kernel
-- Paper 198: partial.
-- Paper 199: partial.
#print axioms LTIntRelease.LTInt.P03.operationalJoint_kernel
#print axioms LTIntRelease.LTInt.P03.operationalJoint_space
-- Paper 200: partial.
#print axioms LTIntRelease.LTInt.P02.joint_fiber_iff
-- Paper 201: full.
#print axioms LTIntRelease.LTInt.P03.operationalCarrier_interval
-- Paper 202: partial.
#print axioms LTIntRelease.LTInt.P03.operationalCarrier_realization
#print axioms LTIntRelease.LTInt.P03.operationalCoalition_coverage
-- Paper 203: partial.
#print axioms LTIntRelease.LTInt.P02.factorEquiv
#print axioms LTIntRelease.LTInt.P03.operationalSaturation_iff
-- Paper 204: partial.
#print axioms LTIntRelease.LTInt.P02.linear_fiber_iff
#print axioms LTIntRelease.LTInt.P02.affine_fiber_iff
#print axioms LTIntRelease.LTInt.P02.react_pair_iff
#print axioms LTIntRelease.LTInt.P02.fixed_other_visible
#print axioms LTIntRelease.LTInt.P02.sum_visible
#print axioms LTIntRelease.LTInt.P03.operationalSum_fiber
#print axioms LTIntRelease.LTInt.P03.operationalBilinear_difference
#print axioms LTIntRelease.LTInt.P03.operationalCommon_loss
-- Paper 205: partial.
#print axioms LTIntRelease.LTInt.P03.tied_affine_family_iff
-- Paper 206: partial.
#print axioms LTIntRelease.LTInt.P01.collision_no_decoder
-- Paper 207: full.
#print axioms LTIntRelease.LTInt.P01.LiftRel
#print axioms LTIntRelease.LTInt.P03.operationalPartial_descend
#print axioms LTIntRelease.LTInt.P03.restrictedCongruence_iff
-- Paper 208: partial.
#print axioms LTIntRelease.LTInt.P03.prefix_agreement
-- Paper 209: partial.
#print axioms LTIntRelease.LTInt.P01.replaceArg_same
#print axioms LTIntRelease.LTInt.P01.replaceArg_other
-- Paper 210: partial.
-- Paper 211: partial.
-- Paper 212: partial.
#print axioms LTIntRelease.LTInt.P03.ensembleOutputClass
#print axioms LTIntRelease.LTInt.P03.ensembleComp
#print axioms LTIntRelease.LTInt.P03.ensembleId
-- Paper 213: partial.
#print axioms LTIntRelease.LTInt.P03.ensembleDescent_iff
#print axioms LTIntRelease.LTInt.P03.ensembleOption_spec
#print axioms LTIntRelease.LTInt.P03.ensembleComp_outputs
#print axioms LTIntRelease.LTInt.P03.ensembleComp_stable
#print axioms LTIntRelease.LTInt.P03.ensembleComp_single
#print axioms LTIntRelease.LTInt.P03.ensembleProjected_comp
-- Paper 214: partial.
#print axioms LTIntRelease.LTInt.P03.ensembleRefine_equivalence
#print axioms LTIntRelease.LTInt.P03.ensembleRefine_mono
#print axioms LTIntRelease.LTInt.P03.ensembleRefinement_descending
#print axioms LTIntRelease.LTInt.P03.ensembleRefinement_greatest
#print axioms LTIntRelease.LTInt.P03.ensembleRefinement_fixed
-- Paper 215: partial.
#print axioms LTIntRelease.LTInt.P03.ensembleKernelLumps
#print axioms LTIntRelease.LTInt.P03.ensemblePush_eq_interpreted
#print axioms LTIntRelease.LTInt.P03.ensembleKernel_action_iff
#print axioms LTIntRelease.LTInt.P03.ensembleInterpreted_comp
-- Paper 216: not formalized.
-- Paper 217: partial.
#print axioms LTIntRelease.LTInt.P03.probe_criterion
#print axioms LTIntRelease.LTInt.P03.quotientImage_zero_iff
-- Paper 218: not formalized.
-- Paper 219: partial.
#print axioms LTIntRelease.LTInt.P03.operationalBirth_zero_iff
-- Paper 220: partial.
-- Paper 221: not formalized.
-- Paper 222: not formalized.
-- Paper 223: partial.
#print axioms LTIntRelease.LTInt.P03.operationalSupport_disjoint_iff
-- Paper 224: partial.
-- Paper 225: not formalized.
-- Paper 226: not formalized.
-- Paper 227: not formalized.
-- Paper 228: partial.
#print axioms LTIntRelease.LTInt.P03.operationalDefect_telescope
-- Paper 229: partial.
#print axioms LTIntRelease.LTInt.P03.reader_response_transport
-- Paper 230: not formalized.
-- Paper 231: partial.
#print axioms LTIntRelease.LTInt.P03.operationalGap_preserves
-- Paper 232: partial.
-- Paper 233: partial.
-- Paper 234: partial.
-- Paper 235: partial.
#print axioms LTIntRelease.LTInt.P03.operationalPair_square_bound
-- Paper 236: partial.
#print axioms LTIntRelease.LTInt.P03.projected_removal_exact
#print axioms LTIntRelease.LTInt.P03.operationalSuffix_distance
-- Paper 237: not formalized.
-- Paper 238: partial.
-- Paper 239: partial.
#print axioms LTIntRelease.LTInt.P01.StrongCongruence
#print axioms LTIntRelease.LTInt.P01.generalize
#print axioms LTIntRelease.LTInt.P01.gen_mem
#print axioms LTIntRelease.LTInt.P03.operationalExtension_old
#print axioms LTIntRelease.LTInt.P03.operationalExtension_least
#print axioms LTIntRelease.LTInt.P03.operationalExtension_iff
#print axioms LTIntRelease.LTInt.P03.restrictedClosure_contains
#print axioms LTIntRelease.LTInt.P03.restrictedClosure_positive
#print axioms LTIntRelease.LTInt.P03.restrictedClosure_least
#print axioms LTIntRelease.LTInt.P03.restrictedClosure_feasible_iff
#print axioms LTIntRelease.LTInt.P03.operationalExtensionSetoid
#print axioms LTIntRelease.LTInt.P03.restrictedPositiveCongruence
#print axioms LTIntRelease.LTInt.P03.restrictedDefinedness
#print axioms LTIntRelease.LTInt.P03.restrictedPositiveClosure
-- Paper 240: partial.
#print axioms LTIntRelease.LTInt.P03.operationalResponse_determined_iff
-- Paper 241: partial.
#print axioms LTIntRelease.LTInt.P03.operationalMixed_affine_zero
-- Paper 242: not formalized.
-- Paper 243: partial.
#print axioms LTIntRelease.LTInt.P03.operationalMixed_tangent_difference
-- Paper 244: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.support
#print axioms LTIntRelease.LTInt.P03.Suffix.Reads
#print axioms LTIntRelease.LTInt.P03.Suffix.support_iff
-- Paper 245: full.
#print axioms LTIntRelease.LTInt.P03.Suffix.overlap
#print axioms LTIntRelease.LTInt.P03.Suffix.component
#print axioms LTIntRelease.LTInt.P03.Suffix.posterior
#print axioms LTIntRelease.LTInt.P03.Suffix.decode_iff
#print axioms LTIntRelease.LTInt.P03.Suffix.component_iff
#print axioms LTIntRelease.LTInt.P03.Suffix.component_decoder
#print axioms LTIntRelease.LTInt.P03.Suffix.component_universal
#print axioms LTIntRelease.LTInt.P03.Suffix.posterior_overlap
-- Paper 246: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.readable_scalar
#print axioms LTIntRelease.LTInt.P03.Suffix.readable_card
#print axioms LTIntRelease.LTInt.P03.Suffix.candidate_kernel
#print axioms LTIntRelease.LTInt.P03.Suffix.difference
#print axioms LTIntRelease.LTInt.P03.Suffix.difference_kernel
#print axioms LTIntRelease.LTInt.P03.Suffix.dimension
#print axioms LTIntRelease.LTInt.P03.Suffix.required_bound
-- Paper 247: full.
#print axioms LTIntRelease.LTInt.P03.Suffix.Separate
#print axioms LTIntRelease.LTInt.P03.Suffix.code_iff
-- Paper 248: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.optimum
-- Paper 249: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.table_iff
-- Paper 250: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.refine
#print axioms LTIntRelease.LTInt.P03.Suffix.radius_iff
-- Paper 251: partial.
-- Paper 252: partial.
#print axioms LTIntRelease.LTInt.P03.Suffix.low
#print axioms LTIntRelease.LTInt.P03.Suffix.middle
#print axioms LTIntRelease.LTInt.P03.Suffix.high
#print axioms LTIntRelease.LTInt.P03.Suffix.threshold_decode
-- Paper 253: partial.
-- Paper 254: partial.
#print axioms LTIntRelease.LTInt.P04.crossEntropy
#print axioms LTIntRelease.LTInt.P04.entropy
#print axioms LTIntRelease.LTInt.P04.excess_eq_KL
#print axioms LTIntRelease.LTInt.P04.risk_regroup
#print axioms LTIntRelease.LTInt.P04.expected_length_regroup
#print axioms LTIntRelease.LTInt.P04.textRisk_by_prefix
#print axioms LTIntRelease.LTInt.P04.actual_expected_length
#print axioms LTIntRelease.LTInt.P04.prefixExcess_bridge
#print axioms LTIntRelease.LTInt.P04.prefixExcess
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.weightedExcess_eq
-- Paper 255: partial.
#print axioms LTIntRelease.LTInt.P04.naturalNext_mass
#print axioms LTIntRelease.LTInt.P04.naturalNext_sum
-- Paper 256: full.
#print axioms LTIntRelease.LTInt.P04.gradientStep
#print axioms LTIntRelease.LTInt.P04.weighted_risk_derivative
-- Paper 257: partial.
-- Paper 258: full.
#print axioms LTIntRelease.LTInt.P04.gradient_descent_step
#print axioms LTIntRelease.LTInt.P04.descent_sum_bound
#print axioms LTIntRelease.LTInt.P04.descent_squared_gradient_summable
#print axioms LTIntRelease.LTInt.P04.descent_squared_gradient_tends_zero
#print axioms LTIntRelease.LTInt.P04.limit_stationary
-- Paper 259: partial.
#print axioms LTIntRelease.LTInt.P04.Trained
#print axioms LTIntRelease.LTInt.P04.local_min_stationary
-- Paper 260: partial.
#print axioms LTIntRelease.LTInt.P04.continuationTree_valid
#print axioms LTIntRelease.LTInt.P04.continuationTree_leaf_mass
#print axioms LTIntRelease.LTInt.P04.stoppedContinuation_terminal
#print axioms LTIntRelease.LTInt.P04.natural_stopped_continuation
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.leafWord_injective
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.leafQ
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.leafWord
-- Paper 261: partial.
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.leafQ_sum
-- Paper 262: partial.
#print axioms LTIntRelease.LTInt.P04.finiteKL
#print axioms LTIntRelease.LTInt.P04.finite_pinsker
#print axioms LTIntRelease.LTInt.P04.ContinuationTree.terminal_KL_chain
#print axioms LTIntRelease.LTInt.P04.actual_ladder_bound
#print axioms LTIntRelease.LTInt.P04.natural_ladder_interpretation
#print axioms LTIntRelease.LTInt.P04.semantic_ladder_bound
-- Paper 263: not formalized.
-- Paper 264: partial.
#print axioms LTIntRelease.LTInt.P04.cutLogSum
#print axioms LTIntRelease.LTInt.P04.finiteKL_split
#print axioms LTIntRelease.LTInt.P04.finiteKL_nonnegative
#print axioms LTIntRelease.LTInt.P04.finiteKL_weighted_compensation
#print axioms LTIntRelease.LTInt.P04.cutLogSum_eq_finiteKL
-- Paper 265: partial.
#print axioms LTIntRelease.LTInt.P04.posterior_pair_bound
#print axioms LTIntRelease.LTInt.P04.posterior_error_le
#print axioms LTIntRelease.LTInt.P04.posterior_risk_lower
#print axioms LTIntRelease.LTInt.P04.fano_input_cap
-- Paper 266: partial.
-- Paper 267: partial.
#print axioms LTIntRelease.LTInt.P05.weighted_variance_split
#print axioms LTIntRelease.LTInt.P05.pairRMS_center
-- Paper 268: partial.
-- Paper 269: not formalized.
-- Paper 270: partial.
-- Paper 271: partial.
-- Paper 272: partial.
-- Paper 273: partial.
#print axioms LTIntRelease.LTInt.P04.collision_metric_numerator
#print axioms LTIntRelease.LTInt.P04.collision_metric_distance
#print axioms LTIntRelease.LTInt.P04.common_response_price
-- Paper 274: full.
#print axioms LTIntRelease.LTInt.P04.collision_reads
#print axioms LTIntRelease.LTInt.P04.exact_collision_classes
-- Paper 275: partial.
#print axioms LTIntRelease.LTInt.P04.actual_pair_separation
-- Paper 276: partial.
-- Paper 277: not formalized.
-- Paper 278: partial.
#print axioms LTIntRelease.LTInt.P04.directedUse_eq_inner
#print axioms LTIntRelease.LTInt.P04.directedUse_self
#print axioms LTIntRelease.LTInt.P04.directedUse_lower
#print axioms LTIntRelease.LTInt.P04.t171_projected_budget
#print axioms LTIntRelease.LTInt.P04.cut_budget_E236
-- Paper 279: not formalized.
-- Paper 280: not formalized.
-- Paper 281: partial.
#print axioms LTIntRelease.LTInt.P04.projected_target_lower
#print axioms LTIntRelease.LTInt.P04.projected_remainder_bound
#print axioms LTIntRelease.LTInt.P04.component_norm_lower
#print axioms LTIntRelease.LTInt.P04.directional_form_positive
#print axioms LTIntRelease.LTInt.P04.spectral_factor_injective
-- Paper 282: partial.
#print axioms LTIntRelease.LTInt.P04.cut_budget_E228
-- Paper 283: partial.
-- Paper 284: not formalized.
-- Paper 285: partial.
#print axioms LTIntRelease.LTInt.P05.KL_insert_intermediate
#print axioms LTIntRelease.LTInt.P05.lower_factor_risk_gap
-- Paper 286: partial.
-- Paper 287: partial.
-- Paper 288: partial.
#print axioms LTIntRelease.LTInt.P04.spectral_factor_lower
-- Paper 289: partial.
-- Paper 290: partial.
-- Paper 291: not formalized.
-- Paper 292: not formalized.
-- Paper 293: not formalized.
-- Paper 294: partial.
#print axioms LTIntRelease.LTInt.P04.gram_exact_fit
#print axioms LTIntRelease.LTInt.P04.gram_variation_surjective
-- Paper 295: partial.
#print axioms LTIntRelease.LTInt.P04.gram_entry_defect
#print axioms LTIntRelease.LTInt.P04.gaussian_reference_scale
-- Paper 296: partial.
-- Paper 297: not formalized.
-- Paper 298: not formalized.
-- Paper 299: not formalized.
-- Paper 300: partial.
-- Paper 301: partial.
#print axioms LTIntRelease.LTInt.P05.FiniteCoupling
#print axioms LTIntRelease.LTInt.P05.couplingSquaredCost
#print axioms LTIntRelease.LTInt.P05.finiteW2Sq
#print axioms LTIntRelease.LTInt.P05.finiteW2Sq_le_cost
-- Paper 302: partial.
#print axioms LTIntRelease.LTInt.P04.positive_residual_ray
#print axioms LTIntRelease.LTInt.P04.score_cover_iff
#print axioms LTIntRelease.LTInt.P04.score_laws_iff
#print axioms LTIntRelease.LTInt.P04.score_equivalence_iff
#print axioms LTIntRelease.LTInt.P04.score_ratio_iff
-- Paper 303: not formalized.
-- Paper 304: not formalized.
-- Paper 305: partial.
-- Paper 306: partial.
-- Paper 307: not formalized.
-- Paper 308: partial.
-- Paper 309: partial.
#print axioms LTIntRelease.LTInt.P04.reserve_stability
-- Paper 310: partial.
#print axioms LTIntRelease.LTInt.P04.risk_sign_lower
-- Paper 311: partial.
#print axioms LTIntRelease.LTInt.P04.two_phase_population_bounds
-- Paper 312: partial.
#print axioms LTIntRelease.LTInt.P04.energy_residual_bound
#print axioms LTIntRelease.LTInt.P04.energy_common_bound
-- Paper 313: partial.
#print axioms LTIntRelease.LTInt.P04.weighted_cut_cauchy
#print axioms LTIntRelease.LTInt.P04.weighted_cut_positive_attainment
-- Paper 314: partial.
#print axioms LTIntRelease.LTInt.P04.cut_margin_lower
-- Paper 315: partial.
#print axioms LTIntRelease.LTInt.P04.parameter_cut_upper
-- Paper 316: partial.
-- Paper 317: partial.
-- Paper 318: partial.
-- Paper 319: partial.
#print axioms LTIntRelease.LTInt.P04.cyclic_class_reserve
-- Paper 320: partial.
#print axioms LTIntRelease.LTInt.P05.language_actual_NLL
#print axioms LTIntRelease.LTInt.P05.language_head_weighted_score
#print axioms LTIntRelease.LTInt.P05.languagePrefixLoss_hasFDerivAt
#print axioms LTIntRelease.LTInt.P05.actual_language_signal_partition
#print axioms LTIntRelease.LTInt.P05.language_ladder_score
#print axioms LTIntRelease.LTInt.P05.prefixRisk
-- Paper 321: partial.
#print axioms LTIntRelease.LTInt.P05.actual_prefix_sensitivity
#print axioms LTIntRelease.LTInt.P05.boundary_covector_eq
#print axioms LTIntRelease.LTInt.P05.causalBoundary_chain
#print axioms LTIntRelease.LTInt.P05.forbidden_prefix_direction
#print axioms LTIntRelease.LTInt.P05.prefix_sensitivity_zero_iff
#print axioms LTIntRelease.LTInt.P05.actual_prefix_R3
#print axioms LTIntRelease.LTInt.P05.CausalOn
#print axioms LTIntRelease.LTInt.P05.boundarySensitivity
-- Paper 322: full.
-- Paper 323: partial.
#print axioms LTIntRelease.LTInt.P05.actual_tokenNLL_fderiv
#print axioms LTIntRelease.LTInt.P05.weighted_tokenNLL_coordinate
#print axioms LTIntRelease.LTInt.P05.joint_mass_head_score
#print axioms LTIntRelease.LTInt.P05.gradient_by_realizations
#print axioms LTIntRelease.LTInt.P05.cylinder_type_mass
-- Paper 324: full.
#print axioms LTIntRelease.LTInt.P05.softmaxLaw_normalized
#print axioms LTIntRelease.LTInt.P05.logSoftmax_loss_derivative
#print axioms LTIntRelease.LTInt.P05.affine_head_state_score
#print axioms LTIntRelease.LTInt.P05.actual_head_logit_fderiv
#print axioms LTIntRelease.LTInt.P05.actual_tokenNLL_coordinate
-- Paper 325: not formalized.
-- Paper 326: not formalized.
-- Paper 327: not formalized.
-- Paper 328: partial.
#print axioms LTIntRelease.LTInt.P05.slot_zero_table
#print axioms LTIntRelease.LTInt.P05.slot_matrix_direction
#print axioms LTIntRelease.LTInt.P05.slot_setting_direction
#print axioms LTIntRelease.LTInt.P05.full_inactive_risk_invariant
#print axioms LTIntRelease.LTInt.P05.grouped_visibility_iff
#print axioms LTIntRelease.LTInt.P05.slotTable_curve_derivative
#print axioms LTIntRelease.LTInt.P05.slotTable
#print axioms LTIntRelease.LTInt.P05.ActualIndependentSlot
-- Paper 329: full.
#print axioms LTIntRelease.LTInt.P05.matrix_direction_pairing
#print axioms LTIntRelease.LTInt.P05.classReader_force
#print axioms LTIntRelease.LTInt.P05.setting_direction_pairing
#print axioms LTIntRelease.LTInt.P05.classReader_setting_force
#print axioms LTIntRelease.LTInt.P05.zone_actual_reader_settings
-- Paper 330: full.
#print axioms LTIntRelease.LTInt.P05.actual_inactive_matrix_variation
#print axioms LTIntRelease.LTInt.P05.inactive_frobenius_curve_zero
#print axioms LTIntRelease.LTInt.P05.inactive_frobenius_descent
#print axioms LTIntRelease.LTInt.P05.inactive_step_frobenius_bound
#print axioms LTIntRelease.LTInt.P05.negative_derivative_eventual_descent
#print axioms LTIntRelease.LTInt.P05.inactive_descent_bound
-- Paper 331: partial.
#print axioms LTIntRelease.LTInt.P05.inactive_setting_zero
#print axioms LTIntRelease.LTInt.P05.inactive_matrix_step_nonzero
-- Paper 332: partial.
#print axioms LTIntRelease.LTInt.P05.injective_input_fiber
-- Paper 333: full.
#print axioms LTIntRelease.LTInt.P05.invisible_iff_fiber_zero
#print axioms LTIntRelease.LTInt.P05.actual_H1_visible
#print axioms LTIntRelease.LTInt.P05.visible_of_nonzero_sensitivity
#print axioms LTIntRelease.LTInt.P05.maximal_prefix_nonzero
-- Paper 334: partial.
#print axioms LTIntRelease.LTInt.P05.actual_H1_working
#print axioms LTIntRelease.LTInt.P05.actual_H4_full_local_min_active
-- Paper 335: partial.
#print axioms LTIntRelease.LTInt.P05.full_local_min_excluded_by_slot
#print axioms LTIntRelease.LTInt.P05.actual_H2_no_visible_free_slot
#print axioms LTIntRelease.LTInt.P05.actual_H3_inf_gap
#print axioms LTIntRelease.LTInt.P05.inactive_inf_gap
-- Paper 336: partial.
#print axioms LTIntRelease.LTInt.P05.inactive_matrixSignal_analytic
#print axioms LTIntRelease.LTInt.P05.actual_inactive_not_local_min
#print axioms LTIntRelease.LTInt.P05.actual_working_inactive_excluded
-- Paper 337: not formalized.
-- Paper 338: partial.
#print axioms LTIntRelease.LTInt.P05.classMass
#print axioms LTIntRelease.LTInt.P05.classMean
#print axioms LTIntRelease.LTInt.P05.zoneTotal
#print axioms LTIntRelease.LTInt.P05.zoneWeight
#print axioms LTIntRelease.LTInt.P05.zoneSensitivity
#print axioms LTIntRelease.LTInt.P05.zone_actual_reader_force
-- Paper 339: partial.
#print axioms LTIntRelease.LTInt.P05.actual_class_ladder_force
#print axioms LTIntRelease.LTInt.P05.classReader_suffix_force
#print axioms LTIntRelease.LTInt.P05.classReader_ladder_force
#print axioms LTIntRelease.LTInt.P05.zone_class_signal_mass
#print axioms LTIntRelease.LTInt.P05.actual_class_NLL_ladder_force
#print axioms LTIntRelease.LTInt.P05.matrix_total_cross_moment
#print axioms LTIntRelease.LTInt.P05.normalized_zone_force
#print axioms LTIntRelease.LTInt.P05.actual_zone_covariance
#print axioms LTIntRelease.LTInt.P05.actual_zone_setting_covariance
#print axioms LTIntRelease.LTInt.P05.class_signal_zero_of_equal_means
#print axioms LTIntRelease.LTInt.P05.reader_within_zero
#print axioms LTIntRelease.LTInt.P05.reader_within_force_zero
#print axioms LTIntRelease.LTInt.P05.genuine_combination_D27_roles
#print axioms LTIntRelease.LTInt.P05.single_role_projected_force
#print axioms LTIntRelease.LTInt.P05.single_role_setting_force
#print axioms LTIntRelease.LTInt.P05.S2v_unnormalized_roles
#print axioms LTIntRelease.LTInt.P05.S2v_sum_elements
#print axioms LTIntRelease.LTInt.P05.independent_role_iff_conditional
#print axioms LTIntRelease.LTInt.P05.centered_class_role_zero
#print axioms LTIntRelease.LTInt.P05.actual_full_slot_matrix_balance
#print axioms LTIntRelease.LTInt.P05.actual_full_slot_setting_balance
#print axioms LTIntRelease.LTInt.P05.actual_slot_local_min
#print axioms LTIntRelease.LTInt.P05.actual_whole_boundary_indicator
#print axioms LTIntRelease.LTInt.P05.whole_zone_indicator_balance
#print axioms LTIntRelease.LTInt.P05.represented_indicator_balance
-- Paper 340: partial.
#print axioms LTIntRelease.LTInt.P05.last_boundary_class_force
#print axioms LTIntRelease.LTInt.P05.actual_head_stationary
#print axioms LTIntRelease.LTInt.P05.actual_head_class_mean_match
#print axioms LTIntRelease.LTInt.P05.affine_indicator_moment_match
-- Paper 341: partial.
#print axioms LTIntRelease.LTInt.P05.class_repetition_signal
#print axioms LTIntRelease.LTInt.P05.regression_repetition_cancellation
-- Paper 342: not formalized.
-- Paper 343: not formalized.
-- Paper 344: not formalized.
-- Paper 345: not formalized.
-- Paper 346: not formalized.
-- Paper 347: partial.
#print axioms LTIntRelease.LTInt.P05.basisProject
#print axioms LTIntRelease.LTInt.P05.directionalProjection
#print axioms LTIntRelease.LTInt.P05.full_class_vector_projection
-- Paper 348: partial.
#print axioms LTIntRelease.LTInt.P05.directional_natural_birth_nonaffine
#print axioms LTIntRelease.LTInt.P05.natural_birth_nonaffine_ports
#print axioms LTIntRelease.LTInt.P05.first_mixed_value_birth
#print axioms LTIntRelease.LTInt.P05.pattern_rank_factor_lower
#print axioms LTIntRelease.LTInt.P05.semantic_last_threshold
#print axioms LTIntRelease.LTInt.P05.semantic_generic_live
#print axioms LTIntRelease.LTInt.P05.pattern_sequential_birth
#print axioms LTIntRelease.LTInt.P05.pattern_first_nonaffine
#print axioms LTIntRelease.LTInt.P05.pattern_accumulated_rank
#print axioms LTIntRelease.LTInt.P05.regression_no_omitted_direction
-- Paper 349: partial.
#print axioms LTIntRelease.LTInt.P05.mixed_natural_diagonal
#print axioms LTIntRelease.LTInt.P05.natural_class_diagonal
#print axioms LTIntRelease.LTInt.P05.actual_natural_projected_table
#print axioms LTIntRelease.LTInt.P05.actual_value_projected_table
#print axioms LTIntRelease.LTInt.P05.actual_fixed_projected_table
#print axioms LTIntRelease.LTInt.P05.actual_sc1_directional_bridge
#print axioms LTIntRelease.LTInt.P05.marked_class_average
#print axioms LTIntRelease.LTInt.P05.marked_mean_center
#print axioms LTIntRelease.LTInt.P05.marked_projection_is_value
#print axioms LTIntRelease.LTInt.P05.full_class_directional_norm
#print axioms LTIntRelease.LTInt.P05.full_class_directional_raw
#print axioms LTIntRelease.LTInt.P05.actual_value_context_mean
#print axioms LTIntRelease.LTInt.P05.basisProject_fixed_linear
#print axioms LTIntRelease.LTInt.P05.MarkedMix
-- Paper 350: not formalized.
-- Paper 351: partial.
#print axioms LTIntRelease.LTInt.P05.actualRegeneration
#print axioms LTIntRelease.LTInt.P05.valueContent
-- Paper 352: partial.
#print axioms LTIntRelease.LTInt.P05.regeneration_gap
#print axioms LTIntRelease.LTInt.P05.directed_use_half_gap
#print axioms LTIntRelease.LTInt.P05.directedUse
-- Paper 353: full.
#print axioms LTIntRelease.LTInt.P05.physical_graph_bypass
#print axioms LTIntRelease.LTInt.P05.physical_group_bypass_bound
#print axioms LTIntRelease.LTInt.P05.bypass_value_content_zero
#print axioms LTIntRelease.LTInt.P05.bypass_all_regeneration
#print axioms LTIntRelease.LTInt.P05.physical_bypass_natural_fixed
#print axioms LTIntRelease.LTInt.P05.regression_mixed_bypass
#print axioms LTIntRelease.LTInt.P05.directional_group_coordinate
#print axioms LTIntRelease.LTInt.P05.directional_group_energy
#print axioms LTIntRelease.LTInt.P05.directional_group_bypass_energy
#print axioms LTIntRelease.LTInt.P05.directional_group_zero
-- Paper 354: partial.
#print axioms LTIntRelease.LTInt.P05.diagonal_defect_pointwise
#print axioms LTIntRelease.LTInt.P05.diagonal_defect_rms
#print axioms LTIntRelease.LTInt.P05.actual_sc1_value_error
#print axioms LTIntRelease.LTInt.P05.actual_sc1_content_norm
#print axioms LTIntRelease.LTInt.P05.centered_indicator_norm_sq
#print axioms LTIntRelease.LTInt.P05.diagonal_defect_sq
#print axioms LTIntRelease.LTInt.P05.deletion_score_lower
#print axioms LTIntRelease.LTInt.P05.value_score_lower
#print axioms LTIntRelease.LTInt.P05.value_norm_lower
#print axioms LTIntRelease.LTInt.P05.local_same_act_scores
#print axioms LTIntRelease.LTInt.P05.class_constructor_error
#print axioms LTIntRelease.LTInt.P05.actual_constructor_response_error
#print axioms LTIntRelease.LTInt.P05.natural_target_projection_error
#print axioms LTIntRelease.LTInt.P05.swap_variance_lower
#print axioms LTIntRelease.LTInt.P05.swap_error_upper
#print axioms LTIntRelease.LTInt.P05.actual_sc1_swap_bounds
#print axioms LTIntRelease.LTInt.P05.class_separation
#print axioms LTIntRelease.LTInt.P05.actual_class_code_separation
#print axioms LTIntRelease.LTInt.P05.value_code_separation
-- Paper 355: partial.
#print axioms LTIntRelease.LTInt.P05.physical_same_act_reuse
#print axioms LTIntRelease.LTInt.P05.actual_changed_event_has_marked_parent
-- Paper 356: partial.
#print axioms LTIntRelease.LTInt.P05.two_boundary_certificate
#print axioms LTIntRelease.LTInt.P05.actual_secant_product
#print axioms LTIntRelease.LTInt.P05.nonlinear_suffix_use
#print axioms LTIntRelease.LTInt.P05.actual_cut_nonlinear_use
#print axioms LTIntRelease.LTInt.P05.actual_cut_half_gap
#print axioms LTIntRelease.LTInt.P05.actual_affine_OU_certificate
#print axioms LTIntRelease.LTInt.P05.nonlinear_suffix_half_gap
#print axioms LTIntRelease.LTInt.P05.projected_affine_natural_residual
-- Paper 357: partial.
#print axioms LTIntRelease.LTInt.P05.suffix_budget
#print axioms LTIntRelease.LTInt.P05.suffix_reuse_chain
#print axioms LTIntRelease.LTInt.P05.suffix_early_deletion_positive
#print axioms LTIntRelease.LTInt.P05.actual_sc3_marked
#print axioms LTIntRelease.LTInt.P05.physical_SC3_bypass_regeneration
#print axioms LTIntRelease.LTInt.P05.marked_early_natural_argument
#print axioms LTIntRelease.LTInt.P05.marked_early_neutral_argument
#print axioms LTIntRelease.LTInt.P05.marked_cut_natural
#print axioms LTIntRelease.LTInt.P05.marked_cut_neutral
#print axioms LTIntRelease.LTInt.P05.sc3_secant_quantitative
#print axioms LTIntRelease.LTInt.P05.cut_family_common_projected_output
#print axioms LTIntRelease.LTInt.P05.cut_family_common_output
-- Paper 358: full.
#print axioms LTIntRelease.LTInt.P05.physical_first_value_birth
-- Paper 359: partial.
#print axioms LTIntRelease.LTInt.P05.sc6_quantitative
#print axioms LTIntRelease.LTInt.P05.sc6_max_quantitative
#print axioms LTIntRelease.LTInt.P05.sc6_max_deletion_score
#print axioms LTIntRelease.LTInt.P05.sc6_positive_value_from_gap
#print axioms LTIntRelease.LTInt.P05.sc6_first_birth
-- Paper 360: not formalized.
-- Paper 361: not formalized.
-- Paper 362: not formalized.
-- Paper 363: partial.
#print axioms LTIntRelease.LTInt.P05.actualResidualWbar
#print axioms LTIntRelease.LTInt.P05.readerOmega
-- Paper 364: partial.
#print axioms LTIntRelease.LTInt.P05.actual_projected_transport
#print axioms LTIntRelease.LTInt.P05.transport_infimum
#print axioms LTIntRelease.LTInt.P05.actual_shifted_R_omega
#print axioms LTIntRelease.LTInt.P05.directional_affine_common_cancel
#print axioms LTIntRelease.LTInt.P05.taylor_fixed_value_regeneration
#print axioms LTIntRelease.LTInt.P05.X3_exact_binary_omega_maximum
#print axioms LTIntRelease.LTInt.P05.actual_residual_independence
#print axioms LTIntRelease.LTInt.P05.t156_directional_scores
#print axioms LTIntRelease.LTInt.P05.t156_three_signs
#print axioms LTIntRelease.LTInt.P05.finite_KR_attained
-- Paper 365: full.
#print axioms LTIntRelease.LTInt.P05.actual_second_segment
#print axioms LTIntRelease.LTInt.P05.fourth_moment_table_bound
#print axioms LTIntRelease.LTInt.P05.actual_taylor_center_mem
-- Paper 366: full.
#print axioms LTIntRelease.LTInt.P05.sharp_second_remainder
#print axioms LTIntRelease.LTInt.P05.sharp_third_remainder
#print axioms LTIntRelease.LTInt.P05.quadratic_projected_moment_identity
#print axioms LTIntRelease.LTInt.P05.proposition_M_projected_taylor
#print axioms LTIntRelease.LTInt.P05.full_class_covariance_identity
-- Paper 367: full.
#print axioms LTIntRelease.LTInt.P05.X_directional_characterization
#print axioms LTIntRelease.LTInt.P05.X_full_class_signed_characterization
#print axioms LTIntRelease.LTInt.P05.X_polynomial_moment_characterization
#print axioms LTIntRelease.LTInt.P05.one_direction_exact_omega_maximum
-- Paper 368: partial.
#print axioms LTIntRelease.LTInt.P05.residualDirection_mass_zero
#print axioms LTIntRelease.LTInt.P05.signedKR_attained
#print axioms LTIntRelease.LTInt.P05.directed_transport_bound
#print axioms LTIntRelease.LTInt.P05.actual_directed_transport_corrected
#print axioms LTIntRelease.LTInt.P05.actual_RN_basis_omega
#print axioms LTIntRelease.LTInt.P05.actual_partial_R_RN_omega
-- Paper 369: full.
-- Paper 370: full.
#print axioms LTIntRelease.LTInt.P05.actual_P051
#print axioms LTIntRelease.LTInt.P05.actual_P052
#print axioms LTIntRelease.LTInt.P05.actual_P052_heterogeneous
#print axioms LTIntRelease.LTInt.P05.actual_P052_live_global_bound
#print axioms LTIntRelease.LTInt.P05.actual_P6_value_injective
#print axioms LTIntRelease.LTInt.P05.actual_P052_from_live
-- Paper 371: partial.
#print axioms LTIntRelease.LTInt.P05.natural_support_realizes_mixed
#print axioms LTIntRelease.LTInt.P05.actual_substitution_loss_laws
#print axioms LTIntRelease.LTInt.P05.actual_P3_W2
#print axioms LTIntRelease.LTInt.P05.actual_P4_W2
#print axioms LTIntRelease.LTInt.P05.actual_P7_regeneration
#print axioms LTIntRelease.LTInt.P05.P7_independent_causal_margin
#print axioms LTIntRelease.LTInt.P05.independent_residual_substitution_rms
#print axioms LTIntRelease.LTInt.P05.actual_P7_directional_remainder
#print axioms LTIntRelease.LTInt.P05.P7_positive_causal_margin
-- Paper 372: partial.
#print axioms LTIntRelease.LTInt.P05.economicDirected
#print axioms LTIntRelease.LTInt.P05.full_class_resource_bound
-- Paper 373: partial.
#print axioms LTIntRelease.LTInt.P05.general_basis_residual_port_bound
#print axioms LTIntRelease.LTInt.P05.general_basis_economic_bounds
#print axioms LTIntRelease.LTInt.P05.residual_quotient_reader_iff
#print axioms LTIntRelease.LTInt.P05.residual_nonlinear_collision_necessity
#print axioms LTIntRelease.LTInt.P05.resource_rms_derivative_difference
#print axioms LTIntRelease.LTInt.P05.resource_mixed_image
#print axioms LTIntRelease.LTInt.P05.resource_chain_step
#print axioms LTIntRelease.LTInt.P05.resource_rms_stage
#print axioms LTIntRelease.LTInt.P05.resource_finite_chain
#print axioms LTIntRelease.LTInt.P05.resource_box_patch
#print axioms LTIntRelease.LTInt.P05.resource_reader_tail
#print axioms LTIntRelease.LTInt.P05.resource_finite_chain_price
#print axioms LTIntRelease.LTInt.P05.economic_general_directed_bound
#print axioms LTIntRelease.LTInt.P05.resource_fixed_stage
#print axioms LTIntRelease.LTInt.P05.resource_price_continuous
#print axioms LTIntRelease.LTInt.P05.resource_actual_output
#print axioms LTIntRelease.LTInt.P05.residual_quotient_kernel_iff
#print axioms LTIntRelease.LTInt.P05.resource_uniform_tail
-- Paper 374: full.
#print axioms LTIntRelease.LTInt.P05.economic_additive_residual_bound
#print axioms LTIntRelease.LTInt.P05.actual_additive_residual_projection_bound
#print axioms LTIntRelease.LTInt.P05.role_product_mass_total
#print axioms LTIntRelease.LTInt.P05.additive_actual_deleted_bound
#print axioms LTIntRelease.LTInt.P05.additive_actual_price_directed
-- Paper 375: partial.
#print axioms LTIntRelease.LTInt.P05.actual_independent_residual_all_values
#print axioms LTIntRelease.LTInt.P05.full_class_kernel_formula
#print axioms LTIntRelease.LTInt.P05.actual_content_residual_bound
#print axioms LTIntRelease.LTInt.P05.actualMaxRegeneration_le
#print axioms LTIntRelease.LTInt.P05.actual_resource_regeneration
#print axioms LTIntRelease.LTInt.P05.actual_SC4_resource_certificate
#print axioms LTIntRelease.LTInt.P05.singleton_class_kernel_offdiag
#print axioms LTIntRelease.LTInt.P05.actual_resource_value
#print axioms LTIntRelease.LTInt.P05.actual_resource_deletion
#print axioms LTIntRelease.LTInt.P05.double_cost_lower
#print axioms LTIntRelease.LTInt.P05.classRho_lt_one
#print axioms LTIntRelease.LTInt.P05.resource_slack
#print axioms LTIntRelease.LTInt.P05.economic_zero_regeneration
-- Paper 376: partial.
#print axioms LTIntRelease.LTInt.P05.natural_donor_same_reader_bound
#print axioms LTIntRelease.LTInt.P05.natural_donor_rms_bound
#print axioms LTIntRelease.LTInt.P05.natural_donor_compatible_pair_bound
#print axioms LTIntRelease.LTInt.P05.natural_donor_economic_rms
-- Paper 377: full.
#print axioms LTIntRelease.LTInt.P05.economic_reuse_exchange
#print axioms LTIntRelease.LTInt.P05.economic_equal_cost_not_strict
#print axioms LTIntRelease.LTInt.P05.economic_attained_inf_price
#print axioms LTIntRelease.LTInt.P05.economicCompetitor
#print axioms LTIntRelease.LTInt.P05.economicNoStrictImprovement
-- Paper 378: full.
#print axioms LTIntRelease.LTInt.P05.alternative_cover_lower
-- Paper 379: partial.
#print axioms LTIntRelease.LTInt.P05.residual_quotient_full_rank
#print axioms LTIntRelease.LTInt.P05.resource_gram_reader_contraction
#print axioms LTIntRelease.LTInt.P05.resource_gram_reader_lipschitz
#print axioms LTIntRelease.LTInt.P05.duplicate_record_reader_exact
#print axioms LTIntRelease.LTInt.P05.duplicate_record_price_identity
#print axioms LTIntRelease.LTInt.P05.duplicate_general_old_price_bound
#print axioms LTIntRelease.LTInt.P05.resource_kernel_code_and_all_reads
#print axioms LTIntRelease.LTInt.P05.resource_internal_knots
#print axioms LTIntRelease.LTInt.P05.resource_operand_table
#print axioms LTIntRelease.LTInt.P05.independent_interface_reconstruct
#print axioms LTIntRelease.LTInt.P05.independent_interface_deleted
#print axioms LTIntRelease.LTInt.P05.independent_interface_dimension
#print axioms LTIntRelease.LTInt.P05.duplicate_record_reader_bound
#print axioms LTIntRelease.LTInt.P05.duplicate_record_natural_energy
#print axioms LTIntRelease.LTInt.P05.duplicate_copy_metric
#print axioms LTIntRelease.LTInt.P05.duplicate_copy_price_cancel
#print axioms LTIntRelease.LTInt.P05.duplicate_rank_one_exact_price
-- Paper 380: partial.
#print axioms LTIntRelease.LTInt.P05.physical_common_value_head_preserved
#print axioms LTIntRelease.LTInt.P05.physical_block_replacement_preserved
#print axioms LTIntRelease.LTInt.P05.resource_common_kernel_matrices
#print axioms LTIntRelease.LTInt.P05.resource_common_kernel_reader_exact
#print axioms LTIntRelease.LTInt.P05.resource_common_kernel_old_exact
#print axioms LTIntRelease.LTInt.P05.resource_full_kernel_replacement
#print axioms LTIntRelease.LTInt.P05.resource_exact_installation
#print axioms LTIntRelease.LTInt.P05.actual_linear_reader_iff
#print axioms LTIntRelease.LTInt.P05.shared_value_kernel_dimension
#print axioms LTIntRelease.LTInt.P05.shared_value_attention_preserved
#print axioms LTIntRelease.LTInt.P05.resource_kernel_select_orthonormal
-- Paper 381: partial.
#print axioms LTIntRelease.LTInt.P05.resource_ideal_forces_positive_reaction
#print axioms LTIntRelease.LTInt.P05.resource_regularized_below_nonpositive_threshold
#print axioms LTIntRelease.LTInt.P05.context_bank_exact
#print axioms LTIntRelease.LTInt.P05.resource_silu_product_exact
#print axioms LTIntRelease.LTInt.P05.resource_rms_forward_difference
#print axioms LTIntRelease.LTInt.P05.resource_normalized_read_hasFDerivAt
#print axioms LTIntRelease.LTInt.P05.resource_normalized_read_uniform_small
#print axioms LTIntRelease.LTInt.P05.resource_uniform_C1_comp
#print axioms LTIntRelease.LTInt.P05.resource_derivative_bound_independent_convex
#print axioms LTIntRelease.LTInt.P05.resource_source_tail
#print axioms LTIntRelease.LTInt.P05.resource_actual_ideal_sign
#print axioms LTIntRelease.LTInt.P05.resource_reserve_size
#print axioms LTIntRelease.LTInt.P05.resource_context_products
#print axioms LTIntRelease.LTInt.P05.resource_sufficient_profile
#print axioms LTIntRelease.LTInt.P05.resource_regularized_record_rms
#print axioms LTIntRelease.LTInt.P05.resource_regularization_arbitrary_gap
#print axioms LTIntRelease.LTInt.P05.regression_zero_rho
#print axioms LTIntRelease.LTInt.P05.regression_small_error_changes_target
-- Paper 382: partial.
#print axioms LTIntRelease.LTInt.P05.natural_donor_ideal_exact
-- Paper 383: partial.
#print axioms LTIntRelease.LTInt.P05.kernel_residual_budget
#print axioms LTIntRelease.LTInt.P05.resource_kernel_rho_range
-- Paper 384: partial.
#print axioms LTIntRelease.LTInt.P05.pair_energy_identity
#print axioms LTIntRelease.LTInt.P05.kernel_pair_identity
#print axioms LTIntRelease.LTInt.P05.ensemble_joint_economic_sq
-- Paper 385: partial.
#print axioms LTIntRelease.LTInt.P05.semantic_value_minor_nonzero
#print axioms LTIntRelease.LTInt.P05.semantic_centered_class_nonzero
#print axioms LTIntRelease.LTInt.P05.semantic_opposite_group_reactions
#print axioms LTIntRelease.LTInt.P05.semantic_physical_ff_matrix
#print axioms LTIntRelease.LTInt.P05.semantic_second_third
#print axioms LTIntRelease.LTInt.P05.semantic_fourth
#print axioms LTIntRelease.LTInt.P05.semantic_one_role
#print axioms LTIntRelease.LTInt.P05.semantic_full_deletion
#print axioms LTIntRelease.LTInt.P05.semantic_fifth_both
#print axioms LTIntRelease.LTInt.P05.semantic_node_equal
#print axioms LTIntRelease.LTInt.P05.semantic_six_blocks
#print axioms LTIntRelease.LTInt.P05.semantic_signed_readouts
#print axioms LTIntRelease.LTInt.P05.semantic_indicator_differential
#print axioms LTIntRelease.LTInt.P05.semantic_open_rank_sign
#print axioms LTIntRelease.LTInt.P05.semantic_positive_starts
#print axioms LTIntRelease.LTInt.P05.semantic_regular_excess
#print axioms LTIntRelease.LTInt.P05.semantic_local_PL
#print axioms LTIntRelease.LTInt.P05.semantic_step_length
#print axioms LTIntRelease.LTInt.P05.semantic_trajectory_limit
#print axioms LTIntRelease.LTInt.P05.semantic_gd_estimates
#print axioms LTIntRelease.LTInt.P05.semantic_flow_scalar
#print axioms LTIntRelease.LTInt.P05.semantic_flow_estimates
#print axioms LTIntRelease.LTInt.P05.semantic_group_heads
#print axioms LTIntRelease.LTInt.P05.semantic_formula_analytic
#print axioms LTIntRelease.LTInt.P05.pattern_analytic_minor_null
#print axioms LTIntRelease.LTInt.P05.regression_collision_at_zero
-- Paper 386: full.
#print axioms LTIntRelease.LTInt.P05.candidate_E115
#print axioms LTIntRelease.LTInt.P05.candidateMoment
#print axioms LTIntRelease.LTInt.P05.deletion_sphere
#print axioms LTIntRelease.LTInt.P05.attenuation_ball
#print axioms LTIntRelease.LTInt.P05.lineShift_diameter
#print axioms LTIntRelease.LTInt.P05.lineShift_dense
#print axioms LTIntRelease.LTInt.P05.candidate_detection
-- Paper 387: partial.
#print axioms LTIntRelease.LTInt.P06.RecordTest
-- Paper 388: partial.
-- Paper 389: partial.
#print axioms LTIntRelease.LTInt.P06.conditional_update_exact
#print axioms LTIntRelease.LTInt.P06.conditional_update_factors
-- Paper 390: partial.
-- Paper 391: partial.
-- Paper 392: not formalized.
-- Paper 393: partial.
-- Paper 394: partial.
-- Paper 395: partial.
-- Paper 396: partial.
#print axioms LTIntRelease.LTInt.P06.single_not_mixed
#print axioms LTIntRelease.LTInt.P06.mixed_nonempty
#print axioms LTIntRelease.LTInt.P06.four_roles
-- Paper 397: partial.
#print axioms LTIntRelease.LTInt.P06.record_identifies_iff
-- Paper 398: partial.
#print axioms LTIntRelease.LTInt.P06.record_test_defined
#print axioms LTIntRelease.LTInt.P06.record_test_undefined
#print axioms LTIntRelease.LTInt.P06.record_n4_exact
#print axioms LTIntRelease.LTInt.P06.record_transfer_chain
#print axioms LTIntRelease.LTInt.P06.record_reaction_counterexample
-- Paper 399: full.
#print axioms LTIntRelease.LTInt.P06.regression_record_vs_reaction
-- Paper 400: partial.
-- Paper 401: partial.
#print axioms LTIntRelease.LTInt.P05.substitution_coupled_bound
-- Paper 402: partial.
#print axioms LTIntRelease.LTInt.P06.Row
#print axioms LTIntRelease.LTInt.P06.Profile
#print axioms LTIntRelease.LTInt.P06.Witness
#print axioms LTIntRelease.LTInt.P06.regression_undefined_not_refusal
#print axioms LTIntRelease.LTInt.P06.regression_empty_difference
#print axioms LTIntRelease.LTInt.P06.mix
#print axioms LTIntRelease.LTInt.P06.Covers
#print axioms LTIntRelease.LTInt.P06.Works
#print axioms LTIntRelease.LTInt.P06.Proper
#print axioms LTIntRelease.LTInt.P06.differences
-- Paper 403: full.
#print axioms LTIntRelease.LTInt.P06.mix_eq_iff_inter
#print axioms LTIntRelease.LTInt.P06.covers_difference_iff
#print axioms LTIntRelease.LTInt.P06.n4_exact
#print axioms LTIntRelease.LTInt.P06.n4_witness_exact
#print axioms LTIntRelease.LTInt.P06.forbidden_clause_iff
#print axioms LTIntRelease.LTInt.P06.regression_identical_row
-- Paper 404: not formalized.
-- Paper 405: not formalized.
-- Paper 406: partial.
-- Paper 407: partial.
#print axioms LTIntRelease.LTInt.P06.augment_control_iff
#print axioms LTIntRelease.LTInt.P06.closed_empty
#print axioms LTIntRelease.LTInt.P06.atom_closed
#print axioms LTIntRelease.LTInt.P06.atom_disjoint_or_equal
#print axioms LTIntRelease.LTInt.P06.closed_atom_minimal
#print axioms LTIntRelease.LTInt.P06.closed_iff_union_atoms
#print axioms LTIntRelease.LTInt.P06.atom_product
#print axioms LTIntRelease.LTInt.P06.closed_univ
#print axioms LTIntRelease.LTInt.P06.closed_compl
#print axioms LTIntRelease.LTInt.P06.closed_inter
#print axioms LTIntRelease.LTInt.P06.closed_union
#print axioms LTIntRelease.LTInt.P06.ClosedMask
#print axioms LTIntRelease.LTInt.P06.Profile.augmented
-- Paper 408: full.
#print axioms LTIntRelease.LTInt.P06.atom_family_disjoint
#print axioms LTIntRelease.LTInt.P06.atom_family_cover
-- Paper 409: full.
#print axioms LTIntRelease.LTInt.P06.LocalWorks
#print axioms LTIntRelease.LTInt.P06.localMasks
#print axioms LTIntRelease.LTInt.P06.workMasks
#print axioms LTIntRelease.LTInt.P06.local_min_exists
#print axioms LTIntRelease.LTInt.P06.work_min_exists
-- Paper 410: full.
#print axioms LTIntRelease.LTInt.P06.local_iff_projection
#print axioms LTIntRelease.LTInt.P06.proper_work_iff_atom_reduction
#print axioms LTIntRelease.LTInt.P06.work_add_closed
-- Paper 411: partial.
#print axioms LTIntRelease.LTInt.P06.n5_cost_bounds
#print axioms LTIntRelease.LTInt.P06.atom_projection_card
#print axioms LTIntRelease.LTInt.P06.local_cost_lower
#print axioms LTIntRelease.LTInt.P06.local_cost_upper
-- Paper 412: partial.
#print axioms LTIntRelease.LTInt.P06.proper_catalogue_iff_atom
#print axioms LTIntRelease.LTInt.P06.rectangular_closed
#print axioms LTIntRelease.LTInt.P06.rectangular_essential_iff
-- Paper 413: full.
#print axioms LTIntRelease.LTInt.P06.Vertex
#print axioms LTIntRelease.LTInt.P06.OnePerAtom
#print axioms LTIntRelease.LTInt.P06.keptBy
#print axioms LTIntRelease.LTInt.P06.Compatible
#print axioms LTIntRelease.LTInt.P06.saving
-- Paper 414: partial.
#print axioms LTIntRelease.LTInt.P06.work_has_reduction
#print axioms LTIntRelease.LTInt.P06.compatible_subset
#print axioms LTIntRelease.LTInt.P06.forbidden_faces_iff
#print axioms LTIntRelease.LTInt.P06.exact_min_max
#print axioms LTIntRelease.LTInt.P06.exact_reduction_feasible_iff
#print axioms LTIntRelease.LTInt.P06.saving_eq
#print axioms LTIntRelease.LTInt.P06.restricted_rows_iff
#print axioms LTIntRelease.LTInt.P06.vertex_removed_disjoint
#print axioms LTIntRelease.LTInt.P06.MinimalForbidden
-- Paper 415: partial.
#print axioms LTIntRelease.LTInt.P06.natural_cut_sufficient
#print axioms LTIntRelease.LTInt.P06.natural_cut_equiv_sufficient
-- Paper 416: full.
#print axioms LTIntRelease.LTInt.P06.natural_extension_limit_rows
-- Paper 417: partial.
#print axioms LTIntRelease.LTInt.P06.duplicate_work_exact
#print axioms LTIntRelease.LTInt.P06.duplicate_information
#print axioms LTIntRelease.LTInt.P06.diagonal_atom
#print axioms LTIntRelease.LTInt.P06.duplicate_min_exact
#print axioms LTIntRelease.LTInt.P06.duplicate_read_equal_on_skeleton
#print axioms LTIntRelease.LTInt.P06.diagonal_closed_iff
#print axioms LTIntRelease.LTInt.P06.duplicate_card
-- Paper 418: partial.
#print axioms LTIntRelease.LTInt.P06.duplicate_head_output
#print axioms LTIntRelease.LTInt.P06.signed_ff_eval
#print axioms LTIntRelease.LTInt.P06.physical_mixed_reader_exact
#print axioms LTIntRelease.LTInt.P06.physical_natural_logits
#print axioms LTIntRelease.LTInt.P06.mixed_heads_exact
#print axioms LTIntRelease.LTInt.P06.sign_hinge_eval
#print axioms LTIntRelease.LTInt.P06.physical_natural_block
-- Paper 419: partial.
#print axioms LTIntRelease.LTInt.P06.Catalogue
#print axioms LTIntRelease.LTInt.P06.NaturalPairs
#print axioms LTIntRelease.LTInt.P06.Confirmed
#print axioms LTIntRelease.LTInt.P06.price
#print axioms LTIntRelease.LTInt.P06.count
#print axioms LTIntRelease.LTInt.P06.costAt
#print axioms LTIntRelease.LTInt.P06.confirmedSet
#print axioms LTIntRelease.LTInt.P06.naturalSet
#print axioms LTIntRelease.LTInt.P06.budgetOK
-- Paper 420: partial.
#print axioms LTIntRelease.LTInt.P06.price_some_spec
#print axioms LTIntRelease.LTInt.P06.price_none_iff
#print axioms LTIntRelease.LTInt.P06.confirmed_price
#print axioms LTIntRelease.LTInt.P06.count_indicator
#print axioms LTIntRelease.LTInt.P06.count_full_iff
#print axioms LTIntRelease.LTInt.P06.all_selections_full_iff
#print axioms LTIntRelease.LTInt.P06.confirmed_natural
#print axioms LTIntRelease.LTInt.P06.confirmed_selection_mono
#print axioms LTIntRelease.LTInt.P06.Catalogue.label_sound
-- Paper 421: partial.
#print axioms LTIntRelease.LTInt.P06.works_restrict
#print axioms LTIntRelease.LTInt.P06.restriction_preserves_witness
#print axioms LTIntRelease.LTInt.P06.profile_price_transfer
#print axioms LTIntRelease.LTInt.P06.profile_cost_transfer_count
#print axioms LTIntRelease.LTInt.P06.profile_no_price_reverse
-- Paper 422: not formalized.
-- Paper 423: partial.
#print axioms LTIntRelease.LTInt.P06.regression_xor_not_left
#print axioms LTIntRelease.LTInt.P06.regression_xor_not_right
-- Paper 424: full.
#print axioms LTIntRelease.LTInt.P06.incomplete_count_bounds
-- Paper 425: partial.
#print axioms LTIntRelease.LTInt.P06.nearest_signature_strict
#print axioms LTIntRelease.LTInt.P06.two_error_bound
#print axioms LTIntRelease.LTInt.P06.blockwise_mix_transport
-- Paper 426: full.
#print axioms LTIntRelease.LTInt.P06.attained_tuple_card_le
-- Paper 427: partial.
-- Paper 428: partial.
#print axioms LTIntRelease.LTInt.P01R.marginals_not_determine
#print axioms LTIntRelease.LTInt.P07.live_roles_push
-- Paper 429: partial.
#print axioms LTIntRelease.LTInt.P04.finiteKL_eq_log
#print axioms LTIntRelease.LTInt.P07.diagnostic_row_le
-- Paper 430: partial.
-- Paper 431: partial.
-- Paper 432: partial.
#print axioms LTIntRelease.LTInt.P07.covered_record_operation
#print axioms LTIntRelease.LTInt.P07.history_run_sound
-- Paper 433: full.
#print axioms LTIntRelease.LTInt.P07.controlled_record_exact
-- Paper 434: partial.
-- Paper 435: partial.
-- Paper 436: partial.
#print axioms LTIntRelease.LTInt.P07.uniform_marked_read
#print axioms LTIntRelease.LTInt.P07.diagnostic_gap
#print axioms LTIntRelease.LTInt.P07.finite_gap_select
#print axioms LTIntRelease.LTInt.P05.tree_empirical_frequencies_ae
#print axioms LTIntRelease.LTInt.P05.tree_prefix_actual_recovery
#print axioms LTIntRelease.LTInt.P05.tree_prefix_head_score
#print axioms LTIntRelease.LTInt.P05.semantic_smooth_matrix_fit
#print axioms LTIntRelease.LTInt.P04.interpreted_tv_contract
-- Paper 437: partial.
-- Paper 438: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.historyDefect
#print axioms LTIntRelease.LTInt.P07.Asymptotic.structuralDefect
#print axioms LTIntRelease.LTInt.P07.Asymptotic.composition
#print axioms LTIntRelease.LTInt.P07.Asymptotic.historyDefect_bounds
#print axioms LTIntRelease.LTInt.P07.Asymptotic.structuralDefect_bounds
#print axioms LTIntRelease.LTInt.P07.Asymptotic.individual_error_le
#print axioms LTIntRelease.LTInt.P07.Asymptotic.bad_history_mass_le
#print axioms LTIntRelease.LTInt.P07.Asymptotic.physicalTrialDefect
#print axioms LTIntRelease.LTInt.P07.Asymptotic.physicalTrialDefect_bounds
-- Paper 439: partial.
#print axioms LTIntRelease.LTInt.P07.ensemble_regression_uncovered_status
-- Paper 440: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.executionAdvantage
#print axioms LTIntRelease.LTInt.P07.Asymptotic.executionAdvantage_nonneg
-- Paper 441: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.path_error
#print axioms LTIntRelease.LTInt.P07.Asymptotic.step_energy
#print axioms LTIntRelease.LTInt.P07.Asymptotic.gradient_step_energy
#print axioms LTIntRelease.LTInt.P07.Asymptotic.squared_law_error_le_KL
#print axioms LTIntRelease.LTInt.P07.Asymptotic.natural_weighted_bound
-- Paper 442: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_gradient_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_one_step
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_geometric
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_risk_tends_zero
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_length_step
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_distance_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_stays_in_ball
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_converges
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_actual_path
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquired_local_minimum
#print axioms LTIntRelease.LTInt.P07.Asymptotic.acquisition_composition_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.strict_composition_gain
-- Paper 443: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.finite_markov
#print axioms LTIntRelease.LTInt.P07.Asymptotic.finite_union_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.probability_gain_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.general_markov_union
#print axioms LTIntRelease.LTInt.P07.Asymptotic.general_success_probability
-- Paper 444: partial.
#print axioms LTIntRelease.LTInt.P05.weightedRMS_triangle
#print axioms LTIntRelease.LTInt.P05.ensemble_joint_defect_rms
-- Paper 445: partial.
#print axioms LTIntRelease.LTInt.P07.ensembleWeightedBlock_threshold
#print axioms LTIntRelease.LTInt.P07.Asymptotic.separation_from_common_response
-- Paper 446: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directional_alignment
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directional_descent
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_growth_step
#print axioms LTIntRelease.LTInt.P07.Asymptotic.testing_gradient
#print axioms LTIntRelease.LTInt.P07.Asymptotic.natural_gradient_decomposition
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_alignment_operators
#print axioms LTIntRelease.LTInt.P07.Asymptotic.remainder_summable
-- Paper 447: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_sum_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_summable
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_composition_converges
#print axioms LTIntRelease.LTInt.P07.Asymptotic.directed_total_gain
#print axioms LTIntRelease.LTInt.P07.Asymptotic.covered_history_tends_zero
#print axioms LTIntRelease.LTInt.P07.Asymptotic.covered_history_from_advantage
#print axioms LTIntRelease.LTInt.P07.Asymptotic.covered_mass_limit
#print axioms LTIntRelease.LTInt.P07.Asymptotic.uniform_advantage_controls_defect
#print axioms LTIntRelease.LTInt.P07.Asymptotic.contraction_convolution
#print axioms LTIntRelease.LTInt.P07.Asymptotic.contraction_tends_zero
#print axioms LTIntRelease.LTInt.P07.Asymptotic.economic_covered_history
#print axioms LTIntRelease.LTInt.P07.Asymptotic.economic_full_cover
-- Paper 448: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.centered_independent_energy
#print axioms LTIntRelease.LTInt.P07.Asymptotic.weighted_mean_norm_le_rms
#print axioms LTIntRelease.LTInt.P07.Asymptotic.coupled_reader_bound
#print axioms LTIntRelease.LTInt.P07.Asymptotic.bypass_price_gap
#print axioms LTIntRelease.LTInt.P07.Asymptotic.persistent_error_obstruction
-- Paper 449: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.asymptoticTestHom
#print axioms LTIntRelease.LTInt.P07.Asymptotic.individual_error_tends_zero
#print axioms LTIntRelease.LTInt.P07.Asymptotic.normalized_error_reflects_distance
#print axioms LTIntRelease.LTInt.P07.Asymptotic.unit_failure_eventually_absent
#print axioms LTIntRelease.LTInt.P07.Asymptotic.separation_under_uniform_reading
#print axioms LTIntRelease.LTInt.P07.Asymptotic.limit_records_equal
#print axioms LTIntRelease.LTInt.P07.Asymptotic.exact_record_at_limit
#print axioms LTIntRelease.LTInt.P07.Asymptotic.catalogue_limit_implies_asymptotic_test_hom
-- Paper 450: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.economicDefect
#print axioms LTIntRelease.LTInt.P07.Asymptotic.economicDefect_nonneg
-- Paper 451: partial.
#print axioms LTIntRelease.LTInt.P07.Asymptotic.economic_full_cover_asymptotic_test_hom
#print axioms LTIntRelease.LTInt.P07.Asymptotic.divergent_saving_defect_tends_zero
#print axioms LTIntRelease.LTInt.P07.Asymptotic.physicalTrialDefect_limit
-- Paper 452: partial.
#print axioms LTIntRelease.LTabs.A11.physicalRun_close_initial
#print axioms LTIntRelease.LTabs.A11.physicalRun_close
#print axioms LTIntRelease.LTabs.A11.errorFactor
#print axioms LTIntRelease.LTabs.A11.initialFactor
-- Paper 453: not formalized.
-- Paper 454: full.
#print axioms LTIntRelease.LTabs.A11.wordCode
#print axioms LTIntRelease.LTabs.A11.code_separated
#print axioms LTIntRelease.LTabs.A11.code_injective
#print axioms LTIntRelease.LTabs.A11.approximate_code_separated
#print axioms LTIntRelease.LTabs.A11.Interpolation.codeVector
#print axioms LTIntRelease.LTabs.A11.Interpolation.codeVector_inj
-- Paper 455: full.
#print axioms LTIntRelease.LTabs.A11.linearProjection
#print axioms LTIntRelease.LTabs.A11.bounded_projection
#print axioms LTIntRelease.LTabs.A11.Interpolation.tagCount_eq
-- Paper 456: full.
#print axioms LTIntRelease.LTInt.P01R.terms_flatten_inj
#print axioms LTIntRelease.LTInt.P01R.isTerm_iff_nonempty_deriv
#print axioms LTIntRelease.LTInt.P01R.term_weight
#print axioms LTIntRelease.LTInt.P01R.term_not_proper_suffix
-- Paper 457: full.
#print axioms LTIntRelease.LTInt.P03.causalCoefficientImage_eq
-- Paper 458: full.
#print axioms LTIntRelease.LTInt.P03.lagNormalization_rowSum
#print axioms LTIntRelease.LTInt.P03.positiveLag_span_eq
#print axioms LTIntRelease.LTInt.P03.lagPositionEquiv_table
#print axioms LTIntRelease.LTInt.P03.positiveSourceLag_span_eq
#print axioms LTIntRelease.LTInt.P03.causalCoeffSpace_finrank
#print axioms LTIntRelease.LTInt.P03.finiteLag_basis_exists
-- Paper 459: partial.
-- Paper 460: not formalized.
-- Paper 461: not formalized.
-- Paper 462: partial.
#print axioms LTIntRelease.LTInt.P05.semantic_physical_finite_interpolation
-- Paper 463: partial.
#print axioms LTIntRelease.LTInt.P05.natural_selected_minor_injective
#print axioms LTIntRelease.LTInt.P05.natural_table_reader_exists
#print axioms LTIntRelease.LTInt.P05.natural_table_reader_unique_on_span
#print axioms LTIntRelease.LTInt.P05.natural_affine_table_lift
#print axioms LTIntRelease.LTInt.P05.semantic_value_orthonormal_minor
#print axioms LTIntRelease.LTInt.P05.semantic_fresh_rms_new_exact
#print axioms LTIntRelease.LTInt.P05.semantic_homogeneous_minor
#print axioms LTIntRelease.LTInt.P05.semantic_fixed_minor
-- Paper 464: partial.
#print axioms LTIntRelease.LTInt.P05.analytic_minor_no_open_zero
#print axioms LTIntRelease.LTInt.P05.analytic_joint_minor_no_open_failure
#print axioms LTIntRelease.LTInt.P05.pattern_joint_minors_ae
#print axioms LTIntRelease.LTInt.P05.semantic_fresh_table
#print axioms LTIntRelease.LTInt.P05.semantic_block_eval
#print axioms LTIntRelease.LTInt.P05.semantic_bos_position
#print axioms LTIntRelease.LTInt.P05.semantic_separating_mean
#print axioms LTIntRelease.LTInt.P05.semantic_width_budget
#print axioms LTIntRelease.LTInt.P05.semantic_joint_witness
#print axioms LTIntRelease.LTInt.P05.semantic_argmax_margin
#print axioms LTIntRelease.LTInt.P05.semantic_finite_schedule
#print axioms LTIntRelease.LTInt.P05.semantic_smooth_matrix_exists
#print axioms LTIntRelease.LTInt.P05.regression_exact_report_is_exception
#print axioms LTIntRelease.LTInt.P05.semantic_vector_register
-- Paper 465: partial.
-- Paper 466: partial.
-- Paper 467: full.
#print axioms LTIntRelease.LTInt.P05.readerFactor_transport
#print axioms LTIntRelease.LTInt.P05.readerFactor_image_inclusion
#print axioms LTIntRelease.LTInt.P05.readerFactor_defect_chain
-- Paper 468: partial.
#print axioms LTIntRelease.LTInt.P05.contextPseudoMetric_minimal
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_zero_iff
#print axioms LTIntRelease.LTInt.P05.contextGap_partition
#print axioms LTIntRelease.LTInt.P05.context_refinement_terminates
#print axioms LTIntRelease.LTInt.P05.context_refinement_exact
#print axioms LTIntRelease.LTInt.P05.context_gap_step_preserves
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_self
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_nonneg
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_comm
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_triangle
#print axioms LTIntRelease.LTInt.P05.contextPseudoDist_step
-- Paper 469: full.
#print axioms LTIntRelease.LTInt.P05.attention_merge_relative_masses
#print axioms LTIntRelease.LTInt.P05.attention_lost_mass_counterexample
#print axioms LTIntRelease.LTInt.P02.react
-- Paper 470: partial.
-- Paper 471: full.
-- Paper 472: full.
#print axioms LTIntRelease.LTInt.P01R.doob_maximal
-- Paper 473: partial.
#print axioms LTIntRelease.LTInt.P05.actual_phase_posterior
#print axioms LTIntRelease.LTInt.P05.actual_phase_type_margin
-- Paper 474: full.
#print axioms LTIntRelease.LTInt.P05.stable_observed_type
-- Paper 475: partial.
#print axioms LTIntRelease.LTInt.P05.first_old_cache_read
#print axioms LTIntRelease.LTInt.P05.actual_prefix_all_routes
#print axioms LTIntRelease.LTInt.P05.prefix_reconstruct_eq_of_equal_ports
-- Paper 476: partial.
#print axioms LTIntRelease.LTInt.P05.actual_stack_old_kv
-- Paper 477: partial.
#print axioms LTIntRelease.LTInt.P05.directedUse_physicalQ_eq
#print axioms LTIntRelease.LTInt.P05.actual_fixed_directional_bridge
#print axioms LTIntRelease.LTInt.P05.directed_use_positive_of_budget
#print axioms LTIntRelease.LTInt.P05.semantic_group_budget
#print axioms LTIntRelease.LTInt.P05.semantic_collective_signal
#print axioms LTIntRelease.LTInt.P05.semantic_group_margin
#print axioms LTIntRelease.LTInt.P05.semantic_uniform_group
#print axioms LTIntRelease.LTInt.P05.semantic_group_reaction_bound
-- Paper 478: partial.
#print axioms LTIntRelease.LTInt.P05.pattern_rank_orthonormal_targets
#print axioms LTIntRelease.LTInt.P05.pattern_projection_leak
#print axioms LTIntRelease.LTInt.P05.pattern_remaining_reader_bound
#print axioms LTIntRelease.LTInt.P05.pattern_projected_lower_error
#print axioms LTIntRelease.LTInt.P05.semantic_column_contraction
#print axioms LTIntRelease.LTInt.P05.semantic_rank_reaction_price
#print axioms LTIntRelease.LTInt.P05.semantic_information_chain
#print axioms LTIntRelease.LTInt.P05.semantic_demand_risk_lower
#print axioms LTIntRelease.LTInt.P05.semantic_two_logit_contrast
#print axioms LTIntRelease.LTInt.P05.semantic_contrast_projection_lower
#print axioms LTIntRelease.LTInt.P05.pattern_actual_hs_directed
#print axioms LTIntRelease.LTInt.P05.pattern_column_combination_error
#print axioms LTIntRelease.LTInt.P05.pattern_lower_space_budget
#print axioms LTIntRelease.LTInt.P05.pattern_spectral_tail
#print axioms LTIntRelease.LTInt.P05.pattern_spectral_budget
#print axioms LTIntRelease.LTInt.P05.pattern_both_directed_bounds
#print axioms LTIntRelease.LTInt.P05.pattern_exact_deleted_rank
#print axioms LTIntRelease.LTInt.P05.pattern_R6_to_R1
#print axioms LTIntRelease.LTInt.P05.pattern_actual_demand
#print axioms LTIntRelease.LTInt.P05.pattern_actual_vocabulary_row
#print axioms LTIntRelease.LTInt.P05.pattern_weighted_contrast_risk
#print axioms LTIntRelease.LTInt.P05.pattern_last_actual_boundary
#print axioms LTIntRelease.LTInt.P05.pattern_physical_direction
#print axioms LTIntRelease.LTInt.P05.pattern_role_residual
#print axioms LTIntRelease.LTInt.P05.pattern_exact_role_distance
#print axioms LTIntRelease.LTInt.P05.pattern_left_spectrum
#print axioms LTIntRelease.LTInt.P05.regression_rank_strict_threshold
-- Paper 479: partial.
-- Paper 480: partial.
-- Paper 481: partial.
#print axioms LTIntRelease.LTInt.P05.anchored_reader_compact
#print axioms LTIntRelease.LTInt.P05.anchored_reader_maximum
#print axioms LTIntRelease.LTInt.P05.anchored_reaction_best_bound
#print axioms LTIntRelease.LTInt.P05.actual_anchored_vector_certificate
-- Paper 482: partial.
#print axioms LTIntRelease.LTInt.P05.weighted_inverse_risk_bound
#print axioms LTIntRelease.LTInt.P05.partialU_transport_corrected
#print axioms LTIntRelease.LTInt.P05.t156_deleted_class_mean
#print axioms LTIntRelease.LTInt.P05.posterior_recovered_actual_risk
#print axioms LTIntRelease.LTInt.P05.actual_projected_residual_MI_squared
#print axioms LTIntRelease.LTInt.P05.actual_partial_residual_MI_bound
#print axioms LTIntRelease.LTInt.P05.posterior_simplex_projected_risk
#print axioms LTIntRelease.LTInt.P05.posterior_exact_reading_factor
#print axioms LTIntRelease.LTInt.P05.residual_MI_directional_transfer_gap
#print axioms LTIntRelease.LTInt.P05.t156_natural_response
#print axioms LTIntRelease.LTInt.P05.t156_deleted_response
#print axioms LTIntRelease.LTInt.P05.t156_covariance_contrast
#print axioms LTIntRelease.LTInt.P05.t156_hessian_contraction
-- Paper 483: partial.
-- Paper 484: partial.
#print axioms LTIntRelease.LTInt.P05.lower_factor_reader_excess
#print axioms LTIntRelease.LTInt.P05.natural_swap_KL
#print axioms LTIntRelease.LTInt.P05.natural_donor_risk_identity
#print axioms LTIntRelease.LTInt.P05.finite_KL_partition_chain
#print axioms LTIntRelease.LTInt.P05.staged_donor_actual_conditional
#print axioms LTIntRelease.LTInt.P05.staged_natural_pair_change
#print axioms LTIntRelease.LTInt.P05.contextual_full_refinement_chain
#print axioms LTIntRelease.LTInt.P05.contextual_positive_natural_pair
#print axioms LTIntRelease.LTInt.P05.actual_refined_chain_law
#print axioms LTIntRelease.LTInt.P05.observed_stage_positive_stable
#print axioms LTIntRelease.LTInt.P05.staged_information_actual_posterior
#print axioms LTIntRelease.LTInt.P05.contextual_factor_information_entropy
-- Paper 485: partial.
#print axioms LTIntRelease.LTInt.P05.index_actual_prefix_joint
#print axioms LTIntRelease.LTInt.P05.index_actual_prefix_mass
#print axioms LTIntRelease.LTInt.P05.index_actual_next_token_law
#print axioms LTIntRelease.LTInt.P05.index_actual_scheduled_law
#print axioms LTIntRelease.LTInt.P05.index_actual_law_mass
#print axioms LTIntRelease.LTInt.P05.index_description_denotation
#print axioms LTIntRelease.LTInt.P05.index_atom_truth
#print axioms LTIntRelease.LTInt.P05.index_complete_lexical_schedule
#print axioms LTIntRelease.LTInt.P05.index_full_B2_segment
#print axioms LTIntRelease.LTInt.P05.index_world_total
-- Paper 486: partial.
#print axioms LTIntRelease.LTInt.P05.active_stack_reconstruction
#print axioms LTIntRelease.LTInt.P05.dense_actual_stack_suffix_exact
#print axioms LTIntRelease.LTInt.P05.dense_actual_readout_factor
#print axioms LTIntRelease.LTInt.P05.dense_stack_uniform_stability
#print axioms LTIntRelease.LTInt.P05.dense_port_finite_code
#print axioms LTIntRelease.LTInt.P05.dense_index_rebuilt_logits_actual
#print axioms LTIntRelease.LTInt.P05.index_uniform_port_eps_strict
#print axioms LTIntRelease.LTInt.P05.index_witness_resource_envelope
-- Paper 487: partial.
#print axioms LTIntRelease.LTInt.P05.actual_T95_variable_roles
#print axioms LTIntRelease.LTInt.P05.actual_T95_fixed_roles
#print axioms LTIntRelease.LTInt.P05.T95_risk_threshold
#print axioms LTIntRelease.LTInt.P05.exact_port_log_budget
#print axioms LTIntRelease.LTInt.P05.index_T95_actual_port_risk
#print axioms LTIntRelease.LTInt.P05.index_T95_separate_risk_lower
#print axioms LTIntRelease.LTInt.P05.exact_port_cover_code
#print axioms LTIntRelease.LTInt.P05.index_inverse_entropy_exists_unique
#print axioms LTIntRelease.LTInt.P05.port_ball_real_scale
#print axioms LTIntRelease.LTInt.P05.exact_port_pack_bound
#print axioms LTIntRelease.LTInt.P05.exact_port_cover
-- Paper 488: partial.
#print axioms LTIntRelease.LTInt.P05.index_T97_actual_collective_gap
#print axioms LTIntRelease.LTInt.P05.dense_index_actual_Q_factor
#print axioms LTIntRelease.LTInt.P05.dense_index_joint_response_requires_actual_Q
#print axioms LTIntRelease.LTInt.P05.index_witness_T97_at_size
#print axioms LTIntRelease.LTInt.P05.index_witness_T97_eventual
#print axioms LTIntRelease.LTInt.P05.collective_uses_natural_value
#print axioms LTIntRelease.LTInt.P05.collective_preserves_separate
-- Paper 489: partial.
#print axioms LTIntRelease.LTInt.P05.actual_F1
#print axioms LTIntRelease.LTInt.P05.query_representative_code_recovers
#print axioms LTIntRelease.LTInt.P05.actual_history_pack_separation
#print axioms LTIntRelease.LTInt.P05.robust_reconstruction_step
#print axioms LTIntRelease.LTInt.P05.actual_F2_from_margin
#print axioms LTIntRelease.LTInt.P05.backward_tolerances
#print axioms LTIntRelease.LTInt.P05.adaptive_some_round_above_roles
#print axioms LTIntRelease.LTInt.P05.exact_code_entropy
-- Paper 490: partial.
#print axioms LTIntRelease.LTInt.P05.actual_F3
#print axioms LTIntRelease.LTInt.P05.actual_F4
#print axioms LTIntRelease.LTInt.P05.actual_F5_pair
#print axioms LTIntRelease.LTInt.P05.actual_F6
#print axioms LTIntRelease.LTInt.P05.posterior_reaction_bound
#print axioms LTIntRelease.LTInt.P05.actual_F7
#print axioms LTIntRelease.LTInt.P05.actual_F8
#print axioms LTIntRelease.LTInt.P05.excess_address_classes_joint_indicator
#print axioms LTIntRelease.LTInt.P05.addressMI_canonical
#print axioms LTIntRelease.LTInt.P05.additive_indicator_one_role
#print axioms LTIntRelease.LTInt.P05.all_additive_indicators_role_bound
#print axioms LTIntRelease.LTInt.P05.later_address_round_entropy
#print axioms LTIntRelease.LTInt.P05.posteriorSign_row_bound
#print axioms LTIntRelease.LTInt.P05.posteriorSign_information
#print axioms LTIntRelease.LTInt.P05.uniform_bit_entropy
#print axioms LTIntRelease.LTInt.P05.bitSign_sq
#print axioms LTIntRelease.LTInt.P05.bitSign_abs
#print axioms LTIntRelease.LTInt.P05.weighted_abs_sum_sq
#print axioms LTIntRelease.LTInt.P05.signed_response_conditioning
#print axioms LTIntRelease.LTInt.P05.natural_signed_response_lower
-- Paper 491: partial.
#print axioms LTIntRelease.LTInt.P05.actual_two_stage_index_read
#print axioms LTIntRelease.LTInt.P05.index_actual_two_block_nll_witness
#print axioms LTIntRelease.LTInt.P05.index_model_logits_exact
#print axioms LTIntRelease.LTInt.P05.index_witness_final_risk_small
#print axioms LTIntRelease.LTInt.P05.index_T98_strict_separate_comparison
#print axioms LTIntRelease.LTInt.P05.index_ordinary_nll_identity
#print axioms LTIntRelease.LTInt.P05.polynomial_silu_eval_exact
#print axioms LTIntRelease.LTInt.P05.polynomial_swiglu_eval_exact
#print axioms LTIntRelease.LTInt.P05.second_att_register
-- Paper 492: partial.
#print axioms LTIntRelease.LTInt.P05.learned_token_law_identifies
#print axioms LTIntRelease.LTInt.P05.learned_actual_upward_message
#print axioms LTIntRelease.LTInt.P05.learned_actual_downward_message
#print axioms LTIntRelease.LTInt.P05.learned_operational_causal_law
#print axioms LTIntRelease.LTInt.P05.learned_actual_completed_text_pair
#print axioms LTIntRelease.LTInt.P05.tree_common_grid_models
#print axioms LTIntRelease.LTInt.P05.tree_token_only_ae_selection
#print axioms LTIntRelease.LTInt.P05.tree_common_group_logits_exact
#print axioms LTIntRelease.LTInt.P05.tree_joint_selection_all_reads_ae
#print axioms LTIntRelease.LTInt.P05.tree_joint_certificate_selected_reads
#print axioms LTIntRelease.LTInt.P05.tree_joint_preobserved_family_exists
#print axioms LTIntRelease.LTInt.P05.tree_joint_grid_certificate_exists
#print axioms LTIntRelease.LTInt.P05.tree_joint_grid_all_nodes_eventual
#print axioms LTIntRelease.LTInt.P05.tree_prefix_head_raw
#print axioms LTIntRelease.LTInt.P05.tree_prefix_head_write
#print axioms LTIntRelease.LTInt.P05.tree_prefix_block_residual
#print axioms LTIntRelease.LTInt.P05.tree_prefix_raw_restrict
-- Paper 493: partial.
-- Paper 494: partial.
#print axioms LTIntRelease.LTInt.P06.key_mass_factor
#print axioms LTIntRelease.LTInt.P06.value_mass_factor
#print axioms LTIntRelease.LTInt.P06.cache_pair_equal
#print axioms LTIntRelease.LTInt.P06.cache_mass_sum
#print axioms LTIntRelease.LTInt.P06.finite_moments_identify
#print axioms LTIntRelease.LTInt.P06.cache_moments_identify
#print axioms LTIntRelease.LTInt.P06.weighted_moment_identify
#print axioms LTIntRelease.LTInt.P06.constant_value_normalized
#print axioms LTIntRelease.LTInt.P06.normalized_eq_iff_cross
#print axioms LTIntRelease.LTInt.P06.keyMass
#print axioms LTIntRelease.LTInt.P06.valueMass
#print axioms LTIntRelease.LTInt.P06.normalizedRead
-- Paper 495: partial.
-- Paper 496: partial.
#print axioms LTIntRelease.LTInt.P06.normalized_difference_bound
-- Paper 497: partial.
-- Paper 498: partial.
