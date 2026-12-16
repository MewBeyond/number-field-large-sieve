import Conventions

/-! Export the definitions and results used in the statement audit.
The dependency checks cover every public declaration named in the sources. -/

#print IdealSieve.NumberFieldJointRadical
#print IdealSieve.Budget
#print IdealSieve.contact
#print IdealSieve.joint
#print IdealSieve.height
#print IdealSieve.den
#print IdealSieve.num
#print IdealSieve.codifferent
#print IdealSieve.Freq
#print IdealSieve.project
#print IdealSieve.conductor
#print IdealSieve.Allowed
#print IdealSieve.Inside
#print IdealSieve.Hits
#print IdealSieve.family
#print IdealSieve.box
#print IdealSieve.character
#print IdealSieve.transform
#print IdealSieve.energy
#print IdealSieve.Full
#print IdealSieve.primitive
#print IdealSieve.ideals
#print IdealSieve.powers
#print IdealSieve.fullFamily
#print IdealSieve.disc
#print IdealSieve.generators
#print IdealSieve.reducedResidues
#print IdealSieve.elementTransform
#print IdealSieve.elementSum
#print IdealSieve.rect
#print IdealSieve.content
#print IdealSieve.absoluteLog
#print IdealSieve.placeStep
#print IdealSieve.Standard.Point
#print IdealSieve.Standard.annihilator
#print IdealSieve.Standard.spectrum
#print IdealSieve.Standard.near
#print IdealSieve.Standard.window
#print IdealSieve.Standard.wave
#print IdealSieve.Standard.integralSum
#print IdealSieve.Standard.squareSum
#print IdealSieve.Standard.sampled
#print IdealSieve.Standard.roots
#print IdealSieve.Standard.fibre
#print IdealSieve.Standard.thick
#print IdealSieve.Standard.iterated
#print IdealSieve.Standard.rectangle
#print IdealSieve.Standard.normDisc
#print IdealSieve.Standard.moduli
#print IdealSieve.Standard.elements

#check IdealSieve.ideal_radical
#check IdealSieve.finite_ratio
#check IdealSieve.finite_height_factor
#check IdealSieve.den_product
#check IdealSieve.height_by_places
#check IdealSieve.absoluteLog_eq
#check IdealSieve.joint_by_places
#check IdealSieve.marked_places
#check IdealSieve.log_conversion
#check IdealSieve.jr_places_iff
#check IdealSieve.jr_of_rational_polynomial
#check IdealSieve.grid_bound
#check IdealSieve.ratio_height_lower
#check IdealSieve.ratio_saving
#check IdealSieve.joint_mass
#check IdealSieve.tuple_ceiling
#check IdealSieve.patch_bound
#check IdealSieve.conductor_eq_one_iff
#check IdealSieve.conductor_ne_zero
#check IdealSieve.mem_codifferent
#check IdealSieve.mem_conductor_project
#check IdealSieve.exists_scale
#check IdealSieve.project_eq_iff_coords
#check IdealSieve.traceEquiv_project
#check IdealSieve.primitive_card
#check IdealSieve.primitive_le
#check IdealSieve.killed_card
#check IdealSieve.prime_mass
#check IdealSieve.local_count
#check IdealSieve.critical_balls
#check IdealSieve.sampled_energy
#check IdealSieve.sieve_of_density
#check IdealSieve.budget_sieve
#check IdealSieve.radical_sieve
#check IdealSieve.power_sieve
#check IdealSieve.full_iff
#check IdealSieve.full_sieve
#check IdealSieve.exists_sqrt_discr
#check IdealSieve.quadratic_codifferent
#check IdealSieve.codifferent_eq_line
#check IdealSieve.residuePoint_bijOn
#check IdealSieve.mem_reduced_power
#check IdealSieve.element_power_sum
#check IdealSieve.element_identity
#check IdealSieve.imaginary_unit_order
#check IdealSieve.element_sieve
#check IdealSieve.balance
#check IdealSieve.conductor_unit
#check IdealSieve.character_unit
#check IdealSieve.rectangle_radical
#check IdealSieve.rectangle_power
#check IdealSieve.rectangle_full
#check IdealSieve.unrestricted_sieve
#check IdealSieve.principal_power_count
#check IdealSieve.power_count_lower
#check IdealSieve.power_count_upper
#check IdealSieve.power_lower
#check IdealSieve.full_lower
#check IdealSieve.element_lower
#check IdealSieve.Standard.trace_test
#check IdealSieve.Standard.spectrum_finite
#check IdealSieve.Standard.window_finite
#check IdealSieve.Standard.standard_finiteness
#check IdealSieve.Standard.wave_project
#check IdealSieve.Standard.integralSum_eq
#check IdealSieve.Standard.unit_criterion
#check IdealSieve.Standard.disc_by_embedding
#check IdealSieve.Standard.elements_eq
#check IdealSieve.Standard.comparison
#check IdealSieve.Standard.power_comparison
#check IdealSieve.Standard.element_comparison
#check IdealSieve.local_statement_iff
#check IdealSieve.global_statement_iff
#check IdealSieve.standard_theorem_one
#check IdealSieve.standard_power
#check IdealSieve.standard_full
#check IdealSieve.standard_elements
#check IdealSieve.standard_rectangle_radical
#check IdealSieve.standard_rectangle_power
#check IdealSieve.standard_rectangle_full

#print axioms IdealSieve.Fr
#print axioms IdealSieve.line
#print axioms IdealSieve.multipliers
#print axioms IdealSieve.mem_multipliers
#print axioms IdealSieve.den
#print axioms IdealSieve.mem_den
#print axioms IdealSieve.den_ne_zero
#print axioms IdealSieve.line_mul_le
#print axioms IdealSieve.le_multipliers
#print axioms IdealSieve.line_den_le_one
#print axioms IdealSieve.num
#print axioms IdealSieve.num_spec
#print axioms IdealSieve.line_mul
#print axioms IdealSieve.line_one
#print axioms IdealSieve.num_eq_den_inv
#print axioms IdealSieve.num_ne_zero
#print axioms IdealSieve.den_one_sub
#print axioms IdealSieve.mass
#print axioms IdealSieve.mass_one
#print axioms IdealSieve.mass_nonneg
#print axioms IdealSieve.mass_pos
#print axioms IdealSieve.mass_mono
#print axioms IdealSieve.mass_mul
#print axioms IdealSieve.mass_pow
#print axioms IdealSieve.mass_prod
#print axioms IdealSieve.vol
#print axioms IdealSieve.vol_prod
#print axioms IdealSieve.vol_pos
#print axioms IdealSieve.vol_div
#print axioms IdealSieve.mass_scaled
#print axioms IdealSieve.mass_num

#print axioms IdealSieve.ratio
#print axioms IdealSieve.ratio_ne_zero
#print axioms IdealSieve.one_sub_ratio
#print axioms IdealSieve.ratio_ne_one
#print axioms IdealSieve.ratio_inj
#print axioms IdealSieve.mul_den_mem_one
#print axioms IdealSieve.line_difference
#print axioms IdealSieve.ratio_mul_difference
#print axioms IdealSieve.ratio_den
#print axioms IdealSieve.ratio_num_dvd
#print axioms IdealSieve.one_sub_ratio_num_dvd
#print axioms IdealSieve.ratio_den_mass

#print axioms IdealSieve.supportMass
#print axioms IdealSieve.supportMass_pos
#print axioms IdealSieve.supportMass_mono
#print axioms IdealSieve.supportMass_le
#print axioms IdealSieve.contact
#print axioms IdealSieve.joint
#print axioms IdealSieve.shared_factor_dvd
#print axioms IdealSieve.contact_ratio_dvd
#print axioms IdealSieve.joint_dvd
#print axioms IdealSieve.joint_mass

#print axioms IdealSieve.deg
#print axioms IdealSieve.deg_pos
#print axioms IdealSieve.place_nonneg
#print axioms IdealSieve.places_prod_le
#print axioms IdealSieve.vol_le
#print axioms IdealSieve.vol_scaled_le
#print axioms IdealSieve.height
#print axioms IdealSieve.height_pos
#print axioms IdealSieve.vol_height_le
#print axioms IdealSieve.ratio_height_lower
#print axioms IdealSieve.arch_ratio
#print axioms IdealSieve.ratio_height_upper
#print axioms IdealSieve.anchor_bound
#print axioms IdealSieve.ratio_saving

#print axioms IdealSieve.NumberFieldJointRadical
#print axioms IdealSieve.grid_bound
#print axioms IdealSieve.scale_ceiling
#print axioms IdealSieve.multiply_savings

#print axioms IdealSieve.Budget
#print axioms IdealSieve.Budget.of_dvd
#print axioms IdealSieve.Budget.rectangle
#print axioms IdealSieve.Patch
#print axioms IdealSieve.Patch.near
#print axioms IdealSieve.tuple_ceiling
#print axioms IdealSieve.ratio_grid
#print axioms IdealSieve.patch_large
#print axioms IdealSieve.factorial_mem
#print axioms IdealSieve.bounded_den_finite
#print axioms IdealSieve.patch_bound

#print axioms IdealSieve.codifferent
#print axioms IdealSieve.integer_le_codifferent
#print axioms IdealSieve.mem_codifferent
#print axioms IdealSieve.traceLattice
#print axioms IdealSieve.Freq
#print axioms IdealSieve.project
#print axioms IdealSieve.project_surjective
#print axioms IdealSieve.project_eq_zero
#print axioms IdealSieve.project_eq
#print axioms IdealSieve.lift
#print axioms IdealSieve.project_lift
#print axioms IdealSieve.conductor
#print axioms IdealSieve.mem_conductor
#print axioms IdealSieve.conductor_project
#print axioms IdealSieve.mem_conductor_project
#print axioms IdealSieve.conductor_dvd_den
#print axioms IdealSieve.conductor_ne_zero
#print axioms IdealSieve.conductor_eq_one_iff
#print axioms IdealSieve.exists_scale
#print axioms IdealSieve.scaled_budget

#print axioms IdealSieve.Index
#print axioms IdealSieve.card_index
#print axioms IdealSieve.dual
#print axioms IdealSieve.coords
#print axioms IdealSieve.integralCoords
#print axioms IdealSieve.coords_apply
#print axioms IdealSieve.coords_reconstruct
#print axioms IdealSieve.integralCoords_cast
#print axioms IdealSieve.trace_dot
#print axioms IdealSieve.integralCoords_trace
#print axioms IdealSieve.integralCoords_reconstruct
#print axioms IdealSieve.mem_codifferent_iff_coords
#print axioms IdealSieve.project_eq_iff_coords

#print axioms IdealSieve.CircleQ
#print axioms IdealSieve.project_eq_iff_circle
#print axioms IdealSieve.circleMap
#print axioms IdealSieve.circleMap_project
#print axioms IdealSieve.circleMap_inj
#print axioms IdealSieve.circleMap_onto
#print axioms IdealSieve.traceEquiv
#print axioms IdealSieve.traceEquiv_project
#print axioms IdealSieve.reduced
#print axioms IdealSieve.coords_reduced
#print axioms IdealSieve.project_reduced
#print axioms IdealSieve.point
#print axioms IdealSieve.point_mem
#print axioms IdealSieve.point_injective

#print axioms IdealSieve.frame
#print axioms IdealSieve.frame_ge_one
#print axioms IdealSieve.frame_le
#print axioms IdealSieve.arch_from_coords
#print axioms IdealSieve.arch_reduced
#print axioms IdealSieve.arch_point_difference
#print axioms IdealSieve.trace_bound
#print axioms IdealSieve.traceSize
#print axioms IdealSieve.traceSize_ge_one
#print axioms IdealSieve.integer_coord_bound
#print axioms IdealSieve.place_mul
#print axioms IdealSieve.place_add_le
#print axioms IdealSieve.place_nat
#print axioms IdealSieve.place_near
#print axioms IdealSieve.radius
#print axioms IdealSieve.radius_one_le
#print axioms IdealSieve.radius_pow
#print axioms IdealSieve.radius_pos

#print axioms IdealSieve.Centre
#print axioms IdealSieve.Inside
#print axioms IdealSieve.Hits
#print axioms IdealSieve.lift_bound
#print axioms IdealSieve.ball_bound
#print axioms IdealSieve.Allowed
#print axioms IdealSieve.scale_eq
#print axioms IdealSieve.scale_ge_one
#print axioms IdealSieve.local_count

#print axioms IdealSieve.phase
#print axioms IdealSieve.phase_zero
#print axioms IdealSieve.phase_int
#print axioms IdealSieve.phase_add
#print axioms IdealSieve.phase_neg
#print axioms IdealSieve.phase_sub
#print axioms IdealSieve.phase_nat_mul
#print axioms IdealSieve.norm_phase
#print axioms IdealSieve.phase_sum
#print axioms IdealSieve.phase_eq_one_iff
#print axioms IdealSieve.phase_separated
#print axioms IdealSieve.norm_phase_sub_one

#print axioms IdealSieve.gridChar
#print axioms IdealSieve.gridChar_ortho
#print axioms IdealSieve.Grid
#print axioms IdealSieve.wave
#print axioms IdealSieve.gridWave
#print axioms IdealSieve.gridWave_ortho
#print axioms IdealSieve.grid_energy

#print axioms IdealSieve.phasePrefix
#print axioms IdealSieve.increment
#print axioms IdealSieve.sum_increment
#print axioms IdealSieve.weight
#print axioms IdealSieve.weight_nonneg
#print axioms IdealSieve.increment_bound
#print axioms IdealSieve.sum_weight
#print axioms IdealSieve.gridWeight
#print axioms IdealSieve.gridWeight_nonneg
#print axioms IdealSieve.sum_gridWeight
#print axioms IdealSieve.gridIncrement
#print axioms IdealSieve.gridIncrement_bound
#print axioms IdealSieve.wave_residual
#print axioms IdealSieve.residual
#print axioms IdealSieve.wave_split
#print axioms IdealSieve.tailSum
#print axioms IdealSieve.wave_expansion

#print axioms IdealSieve.weighted_sum_sq
#print axioms IdealSieve.tail_energy
#print axioms IdealSieve.sum_on_cells
#print axioms IdealSieve.sampleFactor
#print axioms IdealSieve.sampleFactor_pos
#print axioms IdealSieve.sampled_energy
#print axioms IdealSieve.locate
#print axioms IdealSieve.locate_bounds
#print axioms IdealSieve.diff_in_cell

#print axioms IdealSieve.bounded_conductor_finite
#print axioms IdealSieve.family
#print axioms IdealSieve.mem_family
#print axioms IdealSieve.hits
#print axioms IdealSieve.mem_hits
#print axioms IdealSieve.critical_balls
#print axioms IdealSieve.bounded_integer_finite
#print axioms IdealSieve.box_finite
#print axioms IdealSieve.box
#print axioms IdealSieve.mem_box
#print axioms IdealSieve.character
#print axioms IdealSieve.phase_equiv
#print axioms IdealSieve.character_project
#print axioms IdealSieve.character_zero
#print axioms IdealSieve.transform
#print axioms IdealSieve.energy
#print axioms IdealSieve.energy_nonneg

#print axioms IdealSieve.coord_width
#print axioms IdealSieve.box_width
#print axioms IdealSieve.shift_grid
#print axioms IdealSieve.character_dot
#print axioms IdealSieve.transform_shift

#print axioms IdealSieve.cell
#print axioms IdealSieve.residual_cell
#print axioms IdealSieve.cell_close
#print axioms IdealSieve.density
#print axioms IdealSieve.boxFactor
#print axioms IdealSieve.boxFactor_pos
#print axioms IdealSieve.choose_mesh

#print axioms IdealSieve.sieveFactor
#print axioms IdealSieve.sieveFactor_pos
#print axioms IdealSieve.sieve_of_density
#print axioms IdealSieve.budget_sieve
#print axioms IdealSieve.subfamily_sieve
#print axioms IdealSieve.radical_sieve

#print axioms IdealSieve.ideals
#print axioms IdealSieve.mem_ideals
#print axioms IdealSieve.primitive
#print axioms IdealSieve.mem_primitive
#print axioms IdealSieve.ideal_pow_inj
#print axioms IdealSieve.powers
#print axioms IdealSieve.mem_powers
#print axioms IdealSieve.power_sum
#print axioms IdealSieve.power_allowed
#print axioms IdealSieve.Full
#print axioms IdealSieve.full_iff
#print axioms IdealSieve.fullFamily
#print axioms IdealSieve.mem_fullFamily
#print axioms IdealSieve.full_allowed

#print axioms IdealSieve.power_exponent
#print axioms IdealSieve.full_exponent
#print axioms IdealSieve.power_subset_estimate
#print axioms IdealSieve.power_sieve
#print axioms IdealSieve.full_subset_estimate
#print axioms IdealSieve.full_sieve

#print axioms IdealSieve.quadratic_index
#print axioms IdealSieve.quadratic_trace
#print axioms IdealSieve.wedge
#print axioms IdealSieve.wedge_square
#print axioms IdealSieve.exists_sqrt_discr
#print axioms IdealSieve.sqrt_discr_ne_zero
#print axioms IdealSieve.wedge_trace

#print axioms IdealSieve.integral_iff_repr
#print axioms IdealSieve.integral_aut
#print axioms IdealSieve.wedge_codifferent
#print axioms IdealSieve.quadratic_codifferent
#print axioms IdealSieve.codifferent_eq_line

#print axioms IdealSieve.principal
#print axioms IdealSieve.mem_principal
#print axioms IdealSieve.principal_ne_zero
#print axioms IdealSieve.principal_pow
#print axioms IdealSieve.coe_nonzero
#print axioms IdealSieve.principal_mass
#print axioms IdealSieve.Residue
#print axioms IdealSieve.representative
#print axioms IdealSieve.mk_representative
#print axioms IdealSieve.unit_mk_iff
#print axioms IdealSieve.finite_residue
#print axioms IdealSieve.reducedResidues
#print axioms IdealSieve.mem_reducedResidues
#print axioms IdealSieve.mem_reduced_power

#print axioms IdealSieve.integral_fraction_iff
#print axioms IdealSieve.residuePoint
#print axioms IdealSieve.principal_project_zero
#print axioms IdealSieve.principal_project_eq
#print axioms IdealSieve.residuePoint_mk
#print axioms IdealSieve.residuePoint_injective
#print axioms IdealSieve.residuePoint_ann
#print axioms IdealSieve.residuePoint_primitive

#print axioms IdealSieve.residuePoint_onto
#print axioms IdealSieve.residuePoint_bijOn
#print axioms IdealSieve.sum_reducedResidues
#print axioms IdealSieve.elementTransform
#print axioms IdealSieve.elementTransform_eq
#print axioms IdealSieve.element_power_sum

#print axioms IdealSieve.principalRoots
#print axioms IdealSieve.mem_principalRoots
#print axioms IdealSieve.disc
#print axioms IdealSieve.generators
#print axioms IdealSieve.unique_place
#print axioms IdealSieve.quadratic_vol
#print axioms IdealSieve.mem_disc
#print axioms IdealSieve.mem_generators
#print axioms IdealSieve.generator_root
#print axioms IdealSieve.imaginary_units_finite
#print axioms IdealSieve.generator_card
#print axioms IdealSieve.sum_generators

#print axioms IdealSieve.elementSum
#print axioms IdealSieve.element_identity
#print axioms IdealSieve.element_sieve

#print axioms IdealSieve.one_le_mass
#print axioms IdealSieve.separation
#print axioms IdealSieve.cell_spacing
#print axioms IdealSieve.unrestricted_sieve

#print axioms IdealSieve.log_cover
#print axioms IdealSieve.log_cover_all
#print axioms IdealSieve.content
#print axioms IdealSieve.balance

#print axioms IdealSieve.rect
#print axioms IdealSieve.mem_rect
#print axioms IdealSieve.conductor_unit
#print axioms IdealSieve.character_unit
#print axioms IdealSieve.energy_unit
#print axioms IdealSieve.transform_unit
#print axioms IdealSieve.rect_into_box

#print axioms IdealSieve.rectangle_estimate
#print axioms IdealSieve.rectangle_radical
#print axioms IdealSieve.rectangle_power
#print axioms IdealSieve.rectangle_full

#print axioms IdealSieve.killed
#print axioms IdealSieve.mem_killed
#print axioms IdealSieve.project_killed
#print axioms IdealSieve.codifferent_ne_zero
#print axioms IdealSieve.killed_model
#print axioms IdealSieve.killed_card

#print axioms IdealSieve.prime_factor
#print axioms IdealSieve.distinct_prime
#print axioms IdealSieve.sift
#print axioms IdealSieve.mem_sift
#print axioms IdealSieve.sift_mul
#print axioms IdealSieve.sift_insert
#print axioms IdealSieve.sift_all
#print axioms IdealSieve.sift_card
#print axioms IdealSieve.primitive_card
#print axioms IdealSieve.primitive_le
#print axioms IdealSieve.prime_mass

#print axioms IdealSieve.ideals_count_eq
#print axioms IdealSieve.principal_count_eq
#print axioms IdealSieve.one_principal
#print axioms IdealSieve.ideals_upper
#print axioms IdealSieve.principal_lower

#print axioms IdealSieve.telescoping_sq
#print axioms IdealSieve.reciprocal_sq
#print axioms IdealSieve.multiples_bound
#print axioms IdealSieve.loadSum
#print axioms IdealSieve.loadSum_nonneg
#print axioms IdealSieve.loadSum_mean

#print axioms IdealSieve.short_count
#print axioms IdealSieve.many_principal

#print axioms IdealSieve.exp_loss
#print axioms IdealSieve.primitive_power_lower
#print axioms IdealSieve.principal_power_count
#print axioms IdealSieve.power_count_lower
#print axioms IdealSieve.power_count_upper

#print axioms IdealSieve.basisSize
#print axioms IdealSieve.basisSize_pos
#print axioms IdealSieve.zero_in_disc
#print axioms IdealSieve.small_coords_in_disc
#print axioms IdealSieve.disc_lower

#print axioms IdealSieve.principalSum
#print axioms IdealSieve.principalSum_nonneg
#print axioms IdealSieve.spike
#print axioms IdealSieve.spike_energy
#print axioms IdealSieve.spike_transform
#print axioms IdealSieve.spike_sum
#print axioms IdealSieve.ones_energy
#print axioms IdealSieve.ones_sum
#print axioms IdealSieve.principal_lower_test

#print axioms IdealSieve.power_lower
#print axioms IdealSieve.powers_in_full
#print axioms IdealSieve.full_lower
#print axioms IdealSieve.element_lower

#print axioms IdealSieve.mass_two
#print axioms IdealSieve.unit_mass
#print axioms IdealSieve.mass_two_le
#print axioms IdealSieve.unit_same_mod_two
#print axioms IdealSieve.imaginary_unit_order

#print axioms IdealSieve.ideal_radical
#print axioms IdealSieve.no_common_prime
#print axioms IdealSieve.den_at_place
#print axioms IdealSieve.unit_at_place
#print axioms IdealSieve.contact_at_place

#print axioms IdealSieve.numerator_cross
#print axioms IdealSieve.primary_mul
#print axioms IdealSieve.primary_one
#print axioms IdealSieve.primary_ge_one
#print axioms IdealSieve.finite_place_unit
#print axioms IdealSieve.finite_ratio
#print axioms IdealSieve.finite_height_factor
#print axioms IdealSieve.den_product
#print axioms IdealSieve.height_by_places

#print axioms IdealSieve.placeStep
#print axioms IdealSieve.contact_prod_ne_zero
#print axioms IdealSieve.marked_places
#print axioms IdealSieve.joint_by_places

#print axioms IdealSieve.absoluteLog
#print axioms IdealSieve.finite_log
#print axioms IdealSieve.absoluteLog_eq
#print axioms IdealSieve.log_conversion

#print axioms IdealSieve.jr_places_iff
#print axioms IdealSieve.jr_of_rational_polynomial

#print axioms IdealSieve.Standard.Point
#print axioms IdealSieve.Standard.annihilator
#print axioms IdealSieve.Standard.annihilator_eq
#print axioms IdealSieve.Standard.trace_test
#print axioms IdealSieve.Standard.spectrum
#print axioms IdealSieve.Standard.near
#print axioms IdealSieve.Standard.window
#print axioms IdealSieve.Standard.spectrum_eq
#print axioms IdealSieve.Standard.window_eq
#print axioms IdealSieve.Standard.near_eq
#print axioms IdealSieve.Standard.spectrum_finite
#print axioms IdealSieve.Standard.near_finite
#print axioms IdealSieve.Standard.window_finite

#print axioms IdealSieve.Standard.wave
#print axioms IdealSieve.Standard.integralSum
#print axioms IdealSieve.Standard.squareSum
#print axioms IdealSieve.Standard.sampled
#print axioms IdealSieve.Standard.wave_project
#print axioms IdealSieve.Standard.integralSum_eq
#print axioms IdealSieve.Standard.squareSum_eq
#print axioms IdealSieve.Standard.sampled_eq

#print axioms IdealSieve.Standard.roots
#print axioms IdealSieve.Standard.fibre
#print axioms IdealSieve.Standard.thick
#print axioms IdealSieve.Standard.iterated
#print axioms IdealSieve.Standard.rectangle
#print axioms IdealSieve.Standard.roots_eq
#print axioms IdealSieve.Standard.fibre_eq
#print axioms IdealSieve.Standard.thick_eq
#print axioms IdealSieve.Standard.rectangle_eq
#print axioms IdealSieve.Standard.iterated_eq
#print axioms IdealSieve.Standard.standard_finiteness

#print axioms IdealSieve.Standard.Residues
#print axioms IdealSieve.Standard.normDisc
#print axioms IdealSieve.Standard.moduli
#print axioms IdealSieve.Standard.elements
#print axioms IdealSieve.Standard.normDisc_eq
#print axioms IdealSieve.Standard.moduli_eq
#print axioms IdealSieve.Standard.residues_eq
#print axioms IdealSieve.Standard.elements_eq
#print axioms IdealSieve.Standard.unit_criterion
#print axioms IdealSieve.Standard.disc_by_embedding

#print axioms IdealSieve.Standard.comparison
#print axioms IdealSieve.Standard.power_comparison
#print axioms IdealSieve.Standard.element_comparison

#print axioms IdealSieve.local_statement_iff
#print axioms IdealSieve.global_statement_iff
#print axioms IdealSieve.standard_theorem_one
#print axioms IdealSieve.standard_power
#print axioms IdealSieve.standard_full
#print axioms IdealSieve.standard_elements
#print axioms IdealSieve.standard_rectangle_radical
#print axioms IdealSieve.standard_rectangle_power
#print axioms IdealSieve.standard_rectangle_full
