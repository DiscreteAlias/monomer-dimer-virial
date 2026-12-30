import Virial
import Lean.Util.CollectAxioms

open Lean

#print axioms Virial.RandomMatching.Connected.Window.three
#print axioms Virial.RandomMatching.Connected.Window.enumerate_edges
#print axioms Virial.RandomMatching.Connected.Window.gather_total
#print axioms Virial.RandomMatching.Connected.Window.gather_size
#print axioms Virial.RandomMatching.Connected.Window.lift_size
#print axioms Virial.RandomMatching.Connected.Window.cross_size
#print axioms Virial.RandomMatching.Connected.Window.transpose
#print axioms Virial.RandomMatching.Connected.Window.branch_total
#print axioms Virial.RandomMatching.Connected.Window.branch_size
#print axioms Virial.RandomMatching.Connected.Window.lower
#print axioms Virial.RandomMatching.Connected.Window.upper
#print axioms Virial.RandomMatching.Connected.Window.identity
#print axioms Virial.RandomMatching.Connected.Window.propagate
#print axioms Virial.RandomMatching.Connected.Window.vector_integer
#print axioms Virial.RandomMatching.Connected.Window.image_integer
#print axioms Virial.RandomMatching.Connected.Window.certificate
#print axioms Virial.RandomMatching.Connected.Window.extremal
#print axioms Virial.RandomMatching.Connected.Window.margin
#print axioms Virial.RandomMatching.Connected.Window.zero_sum
#print axioms Virial.RandomMatching.Connected.Window.rows_zero
#print axioms Virial.RandomMatching.Connected.Window.row_step
#print axioms Virial.RandomMatching.Connected.Window.energy_growth
#print axioms Virial.RandomMatching.Connected.Window.row_growth
#print axioms Virial.RandomMatching.Connected.Window.clean_growth
#print axioms Virial.RandomMatching.Connected.Window.Sstar_bounds
#print axioms Virial.RandomMatching.Connected.Window.Sstar_bound
#print axioms Virial.RandomMatching.Connected.Window.root_spec
#print axioms Virial.RandomMatching.Connected.Window.beta_spec
#print axioms Virial.RandomMatching.Connected.Window.growth_bounds
#print axioms Virial.RandomMatching.Connected.Window.witness_clean
#print axioms Virial.RandomMatching.Connected.Window.sum_diff
#print axioms Virial.RandomMatching.Connected.Window.pi_values
#print axioms Virial.RandomMatching.Connected.Window.start_small
#print axioms Virial.RandomMatching.Connected.Window.seed_small
#print axioms Virial.RandomMatching.Connected.Window.branch_shift
#print axioms Virial.RandomMatching.Connected.Window.ideal_rows
#print axioms Virial.RandomMatching.Connected.Window.start_stats
#print axioms Virial.RandomMatching.Connected.Window.mean_step
#print axioms Virial.RandomMatching.Connected.Window.ideal_decomposition
#print axioms Virial.RandomMatching.Connected.Window.ideal_exact
#print axioms Virial.RandomMatching.Connected.Window.ideal_decay
#print axioms Virial.RandomMatching.Connected.Window.decompose
#print axioms Virial.RandomMatching.Connected.Window.actual_table
#print axioms Virial.RandomMatching.Connected.Window.target_table
#print axioms Virial.RandomMatching.Connected.Window.one_turn
#print axioms Virial.RandomMatching.Connected.Window.witness_mixed
#print axioms Virial.RandomMatching.Connected.Window.witness_path
#print axioms Virial.RandomMatching.Connected.Window.choice_bijective
#print axioms Virial.RandomMatching.Connected.Window.turn_sum
#print axioms Virial.RandomMatching.Connected.Window.pay_sum
#print axioms Virial.RandomMatching.Connected.Window.port_table
#print axioms Virial.RandomMatching.Connected.Window.Fibres.separated
#print axioms Virial.RandomMatching.Connected.Window.Fibres.local_row
#print axioms Virial.RandomMatching.Connected.Window.Fibres.table
#print axioms Virial.RandomMatching.Connected.Window.Fibres.ideal
#print axioms Virial.RandomMatching.Connected.Window.allowance
#print axioms Virial.RandomMatching.Connected.Window.proportions
#print axioms Virial.RandomMatching.Connected.Window.ratios
#print axioms Virial.RandomMatching.Connected.Window.both_rows
#print axioms Virial.RandomMatching.Connected.Window.sampled
#print axioms Virial.RandomMatching.Connected.Window.ampl_bound
#print axioms Virial.RandomMatching.Connected.Window.decay_pos
#print axioms Virial.RandomMatching.Connected.Window.reserve
#print axioms Virial.RandomMatching.Connected.Window.cut_bounds
#print axioms Virial.RandomMatching.Connected.Window.horizon_error
#print axioms Virial.RandomMatching.Connected.Window.risk_bound
#print axioms Virial.RandomMatching.Connected.Window.masks_mix
#print axioms Virial.RandomMatching.Connected.Window.double_even
#print axioms Virial.RandomMatching.Connected.Window.delta_closed
#print axioms Virial.RandomMatching.Connected.Window.code_unique
#print axioms Virial.RandomMatching.Connected.Window.frozen_count
#print axioms Virial.RandomMatching.Connected.Window.coded_hit
#print axioms Virial.RandomMatching.Connected.Window.no_leaf
#print axioms Virial.RandomMatching.Connected.Window.coded_leaf
#print axioms Virial.RandomMatching.Connected.Window.coded_local
#print axioms Virial.RandomMatching.Connected.Window.single_cycle
#print axioms Virial.RandomMatching.Connected.Window.add_left
#print axioms Virial.RandomMatching.Connected.Window.add_right
#print axioms Virial.RandomMatching.Connected.Window.old_rank
#print axioms Virial.RandomMatching.Connected.Window.new_rank
#print axioms Virial.RandomMatching.Connected.Window.end_fits
#print axioms Virial.RandomMatching.Connected.Window.hits_length
#print axioms Virial.RandomMatching.Connected.Window.marked_card
#print axioms Virial.RandomMatching.Connected.Window.exposed_eq
#print axioms Virial.RandomMatching.Connected.Window.hits_script
#print axioms Virial.RandomMatching.Connected.Window.hits_tail
#print axioms Virial.RandomMatching.Connected.Window.known_right
#print axioms Virial.RandomMatching.Connected.Window.rank_step
#print axioms Virial.RandomMatching.Connected.Window.end_rank
#print axioms Virial.RandomMatching.Connected.Window.nested
#print axioms Virial.RandomMatching.Connected.Window.ending
#print axioms Virial.RandomMatching.Connected.Window.end_compare
#print axioms Virial.RandomMatching.Connected.Window.charge_series
#print axioms Virial.RandomMatching.Connected.Window.geom_two
#print axioms Virial.RandomMatching.Connected.Window.charge_mass
#print axioms Virial.RandomMatching.Connected.Window.half_depth
#print axioms Virial.RandomMatching.Connected.Window.sampled_path
#print axioms Virial.RandomMatching.Connected.Window.record_fits
#print axioms Virial.RandomMatching.Connected.Window.record_eq
#print axioms Virial.RandomMatching.Connected.Window.trail_sub
#print axioms Virial.RandomMatching.Connected.Window.peel
#print axioms Virial.RandomMatching.Connected.Window.no_hit
#print axioms Virial.RandomMatching.Connected.Window.display_le
#print axioms Virial.RandomMatching.Connected.Window.total_le
#print axioms Virial.RandomMatching.Connected.Window.end_length
#print axioms Virial.RandomMatching.Connected.Window.res_mono
#print axioms Virial.RandomMatching.Connected.Window.res_mul
#print axioms Virial.RandomMatching.Connected.Window.res_const
#print axioms Virial.RandomMatching.Connected.Window.res_sum
#print axioms Virial.RandomMatching.Connected.Window.reread
#print axioms Virial.RandomMatching.Connected.Window.pair_read
#print axioms Virial.RandomMatching.Connected.Window.second_scan
#print axioms Virial.RandomMatching.Connected.Window.opposite
#print axioms Virial.RandomMatching.Connected.Window.sheet_rows
#print axioms Virial.RandomMatching.Connected.Window.site_next
#print axioms Virial.RandomMatching.Connected.Window.site_unique
#print axioms Virial.RandomMatching.Connected.Window.sealed
#print axioms Virial.RandomMatching.Connected.Window.fill_site
#print axioms Virial.RandomMatching.Connected.Window.extend_cut
#print axioms Virial.RandomMatching.Connected.Window.loop_done
#print axioms Virial.RandomMatching.Connected.Window.chain_next
#print axioms Virial.RandomMatching.Connected.Window.step_edge
#print axioms Virial.RandomMatching.Connected.Window.trail_head
#print axioms Virial.RandomMatching.Connected.Window.chain_walk
#print axioms Virial.RandomMatching.Connected.Window.circuit_walk
#print axioms Virial.RandomMatching.Connected.Window.tested_len
#print axioms Virial.RandomMatching.Connected.Window.plans_le
#print axioms Virial.RandomMatching.Connected.Window.tested_card
#print axioms Virial.RandomMatching.Connected.Window.all_read
#print axioms Virial.RandomMatching.Connected.Window.unfrozen_read
#print axioms Virial.RandomMatching.Connected.Window.population
#print axioms Virial.RandomMatching.Connected.Window.extend_domains
#print axioms Virial.RandomMatching.Connected.Window.arrival
#print axioms Virial.RandomMatching.Connected.Window.next_occupied
#print axioms Virial.RandomMatching.Connected.Window.discover
#print axioms Virial.RandomMatching.Connected.Window.rows_eq
#print axioms Virial.RandomMatching.Connected.Window.trace_balance
#print axioms Virial.RandomMatching.Connected.Window.hits_eq
#print axioms Virial.RandomMatching.Connected.Window.several_read
#print axioms Virial.RandomMatching.Connected.Window.many_second
#print axioms Virial.RandomMatching.Connected.Window.fresh_second
#print axioms Virial.RandomMatching.Connected.Window.arbitrary_second
#print axioms Virial.RandomMatching.Connected.Window.reveal_product
#print axioms Virial.RandomMatching.Connected.Window.reveal_sq
#print axioms Virial.RandomMatching.Connected.Window.avg_const
#print axioms Virial.RandomMatching.Connected.Window.avg_linear
#print axioms Virial.RandomMatching.Connected.Window.avg_square
#print axioms Virial.RandomMatching.Connected.Window.avg_compare
#print axioms Virial.RandomMatching.Connected.Window.positive_word
#print axioms Virial.RandomMatching.Connected.Window.reveal_step
#print axioms Virial.RandomMatching.Connected.Window.increment
#print axioms Virial.RandomMatching.Connected.Window.has_type
#print axioms Virial.RandomMatching.Connected.Window.change_target
#print axioms Virial.RandomMatching.Connected.Window.reindex_targets
#print axioms Virial.RandomMatching.Connected.Window.avg_sum
#print axioms Virial.RandomMatching.Connected.Window.one_reveal
#print axioms Virial.RandomMatching.Connected.Window.reveal_bound
#print axioms Virial.RandomMatching.Connected.Window.variance_bound
#print axioms Virial.RandomMatching.Connected.Window.drift_bound
#print axioms Virial.RandomMatching.Connected.Window.script_price
#print axioms Virial.RandomMatching.Connected.Window.many_rate
#print axioms Virial.RandomMatching.Connected.Window.raw_rate
#print axioms Virial.RandomMatching.Connected.Window.irregular_rate
#print axioms Virial.RandomMatching.Connected.Window.split_event
#print axioms Virial.RandomMatching.Connected.Window.ratio_one
#print axioms Virial.RandomMatching.Connected.Window.joint_ratio
#print axioms Virial.RandomMatching.Connected.Window.simple_transfer
#print axioms Virial.RandomMatching.Connected.Window.half_phase
#print axioms Virial.RandomMatching.Connected.Window.toss_factor
#print axioms Virial.RandomMatching.Connected.Window.fair_decay
#print axioms Virial.RandomMatching.Connected.Window.word_domain
#print axioms Virial.RandomMatching.Connected.Window.word_size
#print axioms Virial.RandomMatching.Connected.Window.irregular_word
#print axioms Virial.RandomMatching.Connected.Window.regular_many
#print axioms Virial.RandomMatching.Connected.Window.irregular_local
#print axioms Virial.RandomMatching.Connected.Window.bad_part
#print axioms Virial.RandomMatching.Connected.Window.smooth_bound
#print axioms Virial.RandomMatching.Connected.Window.smooth_move
#print axioms Virial.RandomMatching.Connected.Window.smooth_diff
#print axioms Virial.RandomMatching.Connected.Window.triple_identity
#print axioms Virial.RandomMatching.Connected.Window.triple_diff
#print axioms Virial.RandomMatching.Connected.Window.shell_cost
#print axioms Virial.RandomMatching.Connected.Window.geometric_shells
#print axioms Virial.RandomMatching.Connected.Window.delayed
#print axioms Virial.RandomMatching.Connected.Window.toss_sum
#print axioms Virial.RandomMatching.Connected.Window.toss_sub
#print axioms Virial.RandomMatching.Connected.Window.lost_modes
#print axioms Virial.RandomMatching.Connected.Window.fourier_step
#print axioms Virial.RandomMatching.Connected.Window.smooth_orbit
#print axioms Virial.RandomMatching.Connected.Window.piece_bound
#print axioms Virial.RandomMatching.Connected.Window.single_bound
#print axioms Virial.RandomMatching.Connected.Window.joint_close
#print axioms Virial.RandomMatching.Connected.Window.joint_simple
#print axioms Virial.RandomMatching.Connected.Window.regular_word
#print axioms Virial.RandomMatching.Connected.Window.regular_local
#print axioms Virial.RandomMatching.Connected.Window.jump_rate
#print axioms Virial.RandomMatching.Connected.Window.switch_rows
#print axioms Virial.RandomMatching.Connected.Window.common_gram
#print axioms Virial.RandomMatching.Connected.Window.right_suffices
#print axioms Virial.RandomMatching.Connected.Window.norm_transfer
#print axioms Virial.RandomMatching.Connected.Window.same_parameter
#print axioms Virial.RandomMatching.Connected.Window.lift_fibres
#print axioms Virial.RandomMatching.Connected.Window.lift_type
#print axioms Virial.RandomMatching.Connected.Window.lift_mixing
#print axioms Virial.RandomMatching.Connected.Window.input_swap
#print axioms Virial.RandomMatching.Connected.Window.step_distance
#print axioms Virial.RandomMatching.Connected.Window.force_distance
#print axioms Virial.RandomMatching.Connected.Window.distance_two
#print axioms Virial.RandomMatching.Connected.Window.amplitude_diff
#print axioms Virial.RandomMatching.Connected.Window.amplitude_shift
#print axioms Virial.RandomMatching.Connected.Window.plateau_bound
#print axioms Virial.RandomMatching.Connected.Window.plateau_shift

#print axioms Virial.RandomMatching.Connected.Route.mem_plans
#print axioms Virial.RandomMatching.Connected.Route.expand
#print axioms Virial.RandomMatching.Connected.Route.read_step
#print axioms Virial.RandomMatching.Connected.Route.read_const
#print axioms Virial.RandomMatching.Connected.Route.follow_nn
#print axioms Virial.RandomMatching.Connected.Route.fixed_avg
#print axioms Virial.RandomMatching.Connected.Route.pin_step
#print axioms Virial.RandomMatching.Connected.Route.after_split
#print axioms Virial.RandomMatching.Connected.Route.common_prefix
#print axioms Virial.RandomMatching.Connected.Route.return_bound
#print axioms Virial.RandomMatching.Connected.Route.terminal_bound
#print axioms Virial.RandomMatching.Connected.Route.two_arms
#print axioms Virial.RandomMatching.Connected.Route.shared_cut
#print axioms Virial.RandomMatching.Connected.Route.middle_bound
#print axioms Virial.RandomMatching.Connected.Route.turn_inj
#print axioms Virial.RandomMatching.Connected.Route.exits
#print axioms Virial.RandomMatching.Connected.Route.mate_twice
#print axioms Virial.RandomMatching.Connected.Route.price_lr
#print axioms Virial.RandomMatching.Connected.Route.price_rl
#print axioms Virial.RandomMatching.Connected.Route.draw_small
#print axioms Virial.RandomMatching.Connected.Route.port_rare
#print axioms Virial.RandomMatching.Connected.Route.mate_pins
#print axioms Virial.RandomMatching.Connected.Route.mate_of_fit
#print axioms Virial.RandomMatching.Connected.Route.source_pin
#print axioms Virial.RandomMatching.Connected.Route.edge_pin
#print axioms Virial.RandomMatching.Connected.Route.pin_incident
#print axioms Virial.RandomMatching.Connected.Route.arm_ports
#print axioms Virial.RandomMatching.Connected.Route.unused_exit
#print axioms Virial.RandomMatching.Connected.Route.physical_prefix
#print axioms Virial.RandomMatching.Connected.Route.edge_product
#print axioms Virial.RandomMatching.Connected.Route.all_charges
#print axioms Virial.RandomMatching.Connected.Route.charge_free
#print axioms Virial.RandomMatching.Connected.Route.charge_held
#print axioms Virial.RandomMatching.Connected.Route.charged_sources
#print axioms Virial.RandomMatching.Connected.Route.walk_eq
#print axioms Virial.RandomMatching.Connected.Route.pair_eq
#print axioms Virial.RandomMatching.Connected.Route.follow_mul
#print axioms Virial.RandomMatching.Connected.Route.follow_sum
#print axioms Virial.RandomMatching.Connected.Route.follow_avg
#print axioms Virial.RandomMatching.Connected.Route.price_split
#print axioms Virial.RandomMatching.Connected.Route.agree_held
#print axioms Virial.RandomMatching.Connected.Route.union_fee
#print axioms Virial.RandomMatching.Connected.Route.union_le
#print axioms Virial.RandomMatching.Connected.Route.sum_fee
#print axioms Virial.RandomMatching.Connected.Route.pins_bound
#print axioms Virial.RandomMatching.Connected.Route.close_held
#print axioms Virial.RandomMatching.Connected.Route.pinned_bound
#print axioms Virial.RandomMatching.Connected.Route.sum_after_first
#print axioms Virial.RandomMatching.Connected.Route.single_fee
#print axioms Virial.RandomMatching.Connected.Route.single_le
#print axioms Virial.RandomMatching.Connected.Route.enumerate
#print axioms Virial.RandomMatching.Connected.Route.decode_edge
#print axioms Virial.RandomMatching.Connected.Route.final_side
#print axioms Virial.RandomMatching.Connected.Route.decode_arm
#print axioms Virial.RandomMatching.Connected.Route.path_injective
#print axioms Virial.RandomMatching.Connected.Route.replay_avg
#print axioms Virial.RandomMatching.Connected.Route.center_raw
#print axioms Virial.RandomMatching.Connected.Route.replay_contrast
#print axioms Virial.RandomMatching.Connected.Route.raw_energy
#print axioms Virial.RandomMatching.Connected.Route.scale_delta
#print axioms Virial.RandomMatching.Connected.Route.rate
#print axioms Virial.RandomMatching.Connected.Route.pair_rate
#print axioms Virial.RandomMatching.Connected.Route.shade_positive
#print axioms Virial.RandomMatching.Connected.Route.close_le
#print axioms Virial.RandomMatching.Connected.Route.center_score
#print axioms Virial.RandomMatching.Connected.Route.raw_mono
#print axioms Virial.RandomMatching.Connected.Route.energy_comparison
#print axioms Virial.RandomMatching.Connected.Route.on_support
#print axioms Virial.RandomMatching.Connected.Route.single_expansion
#print axioms Virial.RandomMatching.Connected.Route.deficit_eq
#print axioms Virial.RandomMatching.Connected.Route.deficit_le
#print axioms Virial.RandomMatching.Connected.Route.unroll
#print axioms Virial.RandomMatching.Connected.Route.occurrences
#print axioms Virial.RandomMatching.Connected.Route.word_length
#print axioms Virial.RandomMatching.Connected.Route.moment_sandwich
#print axioms Virial.RandomMatching.Connected.Route.one_cap
#print axioms Virial.RandomMatching.Connected.Route.raw_cap
#print axioms Virial.RandomMatching.Connected.Route.conditional_square
#print axioms Virial.RandomMatching.Connected.Route.scaled_energy
#print axioms Virial.RandomMatching.Connected.Route.scale_cost
#print axioms Virial.RandomMatching.Connected.Route.weights_le
#print axioms Virial.RandomMatching.Connected.Route.terminal_rate
#print axioms Virial.RandomMatching.Connected.Route.test_append
#print axioms Virial.RandomMatching.Connected.Route.test_zero
#print axioms Virial.RandomMatching.Connected.Route.row_hit
#print axioms Virial.RandomMatching.Connected.Route.plan_step
#print axioms Virial.RandomMatching.Connected.Route.test_bound
#print axioms Virial.RandomMatching.Connected.Route.pass_set
#print axioms Virial.RandomMatching.Connected.Route.collision_bound
#print axioms Virial.RandomMatching.Connected.Route.extend_real
#print axioms Virial.RandomMatching.Connected.Route.free_new
#print axioms Virial.RandomMatching.Connected.Route.free_cons
#print axioms Virial.RandomMatching.Connected.Route.Room.advance
#print axioms Virial.RandomMatching.Connected.Route.prepend
#print axioms Virial.RandomMatching.Connected.Route.Room.join_tips
#print axioms Virial.RandomMatching.Connected.Route.fresh_draw
#print axioms Virial.RandomMatching.Connected.Route.second_arm
#print axioms Virial.RandomMatching.Connected.Route.both_arms
#print axioms Virial.RandomMatching.Connected.Route.outside_rows
#print axioms Virial.RandomMatching.Connected.Route.exclusive
#print axioms Virial.RandomMatching.Connected.Route.side_end
#print axioms Virial.RandomMatching.Connected.Route.accepted
#print axioms Virial.RandomMatching.Connected.Route.rejected_bound
#print axioms Virial.RandomMatching.Connected.Route.simple_rows
#print axioms Virial.RandomMatching.Connected.Route.physical_rate
#print axioms Virial.RandomMatching.Connected.Route.rate_of_rows
#print axioms Virial.RandomMatching.Connected.Route.turn_row
#print axioms Virial.RandomMatching.Connected.Route.mean_close
#print axioms Virial.RandomMatching.Connected.Route.walk_stable
#print axioms Virial.RandomMatching.Connected.Route.mixed_of_rows
#print axioms Virial.RandomMatching.Connected.Route.mixed_at_depth
#print axioms Virial.RandomMatching.Connected.Route.trace_bits
#print axioms Virial.RandomMatching.Connected.Route.recover
#print axioms Virial.RandomMatching.Connected.Route.trace_follows
#print axioms Virial.RandomMatching.Connected.Route.mate_fits
#print axioms Virial.RandomMatching.Connected.Route.mate_data
#print axioms Virial.RandomMatching.Connected.Route.trace_weight
#print axioms Virial.RandomMatching.Connected.Route.avoids_of_simple
#print axioms Virial.RandomMatching.Connected.Route.trace_legal
#print axioms Virial.RandomMatching.Connected.Route.mem_bits
#print axioms Virial.RandomMatching.Connected.Route.seen_count
#print axioms Virial.RandomMatching.Connected.Route.rebuild_bits
#print axioms Virial.RandomMatching.Connected.Route.read_seen
#print axioms Virial.RandomMatching.Connected.Route.build_seen
#print axioms Virial.RandomMatching.Connected.Route.binary_count
#print axioms Virial.RandomMatching.Connected.Route.binary_rate

#print axioms Virial.RandomMatching.Connected.anchor_of_subset
#print axioms Virial.RandomMatching.Connected.planted_left
#print axioms Virial.RandomMatching.Connected.planted_right
#print axioms Virial.RandomMatching.Connected.conditional_plant
#print axioms Virial.RandomMatching.Connected.birth_death
#print axioms Virial.RandomMatching.Connected.pool_birth_death
#print axioms Virial.RandomMatching.Connected.jump_death
#print axioms Virial.RandomMatching.Connected.jump_covariance
#print axioms Virial.RandomMatching.Connected.query_card
#print axioms Virial.RandomMatching.Connected.record_fiber
#print axioms Virial.RandomMatching.Connected.untouched
#print axioms Virial.RandomMatching.Connected.frozen_targets
#print axioms Virial.RandomMatching.Connected.rewire_eq
#print axioms Virial.RandomMatching.Connected.rewire_mass
#print axioms Virial.RandomMatching.Connected.transcript_transport
#print axioms Virial.RandomMatching.Connected.jump_local
#print axioms Virial.RandomMatching.Connected.transcript_tower
#print axioms Virial.RandomMatching.Connected.transport_probability
#print axioms Virial.RandomMatching.Connected.refresh_transport
#print axioms Virial.RandomMatching.Connected.local_second
#print axioms Virial.RandomMatching.Connected.jump_second
#print axioms Virial.RandomMatching.Connected.nearby_realized
#print axioms Virial.RandomMatching.Connected.touching_sum
#print axioms Virial.RandomMatching.Connected.first_reading
#print axioms Virial.RandomMatching.Connected.second_reading
#print axioms Virial.RandomMatching.Connected.square_reading
#print axioms Virial.RandomMatching.Connected.backwards_blocks
#print axioms Virial.RandomMatching.Connected.adaptive_hit
#print axioms Virial.RandomMatching.Connected.deficit_insert
#print axioms Virial.RandomMatching.Connected.tilt_step
#print axioms Virial.RandomMatching.Connected.tilt_bound
#print axioms Virial.RandomMatching.Connected.defect_bound
#print axioms Virial.RandomMatching.Connected.mass_difference
#print axioms Virial.RandomMatching.Connected.center_gap
#print axioms Virial.RandomMatching.Connected.gap_bound
#print axioms Virial.RandomMatching.Connected.length_budget
#print axioms Virial.RandomMatching.Connected.ReadingBound.square
#print axioms Virial.RandomMatching.Connected.local_estimate
#print axioms Virial.RandomMatching.Connected.allowance_bound
#print axioms Virial.RandomMatching.Connected.jump_estimate
#print axioms Virial.RandomMatching.Connected.Fork.pair_bound
#print axioms Virial.RandomMatching.Connected.Fork.energy_bound
#print axioms Virial.RandomMatching.Connected.sum_sq_bound
#print axioms Virial.RandomMatching.Connected.moment_sum
#print axioms Virial.RandomMatching.Connected.bill_decomposition
#print axioms Virial.RandomMatching.Connected.ReadingBound.of_square
#print axioms Virial.RandomMatching.Connected.ReadingBound.of_pieces
#print axioms Virial.RandomMatching.Connected.Fork.centered_moment
#print axioms Virial.RandomMatching.Connected.Fork.path_bound
#print axioms Virial.RandomMatching.Connected.Fork.critical_power
#print axioms Virial.RandomMatching.Connected.remainder_bound
#print axioms Virial.RandomMatching.Connected.averaged_remainder
#print axioms Virial.RandomMatching.Connected.Search.extend_fits
#print axioms Virial.RandomMatching.Connected.Search.split_query
#print axioms Virial.RandomMatching.Connected.Search.next_hit
#print axioms Virial.RandomMatching.Connected.Search.script_mass
#print axioms Virial.RandomMatching.Connected.Search.cover_bound
#print axioms Virial.RandomMatching.Connected.Search.refresh_eq
#print axioms Virial.RandomMatching.Connected.Search.paired_bound
#print axioms Virial.RandomMatching.Connected.Search.tally_second
#print axioms Virial.RandomMatching.Connected.Residual.product_bound
#print axioms Virial.RandomMatching.Connected.Residual.joint_word
#print axioms Virial.RandomMatching.Connected.drift_mean
#print axioms Virial.RandomMatching.Connected.generator_split
#print axioms Virial.RandomMatching.Connected.centered_drift
#print axioms Virial.RandomMatching.Connected.generator_comparison
#print axioms Virial.RandomMatching.Connected.Residual.list_weight
#print axioms Virial.RandomMatching.Connected.Residual.price_eq
#print axioms Virial.RandomMatching.Connected.Residual.price_bound
#print axioms Virial.RandomMatching.Connected.Residual.nearby_length
#print axioms Virial.RandomMatching.Connected.Residual.square_from_prices
#print axioms Virial.RandomMatching.Connected.Residual.reading_from_prices
#print axioms Virial.RandomMatching.Connected.Residual.enumerated_of_priced
#print axioms Virial.RandomMatching.Connected.Residual.finite_jump
#print axioms Virial.RandomMatching.Connected.Residual.window_jump
#print axioms Virial.RandomMatching.Connected.window_comparison
#print axioms Virial.RandomMatching.Connected.Residual.price_slack
#print axioms Virial.RandomMatching.Connected.Residual.scale_slack

#print axioms Virial.RandomMatching.Connected.port_loss
#print axioms Virial.RandomMatching.Connected.balance_exact
#print axioms Virial.RandomMatching.Connected.two_sided
#print axioms Virial.RandomMatching.Connected.geometric_bound
#print axioms Virial.RandomMatching.Connected.overlap_bound
#print axioms Virial.RandomMatching.Connected.kill_affine
#print axioms Virial.RandomMatching.Connected.keep_quadratic
#print axioms Virial.RandomMatching.Connected.leading_ne
#print axioms Virial.RandomMatching.Connected.stem_step
#print axioms Virial.RandomMatching.Connected.stem_twice
#print axioms Virial.RandomMatching.Connected.stem_bound
#print axioms Virial.RandomMatching.Connected.filtered_bound
#print axioms Virial.RandomMatching.Connected.spanCost_sum
#print axioms Virial.RandomMatching.Connected.box_bound
#print axioms Virial.RandomMatching.Connected.signed_taylor
#print axioms Virial.RandomMatching.Connected.regression_bound
#print axioms Virial.RandomMatching.Connected.signed_mean

#print axioms Virial.RandomMatching.Witness.cospectral
#print axioms Virial.RandomMatching.Witness.spectrum_cover
#print axioms Virial.RandomMatching.Witness.klein_four
#print axioms Virial.RandomMatching.Witness.Marking.regular
#print axioms Virial.RandomMatching.Witness.Marking.blocks
#print axioms Virial.RandomMatching.Witness.marked
#print axioms Virial.RandomMatching.Witness.actual
#print axioms Virial.RandomMatching.Witness.Regular.graph_regular
#print axioms Virial.RandomMatching.Witness.Linked.connected
#print axioms Virial.RandomMatching.Witness.rho_iso
#print axioms Virial.RandomMatching.Witness.mass_join
#print axioms Virial.RandomMatching.Witness.Linked.mass_graph
#print axioms Virial.RandomMatching.Witness.explicitPair
#print axioms Virial.RandomMatching.Witness.Base.actual_spectrum
#print axioms Virial.RandomMatching.Witness.Pair.scores
#print axioms Virial.RandomMatching.Witness.Pair.not_iso
#print axioms Virial.RandomMatching.Witness.Pair.width
#print axioms Virial.RandomMatching.Witness.Pair.spectral
#print axioms Virial.RandomMatching.Witness.Pair.score
#print axioms Virial.RandomMatching.Witness.Pair.separate
#print axioms Virial.RandomMatching.Witness.bipartite
#print axioms Virial.RandomMatching.Witness.every_degree

-- Excess-one supports and overlap estimates.
#print axioms Virial.RandomMatching.Bicycle.proper
#print axioms Virial.RandomMatching.Bicycle.common_le
#print axioms Virial.RandomMatching.Bicycle.union_size
#print axioms Virial.RandomMatching.Bicycle.common_exact
#print axioms Virial.RandomMatching.Bicycle.two_cases
#print axioms Virial.RandomMatching.Bicycle.dilated
#print axioms Virial.RandomMatching.Bicycle.path_difference
#print axioms Virial.RandomMatching.Bicycle.third_difference
#print axioms Virial.RandomMatching.Bicycle.contribution_bound
#print axioms Virial.RandomMatching.Bicycle.completion_bound
#print axioms Virial.RandomMatching.Bicycle.slice_bound
#print axioms Virial.RandomMatching.Bicycle.overlap_bound
#print axioms Virial.RandomMatching.Bicycle.branch_row
#print axioms Virial.RandomMatching.Bicycle.cover
#print axioms Virial.RandomMatching.Bicycle.three_cycles
#print axioms Virial.RandomMatching.Bicycle.factor_bound
#print axioms Virial.RandomMatching.Bicycle.weight_bound
#print axioms Virial.RandomMatching.Bicycle.critical_attachments
#print axioms Virial.RandomMatching.Bicycle.square
#print axioms Virial.RandomMatching.Bicycle.absolute_cross
#print axioms Virial.RandomMatching.Bicycle.shifted
#print axioms Virial.RandomMatching.Bicycle.compare_center
#print axioms Virial.RandomMatching.Bicycle.raw_moment
#print axioms Virial.RandomMatching.Bicycle.variance_reduction
#print axioms Virial.RandomMatching.Bicycle.relative_error
#print axioms Virial.RandomMatching.Bicycle.rate_bounds
#print axioms Virial.RandomMatching.Bicycle.threshold
#print axioms Virial.RandomMatching.Bicycle.odd_order
#print axioms Virial.RandomMatching.Bicycle.order_window
#print axioms Virial.RandomMatching.Bicycle.sparse_rates
#print axioms Virial.RandomMatching.Bicycle.whole_cycle
#print axioms Virial.RandomMatching.Bicycle.Whole.lower
#print axioms Virial.RandomMatching.Bicycle.split_chains
#print axioms Virial.RandomMatching.Bicycle.critical_segments
#print axioms Virial.RandomMatching.Bicycle.length_charge
#print axioms Virial.RandomMatching.Bicycle.cycleRoute
#print axioms Virial.RandomMatching.Bicycle.unroll
#print axioms Virial.RandomMatching.Bicycle.block_expansion
#print axioms Virial.RandomMatching.Bicycle.extract_path
#print axioms Virial.RandomMatching.Bicycle.variable_exponents
#print axioms Virial.RandomMatching.Bicycle.find_cycle
#print axioms Virial.RandomMatching.Bicycle.cycle_avoids
#print axioms Virial.RandomMatching.Bicycle.two_cycles
#print axioms Virial.RandomMatching.Bicycle.realizes_one
#print axioms Virial.RandomMatching.Bicycle.realizes_two
#print axioms Virial.RandomMatching.Bicycle.piece_expansion
#print axioms Virial.RandomMatching.Bicycle.completion_identity
#print axioms Virial.RandomMatching.Bicycle.critical_encoding
#print axioms Virial.RandomMatching.Bicycle.Paths.exact_sum
#print axioms Virial.RandomMatching.Bicycle.Patterns.bounds
#print axioms Virial.RandomMatching.Bicycle.variance_estimate
#print axioms Virial.RandomMatching.Bicycle.normalized
#print axioms Virial.RandomMatching.Bicycle.relative_variance
#print axioms Virial.RandomMatching.Bicycle.simplicity_limit
#print axioms Virial.RandomMatching.Bicycle.pair_rate_value
#print axioms Virial.RandomMatching.Bicycle.chebyshev
#print axioms Virial.RandomMatching.Bicycle.conditional_transfer
#print axioms Virial.RandomMatching.Bicycle.raw_concentration
#print axioms Virial.RandomMatching.Bicycle.noisy_concentration
#print axioms Virial.RandomMatching.Bicycle.mask_iff
#print axioms Virial.RandomMatching.Bicycle.mask_free
#print axioms Virial.RandomMatching.Bicycle.exposed_prescription
#print axioms Virial.RandomMatching.Bicycle.rematch_probability
#print axioms Virial.RandomMatching.Bicycle.raw_probability
#print axioms Virial.RandomMatching.Bicycle.masks_card
#print axioms Virial.RandomMatching.Bicycle.forced_size
#print axioms Virial.RandomMatching.Bicycle.disjoint_forced
#print axioms Virial.RandomMatching.Bicycle.masks_iff
#print axioms Virial.RandomMatching.Bicycle.uniform_deletions
#print axioms Virial.RandomMatching.Bicycle.mask_average
#print axioms Virial.RandomMatching.Bicycle.local_probability
#print axioms Virial.RandomMatching.Bicycle.same_fibre
#print axioms Virial.RandomMatching.Bicycle.exposure
#print axioms Virial.RandomMatching.Bicycle.exponential_moment
#print axioms Virial.RandomMatching.Bicycle.hits_eq
#print axioms Virial.RandomMatching.Bicycle.moment_error
#print axioms Virial.RandomMatching.Bicycle.collision_cost
#print axioms Virial.RandomMatching.Bicycle.collision_error
#print axioms Virial.RandomMatching.Bicycle.restrict_expectation
#print axioms Virial.RandomMatching.Bicycle.same_support
#print axioms Virial.RandomMatching.Bicycle.same_inside
#print axioms Virial.RandomMatching.Bicycle.critical_reads
#print axioms Virial.RandomMatching.Bicycle.critical_restriction
#print axioms Virial.RandomMatching.Bicycle.raw_critical
#print axioms Virial.RandomMatching.Bicycle.nine_critical
#print axioms Virial.RandomMatching.Bicycle.window_small
#print axioms Virial.RandomMatching.Bicycle.window_collision
#print axioms Virial.RandomMatching.Bicycle.mask_cross
#print axioms Virial.RandomMatching.Bicycle.chance_eq
#print axioms Virial.RandomMatching.Bicycle.fall_bound
#print axioms Virial.RandomMatching.Bicycle.Near.compose
#print axioms Virial.RandomMatching.Bicycle.Near.times
#print axioms Virial.RandomMatching.Bicycle.Near.inverse
#print axioms Virial.RandomMatching.Bicycle.Near.sum
#print axioms Virial.RandomMatching.Bicycle.deleted_round
#print axioms Virial.RandomMatching.Bicycle.chance_estimate
#print axioms Virial.RandomMatching.Bicycle.dry_forbidden
#print axioms Virial.RandomMatching.Bicycle.dry_bounds
#print axioms Virial.RandomMatching.Bicycle.dry_estimate
#print axioms Virial.RandomMatching.Bicycle.assigned_maskTilt
#print axioms Virial.RandomMatching.Bicycle.assigned_estimate
#print axioms Virial.RandomMatching.Bicycle.old_product
#print axioms Virial.RandomMatching.Bicycle.slotMass_expansion
#print axioms Virial.RandomMatching.Bicycle.local_estimate
#print axioms Virial.RandomMatching.Bicycle.nine_local_estimate
#print axioms Virial.RandomMatching.Bicycle.apart_local
#print axioms Virial.RandomMatching.Bicycle.critical_local
#print axioms Virial.RandomMatching.Bicycle.high_local
#print axioms Virial.RandomMatching.Bicycle.joint_size
#print axioms Virial.RandomMatching.Bicycle.table_sum
#print axioms Virial.RandomMatching.Bicycle.single_exact
#print axioms Virial.RandomMatching.Bicycle.pair_exact
#print axioms Virial.RandomMatching.Bicycle.count_exact
#print axioms Virial.RandomMatching.Bicycle.Near.signed
#print axioms Virial.RandomMatching.Bicycle.cut_eq
#print axioms Virial.RandomMatching.Bicycle.agree_unique
#print axioms Virial.RandomMatching.Bicycle.combine_exists
#print axioms Virial.RandomMatching.Bicycle.split_mem
#print axioms Virial.RandomMatching.Bicycle.split_inj
#print axioms Virial.RandomMatching.Bicycle.split_surj
#print axioms Virial.RandomMatching.Bicycle.eventual_pricing
#print axioms Virial.RandomMatching.Bicycle.Pricing.single
#print axioms Virial.RandomMatching.Bicycle.Pricing.pair
#print axioms Virial.RandomMatching.Bicycle.Pricing.meanList
#print axioms Virial.RandomMatching.Bicycle.Pricing.pairList
#print axioms Virial.RandomMatching.Bicycle.Pricing.count_bound
#print axioms Virial.RandomMatching.Bicycle.split_mass
#print axioms Virial.RandomMatching.Bicycle.split_value
#print axioms Virial.RandomMatching.Bicycle.sum_split
#print axioms Virial.RandomMatching.Bicycle.separate_le
#print axioms Virial.RandomMatching.Bicycle.separate_error
#print axioms Virial.RandomMatching.Bicycle.support_marked
#print axioms Virial.RandomMatching.Bicycle.mark_mono
#print axioms Virial.RandomMatching.Bicycle.marked_injective
#print axioms Virial.RandomMatching.Bicycle.decoration_count
#print axioms Virial.RandomMatching.Bicycle.rename_support
#print axioms Virial.RandomMatching.Bicycle.move_mem
#print axioms Virial.RandomMatching.Bicycle.move_inj
#print axioms Virial.RandomMatching.Bicycle.common_side
#print axioms Virial.RandomMatching.Bicycle.chart_swap
#print axioms Virial.RandomMatching.Bicycle.sameFiber_card
#print axioms Virial.RandomMatching.Bicycle.chart_move
#print axioms Virial.RandomMatching.Bicycle.totalAt_bound
#print axioms Virial.RandomMatching.Bicycle.meet_bound
#print axioms Virial.RandomMatching.Bicycle.lost_bound
#print axioms Virial.RandomMatching.Bicycle.Pricing.mean_diff
#print axioms Virial.RandomMatching.Bicycle.Pricing.pair_diff
#print axioms Virial.RandomMatching.Bicycle.disjoint_diff
#print axioms Virial.RandomMatching.Bicycle.table_variance
#print axioms Virial.RandomMatching.Bicycle.canonical_chart
#print axioms Virial.RandomMatching.Bicycle.nine_table_variance
#print axioms Virial.RandomMatching.Bicycle.choices_card
#print axioms Virial.RandomMatching.Bicycle.choices_estimate
#print axioms Virial.RandomMatching.Bicycle.fresh_mass
#print axioms Virial.RandomMatching.Bicycle.slot_bound
#print axioms Virial.RandomMatching.Bicycle.slot_sum
#print axioms Virial.RandomMatching.Bicycle.slot_rows
#print axioms Virial.RandomMatching.Bicycle.Slot.split_roots
#print axioms Virial.RandomMatching.Bicycle.Slot.factorization
#print axioms Virial.RandomMatching.Bicycle.Slot.stable_eq
#print axioms Virial.RandomMatching.Bicycle.Slot.stable_bound
#print axioms Virial.RandomMatching.Bicycle.Slot.diff_bound
#print axioms Virial.RandomMatching.Bicycle.Slot.centred_bound
#print axioms Virial.RandomMatching.Bicycle.Slot.parity_bound
#print axioms Virial.RandomMatching.Bicycle.Slot.path_bound
#print axioms Virial.RandomMatching.Bicycle.no_cut
#print axioms Virial.RandomMatching.Bicycle.union_linked
#print axioms Virial.RandomMatching.Bicycle.high_meet
#print axioms Virial.RandomMatching.Bicycle.fibre_bound
#print axioms Virial.RandomMatching.Bicycle.join_mem
#print axioms Virial.RandomMatching.Bicycle.both_le_strips
#print axioms Virial.RandomMatching.Bicycle.high_le_strips
#print axioms Virial.RandomMatching.Bicycle.critical_le_strips
#print axioms Virial.RandomMatching.Bicycle.base_le_strips
#print axioms Virial.RandomMatching.Bicycle.Explore.live_erase
#print axioms Virial.RandomMatching.Bicycle.Explore.live_count
#print axioms Virial.RandomMatching.Bicycle.Explore.slots_count
#print axioms Virial.RandomMatching.Bicycle.Explore.undisturbed
#print axioms Virial.RandomMatching.Bicycle.Explore.State.stop
#print axioms Virial.RandomMatching.Bicycle.Explore.State.width
#print axioms Virial.RandomMatching.Bicycle.Explore.State.rest_size
#print axioms Virial.RandomMatching.Bicycle.Explore.State.update
#print axioms Virial.RandomMatching.Bicycle.Explore.State.next
#print axioms Virial.RandomMatching.Bicycle.Explore.State.grow
#print axioms Virial.RandomMatching.Bicycle.Explore.State.shrink
#print axioms Virial.RandomMatching.Bicycle.Explore.bill_pos
#print axioms Virial.RandomMatching.Bicycle.Explore.extract
#print axioms Virial.RandomMatching.Bicycle.Explore.old_fee
#print axioms Virial.RandomMatching.Bicycle.Explore.fee_limit
#print axioms Virial.RandomMatching.Bicycle.Explore.turn_fee
#print axioms Virial.RandomMatching.Bicycle.Explore.collect
#print axioms Virial.RandomMatching.Bicycle.Explore.step_new
#print axioms Virial.RandomMatching.Bicycle.Explore.State.bill_step
#print axioms Virial.RandomMatching.Bicycle.Explore.stop_cost
#print axioms Virial.RandomMatching.Bicycle.Explore.class_fee
#print axioms Virial.RandomMatching.Bicycle.Explore.new_fee
#print axioms Virial.RandomMatching.Bicycle.Explore.old_total
#print axioms Virial.RandomMatching.Bicycle.Explore.new_total
#print axioms Virial.RandomMatching.Bicycle.Explore.estimate
#print axioms Virial.RandomMatching.Bicycle.Explore.network_cost
#print axioms Virial.RandomMatching.Bicycle.Explore.start
#print axioms Virial.RandomMatching.Bicycle.Explore.rooted
#print axioms Virial.RandomMatching.Bicycle.Explore.power_tail
#print axioms Virial.RandomMatching.Bicycle.Explore.root_tail
#print axioms Virial.RandomMatching.Bicycle.Explore.tilted_tail
#print axioms Virial.RandomMatching.Bicycle.Explore.tail
#print axioms Virial.RandomMatching.Bicycle.Explore.window_reward
#print axioms Virial.RandomMatching.Bicycle.Explore.unsigned_tables
#print axioms Virial.RandomMatching.Bicycle.Explore.Poly.mul
#print axioms Virial.RandomMatching.Bicycle.Explore.Poly.add
#print axioms Virial.RandomMatching.Bicycle.Explore.Poly.pow
#print axioms Virial.RandomMatching.Bicycle.inflate_near
#print axioms Virial.RandomMatching.Bicycle.inflate_exact
#print axioms Virial.RandomMatching.Bicycle.fresh_count
#print axioms Virial.RandomMatching.Bicycle.correction_near
#print axioms Virial.RandomMatching.Bicycle.critical_correction
#print axioms Virial.RandomMatching.Bicycle.Explore.budget_poly
#print axioms Virial.RandomMatching.Bicycle.Explore.residue_poly
#print axioms Virial.RandomMatching.Bicycle.Explore.price_compare
#print axioms Virial.RandomMatching.Bicycle.Explore.residue_bound
#print axioms Virial.RandomMatching.Bicycle.Explore.variance_reduced
#print axioms Virial.RandomMatching.Bicycle.Explore.poly_limit
#print axioms Virial.RandomMatching.Bicycle.Explore.residue_limit
#print axioms Virial.RandomMatching.Bicycle.Explore.Grouped.bound
#print axioms Virial.RandomMatching.Bicycle.Explore.critical_scale
#print axioms Virial.RandomMatching.Bicycle.Explore.grouped_variance
#print axioms Virial.RandomMatching.Bicycle.Explore.grouped_concentration
#print axioms Virial.RandomMatching.Bicycle.Explore.seeds_size
#print axioms Virial.RandomMatching.Bicycle.Explore.seeds_supported
#print axioms Virial.RandomMatching.Bicycle.Explore.seeds_reached
#print axioms Virial.RandomMatching.Bicycle.Explore.anchor
#print axioms Virial.RandomMatching.Bicycle.Explore.covers_move
#print axioms Virial.RandomMatching.Bicycle.Explore.two_vertices
#print axioms Virial.RandomMatching.Bicycle.Explore.core_mem
#print axioms Virial.RandomMatching.Bicycle.Explore.core_start
#print axioms Virial.RandomMatching.Bicycle.Explore.core_price
#print axioms Virial.RandomMatching.Bicycle.Explore.seeded
#print axioms Virial.RandomMatching.Bicycle.Explore.total_core_price
#print axioms Virial.RandomMatching.Bicycle.Explore.core_bound
#print axioms Virial.RandomMatching.Bicycle.Explore.mark_bound
#print axioms Virial.RandomMatching.Bicycle.Explore.trace_weight
#print axioms Virial.RandomMatching.Bicycle.Explore.sum_turns
#print axioms Virial.RandomMatching.Bicycle.Explore.Routing.cell_sum
#print axioms Virial.RandomMatching.Bicycle.Explore.Routing.identity
#print axioms Virial.RandomMatching.Bicycle.Explore.Routing.grouped
#print axioms Virial.RandomMatching.Bicycle.Explore.routed_concentration
#print axioms Virial.RandomMatching.Bicycle.Slide.transposition
#print axioms Virial.RandomMatching.Bicycle.Slide.extend
#print axioms Virial.RandomMatching.Bicycle.Slide.join_paint
#print axioms Virial.RandomMatching.Bicycle.Slide.rigid
#print axioms Virial.RandomMatching.Bicycle.Slide.valid_record
#print axioms Virial.RandomMatching.Bicycle.Slide.realize
#print axioms Virial.RandomMatching.Bicycle.Slide.paint_agree
#print axioms Virial.RandomMatching.Bicycle.Slide.record_agree
#print axioms Virial.RandomMatching.Bicycle.Slide.clones_card
#print axioms Virial.RandomMatching.Bicycle.Slide.clone_price
#print axioms Virial.RandomMatching.Bicycle.Slide.clone_sum

-- Optimal testing error and the sublinear decoder.
#check Virial.RandomMatching.Inverse.Noise.overlap_opt
#check Virial.RandomMatching.Inverse.Noise.prefix_limit
#check Virial.RandomMatching.Inverse.Noise.optimal_attained
#check Virial.RandomMatching.Inverse.Noise.risk_lower
#check Virial.RandomMatching.Inverse.Noise.tight_sublinear
#check Virial.RandomMatching.Inverse.Noise.decoded_sublinear
#check Virial.RandomMatching.Inverse.Noise.sublinear_error
#check Virial.RandomMatching.Inverse.Noise.sublinear_recovery
#check Virial.RandomMatching.Inverse.Noise.optimal_error
#check Virial.RandomMatching.Inverse.Noise.sublinear_upper
#check Virial.RandomMatching.Inverse.Noise.sublinear_optimal_zero
#print axioms Virial.RandomMatching.Inverse.Noise.sublinear_upper
#print axioms Virial.RandomMatching.Inverse.Noise.sublinear_optimal_zero
#check Virial.RandomMatching.Inverse.Noise.zero_iff
#print axioms Virial.RandomMatching.Inverse.Noise.zero_iff
#check Virial.RandomMatching.Inverse.Noise.unit_iff
#check Virial.RandomMatching.Inverse.Noise.truncation_exp
#print axioms Virial.RandomMatching.Inverse.Noise.truncation_exp
#check Virial.RandomMatching.Inverse.Noise.truncation
#print axioms Virial.RandomMatching.Inverse.Noise.truncation
#check Virial.RandomMatching.Inverse.Noise.intermediate
#print axioms Virial.RandomMatching.Inverse.Noise.unit_iff
#print axioms Virial.RandomMatching.Inverse.Noise.intermediate
#print axioms Virial.RandomMatching.Inverse.Noise.sublinear_error
#print axioms Virial.RandomMatching.Inverse.Noise.sublinear_recovery
#print axioms Virial.RandomMatching.Inverse.Noise.optimal_error
#print Virial.RandomMatching.Inverse.Noise.countError
#print Virial.RandomMatching.Inverse.Noise.optimalError
#print Virial.RandomMatching.Inverse.Noise.limitRisk
#print Virial.RandomMatching.Inverse.Noise.prefixRisk
#print Virial.RandomMatching.Inverse.Noise.overlap

-- Deletion and uniform rematching in random lifts.
#check Virial.RandomMatching.Inverse.Noise.rematch_support
#check Virial.RandomMatching.Inverse.Noise.deletion_size
#check Virial.RandomMatching.Inverse.Noise.raw_symmetry
#check Virial.RandomMatching.Inverse.Noise.pool_identity
#check Virial.RandomMatching.Inverse.Noise.survival
#check Virial.RandomMatching.Inverse.Noise.conditioned
#check Virial.RandomMatching.Inverse.Noise.image_transfer
#check Virial.RandomMatching.Inverse.Noise.transfer
#check Virial.RandomMatching.Inverse.Noise.positive
#check Virial.RandomMatching.Inverse.Noise.sample
#check Virial.RandomMatching.Inverse.Noise.threshold_of_forward
#check Virial.RandomMatching.Inverse.Noise.block_bound
#check Virial.RandomMatching.Inverse.Noise.pooled_bound
#check Virial.RandomMatching.Inverse.Noise.forward_of_means
#check Virial.RandomMatching.Inverse.Noise.threshold_of_means
#check Virial.RandomMatching.Inverse.Noise.all_removed
#check Virial.RandomMatching.Inverse.Noise.threshold_zero
#check Virial.RandomMatching.Inverse.Noise.forward_one
#check Virial.RandomMatching.Inverse.Noise.threshold_one
#check Virial.RandomMatching.Inverse.Noise.runs_circuit
#check Virial.RandomMatching.Inverse.Noise.rooted_sum
#check Virial.RandomMatching.Inverse.Noise.product_bound
#check Virial.RandomMatching.Inverse.Noise.remove_repeats
#check Virial.RandomMatching.Inverse.Noise.trace_full
#check Virial.RandomMatching.Inverse.Noise.mean_trace
#check Virial.RandomMatching.Inverse.Noise.interpolation
#check Virial.RandomMatching.Inverse.Noise.Close.trace_pair
#check Virial.RandomMatching.Inverse.Noise.safe_probability
#check Virial.RandomMatching.Inverse.Noise.chance_error
#check Virial.RandomMatching.Inverse.Noise.disjoint_mean
#check Virial.RandomMatching.Inverse.Noise.second_moment
#check Virial.RandomMatching.Inverse.Noise.deviation_probability
#check Virial.RandomMatching.Inverse.Noise.site_family
#check Virial.RandomMatching.Inverse.Noise.turn_family
#check Virial.RandomMatching.Inverse.Noise.accuracy
#check Virial.RandomMatching.Inverse.Noise.row_sum
#check Virial.RandomMatching.Inverse.Noise.stationary
#check Virial.RandomMatching.Inverse.Noise.regular
#check Virial.RandomMatching.Inverse.Noise.trace_ideal
#check Virial.RandomMatching.Inverse.Noise.ideal_value
#check Virial.RandomMatching.Inverse.Noise.Stable.classes
#check Virial.RandomMatching.Inverse.Noise.Stable.close
#check Virial.RandomMatching.Inverse.Noise.window
#check Virial.RandomMatching.Inverse.Noise.omission_zero
#check Virial.RandomMatching.Inverse.Noise.target_rate
#check Virial.RandomMatching.Inverse.Noise.trace_error
#check Virial.RandomMatching.Inverse.Noise.sum_cost
#check Virial.RandomMatching.Inverse.Noise.reliable_of_stable
#check Virial.RandomMatching.Inverse.Noise.masks_bound
#check Virial.RandomMatching.Inverse.Noise.interior_means
#check Virial.RandomMatching.Inverse.Noise.forward_interior
#check Virial.RandomMatching.Inverse.Noise.threshold

#print axioms Virial.RandomMatching.Inverse.Noise.threshold
#print Virial.RandomMatching.Inverse.Noise.experiment
#print Virial.RandomMatching.Inverse.Noise.rematch
#print Virial.RandomMatching.Inverse.Noise.removed

-- Finite spectra and random lifts.
#check Virial.RandomMatching.Inverse.Bass.Incidence.even_trace
#check Virial.RandomMatching.Inverse.Bass.trace_formula
#check Virial.RandomMatching.Inverse.Bass.trace_nonneg
#check Virial.RandomMatching.Inverse.Bass.Pair.hits
#check Virial.RandomMatching.Inverse.Bass.Pair.smaller
#check Virial.RandomMatching.Inverse.Bass.ev_unique
#check Virial.RandomMatching.Inverse.Bass.Modes.ihara
#check Virial.RandomMatching.Inverse.Bass.count_extreme
#check Virial.RandomMatching.Inverse.Bass.Traces.profile
#check Virial.RandomMatching.Inverse.Bass.Traces.comparable
#check Virial.RandomMatching.Inverse.Bass.trace_all
#check Virial.RandomMatching.Inverse.Bass.graph_rates
#check Virial.RandomMatching.Inverse.Bass.Base.characteristic_eq
#check Virial.RandomMatching.Inverse.Bass.recover_polynomial
#check Virial.RandomMatching.Inverse.Lift.force_condition
#check Virial.RandomMatching.Inverse.Lift.force_typed
#check Virial.RandomMatching.Inverse.Lift.size_bias
#check Virial.RandomMatching.Inverse.Lift.poisson_bound
#check Virial.RandomMatching.Inverse.Lift.rare_expect
#check Virial.RandomMatching.Inverse.Lift.exceptional_rare
#check Virial.RandomMatching.Inverse.Lift.clean_bound
#check Virial.RandomMatching.Inverse.Lift.touches_bound
#check Virial.RandomMatching.Inverse.Lift.survive
#check Virial.RandomMatching.Inverse.Lift.forced_bound
#check Virial.RandomMatching.Inverse.Lift.inventory_bound
#check Virial.RandomMatching.Inverse.Lift.weight_step
#check Virial.RandomMatching.Inverse.Lift.weight_low
#check Virial.RandomMatching.Inverse.Lift.weight_upper
#check Virial.RandomMatching.Inverse.Lift.apart_mean
#check Virial.RandomMatching.Inverse.Lift.first_bound
#check Virial.RandomMatching.Inverse.Lift.overlap_bound
#check Virial.RandomMatching.Inverse.Lift.second_bound
#check Virial.RandomMatching.Inverse.Lift.finite_clean_poisson
#check Virial.RandomMatching.Inverse.Lift.growing_approximation
#check Virial.RandomMatching.Inverse.Lift.window
#check Virial.RandomMatching.Inverse.Lift.cover_of_means
#check Virial.RandomMatching.Inverse.Lift.recover_from_means
#check Virial.RandomMatching.Inverse.Lift.Uniform.bounds
#check Virial.RandomMatching.Inverse.Lift.Uniform.simplePair
#check Virial.RandomMatching.Inverse.Lift.trace_tours
#check Virial.RandomMatching.Inverse.Lift.Census.sandwich
#check Virial.RandomMatching.Inverse.Lift.mean_error
#check Virial.RandomMatching.Inverse.Lift.closed_link
#check Virial.RandomMatching.Inverse.Lift.RingWord.circuit
#check Virial.RandomMatching.Inverse.Lift.Certified.approximation
#check Virial.RandomMatching.Inverse.Lift.certified_cover
#check Virial.RandomMatching.Inverse.Lift.Uniform.complete
#check Virial.RandomMatching.Inverse.Lift.extract_word
#check Virial.RandomMatching.Inverse.Lift.rooted_count
#check Virial.RandomMatching.Inverse.Lift.reading_count
#check Virial.RandomMatching.Inverse.Lift.Ports.realizes
#check Virial.RandomMatching.Inverse.Lift.Ports.legal_mark
#check Virial.RandomMatching.Inverse.Lift.Ports.projected_count
#check Virial.RandomMatching.Inverse.Lift.Ports.certified
#check Virial.RandomMatching.Inverse.Lift.lift_cover
#check Virial.RandomMatching.Inverse.Lift.random_lift_recovery
#check Virial.RandomMatching.Inverse.Lift.flatLaw
#check Virial.RandomMatching.Inverse.Lift.Chart.uniform
#check Virial.RandomMatching.Inverse.Lift.Chart.ports
#check Virial.RandomMatching.Inverse.Lift.chart_exists
#check Virial.RandomMatching.Inverse.Lift.canonical_lift
#check Virial.RandomMatching.Inverse.Lift.canonical_recovery
#check Virial.RandomMatching.Inverse.Lift.code_injective
#check Virial.RandomMatching.Inverse.Lift.universal
#check Virial.RandomMatching.Inverse.Lift.label_iff
#check Virial.RandomMatching.Inverse.Lift.precision_upper
#check Virial.RandomMatching.Inverse.Lift.precision_lower
#check Virial.RandomMatching.Inverse.Lift.count_choices
#check Virial.RandomMatching.Inverse.Lift.Uniform.independent
#check Virial.RandomMatching.Inverse.Bass.Incidence.reduce_det
#check Virial.RandomMatching.Inverse.Bass.reversal_charpoly
#check Virial.RandomMatching.Inverse.Bass.ihara_bass

-- Inverse results for matching counts.
#check Virial.RandomMatching.Inverse.central_zero
#check Virial.RandomMatching.Inverse.extract_count
#check Virial.RandomMatching.Inverse.weight_step
#check Virial.RandomMatching.Inverse.Estimation.pointwise_consistency
#check Virial.RandomMatching.Inverse.Estimation.decoded_consistency
#check Virial.RandomMatching.Inverse.decode_matching
#check Virial.RandomMatching.Inverse.Spectrum.spectral_threshold
#check Virial.RandomMatching.Inverse.Estimation.precision_consistency
#check Virial.RandomMatching.Inverse.Estimation.relative_error_obstruction
#check Virial.RandomMatching.Inverse.Estimation.product_affinity
#check Virial.RandomMatching.Inverse.Estimation.spectral_separation
#check Virial.RandomMatching.Inverse.Estimation.subcritical_test_bound
#check Virial.RandomMatching.Inverse.readCount_eq
#check Virial.RandomMatching.Inverse.inverse_consistency
#check Virial.RandomMatching.Inverse.depth_grows
#check Virial.RandomMatching.Inverse.depth_price
#check Virial.RandomMatching.Inverse.fromCycles_correct
#check Virial.RandomMatching.Inverse.matching_obstruction
#check Virial.RandomMatching.Inverse.Profile.noiseless_separation
#check Virial.RandomMatching.Inverse.Profile.separated_of_visible
#check Virial.RandomMatching.Inverse.recover_base
#check Virial.RandomMatching.Inverse.Profile.phase_transition
#check Virial.RandomMatching.Inverse.Profile.summable_of_hidden
#check Virial.RandomMatching.Inverse.reverse_prefix
#check Virial.RandomMatching.Inverse.observation_tail
#check Virial.RandomMatching.Inverse.quiet_bound
#check Virial.RandomMatching.Inverse.limited_grows
#check Virial.RandomMatching.Inverse.good_report
#check Virial.RandomMatching.Inverse.recover_perturbed
#check Virial.RandomMatching.Inverse.precision_impossible
#check Virial.RandomMatching.Inverse.report_valid
#check Virial.RandomMatching.Inverse.bit_cap
#check Virial.RandomMatching.Inverse.bits_lower
#check Virial.RandomMatching.Inverse.bits_upper
#check Virial.RandomMatching.Inverse.support_pairs
#check Virial.RandomMatching.Inverse.sparse_moment
#check Virial.RandomMatching.Inverse.sparse_tight
#check Virial.RandomMatching.Inverse.test_iff
#check Virial.RandomMatching.Inverse.spectral_test_iff
#check Virial.RandomMatching.Inverse.depth_window
#check Virial.RandomMatching.Inverse.ImageBound.sparse
#check Virial.RandomMatching.Inverse.local_recovery
#check Virial.RandomMatching.Inverse.RightSymmetry.image_bound
#check Virial.RandomMatching.Inverse.cover_recovery
#check Virial.RandomMatching.Inverse.cover_recovery_bits

-- Cycle laws and the full graph and virial comparisons.
#check Virial.RandomMatching.Circuit.doubleRows
#check Virial.RandomMatching.Inventory.mem_graphCycles_iff_connected
#check Virial.RandomMatching.Inventory.graphObserved_event
#check Virial.RandomMatching.Inventory.countBound_of_half
#check Virial.RandomMatching.Stein.Scalar.solve_bound
#check Virial.RandomMatching.Stein.Scalar.telescope
#check Virial.RandomMatching.Stein.Scalar.rawBound_of_flux
#check Virial.RandomMatching.Stein.circuitPatterns_counts
#check Virial.RandomMatching.Stein.circuit_size_bias
#check Virial.RandomMatching.Stein.averaged_circuit_bound
#check Virial.RandomMatching.Stein.averaged_circuit_limit
#check Virial.RandomMatching.Inventory.fixed_raw_counts
#check Virial.RandomMatching.Inventory.fixed_counts
#check Virial.RandomMatching.Inventory.fixed_graph_events
#check Virial.RandomMatching.subcritical_logMoments
#check Virial.RandomMatching.cubic_window
#check Virial.RandomMatching.cubicTVRate_tendsto
#check Virial.RandomMatching.cubic_prefix_negligible
#check Virial.RandomMatching.cubic_tail_negligible
#check Virial.RandomMatching.cubic_graphBeyond
#check Virial.RandomMatching.cubic_full_graph
#check Virial.RandomMatching.cubic_joint_inventory
#check Virial.RandomMatching.Inventory.cubic_poisson_of_half
#check Virial.RandomMatching.subcritical_logBlock
#check Virial.RandomMatching.Stein.meanChange_rate
#check Virial.RandomMatching.Stein.cMean_patterns_mul
#check Virial.RandomMatching.Stein.Scalar.circuitPatterns_card
#check Virial.RandomMatching.Stein.cMean_exact
#check Virial.RandomMatching.Stein.means_error
#check Virial.RandomMatching.graphBeyond_small
#check Virial.RandomMatching.full_graph_inventory
#check Virial.RandomMatching.full_joint_inventory
#check Virial.RandomMatching.Inventory.growing_raw_counts
#check Virial.RandomMatching.Inventory.growing_count_bound
#check Virial.RandomMatching.Inventory.growing_poisson
#check Virial.RandomMatching.Inventory.cubic_joint_poisson
#check Virial.RandomMatching.Inventory.virialPrefix_floor_simple
#check Virial.RandomMatching.Inventory.virialPrefix_unbounded
#check Virial.RandomMatching.Inventory.virial_distribution
#check Virial.RandomMatching.Inventory.virialLaw_limit
#check Virial.RandomMatching.Inventory.virialLaw_probability
#check Virial.RandomMatching.Inventory.virialMass_total
#check Virial.RandomMatching.Inventory.virialMass_support
#check Virial.RandomMatching.Inventory.virialMass_cdf
#check Virial.RandomMatching.Inventory.virialCDF_lt_one
#check Virial.RandomMatching.Inventory.virialMass_unbounded
#check Virial.RandomMatching.Stein.Flow.K_deriv
#check Virial.RandomMatching.Stein.Flow.DD_smooth
#check Virial.RandomMatching.Stein.Flow.H_deriv
#check Virial.RandomMatching.Stein.Flow.J_diff
#check Virial.RandomMatching.Stein.Flow.interpolation
#check Virial.RandomMatching.Stein.Flow.finite_comparison
#check Virial.RandomMatching.Stein.totalRate_bound
#check Virial.RandomMatching.Stein.totalRate_tendsto
#check Virial.RandomMatching.Inventory.full_raw_bound
#check Virial.RandomMatching.Inventory.raw_logarithmic_rate
#check Virial.RandomMatching.Inventory.logarithmic_count_bound
#check Virial.RandomMatching.Inventory.logarithmic_poisson
#check Virial.RandomMatching.Inventory.full_joint_poisson
#check Virial.RandomMatching.graphCenter_asymptotic
#check Virial.RandomMatching.graphScale_asymptotic
#check Virial.RandomMatching.Inventory.graphTable_marginals
#check Virial.RandomMatching.Inventory.graph_logarithmic_coupling
#check Virial.RandomMatching.Inventory.graph_joint_poisson
#check Virial.RandomMatching.Inventory.graph_slope_exists
#check Virial.RandomMatching.Profile.binomialMass_total
#check Virial.RandomMatching.Profile.critical_cycleTarget
#check Virial.RandomMatching.Profile.scaled_cycleTarget
#check Virial.RandomMatching.Profile.poisson_remainder_le
#check Virial.RandomMatching.Profile.scaled_remainder_le
#check Virial.RandomMatching.graphCenter_step_zero
#check Virial.RandomMatching.latticePeak_subsequence
#check Virial.RandomMatching.latticeProfile_half_step
#check Virial.RandomMatching.graphPowerScale_subsequence
#check Virial.RandomMatching.graphPowerScale_oscillates
#check Virial.RandomMatching.Profile.scaledWeight_tendsto
#check Virial.RandomMatching.Profile.weight_variance
#check Virial.RandomMatching.Profile.scaled_variance
#check Virial.RandomMatching.Inventory.virialLaw_eq_pmf
#check Virial.RandomMatching.Inventory.virialLaw_singleton
#check Virial.RandomMatching.Inventory.virialLaw_atomic
#check Virial.RandomMatching.Inventory.fixed_prefix_law
#check Virial.RandomMatching.Inventory.graph_critical_coupling
#check Virial.RandomMatching.Inventory.stream_event
#check Virial.RandomMatching.Inventory.stream_probability
#check Virial.RandomMatching.Inventory.streamMax_attained
#check Virial.RandomMatching.Inventory.streamSup_is_maximum
#check Virial.RandomMatching.Inventory.streamSup_law
#check Virial.RandomMatching.Inventory.graph_virial_limit
#check Virial.RandomMatching.Profile.critical_mean
#check Virial.RandomMatching.Profile.tail_probability_small
#check Virial.RandomMatching.Inventory.stream_independent
#check Virial.RandomMatching.Inventory.stream_marginal
#check Virial.RandomMatching.Profile.stream_summable_all
#check Virial.RandomMatching.Inventory.kernel_atom
#check Virial.RandomMatching.Inventory.joint_marginal
#check Virial.RandomMatching.Inventory.joint_event
#check Virial.RandomMatching.Inventory.common_logarithmic_coupling
#check Virial.RandomMatching.Inventory.common_joint_approximation
#check Virial.RandomMatching.Profile.mix_variance
#check Virial.RandomMatching.Profile.root_lower
#check Virial.RandomMatching.Profile.root_upper
#check Virial.RandomMatching.Profile.central_limit
#check Virial.RandomMatching.Profile.collision_eq
#check Virial.RandomMatching.Profile.mixed_limit
#check Virial.RandomMatching.Profile.collision_limit
#check Virial.RandomMatching.Profile.parity_limit
#check Virial.RandomMatching.Profile.variance_scale_limit
#check Virial.RandomMatching.Inventory.stream_variance
#check Virial.RandomMatching.Profile.linear_variance_limit
#check Virial.RandomMatching.Inventory.coupledMaxima_measurable
#print axioms Virial.RandomMatching.Circuit.doubleRows
#print axioms Virial.RandomMatching.Inventory.mem_graphCycles_iff_connected
#print axioms Virial.RandomMatching.Inventory.graphObserved_event
#print axioms Virial.RandomMatching.Inventory.countBound_of_half
#print axioms Virial.RandomMatching.Stein.Scalar.solve_bound
#print axioms Virial.RandomMatching.Stein.Scalar.telescope
#print axioms Virial.RandomMatching.Stein.Scalar.rawBound_of_flux
#print axioms Virial.RandomMatching.Stein.circuitPatterns_counts
#print axioms Virial.RandomMatching.Stein.circuit_size_bias
#print axioms Virial.RandomMatching.Stein.averaged_circuit_bound
#print axioms Virial.RandomMatching.Stein.averaged_circuit_limit
#print axioms Virial.RandomMatching.Inventory.fixed_raw_counts
#print axioms Virial.RandomMatching.Inventory.fixed_counts
#print axioms Virial.RandomMatching.Inventory.fixed_graph_events
#print axioms Virial.RandomMatching.subcritical_logMoments
#print axioms Virial.RandomMatching.cubic_window
#print axioms Virial.RandomMatching.cubicTVRate_tendsto
#print axioms Virial.RandomMatching.cubic_prefix_negligible
#print axioms Virial.RandomMatching.cubic_tail_negligible
#print axioms Virial.RandomMatching.cubic_graphBeyond
#print axioms Virial.RandomMatching.cubic_full_graph
#print axioms Virial.RandomMatching.cubic_joint_inventory
#print axioms Virial.RandomMatching.Inventory.cubic_poisson_of_half
#print axioms Virial.RandomMatching.subcritical_logBlock
#print axioms Virial.RandomMatching.Stein.meanChange_rate
#print axioms Virial.RandomMatching.Stein.cMean_patterns_mul
#print axioms Virial.RandomMatching.Stein.Scalar.circuitPatterns_card
#print axioms Virial.RandomMatching.Stein.cMean_exact
#print axioms Virial.RandomMatching.Stein.means_error
#print axioms Virial.RandomMatching.graphBeyond_small
#print axioms Virial.RandomMatching.full_graph_inventory
#print axioms Virial.RandomMatching.full_joint_inventory
#print axioms Virial.RandomMatching.Inventory.growing_raw_counts
#print axioms Virial.RandomMatching.Inventory.growing_count_bound
#print axioms Virial.RandomMatching.Inventory.growing_poisson
#print axioms Virial.RandomMatching.Inventory.cubic_joint_poisson
#print axioms Virial.RandomMatching.Inventory.virialPrefix_floor_simple
#print axioms Virial.RandomMatching.Inventory.virialPrefix_unbounded
#print axioms Virial.RandomMatching.Inventory.virial_distribution
#print axioms Virial.RandomMatching.Inventory.virialLaw_limit
#print axioms Virial.RandomMatching.Inventory.virialLaw_probability
#print axioms Virial.RandomMatching.Inventory.virialMass_total
#print axioms Virial.RandomMatching.Inventory.virialMass_support
#print axioms Virial.RandomMatching.Inventory.virialMass_cdf
#print axioms Virial.RandomMatching.Inventory.virialCDF_lt_one
#print axioms Virial.RandomMatching.Inventory.virialMass_unbounded
#print axioms Virial.RandomMatching.Stein.Flow.K_deriv
#print axioms Virial.RandomMatching.Stein.Flow.DD_smooth
#print axioms Virial.RandomMatching.Stein.Flow.H_deriv
#print axioms Virial.RandomMatching.Stein.Flow.J_diff
#print axioms Virial.RandomMatching.Stein.Flow.interpolation
#print axioms Virial.RandomMatching.Stein.Flow.finite_comparison
#print axioms Virial.RandomMatching.Stein.totalRate_bound
#print axioms Virial.RandomMatching.Stein.totalRate_tendsto
#print axioms Virial.RandomMatching.Inventory.full_raw_bound
#print axioms Virial.RandomMatching.Inventory.raw_logarithmic_rate
#print axioms Virial.RandomMatching.Inventory.logarithmic_count_bound
#print axioms Virial.RandomMatching.Inventory.logarithmic_poisson
#print axioms Virial.RandomMatching.Inventory.full_joint_poisson
#print axioms Virial.RandomMatching.graphCenter_asymptotic
#print axioms Virial.RandomMatching.graphScale_asymptotic
#print axioms Virial.RandomMatching.Inventory.graphTable_marginals
#print axioms Virial.RandomMatching.Inventory.graph_logarithmic_coupling
#print axioms Virial.RandomMatching.Inventory.graph_joint_poisson
#print axioms Virial.RandomMatching.Inventory.graph_slope_exists
#print axioms Virial.RandomMatching.Profile.binomialMass_total
#print axioms Virial.RandomMatching.Profile.critical_cycleTarget
#print axioms Virial.RandomMatching.Profile.scaled_cycleTarget
#print axioms Virial.RandomMatching.Profile.poisson_remainder_le
#print axioms Virial.RandomMatching.Profile.scaled_remainder_le
#print axioms Virial.RandomMatching.graphCenter_step_zero
#print axioms Virial.RandomMatching.latticePeak_subsequence
#print axioms Virial.RandomMatching.latticeProfile_half_step
#print axioms Virial.RandomMatching.graphPowerScale_subsequence
#print axioms Virial.RandomMatching.graphPowerScale_oscillates
#print axioms Virial.RandomMatching.Profile.scaledWeight_tendsto
#print axioms Virial.RandomMatching.Profile.weight_variance
#print axioms Virial.RandomMatching.Profile.scaled_variance
#print axioms Virial.RandomMatching.Inventory.virialLaw_eq_pmf
#print axioms Virial.RandomMatching.Inventory.virialLaw_singleton
#print axioms Virial.RandomMatching.Inventory.virialLaw_atomic
#print axioms Virial.RandomMatching.Inventory.fixed_prefix_law
#print axioms Virial.RandomMatching.Inventory.graph_critical_coupling
#print axioms Virial.RandomMatching.Inventory.stream_event
#print axioms Virial.RandomMatching.Inventory.stream_probability
#print axioms Virial.RandomMatching.Inventory.streamMax_attained
#print axioms Virial.RandomMatching.Inventory.streamSup_is_maximum
#print axioms Virial.RandomMatching.Inventory.streamSup_law
#print axioms Virial.RandomMatching.Inventory.graph_virial_limit
#print axioms Virial.RandomMatching.Profile.critical_mean
#print axioms Virial.RandomMatching.Profile.tail_probability_small
#print axioms Virial.RandomMatching.Inventory.stream_independent
#print axioms Virial.RandomMatching.Inventory.stream_marginal
#print axioms Virial.RandomMatching.Profile.stream_summable_all
#print axioms Virial.RandomMatching.Inventory.kernel_atom
#print axioms Virial.RandomMatching.Inventory.joint_marginal
#print axioms Virial.RandomMatching.Inventory.joint_event
#print axioms Virial.RandomMatching.Inventory.common_logarithmic_coupling
#print axioms Virial.RandomMatching.Inventory.common_joint_approximation
#print axioms Virial.RandomMatching.Profile.mix_variance
#print axioms Virial.RandomMatching.Profile.root_lower
#print axioms Virial.RandomMatching.Profile.root_upper
#print axioms Virial.RandomMatching.Profile.central_limit
#print axioms Virial.RandomMatching.Profile.collision_eq
#print axioms Virial.RandomMatching.Profile.mixed_limit
#print axioms Virial.RandomMatching.Profile.collision_limit
#print axioms Virial.RandomMatching.Profile.parity_limit
#print axioms Virial.RandomMatching.Profile.variance_scale_limit
#print axioms Virial.RandomMatching.Inventory.stream_variance
#print axioms Virial.RandomMatching.Profile.linear_variance_limit
#print axioms Virial.RandomMatching.Inventory.coupledMaxima_measurable

-- Full-triangle maxima, growing-order estimates and the scope of the count comparison.
#check Virial.RandomMatching.matching_maxima
#check Virial.RandomMatching.scaled_margins
#check Virial.RandomMatching.graph_window_comparison
#check Virial.RandomMatching.virial_max_tight
#check Virial.RandomMatching.logarithmic_inventory
#check Virial.RandomMatching.logarithmic_coupling_transfer
#check Virial.RandomMatching.virial_inventory_approximation
#check Virial.RandomMatching.weighted_inventory
#check Virial.RandomMatching.Stein.tv_geometric_bound
#check Virial.RandomMatching.Stein.Smoothing.survival_smoothing
#check Virial.RandomMatching.Inventory.couple
#check Virial.RandomMatching.Inventory.logarithmic_poisson_of_counts
#check Virial.RandomMatching.virial_prefix_approximation
#check Virial.RandomMatching.Inventory.virial_poisson_transfer
#check Virial.RandomMatching.Stein.Smoothing.smooth_integral_order
#check Virial.RandomMatching.Inventory.logarithmic_poisson_of_pairing
#check Virial.RandomMatching.Inventory.product_event_bound
#check Virial.RandomMatching.graph_inventory_approximation
#check Virial.RandomMatching.scaled_graph_sandwich
#check Virial.RandomMatching.scaled_graph_limit
#check Virial.RandomMatching.scaled_virial_limit
#check Virial.RandomMatching.latticePeak_isGreatest
#check Virial.RandomMatching.latticeValue_eq_peak_iff
#check Virial.RandomMatching.latticePeak_periodic
#check Virial.RandomMatching.existsUnique_graphCenter
#check Virial.RandomMatching.virial_tail_tight
#check Virial.RandomMatching.Forcing.pairing_size_bias
#check Virial.RandomMatching.Forcing.force_disjoint
#check Virial.RandomMatching.grid_mul_defect
#check Virial.RandomMatching.grid_exp_defect
#check Virial.RandomMatching.grid_log_transport
#check Virial.RandomMatching.reverse_log_stability
#check Virial.RandomMatching.composedColumn_step
#check Virial.RandomMatching.composedColumn_perturbation
#check Virial.RandomMatching.clean_composed_log
#check Virial.RandomMatching.center_even
#check Virial.RandomMatching.center_odd
#check Virial.RandomMatching.occ_inverse_mass
#check Virial.RandomMatching.Excess.finite_excess
#check Virial.RandomMatching.clean_log_pairing
#check Virial.RandomMatching.clean_log_simple
#check Virial.RandomMatching.uniform_column_error
#check Virial.RandomMatching.matching_prefix_bound
#check Virial.RandomMatching.virialSup_mem
#check Virial.RandomMatching.virialAtoms_countable
#check Virial.RandomMatching.virialSup_four
#check Virial.RandomMatching.Inventory.poisson_total
#check Virial.RandomMatching.Inventory.extend_observed
#check Virial.RandomMatching.virialWeight_uniform
#check Virial.RandomMatching.virialPrefix_eventually_eq
#check Virial.RandomMatching.Inventory.poisson_of_countBound
#check Virial.RandomMatching.Inventory.simple_iff_two
#check Virial.RandomMatching.Inventory.raw_zero_mass
#check Virial.RandomMatching.Inventory.condition_events
#check Virial.RandomMatching.Inventory.raw_of_means
#check Virial.RandomMatching.graph_inventory_comparison
#print Virial.RandomMatching.maxError
#print Virial.RandomMatching.relativeAt
#print Virial.RandomMatching.orderError
#print Virial.RandomMatching.graphCenter
#print Virial.RandomMatching.graphScale
#print Virial.RandomMatching.simpleProb
#print Virial.RandomMatching.cycleTarget
#print Virial.RandomMatching.prefixRate
#print Virial.RandomMatching.prefixDistance
#print Virial.RandomMatching.inventoryDistance
#print Virial.RandomMatching.Stein.Solutions
#print Virial.RandomMatching.Stein.Discrepancies
#print Virial.RandomMatching.Inventory.parameter
#print Virial.RandomMatching.Inventory.CountBound
#print Virial.RandomMatching.Inventory.Marginals
#print Virial.RandomMatching.Inventory.onMatch
#print Virial.RandomMatching.Inventory.goodMass
#print Virial.RandomMatching.virialPrefix
#print Virial.RandomMatching.Inventory.rawParameter
#print Virial.RandomMatching.Inventory.RawBound
#print Virial.RandomMatching.GraphComparison
#print Virial.RandomMatching.graphBeyond
#print Virial.RandomMatching.graphFromCounts
#print axioms Virial.RandomMatching.matching_maxima
#print axioms Virial.RandomMatching.scaled_margins
#print axioms Virial.RandomMatching.graph_window_comparison
#print axioms Virial.RandomMatching.virial_max_tight
#print axioms Virial.RandomMatching.logarithmic_inventory
#print axioms Virial.RandomMatching.logarithmic_coupling_transfer
#print axioms Virial.RandomMatching.virial_inventory_approximation
#print axioms Virial.RandomMatching.weighted_inventory
#print axioms Virial.RandomMatching.Stein.tv_geometric_bound
#print axioms Virial.RandomMatching.Stein.Smoothing.survival_smoothing
#print axioms Virial.RandomMatching.Inventory.couple
#print axioms Virial.RandomMatching.Inventory.logarithmic_poisson_of_counts
#print axioms Virial.RandomMatching.virial_prefix_approximation
#print axioms Virial.RandomMatching.Inventory.virial_poisson_transfer
#print axioms Virial.RandomMatching.Stein.Smoothing.smooth_integral_order
#print axioms Virial.RandomMatching.Inventory.logarithmic_poisson_of_pairing
#print axioms Virial.RandomMatching.Inventory.product_event_bound
#print axioms Virial.RandomMatching.graph_inventory_approximation

#check Virial.RandomMatching.pairAvg_le_iff
#check Virial.RandomMatching.simple_log_majorant
#check Virial.RandomMatching.logMoments_of_pairing
#check Virial.RandomMatching.pairAvg_exceptionalPairs
#check Virial.RandomMatching.logPull_majorant
#check Virial.RandomMatching.pairLogBound_of_recovery
#check Virial.RandomMatching.loop_identity
#check Virial.RandomMatching.recover_triangular
#check Virial.RandomMatching.cycleLog_majorant
#check Virial.RandomMatching.logMoments_of_cycles
#check Virial.RandomMatching.eligiblePairs_limit
#check Virial.RandomMatching.exceptionalPairs_limit
#check Virial.RandomMatching.recoverColumn_limit
#check Virial.RandomMatching.pairAvg_stubCount
#check Virial.RandomMatching.Relabel.exchange
#check Virial.RandomMatching.Tiny.mul
#check Virial.RandomMatching.logAt_deriv
#check Virial.RandomMatching.bdd_eligiblePairs
#check Virial.RandomMatching.tiny_loopCoeff_sub
#check Virial.RandomMatching.Circuit.dichotomy
#check Virial.RandomMatching.tiny_pairRatio_logAt
#check Virial.RandomMatching.recoverMean_limit
#check Virial.RandomMatching.pairAvg_separated
#check Virial.RandomMatching.pointed_total
#check Virial.RandomMatching.tiny_pairLog_logAt
#check Virial.RandomMatching.apart_bounds
#check Virial.RandomMatching.apart_error
#check Virial.RandomMatching.cMean_limit
#check Virial.RandomMatching.circuit_variance_limit
#check Virial.RandomMatching.recoversLog
#check Virial.RandomMatching.pairLogBound
#check Virial.RandomMatching.logMoments
#check Virial.RandomMatching.federbush

-- Show the two probability statements and the hypotheses discharged here.
#print Virial.RandomMatching.Adj
#print Virial.RandomMatching.Regular
#print Virial.RandomMatching.graphs
#print Virial.RandomMatching.fraction
#print Virial.RandomMatching.IsMatching
#print Virial.RandomMatching.matchingSets
#print Virial.RandomMatching.matchingCount
#print Virial.RandomMatching.completeCount
#print Virial.RandomMatching.pairingMean
#print Virial.RandomMatching.graphSeq
#print Virial.RandomMatching.virialSeq
#print Virial.RandomMatching.diff
#print Virial.RandomMatching.L
#print Virial.RandomMatching.dRef
#print Virial.RandomMatching.uRef
#print Virial.RandomMatching.CloseTo
#print Virial.RandomMatching.BothPositive
#print Virial.RandomMatching.BothClose
#print Virial.RandomMatching.coeff
#print Virial.RandomMatching.residual
#print Virial.RandomMatching.logError
#print Virial.RandomMatching.PairLogBound
#print Virial.RandomMatching.LogMoments
#print axioms Virial.RandomMatching.logMoments
#print axioms Virial.RandomMatching.federbush

#check Virial.RandomMatching.mean_transfer
#check Virial.RandomMatching.squareBound_of_pairing
#check Virial.RandomMatching.simplicity_floor
#check Virial.RandomMatching.sum_choose_stubOverlap
#check Virial.RandomMatching.stubCount_of_simple
#check Virial.RandomMatching.stubCount_refl
#check Virial.RandomMatching.Shift.shift_identity
#check Virial.RandomMatching.walk_zonal
#check Virial.RandomMatching.level_step
#check Virial.RandomMatching.orbit_equiv
#check Virial.RandomMatching.exchanges_radial
#check Virial.RandomMatching.covar_exchanges
#check Virial.RandomMatching.shiftedSum_le_amplitudeEval
#check Virial.RandomMatching.shifted_amplitude_le
#check Virial.RandomMatching.shiftedSum_nonneg
#check Virial.RandomMatching.walk_proportional
#check Virial.RandomMatching.recover_level
#check Virial.RandomMatching.kernel_total
#check Virial.RandomMatching.coord_radial_one
#check Virial.RandomMatching.coord_radial_inv
#check Virial.RandomMatching.zonal_addition
#check Virial.RandomMatching.overlap_covariance
#check Virial.RandomMatching.coord_overlap
#check Virial.RandomMatching.pairing_coord_identity
#check Virial.RandomMatching.pairing_coord_second
#check Virial.RandomMatching.pairing_coord_decay
#check Virial.RandomMatching.squareBound
#check Virial.RandomMatching.countsBound
#check Virial.RandomMatching.federbush_of_logMoments
#check Virial.RandomMatching.simple_coord_second

#check Virial.RandomMatching.wt_mul_le
#check Virial.RandomMatching.wt_high
#check Virial.RandomMatching.wt_low_sharp
#check Virial.RandomMatching.ref_lower
#check Virial.RandomMatching.bothClose_of_bound
#check Virial.RandomMatching.graphs_nonempty
#check Virial.RandomMatching.relative_of_tight
#check Virial.RandomMatching.simultaneous_of_tight
#check Virial.RandomMatching.phi_le
#check Virial.RandomMatching.exp_phi_le
#check Virial.RandomMatching.weighted_rate_lt_one
#check Virial.RandomMatching.wt_exp_le
#check Virial.RandomMatching.wt_log_le
#check Virial.RandomMatching.finite_log_bound
#check Virial.RandomMatching.tight_of_blocks
#check Virial.RandomMatching.simultaneous_of_blocks
#check Virial.RandomMatching.card_pairFiber
#check Virial.RandomMatching.simplePair_iff_regular
#check Virial.RandomMatching.pairing_conditional
#check Virial.RandomMatching.typical_of_pairings
#check Virial.RandomMatching.wt_level
#check Virial.RandomMatching.level_eq_choose
#check Virial.RandomMatching.amplitude_nat_le
#check Virial.RandomMatching.counts_of_levels
#check Virial.RandomMatching.fixedBlocks_of_moments
#check Virial.RandomMatching.simultaneous_of_moments
#check Virial.RandomMatching.shifted_coeff_nonneg
#check Virial.RandomMatching.relative_of_moments
#check Virial.RandomMatching.level_expansion
#check Virial.RandomMatching.coord_unique
#check Virial.RandomMatching.levelMoments_iff
#check Virial.RandomMatching.orthogonal_of_triangular
#check Virial.RandomMatching.orbit_coord_second
#check Virial.RandomMatching.federbush_of_estimates

-- Require these particular public statements as well as a nonempty library.
#check Virial.BlockGeometry.k33_dimension
#check Virial.BlockGeometry.k44_dimension
#check Virial.BlockGeometry.k33_example
#check Virial.BlockGeometry.k44_example
#check Virial.BlockGeometry.optimal_interblock_rigidity
#check Virial.Crystal.four
#check Virial.Crystal.six
#check Virial.Hex.six
#check Virial.Crystal.Shear.four
#check Virial.Crystal.Shear.six
#check Virial.Hex.Tilt.six
#check Virial.Crystal.primitive_four
#check Virial.Crystal.primitive_six
#check Virial.Hex.primitive_six
#check Virial.Cell.translated
#check Virial.Cell.unique
#check Virial.Cell.rank
#check Virial.Realization.automorphism
#check Virial.Dimer.vacancy_rec
#check Virial.Dimer.pressure_deriv
#check Virial.Realization.volume
#check Virial.Realization.volume_map
#check Virial.Spectral.path_operator
#check Virial.Spectral.represent
#check Virial.Spectral.root_law
#check Virial.Spectral.Column.root_bound
#check Virial.Spectral.volume_limits
#check Virial.Spectral.RootLaw.derivative
#check Virial.Spectral.V_tendsto_cobounded
#check Virial.Spectral.RootLaw.germ
#check Virial.Pressure.real_expansion
#check Virial.Spectral.RootLaw.expansion
#check Virial.Spectral.RootLaw.vacancy_bound
#check Virial.Spectral.rho_deriv_pos
#check Virial.Spectral.fugacity_analytic
#check Virial.Spectral.RootLaw.fullRange
#check Virial.Spectral.VirialExpansion.real_germ
#check Virial.Spectral.VirialExpansion.continues
#check Virial.Realization.volume_density_error
#check Virial.Realization.volume_pressure_error_sharp
#check Virial.Realization.thermodynamics
#check Virial.Crystal.thermodynamics_four
#check Virial.Crystal.thermodynamics_six
#check Virial.Hex.thermodynamics_six
#check Virial.Spectral.RootLaw.four_signs_of_contour
#check Virial.Spectral.RootLaw.four_signs_of_circle
#check Virial.FirstReturn.centered
#check Virial.FirstReturn.Cover.node
#check Virial.FirstReturn.Solution.nonneg
#check Virial.FirstReturn.Cover.pad
#check Virial.FirstReturn.Solution.cut_child
#check Virial.FirstReturn.present_eq
#check Virial.FirstReturn.access_cost
#check Virial.FirstReturn.children_eq
#check Virial.FirstReturn.grandchild_bound
#check Virial.FirstReturn.ticket_cases
#check Virial.FirstReturn.Solution.crossing
#check Virial.FirstReturn.collect_step
#check Virial.FirstReturn.block_three
#check Virial.FirstReturn.block_four
#check Virial.FirstReturn.Solution.expand
#check Virial.FirstReturn.Solution.arrival
#check Virial.FirstReturn.compare
#check Virial.FirstReturn.Solution.follow
#check Virial.FirstReturn.Solution.limit
#check Virial.FirstReturn.density_bound
#check Virial.FirstReturn.coarse
#check Virial.FirstReturn.sharp
#check Virial.FirstReturn.row_mass
#check Virial.FirstReturn.phase_le_mass
#check Virial.FirstReturn.polynomial_test
#check Virial.FirstReturn.uniform_test
#check Virial.FirstReturn.Row.truncate
#check Virial.FirstReturn.simplex_test
#check Virial.FirstReturn.lift_test
#check Virial.FirstReturn.WordBound.upper
#check Virial.FirstReturn.four
#check Virial.FirstReturn.lift
#check Virial.FirstReturn.five
#check Virial.ReturnTail.return_tail
#check Virial.Spectral.entropy_deriv
#check Virial.Spectral.entropy_split
#check Virial.Spectral.entropy_euler
#check Virial.Spectral.entropy_expansion
#check Virial.Spectral.FullRange.correction_analyticOn
#check Virial.Spectral.EntropyExpansion.continues
#check Virial.Spectral.EntropyExpansion.unique
#check Virial.Spectral.VirialExpansion.coefficient_identity
#check Virial.Spectral.RootLaw.physicalSeries
#check Virial.Spectral.PhysicalSeries.identity
#check Virial.Spectral.PhysicalSeries.continues
#check Virial.Spectral.RootLaw.rho_lt_one
#check Virial.Spectral.RootLaw.saturation
#check Virial.Spectral.FullRange.entropy_minimum
#check Virial.Spectral.RootLaw.height_bound
#check Virial.Spectral.height_cutoffs
#check Virial.Spectral.VirialExpansion.extend_access
#check Virial.Spectral.PhysicalSeries.four_signs_of_radius_bound
#check Virial.Spectral.PhysicalSeries.four_signs_of_contour
#check Virial.Spectral.PhysicalSeries.four_signs_of_circle
#check Virial.Signs.euler_series
#check Virial.Signs.coefficient_identity_of_euler
#check Virial.Signs.pringsheim
#check Virial.Signs.sign_conclusion
#check Virial.Pressure.four_signs_of_contour
#check Virial.Pressure.four_signs_of_circle

-- Certified walk tables, the infinite tail and the graph-level estimates.
#check Virial.Certificate.four_table
#check Virial.Certificate.lift_table
#check Virial.Certificate.five_table
#check Virial.Certificate.four_collision
#check Virial.Certificate.lift_collision
#check Virial.Certificate.five_collision
#check Virial.Certificate.four_summary
#check Virial.Certificate.lift_summary
#check Virial.Certificate.five_summary
#check Virial.Certificate.Half.middle
#check Virial.Certificate.divide_degree
#check Virial.Certificate.all_later
#check Virial.Certificate.four_words
#check Virial.Certificate.lift_words
#check Virial.Certificate.five_words
#check Virial.Certificate.four_density
#check Virial.Certificate.lift_density
#check Virial.Certificate.five_density
#check Virial.Certificate.Fixed.up_least
#check Virial.Certificate.Fixed.row_bound
#check Virial.Certificate.Fixed.tail_bound
#check Virial.Certificate.Fixed.total_bound
#check Virial.Certificate.Fixed.four_scaled
#check Virial.Certificate.Fixed.lift_scaled
#check Virial.Certificate.Fixed.five_scaled
#print Virial.Certificate.Fixed.total
#print Virial.Certificate.fourRows
#print Virial.Certificate.liftRows
#print Virial.Certificate.fiveRows
#print Virial.Certificate.estimate
#print Virial.Certificate.score
#print Virial.Certificate.evaluate
#print Virial.Certificate.remainder
#print Virial.Certificate.fourBound
#print Virial.Certificate.liftBound
#print Virial.Certificate.fiveBound

-- The reference solution does not depend on which proposal was used.
#check Virial.Forward.exists_lower
#check Virial.Forward.unique_lower
#check Virial.Forward.enclose
#check Virial.Grid.residual_ok
#check Virial.Grid.Sample.solve
#check Virial.Grid.Inside.controls
#check Virial.Grid.Sample.certify
#check Virial.Grid.Records.fourRows_length
#check Virial.Grid.Records.liftRows_length
#check Virial.Grid.Records.fiveRows_length
#check Virial.Grid.Records.fourRows_ok
#check Virial.Grid.Records.liftRows_ok
#check Virial.Grid.Records.fiveRows_ok
#check Virial.Grid.four_disks
#check Virial.Grid.lift_disks
#check Virial.Grid.five_disks
#check Virial.Grid.four_cover
#check Virial.Grid.lift_cover
#check Virial.Grid.five_cover
#print Virial.Grid.Curve.atTime
#print Virial.Grid.fourCurve
#print Virial.Grid.roundCurve
#print Virial.Grid.AtPoint
#print Virial.Grid.Inside
#print Virial.Grid.Controlled
#print Virial.Grid.ceiling
#print Virial.Grid.Sample.check

-- Local costs, ordered image certificates and strict contour tests.
#check Virial.Grid.Box.has.shift
#check Virial.Grid.Data.absent_ok
#check Virial.Grid.Data.local_ok
#check Virial.Grid.Data.sharp_ok
#check Virial.Grid.Data.coarse_ok
#check Virial.Grid.AtPoint.enclose
#check Virial.Grid.reject_changed_image
#check Virial.Grid.four_image
#check Virial.Grid.lift_image
#check Virial.Grid.five_image
#check Virial.Grid.Records.fourImages_ok
#check Virial.Grid.Records.liftImages_ok
#check Virial.Grid.Records.fiveImages_ok
#check Virial.Grid.four_path
#check Virial.Grid.lift_path
#check Virial.Grid.five_path
#check Virial.Grid.four_access
#check Virial.Grid.lift_access
#check Virial.Grid.five_access
#check Virial.Grid.Records.liftChildImages_ok
#check Virial.Grid.Records.refined_ok
#check Virial.Grid.Records.refined_chain
#check Virial.Grid.Records.refined_length
#check Virial.Grid.refined_image
#print Virial.Grid.FiniteAccess
#print Virial.Grid.Certified
#print Virial.Grid.Test.safe
#print Virial.Grid.spec
#print Virial.Grid.fourTest
#print Virial.Grid.liftTest
#print Virial.Grid.fiveTest

-- The rectangle argument principle and four-dimensional application.
#check Virial.Grid.covers_interval
#check Virial.Rect.continuous_log
#check Virial.Rect.Change.unique
#check Virial.Rect.zero_free
#check Virial.Rect.linear
#check Virial.Rect.TwoTurns.winds
#check Virial.Rect.extract
#check Virial.Rect.wind_sum
#check Virial.Rect.count
#check Virial.Rect.cuts_ok
#check Virial.Rect.cut_controls
#check Virial.Rect.two_turns
#check Virial.Rect.four_winding
#check Virial.Rect.four_count
#check Virial.Grid.four_signs
#check Virial.Crystal.signs_four
#print axioms Virial.Rect.four_count
#print axioms Virial.Crystal.signs_four
#print Virial.Rect.inside
#print Virial.Rect.target
#print Virial.Rect.Change
#print Virial.Rect.Winds
#print Virial.Rect.cut

-- The complete six-dimensional signs, from ordered disks to physical limits.
#check Virial.Grid.all_arcs
#check Virial.Grid.lift_directions
#check Virial.Grid.five_directions
#check Virial.Grid.lift_needs_refinement
#check Virial.Grid.Comparison.directional
#check Virial.Grid.Comparison.boundary
#check Virial.Grid.lift_boundary
#check Virial.Grid.five_boundary
#check Virial.Grid.Comparison.join
#check Virial.Grid.Comparison.signs
#check Virial.Grid.lift_signs
#check Virial.Grid.five_signs
#check Virial.Spectral.FourSigns.at_cutoff
#check Virial.Hex.signs_six
#check Virial.Crystal.signs_six
#print axioms Virial.Hex.signs_six
#print axioms Virial.Crystal.signs_six
#print Virial.Grid.Comparison.test
#print Virial.Grid.Comparison.Boundary
#print Virial.Grid.liftComparison
#print Virial.Grid.fiveComparison
#print Virial.SignedThermodynamics
#print Virial.Pressure.Growth

-- Fixed-size entropy, feasibility, rounding, and the same signed coefficients.
#check Virial.Dimer.Z_by_size
#check Virial.Dimer.count_rec
#check Virial.Dimer.count_shape
#check Virial.Dimer.weight_between
#check Virial.Dimer.sandwich
#check Virial.Dimer.canonical_of_minimum
#check Virial.Dimer.canonical_zero
#check Virial.Dimer.rounded_density
#check Virial.Realization.volume_growth
#check Virial.Spectral.FullRange.fixed_size
#check Virial.Spectral.CountsAt.unique
#check Virial.Spectral.Limits.canonical
#check Virial.SignedThermodynamics.canonical
#check Virial.Crystal.canonical_four
#check Virial.Hex.canonical_six
#check Virial.Crystal.canonical_six
#print axioms Virial.Crystal.canonical_four
#print axioms Virial.Hex.canonical_six
#print axioms Virial.Crystal.canonical_six
#print Virial.Dimer.count
#print Virial.Dimer.specific
#print Virial.Dimer.HasCanonicalEntropy
#print Virial.Spectral.CountsAt
#print Virial.Spectral.CanonicalLimits
#print Virial.CanonicalThermodynamics

-- Expose the definitions behind the graph-level statements in the CI log.
#print Virial.Signs.CoefficientIdentity
#print Virial.Signs.Continues
#print Virial.Spectral.EntropyExpansion
#print Virial.Spectral.PhysicalSeries
#print Virial.Spectral.FourSigns
#print Virial.Thermodynamics
#print Virial.FirstReturn.Reference
#print Virial.FirstReturn.Model.allowed
#print Virial.FirstReturn.Model.turns
#print Virial.FirstReturn.Model.W
#print Virial.FirstReturn.Model.coarseError
#print Virial.FirstReturn.Model.sharpError

/- Fail on an unapproved transitive axiom, including a placeholder or native reduction. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  -- Use Lean's collectAxioms traversal on every root. Sharing the visited set
  -- skips only constants whose dependencies have already been checked.
  let mut seen : CollectAxioms.State := {}
  let mut total := 0
  for (name, info) in env.constants.toList do
    unless (`Virial).isPrefixOf name do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      let (_, visited) := ((CollectAxioms.collect name).run env).run seen
      seen := visited
      for dep in seen.axioms do
        unless allowed.contains dep do
          throwError m!"{name} depends on {dep}"
      total := total + 1
    | _ => pure ()
  if total == 0 then throwError "No Virial theorems were imported"
  logInfo m!"Axiom check passed for {total} Virial declarations"
