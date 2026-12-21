import PebbleExtracted.Proofs

-- Branchless checks, per-party Round-3 share norm bounds, & combine
#print axioms PebbleExtracted.Proofs.checks_center_spec
#print axioms PebbleExtracted.Proofs.checks_reduce_signed_spec
#print axioms PebbleExtracted.Proofs.checks_inf_norm_lt_spec
#print axioms PebbleExtracted.Proofs.checks_party_share_norm_ok_spec
#print axioms PebbleExtracted.Proofs.checks_party_share_norm_rejects_oversized
#print axioms PebbleExtracted.Proofs.checks_hint_weight_spec
#print axioms PebbleExtracted.Proofs.checks_combine_ok_spec
#print axioms PebbleExtracted.Proofs.checks_combine_rejects_invalid_bounds
#print axioms PebbleExtracted.Proofs.checks_ct_eq_32_spec

-- Branchless Q64 fixed-point exp(-x)
#print axioms PebbleExtracted.Proofs.fixed_mask128_spec
#print axioms PebbleExtracted.Proofs.fixed_min128_spec
#print axioms PebbleExtracted.Proofs.fixed_reduce_spec
#print axioms PebbleExtracted.Proofs.fixed_exp_neg_small_spec
#print axioms PebbleExtracted.Proofs.fixed_exp_neg_q64_spec

-- Discrete Gaussian sampler
#print axioms PebbleExtracted.Proofs.gauss_coef_q96_spec
#print axioms PebbleExtracted.Proofs.gauss_bits_for_spec
#print axioms PebbleExtracted.Proofs.gauss_trial_spec

-- Fallible rejection sampling
#print axioms PebbleExtracted.Proofs.reject_stat_mismatch_none
#print axioms PebbleExtracted.Proofs.reject_stat_some_spec
#print axioms PebbleExtracted.Proofs.reject_exponent_q64_spec
#print axioms PebbleExtracted.Proofs.reject_accept_spec

-- Replicated short secret sharing (RSS) & < T coalition privacy
#print axioms PebbleExtracted.Proofs.rss_popcount_spec
#print axioms PebbleExtracted.Proofs.rss_owner_spec
#print axioms PebbleExtracted.Proofs.rss_subsets_spec
#print axioms PebbleExtracted.Proofs.rss_share_subsets_spec
#print axioms PebbleExtracted.Proofs.rss_recover_spec
#print axioms PebbleExtracted.Proofs.rss_valid_act_spec
#print axioms PebbleExtracted.Proofs.rss_coalition_lt_t_key_recovery_impossible
#print axioms PebbleExtracted.Proofs.rss_coalition_lt_t_missing_share_extracted

-- Canonical 23-bit wire codec (full loop refinement, canonicality, roundtrip, & uniqueness)
#print axioms PebbleExtracted.Proofs.wire_packed_len_spec
#print axioms PebbleExtracted.Proofs.wire_unpack23_rejects_bad_len
#print axioms PebbleExtracted.Proofs.wire_pack23_spec
#print axioms PebbleExtracted.Proofs.wire_unpack23_spec
#print axioms PebbleExtracted.Proofs.wire_unpack23_canonical
#print axioms PebbleExtracted.Proofs.wire_unpack23_pack23_roundtrip
#print axioms PebbleExtracted.Proofs.wire_pack23_unpack23_roundtrip

-- DKG state machine (|I| >= 2, no N-of-N/singleton, pk+t0 echo)
#print axioms PebbleExtracted.Proofs.dkg_subset_size_ok_iff
#print axioms PebbleExtracted.Proofs.dkg_rejects_singleton_and_n_of_n
#print axioms PebbleExtracted.Proofs.dkg_echo_requires_pk_and_t0
#print axioms PebbleExtracted.Proofs.dkg_strict_phase_progression

-- O(1) MonotonicEpochGuard FSM & nonce-reuse / rollback impossibility
#print axioms PebbleExtracted.Proofs.epoch_state_valid_iff_inv
#print axioms PebbleExtracted.Proofs.epoch_new_establishes_inv
#print axioms PebbleExtracted.Proofs.epoch_begin_strictly_monotonic_and_capped
#print axioms PebbleExtracted.Proofs.epoch_consume_anti_rollback
#print axioms PebbleExtracted.Proofs.epoch_halt_irreversible
#print axioms PebbleExtracted.Proofs.epoch_reach_spent_mono
#print axioms PebbleExtracted.Proofs.epoch_consume_rejects_replay_and_earlier
#print axioms PebbleExtracted.Proofs.epoch_no_two_consumes_same_epoch

-- Verified parameters, fixed-point ln(M), & separate-(k,l,n) Weak AD-Binding
#print axioms PebbleExtracted.Proofs.params_valid_sigma_iff
#print axioms PebbleExtracted.Proofs.params_ad_verify_norm_sq_ok_spec
#print axioms PebbleExtracted.Proofs.params_ln_m_65_2_2_eq_ln2
#print axioms PebbleExtracted.Proofs.params_ln_m_65_2_2_approx_log2
#print axioms PebbleExtracted.Proofs.params_ln_m_ada_44_verified
#print axioms PebbleExtracted.Proofs.params_ln_m_pebble_all_verified
#print axioms PebbleExtracted.Proofs.params_approved_pebble_ada_only_44
#print axioms PebbleExtracted.Proofs.params_approved_pebble_valid
#print axioms PebbleExtracted.Proofs.params_with_sessions_preserves_valid
#print axioms PebbleExtracted.Proofs.params_max_shares_per_party_bounds_recover
#print axioms PebbleExtracted.Proofs.params_per_party_z_bound_spec
#print axioms PebbleExtracted.Proofs.ada_binding_kl_of_equal_dim
#print axioms PebbleExtracted.Proofs.ada_binding_kl_separate_44_T2
#print axioms PebbleExtracted.Proofs.ada_binding_kl_separate_44_T3
#print axioms PebbleExtracted.Proofs.ada_binding_kl_fails_65_T2
#print axioms PebbleExtracted.Proofs.ada_binding_kl_fails_65_T3
#print axioms PebbleExtracted.Proofs.ada_binding_kl_fails_87_T2
#print axioms PebbleExtracted.Proofs.ada_binding_kl_fails_87_T3
#print axioms PebbleExtracted.Proofs.approved_pebble_ada_implies_ada_binding_kl

-- Extended-precision exp(-x) & 256-bit Gaussian/rejection trials (no 3.76-sigma zero-clipping)
#print axioms PebbleExtracted.Proofs.fixed_mask64_spec
#print axioms PebbleExtracted.Proofs.fixed_reduce_extended_spec
#print axioms PebbleExtracted.Proofs.exp_neg_extended_spec
#print axioms PebbleExtracted.Proofs.exp_neg_nonzero_through_tail
#print axioms PebbleExtracted.Proofs.fixed_exp_neg_u256_threshold_spec
#print axioms PebbleExtracted.Proofs.fixed_lt_u256_spec
#print axioms PebbleExtracted.Proofs.fixed_lt_exp_neg_u256_spec
#print axioms PebbleExtracted.Proofs.gauss_trial_extended_spec
#print axioms PebbleExtracted.Proofs.reject_accept_extended_spec

-- Unconditional ADA release gate
#print axioms PebbleExtracted.Proofs.release_ada_proof_ok_iff

-- Bounded Round-3 combine-failure RetryGuard FSM
#print axioms PebbleExtracted.Proofs.retry_guard_new_valid
#print axioms PebbleExtracted.Proofs.retry_record_combine_fail_spec
#print axioms PebbleExtracted.Proofs.retry_record_combine_ok_spec
#print axioms PebbleExtracted.Proofs.retry_guard_bounds_combine_failures

-- DKG subset echo & leader-framing prevention
#print axioms PebbleExtracted.Proofs.dkg_subset_echo_ok_iff
#print axioms PebbleExtracted.Proofs.dkg_complaint_prevents_leader_framing
#print axioms PebbleExtracted.Proofs.dkg_complaint_requires_valid_seed_openings
