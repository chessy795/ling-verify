import LingMath

-- Diversity (32 theorems/lemmas)
#print axioms LingMath.Diversity.types_le_tokens
#print axioms LingMath.Diversity.ttr_pos
#print axioms LingMath.Diversity.ttr_le_one
#print axioms LingMath.Diversity.ttr_eq_one_iff_nodup
#print axioms LingMath.Diversity.types_mono_append
#print axioms LingMath.Diversity.herdanC_bounds
#print axioms LingMath.Diversity.herdanC_eq_one_iff
#print axioms LingMath.Diversity.herdanC_strictMono_V
#print axioms LingMath.Diversity.guiraudR_le_sqrt
#print axioms LingMath.Diversity.guiraudR_sq_eq
#print axioms LingMath.Diversity.log_le_dugastU
#print axioms LingMath.Diversity.dugastU_eq_inv_maas
#print axioms LingMath.Diversity.tokenTotal_le_moment2
#print axioms LingMath.Diversity.moment2_le_tokenTotal_sq
#print axioms LingMath.Diversity.sq_tokenTotal_le_card_mul_moment2
#print axioms LingMath.Diversity.yuleK_nonneg
#print axioms LingMath.Diversity.yuleK_eq_zero_iff_all_hapax
#print axioms LingMath.Diversity.yuleK_lt_const
#print axioms LingMath.Diversity.yuleK_mul_yuleI
#print axioms LingMath.Diversity.simpsonD_ge_inv_types
#print axioms LingMath.Diversity.simpsonD_le_one
#print axioms LingMath.Diversity.yuleK_eq_scaled_simpsonD_sub_inv
#print axioms LingMath.Diversity.shannonH_nonneg
#print axioms LingMath.Diversity.shannonH_le_log_card
#print axioms LingMath.Diversity.shannonH_uniform
#print axioms LingMath.Diversity.perplexity_and_evenness_bounds
#print axioms LingMath.Diversity.inv_simpson_le_perplexity
#print axioms LingMath.Diversity.maas_nonneg
#print axioms LingMath.Diversity.maas_le_inv_logb
#print axioms LingMath.Diversity.maas_base_change
#print axioms LingMath.Diversity.maas_rank_invariance
#print axioms LingMath.Diversity.maas_length_shrink_under_const_ttr

-- Dispersion (17 theorems/lemmas)
#print axioms LingMath.Dispersion.DP_nonneg
#print axioms LingMath.Dispersion.DP_eq_zero_iff
#print axioms LingMath.Dispersion.DP_eq_sum_pos_diff
#print axioms LingMath.Dispersion.DP_le_one_sub_min
#print axioms LingMath.Dispersion.DP_le_one
#print axioms LingMath.Dispersion.DP_attains_ceiling
#print axioms LingMath.Dispersion.DP_symm
#print axioms LingMath.Dispersion.DP_triangle
#print axioms LingMath.Dispersion.DP_sum_equiv
#print axioms LingMath.Dispersion.DP_merge_le
#print axioms LingMath.Dispersion.DP_norm_bounds
#print axioms LingMath.Dispersion.DP_norm_attains_ceiling
#print axioms LingMath.Dispersion.DP_norm_rank_reversal
#print axioms LingMath.Dispersion.juillandD_nonneg_of_nonneg
#print axioms LingMath.Dispersion.juillandD_le_one
#print axioms LingMath.Dispersion.juillandD_eq_one_iff_const
#print axioms LingMath.Dispersion.carrollD2_bounds

-- Keyness (17 theorems/lemmas)
#print axioms LingMath.Keyness.pmi_symm
#print axioms LingMath.Keyness.pmi_indep_eq_zero
#print axioms LingMath.Keyness.pmi_upper_bounds
#print axioms LingMath.Keyness.npmi_le_one
#print axioms LingMath.Keyness.npmi_ge_neg_one
#print axioms LingMath.Keyness.pmi_base_change
#print axioms LingMath.Keyness.pmi_window_span_shift
#print axioms LingMath.Keyness.dice_bounds
#print axioms LingMath.Keyness.dice_symm
#print axioms LingMath.Keyness.logDice_le_fourteen
#print axioms LingMath.Keyness.logDice_mono_fxy
#print axioms LingMath.Keyness.logDice_scale_invariant
#print axioms LingMath.Keyness.g2_nonneg
#print axioms LingMath.Keyness.g2_eq_zero_of_eq
#print axioms LingMath.Keyness.g2_linear_scaling
#print axioms LingMath.Keyness.logRatio_scale_invariant
#print axioms LingMath.Keyness.logRatio_antisymm

-- Agreement (19 theorems/lemmas)
#print axioms LingMath.Agreement.kappa_le_one
#print axioms LingMath.Agreement.kappa_eq_one_iff
#print axioms LingMath.Agreement.kappa_eq_zero_iff
#print axioms LingMath.Agreement.kappa_le_po
#print axioms LingMath.Agreement.kappa_ge_neg_one
#print axioms LingMath.Agreement.kappa_ge_neg_one_binary
#print axioms LingMath.Agreement.peSym_eq_one_sub
#print axioms LingMath.Agreement.kappa_sym_formula
#print axioms LingMath.Agreement.kappa_sym_maximized_at_half
#print axioms LingMath.Agreement.kappa_sym_anti_mono_from_half
#print axioms LingMath.Agreement.feinstein_cicchetti_negative_paradox
#print axioms LingMath.Agreement.peBias_eq
#print axioms LingMath.Agreement.byrt_bias_increases_kappa
#print axioms LingMath.Agreement.peScott_sub_peCohen
#print axioms LingMath.Agreement.scott_pi_le_cohen_kappa
#print axioms LingMath.Agreement.gwet_pe_le_half
#print axioms LingMath.Agreement.gwet_ac1_ge_two_po_sub_one
#print axioms LingMath.Agreement.gwet_ac1_ge_cohen_kappa_symmetric
#print axioms LingMath.Agreement.alpha_comparison

-- EvalMetrics (15 theorems/lemmas)
#print axioms LingMath.EvalMetrics.f1_eq_fBeta_one
#print axioms LingMath.EvalMetrics.fBeta_bounds
#print axioms LingMath.EvalMetrics.sqrt_mul_le_arith_mean
#print axioms LingMath.EvalMetrics.f1_le_sqrt_mul
#print axioms LingMath.EvalMetrics.f1_le_max
#print axioms LingMath.EvalMetrics.fBeta_mono_in_beta_of_lt
#print axioms LingMath.EvalMetrics.mcc_ge_neg_one_and_le_one
#print axioms LingMath.EvalMetrics.mcc_zero_of_prop_rows
#print axioms LingMath.EvalMetrics.mcc_label_flip_invariant
#print axioms LingMath.EvalMetrics.bleuBP_bounds
#print axioms LingMath.EvalMetrics.bleuBP_strictMono_c
#print axioms LingMath.EvalMetrics.bleu_bounds
#print axioms LingMath.EvalMetrics.bleu_collapse_of_zero_precision
#print axioms LingMath.EvalMetrics.standardised_le
#print axioms LingMath.EvalMetrics.pooled_reversal_iff

-- Laws (13 theorems/lemmas)
#print axioms LingMath.Laws.zipfMandelbrot_pos
#print axioms LingMath.Laws.zipfMandelbrot_strictAnti_rank
#print axioms LingMath.Laws.zipf_log_log_affine
#print axioms LingMath.Laws.zipf_scale_ratio_invariant
#print axioms LingMath.Laws.zipf_exponent_tail_decay
#print axioms LingMath.Laws.heapsV_pos
#print axioms LingMath.Laws.heapsV_strictMono
#print axioms LingMath.Laws.heaps_ttr_strictAnti
#print axioms LingMath.Laws.heaps_strict_subadditive
#print axioms LingMath.Laws.menzerath_pos
#print axioms LingMath.Laws.menzerath_log_linear
#print axioms LingMath.Laws.menzerath_strictAnti
#print axioms LingMath.Laws.shannon_zipf_coding_lower_bound

-- RosettaStone (14 theorems/lemmas)
#print axioms LingMath.RosettaStone.entropy_base_bridge
#print axioms LingMath.RosettaStone.maas_decimal_conversion
#print axioms LingMath.RosettaStone.maas_all_three_bridge
#print axioms LingMath.RosettaStone.yule_moment_convention_bridge
#print axioms LingMath.RosettaStone.dispersion_norm_compatibility
#print axioms LingMath.RosettaStone.agreement_rosetta_chain
#print axioms LingMath.RosettaStone.pmi_window_bridge
#print axioms LingMath.RosettaStone.window_lexdiv_doc_independence
#print axioms LingMath.RosettaStone.segmented_ttr_exact_multiple_conservation
#print axioms LingMath.RosettaStone.segmented_ttr_final_sensitivity
#print axioms LingMath.RosettaStone.hypergeometric_support_iff
#print axioms LingMath.RosettaStone.hdd_hypergeometric_support
#print axioms LingMath.RosettaStone.readability_linear_monotone_in_difficult
#print axioms LingMath.RosettaStone.ngram_match_length_guard
