# LingMath Theorem Index

Machine-checked in Lean `v4.36.0` against Mathlib `v4.36.0`. Total **`127`** public theorems/lemmas in `LingMath` (plus legacy `CorpusLean` specifications), with **`127`/127** axiom-audited cleanly using strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and **`0` `sorry` obligations**.

## Pillar 1 — Lexical Diversity, Frequency Moments & Information-Theoretic Richness (`LingMath/Diversity.lean` — 32 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `types_le_tokens` | L31 | `propext, Classical.choice, Quot.sound` | In type–token analysis, every distinct type accounts for at least one token. |
| 2 | `ttr_pos` | L35 | `propext, Classical.choice, Quot.sound` | The type–token ratio of a nonempty text is strictly positive. |
| 3 | `ttr_le_one` | L40 | `propext, Classical.choice, Quot.sound` | The type–token ratio is at most one for every text. |
| 4 | `ttr_eq_one_iff_nodup` | L44 | `propext, Classical.choice, Quot.sound` | A nonempty text attains unit type–token ratio exactly when no token repeats. |
| 5 | `types_mono_append` | L51 | `propext, Classical.choice, Quot.sound` | Vocabulary growth under concatenation is bounded by the vocabulary of the added text. |
| 6 | `herdanC_bounds` | L70 | `propext, Classical.choice, Quot.sound` | Herdan's C lies in the unit interval for a vocabulary between one and the text length. |
| 7 | `herdanC_eq_one_iff` | L76 | `propext, Classical.choice, Quot.sound` | Herdan's C attains one precisely when the vocabulary exhausts the tokens. |
| 8 | `herdanC_strictMono_V` | L82 | `propext, Classical.choice, Quot.sound` | At fixed length greater than one, Herdan's C strictly increases with positive type count. |
| 9 | `guiraudR_le_sqrt` | L87 | `propext, Classical.choice, Quot.sound` | Guiraud's R ranges from zero to the square root of the token count. |
| 10 | `guiraudR_sq_eq` | L93 | `propext, Classical.choice, Quot.sound` | Squaring Guiraud's R gives the ordinary type–token ratio times the type count. |
| 11 | `log_le_dugastU` | L99 | `propext, Classical.choice, Quot.sound` | Dugast's Uber index is at least log length when at least one type repeats. |
| 12 | `dugastU_eq_inv_maas` | L106 | `propext, Classical.choice, Quot.sound` | In the natural-log convention, Dugast's U is the reciprocal of Maas's index. |
| 13 | `tokenTotal_le_moment2` | L132 | `propext, Classical.choice, Quot.sound` | In Yule's frequency table each observed count contributes at least itself to moment two. |
| 14 | `moment2_le_tokenTotal_sq` | L138 | `propext, Classical.choice, Quot.sound` | Simpson's same-type ordered pairs are bounded by the number of all ordered token pairs. |
| 15 | `sq_tokenTotal_le_card_mul_moment2` | L142 | `propext, Classical.choice, Quot.sound` | Cauchy–Schwarz bounds squared token mass by vocabulary size times Yule's second moment. |
| 16 | `yuleK_nonneg` | L147 | `propext, Classical.choice, Quot.sound` | Yule's K (1944) is nonnegative for every frequency table. |
| 17 | `yuleK_eq_zero_iff_all_hapax` | L152 | `propext, Classical.choice, Quot.sound` | Yule's K (1944) vanishes on an observed vocabulary exactly when every type is a hapax. |
| 18 | `yuleK_lt_const` | L169 | `propext, Classical.choice, Quot.sound` | Yule's K (1944) has the finite-length ceiling attained by a one-type vocabulary. |
| 19 | `yuleK_mul_yuleI` | L179 | `propext, Classical.choice, Quot.sound` | Yule's K and I (1944) multiply to ten thousand when repeated tokens give positive excess. |
| 20 | `simpsonD_ge_inv_types` | L185 | `propext, Classical.choice, Quot.sound` | Simpson's concentration is at least reciprocal vocabulary size for positive token mass. |
| 21 | `simpsonD_le_one` | L195 | `propext, Classical.choice, Quot.sound` | Simpson's with-replacement concentration is at most one. |
| 22 | `yuleK_eq_scaled_simpsonD_sub_inv` | L199 | `propext, Classical.choice, Quot.sound` | Yule's K (1944) is scaled Simpson concentration with the self-pair contribution removed. |
| 23 | `shannonH_nonneg` | L220 | `propext, Classical.choice, Quot.sound` | Shannon entropy (1948) is nonnegative for a positive type distribution of unit mass. |
| 24 | `shannonH_le_log_card` | L228 | `propext, Classical.choice, Quot.sound` | The Gibbs bound caps Shannon entropy (1948) by log vocabulary size. |
| 25 | `shannonH_uniform` | L239 | `propext, Classical.choice, Quot.sound` | A uniform vocabulary attains Shannon's maximum entropy of log type count. |
| 26 | `perplexity_and_evenness_bounds` | L251 | `propext, Classical.choice, Quot.sound` | Shannon perplexity lies between one and vocabulary size, and Pielou evenness in [0,1]. At a singleton the totalized quotient defining evenness takes the value zero. |
| 27 | `inv_simpson_le_perplexity` | L263 | `propext, Classical.choice, Quot.sound` | Hill's order-two effective vocabulary (inverse Simpson) is at most Shannon perplexity. |
| 28 | `maas_nonneg` | L279 | `propext, Classical.choice, Quot.sound` | Maas's index is nonnegative whenever a positive vocabulary fits in its text. |
| 29 | `maas_le_inv_logb` | L284 | `propext, Classical.choice, Quot.sound` | At fixed length, the single-type vocabulary supplies the upper bound for Maas's index. |
| 30 | `maas_base_change` | L291 | `propext, Classical.choice, Quot.sound` | Changing Maas's base multiplies every index by the same logarithmic conversion factor. |
| 31 | `maas_rank_invariance` | L298 | `propext, Classical.choice, Quot.sound` | Maas rankings agree across log bases and are preserved by the square-root convention when the first score is nonnegative. |
| 32 | `maas_length_shrink_under_const_ttr` | L310 | `propext, Classical.choice, Quot.sound` | At a fixed type–token ratio strictly between zero and one, Maas's index strictly decreases as text length increases above one. |

## Pillar 2a — Corpus Dispersion Bounds, Contraction & Rank Compatibility (`LingMath/Dispersion.lean` — 17 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `DP_nonneg` | L27 | `propext, Classical.choice, Quot.sound` | Gries (2008): deviation of proportions is nonnegative on every finite partition. |
| 2 | `DP_eq_zero_iff` | L32 | `propext, Classical.choice, Quot.sound` | Gries (2008): DP vanishes exactly when every part receives its expected word share. |
| 3 | `DP_eq_sum_pos_diff` | L37 | `propext, Classical.choice, Quot.sound` | Gries (2008): with equal total mass, DP equals the sum of positive excess shares. |
| 4 | `DP_le_one_sub_min` | L49 | `propext, Classical.choice, Quot.sound` | Gries (2020): a lower bound on part sizes gives the partition-specific DP ceiling. |
| 5 | `DP_le_one` | L62 | `propext, Classical.choice, Quot.sound` | Gries (2008): the deviation between probability shares is at most one. |
| 6 | `DP_attains_ceiling` | L68 | `propext, Classical.choice, Quot.sound` | Gries (2020): concentration in a part of share m gives DP exactly 1 − m. Choosing a smallest part thus attains the partition ceiling. |
| 7 | `DP_symm` | L79 | `propext, Classical.choice, Quot.sound` | Gries (2008): exchanging expected and observed shares preserves DP. |
| 8 | `DP_triangle` | L83 | `propext, Classical.choice, Quot.sound` | Gries (2008): DP between two profiles is bounded by their distances through a third. |
| 9 | `DP_sum_equiv` | L91 | `propext, Classical.choice, Quot.sound` | Gries (2008): bijectively relabeling corpus parts and both profiles preserves DP. |
| 10 | `DP_merge_le` | L96 | `propext, Classical.choice, Quot.sound` | Gries (2008): pooling distinct parts a and b under label a can only decrease DP. |
| 11 | `DP_norm_bounds` | L116 | `propext, Classical.choice, Quot.sound` | Gries (2020): dividing DP by the partition ceiling gives a score in the unit interval. |
| 12 | `DP_norm_attains_ceiling` | L123 | `propext, Classical.choice, Quot.sound` | Gries (2020): concentration in a smallest part gives normalized DP exactly one. |
| 13 | `DP_norm_rank_reversal` | L130 | `propext, Classical.choice, Quot.sound` | Gries (2020): a balanced two-part corpus and a 10:90 corpus give opposite rankings under raw and ceiling-normalized DP. |
| 14 | `juillandD_nonneg_of_nonneg` | L148 | `propext, Classical.choice, Quot.sound` | Juilland's D is nonnegative for nonnegative frequencies with positive mean. |
| 15 | `juillandD_le_one` | L167 | `propext, Classical.choice, Quot.sound` | Juilland's D is at most one because its normalized dispersion term is nonnegative. |
| 16 | `juillandD_eq_one_iff_const` | L171 | `propext, Classical.choice, Quot.sound` | Juilland's D attains one exactly when every part frequency equals the positive mean. |
| 17 | `carrollD2_bounds` | L185 | `propext, Classical.choice, Quot.sound` | Carroll's D₂ (Shannon 1948) lies between zero and one, including for empty word shares. |

## Pillar 2b — Keyness, Collocation Scaling & Association Bounds (`LingMath/Keyness.lean` — 17 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `pmi_symm` | L30 | `propext, Classical.choice, Quot.sound` | Church and Hanks (1990): exchanging the two words preserves PMI. |
| 2 | `pmi_indep_eq_zero` | L34 | `propext, Classical.choice, Quot.sound` | Church and Hanks (1990): independent words have zero PMI. |
| 3 | `pmi_upper_bounds` | L39 | `propext, Classical.choice, Quot.sound` | The smaller marginal surprisal and the joint surprisal both bound the PMI of Church and Hanks (1990), as used in Bouma's normalization (2009). |
| 4 | `npmi_le_one` | L49 | `propext, Classical.choice, Quot.sound` | Bouma (2009): joint self-information normalizes PMI to at most one. |
| 5 | `npmi_ge_neg_one` | L55 | `propext, Classical.choice, Quot.sound` | Bouma (2009): a marginal product at most one gives the lower endpoint bound for NPMI. |
| 6 | `pmi_base_change` | L62 | `propext, Classical.choice, Quot.sound` | Church and Hanks (1990): changing PMI units multiplies by the old base's log in new units. |
| 7 | `pmi_window_span_shift` | L67 | `propext, Classical.choice, Quot.sound` | Church and Hanks (1990): counting S opportunities per token subtracts log S from PMI. |
| 8 | `dice_bounds` | L82 | `propext, Classical.choice, Quot.sound` | Dice association lies in the unit interval for admissible co-occurrence counts. |
| 9 | `dice_symm` | L87 | `propext, Classical.choice, Quot.sound` | Dice association treats both members of a collocation symmetrically. |
| 10 | `logDice_le_fourteen` | L91 | `propext, Classical.choice, Quot.sound` | Rychlý (2008): fourteen bounds logDice for admissible counts. |
| 11 | `logDice_mono_fxy` | L98 | `propext, Classical.choice, Quot.sound` | Rychlý (2008): increasing a positive joint count at fixed marginals increases logDice weakly. |
| 12 | `logDice_scale_invariant` | L108 | `propext, Classical.choice, Quot.sound` | Rychlý (2008): common positive rescaling of all frequencies preserves logDice. |
| 13 | `g2_nonneg` | L123 | `propext, Classical.choice, Quot.sound` | Dunning (1993): positive observed and expected counts of equal total give nonnegative G². |
| 14 | `g2_eq_zero_of_eq` | L138 | `propext, Classical.choice, Quot.sound` | Dunning (1993): cellwise agreement of observed and expected counts gives zero deviance. |
| 15 | `g2_linear_scaling` | L143 | `propext, Classical.choice, Quot.sound` | Dunning (1993): positive corpus replication scales G² by the replication factor. |
| 16 | `logRatio_scale_invariant` | L152 | `propext, Classical.choice, Quot.sound` | Hardie (2014): independently replicating either corpus preserves Log Ratio. |
| 17 | `logRatio_antisymm` | L157 | `propext, Classical.choice, Quot.sound` | Hardie (2014): exchanging target and reference negates Log Ratio. |

## Pillar 3a — Inter-Annotator Agreement, Prevalence & Bias Paradoxes (`LingMath/Agreement.lean` — 19 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `kappa_le_one` | L22 | `propext, Classical.choice, Quot.sound` | Cohen (1960): corrected agreement is at most one. |
| 2 | `kappa_eq_one_iff` | L27 | `propext, Classical.choice, Quot.sound` | Cohen (1960): κ attains one exactly at perfect observed agreement. |
| 3 | `kappa_eq_zero_iff` | L32 | `propext, Classical.choice, Quot.sound` | Cohen (1960): zero κ characterizes agreement at the chance baseline. |
| 4 | `kappa_le_po` | L36 | `propext, Classical.choice, Quot.sound` | Cohen (1960): subtracting nonnegative chance agreement can only lower raw agreement. |
| 5 | `kappa_ge_neg_one` | L57 | `propext, Classical.choice, Quot.sound` | Cohen (1960): the binary lower bound of −1 extends to every finite annotation table. Use `ι := Fin 2` for a two-class confusion matrix. |
| 6 | `kappa_ge_neg_one_binary` | L88 | `propext, Classical.choice, Quot.sound` | Cohen (1960): for a binary table in row-major order, κ is at least −1. The exact gap above the bound, scaled by chance disagreement, splits into three nonnegative terms. |
| 7 | `peSym_eq_one_sub` | L109 | `propext, Classical.choice, Quot.sound` | Feinstein and Cicchetti (1990): symmetric chance disagreement is twice Bernoulli variance. |
| 8 | `kappa_sym_formula` | L112 | `propext, Classical.choice, Quot.sound` | Feinstein and Cicchetti (1990): symmetric κ measures disagreement relative to prevalence. |
| 9 | `kappa_sym_maximized_at_half` | L119 | `propext, Classical.choice, Quot.sound` | Feinstein and Cicchetti (1990): balanced prevalence maximizes κ at fixed agreement. |
| 10 | `kappa_sym_anti_mono_from_half` | L127 | `propext, Classical.choice, Quot.sound` | Feinstein and Cicchetti (1990): κ falls strictly with distance from balanced prevalence. |
| 11 | `feinstein_cicchetti_negative_paradox` | L137 | `propext, Classical.choice, Quot.sound` | Feinstein and Cicchetti (1990): even high observed agreement gives negative κ whenever observed disagreement exceeds symmetric chance disagreement. |
| 12 | `peBias_eq` | L146 | `propext, Classical.choice, Quot.sound` | Byrt, Bishop and Carlin (1993): bias lowers expected agreement quadratically. |
| 13 | `byrt_bias_increases_kappa` | L151 | `propext, Classical.choice, Quot.sound` | Byrt, Bishop and Carlin (1993): greater absolute bias raises κ at fixed imperfect agreement. |
| 14 | `peScott_sub_peCohen` | L165 | `propext, Classical.choice, Quot.sound` | Scott (1955) and Cohen (1960): pooling increases the baseline by a squared marginal gap. |
| 15 | `scott_pi_le_cohen_kappa` | L176 | `propext, Classical.choice, Quot.sound` | Scott (1955) and Cohen (1960): π is bounded by κ, with equality precisely at perfect agreement or matching marginal distributions. |
| 16 | `gwet_pe_le_half` | L201 | `propext, Classical.choice, Quot.sound` | Gwet (2008): binary AC1 chance agreement is bounded by one half. |
| 17 | `gwet_ac1_ge_two_po_sub_one` | L206 | `propext, Classical.choice, Quot.sound` | Gwet (2008): binary AC1 is at least twice observed agreement minus one. |
| 18 | `gwet_ac1_ge_cohen_kappa_symmetric` | L213 | `propext, Classical.choice, Quot.sound` | Gwet (2008) and Cohen (1960): binary AC1 dominates symmetric-marginal κ. |
| 19 | `alpha_comparison` | L241 | `propext, Classical.choice, Quot.sound` | Hayes and Krippendorff (2007): sampling two distinct ratings gives the exact finite-sample correction to Scott's π and determines when the correction is strict. |

## Pillar 3b — Classification, MT Evaluation & Stratified Aggregation (`LingMath/EvalMetrics.lean` — 15 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `f1_eq_fBeta_one` | L31 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979): unit recall weight recovers the harmonic-mean F1 score. |
| 2 | `fBeta_bounds` | L35 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979): Fβ stays in the unit interval for all precision/recall pairs in the unit square, including the zero-denominator convention. |
| 3 | `sqrt_mul_le_arith_mean` | L45 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979): the precision/recall geometric mean is at most the arithmetic mean. |
| 4 | `f1_le_sqrt_mul` | L51 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979): harmonic-mean F1 never exceeds the precision/recall geometric mean. |
| 5 | `f1_le_max` | L59 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979): F1 is bounded above by the better of precision and recall. |
| 6 | `fBeta_mono_in_beta_of_lt` | L67 | `propext, Classical.choice, Quot.sound` | Van Rijsbergen (1979) and Popović (2015): a greater β strictly increases Fβ, including chrF on character n-gram inputs, when positive precision is below recall. |
| 7 | `mcc_ge_neg_one_and_le_one` | L82 | `propext, Classical.choice, Quot.sound` | Matthews (1975): for nonnegative cell counts, MCC lies between −1 and 1, including degenerate tables. The determinant bound follows by factoring the polynomial difference. |
| 8 | `mcc_zero_of_prop_rows` | L97 | `propext, Classical.choice, Quot.sound` | Matthews (1975): proportional confusion rows give zero correlation. |
| 9 | `mcc_label_flip_invariant` | L101 | `propext, Classical.choice, Quot.sound` | Matthews (1975): exchanging positive and negative labels for both raters preserves MCC. |
| 10 | `bleuBP_bounds` | L112 | `propext, Classical.choice, Quot.sound` | Papineni et al. (2002): the BLEU brevity penalty is positive and at most one. |
| 11 | `bleuBP_strictMono_c` | L121 | `propext, Classical.choice, Quot.sound` | Papineni et al. (2002): lengthening a short candidate strictly improves its brevity penalty up to and including reference length. |
| 12 | `bleu_bounds` | L137 | `propext, Classical.choice, Quot.sound` | Papineni et al. (2002): unit-interval penalties and precisions give unit-interval BLEU. |
| 13 | `bleu_collapse_of_zero_precision` | L146 | `propext, Classical.choice, Quot.sound` | Papineni et al. (2002): missing matches at any one order force unsmoothed BLEU to zero. |
| 14 | `standardised_le` | L156 | `propext, Classical.choice, Quot.sound` | Simpson (1951): common nonnegative domain weights preserve a splitwise ranking. |
| 15 | `pooled_reversal_iff` | L162 | `propext, Classical.choice, Quot.sound` | Simpson (1951): the pooled ranking reverses exactly when the change of weights applied to B's scores exceeds A's within-domain advantage measured with A's weights. |

## Pillar 4 — Quantitative Linguistic Laws & Zipf-Shannon Coding Bounds (`LingMath/Laws.lean` — 13 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `zipfMandelbrot_pos` | L21 | `propext, Classical.choice, Quot.sound` | Zipf (1949) and Mandelbrot (1953): every positive shifted rank has positive frequency. |
| 2 | `zipfMandelbrot_strictAnti_rank` | L26 | `propext, Classical.choice, Quot.sound` | Mandelbrot (1953): a positive exponent makes frequency strictly decrease with rank. |
| 3 | `zipf_log_log_affine` | L34 | `propext, Classical.choice, Quot.sound` | Zipf (1949): log frequency is affine in log rank with slope `-s`. |
| 4 | `zipf_scale_ratio_invariant` | L40 | `propext, Classical.choice, Quot.sound` | Zipf (1949): scaling a rank multiplies frequency by a factor independent of rank and scale coefficient. |
| 5 | `zipf_exponent_tail_decay` | L46 | `propext, Classical.choice, Quot.sound` | Zipf (1949): increasing the exponent lowers every tail frequency relative to rank one. |
| 6 | `heapsV_pos` | L61 | `propext, Classical.choice, Quot.sound` | Heaps (1978): a positive corpus size and coefficient predict a positive vocabulary. |
| 7 | `heapsV_strictMono` | L65 | `propext, Classical.choice, Quot.sound` | Herdan (1960) and Heaps (1978): a positive exponent gives strict vocabulary growth. |
| 8 | `heaps_ttr_strictAnti` | L70 | `propext, Classical.choice, Quot.sound` | Heaps (1978): every exponent below one makes the predicted type-token ratio fall with size. |
| 9 | `heaps_strict_subadditive` | L78 | `propext, Classical.choice, Quot.sound` | Heaps (1978): the vocabulary predicted at combined size is strictly below the sum of the two separate predictions for an exponent below one. |
| 10 | `menzerath_pos` | L94 | `propext, Classical.choice, Quot.sound` | Altmann (1980): positive construct size and scale give positive mean constituent size. |
| 11 | `menzerath_log_linear` | L98 | `propext, Classical.choice, Quot.sound` | Altmann (1980): log mean constituent size is affine in log size and size. |
| 12 | `menzerath_strictAnti` | L107 | `propext, Classical.choice, Quot.sound` | Menzerath (1954) and Altmann (1980): strict decay in either factor suffices for a strict decrease in mean constituent size when both factors are nonincreasing. |
| 13 | `shannon_zipf_coding_lower_bound` | L120 | `propext, Classical.choice, Quot.sound` | Shannon (1948): under Kraft's inequality, expected code length in bits is at least the base-two entropy of the vocabulary distribution. |

## Rosetta Stone — Cross-Convention Bridges & Measurement Invariants (`LingMath/RosettaStone.lean` — 14 theorems)

| # | Theorem | Line | Axioms | Statement Summary |
|---|---|---|---|---|
| 1 | `entropy_base_bridge` | L23 | `propext, Classical.choice, Quot.sound` | Shannon (1948): entropy converts in either direction by the log of the source base in the destination base. |
| 2 | `maas_decimal_conversion` | L44 | `propext, Classical.choice, Quot.sound` | Maas (1972): the decimal squared parameter is the natural-log parameter times `log 10`. |
| 3 | `maas_all_three_bridge` | L52 | `propext, Classical.choice, Quot.sound` | Maas (1972): the natural-log, decimal and rooted decimal conventions induce the same strict order, and squaring the rooted score recovers the scaled natural-log score. |
| 4 | `yule_moment_convention_bridge` | L70 | `propext, Classical.choice, Quot.sound` | Yule (1944): substituting type count for the first moment in characteristic I gives an exact attenuation factor relative to moment-based I, equivalently to the reciprocal of K. |
| 5 | `dispersion_norm_compatibility` | L90 | `propext, Classical.choice, Quot.sound` | Gries (2008): equal minimum part shares below one preserve the strict ordering of DP. |
| 6 | `agreement_rosetta_chain` | L98 | `propext, Classical.choice, Quot.sound` | Scott (1955), Cohen (1960), and Krippendorff (2011): for two coders rating the same items, pooled marginals give π, separate marginals give κ, and sampling without replacement from the pooled ratings gives α. The two conversion increments over π are nonnegative. |
| 7 | `pmi_window_bridge` | L129 | `propext, Classical.choice, Quot.sound` | Church and Hanks (1990): dividing the joint-to-independent frequency ratio by the window span subtracts exactly the logarithm of that span from PMI. |
| 8 | `window_lexdiv_doc_independence` | L137 | `propext, Quot.sound` | Document-local windowed lexical diversity: a metric of an indexed document retains its value when any list of sibling documents is appended. |
| 9 | `segmented_ttr_exact_multiple_conservation` | L156 | `propext, Classical.choice, Quot.sound` | Segmented TTR: appending a full segment to exactly `k` full segments includes its TTR in the sum and gives each of the resulting segments weight `1 / (k + 1)`. |
| 10 | `segmented_ttr_final_sensitivity` | L175 | `propext, Classical.choice, Quot.sound` | Segmented TTR: changing the last complete segment changes the corpus score by its TTR difference divided by the positive segment count, giving strict sensitivity to that segment. |
| 11 | `hypergeometric_support_iff` | L189 | `propext, Classical.choice, Quot.sound` | HD-D sampling support: the number of equally likely samples is positive exactly when the requested draw fits inside the corpus. |
| 12 | `hdd_hypergeometric_support` | L194 | `propext, Classical.choice, Quot.sound` | HD-D lexical diversity: a present type has positive inclusion probability in every supported nonempty draw without replacement. |
| 13 | `readability_linear_monotone_in_difficult` | L208 | `propext, Classical.choice, Quot.sound` | Dale–Chall readability: at fixed average sentence length and token count, increasing the difficult-word count strictly increases the score by the indicated exact increment. |
| 14 | `ngram_match_length_guard` | L218 | `propext, Classical.choice, Quot.sound` | N-gram matching: if the slice width is below the target length, no document offset (including the end offset) contributes a match. |

## Legacy Proof Artifacts (`CorpusLean/`)

- `CorpusLean/Basic.lean`: 10 theorems (`types_le_tokens`, `DP_le_one_sub_min`, Maas/Yule/MTLD/MSTTR/`corpus-toolkit`/`textstat` branch theorems).
- `CorpusLean/LingVerify.lean`: 23 theorems (`types_le_tokens`, `DP_le_one_sub_min`, Maas/Yule/MTLD/MSTTR/`corpus-toolkit`/`textstat` branch theorems).
