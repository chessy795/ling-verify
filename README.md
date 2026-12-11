# LingMath: Machine-Checked Mathematical Foundations for Quantitative Linguistics in Lean 4

[![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://lean-lang.org/)
[![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-indigo.svg)](https://github.com/leanprover-community/mathlib4)
[![Theorems](https://img.shields.io/badge/LingMath%20Theorems-127%20Verified-brightgreen.svg)](THEOREM_INDEX.md)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](LingMath/AuditAxioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-lightgrey.svg)](LICENSE)

`LingMath` is an open-source Lean 4 mathematical-linguistics library formalizing the measurement theory, algebraic invariants, dispersion geometry, inter-annotator agreement paradoxes, evaluation metrics, and classical quantitative laws of corpus and computational linguistics. Every public declaration in `LingMath` compiles under Lean `v4.36.0` against Mathlib `v4.36.0` with **zero `sorry` obligations**, **zero custom axioms**, and kernel verification against only Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

Alongside the `127` public theorems and lemmas in `LingMath`, the repository preserves `33` legacy formal verification specifications under `CorpusLean` (`23` in `CorpusLean.LingVerify` and `10` in `CorpusLean.Basic`), giving **`160` machine-checked theorems** in total.

---

## Scope and Complementary Formalization Landscape

Formalization work in linguistics spans complementary subfields:

- **Formal syntax and semantics in Lean 4:** [`linglib-community/linglib`](https://github.com/linglib-community/linglib) (Hawkins et al., 2026) formalizes formal-grammar and formal-semantics foundations in Lean 4.
- **Formal semantics in Rocq (Coq):** *The Formal Atlas* (Chatzikyriakidis & Talman, 2026, `arXiv:2611.19509`) builds mechanized type-theoretic formal semantics in Rocq.
- **Quantitative and corpus measurement theory in Lean 4 (`LingMath`):** This library complements those formal-grammar and formal-semantics efforts by formalizing quantitative linguistic indices, statistical association measures, rater agreement coefficients, evaluation metrics, Zipf–Heaps–Menzerath scaling laws, and exact cross-package algebraic conventions (`quanteda.textstats`, `taaled`, `lexical-diversity`, `LexicalRichness`, `textstat`, and `corpus-toolkit`).

Open-source quantitative linguistics software—including the SALAT ecosystem (`taaled`, `lexical-diversity`, `corpus-toolkit`, SEANCE), `quanteda`/`quanteda.textstats`, `LexicalRichness`, and `textstat`—makes algorithmic inspection possible for the entire discipline. `LingMath` treats formal proof as constructive mathematical infrastructure for formula documentation, cross-ecosystem conversion factors, and differential invariant testing.

---

## Module Architecture (`127` Axiom-Audited Theorems)

Machine-readable inventories are maintained in [`formalization.yaml`](formalization.yaml), [`formalization.json`](formalization.json), and [`THEOREM_INDEX.md`](THEOREM_INDEX.md).

| Module | Theorems | Mathematical Pillar & Landmark Proved Results |
|---|---:|---|
| [`LingMath/Diversity.lean`](LingMath/Diversity.lean) | 32 | **Lexical Diversity, Frequency Moments & Richness:** Type–token bounds (`types_le_tokens`, `ttr_le_one`), Herdan's *C* and Guiraud's *R* (`herdanC_bounds`, `guiraudR_sq_eq`), Dugast–Maas reciprocity (`dugastU_eq_inv_maas`), Yule *K*–*I*–Simpson bridge (`yuleK_mul_yuleI`, `yuleK_eq_scaled_simpsonD_sub_inv`), Gibbs maximum entropy & Hill/perplexity inequality (`shannonH_le_log_card`, `inv_simpson_le_perplexity`), Maas rank invariance (`maas_base_change`, `maas_rank_invariance`, `maas_length_shrink_under_const_ttr`). |
| [`LingMath/Dispersion.lean`](LingMath/Dispersion.lean) | 17 | **Corpus Dispersion:** Gries's DP metric properties (`DP_eq_sum_pos_diff`, `DP_triangle`, `DP_merge_le`), sharp partition-specific ceiling (`DP_le_one_sub_min`, `DP_attains_ceiling`), raw vs. ceiling-normalized rank reversal (`DP_norm_bounds`, `DP_norm_rank_reversal`), Juilland's *D* (`juillandD_nonneg_of_nonneg`, `juillandD_eq_one_iff_const`), and Carroll's *D*₂ (`carrollD2_bounds`). |
| [`LingMath/Keyness.lean`](LingMath/Keyness.lean) | 17 | **Keyness & Association:** PMI symmetry, marginal/joint surprisal bounds, base conversion, and window-span shift (`pmi_upper_bounds`, `pmi_window_span_shift`), Bouma NPMI unit-interval bounds (`npmi_le_one`, `npmi_ge_neg_one`), Dice and Rychlý's logDice monotonicity/scale invariance (`logDice_le_fourteen`, `logDice_scale_invariant`), Dunning's *G*² nonnegativity and replication linearity (`g2_nonneg`, `g2_linear_scaling`), and Hardie's Log Ratio invariance (`logRatio_scale_invariant`, `logRatio_antisymm`). |
| [`LingMath/Agreement.lean`](LingMath/Agreement.lean) | 19 | **Inter-Annotator Agreement:** General finite-class Cohen's κ bounds (`kappa_le_one`, `kappa_ge_neg_one`, `kappa_ge_neg_one_binary`), Feinstein–Cicchetti symmetric prevalence extremality & negative-κ paradox (`kappa_sym_maximized_at_half`, `feinstein_cicchetti_negative_paradox`), Byrt–Bishop–Carlin bias inflation (`byrt_bias_increases_kappa`), Scott's π ≤ Cohen's κ (`scott_pi_le_cohen_kappa`), Gwet's AC1 bounds (`gwet_pe_le_half`, `gwet_ac1_ge_cohen_kappa_symmetric`), and finite-sample Krippendorff α–Scott π relation (`alpha_comparison`). |
| [`LingMath/EvalMetrics.lean`](LingMath/EvalMetrics.lean) | 15 | **Evaluation Metrics & Aggregation:** Harmonic–geometric–arithmetic F₁ hierarchy & chrF/Fβ monotonicity (`f1_le_sqrt_mul`, `fBeta_mono_in_beta_of_lt`), Matthews correlation coefficient polynomial-determinant bound `[-1, 1]` and label-flip invariance (`mcc_ge_neg_one_and_le_one`, `mcc_label_flip_invariant`), BLEU brevity penalty and zero-order collapse (`bleuBP_strictMono_c`, `bleu_collapse_of_zero_precision`), and Simpson's stratified domain-reversal characterization (`standardised_le`, `pooled_reversal_iff`, `twoDomainReversal`). |
| [`LingMath/Laws.lean`](LingMath/Laws.lean) | 13 | **Quantitative Linguistic Laws:** Zipf–Mandelbrot strict anti-monotonicity, log–log linearity, and tail sensitivity (`zipfMandelbrot_strictAnti_rank`, `zipf_log_log_affine`, `zipf_exponent_tail_decay`), Herdan–Heaps vocabulary growth, falling TTR, and strict subadditivity (`heapsV_strictMono`, `heaps_ttr_strictAnti`, `heaps_strict_subadditive`), Menzerath–Altmann monotonicity (`menzerath_log_linear`, `menzerath_strictAnti`), and Shannon–Kraft optimal coding bound (`shannon_zipf_coding_lower_bound`). |
| [`LingMath/RosettaStone.lean`](LingMath/RosettaStone.lean) | 14 | **Cross-Convention Rosetta Stone:** Entropy base conversion (`entropy_base_bridge`), three-way Maas log/sqrt reconciliation (`maas_decimal_conversion`, `maas_all_three_bridge`), Yule *M*₁ = *V* vs. *N* attenuation factor (`yule_moment_convention_bridge`), agreement π–κ–α chain (`agreement_rosetta_chain`), PMI window normalization (`pmi_window_bridge`), document-independence and segment-retention invariants (`window_lexdiv_doc_independence`, `segmented_ttr_exact_multiple_conservation`, `segmented_ttr_final_sensitivity`), HD-D hypergeometric support (`hdd_hypergeometric_support`), Dale–Chall monotonicity (`readability_linear_monotone_in_difficult`), and n-gram guard (`ngram_match_length_guard`). |
| **Total `LingMath`** | **127** | Verified across `formalization.json` (`127 / 127` clean via `#print axioms`) |
| `CorpusLean` (legacy baseline) | 33 | `CorpusLean/LingVerify.lean` (`23` theorems) + `CorpusLean/Basic.lean` (`10` theorems) |

---

## Reproducible Build and Axiom Verification

Install the pinned Lean `v4.36.0` toolchain and compile both library targets:

```bash
lake build
```

Verify that every public declaration in `LingMath` uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorryAx`:

```bash
lake env lean LingMath/AuditAxioms.lean
```

And for the legacy baseline target:

```bash
lake env lean Audit.lean
```

---

## Associated Preprint and Citation

The companion preprint (*Journal of Quantitative Linguistics* target, Preprint v2.0) pairs these `127` Lean 4.36 theorems with an empirical multi-register validation across `1,500` English documents (`pydoc`, `TED2020`, `AMI`) in Python (`LexicalRichness` 0.5.1, `taaled` 0.32, `lexical-diversity` 0.1.1, `textstat` 0.7.13, `corpus-toolkit` 0.32) and R (`quanteda.textstats` 0.97.2).

- **Latest Preprint (`v2.0`):** https://doi.org/10.5281/zenodo.25076575
- **Concept Zenodo Archive:** https://doi.org/10.5281/zenodo.25059087
- **Hugging Face Dataset:** https://huggingface.co/datasets/chessy795/lingmath-lean4
- **Author:** Peter Pang (ORCID `0009-0006-5503-0604`)
- **License:** MIT (see `LICENSE`)
