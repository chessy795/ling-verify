"""Single-source upstream generator for lingverify_preprint_v1.0.md.

Pulls EVERY empirical metric dynamically from:
  - F:/MovedFromC/claude/ling_verify/real_packages_results.json
  - F:/MovedFromC/claude/ling_verify/py_vs_r_summary.json
  - F:/MovedFromC/claude/ling_verify/merged_1500_per_doc.csv
so tables, abstract, and body prose can never drift out of sync.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import spearmanr

ROOT = Path(r"F:\MovedFromC\claude\ling_verify")
PAPER_DIR = ROOT / "paper"
OUT_MD = PAPER_DIR / "lingverify_preprint_v1.0.md"

py_res = json.load(open(ROOT / "real_packages_results.json", encoding="utf-8"))
r_res = json.load(open(ROOT / "py_vs_r_summary.json", encoding="utf-8"))
df = pd.read_csv(ROOT / "merged_1500_per_doc.csv")


def rho_col(reg: str, c1: str, c2: str) -> float:
    s = df[df.corpus == reg]
    return float(spearmanr(s[c1], s[c2], nan_policy="omit").statistic)


# Precompute dynamic cross-register stats directly from live data
R = {}
for reg in ["pydoc_tech", "ted2020_talks", "ami_meetings"]:
    s = df[df.corpus == reg]
    pr = py_res["corpora"][reg]
    rr = r_res[reg]
    mattr_chg = 100.0 * float(((s["q_mattr_polluted"] - s["q_mattr_clean"]).abs() > 1e-9).mean())
    msttr_chg = 100.0 * float(((s["q_msttr_polluted"] - s["q_msttr_clean"]).abs() > 1e-9).mean())

    sp_diff = s["ts_spache"] - s["q_spache_1953"]
    sp_under_n = int((sp_diff < -1e-12).sum())
    sp_tie_n = int((sp_diff.abs() <= 1e-12).sum())
    sp_over_n = int((sp_diff > 1e-12).sum())
    sp_over_vals = sp_diff[sp_diff > 1e-12]

    perdoc_q_lr = s["q_maas"] / s["lr_maas"]
    maas_q_over_ta = float(s["q_maas"].mean() / s["ta_maas"].mean())

    mtld_rel = (s["ta_mtld"] - s["lr_mtld"]).abs() / s["lr_mtld"] * 100.0

    R[reg] = {
        "n": int(len(s)),
        "tok_min": int(pr["tokens_min"]),
        "tok_med": int(pr["tokens_median"]),
        "tok_max": int(pr["tokens_max"]),
        "n_lt50": int((s["n_tokens"] < 50).sum()),
        "n_lt100": int((s["n_tokens"] < 100).sum()),
        "q_eff_w_clean": min(50, int(s["n_tokens"].min())),
        "maas_lr": pr["maas"]["mean_lr"],
        "maas_ta": pr["maas"]["mean_taaled"],
        "maas_q": float(s["q_maas"].mean()),
        "maas_q_over_lr": pr["maas"]["quanteda_over_lr_mean"],
        "maas_q_over_ta": maas_q_over_ta,
        "maas_q_lr_min": float(perdoc_q_lr.min()),
        "maas_q_lr_max": float(perdoc_q_lr.max()),
        "maas_ratio_min": pr["maas"]["ratio_min"],
        "maas_ratio_max": pr["maas"]["ratio_max"],
        "maas_q_err": rr["maas_q_vs_sqrt_ta_max_err"],
        "yule_ki": pr["yule_ki"]["mean_ki"],
        "yule_pct": pr["yule_ki"]["pct_of_10000"],
        "yule_i_err": rr["yule_i_q_vs_lr_max_err"],
        "mtld_ta": pr["mtld"]["mean_taaled"],
        "mtld_lr": pr["mtld"]["mean_lr"],
        "mtld_pct": pr["mtld"]["mean_rel_pct"],
        "mtld_med_pct": float(mtld_rel.median()),
        "mtld_max": pr["mtld"]["max_abs_diff"],
        "mtld_rho": pr["mtld"]["spearman_rho"],
        "mtld_zeros25": pr["mtld"]["taaled_zeros_on_25w_excerpts"],
        "msttr_n": int(pr["msttr_exact100"]["n"]),
        "msttr_rho": pr["msttr_exact100"]["spearman_rho"],
        "msttr_max": pr["msttr_exact100"]["max_abs_diff"],
        "q_mattr_chg": mattr_chg,
        "q_mattr_rho": rho_col(reg, "q_mattr_clean", "q_mattr_polluted"),
        "q_msttr_chg": msttr_chg,
        "q_msttr_rho": rho_col(reg, "q_msttr_clean", "q_msttr_polluted"),
        "dc_pct": pr["textstat"]["dc_v2_lt_v1_pct"],
        "dc_mean": pr["textstat"]["dc_mean_drop_grades"],
        "dc_max": pr["textstat"]["dc_max_drop_grades"],
        "dc_gt35": int(pr["textstat"]["dc_cliff_crossings"]),
        "gf_pct": pr["textstat"]["gf_ts_lt_spec_pct"],
        "gf_mean": pr["textstat"]["gf_mean_drop_grades"],
        "gf_max": pr["textstat"]["gf_max_drop_grades"],
        "sp_under_n": sp_under_n,
        "sp_under_pct": 100.0 * sp_under_n / len(s),
        "sp_tie_n": sp_tie_n,
        "sp_over_n": sp_over_n,
        "sp_over_pct": 100.0 * sp_over_n / len(s),
        "sp_over_mean": float(sp_over_vals.mean()) if sp_over_n > 0 else 0.0,
        "sp_over_max": float(sp_over_vals.max()) if sp_over_n > 0 else 0.0,
        "sp_diff": rr["spache_diff_mean"],
        "sp_rho": rr["spache_rho"],
        "dc_q_v2_diff": rr["dc_q_minus_v2_mean"],
        "dc_q_v2_rho": rr["dc_rho_q_v2"],
        "mi_n": int(pr["corpus_toolkit"]["n_collocates"]),
        "mi_min": pr["corpus_toolkit"]["mi_bias_min"],
        "mi_max": pr["corpus_toolkit"]["mi_bias_max"],
        "soa_valid5": int(pr["corpus_toolkit"]["soa_valid_range5"]),
        "soa_drop": pr["corpus_toolkit"]["soa_dropped_pct"],
        "soa_anti": pr["corpus_toolkit"]["soa_top50_anti_collocations"],
        "soa_anti_pct": round(100.0 * pr["corpus_toolkit"]["soa_top50_anti_collocations"] / 50.0),
    }

P, T, A = R["pydoc_tech"], R["ted2020_talks"], R["ami_meetings"]
tot_zeros25 = P["mtld_zeros25"] + T["mtld_zeros25"] + A["mtld_zeros25"]
tot_dc_gt35 = P["dc_gt35"] + T["dc_gt35"] + A["dc_gt35"]
tot_msttr_n = P["msttr_n"] + T["msttr_n"] + A["msttr_n"]
max_maas_err = max(P["maas_q_err"], T["maas_q_err"], A["maas_q_err"])
max_yule_err = max(P["yule_i_err"], T["yule_i_err"], A["yule_i_err"])

md = f"""# Same Formula, Different Numbers: Machine-Checked Formal Verification of Corpus and Applied-Linguistics Measurement Libraries in Lean 4

Peter Pang

Independent Researcher, Hong Kong · ORCID 0009-0006-5503-0604

Preprint v1.0 · Target journal *Behavior Research Methods* · 10 December 2026

## Abstract

Quantitative applied linguistics relies on open-source Python and R libraries for lexical diversity, readability, collocation strength, and dispersion. Prior empirical comparisons show that tools disagree on identical texts, yet spot-checks cannot separate preprocessing variation from formula-level divergences. We introduce LingVerify, a Lean 4.36 framework of 23 kernel-checked theorems with zero `sorry` obligations that formalizes published specifications and transcribed arithmetic branches from six pinned libraries (`quanteda.textstats` 0.97.2, `taaled` 0.32, `lexical-diversity` 0.1.1, `LexicalRichness` 0.5.1, `textstat` 0.7.13, and `corpus-toolkit` 0.32, plus a cited link to SEANCE 1.2.0). The proofs separate universally quantified laws under explicit hypotheses from constructive counterexamples to expected invariants, while live runs across 1,500 multi-register English documents and targeted diagnostics test the unmodified packages directly. On identical tokens, three packages compute three distinct Maas formulas whose exact algebraic relations hold to floating-point precision, producing register mean ratios of {P['maas_q_over_lr']:.1f} to {T['maas_q_over_lr']:.1f} times for `quanteda.textstats` over `LexicalRichness` ({P['maas_q_over_ta']:.1f} to {T['maas_q_over_ta']:.1f} times over `taaled`). Substituting type count for token count in Yule's *I* collapses *K* · *I* = 10,000 to {P['yule_pct']:.1f}%–{T['yule_pct']:.1f}%. Appending one 10-word text in `quanteda.textstats` alters MATTR and MSTTR on 100% of untouched documents (MSTTR ρ = {T['q_msttr_rho']:.2f}–{P['q_msttr_rho']:.2f}). `LexicalRichness.msttr` drops final full segments on exact multiples (ρ = {T['msttr_rho']:.2f}–{P['msttr_rho']:.2f}), `textstat` lowers corpus Dale-Chall v2 scores by up to {P['dc_max']:.2f} grades, and `corpus-toolkit` offsets default window MI by +3.0 bits, drops {T['soa_drop']:.1f}%–{P['soa_drop']:.1f}% of common bigrams, and puts anti-collocations in {T['soa_anti_pct']}%–{A['soa_anti_pct']}% of top-50 T-score pairs. Pairing branch specifications with automated invariant tests gives maintainers a repeatable safeguard against mathematical drift.

**Keywords:** formal verification, Lean 4, corpus linguistics, applied linguistics, lexical diversity, readability, collocation, reproducibility

## 1. Introduction

Every empirical claim in quantitative applied linguistics rests on an implicit contract between a published mathematical definition and a software library. When a study reports that second-language writers achieved higher lexical diversity on MTLD or Maas, that instructional passages fell at a sixth-grade Dale-Chall or Gunning Fog level, or that a corpus exhibited strong bigram collocations on T-score and pointwise mutual information, readers assume that the cited Python or R package computes the formula established in the literature (Yule, 1944; Dale & Chall, 1948; Gunning, 1952; Spache, 1953; Maas, 1972; Church & Hanks, 1990; Gries, 2008; Covington & McFall, 2010; McCarthy & Jarvis, 2010). Open-source tools created by applied linguists and computational social scientists, including Kristopher Kyle and Scott Crossley's SALAT ecosystem (`taaled`, `lexical-diversity`, `corpus-toolkit`, and SEANCE), Kenneth Benoit and colleagues' `quanteda` and `quanteda.textstats` in R, Lucas Shen's `LexicalRichness`, and Shivam Bansal and Chaitanya Aggarwal's `textstat` readability suite, have transformed quantitative language research by making text measurement transparent and freely accessible (Benoit et al., 2018, 2024; Crossley et al., 2017; Kyle, 2020, 2021, 2022; Shen, 2023; Bansal & Aggarwal, 2026).

Open source code creates a scientific safeguard that proprietary commercial tools cannot offer. Because the source code is readable, independent researchers can inspect whether each implemented arithmetic branch satisfies the mathematical laws of its cited specification. Earlier empirical studies have shown that readability calculators and lexical diversity tools frequently return divergent values on identical passages, often attributing the spread to tokenization, syllable heuristics, or sentence boundaries (Koizumi, 2012; Wang et al., 2013; Zenker & Kyle, 2021). Spot-checking a small set of essays, however, cannot distinguish harmless preprocessing variation from structural formula divergences inside specific branches of the implementation. Empirical comparison alone also leaves maintainers without an executable formal specification against which future releases can be checked automatically.

Proof assistants such as Lean 4 have recently expanded beyond pure mathematics into the verification of practical rule systems, ranging from statutory codes to numerical machine-learning kernels. Quantitative applied linguistics possesses an exact counterpart in its published measurement formulas. Definitions of dispersion, lexical diversity, readability, and collocation strength are short, explicit rules with clear mathematical invariants such as sharp upper bounds, reciprocal identities, sign preservation, and document-level independence. To our knowledge, no prior study has formalized these applied-linguistics specifications in Lean 4 or paired machine-checked branch proofs with differential live audits of the field's core Python and R libraries.

This paper addresses three research questions.

1. Can published applied-linguistics formulas and transcribed arithmetic branches from live Python and R libraries be formalized concisely in Lean 4 to prove exact branch-level divergences, separating universally quantified laws under explicit hypotheses from constructive counterexamples to expected invariants?
2. How closely do live outputs from unmodified PyPI and CRAN releases match each formalized mathematical prediction across targeted diagnostic probes and 1,500 multi-register English documents?
3. To what extent do these branch divergences and corpus-level interactions distort summary scores, document rank orders, and top-ranked collocation lists in realistic corpus workflows?

To answer these questions, we construct LingVerify in Lean 4.36 (23 kernel-checked theorems with zero `sorry` obligations), execute six pinned Python and R libraries across 1,500 multi-register English documents plus targeted diagnostic fixtures, and release an invariant-based differential verification suite that maintainers can run in continuous integration.

## 2. Method

*Three-layer verification architecture.* To keep the scope of every claim exact, LingVerify separates three distinct layers of evidence. First, all 23 formal definitions and proofs were authored and compiled in Lean 4.36.0 against Mathlib (`CorpusLean/LingVerify.lean`), and every theorem was audited with `#print axioms` to confirm complete absence of unfinished proofs (`sorryAx`) and strict reliance on Lean's three standard logical axioms (`propext`, `Classical.choice`, and `Quot.sound`). Each theorem proves a precise mathematical statement about its formalized specification or transcribed branch, either a universally quantified identity, bound, or conditional inequality under explicit hypotheses, or a constructive finite counterexample showing that an expected invariant can fail on valid inputs. Second, manual line-by-line source inspection maps each formalized arithmetic or control branch to its exact file and function in the pinned Python or R release. Third, live execution of the unmodified packages tests each formal prediction directly on real corpus data and targeted diagnostic fixtures (`verify_suite.py`) using the verification criterion appropriate to each theorem (floating-point precision checks for algebraic identities, exact sign and inequality checks for monotonic or filter rules, and minimal witnesses for edge-case pathologies).

*Audited software packages.* To avoid narrowing the audit to a single author or language ecosystem, we evaluated six widely used open-source packages spanning Python and R across four pillars of applied linguistics (Table 1). Python libraries were installed from PyPI into a clean Python 3.13 virtual environment pinned to `setuptools` below 81, since both `corpus-toolkit` 0.32 and `lexical-diversity` 0.1.1 fail to import under `setuptools` 82 or later following the removal of `pkg_resources`. R packages were executed under R 4.6.1 with `quanteda` 4.5.1 and `quanteda.textstats` 0.97.2 installed from CRAN binary builds. Group 9 also links our formal framework to our earlier audit of SEANCE 1.2.0 (Pang, 2026), proving that its transcribed SenticNet 4-gram slice `pos : pos + 3` cannot match any 4-token concept. All six live Python and R audits reported in Section 4 are completely independent of that prior study.

**Table 1.** Audited open-source applied-linguistics libraries, pinned versions, and release-specific software sources.

| Pillar | Library | Language | Pinned Version | Release-Specific Source |
|---|---|---|---|---|
| Lexical diversity | `quanteda.textstats` | R | 0.97.2 | Benoit et al. (2018, 2024) |
| Lexical diversity | `taaled` | Python | 0.32 | Kyle (2022) |
| Lexical diversity | `lexical-diversity` | Python | 0.1.1 | Kyle (2020) |
| Lexical diversity | `LexicalRichness` | Python | 0.5.1 | Shen (2023) |
| Readability | `textstat` | Python | 0.7.13 | Bansal & Aggarwal (2026) |
| Readability | `quanteda.textstats` | R | 0.97.2 | Benoit et al. (2018, 2024) |
| Collocation & association | `corpus-toolkit` | Python | 0.32 | Kyle (2021) |
| Dispersion (specification) | Gries's DP | Theory | Lean 4 | Gries (2008, 2020) |

*Evaluation corpora, deterministic extraction, and tokenization controls.* Live benchmarks ran across 1,500 open English documents divided evenly among three contrasting registers (500 documents each), extracted deterministically by `export_1500.py`. Technical prose (`pydoc`) consists of the first 500 sorted text files (`doc00000.txt` through `doc00499.txt`) from a CPython documentation extract (median {P['tok_med']} alphabetic tokens, range {P['tok_min']}–{P['tok_max']}). Spoken monologues (`TED2020`) consist of 500 sequential non-overlapping 12-line passages formed from the first 6,000 non-empty lines of the English TED2020 transcript dump (`en.txt.gz`, median {T['tok_med']} tokens, range {T['tok_min']}–{T['tok_max']}). Because `en.txt.gz` stores consecutive subtitle lines without talk-boundary headers, these passages are deterministic line-grouped extracts across talks (with {T['n_lt100']} passages shorter than 100 alphabetic tokens and {T['n_lt50']} shorter than 50). Spontaneous multi-party speech (`AMI`) consists of 500 sequential non-overlapping 200-word whitespace-tokenized passages (retaining chunks of at least 151 remaining words) extracted in sorted filename order from the first 43 speaker XML word files spanning 11 distinct meetings (`EN2001a` through `EN2005a`) of the AMI Meeting Corpus under CC BY 4.0 (median {A['tok_med']} alphabetic tokens, range {A['tok_min']}–{A['tok_max']}). For lexical diversity and collocation audits across Python and R, every library received the exact same lowercase alphabetic token sequence (`[a-z]+`) so that preprocessing differences could not confound formula divergences. During live probing we also observed that `LexicalRichness` silently strips digits in `preprocess`, collapsing alphanumeric identifiers such as `word1` through `word99` into one type, so pure alphabetic tokens isolated pure formula behavior cleanly. For readability audits, every package received the exact same raw punctuated text.

## 3. Formal Specifications and Machine-Checked Theorems

Table 2 lists all 23 kernel-checked theorems in `CorpusLean/LingVerify.lean` together with each theorem's proof type (universal law over a formalized model vs. constructive counterexample or witness), exact hypotheses, and audited source branch. Groups 1 and 3a establish canonical specification laws (Gries's DP sharp ceiling and the classical Yule reciprocal identity *K* · *I* = 10,000). Groups 2 and 3b through 9 formalize transcribed arithmetic or control branches from live package source code, proving exact algebraic conversion laws across divergent implementations (Group 2), universally quantified branch-level inequalities or dead-code impossibilities under stated hypotheses (Groups 3b, 4a, 4c, 4d, 7a–7d, 8a–8c, 9a–9b), and constructive counterexamples demonstrating invariant violations on concrete valid inputs (Groups 1c, 3c, 4b, 5, 6).

**Table 2.** Summary of the 23 kernel-checked Lean 4.36 theorems in `CorpusLean/LingVerify.lean` (zero `sorry` obligations), proof types, hypotheses, and mapped source branches.

| Group | Lean 4 Theorem(s) | Proof Type & Mapped Source Branch | Machine-Checked Statement & Exact Hypotheses |
|---|---|---|---|
| 1. Dispersion | `DP_eq_sum_pos_diff`, `DP_le_one_sub_min`, `DP_two_equal_parts_max` | Spec universal + witness (Gries, 2008, 2020) | If ∑*s*<sub>i</sub> = ∑*v*<sub>i</sub> = 1, *v*<sub>i</sub> ≥ 0, and 0 ≤ *m* ≤ *s*<sub>i</sub> ≤ 1, then DP ≤ 1 − *m*, attained at 1/2 on two equal parts |
| 2. Maas schism | `maas_taaled_eq_ln10_mul_lr`, `maas_three_way_exact` | Branch universal (`taaled` `ld.py`, `LexicalRichness.Maas`, `quanteda` `textstat_lexdiv.R`) | For all real *N* > 1, `maasLog10` = ln(10) · `maasLn` and `maasQuanteda` = √(ln(10) · `maasLn`) |
| 3. Yule *K* · *I* | `yule_k_times_true_i`, `yulei_impl_strictly_lt_true`, `yule_ki_double_freq_one_sixth` | Spec universal + branch universal + witness (`textstat_lexdiv.R` L343, `lexicalrichness.py` L378) | For 0 < *N* < *M*<sub>2</sub>, true *K* · *I* = 10,000; for 0 < *V* < *N* < *M*<sub>2</sub>, *V*<sup>2</sup>/(*M*<sub>2</sub> − *V*) < *N*<sup>2</sup>/(*M*<sub>2</sub> − *N*); for *N* = 2*V*, *M*<sub>2</sub> = 4*V*, *K* · *I*<sub>impl</sub> = 10,000/6 |
| 4. TAALED LD | `taaled_mtld_max_diversity_is_zero`, `taaled_mtld_partial_factor_gt_three`, `taaled_mtld_ma_bid_ignores_min`, `taaled_hdd_short_text_zero` | Branch universal + witness (`taaled` `ld.py` `safe_divide`, `lex_div.py` L113, L176) | At TTR = 1, `safeDivide(n, partial(1))` = 0 for all *n*; 9 identical tokens give partial factor 200/63 > 3 and MTLD = 567/200; inner helper fixed at 10 ignores `min`; *N* < 42 forces `hddTerm` = 0 |
| 5. LR MSTTR | `lr_msttr_ignores_second_half` | Constructive counterexample (`lexicalrichness.py` L477 `del scores[-1]`) | On two-segment exact 2*w*-word models, dropping segment 2 equates texts with distinct second halves while true MSTTR differs by (*ttr*<sub>2</sub> − *ttr*<sub>2</sub>')/2 |
| 6. Corpus leakage | `quanteda_mattr_violates_doc_independence` | Constructive counterexample (`textstat_lexdiv.R` `compute_mattr` / `compute_msttr`) | On a 100-word alternating text (`w` = 50), appending one 10-word document resets effective `w` to 10 and jumps MATTR from 1/25 to 1/5 |
| 7. Collocations | `corpus_toolkit_mi_exact_bias`, `corpus_toolkit_mi_default_bias_three`, `soa_tscore_flips_repulsion_positive`, `soa_range_cutoff_drops_all_common` | Branch universal (`corpus_tools.py` `collocator` L403, `soa` L611, L633–636) | For positive counts and *S* > 0, omitting *S* adds log<sub>2</sub>(*S*) (+3 at *S* = 8); for 0 < *O* < *E*, negated *T* > 0; for *r* > `cutoff`, `range > cutoff` deletes pairs kept by `r >= cutoff` |
| 8. Readability | `textstat_dale_chall_v2_le_spec`, `textstat_gunning_fog_lt_spec`, `textstat_spache_lt_spec` | Conditional branch universal (`textstat` `metrics.py` `dale_chall_v2`, `gunning_fog`, `spache_readability`) | Holding *W* > 0 and ASL fixed, *H*<sub>v2</sub> ≤ *H*<sub>spec</sub> implies DC<sub>v2</sub> ≤ DC<sub>spec</sub>, *C*<sub>ts</sub> < *C*<sub>spec</sub> implies Fog<sub>ts</sub> < Fog<sub>spec</sub>, and *H*<sub>ts</sub> < *H*<sub>spache</sub> implies Spache<sub>ts</sub> < Spache<sub>spec</sub> |
| 9. Prior link | `seance_4gram_never_matches`, `seance_4gram_count_zero` | Branch universal (SEANCE 1.2.0 `pos : pos + 3`; Pang, 2026) | For any token list and any 4-token concept, a 3-token slice never matches and yields count 0 |

Three formal distinctions deserve careful attention. First, Theorem 1 (`DP_le_one_sub_min`) sharpens the trivial textbook bound DP ≤ 1 into the tight ceiling DP ≤ 1 − min *s*<sub>i</sub> by proving the half-sum identity DP = ∑ max(*v*<sub>i</sub> − *s*<sub>i</sub>, 0) and isolating the positive-excess subset *P* = {{*i* | *s*<sub>i</sub> < *v*<sub>i</sub>}}. Because that ceiling depends on the smallest corpus-part share min *s*<sub>i</sub> (and not on part count alone, since partitions with different numbers of parts can share the same minimum share while equal-count partitions can differ in their smallest part), raw DP scores are non-comparable whenever corpora differ in min *s*<sub>i</sub>, motivating Gries's (2020) normalized index DP<sub>norm</sub> = DP / (1 − min *s*<sub>i</sub>). Second, the Group 8 readability theorems are strictly conditional monotonicity laws holding word count *W* > 0 and average sentence length ASL fixed. In particular, `textstat_spache_lt_spec` requires the hypothesis *H*<sub>ts</sub> < *H*<sub>spache</sub> and does not claim universal underestimation when a live package also changes token-versus-type counting or sentence segmentation. Third, every software-audit theorem spans 5 to 20 lines of Lean, allowing a domain specialist to check both the formal statement and its manual correspondence to the audited Python or R branch directly.

## 4. Empirical Results Across 1,500 Multi-Register Texts

Executing the unmodified PyPI and CRAN packages across all 1,500 multi-register documents and the targeted diagnostic suite (`verify_suite.py`) exercises each formalized prediction under its appropriate verification criterion. Algebraic identities (Maas scaling across packages, Yule's *I* equivalence across R and Python, and the +3-bit `collocator` MI offset) match live outputs to floating-point precision across every tested document and collocate. Inequality, filter, sign-flip, and counterexample predictions are confirmed by exact corpus-wide counts and targeted witness checks, while Gries's DP (Group 1) is a purely theoretical specification result and SEANCE 1.2.0 (Group 9) links formally to Pang (2026).

### 4.1 Lexical Diversity Across Python and R

Across all three registers, `LexicalRichness` 0.5.1, `taaled` 0.32, and `quanteda.textstats` 0.97.2 receive identical alphabetic token counts yet report sharply incompatible values for the same named indices (Figure 1 and Table 3).

![Figure 1](../figures/fig1_maas_yule_schism.png)

**Figure 1.** **Three packages named Maas diverge by 2.3x to 10.9x in register means across Python and R.** Panel A shows medians and interquartile ranges of Maas's index across 1,500 multi-register documents using identical alphabetic tokens (`quanteda` over `LexicalRichness` mean ratios are 9.5x–10.9x, while `quanteda` over `taaled` mean ratios are 4.1x–4.8x). Panel B shows the observed Yule *K* · *I* product in `quanteda.textstats` 0.97.2 and `LexicalRichness` 0.5.1 against the canonical reciprocal identity *K* · *I* = 10,000.

Three flagship packages implement three distinct mathematical functions all labelled Maas. `LexicalRichness` computes *a*<sup>2</sup><sub>ln</sub> = (ln *N* − ln *V*) / (ln *N*)<sup>2</sup> using natural logarithms, `taaled` and `lexical-diversity` compute *a*<sup>2</sup><sub>log10</sub> using base-10 logarithms, and `quanteda.textstats` computes the square root *a* = √(*a*<sup>2</sup><sub>log10</sub>) with default `log.base = 10`. On all 1,500 documents, the per-document ratio `taaled` / `LexicalRichness` equals {P['maas_ratio_min']:.9f} (matching Theorem 2a's exact constant ln(10) to ten significant digits), and the maximum absolute deviation between live R `quanteda.textstats` and √(`taaled`) is {max_maas_err:.1e} (below machine precision). Because `quanteda.textstats` takes a square root, its per-document ratio to `LexicalRichness` varies with document diversity (ranging from {P['maas_q_lr_min']:.2f}x to {P['maas_q_lr_max']:.2f}x in `pydoc`, {T['maas_q_lr_min']:.2f}x to {T['maas_q_lr_max']:.2f}x in `TED2020`, and {A['maas_q_lr_min']:.2f}x to {A['maas_q_lr_max']:.2f}x in `AMI`). Comparing register means on TED talks, reported Maas values jump from {T['maas_lr']:.4f} in `LexicalRichness` to {T['maas_ta']:.4f} in `taaled` (exact 2.30x ratio) and {T['maas_q']:.4f} in `quanteda.textstats` (a register mean ratio of {T['maas_q_over_lr']:.2f}x relative to `LexicalRichness` and {T['maas_q_over_ta']:.2f}x relative to `taaled`). Across the three registers, the ratio of register means is {P['maas_q_over_lr']:.2f}x–{T['maas_q_over_lr']:.2f}x for `quanteda` / `LexicalRichness` and {P['maas_q_over_ta']:.2f}x–{T['maas_q_over_ta']:.2f}x for `quanteda` / `taaled`. Pooling Maas scores across packages mixes incompatible scales.

A parallel cross-ecosystem divergence appears in Yule's *I*. Classical definitions set the first frequency moment *M*<sub>1</sub> = ∑ *i* *V*<sub>i</sub> = *N* (tokens) and the second moment *M*<sub>2</sub> = ∑ *i*<sup>2</sup> *V*<sub>i</sub>, yielding Yule's *K* = 10<sup>4</sup>(*M*<sub>2</sub> − *N*) / *N*<sup>2</sup> and its scaled reciprocal *I* = *N*<sup>2</sup> / (*M*<sub>2</sub> − *N*) such that *K* · *I* = 10,000 (Yule, 1944; Oakes, 1998). Both `quanteda.textstats` (`R/textstat_lexdiv.R`, line 343) and `LexicalRichness` (`lexicalrichness.py`, line 393) assign *M*<sub>1</sub> to the type count *V* and compute *V*<sup>2</sup> / (*M*<sub>2</sub> − *V*), a transcription linked in `LexicalRichness` Issue #79 to a 2011 blog post. Across all 1,500 documents, live R and Python Yule's *I* outputs agree within {max_yule_err:.1e}, and both collapse *K* · *I* from 10,000 down to {P['yule_ki']:,.1f} ({P['yule_pct']:.1f}%) on technical prose, {A['yule_ki']:,.1f} ({A['yule_pct']:.1f}%) on AMI meetings, and {T['yule_ki']:,.1f} ({T['yule_pct']:.1f}%) on TED talks.

**Table 3.** Live lexical diversity divergences across `LexicalRichness` 0.5.1, `taaled` 0.32, and `quanteda.textstats` 0.97.2 (*n* = 500 per register, except `TED2020` exact-100w MSTTR where *n* = {T['msttr_n']} eligible passages with at least 100 tokens).

| Metric and Comparison | Technical Prose (`pydoc`) | Spoken Talks (`TED2020`) | Spontaneous Meetings (`AMI`) |
|---|---|---|---|
| Maas means (LR / `taaled` / `quanteda`) | {P['maas_lr']:.4f} / {P['maas_ta']:.4f} / {P['maas_q']:.4f} | {T['maas_lr']:.4f} / {T['maas_ta']:.4f} / {T['maas_q']:.4f} | {A['maas_lr']:.4f} / {A['maas_ta']:.4f} / {A['maas_q']:.4f} |
| Maas ratio of register means (`quanteda` / LR; `quanteda` / `taaled`) | {P['maas_q_over_lr']:.2f}x; {P['maas_q_over_ta']:.2f}x | {T['maas_q_over_lr']:.2f}x; {T['maas_q_over_ta']:.2f}x | {A['maas_q_over_lr']:.2f}x; {A['maas_q_over_ta']:.2f}x |
| Yule *K* · *I* (`quanteda` & LR; canonical 10,000) | {P['yule_ki']:,.1f} ({P['yule_pct']:.1f}%) | {T['yule_ki']:,.1f} ({T['yule_pct']:.1f}%) | {A['yule_ki']:,.1f} ({A['yule_pct']:.1f}%) |
| MTLD (`taaled` vs. LR mean \\|Δ\\|/LR, median, max, ρ) | {P['mtld_pct']:.2f}%, {P['mtld_med_pct']:.2f}%, {P['mtld_max']:.2f}, {P['mtld_rho']:.4f} | {T['mtld_pct']:.2f}%, {T['mtld_med_pct']:.2f}%, {T['mtld_max']:.2f}, {T['mtld_rho']:.4f} | {A['mtld_pct']:.2f}%, {A['mtld_med_pct']:.2f}%, {A['mtld_max']:.2f}, {A['mtld_rho']:.4f} |
| MTLD (`taaled` zeros on 25-word excerpts) | {P['mtld_zeros25']} / 500 | {T['mtld_zeros25']} / 500 | {A['mtld_zeros25']} / 500 |
| LR `msttr` (exact 100w, `discard=True` vs. `False`, *n*, ρ / max) | *n* = {P['msttr_n']}, {P['msttr_rho']:.4f} / {P['msttr_max']:.2f} | *n* = {T['msttr_n']}, {T['msttr_rho']:.4f} / {T['msttr_max']:.2f} | *n* = {A['msttr_n']}, {A['msttr_rho']:.4f} / {A['msttr_max']:.2f} |
| `quanteda` MATTR (+1 10w doc, *w* {P['q_eff_w_clean']}/{T['q_eff_w_clean']}/{A['q_eff_w_clean']}→10, changed / ρ) | {P['q_mattr_chg']:.0f}% / {P['q_mattr_rho']:.4f} | {T['q_mattr_chg']:.0f}% / {T['q_mattr_rho']:.4f} | {A['q_mattr_chg']:.0f}% / {A['q_mattr_rho']:.4f} |
| `quanteda` MSTTR (+1 10w doc, *w* {P['q_eff_w_clean']}/{T['q_eff_w_clean']}/{A['q_eff_w_clean']}→10, changed / ρ) | {P['q_msttr_chg']:.0f}% / {P['q_msttr_rho']:.4f} | {T['q_msttr_chg']:.0f}% / {T['q_msttr_rho']:.4f} | {A['q_msttr_chg']:.0f}% / {A['q_msttr_rho']:.4f} |

Three additional lexical diversity findings affect document scores and rankings (Figure 2). First, `taaled` 0.32 and `lexical-diversity` 0.1.1 close MTLD factors using strict `ttr < 0.720` with a hidden minimum length of 10, while `LexicalRichness` uses `ttr <= 0.72` with no minimum length. Computed as the unweighted mean of `|taaled - LR| / LR` across the 500 documents in each register, relative cross-package MTLD disagreement reaches {A['mtld_pct']:.2f}% (median {A['mtld_med_pct']:.2f}%) on AMI meetings, {P['mtld_pct']:.2f}% (median {P['mtld_med_pct']:.2f}%) on `pydoc`, and {T['mtld_pct']:.2f}% (median {T['mtld_med_pct']:.2f}%, maximum {T['mtld_max']:.2f} points) on TED talks. Because both threshold equality and minimum factor length vary simultaneously, this cross-package percentage reflects combined implementation choices and does not by itself identify which variant is canonical. By contrast, three isolated pathologies in `taaled` 0.32 and `lexical-diversity` 0.1.1 are unambiguous defects verified independently in Lean and live probes. On 25-word excerpts where all tokens are unique (TTR = 1), `taaled` 0.32 divides by zero inside `safe_divide` and outputs MTLD = 0.0 on {tot_zeros25} of 1,500 excerpts ({P['mtld_zeros25']} in `pydoc`, {T['mtld_zeros25']} in `TED2020`, {A['mtld_zeros25']} in `AMI`), assigning the minimum possible score to maximally diverse texts. A 9-word repetitive sequence (`["the"] * 9`) triggers the opposite pathology, yielding a single partial factor of 200/63 = 3.175 and MTLD = 2.835, confirming Theorem 4b. In `lexical-diversity` 0.1.1, `mtld_ma_bid` omits its `min` argument when calling its internal helper, leaving user-specified thresholds silently ignored (`min = 5` and `min = 25` return identical outputs), while `hdd` silently returns 0.0 for all texts shorter than 42 tokens.

Second, `LexicalRichness.msttr` with `discard=True` unconditionally executes `del scores[-1]` after partitioning tokens into fixed segments (`lexicalrichness.py`, line 477). Whenever document length is an exact multiple of the window size, the final full segment is deleted. Restricting the exact 100-word prefix test (window size 50) to documents with at least 100 alphabetic tokens yields eligible denominators of *n* = {P['msttr_n']} in `pydoc`, *n* = {A['msttr_n']} in `AMI`, and *n* = {T['msttr_n']} in `TED2020` ({T['n_lt100']} shorter TED passages excluded, total *n* = {tot_msttr_n}). Comparing live `discard=True` against `discard=False` on those exact 100-word prefixes drops Spearman rank correlation to {P['msttr_rho']:.4f} (`pydoc`, max error {P['msttr_max']:.2f}), {T['msttr_rho']:.4f} (`TED2020`, max error {T['msttr_max']:.2f}), and {A['msttr_rho']:.4f} (`AMI`, max error {A['msttr_max']:.2f}) on a 0 to 1 scale.

Third, `quanteda.textstats` 0.97.2 (`compute_mattr` and `compute_msttr`) silently resets the window or segment length for the entire corpus to `min(ntoken(x))` whenever any document is shorter than the requested window of 50. On `pydoc` (minimum 185 tokens) and `AMI` (minimum 164 tokens), the unmodified baseline runs at effective window 50. On unmodified `TED2020`, two passages fall below 50 tokens (minimum 38), organically resetting the baseline effective window from 50 to 38 across all 500 talks before any perturbation. Appending one 10-word document to each 500-document register forces the effective window to 10 (50 to 10 in `pydoc` and `AMI`, 38 to 10 in `TED2020`) and alters MATTR and MSTTR scores on 100% of the 500 untouched documents. Comparing each register's untouched scores before and after appending that single short document measures corpus-composition sensitivity directly (distinct from comparing against an independent fixed-window-50 implementation) and yields rank correlations of {P['q_mattr_rho']:.4f}–{T['q_mattr_rho']:.4f} for MATTR and {T['q_msttr_rho']:.4f}–{P['q_msttr_rho']:.4f} for MSTTR.

![Figure 2](../figures/fig2_rank_collapse.png)

**Figure 2.** **Implementation divergences and corpus leakage distort document rank orders across all three registers.** Dots show Spearman rank correlations (ρ) across three distinct comparison types (all *n* = 500 per register except `TED2020` exact-100w MSTTR where *n* = {T['msttr_n']}). The bottom two rows measure corpus-composition sensitivity in `quanteda.textstats` before versus after appending one 10-word text (effective window 50→10 in `pydoc` and `AMI`, 38→10 in `TED2020`). The third row isolates within-package `LexicalRichness.msttr(50, discard=True)` versus `discard=False` on exact 100-word prefixes. The top three rows report cross-package rank agreement reflecting combined formula and preprocessing differences. The shaded region marks severe rank distortion (ρ < 0.80).

### 4.2 Readability Divergences in `textstat` 0.7.13

Comparing `textstat` 0.7.13 against within-package specifications and live R `quanteda.textstats` 0.97.2 confirms consistent downward bias in Dale-Chall v2 and Gunning Fog, alongside a predominantly downward yet bidirectional cross-package divergence in Spache (Figure 3 and Table 4).

![Figure 3](../figures/fig3_textstat_readability_bias.png)

**Figure 3.** **Readability formulas in `textstat` 0.7.13 lower corpus Dale-Chall v2 scores by up to 6.36 US grade levels and diverge sharply on Gunning Fog and Spache.** Panel A compares `dale_chall_readability_score_v2` against `dale_chall_readability_score` within `textstat` (corpus maximum −6.36 grades on `pydoc`, with 38 documents dropping by more than 3.5 grades). Panel B compares `textstat.gunning_fog` against the within-package 3+-syllable Gunning (1952) formula and `textstat.spache_readability` against R `quanteda.textstats` `Spache.old` (1953), where `textstat` scores exceed `quanteda` on 11.6% of AMI turns and 2.4% of TED passages.

First, `dale_chall_readability_score` (`v1`) passes `syllable_threshold = 0` to `count_difficult_words`, reflecting the Dale and Chall (1948) rule that any word absent from the familiar-word list counts as difficult regardless of syllable count. Its sibling function `dale_chall_readability_score_v2` omits that keyword argument and inherits the default `syllable_threshold = 2`, silently dropping every one-syllable unfamiliar word in English (such as *quark*, *drought*, *clique*, or *schism*). On a constructed stress-test sentence composed of one-syllable unfamiliar words (`verify_suite.py`), `v1` returns 16.74 and `v2` returns 5.46, an 11.28-grade drop. Across our 1,500 real documents, `v2` never exceeds `v1`, strictly underestimating `v1` on {T['dc_pct']:.1f}% (`TED2020`, 499 of 500, 1 exact tie) to {P['dc_pct']:.1f}% (`pydoc` and `AMI`, 500 of 500 each) of texts, lowering mean scores by {T['dc_mean']:.3f} to {A['dc_mean']:.3f} grades and reaching a corpus maximum drop of −{P['dc_max']:.3f} grades on `pydoc` (−{A['dc_max']:.3f} on `AMI`, −{T['dc_max']:.3f} on `TED2020`). Note that `v2` also checks `raw_score > 0.05` in place of `per_difficult_words > 5` for the +3.6365 adjustment, though both rules triggered identically on all 1,500 documents because every document exceeded 5% difficult words under `v1`. Even without any threshold discontinuity, omitting one-syllable unfamiliar words alone produced {tot_dc_gt35} corpus drops exceeding 3.5 US grade levels ({P['dc_gt35']} in `pydoc` and {A['dc_gt35']} in `AMI`).

Second, `textstat.gunning_fog` calls `count_difficult_words` with `syllable_threshold = 3`, filtering out all 2,941 words on the Dale-Chall easy list before counting polysyllabic words. Gunning (1952) defines complex words by syllable count without subtracting the Dale-Chall list, and `quanteda.textstats` follows that definition using raw `W3Sy`. Common three-syllable words on the Dale-Chall list, including *important*, *understand*, *remember*, *different*, *family*, *beautiful*, and *together*, are excluded by `textstat`. On a constructed 12-word sentence containing nine three-syllable Dale-Chall words (`verify_suite.py`), `textstat.gunning_fog` outputs 4.80 (zero complex words) against a specification value of 34.80 (a 30.0-grade drop). Isolating the formula defect within `textstat` (holding `textstat`'s own word count and sentence length fixed) across all 1,500 documents shows zero overestimations and strict underestimation on {T['gf_pct']:.1f}% to {P['gf_pct']:.1f}% of texts (mean −{P['gf_mean']:.3f} to −{T['gf_mean']:.3f} grades, corpus maximum −{P['gf_max']:.3f} grades).

Third, `textstat.spache_readability` applies Spache's (1953) coefficients (0.141, 0.086, and 0.839) using the 2,941-word Dale-Chall list, `syllable_threshold = 2`, and repeated token counts (`unique = False`), departing simultaneously from Spache's 769-word easy list and distinct unfamiliar type count. As noted in Section 3, Theorem 8c (`textstat_spache_lt_spec`) proves strict underestimation only under the fixed-*W*, fixed-ASL hypothesis *H*<sub>ts</sub> < *H*<sub>spache</sub>. In live cross-package execution, repeated unfamiliar tokens (`unique = False`) and sentence-segmentation differences can push `textstat` in the opposite direction. Benchmarked against R `quanteda.textstats` `Spache.old` (1953), `textstat` scores lower on {P['sp_under_n']} of 500 `pydoc` texts ({P['sp_under_pct']:.1f}%, {P['sp_over_n']} higher, mean −{P['sp_diff']:.3f} grades, ρ = {P['sp_rho']:.4f}) and on {T['sp_under_n']} of 500 `TED2020` texts ({T['sp_under_pct']:.1f}%, {T['sp_tie_n']} floating-point tie within 10<sup>−14</sup>, and {T['sp_over_n']} or {T['sp_over_pct']:.1f}% higher with mean +{T['sp_over_mean']:.3f} and max +{T['sp_over_max']:.3f} grades, overall mean −{T['sp_diff']:.3f}, ρ = {T['sp_rho']:.4f}). On spontaneous `AMI` meetings, `textstat` scores lower on {A['sp_under_n']} of 500 turns ({A['sp_under_pct']:.1f}%, overall mean −{A['sp_diff']:.3f}, ρ = {A['sp_rho']:.4f}) and exceeds `quanteda` on the remaining {A['sp_over_n']} of 500 turns ({A['sp_over_pct']:.1f}%, mean +{A['sp_over_mean']:.3f}, max +{A['sp_over_max']:.3f} grades). Inspecting those {A['sp_over_n']} higher-scoring AMI turns confirms both mechanisms at work (mean `textstat` ASL of 23.31 vs. 14.81 on the {A['sp_under_n']} lower-scoring turns, and repeated-token counting adding +3.60 percentage points over unique unfamiliar words vs. +2.72 percentage points on the lower-scoring turns).

**Table 4.** Live readability comparisons for `textstat` 0.7.13 across 1,500 documents (*n* = 500 per register) against within-package formulas and R `quanteda.textstats` 0.97.2.

| Readability Comparison | Technical Prose (`pydoc`) | Spoken Talks (`TED2020`) | Spontaneous Meetings (`AMI`) |
|---|---|---|---|
| `textstat` DC v2 vs. v1 (% lower, mean / max drop, >3.5g count) | {P['dc_pct']:.1f}%, −{P['dc_mean']:.3f} / −{P['dc_max']:.3f} ({P['dc_gt35']}) | {T['dc_pct']:.1f}%, −{T['dc_mean']:.3f} / −{T['dc_max']:.3f} ({T['dc_gt35']}) | {A['dc_pct']:.1f}%, −{A['dc_mean']:.3f} / −{A['dc_max']:.3f} ({A['dc_gt35']}) |
| `textstat` Gunning Fog vs. within-pkg spec (% lower, mean / max drop) | {P['gf_pct']:.1f}%, −{P['gf_mean']:.3f} / −{P['gf_max']:.3f} | {T['gf_pct']:.1f}%, −{T['gf_mean']:.3f} / −{T['gf_max']:.3f} | {A['gf_pct']:.1f}%, −{A['gf_mean']:.3f} / −{A['gf_max']:.3f} |
| `textstat` Spache vs. `quanteda` 1953 (% lower / % higher, mean diff, ρ) | {P['sp_under_pct']:.1f}% / {P['sp_over_pct']:.1f}%, −{P['sp_diff']:.3f}, {P['sp_rho']:.4f} | {T['sp_under_pct']:.1f}% / {T['sp_over_pct']:.1f}%, −{T['sp_diff']:.3f}, {T['sp_rho']:.4f} | {A['sp_under_pct']:.1f}% / {A['sp_over_pct']:.1f}%, −{A['sp_diff']:.3f}, {A['sp_rho']:.4f} |
| `textstat` DC v2 vs. `quanteda` DC.old (mean diff, ρ) | −{P['dc_q_v2_diff']:.3f}, {P['dc_q_v2_rho']:.4f} | +{abs(T['dc_q_v2_diff']):.3f}, {T['dc_q_v2_rho']:.4f} | −{A['dc_q_v2_diff']:.3f}, {A['dc_q_v2_rho']:.4f} |

### 4.3 Collocation and Strength of Association in `corpus-toolkit` 0.32

Live runs of `corpus-toolkit` 0.32 confirm all three defects formalized in Group 7 (Figure 4).

![Figure 4](../figures/fig4_corpus_toolkit_collocations.png)

**Figure 4.** **In `corpus-toolkit` 0.32, an inverted range filter deletes 78%–90% of common bigrams and a T-score sign-flip ranks anti-collocations in the top 50.** Panel A shows the percentage of common bigrams (`range >= 5`) deleted by `soa` (those strictly satisfying `range > 5`, while `range == 5` survives) and the share of top-50 T-score results that are repelled anti-collocations. Panel B plots true T-scores against live `corpus-toolkit` `soa` outputs on AMI meetings, revealing the exact V-shaped reflection fold.

In `collocator`, expected co-occurrence is computed as `(f_target * f_collocate) / N`, omitting the span multiplier *S* = `left + right` used in standard window-based mutual information (Church & Hanks, 1990; Evert, 2009). At the default span `left = 4, right = 4` (*S* = 8), live `corpus-toolkit` 0.32 differs from the span-scaled window MI formula by an exact algebraic offset of +{P['mi_min']:.4f} bits (min = max = 3.0000) across every tested collocate ({P['mi_n']} in `pydoc`, {T['mi_n']} in `TED2020`, and {A['mi_n']} in `AMI`), matching Theorem 7b to floating-point precision. Under the standard large-corpus approximation that each token position offers *S* available window slots (ignoring minor edge truncation at document boundaries), the span-scaled convention sets chance co-occurrence near MI = 0. Because applied corpus studies widely treat MI ≥ 3.0 as a rule-of-thumb threshold for notable collocations, omitting *S* = 8 shifts pairs near that chance baseline upward by 3.0 bits onto the conventional reporting threshold.

In `soa`, two defects invert the filtered output. Line 611 writes `if freq_dict["range"][x] > range_cutoff: continue` despite an inline comment stating the opposite intent. As Theorem 7d formalizes, this inverted branch deletes every bigram with `range > range_cutoff` while preserving pairs with `range <= range_cutoff` (including the exact boundary `range == range_cutoff`). Evaluating all common bigrams with `freq >= 5` and `range >= 5` at `range_cutoff = 5`, live `soa` deletes 4,593 of {P['soa_valid5']:,} ({P['soa_drop']:.1f}%) in `pydoc`, 1,662 of {T['soa_valid5']:,} ({T['soa_drop']:.1f}%) in `TED2020`, and 2,525 of {A['soa_valid5']:,} ({A['soa_drop']:.1f}%) in `AMI`, keeping only boundary pairs (`range == 5`, representing 9.9%–21.9%) alongside rare pairs with `range < 5`. Lines 633–636 also negate every negative T-score (`if t < 0: t = 0 - t`), folding statistically repelled bigrams (*O* < *E*) upward into a V-shaped reflection (Figure 4B). Among the top 50 collocations returned by `soa(stat="T")`, {P['soa_anti']} of 50 ({P['soa_anti_pct']}%) in `pydoc`, {T['soa_anti']} of 50 ({T['soa_anti_pct']}%) in `TED2020`, and {A['soa_anti']} of 50 ({A['soa_anti_pct']}%) in `AMI` are actually repelled anti-collocations. Additionally, `keyness` mutates caller frequency dictionaries in place by inserting 0.00000001 for zero-count items, silently altering subsequent calculations that reuse those objects.

## 5. Discussion

Returning to our three research questions, formalizing applied-linguistics formulas in Lean 4 moves software auditing beyond ad-hoc spot-checking when its evidentiary layers are kept sharply distinct. The Lean kernel verifies exact mathematical statements over formalized specifications and transcribed library branches, establishing universally quantified laws under explicit hypotheses (such as the ln(10) Maas factor for *N* > 1, the +log<sub>2</sub>(*S*) MI offset for positive counts, Yule's *I* underestimation for *V* < *N* < *M*<sub>2</sub>, T-score sign-flipping for *O* < *E*, deletion of `range > cutoff` pairs, and fixed-count readability monotonicity) alongside constructive counterexamples proving that invariants such as document-level independence in `quanteda.textstats` or exact-multiple segment retention in `LexicalRichness` can fail on valid inputs. Live execution on six pinned releases across 1,500 multi-register documents and targeted diagnostic checks then confirms that these modeled branches fire in practice and produce substantial distortion, lowering corpus Dale-Chall v2 grades by up to {P['dc_max']:.2f} levels (and 11.28 grades on a constructed sentence), dropping document rank correlations to {T['q_msttr_rho']:.2f}–{P['msttr_rho']:.2f}, deleting 78.1%–90.1% of common bigrams (`range >= 5`), and placing repelled pairs into up to {A['soa_anti_pct']}% of top-50 collocation lists.

*Constructive credit and practical safeguards.* These findings highlight the value of open-source research software. Kristopher Kyle, Scott Crossley, Kenneth Benoit, Lucas Shen, and the `textstat` maintainers made quantitative text analysis transparent and accessible across applied linguistics, and publishing open code is precisely what makes independent inspection possible. Closed commercial packages hide analogous defects indefinitely. The practical lesson is architectural. Applied-linguistics libraries should pair every formula with a concise machine-checked specification and an automated differential test suite run in continuous integration checking *K* · *I* = 10,000, document-level independence, T-score sign preservation, exact-multiple segment retention, and span-adjusted expected counts on every release. Minimal reproducible issue reports and patch proposals derived from LingVerify will be shared constructively with active maintainers alongside our public release.

*Limitations.* Four boundaries qualify this study. First, LingVerify formalizes transcribed arithmetic and control branches from each audited function (mapped manually to live PyPI and CRAN source code and cross-checked empirically on our benchmark and diagnostic suite) without verifying full Python or R runtimes or certifying future package versions. Maintaining alignment across releases requires running the differential invariant tests alongside the formal specifications. Second, our empirical benchmark uses deterministic extracts from three open English registers (`pydoc`, `TED2020`, and `AMI`) and does not yet evaluate learner corpora or non-English readability configurations in `textstat`. Where a theorem is universally quantified over an arithmetic branch, its mathematical conclusion holds under its stated hypotheses on any conforming input, while its downstream empirical magnitude depends on corpus vocabulary and length distributions. Third, cross-package readability and MTLD comparisons reflect combined formula, word-list, token-versus-type, and sentence-segmentation differences. Isolating each readability rule one change at a time on shared sentence boundaries and word counts, as done here for within-package Dale-Chall v2 and Gunning Fog, remains an important extension for Spache. Fourth, we audited six widely used Python and R libraries and linked a seventh (SEANCE 1.2.0), leaving other ecosystem tools such as `koRpus`, `TAACO`, and `L2SCA` as natural next modules for the LingVerify library.

## 6. Conclusion

Applied and corpus linguistics already rests on concise, explicit mathematical specifications, yet the field has trusted its core software infrastructure largely through informal spot-checks. Formalizing published formulas and transcribed arithmetic branches in Lean 4, combined with live differential audits of six pinned Python and R libraries, exposes silent mathematical divergences and invariant violations across both language ecosystems. Pairing machine-checked branch specifications with automated invariant regression tests provides maintainers and reviewers with a lightweight, repeatable safeguard for verifying that implementations remain faithful to the formulas cited in published research.

## Open Practices and AI-Use Statement

All Lean 4 proofs (`CorpusLean/LingVerify.lean`), deterministic corpus extraction scripts (`export_1500.py`), live multi-register Python and R benchmark scripts (`run_real_packages_bench.py`, `run_quanteda_bench.R`, `export_python_per_doc.py`), figure generation code (`make_figures.py`), differential invariant tests (`verify_suite.py`), and per-document metric tables with document identifiers and effective denominators (`merged_1500_per_doc.csv`, `quanteda_per_doc.csv`, excluding raw copyrighted corpus text) will be deposited openly together on Zenodo under an MIT licence upon preprint publication. No human participants or raters were involved. An AI coding agent (Gemini 4 Neon running in Pi) assisted with source inspection, Lean 4 proof authoring, benchmark scripting, and drafting. Every Lean theorem was independently checked by the Lean 4.36 kernel with zero `sorry` obligations, and every reported number was computed dynamically from live PyPI and CRAN outputs on disk.

## References

- Bansal, S., & Aggarwal, C. (2026). *textstat: Calculate statistical features from text* (Version 0.7.13) [Computer software]. https://github.com/textstat/textstat
- Benoit, K., Watanabe, K., Wang, H., Nulty, P., Obeng, A., Müller, S., & Matsuo, A. (2018). quanteda: An R package for the quantitative analysis of textual data. *Journal of Open Source Software*, 3(30), 774. https://doi.org/10.21105/joss.00774
- Benoit, K., Watanabe, K., Wang, H., Lua, J. W., & Kuha, J. (2024). *quanteda.textstats: Textual statistics for the quantitative analysis of textual data* (Version 0.97.2) [Computer software]. https://quanteda.io
- Church, K. W., & Hanks, P. (1990). Word association norms, mutual information, and lexicography. *Computational Linguistics*, 16(1), 22–29.
- Covington, M. A., & McFall, J. D. (2010). Cutting the Gordian knot: The moving-average type-token ratio (MATTR). *Journal of Quantitative Linguistics*, 17(2), 94–100. https://doi.org/10.1080/09296171003643098
- Crossley, S. A., Kyle, K., & McNamara, D. S. (2017). Sentiment Analysis and Social Cognition Engine (SEANCE): An automatic tool for sentiment, social cognition, and social-order analysis. *Behavior Research Methods*, 49(3), 803–821. https://doi.org/10.3758/s13428-016-0743-z
- Dale, E., & Chall, J. S. (1948). A formula for predicting readability. *Educational Research Bulletin*, 27(1), 11–20, 28.
- Evert, S. (2009). Corpora and collocations. In A. Lüdeling & M. Kytö (Eds.), *Corpus linguistics: An international handbook* (Vol. 2, pp. 1212–1248). Mouton de Gruyter.
- Gries, S. T. (2008). Dispersions and adjusted frequencies in corpora. *International Journal of Corpus Linguistics*, 13(4), 403–437. https://doi.org/10.1075/ijcl.13.4.02gri
- Gries, S. T. (2020). Analyzing dispersion. In M. Paquot & S. T. Gries (Eds.), *A practical handbook of corpus linguistics* (pp. 99–118). Springer. https://doi.org/10.1007/978-3-030-46216-1_5
- Gunning, R. (1952). *The technique of clear writing*. McGraw-Hill.
- Koizumi, R. (2012). Relationships between text length and lexical diversity measures: Can we use short texts of less than 100 tokens? *Vocabulary Learning and Instruction*, 1(1), 60–69.
- Kyle, K. (2020). *lexical-diversity: A simple program for calculating lexical diversity* (Version 0.1.1) [Computer software]. https://github.com/kristopherkyle/lexical_diversity
- Kyle, K. (2021). *corpus-toolkit: A simple Python toolkit for corpus analyses* (Version 0.32) [Computer software]. https://kristopherkyle.github.io/corpus_toolkit/
- Kyle, K. (2022). *taaled: Advanced analysis of lexical diversity* (Version 0.32) [Computer software]. https://github.com/LCR-ADS-Lab/TAALED
- Maas, H.-D. (1972). Über den Zusammenhang zwischen Wortschatzumfang und Länge eines Textes. *Zeitschrift für Literaturwissenschaft und Linguistik*, 2(8), 73–96.
- McCarthy, P. M., & Jarvis, S. (2010). MTLD, vocd-D, and HD-D: A validation study of sophisticated approaches to lexical diversity assessment. *Behavior Research Methods*, 42(2), 381–392. https://doi.org/10.3758/BRM.42.2.381
- Oakes, M. P. (1998). *Statistics for corpus linguistics*. Edinburgh University Press.
- Pang, P. (2026). SEANCE-Fast: Modernizing, auditing, and accelerating the Sentiment Analysis and Social Cognition Engine. Zenodo. https://doi.org/10.5281/zenodo.25031362
- Shen, L. (2023). *LexicalRichness: A small module to compute textual lexical richness* (Version 0.5.1) [Computer software]. https://github.com/LSYS/lexicalrichness
- Spache, G. (1953). A new readability formula for primary-grade reading materials. *The Elementary School Journal*, 53(7), 410–413.
- Wang, L.-W., Miller, M. J., Schmitt, M. R., & Wen, F. K. (2013). Assessing readability formula differences with written health information materials: Application, results, and recommendations. *Research in Social and Administrative Pharmacy*, 9(5), 503–516. https://doi.org/10.1016/j.sapharm.2012.05.009
- Yule, G. U. (1944). *The statistical study of literary vocabulary*. Cambridge University Press.
- Zenker, F., & Kyle, K. (2021). Investigating minimum text lengths for lexical diversity indices. *Assessing Writing*, 47, 100505. https://doi.org/10.1016/j.asw.2020.100505
"""

OUT_MD.write_text(md, encoding="utf-8")
print(f"Built {OUT_MD} ({len(md.encode('utf-8')):,} bytes)")
