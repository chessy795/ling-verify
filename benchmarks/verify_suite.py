"""LingVerify Differential Invariant Verification Suite (CLI).

Runs executable mathematical invariants corresponding to CorpusLean/LingVerify.lean
against installed Python applied-linguistics libraries (taaled, lexical-diversity,
LexicalRichness, textstat, corpus-toolkit) and emits a structured JSON audit report.
"""
from __future__ import annotations

import argparse
import json
import math
import warnings
from collections import Counter

warnings.filterwarnings("ignore")


def run_checks() -> list[dict]:
    results = []
    alpha = [chr(97 + i // 26) + chr(97 + i % 26) + "x" for i in range(100)]

    # 1. LexicalRichness 0.5.1 checks
    try:
        from lexicalrichness import LexicalRichness

        # 1a. MSTTR exact-multiple deletion (Theorem 5)
        lr_200 = LexicalRichness(" ".join(alpha + ["the"] * 100))
        v_disc = lr_200.msttr(segment_window=100, discard=True)
        v_keep = lr_200.msttr(segment_window=100, discard=False)
        results.append({
            "check": "lr_msttr_exact_multiple",
            "theorem": "LingVerify.lr_msttr_ignores_second_half",
            "package": "lexicalrichness",
            "passed": abs(v_disc - v_keep) < 1e-9,
            "expected": v_keep,
            "observed": v_disc,
            "detail": "Exact 200-word text with window=100 must retain both full segments.",
        })

        # 1b. Yule K * I = 10,000 reciprocal identity (Theorems 3a-3c)
        lr_dup = LexicalRichness(" ".join(w + " " + w for w in alpha[:50]))
        ki = lr_dup.yulek * lr_dup.yulei
        results.append({
            "check": "lr_yule_ki_reciprocal",
            "theorem": "LingVerify.yule_ki_double_freq_one_sixth",
            "package": "lexicalrichness",
            "passed": abs(ki - 10000.0) < 1e-3,
            "expected": 10000.0,
            "observed": round(ki, 4),
            "detail": "Canonical Yule K * I must equal 10,000 (double-freq text yields 10,000/6).",
        })
    except ImportError as e:
        results.append({"check": "lexicalrichness_import", "passed": False, "detail": str(e)})

    # 2. taaled & lexical-diversity checks
    try:
        from taaled import ld as taaled_ld
        from lexicalrichness import LexicalRichness

        # 2a. MTLD max-diversity collapse (Theorem 4a)
        uniq25 = alpha[:25]
        mtld_uniq = taaled_ld.lexdiv(uniq25).mtld
        results.append({
            "check": "taaled_mtld_max_diversity_positive",
            "theorem": "LingVerify.taaled_mtld_max_diversity_is_zero",
            "package": "taaled",
            "passed": mtld_uniq > 0.0,
            "expected": "> 0 (e.g. >= 25)",
            "observed": mtld_uniq,
            "detail": "Maximally diverse text (TTR=1) must not collapse to MTLD=0.",
        })

        # 2b. MTLD partial factor <= 1 (Theorem 4b)
        mtld_rep9 = taaled_ld.lexdiv(["the"] * 9).mtld
        results.append({
            "check": "taaled_mtld_partial_factor_bounded",
            "theorem": "LingVerify.taaled_mtld_partial_factor_gt_three",
            "package": "taaled",
            "passed": mtld_rep9 >= 9.0,
            "expected": ">= 9.0 (partial factor <= 1)",
            "observed": round(mtld_rep9, 4),
            "detail": "Single trailing segment of 9 identical tokens produces partial factor 200/63 > 3.",
        })

        # 2c. Cross-package Maas consistency (Theorem 2a)
        dup100 = [w for w in alpha[:50] for _ in range(2)]
        m_ta = taaled_ld.lexdiv(dup100).maas
        m_lr = LexicalRichness(" ".join(dup100)).Maas
        results.append({
            "check": "maas_cross_package_scale",
            "theorem": "LingVerify.maas_taaled_eq_ln10_mul_lr",
            "package": "taaled vs lexicalrichness",
            "passed": abs(m_ta - m_lr) < 1e-6,
            "expected": round(m_lr, 6),
            "observed": round(m_ta, 6),
            "ratio": round(m_ta / m_lr, 9),
            "detail": "taaled uses log10 while LexicalRichness uses ln (exact ratio ln(10) = 2.302585).",
        })
    except ImportError as e:
        results.append({"check": "taaled_import", "passed": False, "detail": str(e)})

    try:
        from lexical_diversity import lex_div

        sample = ["a", "b", "c", "a", "b", "c"] * 10
        v5 = lex_div.mtld_ma_bid(sample, min=5)
        v25 = lex_div.mtld_ma_bid(sample, min=25)
        results.append({
            "check": "lexdiv_mtld_ma_bid_respects_min",
            "theorem": "LingVerify.taaled_mtld_ma_bid_ignores_min",
            "package": "lexical-diversity",
            "passed": v5 != v25,
            "expected": "different outputs for min=5 vs min=25",
            "observed": {"min5": v5, "min25": v25},
            "detail": "Outer min parameter is never forwarded to inner mtld_ma helper.",
        })
    except ImportError as e:
        results.append({"check": "lexical_diversity_import", "passed": False, "detail": str(e)})

    # 3. textstat 0.7.13 checks
    try:
        import textstat

        s_hard = "The quark, lymph, cyst, lynx, drought, phlegm, glyph, clique, and schism caused a scourge."
        dc1 = textstat.dale_chall_readability_score(s_hard)
        dc2 = textstat.dale_chall_readability_score_v2(s_hard)
        results.append({
            "check": "textstat_dale_chall_v2_matches_v1",
            "theorem": "LingVerify.textstat_dale_chall_v2_le_spec",
            "package": "textstat",
            "passed": abs(dc1 - dc2) < 1e-6,
            "expected": round(dc1, 3),
            "observed": round(dc2, 3),
            "detail": "dale_chall_v2 silently inherits syllable_threshold=2 and drops 1-syllable hard words.",
        })

        s_fog = "Every important family can understand and remember a beautiful, different animal together."
        gf_obs = textstat.gunning_fog(s_fog)
        w = textstat.lexicon_count(s_fog, removepunct=True)
        asl = textstat.avg_sentence_length(s_fog)
        poly = textstat.polysyllabcount(s_fog)
        gf_spec = 0.4 * (asl + 100.0 * poly / w)
        results.append({
            "check": "textstat_gunning_fog_no_dale_chall_filter",
            "theorem": "LingVerify.textstat_gunning_fog_lt_spec",
            "package": "textstat",
            "passed": abs(gf_obs - gf_spec) < 1e-6,
            "expected": round(gf_spec, 3),
            "observed": round(gf_obs, 3),
            "detail": "gunning_fog strips Dale-Chall easy words from 3+-syllable complex words.",
        })
    except ImportError as e:
        results.append({"check": "textstat_import", "passed": False, "detail": str(e)})

    # 4. corpus-toolkit 0.32 checks
    try:
        import corpus_toolkit.corpus_tools as ct

        # 4a. collocator MI span check (Theorem 7b)
        toy_docs = [["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa"] * 5 for _ in range(5)]
        mi_obs = ct.collocator(iter(toy_docs), "alpha", left=4, right=4, stat="MI", cutoff=5)["beta"]
        freq_obs = ct.collocator(iter(toy_docs), "alpha", left=4, right=4, stat="freq", cutoff=5)["beta"]
        N = sum(len(d) for d in toy_docs)
        f_a = sum(d.count("alpha") for d in toy_docs)
        f_b = sum(d.count("beta") for d in toy_docs)
        mi_true = math.log2(freq_obs / ((8 * f_a * f_b) / N))
        results.append({
            "check": "corpus_toolkit_collocator_mi_span",
            "theorem": "LingVerify.corpus_toolkit_mi_default_bias_three",
            "package": "corpus-toolkit",
            "passed": abs(mi_obs - mi_true) < 1e-6,
            "expected": round(mi_true, 6),
            "observed": round(mi_obs, 6),
            "bias_bits": round(mi_obs - mi_true, 6),
            "detail": "collocator() omits window span S=left+right, inflating MI by exact +log2(S) bits.",
        })

        # 4b. soa() range_cutoff & T-score sign preservation (Theorems 7c-7d)
        soa_in = {
            "bi_freq": {"rare_pair": 6, "common_repelled": 6, "filler_a": 500, "filler_b": 500},
            "range": {"rare_pair": 2, "common_repelled": 50, "filler_a": 50, "filler_b": 50},
            "dep_freq": {"rare": 6, "common": 300, "filler": 1000},
            "head_freq": {"pair": 6, "repelled": 300, "a": 500, "b": 500},
        }
        out_r5 = ct.soa(soa_in, stat="T", range_cutoff=5, cutoff=5)
        out_all = ct.soa(soa_in, stat="T", range_cutoff=1000, cutoff=5)
        results.append({
            "check": "corpus_toolkit_soa_range_cutoff_direction",
            "theorem": "LingVerify.soa_range_cutoff_drops_all_common",
            "package": "corpus-toolkit",
            "passed": ("common_repelled" in out_r5) and ("rare_pair" not in out_r5),
            "expected": "keep range>=5 (common_repelled), drop range<5 (rare_pair)",
            "observed": list(out_r5.keys()),
            "detail": "Inverted `range > range_cutoff` keeps rare pairs and deletes common pairs.",
        })
        t_rep = out_all.get("common_repelled", 0.0)
        results.append({
            "check": "corpus_toolkit_soa_tscore_sign",
            "theorem": "LingVerify.soa_tscore_flips_repulsion_positive",
            "package": "corpus-toolkit",
            "passed": t_rep < 0.0,
            "expected": "< 0 (repelled pair O=6 << E=88.9)",
            "observed": round(t_rep, 4),
            "detail": "soa() negates negative T-scores into positive values.",
        })
    except ImportError as e:
        results.append({"check": "corpus_toolkit_import", "passed": False, "detail": str(e)})

    return results


def main() -> None:
    ap = argparse.ArgumentParser(description="LingVerify differential invariant audit CLI")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args()
    res = run_checks()
    if args.json:
        print(json.dumps({"total": len(res), "failed": sum(1 for r in res if not r["passed"]), "checks": res}, indent=2))
    else:
        n_fail = sum(1 for r in res if not r["passed"])
        print(f"LingVerify Audit: {len(res)} checks run, {n_fail} specification violations detected:")
        for r in res:
            tag = "PASS" if r["passed"] else "FAIL"
            print(f"  [{tag}] {r['check']} ({r.get('package','')}) -> observed={r.get('observed')} | expected={r.get('expected')}")


if __name__ == "__main__":
    main()
