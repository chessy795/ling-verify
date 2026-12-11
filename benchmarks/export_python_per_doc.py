"""Export per-document real Python package metrics aligned 1-to-1 with quanteda_per_doc.csv."""
import csv, json, math, warnings
import pandas as pd
from scipy.stats import spearmanr

warnings.filterwarnings("ignore")

import textstat
from lexicalrichness import LexicalRichness
from taaled import ld as taaled_ld

df = pd.read_csv(r"F:\MovedFromC\claude\ling_verify\corpora_1500_local.tsv", sep="\t")
qr = pd.read_csv(r"F:\MovedFromC\claude\ling_verify\quanteda_per_doc.csv")

rows = []
for row in df.itertuples(index=False):
    toks = str(row.alpha_text).split()
    raw = str(row.raw_text)
    r_ta = taaled_ld.lexdiv(toks)
    lr = LexicalRichness(str(row.alpha_text))
    # MSTTR on exact 100-word prefix
    if len(toks) >= 100:
        lr100 = LexicalRichness(" ".join(toks[:100]))
        msttr100_bug = lr100.msttr(segment_window=50, discard=True)
        msttr100_true = lr100.msttr(segment_window=50, discard=False)
    else:
        msttr100_bug = float("nan")
        msttr100_true = float("nan")
    # textstat readability
    w = textstat.lexicon_count(raw, removepunct=True)
    asl = textstat.avg_sentence_length(raw)
    poly = textstat.polysyllabcount(raw)
    dc_v1 = textstat.dale_chall_readability_score(raw)
    dc_v2 = textstat.dale_chall_readability_score_v2(raw)
    gf_ts = textstat.gunning_fog(raw)
    gf_spec = 0.4 * (asl + 100.0 * poly / w) if w > 0 else 0.0
    sp_ts = textstat.spache_readability(raw)

    rows.append({
        "doc_id": row.doc_id,
        "corpus": row.corpus,
        "n_tokens": len(toks),
        "ta_maas": r_ta.maas,
        "lr_maas": lr.Maas,
        "ta_mtld": r_ta.mtld,
        "lr_mtld": lr.mtld(),
        "lr_yule_k": lr.yulek,
        "lr_yule_i": lr.yulei,
        "msttr100_bug": msttr100_bug,
        "msttr100_true": msttr100_true,
        "ts_dc_v1": dc_v1,
        "ts_dc_v2": dc_v2,
        "ts_fog": gf_ts,
        "spec_fog": gf_spec,
        "ts_spache": sp_ts,
    })

py = pd.DataFrame(rows)
m = py.merge(qr, on=["doc_id", "corpus"])
m.to_csv(r"F:\MovedFromC\claude\ling_verify\merged_1500_per_doc.csv", index=False)

print("=== PYTHON (textstat 0.7.13) vs R (quanteda.textstats 0.97.2) READABILITY COMPARISON ===")
summary = {}
for cn in ["pydoc_tech", "ted2020_talks", "ami_meetings"]:
    s = m[m.corpus == cn]
    sp_diff = s["q_spache_1953"] - s["ts_spache"]
    gf_diff = s["q_fog"] - s["ts_fog"]
    dc_diff = s["q_dc_old"] - s["ts_dc_v2"]
    rho_sp = spearmanr(s["q_spache_1953"], s["ts_spache"]).statistic
    rho_gf = spearmanr(s["q_fog"], s["ts_fog"]).statistic
    rho_dc = spearmanr(s["q_dc_old"], s["ts_dc_v2"]).statistic
    print(f"\n[{cn}] (n={len(s)}):")
    print(f"  Spache (1953): quanteda={s['q_spache_1953'].mean():.3f} vs textstat={s['ts_spache'].mean():.3f} | diff={sp_diff.mean():+.3f} (ts < q on {100*(sp_diff>0).mean():.1f}%) | rho={rho_sp:.4f}")
    print(f"  Gunning Fog:   quanteda={s['q_fog'].mean():.3f} vs textstat={s['ts_fog'].mean():.3f} | diff={gf_diff.mean():+.3f} (ts < q on {100*(gf_diff>0).mean():.1f}%) | rho={rho_gf:.4f}")
    print(f"  Dale-Chall 48: quanteda={s['q_dc_old'].mean():.3f} vs textstat_v1={s['ts_dc_v1'].mean():.3f} vs textstat_v2={s['ts_dc_v2'].mean():.3f} | q - v2={dc_diff.mean():+.3f} | rho={rho_dc:.4f}")
    print(f"  Maas exact check: max |q_maas - sqrt(ta_maas)| = {(s['q_maas'] - s['ta_maas']**0.5).abs().max():.12f}")
    print(f"  Yule I exact check: max |q_yule_i - lr_yule_i| = {(s['q_yule_i'] - s['lr_yule_i']).abs().max():.10f}")
    summary[cn] = {
        "spache_q53_mean": round(float(s["q_spache_1953"].mean()), 3),
        "spache_ts_mean": round(float(s["ts_spache"].mean()), 3),
        "spache_diff_mean": round(float(sp_diff.mean()), 3),
        "spache_ts_lt_q_pct": round(float(100 * (sp_diff > 0).mean()), 1),
        "spache_rho": round(float(rho_sp), 4),
        "fog_q_mean": round(float(s["q_fog"].mean()), 3),
        "fog_ts_mean": round(float(s["ts_fog"].mean()), 3),
        "fog_diff_mean": round(float(gf_diff.mean()), 3),
        "fog_ts_lt_q_pct": round(float(100 * (gf_diff > 0).mean()), 1),
        "fog_rho": round(float(rho_gf), 4),
        "dc_q_old_mean": round(float(s["q_dc_old"].mean()), 3),
        "dc_ts_v1_mean": round(float(s["ts_dc_v1"].mean()), 3),
        "dc_ts_v2_mean": round(float(s["ts_dc_v2"].mean()), 3),
        "dc_q_minus_v2_mean": round(float(dc_diff.mean()), 3),
        "dc_rho_q_v2": round(float(rho_dc), 4),
        "maas_q_vs_sqrt_ta_max_err": float((s["q_maas"] - s["ta_maas"]**0.5).abs().max()),
        "yule_i_q_vs_lr_max_err": float((s["q_yule_i"] - s["lr_yule_i"]).abs().max()),
    }

with open(r"F:\MovedFromC\claude\ling_verify\py_vs_r_summary.json", "w", encoding="utf-8") as fp:
    json.dump(summary, fp, indent=2)
print("\nSaved merged_1500_per_doc.csv and py_vs_r_summary.json")
