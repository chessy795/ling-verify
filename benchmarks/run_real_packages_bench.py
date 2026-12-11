"""
Real-Package Differential Verification Benchmark
Calls the ACTUAL installed PyPI packages (no hand-copied approximations):
  - taaled 0.32
  - lexical-diversity 0.1.1
  - lexicalrichness 0.5.1
  - textstat 0.7.13
  - corpus-toolkit 0.32
across three open English registers already on disk:
  1. Technical prose (CPython pydoc, n=500)
  2. Spoken talks (TED2020 English, n=500)
  3. Spontaneous spoken meetings (AMI Meeting Corpus, n=500)
"""
import glob, gzip, json, math, os, re, warnings
import xml.etree.ElementTree as ET
from collections import Counter
from scipy.stats import spearmanr

warnings.filterwarnings("ignore")

import textstat
from lexicalrichness import LexicalRichness
from lexical_diversity import lex_div
from taaled import ld as taaled_ld
import corpus_toolkit.corpus_tools as ct

# --- Load 3 distinct open English registers (500 docs each = 1,500 docs total) ---
def load_pydoc(n=500):
    files = sorted(glob.glob(r"F:\MovedFromC\claude\seance_work\corpus_pydoc\n1000\*.txt"))[:n]
    return [open(f, encoding="utf-8", errors="replace").read() for f in files]

def load_ted(n=500):
    lines = []
    with gzip.open(r"R:\dict_src\ted2020\en.txt.gz", "rt", encoding="utf-8", errors="replace") as fp:
        for _ in range(n * 15):
            l = fp.readline()
            if not l:
                break
            l = l.strip()
            if l:
                lines.append(l)
    return [" ".join(lines[i:i+12]) for i in range(0, min(len(lines) - 12, n * 12), 12)][:n]

def load_ami(n=500):
    files = sorted(glob.glob(r"R:\dict_src\conv\ami\words\*.words.xml"))
    docs = []
    for f in files:
        try:
            root = ET.parse(f).getroot()
        except Exception:
            continue
        toks = []
        for elem in root:
            if elem.tag.endswith("}w") or elem.tag == "w":
                if elem.text:
                    toks.append(elem.text)
        # Split long speaker files into ~200-word passages with punctuation attached
        txt = " ".join(toks)
        txt = re.sub(r"\s+([.,?!;:])", r"\1", txt)
        words = txt.split()
        for i in range(0, len(words) - 150, 200):
            chunk = " ".join(words[i:i+200])
            docs.append(chunk)
            if len(docs) >= n:
                return docs
    return docs

def alpha_tokens(raw):
    # Pure alphabetic tokens so LexicalRichness's digit-stripping doesn't confound token counts
    return re.findall(r"[a-z]+", raw.lower())

corpora = {
    "pydoc_tech": load_pydoc(500),
    "ted2020_talks": load_ted(500),
    "ami_meetings": load_ami(500),
}

out = {"versions": {}, "corpora": {}}
import importlib.metadata as im
for pkg in ["textstat", "lexicalrichness", "lexical-diversity", "taaled", "corpus-toolkit"]:
    out["versions"][pkg] = im.version(pkg)

for cname, raw_docs in corpora.items():
    print(f"\n================ {cname} (n={len(raw_docs)}) ================")
    tok_docs = [alpha_tokens(r) for r in raw_docs]
    clean_strs = [" ".join(t) for t in tok_docs]
    lens = [len(t) for t in tok_docs]
    res = {
        "n_docs": len(raw_docs),
        "tokens_min": min(lens),
        "tokens_median": sorted(lens)[len(lens)//2],
        "tokens_max": max(lens),
    }

    # 1. Maas: REAL taaled 0.32 vs REAL LexicalRichness 0.5.1 (and quanteda sqrt(taaled))
    m_ta, m_lr, m_q = [], [], []
    for t, s in zip(tok_docs, clean_strs):
        if len(t) < 5 or len(set(t)) < 2:
            continue
        r_ta = taaled_ld.lexdiv(t)
        lr = LexicalRichness(s)
        if lr.Maas > 0:
            m_ta.append(r_ta.maas)
            m_lr.append(lr.Maas)
            m_q.append(math.sqrt(r_ta.maas))
    ratios = [a / b for a, b in zip(m_ta, m_lr)]
    res["maas"] = {
        "n": len(m_ta),
        "mean_taaled": round(sum(m_ta)/len(m_ta), 6),
        "mean_lr": round(sum(m_lr)/len(m_lr), 6),
        "mean_quanteda_formula": round(sum(m_q)/len(m_q), 6),
        "ratio_min": round(min(ratios), 10),
        "ratio_max": round(max(ratios), 10),
        "quanteda_over_lr_mean": round((sum(m_q)/len(m_q)) / (sum(m_lr)/len(m_lr)), 2),
    }
    print(f"  [Maas] TAALED={res['maas']['mean_taaled']} | LR={res['maas']['mean_lr']} | ratio={res['maas']['ratio_min']}..{res['maas']['ratio_max']} | quanteda/LR={res['maas']['quanteda_over_lr_mean']}x")

    # 2. MTLD: REAL taaled 0.32 vs REAL LexicalRichness 0.5.1
    mt_ta, mt_lr = [], []
    for t, s in zip(tok_docs, clean_strs):
        if len(t) < 20:
            continue
        r_ta = taaled_ld.lexdiv(t)
        lr = LexicalRichness(s)
        mt_ta.append(r_ta.mtld)
        mt_lr.append(lr.mtld())
    mt_diffs = [abs(a - b) for a, b in zip(mt_ta, mt_lr)]
    mt_rel = [abs(a - b) / b * 100 for a, b in zip(mt_ta, mt_lr) if b > 0]
    rho_mt, _ = spearmanr(mt_ta, mt_lr)
    # Short 25-word excerpts for max-diversity collapse test
    s_zeros = sum(1 for t in tok_docs if len(t) >= 25 and taaled_ld.lexdiv(t[:25]).mtld == 0.0)
    res["mtld"] = {
        "n": len(mt_ta),
        "mean_taaled": round(sum(mt_ta)/len(mt_ta), 3),
        "mean_lr": round(sum(mt_lr)/len(mt_lr), 3),
        "mean_abs_diff": round(sum(mt_diffs)/len(mt_diffs), 3),
        "mean_rel_pct": round(sum(mt_rel)/len(mt_rel), 2),
        "max_abs_diff": round(max(mt_diffs), 3),
        "spearman_rho": round(float(rho_mt), 4),
        "taaled_zeros_on_25w_excerpts": s_zeros,
    }
    print(f"  [MTLD] TAALED={res['mtld']['mean_taaled']} vs LR={res['mtld']['mean_lr']} | mean diff={res['mtld']['mean_rel_pct']}% (max {res['mtld']['max_abs_diff']}) | rho={res['mtld']['spearman_rho']} | 25w zeros={s_zeros}")

    # 3. MSTTR: REAL LexicalRichness.msttr(50, discard=True) vs (discard=False) on exact 100-word prefixes
    ms_bug, ms_true = [], []
    for t in tok_docs:
        if len(t) >= 100:
            lr100 = LexicalRichness(" ".join(t[:100]))
            ms_bug.append(lr100.msttr(segment_window=50, discard=True))
            ms_true.append(lr100.msttr(segment_window=50, discard=False))
    ms_diffs = [abs(a - b) for a, b in zip(ms_bug, ms_true)]
    rho_ms, _ = spearmanr(ms_bug, ms_true)
    res["msttr_exact100"] = {
        "n": len(ms_bug),
        "mean_abs_diff": round(sum(ms_diffs)/len(ms_diffs), 4),
        "max_abs_diff": round(max(ms_diffs), 4),
        "spearman_rho": round(float(rho_ms), 4),
    }
    print(f"  [LR msttr exact 100w] mean |diff|={res['msttr_exact100']['mean_abs_diff']}, max={res['msttr_exact100']['max_abs_diff']}, rho={res['msttr_exact100']['spearman_rho']}")

    # 4. Yule's K * I: REAL LexicalRichness.yulek * LexicalRichness.yulei (true = 10000)
    ki_vals = []
    for s in clean_strs:
        lr = LexicalRichness(s)
        try:
            k_v, i_v = lr.yulek, lr.yulei
            if math.isfinite(k_v) and math.isfinite(i_v) and k_v > 0:
                ki_vals.append(k_v * i_v)
        except ZeroDivisionError:
            pass
    res["yule_ki"] = {
        "n": len(ki_vals),
        "mean_ki": round(sum(ki_vals)/len(ki_vals), 2),
        "pct_of_10000": round(100 * (sum(ki_vals)/len(ki_vals)) / 10000, 2),
    }
    print(f"  [LR/quanteda Yule K*I] mean K*I={res['yule_ki']['mean_ki']} ({res['yule_ki']['pct_of_10000']}% of true 10000!)")

    # 5. Readability: REAL textstat 0.7.13 dale_chall v1 vs v2 & gunning_fog vs true 3+ syl
    dc_drops, dc_cliffs, gf_drops = [], 0, []
    for r in raw_docs:
        w = textstat.lexicon_count(r, removepunct=True)
        if w < 10:
            continue
        v1 = textstat.dale_chall_readability_score(r)
        v2 = textstat.dale_chall_readability_score_v2(r)
        dc_drops.append(v1 - v2)
        if (v1 - v2) > 3.5:
            dc_cliffs += 1
        # Gunning Fog: real textstat vs pure polysyllabcount (quanteda/Gunning 1952 spec)
        gf_ts = textstat.gunning_fog(r)
        asl = textstat.avg_sentence_length(r)
        poly = textstat.polysyllabcount(r)
        gf_spec = 0.4 * (asl + 100.0 * poly / w)
        gf_drops.append(gf_spec - gf_ts)

    res["textstat"] = {
        "n": len(dc_drops),
        "dc_v2_lt_v1_pct": round(100 * sum(1 for x in dc_drops if x > 1e-9) / len(dc_drops), 1),
        "dc_mean_drop_grades": round(sum(dc_drops)/len(dc_drops), 3),
        "dc_max_drop_grades": round(max(dc_drops), 3),
        "dc_cliff_crossings": dc_cliffs,
        "gf_ts_lt_spec_pct": round(100 * sum(1 for x in gf_drops if x > 1e-9) / len(gf_drops), 1),
        "gf_mean_drop_grades": round(sum(gf_drops)/len(gf_drops), 3),
        "gf_max_drop_grades": round(max(gf_drops), 3),
    }
    print(f"  [textstat 0.7.13] DC v2<v1 on {res['textstat']['dc_v2_lt_v1_pct']}% (mean -{res['textstat']['dc_mean_drop_grades']}, max -{res['textstat']['dc_max_drop_grades']} grades, cliffs={dc_cliffs}) | FOG ts<spec on {res['textstat']['gf_ts_lt_spec_pct']}% (mean -{res['textstat']['gf_mean_drop_grades']}, max -{res['textstat']['gf_max_drop_grades']})")

    # 6. REAL corpus-toolkit 0.32 collocator() MI & soa() range_cutoff + T-score sign-flip
    all_freq = Counter(w for t in tok_docs for w in t)
    target = [w for w, _ in all_freq.most_common(40) if len(w) >= 4][0]
    mi_ct = ct.collocator(iter(tok_docs), target, left=4, right=4, stat="MI", cutoff=5)
    # True window MI (S = 8) differs by exact -log2(8) = -3
    N_tot = sum(all_freq.values())
    coll_counts = ct.collocator(iter(tok_docs), target, left=4, right=4, stat="freq", cutoff=5)
    mi_bias = []
    for w, obs in coll_counts.items():
        if w in mi_ct:
            exp_true = (8 * all_freq[target] * all_freq[w]) / N_tot
            mi_bias.append(mi_ct[w] - math.log2(obs / exp_true))

    # Build real freq_dict in exact format expected by ct.soa()
    bi_f, bi_r, df, hf = Counter(), Counter(), Counter(), Counter()
    for t in tok_docs:
        seen = set()
        for a, b in zip(t, t[1:]):
            k = f"{a}_{b}"
            bi_f[k] += 1; df[a] += 1; hf[b] += 1; seen.add(k)
        for k in seen:
            bi_r[k] += 1
    soa_in = {"bi_freq": dict(bi_f), "range": dict(bi_r), "dep_freq": dict(df), "head_freq": dict(hf)}
    soa_out_default = ct.soa(soa_in, stat="T", range_cutoff=5, cutoff=5)
    soa_out_all = ct.soa(soa_in, stat="T", range_cutoff=10**9, cutoff=5)
    nbi = sum(bi_f.values())
    elig = [k for k, f in bi_f.items() if f >= 5]
    valid_r5 = [k for k in elig if bi_r[k] >= 5]
    dropped_pct = 100 * sum(1 for k in valid_r5 if k not in soa_out_default) / max(1, len(valid_r5))
    # Count repelled bigrams in Top-50 of real ct.soa(stat="T")!
    true_t = {}
    for k in soa_out_all:
        a, b = k.split("_", 1)
        o = bi_f[k]; e = df[a] * hf[b] / nbi
        true_t[k] = (o - e) / math.sqrt(o)
    top50_keys = [k for k, _ in sorted(soa_out_all.items(), key=lambda kv: kv[1], reverse=True)[:50]]
    top50_anti = sum(1 for k in top50_keys if true_t[k] < 0)
    res["corpus_toolkit"] = {
        "target_word": target,
        "n_collocates": len(mi_bias),
        "mi_bias_min": round(min(mi_bias), 10) if mi_bias else None,
        "mi_bias_max": round(max(mi_bias), 10) if mi_bias else None,
        "soa_valid_range5": len(valid_r5),
        "soa_dropped_pct": round(dropped_pct, 1),
        "soa_top50_anti_collocations": top50_anti,
    }
    print(f"  [corpus-toolkit 0.32] MI bias={res['corpus_toolkit']['mi_bias_min']}..{res['corpus_toolkit']['mi_bias_max']} bits | soa drops {dropped_pct:.1f}% valid bigrams | Top-50 anti-collocations={top50_anti}/50!")

    out["corpora"][cname] = res

out_path = r"F:\MovedFromC\claude\ling_verify\real_packages_results.json"
with open(out_path, "w", encoding="utf-8") as fp:
    json.dump(out, fp, indent=2)
print(f"\nSaved verified real-package results to {out_path}")
