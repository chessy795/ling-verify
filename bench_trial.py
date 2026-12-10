"""
Empirical Impact Benchmark (Trial) — Comparing widely cited applied-linguistics
library implementations against Lean-verified mathematical specifications on
1,000 real public English texts (F:/MovedFromC/claude/seance_work/corpus_pydoc/n1000).
"""
import glob, math, os, re, urllib.request
from collections import Counter
from scipy.stats import spearmanr

CORPUS_DIR = r"F:\MovedFromC\claude\seance_work\corpus_pydoc\n1000"
files = sorted(glob.glob(os.path.join(CORPUS_DIR, "*.txt")))
docs_raw = [open(f, encoding="utf-8", errors="replace").read() for f in files]
print(f"Loaded {len(docs_raw)} public English documents from {CORPUS_DIR}")

# --- 1. Exact tokenizers ---
def clean_tokenize(raw):
    return re.findall(r"[a-z]+(?:'[a-z]+)?", raw.lower())

TAALED_PUNCT = "`` '' ' . , ? ! ) ( % / - _ -LRB- -RRB- SYM : ;".split(" ")
def taaled_tokenize(raw):
    s = raw
    for x in TAALED_PUNCT:
        s = s.replace(x, "")
    s = re.sub(r"\s+", " ", s).lower()
    return s.split(" ")

docs = [clean_tokenize(r) for r in docs_raw]
lengths = [len(d) for d in docs]
print(f"Clean tokens/doc: min={min(lengths)}, median={sorted(lengths)[len(lengths)//2]}, max={max(lengths)}")

# --- 2. Check TAALED tokenizer phantom "" tokens ---
taaled_toks = [taaled_tokenize(r) for r in docs_raw]
docs_with_empty = sum(1 for t in taaled_toks if "" in t)
print(f"\n[1. TAALED tokenize()] Docs containing phantom empty-string '' token: {docs_with_empty}/{len(docs)} ({100*docs_with_empty/len(docs):.1f}%)")

# --- 3. Maas: TAALED (log10) vs LexicalRichness (ln) ---
maas_taaled, maas_lr = [], []
for d in docs:
    n, v = len(d), len(set(d))
    if n > 1 and v > 0:
        mt = (math.log10(n) - math.log10(v)) / (math.log10(n) ** 2)
        ml = (math.log(n) - math.log(v)) / (math.log(n) ** 2)
        maas_taaled.append(mt)
        maas_lr.append(ml)

ratios = [a / b for a, b in zip(maas_taaled, maas_lr) if b > 0]
print(f"\n[2. Maas index] TAALED (log10) vs LexicalRichness (ln):")
print(f"  Mean TAALED={sum(maas_taaled)/len(maas_taaled):.5f}, Mean LR={sum(maas_lr)/len(maas_lr):.5f}")
print(f"  Observed ratio min={min(ratios):.10f}, max={max(ratios):.10f} (Lean theorem ln(10)={math.log(10):.10f})")

# --- 4. MTLD: TAALED 1.4.1 vs LexicalRichness 0.5.1 ---
def safe_div(a, b):
    return 0.0 if b == 0 else a / b

def taaled_mtld(tokens, min_len=10):
    def mtlder(t):
        factor = 0.0
        factor_lengths = 0
        start = 0
        for x in range(len(t)):
            ft = t[start:x+1]
            ttr_v = len(set(ft)) / len(ft)
            if x + 1 == len(t):
                factor += safe_div(1 - ttr_v, 1 - 0.72)
                factor_lengths += len(ft)
            else:
                if ttr_v < 0.720 and len(ft) >= min_len:
                    factor += 1
                    factor_lengths += len(ft)
                    start = x + 1
        return safe_div(factor_lengths, factor)
    return safe_div(mtlder(tokens) + mtlder(list(reversed(tokens))), 2)

def lr_mtld(tokens, threshold=0.72):
    def sub(t):
        terms = set()
        wc = 0
        fc = 0.0
        ttr_v = 1.0
        for w in t:
            wc += 1
            terms.add(w)
            ttr_v = len(terms) / wc
            if ttr_v <= threshold:
                wc = 0
                terms = set()
                fc += 1.0
        if wc > 0:
            fc += (1 - ttr_v) / (1 - threshold)
        if fc == 0:
            ttr_all = len(set(t)) / len(t)
            fc += 1.0 if ttr_all == 1 else (1 - ttr_all) / (1 - threshold)
        return len(t) / fc
    return (sub(tokens) + sub(list(reversed(tokens)))) / 2

mt_vals = [taaled_mtld(d) for d in docs]
lr_vals = [lr_mtld(d) for d in docs]
mt_diffs = [abs(a - b) for a, b in zip(mt_vals, lr_vals)]
mt_rel = [abs(a - b) / b * 100 for a, b in zip(mt_vals, lr_vals) if b > 0]
rho_mtld, _ = spearmanr(mt_vals, lr_vals)
print(f"\n[3. MTLD] TAALED 1.4.1 vs LexicalRichness 0.5.1 (on identical clean tokens):")
print(f"  Mean TAALED={sum(mt_vals)/len(mt_vals):.2f}, Mean LR={sum(lr_vals)/len(lr_vals):.2f}")
print(f"  Mean |diff|={sum(mt_diffs)/len(mt_diffs):.2f} ({sum(mt_rel)/len(mt_rel):.1f}%), Max |diff|={max(mt_diffs):.2f}, Spearman rho={rho_mtld:.4f}")
# Also test on short excerpts (first 25 words of each doc — typical short learner/social texts)
short_docs = [d[:25] for d in docs if len(d) >= 25]
s_mt = [taaled_mtld(d) for d in short_docs]
s_lr = [lr_mtld(d) for d in short_docs]
zeros_taaled = sum(1 for v in s_mt if v == 0.0)
rho_short, _ = spearmanr(s_mt, s_lr)
print(f"  On 25-word excerpts (n={len(short_docs)}): TAALED returns 0.0 on {zeros_taaled} docs; Spearman rho={rho_short:.4f}")

# --- 5. LexicalRichness.msttr(discard=True) exact-multiple deletion ---
def msttr_true(tokens, w=50):
    segs = [tokens[i:i+w] for i in range(0, len(tokens) - (len(tokens) % w), w)]
    return sum(len(set(s))/len(s) for s in segs) / len(segs)

def msttr_lr_buggy(tokens, w=50):
    segs = [tokens[i:i+w] for i in range(0, len(tokens), w)]
    scores = [len(set(s))/len(s) for s in segs]
    del scores[-1]  # exact bug in LexicalRichness line 477!
    return sum(scores) / len(scores)

# Test on texts truncated to exact 100 words (2 full 50-word segments)
exact100 = [d[:100] for d in docs if len(d) >= 100]
m_true = [msttr_true(d, 50) for d in exact100]
m_bug = [msttr_lr_buggy(d, 50) for d in exact100]
rho_msttr, _ = spearmanr(m_true, m_bug)
m_diffs = [abs(a - b) for a, b in zip(m_true, m_bug)]
print(f"\n[4. LexicalRichness.msttr(w=50, discard=True)] on exact 100-word texts (n={len(exact100)}):")
print(f"  Drops 50% of every text! Mean |diff|={sum(m_diffs)/len(m_diffs):.4f}, Max |diff|={max(m_diffs):.4f}, Spearman rho={rho_msttr:.4f}")

# --- 6. LexicalRichness.yulei (M2 - V) vs true Yule's I (M2 - N) ---
yi_true, yi_bug = [], []
for d in docs:
    c = Counter(d)
    N = len(d)
    V = len(c)
    M2 = sum(f * f for f in c.values())
    if M2 > N and M2 > V:
        yi_true.append((V * V) / (M2 - N))
        yi_bug.append((V * V) / (M2 - V))

pct_under = [(1 - b / t) * 100 for t, b in zip(yi_true, yi_bug)]
rho_yi, _ = spearmanr(yi_true, yi_bug)
print(f"\n[5. LexicalRichness.yulei] Buggy V^2/(M2-V) vs True V^2/(M2-N) (n={len(yi_true)}):")
print(f"  Buggy < True on {sum(1 for t, b in zip(yi_true, yi_bug) if b < t)}/{len(yi_true)} docs (100%!)")
print(f"  Mean underestimate={sum(pct_under)/len(pct_under):.2f}%, Max underestimate={max(pct_under):.2f}%, Spearman rho={rho_yi:.4f}")

# --- 7. corpus_toolkit collocator MI (+3 bits) & soa() range_cutoff + T-score sign-flip ---
all_toks = [w for d in docs for w in d]
N_corp = len(all_toks)
word_freq = Counter(all_toks)
# Window collocates for top content word 'python' (or most frequent noun)
target = "function" if word_freq["function"] >= 50 else word_freq.most_common(20)[-1][0]
left, right = 4, 4
S = left + right
coll = Counter()
for d in docs:
    for i, w in enumerate(d):
        if w == target:
            for j in range(max(0, i - left), i):
                coll[d[j]] += 1
            for j in range(i + 1, min(len(d), i + right + 1)):
                coll[d[j]] += 1

mi_diffs = []
for w, obs in coll.items():
    if obs >= 5:
        exp_bug = (word_freq[target] * word_freq[w]) / N_corp
        exp_true = (S * word_freq[target] * word_freq[w]) / N_corp
        mi_diffs.append(math.log2(obs / exp_bug) - math.log2(obs / exp_true))

print(f"\n[6a. corpus_toolkit collocator() MI] target='{target}' (n_collocates={len(mi_diffs)}):")
print(f"  Observed MI inflation: min={min(mi_diffs):.10f}, max={max(mi_diffs):.10f} bits (Lean theorem = +3.0000000000)")

# Bigram soa() audit (range_cutoff inverted + T-score sign flip)
bi_freq = Counter()
bi_range = Counter()
dep_freq = Counter()
head_freq = Counter()
for d in docs:
    seen_bi = set()
    for a, b in zip(d, d[1:]):
        k = (a, b)
        bi_freq[k] += 1
        dep_freq[a] += 1
        head_freq[b] += 1
        seen_bi.add(k)
    for k in seen_bi:
        bi_range[k] += 1

n_bi = sum(bi_freq.values())
eligible = [k for k, f in bi_freq.items() if f >= 5]
kept_true = [k for k in eligible if bi_range[k] >= 5]
kept_buggy = [k for k in eligible if not (bi_range[k] > 5)]  # exact bug: `if range > 5: continue`
overlap = set(kept_true) & set(kept_buggy)

# T-score sign flip among eligible bigrams (freq >= 5)
t_true_list, t_bug_list = [], []
repelled = []
for k in eligible:
    obs = bi_freq[k]
    exp = (dep_freq[k[0]] * head_freq[k[1]]) / n_bi
    t_true = (obs - exp) / math.sqrt(obs)
    t_bug = -t_true if t_true < 0 else t_true
    t_true_list.append((t_true, k))
    t_bug_list.append((t_bug, k))
    if t_true < 0:
        repelled.append((t_true, t_bug, k, obs, exp))

t_bug_sorted = sorted(t_bug_list, reverse=True)
top50_bug_repelled = sum(1 for _, k in t_bug_sorted[:50] if dict((kk, tt) for tt, kk in t_true_list)[k] < 0)
rho_t, _ = spearmanr([x[0] for x in t_true_list], [x[0] for x in t_bug_list])
print(f"\n[6b. corpus_toolkit soa() range_cutoff & T-score] (eligible bigrams freq>=5: {len(eligible)}):")
print(f"  True range>=5 keeps {len(kept_true)} bigrams; Buggy `if range > 5: continue` drops {len(kept_true)-len(overlap)}/{len(kept_true)} ({100*(len(kept_true)-len(overlap))/max(1,len(kept_true)):.1f}%) of them!")
print(f"  Repelled bigrams (O < E, negative T): {len(repelled)}/{len(eligible)} ({100*len(repelled)/len(eligible):.1f}%) ALL flipped positive!")
print(f"  Repelled bigrams injected into Top-50 'strongest collocations': {top50_bug_repelled}/50; Spearman rho={rho_t:.4f}")

# --- 8. textstat 0.7.13 Dale-Chall v2 & Gunning Fog (fetch exact Dale-Chall easy words list from textstat repo) ---
easy_url = "https://raw.githubusercontent.com/textstat/textstat/main/textstat/resources/en/easy_words.txt"
easy_words = set(w.strip().lower() for w in urllib.request.urlopen(easy_url, timeout=10).read().decode("utf-8").splitlines() if w.strip())

def approx_syllables(word):
    w = re.sub(r"[^a-z]", "", word.lower())
    if not w: return 0
    if len(w) <= 3: return 1
    w = re.sub(r"(?:[^laeiouy]es|ed|[^laeiouy]e)$", "", w)
    w = re.sub(r"^y", "", w)
    groups = re.findall(r"[aeiouy]{1,2}", w)
    return max(1, len(groups))

dc_v1, dc_v2, gf_spec, gf_ts = [], [], [], []
dc_cliff_cross = 0
for raw, d in zip(docs_raw, docs):
    if not d: continue
    W = len(d)
    sents = max(1, len([s for s in re.split(r"[.!?]+", raw) if s.strip()]))
    asl = W / sents
    # Dale-Chall: v1 (syllable_threshold=0) vs v2 (syllable_threshold=2)
    h_v1 = sum(1 for w in d if w not in easy_words)
    h_v2 = sum(1 for w in d if w not in easy_words and approx_syllables(w) >= 2)
    pdw1, pdw2 = 100 * h_v1 / W, 100 * h_v2 / W
    s1 = 0.1579 * pdw1 + 0.0496 * asl + (3.6365 if pdw1 > 5 else 0)
    s2 = 0.1579 * pdw2 + 0.0496 * asl + (3.6365 if pdw2 > 5 else 0)
    dc_v1.append(s1); dc_v2.append(s2)
    if pdw1 > 5 and pdw2 <= 5:
        dc_cliff_cross += 1
    # Gunning Fog: true 3+ syl vs textstat (3+ syl AND not in easy_words)
    c_spec = sum(1 for w in d if approx_syllables(w) >= 3)
    c_ts = sum(1 for w in d if approx_syllables(w) >= 3 and w not in easy_words)
    gf_spec.append(0.4 * (asl + 100 * c_spec / W))
    gf_ts.append(0.4 * (asl + 100 * c_ts / W))

dc_diffs = [a - b for a, b in zip(dc_v1, dc_v2)]
gf_diffs = [a - b for a, b in zip(gf_spec, gf_ts)]
print(f"\n[7. textstat 0.7.13 Readability] (n={len(dc_v1)}, using textstat's official {len(easy_words)}-word easy list):")
print(f"  Dale-Chall v1 vs v2 (drops 1-syl hard words): v2 < v1 on {sum(1 for x in dc_diffs if x > 0)}/{len(dc_diffs)} docs ({100*sum(1 for x in dc_diffs if x > 0)/len(dc_diffs):.1f}%), mean drop={sum(dc_diffs)/len(dc_diffs):.3f} grade pts, max drop={max(dc_diffs):.3f}, cliff crossings={dc_cliff_cross}")
print(f"  Gunning Fog spec vs textstat (drops 3+-syl easy words): ts < spec on {sum(1 for x in gf_diffs if x > 0)}/{len(gf_diffs)} docs ({100*sum(1 for x in gf_diffs if x > 0)/len(gf_diffs):.1f}%), mean drop={sum(gf_diffs)/len(gf_diffs):.3f} grade pts, max drop={max(gf_diffs):.3f}")
