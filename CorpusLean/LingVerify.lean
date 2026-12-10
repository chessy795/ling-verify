import Mathlib

/-!
# LingVerify: Formal Specifications and Spec-vs-Implementation Proofs for Corpus & Applied Linguistics

A machine-checked Lean 4.36 formalization of published quantitative applied-linguistics
measurement specifications and exact universal divergences discovered in six widely used
open-source Python and R libraries:

1. **Dispersion (Gries 2008, 2020):** sharp ceiling `DP ≤ 1 - min s_i`.
2. **Three-way Maas schism:** `quanteda.textstats 0.97.2` (R) vs. `taaled 0.32` /
   `lexical-diversity 0.1.1` (Python) vs. `LexicalRichness 0.5.1` (Python).
3. **Yule's K–I reciprocal identity:** broken identically in `quanteda.textstats` and
   `LexicalRichness` by substituting type count `V` for token count `N`.
4. **`taaled 0.32` / `lexical-diversity 0.1.1`:** MTLD max-diversity collapse to `0`,
   trailing partial-factor `> 3` blowup, ignored `min` parameter in `mtld_ma_bid`, and
   silent `0` collapse in `hdd` for texts shorter than 42 tokens.
5. **`LexicalRichness 0.5.1`:** unconditional deletion of the last full segment in
   `msttr(discard=True)` on exact multiples of window length.
6. **`quanteda.textstats 0.97.2`:** violation of document-level independence in
   `compute_mattr` / `compute_msttr` when a short document is added to a corpus.
7. **`corpus-toolkit 0.32`:** exact `+log₂(S)` (`+3` bits) MI inflation in `collocator()`,
   inverted `range_cutoff` inequality (`>` instead of `<`), and anti-collocation sign-flip
   in `soa()`.
8. **`textstat 0.7.13`:** systematic underestimation in `dale_chall_readability_score_v2`,
   `gunning_fog`, and `spache_readability`.
9. **Prior-work link (SEANCE 1.2.0):** SenticNet 4-gram dead-code impossibility.
-/

namespace LingVerify

open Finset

/-! ## 1. Dispersion: Gries's DP Sharp Upper Bound -/

/-- Deviation of proportions (Gries 2008): `DP = (1/2) Σ |v_i - s_i|`. -/
noncomputable def DP {ι : Type*} (parts : Finset ι) (s v : ι → ℝ) : ℝ :=
  (∑ i ∈ parts, |v i - s i|) / 2

private lemma abs_sub_eq_two_pos_sub (a : ℝ) :
    |a| = 2 * max a 0 - a := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

/-- Equivalent positive-excess form: `DP = Σ max (v_i - s_i) 0`. -/
theorem DP_eq_sum_pos_diff {ι : Type*} (parts : Finset ι) (s v : ι → ℝ)
    (hs1 : ∑ i ∈ parts, s i = 1) (hv1 : ∑ i ∈ parts, v i = 1) :
    DP parts s v = ∑ i ∈ parts, max (v i - s i) 0 := by
  unfold DP
  have h1 : ∑ i ∈ parts, |v i - s i| =
      ∑ i ∈ parts, (2 * max (v i - s i) 0 - (v i - s i)) := by
    refine sum_congr rfl ?_
    intro i _
    exact abs_sub_eq_two_pos_sub (v i - s i)
  rw [h1, sum_sub_distrib, ← mul_sum, sum_sub_distrib, hv1, hs1]
  ring

/-- **Theorem 1 (Sharp Upper Bound for Gries's DP):**
    If every corpus part has share `s_i ≥ m ≥ 0`, then `DP ≤ 1 - m`. -/
theorem DP_le_one_sub_min {ι : Type*} (parts : Finset ι)
    (s v : ι → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hs_min : ∀ i ∈ parts, m ≤ s i)
    (hv_nonneg : ∀ i ∈ parts, 0 ≤ v i)
    (hs1 : ∑ i ∈ parts, s i = 1) (hv1 : ∑ i ∈ parts, v i = 1) :
    DP parts s v ≤ 1 - m := by
  classical
  rw [DP_eq_sum_pos_diff parts s v hs1 hv1]
  let P := parts.filter (fun i => s i < v i)
  have hP_sub : P ⊆ parts := filter_subset _ _
  have hsum_eq : ∑ i ∈ parts, max (v i - s i) 0 = ∑ i ∈ P, (v i - s i) := by
    rw [← sum_filter_add_sum_filter_not parts (fun i => s i < v i)]
    have hpos : ∑ i ∈ P, max (v i - s i) 0 = ∑ i ∈ P, (v i - s i) := by
      refine sum_congr rfl fun i hi => ?_
      have hlt : s i < v i := (mem_filter.mp hi).2
      exact max_eq_left (by linarith)
    have hzero : ∑ i ∈ parts.filter (fun i => ¬ s i < v i), max (v i - s i) 0 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hge : v i ≤ s i := not_lt.mp (mem_filter.mp hi).2
      exact max_eq_right (by linarith)
    rw [hpos, hzero, add_zero]
  rw [hsum_eq, sum_sub_distrib]
  by_cases hP_empty : P = ∅
  · rw [hP_empty, sum_empty, sum_empty, sub_zero]
    linarith
  · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hP_empty
    have hv_le : ∑ i ∈ P, v i ≤ 1 := by
      calc ∑ i ∈ P, v i ≤ ∑ i ∈ parts, v i :=
            sum_le_sum_of_subset_of_nonneg hP_sub fun i hi _ => hv_nonneg i hi
        _ = 1 := hv1
    have hs_ge : m ≤ ∑ i ∈ P, s i := by
      calc m ≤ s i0 := hs_min i0 (hP_sub hi0)
        _ = ∑ i ∈ ({i0} : Finset ι), s i := by simp
        _ ≤ ∑ i ∈ P, s i :=
            sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hi0)
              fun i hi _ => le_trans hm (hs_min i (hP_sub hi))
    linarith

/-- On a 2-equal-part corpus, the sharp ceiling `1/2` is attained. -/
theorem DP_two_equal_parts_max :
    (|(1 : ℝ) - 1 / 2| + |0 - 1 / 2|) / 2 = 1 / 2 := by
  norm_num

/-! ## 2. Three-Way Maas Schism (`quanteda` vs. `taaled` vs. `LexicalRichness`) -/

/-- Maas's `a²` with natural log (`LexicalRichness 0.5.1`). -/
noncomputable def maasLn (N V : ℝ) : ℝ :=
  (Real.log N - Real.log V) / (Real.log N) ^ 2

/-- Maas's `a²` with base-10 log (`taaled 0.32`, `lexical-diversity 0.1.1`). -/
noncomputable def maasLog10 (N V : ℝ) : ℝ :=
  (Real.logb 10 N - Real.logb 10 V) / (Real.logb 10 N) ^ 2

/-- Maas's `a = √(a²)` with base-10 log (`quanteda.textstats 0.97.2`). -/
noncomputable def maasQuanteda (N V : ℝ) : ℝ :=
  Real.sqrt (maasLog10 N V)

/-- **Theorem 2a:** `taaled`'s Maas equals `ln(10) · LexicalRichness.Maas` for all `N > 1`. -/
theorem maas_taaled_eq_ln10_mul_lr (N V : ℝ) (hN : 1 < N) :
    maasLog10 N V = Real.log 10 * maasLn N V := by
  unfold maasLog10 maasLn Real.logb
  have hlog10 : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlogN : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  field_simp

/-- **Theorem 2b:** `quanteda`'s Maas equals `√(ln(10) · LexicalRichness.Maas)` for all `N > 1`. -/
theorem maas_three_way_exact (N V : ℝ) (hN : 1 < N) :
    maasQuanteda N V = Real.sqrt (Real.log 10 * maasLn N V) := by
  unfold maasQuanteda
  rw [maas_taaled_eq_ln10_mul_lr N V hN]

/-! ## 3. Yule's K–I Reciprocal Identity (`quanteda.textstats` & `LexicalRichness`) -/

/-- Yule's K (Yule 1944; Tweedie & Baayen 1998): `K = 10⁴ (M₂ - N) / N²`. -/
noncomputable def yuleK (N M2 : ℝ) : ℝ := 10000 * (M2 - N) / N ^ 2

/-- True reciprocal Yule's I (Oakes 1998): `I = N² / (M₂ - N) = 10⁴ / K`. -/
noncomputable def yuleITrue (N M2 : ℝ) : ℝ := N ^ 2 / (M2 - N)

/-- Formula implemented by both `quanteda.textstats 0.97.2` and `LexicalRichness 0.5.1`:
    substitutes `M₁ := V` (`n_types`) for `N` (`n_tokens`). -/
noncomputable def yuleIImpl (V M2 : ℝ) : ℝ := V ^ 2 / (M2 - V)

/-- **Theorem 3a:** True Yule's K and I satisfy `K * I = 10⁴`. -/
theorem yule_k_times_true_i (N M2 : ℝ) (hN : 0 < N) (hM2 : N < M2) :
    yuleK N M2 * yuleITrue N M2 = 10000 := by
  unfold yuleK yuleITrue
  have h1 : N ≠ 0 := ne_of_gt hN
  have h2 : M2 - N ≠ 0 := ne_of_gt (by linarith)
  field_simp

/-- **Theorem 3b:** Substituting `V` for `N` strictly underestimates Yule's I whenever any
    word repeats (`V < N < M₂`). -/
theorem yulei_impl_strictly_lt_true (V N M2 : ℝ)
    (hV : 0 < V) (hrep : V < N) (hM2 : N < M2) :
    yuleIImpl V M2 < yuleITrue N M2 := by
  unfold yuleIImpl yuleITrue
  have hden1 : 0 < M2 - N := by linarith
  have hV2 : V ^ 2 < N ^ 2 := by nlinarith
  have hstep1 : V ^ 2 / (M2 - V) < V ^ 2 / (M2 - N) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hV) hden1 (by linarith)
  have hstep2 : V ^ 2 / (M2 - N) < N ^ 2 / (M2 - N) :=
    div_lt_div_of_pos_right hV2 hden1
  linarith

/-- **Theorem 3c:** When every word occurs twice (`N = 2V`, `M₂ = 4V`), `K * I_impl = 10⁴ / 6`
    (only `16.67%` of the canonical `10,000`). -/
theorem yule_ki_double_freq_one_sixth (V : ℝ) (hV : 0 < V) :
    yuleK (2 * V) (4 * V) * yuleIImpl V (4 * V) = 10000 / 6 := by
  unfold yuleK yuleIImpl
  have hVne : V ≠ 0 := ne_of_gt hV
  field_simp
  ring

/-! ## 4. `taaled 0.32` / `lexical-diversity 0.1.1` Lexical Diversity Bugs -/

/-- Faithful model of `safe_divide`. -/
def safeDivide (num den : ℚ) : ℚ :=
  if den = 0 then 0 else num / den

/-- Faithful model of `taaled` / `lexical-diversity` trailing partial-factor formula. -/
def taaledPartialFactor (ttr : ℚ) : ℚ :=
  safeDivide (1 - ttr) (1 - 72 / 100)

/-- **Theorem 4a (MTLD Max-Diversity Collapse):** Any text with all unique words (`TTR = 1`)
    yields `MTLD = 0`. -/
theorem taaled_mtld_max_diversity_is_zero (n : ℕ) :
    safeDivide (n : ℚ) (taaledPartialFactor 1) = 0 := by
  unfold taaledPartialFactor safeDivide
  norm_num

/-- **Theorem 4b (MTLD Partial-Factor > 3 Blowup):** A 9-word repetitive text (`TTR = 1/9`)
    yields a single "partial" factor of `200/63 > 3` and `MTLD = 567/200 = 2.835`. -/
theorem taaled_mtld_partial_factor_gt_three :
    taaledPartialFactor (1 / 9) = 200 / 63 ∧
    taaledPartialFactor (1 / 9) > 3 ∧
    safeDivide 9 (taaledPartialFactor (1 / 9)) = 567 / 200 := by
  unfold taaledPartialFactor safeDivide
  norm_num

/-- Faithful model of `lexical-diversity 0.1.1` / `TAALED 1.4.1` `mtld_ma_bid`:
    the outer parameter `_minParam` is never passed to the inner helper (hardcoded to `10`). -/
def mtldMaBidModel (inner : ℕ → ℚ) (_minParam : ℕ) : ℚ :=
  (inner 10 + inner 10) / 2

/-- **Theorem 4c (`mtld_ma_bid` Parameter Non-Sensitivity):** Changing `min` has zero effect. -/
theorem taaled_mtld_ma_bid_ignores_min (inner : ℕ → ℚ) (m1 m2 : ℕ) :
    mtldMaBidModel inner m1 = mtldMaBidModel inner m2 := by
  rfl

/-- Faithful model of `hdd`'s hypergeometric denominator `choose(N, 42)` and zero-division guard. -/
def hddTerm (N freq : ℕ) : ℚ :=
  if Nat.choose N 42 = 0 then 0
  else (1 - (Nat.choose (N - freq) 42 : ℚ) / (Nat.choose N 42 : ℚ)) / 42

/-- **Theorem 4d (HD-D Silent Zero Collapse for Texts < 42 Tokens):**
    Whenever `N < 42`, `choose(N, 42) = 0`, so every type's HD-D contribution is `0`. -/
theorem taaled_hdd_short_text_zero (N freq : ℕ) (hshort : N < 42) :
    hddTerm N freq = 0 := by
  unfold hddTerm
  rw [Nat.choose_eq_zero_of_lt hshort]
  simp

/-! ## 5. `LexicalRichness 0.5.1` MSTTR Exact-Multiple Deletion -/

/-- Model of `LexicalRichness.msttr(discard=True)` on a 2-segment exact-multiple essay. -/
def lrMsttrTwoSegments (ttr₁ _ttr₂ : ℚ) : ℚ := ttr₁

/-- True MSTTR averages both full segments. -/
def trueMsttrTwoSegments (ttr₁ ttr₂ : ℚ) : ℚ := (ttr₁ + ttr₂) / 2

/-- **Theorem 5 (`LexicalRichness.msttr` Second-Half Blindness):**
    Two exact-multiple essays with identical first half and distinct second halves receive
    identical `LexicalRichness.msttr` scores while true MSTTR differs by `(ttr₂ - ttr₂') / 2`. -/
theorem lr_msttr_ignores_second_half (ttr₁ ttr₂ ttr₂' : ℚ) :
    lrMsttrTwoSegments ttr₁ ttr₂ = lrMsttrTwoSegments ttr₁ ttr₂' ∧
    trueMsttrTwoSegments ttr₁ ttr₂ - trueMsttrTwoSegments ttr₁ ttr₂' = (ttr₂ - ttr₂') / 2 := by
  unfold lrMsttrTwoSegments trueMsttrTwoSegments
  exact ⟨rfl, by ring⟩

/-! ## 6. `quanteda.textstats 0.97.2` Corpus-Level Leakage in MATTR / MSTTR -/

/-- Effective window chosen by `quanteda.textstats` (`compute_mattr` line 420 /
    `compute_msttr` line 444): resets `w` to the minimum length across the entire corpus. -/
def quantedaEffWindow (requested : ℕ) (corpusMinLen : ℕ) : ℕ :=
  min requested corpusMinLen

/-- TTR of a window of length `w` on the repeating 2-word document `["a", "b", "a", "b", ...]`:
    for any `w ≥ 2`, there are 2 unique types so `TTR(w) = 2 / w`. -/
def alternatingWindowTTR (w : ℕ) : ℚ := 2 / (w : ℚ)

/-- **Theorem 6 (`quanteda.textstats` Violates Document-Level Independence):**
    On a 100-word alternating text, `MATTR(w=50)` equals `2/50 = 1/25`. Appending ONE
    unrelated 10-word document resets the corpus window to `10`, silently jumping the
    100-word document's MATTR 5× to `2/10 = 1/5`! -/
theorem quanteda_mattr_violates_doc_independence :
    let wClean := quantedaEffWindow 50 100
    let wPolluted := quantedaEffWindow 50 (min 100 10)
    alternatingWindowTTR wClean = 1 / 25 ∧
    alternatingWindowTTR wPolluted = 1 / 5 ∧
    alternatingWindowTTR wClean ≠ alternatingWindowTTR wPolluted := by
  dsimp only [quantedaEffWindow, alternatingWindowTTR]
  norm_num

/-! ## 7. `corpus-toolkit 0.32` Collocation & Association Bugs -/

/-- True window-based PMI (Church & Hanks 1990; Evert 2009) with window span `S = left + right`. -/
noncomputable def miWindow (obs ft fc N S : ℝ) : ℝ :=
  Real.logb 2 (obs / ((S * ft * fc) / N))

/-- `corpus-toolkit 0.32` `collocator()` MI (omits span `S`). -/
noncomputable def miCorpusToolkit (obs ft fc N : ℝ) : ℝ :=
  Real.logb 2 (obs / ((ft * fc) / N))

/-- **Theorem 7a (Exact `+log₂(S)` MI Inflation):** -/
theorem corpus_toolkit_mi_exact_bias (obs ft fc N S : ℝ)
    (hobs : 0 < obs) (hft : 0 < ft) (hfc : 0 < fc) (hN : 0 < N) (hS : 0 < S) :
    miCorpusToolkit obs ft fc N - miWindow obs ft fc N S = Real.logb 2 S := by
  unfold miCorpusToolkit miWindow
  have h1 : 0 < obs / ((ft * fc) / N) := by positivity
  have h2 : 0 < obs / ((S * ft * fc) / N) := by positivity
  have hdiv : (obs / ((ft * fc) / N)) / (obs / ((S * ft * fc) / N)) = S := by
    field_simp
  rw [← Real.logb_div (ne_of_gt h1) (ne_of_gt h2), hdiv]

/-- **Theorem 7b:** At default `left = 4, right = 4` (`S = 8`), MI is inflated by exact `+3`. -/
theorem corpus_toolkit_mi_default_bias_three (obs ft fc N : ℝ)
    (hobs : 0 < obs) (hft : 0 < ft) (hfc : 0 < fc) (hN : 0 < N) :
    miCorpusToolkit obs ft fc N - miWindow obs ft fc N 8 = 3 := by
  rw [corpus_toolkit_mi_exact_bias obs ft fc N 8 hobs hft hfc hN (by norm_num)]
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Faithful model of `corpus-toolkit 0.32` `soa()` T-score (flips negative T positive). -/
noncomputable def soaTScore (obs exp : ℝ) : ℝ :=
  let t := (obs - exp) / Real.sqrt obs
  if t < 0 then -t else t

/-- **Theorem 7c (Anti-Collocation Sign-Flip):** Every repelled bigram (`obs < exp`) receives
    a strictly positive T-score. -/
theorem soa_tscore_flips_repulsion_positive (obs exp : ℝ)
    (hobs : 0 < obs) (hrep : obs < exp) :
    0 < soaTScore obs exp := by
  unfold soaTScore
  have hsqrt : 0 < Real.sqrt obs := Real.sqrt_pos.mpr hobs
  have hneg : (obs - exp) / Real.sqrt obs < 0 := div_neg_of_neg_of_pos (by linarith) hsqrt
  simp [hneg]

/-- Intended `soa()` range filter keeps bigrams with `range ≥ cutoff`; `corpus-toolkit 0.32`
    line 611 writes `if range > cutoff: continue`, keeping only `range ≤ cutoff`. -/
def soaKeepSpec (r cutoff : ℕ) : Bool := decide (cutoff ≤ r)
def soaKeepBuggy (r cutoff : ℕ) : Bool := decide (¬ (cutoff < r))

/-- **Theorem 7d (Inverted `range_cutoff`):** Every bigram strictly exceeding `cutoff`
    (`r > cutoff`) is kept by the spec but deleted by `corpus-toolkit 0.32`. -/
theorem soa_range_cutoff_drops_all_common (r cutoff : ℕ) (h : cutoff < r) :
    soaKeepSpec r cutoff = true ∧ soaKeepBuggy r cutoff = false := by
  unfold soaKeepSpec soaKeepBuggy
  simp [Nat.le_of_lt h, h]

/-! ## 8. `textstat 0.7.13` Readability Underestimation Theorems -/

/-- Dale-Chall (1948) formula. -/
noncomputable def daleChall (H W ASL : ℝ) : ℝ :=
  if 100 * H / W > 5 then
    0.1579 * (100 * H / W) + 0.0496 * ASL + 3.6365
  else
    0.1579 * (100 * H / W) + 0.0496 * ASL

/-- **Theorem 8a (`dale_chall_readability_score_v2` Underestimation):**
    Dropping 1-syllable hard words (`H_v2 ≤ H_spec`) guarantees `v2 ≤ spec` on every text. -/
theorem textstat_dale_chall_v2_le_spec (H_v2 H_spec W ASL : ℝ)
    (hW : 0 < W) (hH : H_v2 ≤ H_spec) :
    daleChall H_v2 W ASL ≤ daleChall H_spec W ASL := by
  unfold daleChall
  have hpdw : 100 * H_v2 / W ≤ 100 * H_spec / W :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hW)
  split_ifs with h1 h2
  · linarith
  · exfalso; linarith
  · linarith
  · linarith

/-- Gunning Fog (1952) formula. -/
noncomputable def gunningFog (C W ASL : ℝ) : ℝ :=
  0.4 * (ASL + 100 * C / W)

/-- **Theorem 8b (`gunning_fog` Underestimation):**
    Subtracting Dale-Chall easy words (`C_ts < C_spec`) strictly underestimates Gunning Fog. -/
theorem textstat_gunning_fog_lt_spec (C_ts C_spec W ASL : ℝ)
    (hW : 0 < W) (hC : C_ts < C_spec) :
    gunningFog C_ts W ASL < gunningFog C_spec W ASL := by
  unfold gunningFog
  have hdiv : 100 * C_ts / W < 100 * C_spec / W :=
    div_lt_div_of_pos_right (by linarith) hW
  linarith

/-- Spache (1953) formula: `0.141 * ASL + 0.086 * (100 * H / W) + 0.839`. -/
noncomputable def spache1953 (H W ASL : ℝ) : ℝ :=
  0.141 * ASL + 0.086 * (100 * H / W) + 0.839

/-- **Theorem 8c (`spache_readability` Underestimation):**
    Whenever the larger Dale-Chall easy-word list plus 2-syllable filter marks fewer hard
    words than the Spache list (`H_ts < H_spache`), `textstat` strictly underestimates Spache. -/
theorem textstat_spache_lt_spec (H_ts H_spache W ASL : ℝ)
    (hW : 0 < W) (hH : H_ts < H_spache) :
    spache1953 H_ts W ASL < spache1953 H_spache W ASL := by
  unfold spache1953
  have hdiv : 100 * H_ts / W < 100 * H_spache / W :=
    div_lt_div_of_pos_right (by linarith) hW
  linarith

/-! ## 9. Prior-Work Link: SEANCE 1.2.0 SenticNet 4-gram Dead-Code Impossibility -/

/-- Faithful model of SEANCE 1.2.0's buggy 4-gram slice `in_text[pos : pos + 3]`. -/
def seance4gramSlice (doc : List String) (pos : ℕ) : List String :=
  (doc.drop pos).take 3

/-- **Theorem 9a:** No 4-word concept can ever match SEANCE's 4-gram slice. -/
theorem seance_4gram_never_matches (doc concept : List String) (pos : ℕ)
    (h4 : concept.length = 4) :
    seance4gramSlice doc pos ≠ concept := by
  intro heq
  have hlen : (seance4gramSlice doc pos).length ≤ 3 := by
    unfold seance4gramSlice
    exact List.length_take_le 3 (doc.drop pos)
  rw [heq, h4] at hlen
  omega

/-- **Theorem 9b:** Total SEANCE 4-gram match count over any document is provably `0`. -/
theorem seance_4gram_count_zero (doc concept : List String) (h4 : concept.length = 4) :
    ((List.range doc.length).filter
      (fun pos => seance4gramSlice doc pos == concept)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro pos _
  simp [seance_4gram_never_matches doc concept pos h4]

end LingVerify
