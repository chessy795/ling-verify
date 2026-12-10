import Mathlib

/-!
# Applied-Linguistics Measurement Specifications & Tool-Audit Proofs (Trial)

Kernel-checked Lean 4 theorems formalizing published applied-linguistics formulas
and proving exact spec-vs-implementation divergences across four independent
open-source toolkits:

1. **Gries's DP** (Gries 2008, 2020): sharp upper bound `DP ≤ 1 - min s_i`.
2. **SEANCE 1.2.0** (Crossley et al. 2017): SenticNet 4-gram dead-code impossibility.
3. **TAALED 1.4.1 / `lexical-diversity` 0.1.1** (Kyle): MTLD max-diversity collapse
   to `0` and trailing partial-factor `> 3` blowup.
4. **`corpus_toolkit`** (Kyle): exact `+log₂(S)` (`+3` bits) MI inflation in
   `collocator()` and anti-collocation sign-flip in `soa()`.
5. **`LexicalRichness` 0.5.1** (Shen) vs. **TAALED**:
   - Exact `ln(10)` multiplier between `TAALED.maas` (`log10`) and `LexicalRichness.Maas` (`ln`).
   - Unconditional last-segment deletion in `msttr(discard=True)` on exact multiples of window size.
   - Systematic underestimation in `yulei` (`M₂ - V` denominator vs. true `M₂ - N`).
6. **`textstat` 0.7.13** (Bansal & Aggarwal): systematic underestimation in
   `dale_chall_readability_score_v2` (dropping 1-syllable hard words) and
   `gunning_fog` (filtering out Dale-Chall easy words).
-/

namespace AppliedLingTrial

open Finset

/-! ## 1. Gries's DP: Sharp Upper Bound (`1 - min s_i`) -/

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

/-- On a 2-equal-part corpus (`s = (1/2, 1/2)`), the sharp ceiling `1/2` is attained. -/
theorem DP_two_equal_parts_max :
    (|(1 : ℝ) - 1 / 2| + |0 - 1 / 2|) / 2 = 1 / 2 := by
  norm_num

/-! ## 2. SEANCE 1.2.0 SenticNet 4-gram Impossibility -/

/-- Faithful model of SEANCE 1.2.0's buggy 4-gram slice `in_text[pos : pos + 3]`. -/
def seance4gramSlice (doc : List String) (pos : ℕ) : List String :=
  (doc.drop pos).take 3

/-- **Theorem 2 (SEANCE 4-gram Dead-Code Impossibility):**
    No 4-word concept can ever match SEANCE's 4-gram slice at any position in any document. -/
theorem seance_4gram_never_matches (doc concept : List String) (pos : ℕ)
    (h4 : concept.length = 4) :
    seance4gramSlice doc pos ≠ concept := by
  intro heq
  have hlen : (seance4gramSlice doc pos).length ≤ 3 := by
    unfold seance4gramSlice
    exact List.length_take_le 3 (doc.drop pos)
  rw [heq, h4] at hlen
  omega

/-- Counting SEANCE 4-gram matches over all positions in any document always yields `0`. -/
theorem seance_4gram_count_zero (doc concept : List String) (h4 : concept.length = 4) :
    ((List.range doc.length).filter
      (fun pos => seance4gramSlice doc pos == concept)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro pos _
  simp [seance_4gram_never_matches doc concept pos h4]

/-! ## 3. TAALED 1.4.1 / `lexical-diversity` 0.1.1 MTLD Bugs -/

/-- Faithful model of TAALED / `lexical-diversity`'s `safe_divide`. -/
def safeDivide (num den : ℚ) : ℚ :=
  if den = 0 then 0 else num / den

/-- Faithful model of TAALED / `lexical-diversity`'s final partial-factor formula. -/
def taaledPartialFactor (ttr : ℚ) : ℚ :=
  safeDivide (1 - ttr) (1 - 72 / 100)

/-- **Theorem 3a (TAALED MTLD Max-Diversity Collapse):**
    For any text with all unique words (`TTR = 1`), TAALED's single-pass MTLD returns `0`. -/
theorem taaled_mtld_max_diversity_is_zero (n : ℕ) :
    safeDivide (n : ℚ) (taaledPartialFactor 1) = 0 := by
  unfold taaledPartialFactor safeDivide
  norm_num

/-- **Theorem 3b (TAALED MTLD Partial-Factor > 3 Blowup):**
    A 9-word repetitive text (`TTR = 1/9`, below `min = 10`) produces a single
    "partial" factor of `200/63 > 3`, yielding `MTLD = 2.835 < 10`. -/
theorem taaled_mtld_partial_factor_gt_three :
    taaledPartialFactor (1 / 9) = 200 / 63 ∧
    taaledPartialFactor (1 / 9) > 3 ∧
    safeDivide 9 (taaledPartialFactor (1 / 9)) = 567 / 200 := by
  unfold taaledPartialFactor safeDivide
  norm_num

/-! ## 4. `corpus_toolkit` MI Inflation & Anti-Collocation Sign-Flip -/

/-- True window-based Pointwise Mutual Information (Church & Hanks 1990; Evert 2009). -/
noncomputable def miWindow (obs ft fc N S : ℝ) : ℝ :=
  Real.logb 2 (obs / ((S * ft * fc) / N))

/-- `corpus_toolkit`'s implemented `collocator()` MI (omits window span `S`). -/
noncomputable def miCorpusToolkit (obs ft fc N : ℝ) : ℝ :=
  Real.logb 2 (obs / ((ft * fc) / N))

/-- **Theorem 4a (Exact MI Inflation in `corpus_toolkit`):**
    For all positive counts and window span `S > 0`, `corpus_toolkit` inflates
    every MI score by exactly `log₂(S)` bits. -/
theorem corpus_toolkit_mi_exact_bias (obs ft fc N S : ℝ)
    (hobs : 0 < obs) (hft : 0 < ft) (hfc : 0 < fc) (hN : 0 < N) (hS : 0 < S) :
    miCorpusToolkit obs ft fc N - miWindow obs ft fc N S = Real.logb 2 S := by
  unfold miCorpusToolkit miWindow
  have h1 : 0 < obs / ((ft * fc) / N) := by positivity
  have h2 : 0 < obs / ((S * ft * fc) / N) := by positivity
  have hdiv : (obs / ((ft * fc) / N)) / (obs / ((S * ft * fc) / N)) = S := by
    field_simp
  rw [← Real.logb_div (ne_of_gt h1) (ne_of_gt h2), hdiv]

/-- With default `left = 4, right = 4` (`S = 8`), every MI score is inflated by `+3` bits. -/
theorem corpus_toolkit_mi_default_bias_three (obs ft fc N : ℝ)
    (hobs : 0 < obs) (hft : 0 < ft) (hfc : 0 < fc) (hN : 0 < N) :
    miCorpusToolkit obs ft fc N - miWindow obs ft fc N 8 = 3 := by
  rw [corpus_toolkit_mi_exact_bias obs ft fc N 8 hobs hft hfc hN (by norm_num)]
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Faithful model of `corpus_toolkit`'s `soa()` T-score (lines 633–636). -/
noncomputable def soaTScore (obs exp : ℝ) : ℝ :=
  let t := (obs - exp) / Real.sqrt obs
  if t < 0 then -t else t

/-- **Theorem 4b (`corpus_toolkit` `soa()` Anti-Collocation Sign-Flip):**
    Every repelled bigram (`obs < exp`) is reported with a strictly positive T-score. -/
theorem soa_tscore_flips_repulsion_positive (obs exp : ℝ)
    (hobs : 0 < obs) (hrep : obs < exp) :
    0 < soaTScore obs exp := by
  unfold soaTScore
  have hsqrt : 0 < Real.sqrt obs := Real.sqrt_pos.mpr hobs
  have hneg : (obs - exp) / Real.sqrt obs < 0 := div_neg_of_neg_of_pos (by linarith) hsqrt
  simp [hneg]

/-! ## 5. `LexicalRichness` 0.5.1 vs. `TAALED` 1.4.1 Divergences -/

/-- Maas's index using natural log (`ln`, as in Maas 1972 and `LexicalRichness` 0.5.1). -/
noncomputable def maasLn (N V : ℝ) : ℝ :=
  (Real.log N - Real.log V) / (Real.log N) ^ 2

/-- Maas's index using base-10 log (`log10`, as in `TAALED` 1.4.1 / `lexical-diversity` 0.1.1). -/
noncomputable def maasLog10 (N V : ℝ) : ℝ :=
  (Real.logb 10 N - Real.logb 10 V) / (Real.logb 10 N) ^ 2

/-- **Theorem 5a (Exact `ln(10)` Cross-Tool Disagreement on Maas's Index):**
    For EVERY text with `N > 1` tokens and `V > 0` types, `TAALED`'s Maas score is
    EXACTLY `ln(10) ≈ 2.3026` times `LexicalRichness`'s Maas score! -/
theorem maas_taaled_eq_ln10_mul_lr (N V : ℝ) (hN : 1 < N) :
    maasLog10 N V = Real.log 10 * maasLn N V := by
  unfold maasLog10 maasLn Real.logb
  have hlog10 : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlogN : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  field_simp

/-- Faithful model of `LexicalRichness.msttr(discard=True)` on a 2-segment exact-multiple essay:
    `del scores[-1]` unconditionally deletes the second full segment `ttr₂`. -/
def lrMsttrTwoSegments (ttr₁ _ttr₂ : ℚ) : ℚ := ttr₁

/-- True MSTTR on a 2-segment exact-multiple essay averages both full segments. -/
def trueMsttrTwoSegments (ttr₁ ttr₂ : ℚ) : ℚ := (ttr₁ + ttr₂) / 2

/-- **Theorem 5b (`LexicalRichness.msttr` Blindness to the Second Half of Exact-Multiple Texts):**
    Two essays with identical first half `ttr₁` and arbitrarily different second halves
    `ttr₂ ≠ ttr₂'` receive the EXACT SAME `LexicalRichness.msttr` score while their
    true MSTTR differs by `(ttr₂ - ttr₂') / 2`. -/
theorem lr_msttr_ignores_second_half (ttr₁ ttr₂ ttr₂' : ℚ) :
    lrMsttrTwoSegments ttr₁ ttr₂ = lrMsttrTwoSegments ttr₁ ttr₂' ∧
    trueMsttrTwoSegments ttr₁ ttr₂ - trueMsttrTwoSegments ttr₁ ttr₂' = (ttr₂ - ttr₂') / 2 := by
  unfold lrMsttrTwoSegments trueMsttrTwoSegments
  constructor
  · rfl
  · ring

/-- True reciprocal Yule's I (Yule 1944; Oakes 1998): `I = N² / (M₂ - N) = 10⁴ / K`. -/
noncomputable def yuleK (N M2 : ℝ) : ℝ := 10000 * (M2 - N) / N ^ 2

noncomputable def yuleITrue (N M2 : ℝ) : ℝ := N ^ 2 / (M2 - N)

/-- `quanteda.textstats` & `LexicalRichness` `yulei`: `V² / (M₂ - V)` (substitutes `V` for `N`). -/
noncomputable def yuleIImpl (V M2 : ℝ) : ℝ := V ^ 2 / (M2 - V)

/-- **Theorem 5c (Yule's K–I Reciprocal Identity vs. `quanteda` / `LexicalRichness`):**
    True Yule's I satisfies `K * I = 10⁴`, whereas both `quanteda.textstats` and
    `LexicalRichness` substitute `M₁ := V` (`n_types`) for `N` (`n_tokens`), strictly
    underestimating `I` and breaking `K * I = 10⁴` on every text with any repeated word (`V < N`). -/
theorem yule_k_times_true_i (N M2 : ℝ) (hN : 0 < N) (hM2 : N < M2) :
    yuleK N M2 * yuleITrue N M2 = 10000 := by
  unfold yuleK yuleITrue
  have h1 : N ≠ 0 := ne_of_gt hN
  have h2 : M2 - N ≠ 0 := ne_of_gt (by linarith)
  field_simp

theorem yulei_impl_strictly_lt_true (V N M2 : ℝ)
    (hV : 0 < V) (hrep : V < N) (hM2 : N < M2) :
    yuleIImpl V M2 < yuleITrue N M2 := by
  unfold yuleIImpl yuleITrue
  have hden1 : 0 < M2 - N := by linarith
  have hden2 : 0 < M2 - V := by linarith
  have hV2 : V ^ 2 < N ^ 2 := by nlinarith
  have hstep1 : V ^ 2 / (M2 - V) < V ^ 2 / (M2 - N) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hV) hden1 (by linarith)
  have hstep2 : V ^ 2 / (M2 - N) < N ^ 2 / (M2 - N) :=
    div_lt_div_of_pos_right hV2 hden1
  linarith

/-- **Theorem 5d (Three-Way Maas Disagreement: `quanteda` vs. `TAALED` vs. `LexicalRichness`):**
    `quanteda.textstats` computes `√(maasLog10)`, so its output equals `√(ln(10) · maasLn)`. -/
noncomputable def maasQuanteda (N V : ℝ) : ℝ :=
  Real.sqrt (maasLog10 N V)

theorem maas_three_way_exact (N V : ℝ) (hN : 1 < N) :
    maasQuanteda N V = Real.sqrt (Real.log 10 * maasLn N V) := by
  unfold maasQuanteda
  rw [maas_taaled_eq_ln10_mul_lr N V hN]

/-! ## 6. `textstat` 0.7.13 Readability Underestimation Theorems -/

/-- Dale-Chall score from difficult-word count `H`, total words `W`, and avg sentence length `ASL`. -/
noncomputable def daleChall (H W ASL : ℝ) : ℝ :=
  if 100 * H / W > 5 then
    0.1579 * (100 * H / W) + 0.0496 * ASL + 3.6365
  else
    0.1579 * (100 * H / W) + 0.0496 * ASL

/-- **Theorem 6a (`textstat` `dale_chall_readability_score_v2` Systematic Underestimation):**
    Because `v2` silently inherits `syllable_threshold = 2` (dropping 1-syllable hard words),
    its hard-word count satisfies `H_v2 ≤ H_spec`, which guarantees
    `daleChall H_v2 W ASL ≤ daleChall H_spec W ASL` for EVERY text! -/
theorem textstat_dale_chall_v2_le_spec (H_v2 H_spec W ASL : ℝ)
    (hW : 0 < W) (hH : H_v2 ≤ H_spec) :
    daleChall H_v2 W ASL ≤ daleChall H_spec W ASL := by
  unfold daleChall
  have hpdw : 100 * H_v2 / W ≤ 100 * H_spec / W := by
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hW)
  split_ifs with h1 h2
  · linarith
  · exfalso; linarith
  · linarith
  · linarith

/-- Gunning Fog score (1952): `0.4 * (ASL + 100 * C / W)`. -/
noncomputable def gunningFog (C W ASL : ℝ) : ℝ :=
  0.4 * (ASL + 100 * C / W)

/-- **Theorem 6b (`textstat` `gunning_fog` Systematic Underestimation):**
    Because `textstat` removes Dale-Chall easy words from the 3+-syllable count,
    `C_textstat ≤ C_spec`, guaranteeing `gunningFog C_textstat W ASL ≤ gunningFog C_spec W ASL`
    (and strictly less whenever even one 3+-syllable Dale-Chall word like "important" appears). -/
theorem textstat_gunning_fog_lt_spec (C_ts C_spec W ASL : ℝ)
    (hW : 0 < W) (hC : C_ts < C_spec) :
    gunningFog C_ts W ASL < gunningFog C_spec W ASL := by
  unfold gunningFog
  have hdiv : 100 * C_ts / W < 100 * C_spec / W :=
    div_lt_div_of_pos_right (by linarith) hW
  linarith

end AppliedLingTrial
