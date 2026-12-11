/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.RosettaStone: Conversions and measurement contracts

These identities specify how units, normalizations, annotator marginals, and
document boundaries affect quantitative linguistic measurements.
-/

namespace LingMath.RosettaStone

/-- Shannon entropy in logarithmic base `b` on a finite vocabulary. -/
noncomputable def shannonHb {τ : Type*} (b : ℝ) (p : τ → ℝ) (types : Finset τ) : ℝ :=
  -∑ w ∈ types, p w * Real.logb b (p w)

/-- Shannon (1948): entropy converts in either direction by the log of the source base
in the destination base. -/
theorem entropy_base_bridge {τ : Type*} {b₁ b₂ : ℝ} (p : τ → ℝ) (types : Finset τ)
    (h₁ : 1 < b₁) (h₂ : 1 < b₂) :
    shannonHb b₂ p types = Real.logb b₂ b₁ * shannonHb b₁ p types ∧
    shannonHb b₁ p types = Real.logb b₁ b₂ * shannonHb b₂ p types := by
  have convertBase (a b : ℝ) (hb : 1 < b) :
      shannonHb a p types = Real.logb a b * shannonHb b p types := by
    rw [shannonHb, shannonHb, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_left_comm, Real.mul_logb (by linarith) hb.ne' (by linarith)]
  exact ⟨convertBase _ _ h₁, convertBase _ _ h₂⟩

/-- Maas's squared vocabulary-growth parameter using natural logarithms. -/
noncomputable def maasLn (N V : ℝ) : ℝ := (Real.log N - Real.log V) / Real.log N ^ 2

/-- Maas's squared vocabulary-growth parameter using decimal logarithms. -/
noncomputable def maasLog10 (N V : ℝ) : ℝ :=
  (Real.logb 10 N - Real.logb 10 V) / Real.logb 10 N ^ 2

/-- Maas (1972): the decimal squared parameter is the natural-log parameter times `log 10`. -/
theorem maas_decimal_conversion {N : ℝ} (V : ℝ) (hN : 1 < N) :
    maasLog10 N V = Real.log 10 * maasLn N V := by
  unfold maasLog10 maasLn Real.logb
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  field_simp [hten.ne', (Real.log_pos hN).ne']

/-- Maas (1972): the natural-log, decimal and rooted decimal conventions induce the
same strict order, and squaring the rooted score recovers the scaled natural-log score. -/
theorem maas_all_three_bridge {N₁ V₁ N₂ V₂ : ℝ}
    (hN₁ : 1 < N₁) (hV₁ : 1 ≤ V₁) (hle₁ : V₁ ≤ N₁)
    (hN₂ : 1 < N₂) (hV₂ : 1 ≤ V₂) (hle₂ : V₂ ≤ N₂) :
    (Real.sqrt (maasLog10 N₁ V₁)) ^ 2 = Real.log 10 * maasLn N₁ V₁ ∧
    (Real.sqrt (maasLog10 N₂ V₂)) ^ 2 = Real.log 10 * maasLn N₂ V₂ ∧
    (maasLn N₁ V₁ < maasLn N₂ V₂ ↔ maasLog10 N₁ V₁ < maasLog10 N₂ V₂) ∧
    (maasLog10 N₁ V₁ < maasLog10 N₂ V₂ ↔
      Real.sqrt (maasLog10 N₁ V₁) < Real.sqrt (maasLog10 N₂ V₂)) := by
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have nonneg {N V : ℝ} (hv : 1 ≤ V) (hle : V ≤ N) : 0 ≤ Real.log 10 * maasLn N V :=
    mul_nonneg hten.le (div_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hv) hle))
      (sq_nonneg _))
  rw [maas_decimal_conversion _ hN₁, maas_decimal_conversion _ hN₂]
  exact ⟨Real.sq_sqrt (nonneg hV₁ hle₁), Real.sq_sqrt (nonneg hV₂ hle₂),
    (mul_lt_mul_iff_right₀ hten).symm, (Real.sqrt_lt_sqrt_iff (nonneg hV₁ hle₁)).symm⟩

/-- Yule (1944): substituting type count for the first moment in characteristic I gives an
exact attenuation factor relative to moment-based I, equivalently to the reciprocal of K. -/
theorem yule_moment_convention_bridge {V N M₂ : ℝ} (hV : 0 < V) (hVN : V < N) (hNM : N < M₂) :
    let K := 10000 * (M₂ - N) / N ^ 2
    let I := N ^ 2 / (M₂ - N)
    let IType := V ^ 2 / (M₂ - V)
    let ratio := (V / N) ^ 2 * (M₂ - N) / (M₂ - V)
    K * IType / 10000 = ratio ∧ IType / I = ratio ∧ ratio < 1 := by
  dsimp only
  have hN := hV.trans hVN
  have hd := sub_pos.mpr (hVN.trans hNM)
  have hr := (div_lt_one hN).mpr hVN
  have hs := (sq_lt_one_iff₀ (div_nonneg hV.le hN.le)).mpr hr
  refine ⟨?_, ?_, (div_lt_one hd).mpr ?_⟩
  · field_simp [hN.ne', hd.ne']
  · field_simp [hN.ne', hd.ne', (sub_pos.mpr hNM).ne']
  · exact (mul_lt_of_lt_one_left (sub_pos.mpr hNM) hs).trans (by linarith)

/-- Gries's normalized deviation of proportions with smallest part share `m`. -/
noncomputable def dpNorm (dp m : ℝ) : ℝ := dp / (1 - m)

/-- Gries (2008): equal minimum part shares below one preserve the strict ordering of DP. -/
theorem dispersion_norm_compatibility (dp₁ dp₂ : ℝ) {m₁ m₂ : ℝ} (hm : m₁ = m₂) (hlt : m₁ < 1) :
    dp₁ < dp₂ ↔ dpNorm dp₁ m₁ < dpNorm dp₂ m₂ := by
  subst m₂
  exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hlt)).symm

/-- Scott (1955), Cohen (1960), and Krippendorff (2011): for two coders rating the same
items, pooled marginals give π, separate marginals give κ, and sampling without replacement
from the pooled ratings gives α. The two conversion increments over π are nonnegative. -/
theorem agreement_rosetta_chain {τ : Type*} (cats : Finset τ) (p q : τ → ℝ)
    (observed N : ℝ) (ho : observed ≤ 1) (hN : 1 ≤ N)
    (he : (∑ i ∈ cats, ((p i + q i) / 2) ^ 2) < 1) :
    let pooled := ∑ i ∈ cats, ((p i + q i) / 2) ^ 2
    let separate := ∑ i ∈ cats, p i * q i
    let pi := 1 - (1 - observed) / (1 - pooled)
    let kappa := 1 - (1 - observed) / (1 - separate)
    let alpha := 1 - (1 - observed) / ((2 * N) / (2 * N - 1) * (1 - pooled))
    kappa = pi + (1 - pi) * (pooled - separate) / (1 - separate) ∧
      alpha = pi + (1 - pi) / (2 * N) ∧ pi ≤ kappa ∧ pi ≤ alpha := by
  intro pooled separate pi kappa alpha
  have hle : separate ≤ pooled := Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (p i - q i)]
  have hp : 0 < 1 - pooled := sub_pos.mpr he
  have hs : 0 < 1 - separate := sub_pos.mpr (hle.trans_lt he)
  have hn : 0 < 2 * N := by linarith
  have hpred : 0 < 2 * N - 1 := by linarith
  have hpi : 0 ≤ 1 - pi := by simpa [pi] using div_nonneg (sub_nonneg.mpr ho) hp.le
  have hk : kappa = pi + (1 - pi) * (pooled - separate) / (1 - separate) := by
    dsimp only [kappa, pi]
    field_simp [hp.ne', hs.ne']
    ring
  have ha : alpha = pi + (1 - pi) / (2 * N) := by
    dsimp only [alpha, pi]
    field_simp [hp.ne', hn.ne', hpred.ne']
    ring
  refine ⟨hk, ha, hk ▸ ?_, ha ▸ ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hpi (sub_nonneg.mpr hle)) hs.le)
  · exact le_add_of_nonneg_right (div_nonneg hpi hn.le)

/-- Church and Hanks (1990): dividing the joint-to-independent frequency ratio by the
window span subtracts exactly the logarithm of that span from PMI. -/
theorem pmi_window_bridge (b : ℝ) {joint left right span : ℝ}
    (hj : 0 < joint) (hl : 0 < left) (hr : 0 < right) (hs : 0 < span) :
    Real.logb b (joint / (left * right * span)) =
      Real.logb b (joint / (left * right)) - Real.logb b span := by
  rw [← div_div, Real.logb_div (div_pos hj (mul_pos hl hr)).ne' hs.ne']

/-- Document-local windowed lexical diversity: a metric of an indexed document retains its
value when any list of sibling documents is appended. -/
theorem window_lexdiv_doc_independence {α β : Type*} (f : List α → β)
    (corpus extra : List (List α)) (i : ℕ) (hi : i < corpus.length) :
    f ((corpus ++ extra)[i]'(by simp; omega)) = f corpus[i] := by
  rw [List.getElem_append_left hi]

/-- Number of distinct types divided by the number of tokens in one segment. -/
noncomputable def segmentTTR {α : Type*} [DecidableEq α] (doc : List α) : ℝ :=
  (doc.toFinset.card : ℝ) / doc.length

/-- TTR of the zero-indexed, width-`w` segment at position `i`. -/
noncomputable def segmentAtTTR {α : Type*} [DecidableEq α] (w i : ℕ) (doc : List α) : ℝ :=
  segmentTTR ((doc.drop (i * w)).take w)

/-- Mean TTR of all full, nonoverlapping segments of width `w`. -/
noncomputable def segmentedTTR {α : Type*} [DecidableEq α] (w : ℕ) (doc : List α) : ℝ :=
  (∑ i ∈ Finset.range (doc.length / w), segmentAtTTR w i doc) / (doc.length / w : ℕ)

/-- Segmented TTR: appending a full segment to exactly `k` full segments includes its TTR
in the sum and gives each of the resulting segments weight `1 / (k + 1)`. -/
theorem segmented_ttr_exact_multiple_conservation {α : Type*} [DecidableEq α]
    (doc last : List α) {k w : ℕ} (hw : 0 < w) (hd : doc.length = k * w) (hl : last.length = w) :
    segmentedTTR w (doc ++ last) =
      ((∑ i ∈ Finset.range k, segmentAtTTR w i doc) + segmentTTR last) / (k + 1 : ℕ) := by
  have count : (doc ++ last).length / w = k + 1 := by
    rw [List.length_append, hd, hl, ← Nat.succ_mul, Nat.mul_div_cancel _ hw]
  rw [segmentedTTR, count, Finset.sum_range_succ]
  have earlier (i : ℕ) (hi : i ∈ Finset.range k) :
      segmentAtTTR w i (doc ++ last) = segmentAtTTR w i doc := by
    have hbound := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [Nat.succ_mul, ← hd] at hbound
    rw [segmentAtTTR, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), segmentAtTTR]
  have finalSegment : segmentAtTTR w k (doc ++ last) = segmentTTR last := by
    rw [segmentAtTTR, ← hd, List.drop_append_length, ← hl, List.take_length]
  rw [Finset.sum_congr rfl earlier, finalSegment]

/-- Segmented TTR: changing the last complete segment changes the corpus score by its TTR
difference divided by the positive segment count, giving strict sensitivity to that segment. -/
theorem segmented_ttr_final_sensitivity {α : Type*} [DecidableEq α]
    (doc a b : List α) {k w : ℕ} (hw : 0 < w) (hd : doc.length = k * w)
    (ha : a.length = w) (hb : b.length = w) :
    segmentedTTR w (doc ++ b) - segmentedTTR w (doc ++ a) =
      (segmentTTR b - segmentTTR a) / (k + 1 : ℕ) ∧
    (segmentedTTR w (doc ++ a) < segmentedTTR w (doc ++ b) ↔ segmentTTR a < segmentTTR b) := by
  rw [segmented_ttr_exact_multiple_conservation doc a hw hd ha,
    segmented_ttr_exact_multiple_conservation doc b hw hd hb]
  constructor
  · ring
  · rw [div_lt_div_iff_of_pos_right (by positivity), add_lt_add_iff_left]

/-- HD-D sampling support: the number of equally likely samples is positive exactly when
the requested draw fits inside the corpus. -/
theorem hypergeometric_support_iff (N m : ℕ) : 0 < Nat.choose N m ↔ m ≤ N := by
  simpa only [Nat.pos_iff_ne_zero] using (Nat.choose_ne_zero_iff (n := N) (k := m))

/-- HD-D lexical diversity: a present type has positive inclusion probability in every
supported nonempty draw without replacement. -/
theorem hdd_hypergeometric_support {N freq m : ℕ} (hf : 1 ≤ freq) (hm : 1 ≤ m) (hle : m ≤ N) :
    0 < 1 - ((N - freq).choose m : ℝ) / N.choose m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hless : (n + 1 - freq).choose (j + 1) < (n + 1).choose (j + 1) := by
    have hmono := Nat.choose_le_choose (j + 1) (by omega : n + 1 - freq ≤ n)
    have hpos := Nat.choose_pos (by omega : j ≤ n)
    rw [Nat.choose_succ_succ]
    exact lt_of_le_of_lt hmono (lt_add_of_pos_left _ hpos)
  apply sub_pos.mpr ((div_lt_one ?_).mpr (by exact_mod_cast hless))
  exact_mod_cast Nat.choose_pos hle

/-- Dale–Chall readability: at fixed average sentence length and token count, increasing the
difficult-word count strictly increases the score by the indicated exact increment. -/
theorem readability_linear_monotone_in_difficult (a asl c : ℝ) {b W H₁ H₂ : ℝ}
    (hb : 0 < b) (hW : 0 < W) (hlt : H₁ < H₂) :
    let score := fun H ↦ a * asl + b * (100 * H / W) + c
    score H₁ < score H₂ ∧ score H₂ - score H₁ = 100 * b * (H₂ - H₁) / W := by
  intro score
  have diff : score H₂ - score H₁ = 100 * b * (H₂ - H₁) / W := by dsimp [score]; ring
  exact ⟨sub_pos.mp (diff ▸ div_pos (mul_pos (by positivity) (sub_pos.mpr hlt)) hW), diff⟩

/-- N-gram matching: if the slice width is below the target length, no document offset
(including the end offset) contributes a match. -/
theorem ngram_match_length_guard {α : Type*} [DecidableEq α] (doc target : List α)
    {m n : ℕ} (hlen : target.length = n) (hlt : m < n) :
    ((Finset.range (doc.length + 1)).filter
      (fun i ↦ (doc.drop i).take m = target)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i _ h
  have heq := congrArg List.length h
  simp only [List.length_take, hlen] at heq
  omega

end LingMath.RosettaStone
