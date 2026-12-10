/-
Corpus-linguistics invariants: a feasibility spike.
Each theorem is a fact that a corpus analysis silently relies on.
-/
import Mathlib

namespace CorpusLean

open Finset

/-! ### 1. Type–token ratio

A text has at most as many types as tokens, so TTR lies in [0, 1]. -/

/-- Number of distinct types never exceeds the number of tokens. -/
theorem types_le_tokens {α : Type*} [DecidableEq α] (text : List α) :
    text.toFinset.card ≤ text.length :=
  List.toFinset_card_le text

/-- The type–token ratio of a non-empty text is at most 1. -/
theorem ttr_le_one {α : Type*} [DecidableEq α] (text : List α) (h : text ≠ []) :
    (text.toFinset.card : ℚ) / text.length ≤ 1 := by
  have hpos : (0 : ℚ) < text.length := by
    exact_mod_cast List.length_pos_iff.mpr h
  rw [div_le_one hpos]
  exact_mod_cast types_le_tokens text

/-- Adding a token never lowers the type count, and raises it by at most one.
So raw type counts grow with length and cannot be compared across unequal texts. -/
theorem types_mono_append {α : Type*} [DecidableEq α] (text : List α) (w : α) :
    text.toFinset.card ≤ (text ++ [w]).toFinset.card ∧
      (text ++ [w]).toFinset.card ≤ text.toFinset.card + 1 := by
  have h : (text ++ [w]).toFinset = insert w text.toFinset := by
    ext x; simp
  rw [h]
  exact ⟨card_le_card (subset_insert _ _), card_insert_le _ _⟩

/-! ### 2. Dispersion (Gries's DP)

`DP = (1/2) Σ |v i − s i|`, where `s i` is the share of the corpus in part `i`
and `v i` is the share of the word's occurrences in part `i`. -/

/-- Deviation of proportions. -/
noncomputable def DP {ι : Type*} (parts : Finset ι) (s v : ι → ℝ) : ℝ :=
  (∑ i ∈ parts, |v i - s i|) / 2

/-- DP is never negative. -/
theorem DP_nonneg {ι : Type*} (parts : Finset ι) (s v : ι → ℝ) : 0 ≤ DP parts s v := by
  unfold DP
  exact div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (by norm_num)

/-- DP is at most 1 whenever both arguments are proportions that sum to 1. -/
theorem DP_le_one {ι : Type*} (parts : Finset ι) (s v : ι → ℝ)
    (hs : ∀ i ∈ parts, 0 ≤ s i) (hv : ∀ i ∈ parts, 0 ≤ v i)
    (hs1 : ∑ i ∈ parts, s i = 1) (hv1 : ∑ i ∈ parts, v i = 1) :
    DP parts s v ≤ 1 := by
  unfold DP
  have hterm : ∀ i ∈ parts, |v i - s i| ≤ v i + s i := by
    intro i hi
    rw [abs_le]
    constructor <;> linarith [hs i hi, hv i hi]
  have hsum : ∑ i ∈ parts, |v i - s i| ≤ 2 := by
    calc ∑ i ∈ parts, |v i - s i| ≤ ∑ i ∈ parts, (v i + s i) := sum_le_sum hterm
      _ = 2 := by rw [sum_add_distrib, hs1, hv1]; norm_num
  linarith

/-- DP is zero when the word is spread exactly as the corpus is. -/
theorem DP_eq_zero_of_even {ι : Type*} (parts : Finset ι) (s : ι → ℝ) : DP parts s s = 0 := by
  simp [DP]

/-! ### 3. Stratified comparison (Simpson's paradox)

If group A has the higher rate in every register, then any comparison that
applies the *same* register weights to both groups keeps that order.
A pooled comparison uses different weights per group, and can reverse it. -/

/-- Standardised rates preserve a within-stratum ordering. -/
theorem standardised_le {ι : Type*} (strata : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ strata, 0 ≤ w i) (hab : ∀ i ∈ strata, a i ≤ b i) :
    ∑ i ∈ strata, w i * a i ≤ ∑ i ∈ strata, w i * b i :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)

/-- A concrete reversal. Group A: 20 hits in 100 texts of register 1, 6 in 10 of register 2.
Group B: 1 in 10 of register 1, 50 in 100 of register 2.
A has the higher rate in both registers, yet B has the higher pooled rate. -/
theorem pooled_can_reverse :
    ((1 : ℚ) / 10 < 20 / 100 ∧ (50 : ℚ) / 100 < 6 / 10) ∧
      ((20 + 6 : ℚ) / (100 + 10) < (1 + 50) / (10 + 100)) := by
  norm_num

/-! ### 4. Coverage and list size

Coverage of a word list is the summed frequency of its members. A list that
contains another always covers at least as much, so lists of unequal size
cannot be compared fairly: the comparison has to hold the size equal. -/

/-- Coverage of a list over a frequency table. -/
def coverage {ω : Type*} (freq : ω → ℕ) (list : Finset ω) : ℕ := ∑ w ∈ list, freq w

/-- A superset list never covers less. -/
theorem coverage_mono {ω : Type*} (freq : ω → ℕ) {small big : Finset ω} (h : small ⊆ big) :
    coverage freq small ≤ coverage freq big :=
  sum_le_sum_of_subset h

/-- Coverage of a list never exceeds the corpus size, so the share is at most 1. -/
theorem coverage_le_total {ω : Type*} [Fintype ω] (freq : ω → ℕ) (list : Finset ω) :
    coverage freq list ≤ coverage freq univ :=
  coverage_mono freq (subset_univ list)

end CorpusLean
