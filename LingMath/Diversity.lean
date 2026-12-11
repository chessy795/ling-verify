/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.Diversity: Lexical diversity and frequency moments

A token list determines a vocabulary and a type–token ratio. Its frequency table
retains the information needed for Yule's characteristic and Simpson's concentration.
For a normalized table, Shannon perplexity and inverse Simpson concentration measure
effective vocabulary size. The final section compares logarithmic conventions for Maas.
-/

namespace LingMath.Diversity

open Finset

noncomputable section

variable {τ : Type*}

/-! ## Vocabulary size and length normalization -/

/-- The type–token ratio of a text, with the quotient taken in the reals. -/
def ttr [DecidableEq τ] (text : List τ) : ℝ := text.toFinset.card / (text.length : ℝ)

/-- In type–token analysis, every distinct type accounts for at least one token. -/
theorem types_le_tokens [DecidableEq τ] (text : List τ) : text.toFinset.card ≤ text.length :=
  List.toFinset_card_le text

/-- The type–token ratio of a nonempty text is strictly positive. -/
theorem ttr_pos [DecidableEq τ] (text : List τ) (h : text ≠ []) : 0 < ttr text :=
  div_pos (by exact_mod_cast card_pos.mpr ((List.toFinset_nonempty_iff text).2 h))
    (by exact_mod_cast List.length_pos_iff.mpr h)

/-- The type–token ratio is at most one for every text. -/
theorem ttr_le_one [DecidableEq τ] (text : List τ) : ttr text ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast types_le_tokens text) (Nat.cast_nonneg _)

/-- A nonempty text attains unit type–token ratio exactly when no token repeats. -/
theorem ttr_eq_one_iff_nodup [DecidableEq τ] (text : List τ) (h : text ≠ []) :
    ttr text = 1 ↔ text.Nodup := by
  have hN : (0 : ℝ) < text.length := by exact_mod_cast List.length_pos_iff.mpr h
  rw [ttr, div_eq_iff hN.ne', one_mul, Nat.cast_inj]
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (text : Multiset τ))

/-- Vocabulary growth under concatenation is bounded by the vocabulary of the added text. -/
theorem types_mono_append [DecidableEq τ] (text more : List τ) :
    text.toFinset.card ≤ (text ++ more).toFinset.card ∧
      (text ++ more).toFinset.card ≤ text.toFinset.card + more.toFinset.card := by
  rw [List.toFinset_append]
  exact ⟨card_le_card subset_union_left, card_union_le _ _⟩

/-- Herdan's logarithmic type–token coefficient. -/
def herdanC (N V : ℝ) : ℝ := Real.log V / Real.log N

/-- Guiraud's root type–token ratio. -/
def guiraudR (N V : ℝ) : ℝ := V / Real.sqrt N

/-- Dugast's Uber index with natural logarithms. -/
def dugastU (N V : ℝ) : ℝ := Real.log N ^ 2 / (Real.log N - Real.log V)

/-- Maas's squared parameter computed with natural logarithms. -/
def maasLn (N V : ℝ) : ℝ := (Real.log N - Real.log V) / Real.log N ^ 2

/-- Herdan's C lies in the unit interval for a vocabulary between one and the text length. -/
theorem herdanC_bounds {N V : ℝ} (hN : 1 < N) (hV : 1 ≤ V) (hVN : V ≤ N) :
    0 ≤ herdanC N V ∧ herdanC N V ≤ 1 :=
  ⟨div_nonneg (Real.log_nonneg hV) (Real.log_pos hN).le,
    (div_le_one (Real.log_pos hN)).2 (Real.log_le_log (by linarith) hVN)⟩

/-- Herdan's C attains one precisely when the vocabulary exhausts the tokens. -/
theorem herdanC_eq_one_iff {N V : ℝ} (hN : 1 < N) (hV : 0 < V) :
    V = N ↔ herdanC N V = 1 := by
  rw [herdanC, div_eq_iff (Real.log_pos hN).ne', one_mul]
  exact ⟨congrArg Real.log, Real.strictMonoOn_log.injOn hV (by exact zero_lt_one.trans hN)⟩

/-- At fixed length greater than one, Herdan's C strictly increases with positive type count. -/
theorem herdanC_strictMono_V {N : ℝ} (hN : 1 < N) :
    StrictMonoOn (herdanC N) (Set.Ioi 0) := fun _ hx _ _ hxy =>
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos hN)

/-- Guiraud's R ranges from zero to the square root of the token count. -/
theorem guiraudR_le_sqrt {N V : ℝ} (hN : 0 < N) (hV : 0 ≤ V) (hVN : V ≤ N) :
    0 ≤ guiraudR N V ∧ guiraudR N V ≤ Real.sqrt N := by
  refine ⟨div_nonneg hV (Real.sqrt_nonneg _), (div_le_iff₀ (Real.sqrt_pos.2 hN)).2 ?_⟩
  rwa [← sq, Real.sq_sqrt hN.le]

/-- Squaring Guiraud's R gives the ordinary type–token ratio times the type count. -/
theorem guiraudR_sq_eq {N : ℝ} (V : ℝ) (hN : 0 ≤ N) :
    guiraudR N V ^ 2 = V / N * V := by
  rw [guiraudR, div_pow, Real.sq_sqrt hN]
  ring

/-- Dugast's Uber index is at least log length when at least one type repeats. -/
theorem log_le_dugastU {N V : ℝ} (hV : 1 ≤ V) (hVN : V < N) :
    Real.log N ≤ dugastU N V := by
  have hd := Real.log_lt_log (zero_lt_one.trans_le hV) hVN
  apply (le_div_iff₀ (sub_pos.mpr hd)).2
  nlinarith [mul_nonneg (Real.log_nonneg (hV.trans hVN.le)) (Real.log_nonneg hV)]

/-- In the natural-log convention, Dugast's U is the reciprocal of Maas's index. -/
theorem dugastU_eq_inv_maas (N V : ℝ) : dugastU N V = 1 / maasLn N V := by
  simp [dugastU, maasLn]

/-! ## Frequency moments, Yule and Simpson -/

/-- Total token mass of a finite table of natural-number frequencies. -/
def tokenTotal (f : τ → ℕ) (types : Finset τ) : ℝ := ∑ w ∈ types, (f w : ℝ)

/-- Unnormalized second frequency moment of the vocabulary. -/
def moment2 (f : τ → ℕ) (types : Finset τ) : ℝ := ∑ w ∈ types, (f w : ℝ) ^ 2

/-- Yule's characteristic K with the conventional factor of ten thousand. -/
def yuleK (N M2 : ℝ) : ℝ := 10000 * ((M2 - N) / N ^ 2)

/-- Yule's reciprocal index I in the token-count convention. -/
def yuleI (N M2 : ℝ) : ℝ := N ^ 2 / (M2 - N)

/-- Simpson concentration for two independent draws with replacement. -/
def simpsonD (N M2 : ℝ) : ℝ := M2 / N ^ 2

/-- Simpson concentration for an ordered pair of distinct token positions. -/
def simpsonD_wor (N M2 : ℝ) : ℝ := (M2 - N) / (N * (N - 1))

variable (f : τ → ℕ) (types : Finset τ)

/-- In Yule's frequency table each observed count contributes at least itself to moment two. -/
theorem tokenTotal_le_moment2 : tokenTotal f types ≤ moment2 f types := by
  apply sum_le_sum
  intro w _
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (f w)

/-- Simpson's same-type ordered pairs are bounded by the number of all ordered token pairs. -/
theorem moment2_le_tokenTotal_sq : moment2 f types ≤ tokenTotal f types ^ 2 :=
  sum_sq_le_sq_sum_of_nonneg fun w _ => Nat.cast_nonneg (f w)

/-- Cauchy–Schwarz bounds squared token mass by vocabulary size times Yule's second moment. -/
theorem sq_tokenTotal_le_card_mul_moment2 :
    tokenTotal f types ^ 2 ≤ types.card * moment2 f types :=
  sq_sum_le_card_mul_sum_sq

/-- Yule's K (1944) is nonnegative for every frequency table. -/
theorem yuleK_nonneg : 0 ≤ yuleK (tokenTotal f types) (moment2 f types) :=
  mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.2 (tokenTotal_le_moment2 f types))
    (sq_nonneg _))

/-- Yule's K (1944) vanishes on an observed vocabulary exactly when every type is a hapax. -/
theorem yuleK_eq_zero_iff_all_hapax (hf : ∀ w ∈ types, 1 ≤ f w) (hN : 0 < tokenTotal f types) :
    yuleK (tokenTotal f types) (moment2 f types) = 0 ↔ ∀ w ∈ types, f w = 1 := by
  have hd (w : τ) (hw : w ∈ types) : 0 ≤ (f w : ℝ) ^ 2 - f w := by
    have hw' : (1 : ℝ) ≤ f w := by exact_mod_cast hf w hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') (Nat.cast_nonneg (α := ℝ) (f w))]
  simp only [yuleK, mul_eq_zero, div_eq_zero_iff, (sq_pos_of_pos hN).ne', or_false,
    OfNat.ofNat_ne_zero, false_or]
  rw [moment2, tokenTotal, ← sum_sub_distrib, sum_eq_zero_iff_of_nonneg hd]
  constructor
  · intro h w hw
    have hw' : (1 : ℝ) ≤ f w := by exact_mod_cast hf w hw
    have hz := h w hw
    exact_mod_cast (show (f w : ℝ) = 1 by nlinarith [sq_nonneg ((f w : ℝ) - 1)])
  · intro h w hw
    simp [h w hw]

/-- Yule's K (1944) has the finite-length ceiling attained by a one-type vocabulary. -/
theorem yuleK_lt_const (hN : 0 < tokenTotal f types) :
    yuleK (tokenTotal f types) (moment2 f types) ≤ 10000 * (1 - 1 / tokenTotal f types) := by
  unfold yuleK
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_iff₀ (sq_pos_of_pos hN)).2
  have h := moment2_le_tokenTotal_sq f types
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hN.le]

/-- Yule's K and I (1944) multiply to ten thousand when repeated tokens give positive excess. -/
theorem yuleK_mul_yuleI {N M2 : ℝ} (hN : 0 < N) (hM : N < M2) :
    yuleK N M2 * yuleI N M2 = 10000 := by
  unfold yuleK yuleI
  field_simp [hN.ne', (sub_pos.mpr hM).ne']

/-- Simpson's concentration is at least reciprocal vocabulary size for positive token mass. -/
theorem simpsonD_ge_inv_types (hN : 0 < tokenTotal f types) :
    1 / (types.card : ℝ) ≤ simpsonD (tokenTotal f types) (moment2 f types) := by
  have hc : types.Nonempty := by
    by_contra! he
    simp [he, tokenTotal] at hN
  have hV : (0 : ℝ) < types.card := by exact_mod_cast hc.card_pos
  apply (div_le_div_iff₀ hV (sq_pos_of_pos hN)).2
  simpa [mul_comm] using sq_tokenTotal_le_card_mul_moment2 f types

/-- Simpson's with-replacement concentration is at most one. -/
theorem simpsonD_le_one : simpsonD (tokenTotal f types) (moment2 f types) ≤ 1 :=
  div_le_one_of_le₀ (moment2_le_tokenTotal_sq f types) (sq_nonneg _)

/-- Yule's K (1944) is scaled Simpson concentration with the self-pair contribution removed. -/
theorem yuleK_eq_scaled_simpsonD_sub_inv (N M2 : ℝ) :
    yuleK N M2 = 10000 * (simpsonD N M2 - 1 / N) := by
  by_cases hN : N = 0
  · simp [hN, yuleK, simpsonD]
  · unfold yuleK simpsonD
    field_simp

/-! ## Entropy and effective vocabulary size -/

/-- Shannon entropy of a type distribution in nats. -/
def shannonH (p : τ → ℝ) (types : Finset τ) : ℝ := -∑ w ∈ types, p w * Real.log (p w)

/-- Shannon entropy in base-`b` units (bits at base two). -/
def shannonHb (b : ℝ) (p : τ → ℝ) (types : Finset τ) : ℝ := shannonH p types / Real.log b

/-- Pielou's evenness, normalized by the uniform entropy of the observed vocabulary. -/
def pielouJ (p : τ → ℝ) (types : Finset τ) : ℝ := shannonH p types / Real.log types.card

variable {p : τ → ℝ} {s : Finset τ}

/-- Shannon entropy (1948) is nonnegative for a positive type distribution of unit mass. -/
theorem shannonH_nonneg (hp : ∀ w ∈ s, 0 < p w) (hs : ∑ w ∈ s, p w = 1) :
    0 ≤ shannonH p s := by
  apply neg_nonneg.mpr
  refine sum_nonpos fun w hw => mul_nonpos_of_nonneg_of_nonpos (hp w hw).le ?_
  apply Real.log_nonpos (hp w hw).le
  exact (single_le_sum (fun i hi => (hp i hi).le) hw).trans_eq hs

/-- The Gibbs bound caps Shannon entropy (1948) by log vocabulary size. -/
theorem shannonH_le_log_card (hp : ∀ w ∈ s, 0 < p w) (hs : ∑ w ∈ s, p w = 1) :
    shannonH p s ≤ Real.log s.card := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun i hi => (hp i hi).le) hs
    (p := fun i => (p i)⁻¹) (fun i hi => inv_pos.mpr (hp i hi))
  have hcard : (∑ i ∈ s, p i * (p i)⁻¹) = (s.card : ℝ) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℝ) := sum_congr rfl fun i hi => mul_inv_cancel₀ (hp i hi).ne'
      _ = _ := by simp
  simpa only [smul_eq_mul, Real.log_inv, mul_neg, sum_neg_distrib, hcard, shannonH] using hj

/-- A uniform vocabulary attains Shannon's maximum entropy of log type count. -/
theorem shannonH_uniform (hne : s.Nonempty) (hp : ∀ w ∈ s, p w = 1 / (s.card : ℝ)) :
    shannonH p s = Real.log s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  unfold shannonH
  calc
    _ = -(∑ _w ∈ s, (s.card : ℝ)⁻¹ * Real.log (s.card : ℝ)⁻¹) := by
      congr 1
      exact sum_congr rfl fun w hw => by rw [hp w hw, one_div]
    _ = _ := by simp [Real.log_inv, hc]

/-- Shannon perplexity lies between one and vocabulary size, and Pielou evenness in [0,1].
At a singleton the totalized quotient defining evenness takes the value zero. -/
theorem perplexity_and_evenness_bounds (hp : ∀ w ∈ s, 0 < p w) (hs : ∑ w ∈ s, p w = 1)
    (hne : s.Nonempty) :
    (1 ≤ Real.exp (shannonH p s) ∧ Real.exp (shannonH p s) ≤ s.card) ∧
      (0 ≤ pielouJ p s ∧ pielouJ p s ≤ 1) := by
  have hlo := shannonH_nonneg hp hs
  have hhi := shannonH_le_log_card hp hs
  have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hne.card_pos
  have hl := Real.log_nonneg hc
  refine ⟨⟨Real.one_le_exp_iff.2 hlo, ?_⟩, div_nonneg hlo hl, div_le_one_of_le₀ hhi hl⟩
  exact (Real.exp_le_exp.mpr hhi).trans_eq (Real.exp_log (zero_lt_one.trans_le hc))

/-- Hill's order-two effective vocabulary (inverse Simpson) is at most Shannon perplexity. -/
theorem inv_simpson_le_perplexity (hp : ∀ w ∈ s, 0 < p w) (hs : ∑ w ∈ s, p w = 1)
    (hne : s.Nonempty) :
    1 / (∑ w ∈ s, p w ^ 2) ≤ Real.exp (shannonH p s) := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun i hi => (hp i hi).le) hs
    (p := p) (fun i hi => hp i hi)
  have hlog : -Real.log (∑ i ∈ s, p i ^ 2) ≤ shannonH p s := by
    simpa only [shannonH, smul_eq_mul, sq] using neg_le_neg hj
  have hpos := sum_pos (fun i hi => sq_pos_of_pos (hp i hi)) hne
  simpa only [Real.exp_neg, Real.exp_log hpos, one_div] using Real.exp_le_exp.mpr hlog

/-! ## Maas across logarithmic conventions -/

/-- Maas's index (the squared parameter in the square-root convention) at log base `b`. -/
def maas (b N V : ℝ) : ℝ := (Real.logb b N - Real.logb b V) / Real.logb b N ^ 2

/-- Maas's index is nonnegative whenever a positive vocabulary fits in its text. -/
theorem maas_nonneg {b N V : ℝ} (hb : 1 < b) (hV : 0 < V) (hVN : V ≤ N) :
    0 ≤ maas b N V :=
  div_nonneg (sub_nonneg.2 (Real.logb_le_logb_of_le hb hV hVN)) (sq_nonneg _)

/-- At fixed length, the single-type vocabulary supplies the upper bound for Maas's index. -/
theorem maas_le_inv_logb {b N V : ℝ} (hb : 1 < b) (hN : 1 < N) (hV : 1 ≤ V) :
    maas b N V ≤ 1 / Real.logb b N := by
  unfold maas
  rw [div_le_div_iff₀ (sq_pos_of_pos (Real.logb_pos hb hN)) (Real.logb_pos hb hN)]
  nlinarith [mul_nonneg (Real.logb_nonneg hb hV) (Real.logb_pos hb hN).le]

/-- Changing Maas's base multiplies every index by the same logarithmic conversion factor. -/
theorem maas_base_change {b₁ b₂ N : ℝ} (V : ℝ) (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (hN : 1 < N) :
    maas b₂ N V = Real.logb b₁ b₂ * maas b₁ N V := by
  unfold maas Real.logb
  field_simp [(Real.log_pos hb₁).ne', (Real.log_pos hb₂).ne', (Real.log_pos hN).ne']

/-- Maas rankings agree across log bases and are preserved by the square-root convention
when the first score is nonnegative. -/
theorem maas_rank_invariance {b₁ b₂ N₁ N₂ : ℝ} (V₁ V₂ : ℝ)
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (h₁ : 1 < N₁) (h₂ : 1 < N₂) :
    (maas b₁ N₁ V₁ < maas b₁ N₂ V₂ ↔ maas b₂ N₁ V₁ < maas b₂ N₂ V₂) ∧
      (0 ≤ maas b₁ N₁ V₁ →
        (Real.sqrt (maas b₁ N₁ V₁) < Real.sqrt (maas b₁ N₂ V₂) ↔
          maas b₁ N₁ V₁ < maas b₁ N₂ V₂)) := by
  refine ⟨?_, fun h => Real.sqrt_lt_sqrt_iff h⟩
  rw [maas_base_change V₁ hb₁ hb₂ h₁, maas_base_change V₂ hb₁ hb₂ h₂,
    mul_lt_mul_iff_right₀ (Real.logb_pos hb₁ hb₂)]

/-- At a fixed type–token ratio strictly between zero and one, Maas's index strictly
decreases as text length increases above one. -/
theorem maas_length_shrink_under_const_ttr {b q : ℝ} (hb : 1 < b) (hq : 0 < q) (hq' : q < 1) :
    StrictAntiOn (fun N => maas b N (q * N)) (Set.Ioi 1) := by
  intro N hN M _ hNM
  have hN' : 1 < N := hN
  have hM := hN'.trans hNM
  simp only [maas]
  rw [Real.logb_mul hq.ne' (zero_lt_one.trans hM).ne',
    Real.logb_mul hq.ne' (zero_lt_one.trans hN').ne']
  have cancel (x y : ℝ) : x - (y + x) = -y := by ring
  simp only [cancel]
  apply div_lt_div_of_pos_left (neg_pos.mpr (Real.logb_neg hb hq hq'))
    (sq_pos_of_pos (Real.logb_pos hb hN'))
  have h := Real.logb_lt_logb hb (zero_lt_one.trans hN') hNM
  have hpos := Real.logb_pos hb hN'
  exact pow_lt_pow_left₀ h hpos.le (by decide)

end

end LingMath.Diversity
