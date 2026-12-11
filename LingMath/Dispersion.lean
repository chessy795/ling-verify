/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.Dispersion: Corpus partition dispersion

Gries's DP compares the distribution of a word with the distribution of corpus tokens.
The normalized score divides by the largest possible deviation for the given partition.
Juilland's D uses count variation in equal-sized parts. Carroll's D₂ uses the entropy
of the word's distribution across parts, with zero-probability terms contributing zero.
-/

namespace LingMath.Dispersion

noncomputable section

variable {ι κ : Type*} {parts : Finset ι} {s v : ι → ℝ} {m : ℝ}

/-- Gries's deviation of proportions, half the sum of absolute part-share discrepancies. -/
def DP (parts : Finset ι) (s v : ι → ℝ) : ℝ := (∑ i ∈ parts, |v i - s i|) / 2

/-- Gries (2008): deviation of proportions is nonnegative on every finite partition. -/
theorem DP_nonneg (parts : Finset ι) (s v : ι → ℝ) : 0 ≤ DP parts s v := by
  unfold DP
  positivity

/-- Gries (2008): DP vanishes exactly when every part receives its expected word share. -/
theorem DP_eq_zero_iff : DP parts s v = 0 ↔ ∀ i ∈ parts, v i = s i := by
  simp [DP, sub_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ parts) ↦ abs_nonneg (v i - s i))]

/-- Gries (2008): with equal total mass, DP equals the sum of positive excess shares. -/
theorem DP_eq_sum_pos_diff (ht : ∑ i ∈ parts, v i = ∑ i ∈ parts, s i) :
    DP parts s v = ∑ i ∈ parts, max (v i - s i) 0 := by
  have h (i : ι) : |v i - s i| = 2 * max (v i - s i) 0 - (v i - s i) := by
    rcases le_total (v i - s i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
  simp only [DP, h, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, sub_self, sub_zero]
  ring

/-- Gries (2020): a lower bound on part sizes gives the partition-specific DP ceiling. -/
theorem DP_le_one_sub_min (hm : 0 ≤ m) (hs : ∀ i ∈ parts, m ≤ s i)
    (hv : ∀ i ∈ parts, 0 ≤ v i) (hS : ∑ i ∈ parts, s i = 1) (hV : ∑ i ∈ parts, v i = 1) :
    DP parts s v ≤ 1 - m := by
  rw [DP_eq_sum_pos_diff (hV.trans hS.symm)]
  have h (i) (hi : i ∈ parts) : max (v i - s i) 0 ≤ (1 - m) * v i := by
    have hv₁ : v i ≤ 1 := hV ▸ Finset.single_le_sum hv hi
    have hs₁ : s i ≤ 1 := hS ▸ Finset.single_le_sum (fun j hj ↦ hm.trans (hs j hj)) hi
    apply max_le
    · linarith [mul_le_mul_of_nonneg_left hv₁ hm, hs i hi]
    · exact mul_nonneg (by linarith [hs i hi]) (hv i hi)
  simpa only [← Finset.mul_sum, hV, mul_one] using Finset.sum_le_sum h

/-- Gries (2008): the deviation between probability shares is at most one. -/
theorem DP_le_one (hs : ∀ i ∈ parts, 0 ≤ s i) (hv : ∀ i ∈ parts, 0 ≤ v i)
    (hS : ∑ i ∈ parts, s i = 1) (hV : ∑ i ∈ parts, v i = 1) : DP parts s v ≤ 1 := by
  simpa using DP_le_one_sub_min le_rfl hs hv hS hV

/-- Gries (2020): concentration in a part of share m gives DP exactly 1 − m.
Choosing a smallest part thus attains the partition ceiling. -/
theorem DP_attains_ceiling [DecidableEq ι] {i₀ : ι} (hi : i₀ ∈ parts) (hm : s i₀ = m)
    (hs : ∀ i ∈ parts, 0 ≤ s i) (hS : ∑ i ∈ parts, s i = 1) :
    DP parts s (fun i ↦ if i = i₀ then 1 else 0) = 1 - m := by
  have hs₁ : s i₀ ≤ 1 := hS ▸ Finset.single_le_sum hs hi
  rw [DP_eq_sum_pos_diff (by simp [hi, hS])]
  rw [Finset.sum_eq_single_of_mem i₀ hi]
  · simp [max_eq_left (sub_nonneg.mpr hs₁), hm.symm]
  · intro j hj hne
    simp [hne, hs j hj]

/-- Gries (2008): exchanging expected and observed shares preserves DP. -/
theorem DP_symm (parts : Finset ι) (s v : ι → ℝ) : DP parts s v = DP parts v s := by
  simp only [DP, abs_sub_comm (v _) (s _)]

/-- Gries (2008): DP between two profiles is bounded by their distances through a third. -/
theorem DP_triangle (parts : Finset ι) (s v u : ι → ℝ) :
    DP parts s u ≤ DP parts s v + DP parts v u := by
  have h := Finset.sum_le_sum (s := parts) (fun i _ ↦ abs_sub_le (u i) (v i) (s i))
  rw [Finset.sum_add_distrib] at h
  unfold DP
  linarith

/-- Gries (2008): bijectively relabeling corpus parts and both profiles preserves DP. -/
theorem DP_sum_equiv (e : ι ≃ κ) (parts : Finset ι) (s v : κ → ℝ) :
    DP (parts.map e.toEmbedding) s v = DP parts (s ∘ e) (v ∘ e) := by
  simp [DP, Finset.sum_map]

/-- Gries (2008): pooling distinct parts a and b under label a can only decrease DP. -/
theorem DP_merge_le [DecidableEq ι] (rest : Finset ι) (a b : ι) (s v : ι → ℝ)
    (hab : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest) :
    DP (insert a rest) (Function.update s a (s a + s b)) (Function.update v a (v a + v b)) ≤
      DP (insert a (insert b rest)) s v := by
  have hr : (∑ i ∈ rest, |Function.update v a (v a + v b) i -
      Function.update s a (s a + s b) i|) = ∑ i ∈ rest, |v i - s i| := by
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    simp [Function.update_of_ne hia]
  simp only [DP, Finset.sum_insert ha, Finset.sum_insert (show a ∉ insert b rest by simp [*]),
    Finset.sum_insert hb, Function.update_self, hr]
  have h := abs_add_le (v a - s a) (v b - s b)
  rw [show v a + v b - (s a + s b) = (v a - s a) + (v b - s b) by ring]
  linarith

/-- Gries's ceiling-normalized DP for a partition with minimum share m < 1. -/
def DP_norm (parts : Finset ι) (s v : ι → ℝ) (m : ℝ) : ℝ := DP parts s v / (1 - m)

/-- Gries (2020): dividing DP by the partition ceiling gives a score in the unit interval. -/
theorem DP_norm_bounds (hm : 0 ≤ m) (hm₁ : m < 1) (hs : ∀ i ∈ parts, m ≤ s i)
    (hv : ∀ i ∈ parts, 0 ≤ v i) (hS : ∑ i ∈ parts, s i = 1) (hV : ∑ i ∈ parts, v i = 1) :
    0 ≤ DP_norm parts s v m ∧ DP_norm parts s v m ≤ 1 :=
  ⟨div_nonneg (DP_nonneg ..) (sub_nonneg.mpr hm₁.le),
    (div_le_one (sub_pos.mpr hm₁)).2 (DP_le_one_sub_min hm hs hv hS hV)⟩

/-- Gries (2020): concentration in a smallest part gives normalized DP exactly one. -/
theorem DP_norm_attains_ceiling [DecidableEq ι] {i₀ : ι} (hi : i₀ ∈ parts) (hm : s i₀ = m)
    (hm₁ : m < 1) (hs : ∀ i ∈ parts, 0 ≤ s i) (hS : ∑ i ∈ parts, s i = 1) :
    DP_norm parts s (fun i ↦ if i = i₀ then 1 else 0) m = 1 := by
  rw [DP_norm, DP_attains_ceiling hi hm hs hS, div_self (sub_pos.mpr hm₁).ne']

/-- Gries (2020): a balanced two-part corpus and a 10:90 corpus give opposite rankings
under raw and ceiling-normalized DP. -/
theorem DP_norm_rank_reversal :
    let A : Fin 2 → ℝ := ![1/2, 1/2]
    let B : Fin 2 → ℝ := ![1/10, 9/10]
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![7/10, 3/10]
    DP .univ A u < DP .univ B v ∧ DP_norm .univ B v (1/10) < DP_norm .univ A u (1/2) := by
  norm_num [DP_norm, DP, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos]

/-- Mean frequency across n equal-sized corpus parts. -/
def partMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Juilland's D from squared deviations about the population mean. -/
def juillandD {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 - Real.sqrt ((∑ i, (x i - partMean x) ^ 2) / (n * ((n : ℝ) - 1) * partMean x ^ 2))

variable {n : ℕ} {x : Fin n → ℝ}

/-- Juilland's D is nonnegative for nonnegative frequencies with positive mean. -/
theorem juillandD_nonneg_of_nonneg (hn : 2 ≤ n) (hx : ∀ i, 0 ≤ x i) (hμ : 0 < partMean x) :
    0 ≤ juillandD x := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have ht : ∑ i, x i = (n : ℝ) * partMean x := by
    unfold partMean
    field_simp
  have hexp (i : Fin n) : (x i - partMean x)^2 =
      (x i)^2 - x i * (2 * partMean x) + partMean x ^ 2 := by ring
  apply sub_nonneg.mpr
  apply Real.sqrt_le_one.mpr
  apply (div_le_one (mul_pos (mul_pos (by linarith) (sub_pos.mpr hn₁)) (sq_pos_of_pos hμ))).2
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ ↦ hx i)
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ht,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ht] at hsq
  linarith only [hsq]

/-- Juilland's D is at most one because its normalized dispersion term is nonnegative. -/
theorem juillandD_le_one (x : Fin n → ℝ) : juillandD x ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

/-- Juilland's D attains one exactly when every part frequency equals the positive mean. -/
theorem juillandD_eq_one_iff_const (hn : 2 ≤ n) (hμ : 0 < partMean x) :
    juillandD x = 1 ↔ ∀ i, x i = partMean x := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hd : 0 < (n : ℝ) * (n - 1 : ℝ) * partMean x ^ 2 :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr hn₁)) (sq_pos_of_pos hμ)
  have hs : 0 ≤ ∑ i, (x i - partMean x)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  simp [juillandD, sub_eq_zero, Real.sqrt_eq_zero (div_nonneg hs hd.le), hd.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i - partMean x))]

/-- Carroll's D₂, Shannon entropy in bits divided by the entropy of n equiprobable parts. -/
def carrollD2 {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ((∑ i, -(p i * Real.log (p i))) / Real.log 2) / Real.logb 2 n

/-- Carroll's D₂ (Shannon 1948) lies between zero and one, including for empty word shares. -/
theorem carrollD2_bounds (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) : 0 ≤ carrollD2 p ∧ carrollD2 p ≤ 1 := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hl := Real.log_pos hn₁
  rw [carrollD2, Real.logb, div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  constructor
  · apply div_nonneg _ hl.le
    apply Finset.sum_nonneg
    intro i _
    have h₁ : p i ≤ 1 := ht ▸ Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (hp i) h₁))
  · apply (div_le_one hl).2
    have h (i : Fin n) : -(p i * Real.log (p i)) ≤
        p i * Real.log n + (1 / n - p i) := by
      have hh := Real.negMulLog_le_one_sub_self (mul_nonneg hn₀.le (hp i))
      rcases (hp i).eq_or_lt with hz | hpos
      · simp [← hz, hn₀.le]
      · rw [Real.negMulLog, Real.log_mul hn₀.ne' hpos.ne'] at hh
        apply le_of_mul_le_mul_left (a := (n : ℝ)) _ hn₀
        field_simp [hn₀.ne']
        linarith only [hh]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ht,
      hn₀.ne'] using hh

end

end LingMath.Dispersion
