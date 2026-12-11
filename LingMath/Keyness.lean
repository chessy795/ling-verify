/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.Keyness: Association and corpus comparison

PMI uses joint and marginal probabilities. The window-span identity holds the observed
count and marginals fixed while changing the number of pair opportunities.
The count-based measures distinguish relative association strength from the size-sensitive
likelihood-ratio statistic. All logarithms and divisions use Mathlib's real conventions.
-/

namespace LingMath.Keyness

noncomputable section

/-- Church and Hanks's pointwise mutual information in base `b`. -/
def pmi (b pxy px py : ℝ) : ℝ := Real.logb b (pxy / (px * py))

/-- Bouma's PMI normalized by joint self-information. -/
def npmi (b pxy px py : ℝ) : ℝ := pmi b pxy px py / (-Real.logb b pxy)

variable {b q x y : ℝ}

/-- Church and Hanks (1990): exchanging the two words preserves PMI. -/
theorem pmi_symm (b q x y : ℝ) : pmi b q x y = pmi b q y x := by
  rw [pmi, pmi, mul_comm x y]

/-- Church and Hanks (1990): independent words have zero PMI. -/
theorem pmi_indep_eq_zero (b x y : ℝ) : pmi b (x * y) x y = 0 := by
  by_cases h : x * y = 0 <;> simp [pmi, h]

/-- The smaller marginal surprisal and the joint surprisal both bound the PMI of
Church and Hanks (1990), as used in Bouma's normalization (2009). -/
theorem pmi_upper_bounds (hb : 1 < b) (hq : 0 < q) (hx : q ≤ x) (hy : q ≤ y) :
    pmi b q x y ≤ min (-Real.logb b x) (-Real.logb b y) ∧
      pmi b q x y ≤ -Real.logb b q := by
  have hqx := Real.logb_le_logb_of_le hb hq hx
  have hqy := Real.logb_le_logb_of_le hb hq hy
  rw [pmi, Real.logb_div hq.ne' (mul_pos (hq.trans_le hx) (hq.trans_le hy)).ne',
    Real.logb_mul (hq.trans_le hx).ne' (hq.trans_le hy).ne']
  exact ⟨le_min (by linarith) (by linarith), by linarith⟩

/-- Bouma (2009): joint self-information normalizes PMI to at most one. -/
theorem npmi_le_one (hb : 1 < b) (hq : 0 < q) (hq₁ : q < 1) (hx : q ≤ x) (hy : q ≤ y) :
    npmi b q x y ≤ 1 := by
  exact (div_le_one (neg_pos.mpr (Real.logb_neg hb hq hq₁))).2
    (pmi_upper_bounds hb hq hx hy).2

/-- Bouma (2009): a marginal product at most one gives the lower endpoint bound for NPMI. -/
theorem npmi_ge_neg_one (hb : 1 < b) (hq : 0 < q) (hq₁ : q < 1)
    (hpos : 0 < x * y) (hprod : x * y ≤ 1) : -1 ≤ npmi b q x y := by
  apply (le_div_iff₀ (neg_pos.mpr (Real.logb_neg hb hq hq₁))).2
  rw [pmi, Real.logb_div hq.ne' hpos.ne']
  linarith [Real.logb_nonpos hb hpos.le hprod]

/-- Church and Hanks (1990): changing PMI units multiplies by the old base's log in new units. -/
theorem pmi_base_change (b₁ b₂ q x y : ℝ) (hb : 1 < b₁) :
    pmi b₂ q x y = Real.logb b₂ b₁ * pmi b₁ q x y :=
  (Real.mul_logb (by linarith : b₁ ≠ 0) hb.ne' (by linarith)).symm

/-- Church and Hanks (1990): counting S opportunities per token subtracts log S from PMI. -/
theorem pmi_window_span_shift (b obs N S x y : ℝ) (ho : 0 < obs) (hN : 0 < N)
    (hS : 0 < S) (hx : 0 < x) (hy : 0 < y) :
    pmi b (obs / (N * S)) x y = pmi b (obs / N) x y - Real.logb b S := by
  unfold pmi
  rw [← Real.logb_div (by positivity : obs / N / (x * y) ≠ 0) hS.ne']
  congr 1
  ring

/-- Dice association from a joint count and the two marginal counts. -/
def dice (fxy fx fy : ℝ) : ℝ := 2 * fxy / (fx + fy)

/-- Rychlý's logDice score with its conventional fourteen-point offset. -/
def logDice (fxy fx fy : ℝ) : ℝ := 14 + Real.logb 2 (dice fxy fx fy)

/-- Dice association lies in the unit interval for admissible co-occurrence counts. -/
theorem dice_bounds (hq : 0 ≤ q) (hx : q ≤ x) (hy : q ≤ y) (hs : 0 < x + y) :
    0 ≤ dice q x y ∧ dice q x y ≤ 1 := by
  exact ⟨div_nonneg (by positivity) hs.le, (div_le_one hs).2 (by linarith)⟩

/-- Dice association treats both members of a collocation symmetrically. -/
theorem dice_symm (q x y : ℝ) : dice q x y = dice q y x := by
  rw [dice, dice, add_comm x y]

/-- Rychlý (2008): fourteen bounds logDice for admissible counts. -/
theorem logDice_le_fourteen (hq : 0 ≤ q) (hx : q ≤ x) (hy : q ≤ y) (hs : 0 < x + y) :
    logDice q x y ≤ 14 := by
  obtain ⟨h₀, h₁⟩ := dice_bounds hq hx hy hs
  unfold logDice
  linarith [Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h₀ h₁]

/-- Rychlý (2008): increasing a positive joint count at fixed marginals increases logDice weakly. -/
theorem logDice_mono_fxy {r : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hs : 0 < x + y) :
    logDice q x y ≤ logDice r x y := by
  unfold logDice
  apply add_le_add_right
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact div_pos (by positivity) hs
  · unfold dice
    gcongr

/-- Rychlý (2008): common positive rescaling of all frequencies preserves logDice. -/
theorem logDice_scale_invariant (c q x y : ℝ) (hc : 0 < c) :
    logDice (c * q) (c * x) (c * y) = logDice q x y := by
  simp only [logDice, dice, ← mul_add, mul_left_comm 2 c, mul_div_mul_left _ _ hc.ne']

/-- Dunning's two-cell observed-versus-expected deviance contribution. -/
def g2_2cell (O₁ O₂ E₁ E₂ : ℝ) : ℝ :=
  2 * (O₁ * Real.log (O₁ / E₁) + O₂ * Real.log (O₂ / E₂))

/-- Dunning's likelihood-ratio statistic summed over the selected cells. -/
def g2Sum {ι : Type*} (cells : Finset ι) (O E : ι → ℝ) : ℝ :=
  2 * ∑ i ∈ cells, O i * Real.log (O i / E i)

variable {ι : Type*} {cells : Finset ι} {O E : ι → ℝ}

/-- Dunning (1993): positive observed and expected counts of equal total give nonnegative G². -/
theorem g2_nonneg (ho : ∀ i ∈ cells, 0 < O i) (he : ∀ i ∈ cells, 0 < E i)
    (ht : ∑ i ∈ cells, O i = ∑ i ∈ cells, E i) : 0 ≤ g2Sum cells O E := by
  have h (i) (hi : i ∈ cells) : O i - E i ≤ O i * Real.log (O i / E i) := by
    have hp := ho i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (he i hi) hp)
    rw [Real.log_div (he i hi).ne' hp.ne'] at hlog
    rw [Real.log_div hp.ne' (he i hi).ne']
    have hh := mul_le_mul_of_nonneg_right hlog hp.le
    simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh
    linarith only [hh]
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ht, sub_self] at hh
  exact mul_nonneg (by norm_num) hh

/-- Dunning (1993): cellwise agreement of observed and expected counts gives zero deviance. -/
theorem g2_eq_zero_of_eq (h : ∀ i ∈ cells, O i = E i) : g2Sum cells O E = 0 := by
  unfold g2Sum
  rw [Finset.sum_eq_zero (fun i hi ↦ by simp [h i hi]), mul_zero]

/-- Dunning (1993): positive corpus replication scales G² by the replication factor. -/
theorem g2_linear_scaling (cells : Finset ι) (O E : ι → ℝ) (c : ℝ) (hc : 0 < c) :
    g2Sum cells (fun i ↦ c * O i) (fun i ↦ c * E i) = c * g2Sum cells O E := by
  simp only [g2Sum, mul_div_mul_left _ _ hc.ne', mul_assoc, ← Finset.mul_sum]
  ring

/-- Hardie's base-two log ratio of relative frequencies in target and reference corpora. -/
def logRatio (o₁ n₁ o₂ n₂ : ℝ) : ℝ := Real.logb 2 ((o₁ / n₁) / (o₂ / n₂))

/-- Hardie (2014): independently replicating either corpus preserves Log Ratio. -/
theorem logRatio_scale_invariant (o₁ n₁ o₂ n₂ c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    logRatio (c₁ * o₁) (c₁ * n₁) (c₂ * o₂) (c₂ * n₂) = logRatio o₁ n₁ o₂ n₂ := by
  simp only [logRatio, mul_div_mul_left _ _ h₁.ne', mul_div_mul_left _ _ h₂.ne']

/-- Hardie (2014): exchanging target and reference negates Log Ratio. -/
theorem logRatio_antisymm (o₁ n₁ o₂ n₂ : ℝ) :
    logRatio o₂ n₂ o₁ n₁ = -logRatio o₁ n₁ o₂ n₂ := by
  rw [logRatio, logRatio, ← Real.logb_inv, inv_div]

end

end LingMath.Keyness
