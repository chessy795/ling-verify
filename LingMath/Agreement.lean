/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.Agreement: Chance-corrected annotation agreement

The diagonal of a joint annotation table measures observed agreement. Different ways of
sampling chance labels give Cohen's κ, Scott's π, Gwet's AC1, and nominal two-coder α.
The finite-sample comparison assumes two complete ratings on each item.
-/

namespace LingMath.Agreement

/-- Agreement above chance as a fraction of the possible improvement over chance. -/
noncomputable def kappa (po pe : ℝ) : ℝ := (po - pe) / (1 - pe)

/-- Cohen (1960): corrected agreement is at most one. -/
theorem kappa_le_one {po pe : ℝ} (ho : po ≤ 1) (he : pe < 1) : kappa po pe ≤ 1 := by
  apply (div_le_iff₀ (sub_pos.mpr he)).2
  linarith

/-- Cohen (1960): κ attains one exactly at perfect observed agreement. -/
theorem kappa_eq_one_iff {po pe : ℝ} (he : pe < 1) : kappa po pe = 1 ↔ po = 1 := by
  rw [kappa, div_eq_iff (sub_pos.mpr he).ne']
  constructor <;> intro h <;> linarith

/-- Cohen (1960): zero κ characterizes agreement at the chance baseline. -/
theorem kappa_eq_zero_iff {po pe : ℝ} (he : pe < 1) : kappa po pe = 0 ↔ po = pe := by
  simp [kappa, div_eq_iff (sub_pos.mpr he).ne', sub_eq_zero]

/-- Cohen (1960): subtracting nonnegative chance agreement can only lower raw agreement. -/
theorem kappa_le_po {po pe : ℝ} (he₀ : 0 ≤ pe) (he : pe < 1) (ho : po ≤ 1) :
    kappa po pe ≤ po := by
  apply (div_le_iff₀ (sub_pos.mpr he)).2
  nlinarith only [mul_nonneg he₀ (sub_nonneg.mpr ho)]

variable {ι : Type*}

/-- Observed proportion of identical labels. -/
def poMat [Fintype ι] (P : ι → ι → ℝ) : ℝ := ∑ i, P i i

/-- First coder's marginal probability of a label. -/
def r [Fintype ι] (P : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, P i j

/-- Second coder's marginal probability of a label. -/
def c [Fintype ι] (P : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, P i j

/-- Cohen's independent-rater baseline on a finite label set. -/
def peKappa [Fintype ι] (P : ι → ι → ℝ) : ℝ := ∑ i, r P i * c P i

/-- Cohen (1960): the binary lower bound of −1 extends to every finite annotation table.
Use `ι := Fin 2` for a two-class confusion matrix. -/
theorem kappa_ge_neg_one [Fintype ι] (P : ι → ι → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (ht : ∑ i, ∑ j, P i j = 1) (he : peKappa P < 1) : -1 ≤ kappa (poMat P) (peKappa P) := by
  classical
  have hr : ∀ i, 0 ≤ r P i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hP i j
  have hc : ∀ i, 0 ≤ c P i := fun j ↦ Finset.sum_nonneg fun i _ ↦ hP i j
  have rt : ∑ i, r P i = 1 := ht
  have ct : ∑ i, c P i = 1 := by unfold c; rw [Finset.sum_comm]; exact ht
  have cell (i j : ι) : P i j ≤ r P i :=
    Finset.single_le_sum (fun k _ ↦ hP i k) (Finset.mem_univ j)
  have point (i : ι) : 4 * (r P i * c P i) ≤ r P i + c P i + 2 * P i i := by
    have hr₁ : r P i ≤ 1 := rt ▸ Finset.single_le_sum (fun k _ ↦ hr k) (Finset.mem_univ i)
    have hc₁ : c P i ≤ 1 := ct ▸ Finset.single_le_sum (fun k _ ↦ hc k) (Finset.mem_univ i)
    -- Off-diagonal cells in column i fit inside the mass outside row i.
    have outside := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ ↦ cell j i)
    have rowSplit := Finset.sum_erase_add Finset.univ (r P) (Finset.mem_univ i)
    have colSplit := Finset.sum_erase_add Finset.univ (fun j ↦ P j i) (Finset.mem_univ i)
    change _ + _ = c P i at colSplit
    have unionBound : 0 ≤ 1 - (r P i + c P i) + P i i := by linarith
    -- With s = row + column, the slack is (row − column)² + (2 − s)d + s(1 − s + d),
    -- where d is the diagonal cell and the last factor is the mass outside both margins.
    nlinarith only [sq_nonneg (r P i - c P i),
      mul_nonneg (show 0 ≤ 2 - (r P i + c P i) by linarith) (hP i i),
      mul_nonneg (add_nonneg (hr i) (hc i)) unionBound]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ point i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, rt, ct] at total
  change 4 * peKappa P ≤ 1 + 1 + 2 * poMat P at total
  apply (le_div_iff₀ (sub_pos.mpr he)).2
  linarith

/-- Cohen (1960): for a binary table in row-major order, κ is at least −1. The exact gap
above the bound, scaled by chance disagreement, splits into three nonnegative terms. -/
theorem kappa_ge_neg_one_binary {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : a + b + c + d = 1) :
    let pe := (a + b) * (a + c) + (c + d) * (b + d)
    pe < 1 → -1 ≤ kappa (a + d) pe ∧
      (1 + kappa (a + d) pe) * (1 - pe) = (a + d) * (b + c) + 4 * a * d + (b - c) ^ 2 := by
  intro pe he
  have den := sub_pos.mpr he
  have gap : 1 + (a + d) - 2 * pe = (a + d) * (b + c) + 4 * a * d + (b - c) ^ 2 := by
    dsimp [pe]
    linear_combination -(1 + (a + b + c + d) + (a + d)) * ht
  constructor
  · apply (le_div_iff₀ den).2
    linarith only [gap, mul_nonneg (add_nonneg ha hd) (add_nonneg hb hc),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha) hd, sq_nonneg (b - c)]
  · rw [add_mul, kappa, div_mul_cancel₀ _ den.ne']
    linarith only [gap]

/-- Chance agreement for independent binary coders with the same positive prevalence. -/
def peSym (p : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2

/-- Feinstein and Cicchetti (1990): symmetric chance disagreement is twice Bernoulli variance. -/
theorem peSym_eq_one_sub (p : ℝ) : peSym p = 1 - 2 * p * (1 - p) := by unfold peSym; ring

/-- Feinstein and Cicchetti (1990): symmetric κ measures disagreement relative to prevalence. -/
theorem kappa_sym_formula (po : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    kappa po (peSym p) = 1 - (1 - po) / (2 * p * (1 - p)) := by
  rw [kappa, peSym_eq_one_sub, sub_sub_cancel]
  field_simp [hp.ne', (sub_pos.mpr hp').ne']
  ring

/-- Feinstein and Cicchetti (1990): balanced prevalence maximizes κ at fixed agreement. -/
theorem kappa_sym_maximized_at_half {po p : ℝ} (ho : po ≤ 1) (hp : 0 < p) (hp' : p < 1) :
    kappa po (peSym p) ≤ kappa po (peSym (1 / 2)) := by
  rw [kappa_sym_formula po hp hp', kappa_sym_formula po (by norm_num) (by norm_num)]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr ho) (mul_pos (by positivity) (sub_pos.mpr hp'))
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Feinstein and Cicchetti (1990): κ falls strictly with distance from balanced prevalence. -/
theorem kappa_sym_anti_mono_from_half {po p q : ℝ} (ho : po < 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hd : |p - 1 / 2| < |q - 1 / 2|) : kappa po (peSym q) < kappa po (peSym p) := by
  rw [kappa_sym_formula po hp hp', kappa_sym_formula po hq hq']
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_left (sub_pos.mpr ho) (mul_pos (by positivity) (sub_pos.mpr hq'))
  nlinarith only [sq_lt_sq.mpr hd]

/-- Feinstein and Cicchetti (1990): even high observed agreement gives negative κ whenever
observed disagreement exceeds symmetric chance disagreement. -/
theorem feinstein_cicchetti_negative_paradox {po p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : 2 * p * (1 - p) < 1 - po) : kappa po (peSym p) < 0 := by
  rw [kappa, peSym_eq_one_sub, sub_sub_cancel]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by positivity) (sub_pos.mpr hp'))

/-- Cohen's binary chance baseline for positive-label marginals centered at `m`. -/
def peBias (m δ : ℝ) : ℝ := (m + δ) * (m - δ) + (1 - (m + δ)) * (1 - (m - δ))

/-- Byrt, Bishop and Carlin (1993): bias lowers expected agreement quadratically. -/
theorem peBias_eq (m δ : ℝ) : peBias m δ = m ^ 2 + (1 - m) ^ 2 - 2 * δ ^ 2 := by
  unfold peBias
  ring

/-- Byrt, Bishop and Carlin (1993): greater absolute bias raises κ at fixed imperfect agreement. -/
theorem byrt_bias_increases_kappa {po m a b : ℝ} (ho : po < 1) (he : peBias m a < 1)
    (hb : |a| < |b|) : kappa po (peBias m a) < kappa po (peBias m b) := by
  have h : peBias m b < peBias m a := by rw [peBias_eq, peBias_eq]; linarith [sq_lt_sq.mpr hb]
  apply (div_lt_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr (h.trans he))).2
  nlinarith only [mul_pos (sub_pos.mpr ho) (sub_pos.mpr h)]

/-- Scott's pooled-marginal chance probability. -/
noncomputable def peScott (parts : Finset ι) (row col : ι → ℝ) : ℝ :=
  ∑ i ∈ parts, ((row i + col i) / 2) ^ 2

/-- Cohen's separate-marginal chance probability. -/
def peCohen (parts : Finset ι) (row col : ι → ℝ) : ℝ := ∑ i ∈ parts, row i * col i

/-- Scott (1955) and Cohen (1960): pooling increases the baseline by a squared marginal gap. -/
theorem peScott_sub_peCohen (parts : Finset ι) (row col : ι → ℝ) :
    peScott parts row col - peCohen parts row col = (∑ i ∈ parts, (row i - col i) ^ 2) / 4 ∧
      peCohen parts row col ≤ peScott parts row col := by
  have gap : peScott parts row col - peCohen parts row col =
      (∑ i ∈ parts, (row i - col i) ^ 2) / 4 := by
    rw [peScott, peCohen, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact ⟨gap, sub_nonneg.mp (gap ▸ by positivity)⟩

/-- Scott (1955) and Cohen (1960): π is bounded by κ, with equality precisely at perfect
agreement or matching marginal distributions. -/
theorem scott_pi_le_cohen_kappa (parts : Finset ι) (row col : ι → ℝ) {po : ℝ} (ho : po ≤ 1)
    (he : peScott parts row col < 1) :
    kappa po (peScott parts row col) ≤ kappa po (peCohen parts row col) ∧
      (kappa po (peScott parts row col) = kappa po (peCohen parts row col) ↔
        po = 1 ∨ ∀ i ∈ parts, row i = col i) := by
  obtain ⟨gap, hle⟩ := peScott_sub_peCohen parts row col
  have hs := sub_pos.mpr he
  have hc := sub_pos.mpr (hle.trans_lt he)
  have eqBase : peScott parts row col = peCohen parts row col ↔ ∀ i ∈ parts, row i = col i := by
    rw [← sub_eq_zero, gap, div_eq_zero_iff]
    simp only [OfNat.ofNat_ne_zero, or_false, Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ parts) ↦ sq_nonneg (row i - col i))]
    simp [sub_eq_zero]
  unfold kappa
  constructor
  · apply (div_le_div_iff₀ hs hc).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hle)]
  · rw [div_eq_div_iff hs.ne' hc.ne', ← eqBase, ← sub_eq_zero (a := po),
      ← sub_eq_zero (a := peScott parts row col), ← mul_eq_zero]
    constructor <;> intro h <;> linarith

/-- Gwet's binary AC1 chance agreement under pooled positive prevalence. -/
def peGwet (p : ℝ) : ℝ := 2 * p * (1 - p)

/-- Gwet (2008): binary AC1 chance agreement is bounded by one half. -/
theorem gwet_pe_le_half (p : ℝ) : peGwet p ≤ 1 / 2 := by
  unfold peGwet
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Gwet (2008): binary AC1 is at least twice observed agreement minus one. -/
theorem gwet_ac1_ge_two_po_sub_one {po : ℝ} (ho : po ≤ 1) (p : ℝ) :
    2 * po - 1 ≤ kappa po (peGwet p) := by
  have h := gwet_pe_le_half p
  apply (le_div_iff₀ (show 0 < 1 - peGwet p by linarith)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr h)]

/-- Gwet (2008) and Cohen (1960): binary AC1 dominates symmetric-marginal κ. -/
theorem gwet_ac1_ge_cohen_kappa_symmetric {po p : ℝ} (ho : po ≤ 1) (hp : 0 < p) (hp' : p < 1) :
    kappa po (peSym p) ≤ kappa po (peGwet p) := by
  have h := gwet_pe_le_half p
  have hsum : peSym p = 1 - peGwet p := peSym_eq_one_sub p
  have he : peSym p < 1 := by
    rw [peSym_eq_one_sub]
    linarith [mul_pos (show 0 < 2 * p by positivity) (sub_pos.mpr hp')]
  apply (div_le_div_iff₀ (sub_pos.mpr he) (show 0 < 1 - peGwet p by linarith)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ peSym p - peGwet p by linarith)]

/-- Two-coder nominal α on `N` complete items. Removing the self-pairs from the `2N` ratings
multiplies Scott's expected disagreement by `2N / (2N - 1)`. -/
noncomputable def alpha (N : ℕ) (po pe : ℝ) : ℝ :=
  1 - (1 - po) / ((1 - pe) * (2 * N / (2 * N - 1 : ℝ)))

/-- The finite-sample correction and its sign for a pair of nominal agreement scores. -/
structure AlphaComparison (N : ℕ) (po pe : ℝ) : Prop where
  /-- Hayes and Krippendorff (2007): the gap is one `2N`-th of Scott's residual disagreement. -/
  alpha_sub_pi_eq : alpha N po pe - kappa po pe = (1 - kappa po pe) / (2 * N)
  /-- Hayes and Krippendorff (2007): nominal α weakly exceeds π when π is at most one. -/
  alpha_ge_pi_of_pi_le_one : kappa po pe ≤ 1 → kappa po pe ≤ alpha N po pe
  /-- Hayes and Krippendorff (2007): the finite-sample gain is strict below perfect π. -/
  alpha_gt_pi_of_pi_lt_one : kappa po pe < 1 → kappa po pe < alpha N po pe

export AlphaComparison (alpha_sub_pi_eq alpha_ge_pi_of_pi_le_one alpha_gt_pi_of_pi_lt_one)

/-- Hayes and Krippendorff (2007): sampling two distinct ratings gives the exact finite-sample
correction to Scott's π and determines when the correction is strict. -/
theorem alpha_comparison {N : ℕ} (hN : 0 < N) {po pe : ℝ} (he : pe < 1) :
    AlphaComparison N po pe := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 < (2 * N : ℝ) := by positivity
  have hm : 0 < (2 * N - 1 : ℝ) := by linarith
  have gap : alpha N po pe - kappa po pe = (1 - kappa po pe) / (2 * N) := by
    unfold alpha kappa
    field_simp [hd.ne', hm.ne', (sub_pos.mpr he).ne']
    ring
  exact ⟨gap, fun h ↦ sub_nonneg.mp (gap ▸ div_nonneg (sub_nonneg.mpr h) hd.le),
    fun h ↦ sub_pos.mp (gap ▸ div_pos (sub_pos.mpr h) hd)⟩

end LingMath.Agreement
