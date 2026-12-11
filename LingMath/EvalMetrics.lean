/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.EvalMetrics: Classification and translation evaluation

Precision and recall determine F-scores, including chrF when the inputs are averaged
character n-gram precision and recall. Matthews correlation uses all four confusion cells.
Unsmoothed four-order BLEU combines clipped precisions geometrically. The final results
compare systems across domains under common or system-specific mixture weights.
-/

namespace LingMath.EvalMetrics

/-- The F-score with relative recall weight β² (van Rijsbergen, 1979). -/
noncomputable def fBeta (beta P R : ℝ) : ℝ := (1 + beta ^ 2) * P * R / (beta ^ 2 * P + R)

/-- Popović's chrF for the supplied orders, using their mean character n-gram precision and
recall. The parameter `n + 1` counts the included orders. -/
noncomputable def chrF {n : ℕ} (beta : ℝ) (precByOrder recallByOrder : Fin (n + 1) → ℝ) : ℝ :=
  fBeta beta ((∑ i, precByOrder i) / (n + 1 : ℝ)) ((∑ i, recallByOrder i) / (n + 1 : ℝ))

/-- The harmonic mean of precision and recall. -/
noncomputable def f1 (P R : ℝ) : ℝ := 2 * P * R / (P + R)

/-- Van Rijsbergen (1979): unit recall weight recovers the harmonic-mean F1 score. -/
theorem f1_eq_fBeta_one (P R : ℝ) : f1 P R = fBeta 1 P R := by norm_num [f1, fBeta]

/-- Van Rijsbergen (1979): Fβ stays in the unit interval for all precision/recall pairs
in the unit square, including the zero-denominator convention. -/
theorem fBeta_bounds (beta : ℝ) {P R : ℝ} (hP : 0 ≤ P) (hP' : P ≤ 1) (hR : 0 ≤ R)
    (hR' : R ≤ 1) : 0 ≤ fBeta beta P R ∧ fBeta beta P R ≤ 1 := by
  unfold fBeta
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (by positivity)
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg beta) hP) (sub_nonneg.mpr hR'),
      mul_nonneg hR (sub_nonneg.mpr hP')]

/-- Van Rijsbergen (1979): the precision/recall geometric mean is at most the arithmetic mean. -/
theorem sqrt_mul_le_arith_mean {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) :
    Real.sqrt (P * R) ≤ (P + R) / 2 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [sq_nonneg (P - R)]⟩

/-- Van Rijsbergen (1979): harmonic-mean F1 never exceeds the precision/recall geometric mean. -/
theorem f1_le_sqrt_mul {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) : f1 P R ≤ Real.sqrt (P * R) := by
  rcases eq_or_lt_of_le (add_nonneg hP hR) with h | h
  · simp [f1, h.symm]
  apply (div_le_iff₀ h).2
  nlinarith only [mul_le_mul_of_nonneg_left (sqrt_mul_le_arith_mean hP hR)
    (Real.sqrt_nonneg (P * R)), Real.sq_sqrt (mul_nonneg hP hR)]

/-- Van Rijsbergen (1979): F1 is bounded above by the better of precision and recall. -/
theorem f1_le_max {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) : f1 P R ≤ max P R := by
  calc
    f1 P R ≤ Real.sqrt (P * R) := f1_le_sqrt_mul hP hR
    _ ≤ (P + R) / 2 := sqrt_mul_le_arith_mean hP hR
    _ ≤ max P R := by linarith [le_max_left P R, le_max_right P R]

/-- Van Rijsbergen (1979) and Popović (2015): a greater β strictly increases Fβ, including
chrF on character n-gram inputs, when positive precision is below recall. -/
theorem fBeta_mono_in_beta_of_lt {P R b₁ b₂ : ℝ} (hP : 0 < P) (hPR : P < R) (hb : 0 < b₁)
    (hb' : b₁ < b₂) : fBeta b₁ P R < fBeta b₂ P R := by
  have hR := hP.trans hPR
  apply (div_lt_div_iff₀ (show 0 < b₁ ^ 2 * P + R by positivity)
    (show 0 < b₂ ^ 2 * P + R by positivity)).2
  have hsq : 0 < b₂ ^ 2 - b₁ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hb') (add_pos hb (hb.trans hb'))]
  nlinarith only [mul_pos (mul_pos (mul_pos hP hR) (sub_pos.mpr hPR)) hsq]

/-- Matthews correlation, with zero assigned when a marginal vanishes. -/
noncomputable def mcc (tp fp fn tn : ℝ) : ℝ :=
  (tp * tn - fp * fn) / Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- Matthews (1975): for nonnegative cell counts, MCC lies between −1 and 1, including
degenerate tables. The determinant bound follows by factoring the polynomial difference. -/
theorem mcc_ge_neg_one_and_le_one {tp fp fn tn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (hfn : 0 ≤ fn) (htn : 0 ≤ tn) : -1 ≤ mcc tp fp fn tn ∧ mcc tp fp fn tn ≤ 1 := by
  have factor : (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 =
      (tp + fp + fn + tn) * (tp * fp * fn + tp * fp * tn + tp * fn * tn + fp * fn * tn) := by
    ring
  have sqBound : (tp * tn - fp * fn) ^ 2 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by
    apply sub_nonneg.mp
    rw [factor]
    positivity
  have det := Real.abs_le_sqrt sqBound
  apply abs_le.mp
  rw [mcc, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ det (Real.sqrt_nonneg _)

/-- Matthews (1975): proportional confusion rows give zero correlation. -/
theorem mcc_zero_of_prop_rows {tp fp fn tn : ℝ} (h : tp * tn = fp * fn) : mcc tp fp fn tn = 0 := by
  simp [mcc, h]

/-- Matthews (1975): exchanging positive and negative labels for both raters preserves MCC. -/
theorem mcc_label_flip_invariant (tp fp fn tn : ℝ) : mcc tn fn fp tp = mcc tp fp fn tn := by
  unfold mcc
  congr 1
  · ring
  · congr 1
    ring

/-- BLEU brevity penalty for candidate and effective reference lengths. -/
noncomputable def bleuBP (c r : ℝ) : ℝ := if r ≤ c then 1 else Real.exp (1 - r / c)

/-- Papineni et al. (2002): the BLEU brevity penalty is positive and at most one. -/
theorem bleuBP_bounds {c : ℝ} (hc : 0 < c) (r : ℝ) : 0 < bleuBP c r ∧ bleuBP c r ≤ 1 := by
  unfold bleuBP
  split_ifs with h
  · norm_num
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [(le_div_iff₀ hc).2 (by linarith :
    1 * c ≤ r)])⟩

/-- Papineni et al. (2002): lengthening a short candidate strictly improves its brevity
penalty up to and including reference length. -/
theorem bleuBP_strictMono_c {c₁ c₂ r : ℝ} (hc : 0 < c₁) (hlt : c₁ < c₂) (hr : c₂ ≤ r) :
    bleuBP c₁ r < bleuBP c₂ r := by
  have hc₂ := hc.trans hlt
  have h₁ := hlt.trans_le hr
  have h₂ : bleuBP c₂ r = Real.exp (1 - r / c₂) := by
    unfold bleuBP
    split_ifs with h
    · simp [le_antisymm h hr, hc₂.ne']
    · rfl
  rw [h₂, bleuBP, ite_eq_right h₁.not_ge, Real.exp_lt_exp]
  exact sub_lt_sub_left (div_lt_div_of_pos_left (hc.trans h₁) hc hlt) 1

/-- Unsmoothed corpus BLEU with four equally weighted n-gram orders. -/
noncomputable def bleuScore (BP : ℝ) (p : Fin 4 → ℝ) : ℝ := BP * (∏ i, p i) ^ (1 / 4 : ℝ)

/-- Papineni et al. (2002): unit-interval penalties and precisions give unit-interval BLEU. -/
theorem bleu_bounds {BP : ℝ} {p : Fin 4 → ℝ} (hb : 0 ≤ BP) (hb' : BP ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) : 0 ≤ bleuScore BP p ∧ bleuScore BP p ≤ 1 := by
  have h := Finset.prod_nonneg (s := Finset.univ) (fun i _ ↦ hp i)
  have h' := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ ↦ hp i) (fun i _ ↦ hp' i)
  unfold bleuScore
  exact ⟨mul_nonneg hb (Real.rpow_nonneg h _),
    (mul_le_of_le_one_right hb (Real.rpow_le_one h h' (by norm_num))).trans hb'⟩

/-- Papineni et al. (2002): missing matches at any one order force unsmoothed BLEU to zero. -/
theorem bleu_collapse_of_zero_precision (BP : ℝ) {p : Fin 4 → ℝ} {i : Fin 4} (hi : p i = 0) :
    bleuScore BP p = 0 := by
  simp [bleuScore, Finset.prod_eq_zero (Finset.mem_univ i) hi, Real.zero_rpow]

variable {ι : Type*}

/-- Weighted aggregate of domain scores, a mean for weights summing to one. -/
def standardisedScore (parts : Finset ι) (w score : ι → ℝ) : ℝ := ∑ i ∈ parts, w i * score i

/-- Simpson (1951): common nonnegative domain weights preserve a splitwise ranking. -/
theorem standardised_le (parts : Finset ι) {w A B : ι → ℝ} (hw : ∀ i ∈ parts, 0 ≤ w i)
    (h : ∀ i ∈ parts, A i ≤ B i) : standardisedScore parts w A ≤ standardisedScore parts w B :=
  Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

/-- Simpson (1951): the pooled ranking reverses exactly when the change of weights applied to
B's scores exceeds A's within-domain advantage measured with A's weights. -/
theorem pooled_reversal_iff (parts : Finset ι) (u v A B : ι → ℝ) :
    standardisedScore parts u A < standardisedScore parts v B ↔
      (∑ i ∈ parts, u i * (A i - B i)) < ∑ i ∈ parts, (v i - u i) * B i := by
  simp only [standardisedScore, mul_sub, sub_mul, Finset.sum_sub_distrib, sub_lt_sub_iff_right]

/-- A pair of benchmarks exhibiting Simpson's reversal with normalized test mixtures. -/
structure ReversalWitness (ι : Type*) [Fintype ι] where
  /-- Test mixture used for system A. -/
  weightA : ι → ℝ
  /-- Test mixture used for system B. -/
  weightB : ι → ℝ
  /-- System A's splitwise performance. -/
  scoreA : ι → ℝ
  /-- System B's splitwise performance. -/
  scoreB : ι → ℝ
  /-- Both test mixtures have total mass one. -/
  normalized : (∑ i, weightA i) = 1 ∧ (∑ i, weightB i) = 1
  /-- Each domain has positive weight and strictly favors A on a unit-interval scale. -/
  withinDomain : ∀ i, 0 < weightA i ∧ 0 < weightB i ∧ 0 ≤ scoreB i ∧
    scoreB i < scoreA i ∧ scoreA i ≤ 1
  /-- The weighted comparison strictly favors B. -/
  pooled : standardisedScore Finset.univ weightA scoreA <
    standardisedScore Finset.univ weightB scoreB

/-- Simpson (1951): a quarter-point gain in both domains coexists with pooled scores
of 7/16 for A and 9/16 for B when their test mixtures differ. -/
noncomputable def twoDomainReversal : ReversalWitness (Fin 2) where
  weightA := ![3 / 4, 1 / 4]
  weightB := ![1 / 4, 3 / 4]
  scoreA := ![1 / 4, 1]
  scoreB := ![0, 3 / 4]
  normalized := by norm_num [Fin.sum_univ_two]
  withinDomain i := by fin_cases i <;> norm_num
  pooled := by norm_num [standardisedScore, Fin.sum_univ_two]

end LingMath.EvalMetrics
