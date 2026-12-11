/-
Copyright (c) 2026 Peter Pang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Peter Pang
-/
import Mathlib

/-!
# LingMath.Laws: Rank, vocabulary growth, construct size, and code length

Ranks and sizes range over positive reals so the power-law models allow arbitrary
real exponents. The coding bound uses a finite vocabulary and lengths in bits.
-/

namespace LingMath.Laws

/-- Zipf–Mandelbrot frequency at rank `r`, with shift `q` and exponent `s`. -/
noncomputable def zipfMandelbrot (C q s r : ℝ) : ℝ := C / (r + q) ^ s

/-- Zipf (1949) and Mandelbrot (1953): every positive shifted rank has positive frequency. -/
theorem zipfMandelbrot_pos {C q s r : ℝ} (hC : 0 < C) (hq : 0 ≤ q) (hr : 0 < r) :
    0 < zipfMandelbrot C q s r :=
  div_pos hC (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hr hq) s)

/-- Mandelbrot (1953): a positive exponent makes frequency strictly decrease with rank. -/
theorem zipfMandelbrot_strictAnti_rank {C q s r₁ r₂ : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hs : 0 < s) (hr : 0 < r₁) (hlt : r₁ < r₂) :
    zipfMandelbrot C q s r₂ < zipfMandelbrot C q s r₁ := by
  have h := add_pos_of_pos_of_nonneg hr hq
  exact div_lt_div_of_pos_left hC (Real.rpow_pos_of_pos h s)
    (Real.rpow_lt_rpow h.le (add_lt_add_left hlt q) hs)

/-- Zipf (1949): log frequency is affine in log rank with slope `-s`. -/
theorem zipf_log_log_affine {C r : ℝ} (s : ℝ) (hC : 0 < C) (hr : 0 < r) :
    Real.log (zipfMandelbrot C 0 s r) = Real.log C - s * Real.log r := by
  simp [zipfMandelbrot, Real.log_div hC.ne' (Real.rpow_pos_of_pos hr s).ne', Real.log_rpow hr]

/-- Zipf (1949): scaling a rank multiplies frequency by a factor independent of rank and scale
coefficient. -/
theorem zipf_scale_ratio_invariant {C k r : ℝ} (s : ℝ) (hC : 0 < C) (hk : 0 < k)
    (hr : 0 < r) : zipfMandelbrot C 0 s (k * r) / zipfMandelbrot C 0 s r = k ^ (-s) := by
  simp only [zipfMandelbrot, add_zero, Real.mul_rpow hk.le hr.le, Real.rpow_neg hk.le]
  field_simp [hC.ne', (Real.rpow_pos_of_pos hr s).ne', (Real.rpow_pos_of_pos hk s).ne']

/-- Zipf (1949): increasing the exponent lowers every tail frequency relative to rank one. -/
theorem zipf_exponent_tail_decay {C r s₁ s₂ : ℝ} (hC : 0 < C) (hr : 1 < r) (hs : s₁ < s₂) :
    zipfMandelbrot C 0 s₂ r / zipfMandelbrot C 0 s₂ 1 <
      zipfMandelbrot C 0 s₁ r / zipfMandelbrot C 0 s₁ 1 := by
  have scale (s : ℝ) := zipf_scale_ratio_invariant s hC (zero_lt_one.trans hr) zero_lt_one
  simp only [mul_one] at scale
  rw [scale, scale]
  exact Real.rpow_lt_rpow_of_exponent_lt hr (neg_lt_neg hs)

/-- Herdan–Heaps predicted vocabulary size at token count `N`. -/
noncomputable def heapsV (K beta N : ℝ) : ℝ := K * N ^ beta

/-- Type-token ratio implied by Herdan–Heaps vocabulary growth. -/
noncomputable def heapsTTR (K beta N : ℝ) : ℝ := heapsV K beta N / N

/-- Heaps (1978): a positive corpus size and coefficient predict a positive vocabulary. -/
theorem heapsV_pos {K N : ℝ} (beta : ℝ) (hK : 0 < K) (hN : 0 < N) : 0 < heapsV K beta N :=
  mul_pos hK (Real.rpow_pos_of_pos hN beta)

/-- Herdan (1960) and Heaps (1978): a positive exponent gives strict vocabulary growth. -/
theorem heapsV_strictMono {K beta N₁ N₂ : ℝ} (hK : 0 < K) (hb : 0 < beta)
    (hN : 0 < N₁) (hlt : N₁ < N₂) : heapsV K beta N₁ < heapsV K beta N₂ :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hN.le hlt hb) hK

/-- Heaps (1978): every exponent below one makes the predicted type-token ratio fall with size. -/
theorem heaps_ttr_strictAnti {K beta N₁ N₂ : ℝ} (hK : 0 < K) (hb : beta < 1)
    (hN : 0 < N₁) (hlt : N₁ < N₂) : heapsTTR K beta N₂ < heapsTTR K beta N₁ := by
  simp only [heapsTTR, heapsV, mul_div_assoc, ← Real.rpow_sub_one hN.ne',
    ← Real.rpow_sub_one (hN.trans hlt).ne']
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hN hlt (sub_neg.mpr hb)) hK

/-- Heaps (1978): the vocabulary predicted at combined size is strictly below the sum of the
two separate predictions for an exponent below one. -/
theorem heaps_strict_subadditive {K beta N₁ N₂ : ℝ} (hK : 0 < K) (hb : beta < 1)
    (h₁ : 0 < N₁) (h₂ : 0 < N₂) :
    heapsV K beta (N₁ + N₂) < heapsV K beta N₁ + heapsV K beta N₂ := by
  have hsum := add_pos h₁ h₂
  have first := heaps_ttr_strictAnti hK hb h₁ (lt_add_of_pos_right N₁ h₂)
  have second := heaps_ttr_strictAnti hK hb h₂ (lt_add_of_pos_left N₂ h₁)
  unfold heapsTTR at first second
  rw [div_lt_div_iff₀ hsum h₁] at first
  rw [div_lt_div_iff₀ hsum h₂] at second
  apply (mul_lt_mul_iff_left₀ hsum).mp
  nlinarith only [first, second]

/-- Mean constituent size in the Menzerath–Altmann model. -/
noncomputable def menzerath (a b c x : ℝ) : ℝ := a * x ^ b * Real.exp (-c * x)

/-- Altmann (1980): positive construct size and scale give positive mean constituent size. -/
theorem menzerath_pos {a x : ℝ} (b c : ℝ) (ha : 0 < a) (hx : 0 < x) :
    0 < menzerath a b c x := mul_pos (mul_pos ha (Real.rpow_pos_of_pos hx b)) (Real.exp_pos _)

/-- Altmann (1980): log mean constituent size is affine in log size and size. -/
theorem menzerath_log_linear {a x : ℝ} (b c : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Real.log (menzerath a b c x) = Real.log a + b * Real.log x - c * x := by
  have hb := Real.rpow_pos_of_pos hx b
  rw [menzerath, Real.log_mul (mul_pos ha hb).ne' (Real.exp_pos _).ne',
    Real.log_mul ha.ne' hb.ne', Real.log_rpow hx, Real.log_exp]
  ring

/-- Menzerath (1954) and Altmann (1980): strict decay in either factor suffices for a strict
decrease in mean constituent size when both factors are nonincreasing. -/
theorem menzerath_strictAnti {a b c x₁ x₂ : ℝ} (ha : 0 < a) (hx : 0 < x₁)
    (hlt : x₁ < x₂) (hb : b ≤ 0) (hc : 0 ≤ c) (hs : b < 0 ∨ 0 < c) :
    menzerath a b c x₂ < menzerath a b c x₁ := by
  apply (Real.log_lt_log_iff (menzerath_pos b c ha (hx.trans hlt)) (menzerath_pos b c ha hx)).mp
  rw [menzerath_log_linear b c ha (hx.trans hlt), menzerath_log_linear b c ha hx]
  have hd := sub_pos.mpr (Real.log_lt_log hx hlt)
  have dx := sub_pos.mpr hlt
  rcases hs with h | h
  · nlinarith only [mul_neg_of_neg_of_pos h hd, mul_nonneg hc dx.le]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb hd.le, mul_pos h dx]

/-- Shannon (1948): under Kraft's inequality, expected code length in bits is at least the
base-two entropy of the vocabulary distribution. -/
theorem shannon_zipf_coding_lower_bound {τ : Type*} (vocab : Finset τ) (p l : τ → ℝ)
    (hp : ∀ w ∈ vocab, 0 < p w) (hnorm : ∑ w ∈ vocab, p w = 1)
    (hkraft : ∑ w ∈ vocab, (2 : ℝ) ^ (-l w) ≤ 1) :
    -∑ w ∈ vocab, p w * Real.logb 2 (p w) ≤ ∑ w ∈ vocab, p w * l w := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have term (w : τ) (hw : w ∈ vocab) :
      -(p w * l w + p w * Real.logb 2 (p w)) * Real.log 2 ≤ (2 : ℝ) ^ (-l w) - p w := by
    have h := hp w hw
    have hq := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-l w)
    have bound := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq h)) h.le
    rw [Real.log_div hq.ne' h.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at bound
    unfold Real.logb
    field_simp [h.ne'] at bound
    field_simp [hlog.ne']
    nlinarith
  have bound := Finset.sum_le_sum term
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hnorm] at bound
  by_contra! h
  linarith [mul_pos (by linarith : 0 < -(∑ w ∈ vocab, p w * l w +
    ∑ w ∈ vocab, p w * Real.logb 2 (p w))) hlog]

end LingMath.Laws
