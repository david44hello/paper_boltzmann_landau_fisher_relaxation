-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology

namespace Fisher.Spectral

/- For a real shift between zero and one, compare the squared factors of Euler's
   product by weighted arithmetic and geometric means. The error from linear
   interpolation of a quadratic is at most 1/4. The factors below absorb this
   error and telescope to a number at most 4. -/

private def factor (z : ℂ) (k : ℕ) : ℝ := ‖z + k‖^2

private def correction (k : ℕ) : ℝ := (2*k + 4 : ℝ) / (2*k + 1)

private lemma factor_eq (z : ℂ) (k : ℕ) :
    factor z k = (z.re + k)^2 + z.im^2 := by
  rw [factor, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma factor_pos {z : ℂ} (hz : 1/2 ≤ z.re) (k : ℕ) : 0 < factor z k := by
  rw [factor_eq]
  have : 0 < z.re := by linarith
  positivity

private lemma correction_ge_one (k : ℕ) : 1 ≤ correction k := by
  rw [correction, le_div_iff₀ (by positivity)]
  linarith

private lemma correction_step {z : ℂ} (hz : 1/2 ≤ z.re) (k : ℕ) :
    correction (k+1) * (factor z k + 1/4) ≤ correction k * factor z k := by
  have h : (1/2 + (k : ℝ))^2 ≤ factor z k := by
    rw [factor_eq]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
  unfold correction
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma factor_step {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (k : ℕ) :
    correction (k+1) * factor z k * (factor z (k+1)) ^ s ≤
      correction k * factor (z + s) k * (factor z k) ^ s := by
  have hz' : 1/2 ≤ (z + s).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have harith : (1-s) * factor z k + s * factor z (k+1) ≤ factor (z + s) k + 1/4 := by
    simp only [factor_eq, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (s-1/2)]
  have ham := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht) hs
    (factor_pos hz k).le (factor_pos hz (k+1)).le (by ring)
  have h := (mul_le_mul_of_nonneg_left (ham.trans harith)
    (zero_le_one.trans (correction_ge_one (k+1)))).trans (correction_step hz' k)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (factor_pos hz k).le s))
  rw [Real.rpow_sub (factor_pos hz k), Real.rpow_one]
  have hp := Real.rpow_pos_of_pos (factor_pos hz k) s
  field_simp

private lemma product_bound {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (n : ℕ) :
    correction n * (∏ k ∈ range n, factor z k) * (factor z n)^s ≤
      4 * (∏ k ∈ range n, factor (z + s) k) * (‖z‖^2)^s := by
  induction n with
  | zero => norm_num [correction, factor]
  | succ n ih =>
    have hz' : 1/2 ≤ (z + s).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    rw [prod_range_succ, prod_range_succ]
    calc
      _ = (∏ k ∈ range n, factor z k) *
          (correction (n+1) * factor z n * (factor z (n+1))^s) := by ring
      _ ≤ (∏ k ∈ range n, factor z k) *
          (correction n * factor (z + s) n * (factor z n)^s) :=
        mul_le_mul_of_nonneg_left (factor_step hz hs ht n)
          (prod_nonneg fun k _ => (factor_pos hz k).le)
      _ = (correction n * (∏ k ∈ range n, factor z k) * (factor z n)^s) *
          factor (z + s) n := by ring
      _ ≤ (4 * (∏ k ∈ range n, factor (z + s) k) * (‖z‖^2)^s) * factor (z + s) n :=
        mul_le_mul_of_nonneg_right ih (factor_pos hz' n).le
      _ = _ := by ring

private lemma gammaSeq_norm_sq (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq z n‖^2 =
      ((n : ℝ)^z.re * n.factorial)^2 / ∏ k ∈ range (n+1), factor z k := by
  rw [Complex.GammaSeq, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast, div_pow, Complex.norm_prod, ← Finset.prod_pow]
  rfl

private lemma gammaSeq_bound {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq (z + s) n‖^2 ≤ 4 * ‖Complex.GammaSeq z n‖^2 * (‖z‖^2)^s := by
  have hz' : 1/2 ≤ (z + s).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hp := prod_pos (s := range (n+1)) fun k _ => factor_pos hz k
  have hq := prod_pos (s := range (n+1)) fun k _ => factor_pos hz' k
  have hN : ((n : ℝ)^s)^2 ≤ (factor z (n+1))^s := by
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm s,
      Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    rw [factor_eq]
    push_cast
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
  have h := (mul_le_mul (mul_le_mul_of_nonneg_right (correction_ge_one (n+1)) hp.le)
    hN (sq_nonneg _) (mul_nonneg (zero_le_one.trans (correction_ge_one _)) hp.le)).trans
      (product_bound hz hs ht (n+1))
  rw [one_mul] at h
  rw [gammaSeq_norm_sq _ hn, gammaSeq_norm_sq _ hn, Complex.add_re, Complex.ofReal_re,
    Real.rpow_add (Nat.cast_pos.mpr hn)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ((n : ℝ)^z.re * n.factorial))]

/-- A uniform bound for a forward Gamma shift throughout the half-plane. -/
theorem gamma_shift_upper {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ‖Complex.Gamma (z + s)‖^2 ≤ 4 * ‖Complex.Gamma z‖^2 * (‖z‖^2)^s := by
  exact le_of_tendsto_of_tendsto
    ((Complex.GammaSeq_tendsto_Gamma (z + s)).norm.pow 2)
    (((Complex.GammaSeq_tendsto_Gamma z).norm.pow 2).const_mul 4 |>.mul_const _)
    (eventually_gt_atTop (0 : ℕ) |>.mono fun _ hn => gammaSeq_bound hz hs ht hn)

/-- Lower bound obtained by applying the upper estimate to the complementary shift. -/
theorem gamma_shift_lower {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ‖Complex.Gamma z‖^2 * (‖z‖^2)^s ≤ 36 * ‖Complex.Gamma (z + s)‖^2 := by
  have hzn : 1/2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
  have hn : 0 < ‖z‖ := by linarith
  have hz' : 1/2 ≤ (z + s).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have h := gamma_shift_upper hz' (sub_nonneg.mpr ht) (sub_le_self 1 hs)
  rw [show z + ↑s + ↑(1-s : ℝ) = z + 1 by push_cast; ring,
    Complex.Gamma_add_one z (norm_pos_iff.mp hn), norm_mul, mul_pow] at h
  have hb : ‖z + s‖ ≤ 3 * ‖z‖ := by
    refine (norm_add_le z (s : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    linarith
  have hc : (‖z + s‖^2)^(1-s) ≤ 9 * (‖z‖^2)^(1-s) := by
    have hp : ‖z + s‖^2 ≤ 9 * ‖z‖^2 := by
      convert pow_le_pow_left₀ (norm_nonneg _) hb 2 using 1
      ring
    refine (Real.rpow_le_rpow (by positivity) hp (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (pow_pos hn 2) (1-s))
  calc
    _ = ‖z‖^2 * ‖Complex.Gamma z‖^2 := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one, mul_comm]
    _ ≤ _ := h.trans ((mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ 4 * ‖Complex.Gamma (z + s)‖^2)).trans_eq (by ring))

private lemma gamma_shift_norm {z : ℂ} (hz : 1/2 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ‖Complex.Gamma (z + s)‖ ≤ 2 * ‖Complex.Gamma z‖ * ‖z‖^s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, show (2 : ℝ)^2 = 4 by norm_num,
    ← Real.rpow_mul_natCast (norm_nonneg _), mul_comm s, Real.rpow_natCast_mul (norm_nonneg _)]
  exact gamma_shift_upper hz hs ht

/-- Growth of the symmetric Gamma quotient. The reciprocal recurrence also
    applies when the denominator is evaluated at zero. -/
theorem gamma_ratio_bound {w : ℂ} (hw : 1/2 ≤ w.re) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ‖Complex.Gamma (w + s) / Complex.Gamma (w - s)‖ ≤
      4 * (‖w‖ * ‖w - s + 1‖)^s := by
  have hw' : 1/2 ≤ (w - s + 1).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hn : w ≠ 0 := fun h => by norm_num [h] at hw
  have hg : 0 < ‖Complex.Gamma (w - s + 1)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hws : ‖w - s‖ ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith
  have h := gamma_shift_norm hw' hs ht
  rw [show w - s + 1 + s = w + 1 by ring, Complex.Gamma_add_one _ hn, norm_mul] at h
  rw [div_eq_mul_inv, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    norm_mul, norm_mul, norm_inv, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hg,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  calc
    _ ≤ (2 * ‖Complex.Gamma w‖ * ‖w‖^s) * ‖w‖ :=
      mul_le_mul (gamma_shift_norm hw hs ht) hws (norm_nonneg _) (by positivity)
    _ = (‖w‖ * ‖Complex.Gamma w‖) * (2 * ‖w‖^s) := by ring
    _ ≤ (2 * ‖Complex.Gamma (w - s + 1)‖ * ‖w - s + 1‖^s) * (2 * ‖w‖^s) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end Fisher.Spectral
