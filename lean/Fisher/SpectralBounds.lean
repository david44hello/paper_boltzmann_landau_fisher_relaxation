-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SpectralDensity
public import Fisher.SpectralGamma

@[expose] public section
noncomputable section

open scoped Real

namespace Fisher.Spectral

private lemma prefactor_eq {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    Real.Gamma (1 - s) * Real.sin (π*s) / (s * π^2 * Real.Gamma (1+s)) =
      1 / (π * Real.Gamma (1+s)^2) := by
  have hc := Real.sin_pos_of_pos_of_lt_pi (show 0 < π * s by positivity)
    (by nlinarith [Real.pi_pos])
  have hg := Real.Gamma_pos_of_pos hs
  have h := (eq_div_iff hc.ne').mp (Real.Gamma_mul_Gamma_one_sub s)
  rw [add_comm 1 s, Real.Gamma_add_one hs.ne']
  field_simp
  rw [mul_comm s π]
  linarith

private lemma gamma_le_one {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    Real.Gamma (1 + s) ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (sub_nonneg.mpr ht.le) hs.le
    (by ring : 1 - s + s = 1)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two,
    show (1 - s)*1 + s*2 = 1+s by ring, show (1 - s)*1 + s*1 = 1 by ring] at h
  exact h

private lemma tanh_lower {x : ℝ} (hx : 1 ≤ x) : 1/2 ≤ Real.tanh x := by
  rw [Real.tanh_eq, le_div_iff₀ (by positivity)]
  have h := (Real.exp_le_exp.mpr (neg_le_neg hx)).trans Real.exp_neg_one_lt_half.le
  linarith [Real.add_one_le_exp x]

private lemma halfLine_sq {r : ℝ} (hr : 1/4 ≤ r) :
    ‖halfLine (Real.sqrt (r-1/4))‖^2 = r := by
  rw [Complex.sq_norm, Complex.normSq_apply, halfLine_re, halfLine_im,
    Real.mul_self_sqrt (by linarith)]
  ring

/-- The hyperbolic tangent form separates the growth of the Gamma ratio. -/
theorem rho_mul_gamma_sq {s : ℝ} (hs : 0 < s) (ht : s < 1) (r : ℝ) :
    rho s r * Real.Gamma (1+s)^2 =
      Real.tanh (π * Real.sqrt (r-1/4)) *
      (‖Complex.Gamma (halfLine (Real.sqrt (r-1/4)) + s)‖^2 /
        ‖Complex.Gamma (halfLine (Real.sqrt (r-1/4)))‖^2) := by
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)
  have hc := Real.cosh_pos (π * Real.sqrt (r-1/4))
  rw [rho_eq s r hs.le, prefactor_eq hs ht, gamma_halfLine_norm_sq, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Explicit polynomial growth on the entire cut. -/
theorem rho_upper {s r : ℝ} (hs : 0 < s) (ht : s < 1) (hr : 1/4 < r) :
    rho s r ≤ 4 / Real.Gamma (1+s)^2 * r^s := by
  let y := Real.sqrt (r-1/4)
  let w := halfLine y
  have hw : 1/2 ≤ w.re := (halfLine_re y).ge
  have hw' : 0 < ‖Complex.Gamma w‖^2 :=
    pow_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))) _
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), rho_mul_gamma_sq hs ht]
  refine (mul_le_of_le_one_left (by positivity) (Real.tanh_lt_one _).le).trans ?_
  rw [div_le_iff₀ hw']
  have h := gamma_shift_upper hw hs.le ht.le
  rw [show ‖w‖^2 = r from halfLine_sq hr.le] at h
  exact h.trans_eq (by ring)

/-- A uniform estimate from the complementary Gamma shift. -/
theorem rho_lower_strong {s r : ℝ} (hs : 0 < s) (ht : s < 1) (hr : 1/2 ≤ r) :
    1/72 * r^s ≤ rho s r := by
  let y := Real.sqrt (r-1/4)
  let w := halfLine y
  have hw : 1/2 ≤ w.re := (halfLine_re y).ge
  have hw' : 0 < ‖Complex.Gamma w‖^2 :=
    pow_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))) _
  have hy : 1/2 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hx : 1 ≤ π * y := by nlinarith [Real.pi_gt_three]
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)
  have hgs : Real.Gamma (1+s)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hg.le (gamma_le_one hs ht) 2
  have h := gamma_shift_lower hw hs.le ht.le
  rw [show ‖w‖^2 = r from halfLine_sq (by linarith : 1/4 ≤ r)] at h
  have hq : r^s / 36 ≤ ‖Complex.Gamma (w + s)‖^2 / ‖Complex.Gamma w‖^2 := by
    rw [le_div_iff₀ hw']
    linarith
  have hr' : 1/4 < r := by linarith
  have hr0 : 0 < r := by linarith
  calc
    _ = 1/2 * (r^s / 36) := by ring
    _ ≤ rho s r * Real.Gamma (1+s)^2 := by
      rw [rho_mul_gamma_sq hs ht]
      exact mul_le_mul (tanh_lower hx) hq (by positivity) (by linarith [tanh_lower hx])
    _ ≤ _ := mul_le_of_le_one_right (rho_pos hs ht hr').le hgs

theorem rho_lower {s r : ℝ} (hs : 0 < s) (ht : s < 1) (hr : 1/2 ≤ r) :
    1/540 * r^s ≤ rho s r := by
  have : 0 < r := by linarith
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/540 ≤ 1/72)
    (by positivity)).trans (rho_lower_strong hs ht hr)

private theorem root_product_le {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (z : ℂ) :
    ‖(z + 1/4).sqrt + 1/2‖ * ‖(z + 1/4).sqrt + 1/2 - s + 1‖ ≤ 4 * (1 + ‖z‖) := by
  let u := (z + 1/4).sqrt
  have hu : ‖u‖^2 ≤ ‖z‖ + 1/4 := by
    have e : ‖u‖ = Real.sqrt ‖z + 1/4‖ := by
      simpa [u, Complex.sqrt, Real.sqrt_eq_rpow] using Complex.norm_cpow_inv_nat (z + 1/4) 2
    rw [e, Real.sq_sqrt (norm_nonneg _)]
    simpa using norm_add_le z (1/4 : ℂ)
  have ha : ‖u + 1/2‖ ≤ ‖u‖ + 1/2 := by simpa using norm_add_le u (1/2 : ℂ)
  have hb : ‖u + 1/2 - s + 1‖ ≤ ‖u‖ + 3/2 := by
    rw [show u + 1/2 - s + 1 = (u + 1/2) + ↑(1-s : ℝ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  refine (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans ?_
  nlinarith [sq_nonneg (‖u‖ - 1), norm_nonneg z]

/-- Global growth on the principal branch, with an explicit constant for fixed s. -/
theorem psiC_bound {s : ℝ} (hs : 0 < s) (ht : s < 1) (z : ℂ) :
    ‖psiC s z‖ ≤ ((16 * (Real.Gamma (1-s) / Real.Gamma (1+s)) + 1) / s) * (1 + ‖z‖)^s := by
  let w := (z + 1/4).sqrt + 1/2
  have hw : 1/2 ≤ w.re := by
    unfold w
    rw [Complex.add_re, Complex.sqrt, Complex.cpow_inv_two_re]
    norm_num
    positivity
  have hb : ‖Complex.Gamma (w + s) / Complex.Gamma (w - s)‖ ≤ 16 * (1 + ‖z‖)^s := by
    refine (gamma_ratio_bound hw hs.le ht.le).trans ?_
    have h := Real.rpow_le_rpow (by positivity) (root_product_le hs.le ht.le z) hs.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)] at h
    calc
      _ ≤ 4 * ((4:ℝ)^s * (1 + ‖z‖)^s) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 4 * (4 * (1 + ‖z‖)^s) := by
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) ht.le
      _ = _ := by ring
  have hc : 0 ≤ Real.Gamma (1-s) / Real.Gamma (1+s) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  rw [psiC, symbolAt, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have h1 : 1 ≤ (1 + ‖z‖)^s := Real.one_le_rpow (by simp) hs.le
  exact (add_le_add (mul_le_mul_of_nonneg_left hb hc) h1).trans_eq (by ring)

end Fisher.Spectral
