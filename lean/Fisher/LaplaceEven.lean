-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma sq_le_one_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have h' := abs_le.mp h
  nlinarith

private lemma normSq_eq {t u : ℝ} (ht : |t| ≤ 1) :
    let z : ℂ := t + Complex.I * (u * Real.sqrt (1 - t ^ 2) : ℝ)
    Complex.normSq z = 1 - (1 - u ^ 2) * (1 - t ^ 2) := by
  intro z
  have ht2 : t ^ 2 ≤ 1 := sq_le_one_of_abs_le_one ht
  have hre : z.re = t := by simp [z]
  have him : z.im = u * Real.sqrt (1 - t ^ 2) := by simp [z]
  rw [Complex.normSq_apply, hre, him]
  have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  calc
    t * t + u * Real.sqrt (1 - t ^ 2) * (u * Real.sqrt (1 - t ^ 2))
        = t ^ 2 + u ^ 2 * (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) := by ring
    _ = t ^ 2 + u ^ 2 * (1 - t ^ 2) := by rw [hsq]
    _ = 1 - (1 - u ^ 2) * (1 - t ^ 2) := by ring

private lemma abs_re_le_sqrt_normSq (w : ℂ) : |w.re| ≤ Real.sqrt (Complex.normSq w) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  nlinarith

private lemma abs_im_pow_le (z : ℂ) (h : Complex.normSq z ≤ 1) :
    ∀ m : ℕ, |(z ^ m).im| ≤ (m : ℝ) * |z.im|
  | 0 => by simp
  | m + 1 => by
      have hm := abs_im_pow_le z h m
      have hnorm_pow : Complex.normSq (z ^ m) ≤ 1 := by
        rw [map_pow]
        exact pow_le_one₀ (Complex.normSq_nonneg z) h
      have hre_z : |z.re| ≤ 1 := by
        calc |z.re| ≤ Real.sqrt (Complex.normSq z) := abs_re_le_sqrt_normSq z
          _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
          _ = 1 := Real.sqrt_one
      have hre_zm : |(z ^ m).re| ≤ 1 := by
        calc |(z ^ m).re| ≤ Real.sqrt (Complex.normSq (z ^ m)) := abs_re_le_sqrt_normSq (z ^ m)
          _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hnorm_pow
          _ = 1 := Real.sqrt_one
      rw [pow_succ, Complex.mul_im]
      calc
        |(z ^ m).re * z.im + (z ^ m).im * z.re|
            ≤ |(z ^ m).re * z.im| + |(z ^ m).im * z.re| := abs_add_le _ _
        _ = |(z ^ m).re| * |z.im| + |(z ^ m).im| * |z.re| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |z.im| + ((m : ℝ) * |z.im|) * 1 := by
            have h1 : |(z ^ m).re| * |z.im| ≤ 1 * |z.im| :=
              mul_le_mul_of_nonneg_right hre_zm (abs_nonneg _)
            have h2 : |(z ^ m).im| * |z.re| ≤ ((m : ℝ) * |z.im|) * 1 :=
              mul_le_mul hm hre_z (abs_nonneg _) (by positivity)
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * |z.im| := by push_cast; ring

private lemma one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (1 - x) ^ m ≤ (m : ℝ) * x
  | 0 => by simp
  | m + 1 => by
      have hm := one_sub_pow_le hx0 hx1 m
      have hpow_nonneg : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
      have hpow_le : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      calc
        1 - (1 - x) ^ (m + 1)
            = 1 - (1 - x) ^ m + x * (1 - x) ^ m := by rw [pow_succ]; ring
        _ ≤ (m : ℝ) * x + x * 1 := by
            have hx_mul : x * (1 - x) ^ m ≤ x * 1 :=
              mul_le_mul_of_nonneg_left hpow_le hx0
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * x := by push_cast; ring

private lemma re_two_mul_pow (z : ℂ) (m : ℕ) :
    1 - (z ^ (2 * m)).re = 1 - (Complex.normSq z) ^ m + 2 * ((z ^ m).im) ^ 2 := by
  have hpow : z ^ (2 * m) = (z ^ m) * (z ^ m) := by
    rw [← pow_add, two_mul]
  rw [hpow, Complex.mul_re, ← map_pow, Complex.normSq_apply]
  ring

theorem laplace_even_upper (m : ℕ) {t u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 1) :
    let z : ℂ := t + Complex.I * (u * Real.sqrt (1-t^2) : ℝ)
    1 - (z^(2*m)).re ≤ (1-t^2)*((m:ℝ)*(1-u^2)+2*m^2*u^2) := by
  intro z
  have ht2 : t ^ 2 ≤ 1 := sq_le_one_of_abs_le_one ht
  have hu2 : u ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hu
  have hnorm : Complex.normSq z = 1 - (1 - u ^ 2) * (1 - t ^ 2) := normSq_eq ht
  have hx0 : 0 ≤ (1 - u ^ 2) * (1 - t ^ 2) := mul_nonneg (by linarith) (by linarith)
  have hx1 : (1 - u ^ 2) * (1 - t ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg u, sq_nonneg t]
  have hnorm_le : Complex.normSq z ≤ 1 := by linarith
  have h1 : 1 - (Complex.normSq z) ^ m ≤ (m : ℝ) * ((1 - u ^ 2) * (1 - t ^ 2)) := by
    rw [hnorm]
    exact one_sub_pow_le hx0 hx1 m
  have him_bound : |(z ^ m).im| ≤ (m : ℝ) * |z.im| := abs_im_pow_le z hnorm_le m
  have him_sq : ((z ^ m).im) ^ 2 ≤ ((m : ℝ) * |z.im|) ^ 2 := by
    have hnonneg : 0 ≤ (m : ℝ) * |z.im| := by positivity
    nlinarith [abs_nonneg (z ^ m).im, sq_abs ((z ^ m).im)]
  have hzim : z.im = u * Real.sqrt (1 - t ^ 2) := by simp [z]
  have hzim_sq : |z.im| ^ 2 = u ^ 2 * (1 - t ^ 2) := by
    rw [sq_abs, hzim, mul_pow, Real.sq_sqrt (by linarith)]
  have h2 : 2 * ((z ^ m).im) ^ 2 ≤ 2 * (m : ℝ) ^ 2 * u ^ 2 * (1 - t ^ 2) := by
    calc
      2 * ((z ^ m).im) ^ 2 ≤ 2 * ((m : ℝ) * |z.im|) ^ 2 := by linarith
      _ = 2 * (m : ℝ) ^ 2 * |z.im| ^ 2 := by ring
      _ = 2 * (m : ℝ) ^ 2 * (u ^ 2 * (1 - t ^ 2)) := by rw [hzim_sq]
      _ = 2 * (m : ℝ) ^ 2 * u ^ 2 * (1 - t ^ 2) := by ring
  rw [re_two_mul_pow]
  linarith

end Fisher
