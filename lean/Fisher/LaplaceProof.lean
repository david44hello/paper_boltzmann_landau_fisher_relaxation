-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Spectral
public import Mathlib

@[expose] public section
noncomputable section

open Set Polynomial

namespace Fisher.LaplaceProof

/-! ## The three-term recurrence in the shifted variable -/

private lemma coeff_step (n k : ℕ) :
    ((k : ℤ) + 1)^2 * (shiftedLegendre n).coeff (k+1) =
      -((n : ℤ) - k) * (n + (k : ℤ) + 1) * (shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
  by_cases hk : k ≤ n
  · have ha := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    have hb := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n+k) n)
    rw [show n + k + 1 - n = k + 1 by omega] at hb
    push_cast [Nat.cast_sub hk] at ha hb
    rw [← Nat.add_assoc, pow_succ]
    calc
      _ = -((-1 : ℤ)^k) * ((n.choose (k+1) : ℤ) * (k+1)) *
          (((n+k+1).choose n : ℤ) * (k+1)) := by ring
      _ = _ := by rw [ha, ← hb]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

private lemma degree_step (n k : ℕ) :
    ((n : ℤ) + 1 - k) * (shiftedLegendre (n+1)).coeff k =
      (n + (k : ℤ) + 1) * (shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
  by_cases hk : k ≤ n+1
  · have ha := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n k)
    have hb := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (n+k) n)
    push_cast [Nat.cast_sub hk] at ha hb
    rw [show n + 1 + k = n + k + 1 by omega]
    calc
      _ = (-1 : ℤ)^k * (((n+1).choose k : ℤ) * (n + 1 - (k : ℤ))) *
          (n+k+1).choose (n+1) := by ring
      _ = (-1 : ℤ)^k * n.choose k * (((n+k+1).choose (n+1) : ℤ) * (n+1)) := by
        rw [← ha]
        ring
      _ = _ := by rw [← hb]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k), Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

private lemma shifted_recurrence (n : ℕ) :
    ((n+2 : ℕ) : ℤ[X]) * shiftedLegendre (n+2) + ((n+1 : ℕ) : ℤ[X]) * shiftedLegendre n =
      ((2*n+3 : ℕ) : ℤ[X]) * (shiftedLegendre (n+1) - 2 * (X * shiftedLegendre (n+1))) := by
  ext k
  rw [coeff_add, coeff_natCast_mul, coeff_natCast_mul, coeff_natCast_mul, coeff_sub, coeff_ofNat_mul]
  cases k with
  | zero =>
    simp [coeff_shiftedLegendre]
    ring
  | succ k =>
    rw [coeff_X_mul]
    -- Clearing the factor (k+1)² reduces all three coefficients to index k.
    -- The two changes of degree then express them in terms of the middle one.
    have h₀ := coeff_step n k
    have h₁ := coeff_step (n+1) k
    have h₂ := coeff_step (n+2) k
    have d₀ := degree_step n k
    have d₁ := degree_step (n+1) k
    push_cast at h₁ h₂ d₁ ⊢
    apply mul_left_cancel₀ (show ((k : ℤ)+1)^2 ≠ 0 by positivity)
    linear_combination
      (n + 2 : ℤ) * h₂ + (n + 1 : ℤ) * h₀ - (2*n + 3 : ℤ) * h₁ -
      (n + 2 : ℤ) * (n + (k : ℤ) + 3) * d₁ + (n + 1 : ℤ) * (n - (k : ℤ)) * d₀

/-- Bonnet's recurrence for the Legendre polynomials normalized at one. -/
theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    ((n : ℝ)+2) * Spectral.legendre (n+2) x + ((n : ℝ)+1) * Spectral.legendre n x =
      (2*(n : ℝ)+3) * x * Spectral.legendre (n+1) x := by
  have h := congrArg (aeval ((1-x)/2)) (shifted_recurrence n)
  simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, aeval_X] at h
  push_cast at h
  unfold Spectral.legendre
  linear_combination h

/-! ## The recurrence under the integral -/

private def phase (x u : ℝ) : ℂ :=
  x + Complex.I * (Real.cos u * Real.sqrt (1-x^2) : ℝ)

private def amplitude (x : ℝ) : ℂ :=
  Complex.I * Real.sqrt (1-x^2)

private lemma phase_eq (x u : ℝ) :
    phase x u = (x : ℂ) + amplitude x * Real.cos u := by
  rw [phase, amplitude, Complex.ofReal_mul]
  ring

private lemma amplitude_sq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    amplitude x ^ 2 = (x : ℂ)^2 - 1 := by
  have h : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  rw [amplitude, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h]
  push_cast
  ring

/- Multiplying by the sine gives a primitive that vanishes at both endpoints.
   Its derivative is the difference of the two sides of Bonnet's recurrence. -/
private lemma primitive_deriv (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (u : ℝ) :
    HasDerivAt (fun t => (amplitude x * Real.sin t * phase x t ^ (n+1)).re)
      (((n : ℝ)+2) * (phase x u ^ (n+2)).re + ((n : ℝ)+1) * (phase x u ^ n).re -
        (2*(n : ℝ)+3) * x * (phase x u ^ (n+1)).re) u := by
  have hz : HasDerivAt (phase x) (amplitude x * ↑(-Real.sin u)) u := by
    rw [show phase x = fun t => (x : ℂ) + amplitude x * Real.cos t from funext (phase_eq x)]
    exact ((Real.hasDerivAt_cos u).ofReal_comp.const_mul (amplitude x)).const_add (x : ℂ)
  have hd : HasDerivAt (fun t => amplitude x * Real.sin t * phase x t ^ (n+1))
      ((↑((n : ℝ)+2) : ℂ) * phase x u ^ (n+2) + (↑((n : ℝ)+1) : ℂ) * phase x u ^ n -
        (↑((2*(n : ℝ)+3) * x) : ℂ) * phase x u ^ (n+1)) u := by
    refine (((Real.hasDerivAt_sin u).ofReal_comp.const_mul (amplitude x)).mul
      (hz.pow (n+1))).congr_deriv ?_
    have ht : (Real.sin u : ℂ)^2 + (Real.cos u : ℂ)^2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq u
    simp only [Pi.pow_apply, Nat.add_sub_cancel, phase_eq]
    push_cast [-Complex.ofReal_sin, -Complex.ofReal_cos]
    linear_combination -(((n : ℂ)+1) * ((x : ℂ) + amplitude x * Real.cos u)^n) *
      (amplitude x ^ 2 * ht + amplitude_sq hx)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul] using hr

private def moment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Real.pi, (phase x u ^ n).re

private lemma moment_recurrence (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ((n : ℝ)+2) * moment (n+2) x + ((n : ℝ)+1) * moment n x =
      (2*(n : ℝ)+3) * x * moment (n+1) x := by
  have hi (c : ℝ) (m : ℕ) : IntervalIntegrable (fun u => c * (phase x u ^ m).re)
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  have h₀ := hi (n+1) n
  have h₁ := hi ((2*n+3)*x) (n+1)
  have h₂ := hi (n+2) (n+2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun u _ => primitive_deriv n hx u) ((h₂.add h₀).sub h₁)
  rw [intervalIntegral.integral_sub (h₂.add h₀) h₁, intervalIntegral.integral_add h₂ h₀] at h
  simpa only [intervalIntegral.integral_const_mul, Real.sin_pi, Real.sin_zero,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.zero_re, sub_zero, sub_eq_zero,
    moment] using h

private lemma moment_eq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    moment n x = Spectral.legendre n x * Real.pi := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [moment, Spectral.legendre, shiftedLegendre]
  | one =>
    have h : Spectral.legendre 1 x = x := by
      norm_num [Spectral.legendre, shiftedLegendre, Finset.sum_range_succ, Nat.choose, map_ofNat]
      ring
    rw [h]
    simp [moment, phase, Complex.mul_re, smul_eq_mul, mul_comm]
  | more n h₀ h₁ =>
    have h := moment_recurrence n hx
    rw [h₀, h₁] at h
    apply mul_left_cancel₀ (show (n : ℝ)+2 ≠ 0 by positivity)
    linear_combination h - Real.pi * legendre_recurrence n x

/-- Laplace's integral formula for every Legendre degree on the closed interval. -/
theorem identity : ∀ n : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
    Spectral.legendre n x = (∫ u in (0 : ℝ)..Real.pi,
      ((x + Complex.I * (Real.cos u * Real.sqrt (1-x^2) : ℝ) : ℂ)^n).re) / Real.pi := by
  intro n x hx
  exact (eq_div_iff Real.pi_ne_zero).mpr (moment_eq n hx).symm

end Fisher.LaplaceProof
