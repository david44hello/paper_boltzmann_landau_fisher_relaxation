-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

theorem scatteringRatio_eq {s : ℝ} (hs : 0 < s) :
    scatteringRatio s = s / 4 * (2*s) ^ (2*s) := by
  rw [scatteringRatio, Real.rpow_add hs, Real.rpow_one, Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) hs.le]
  rw [div_div_eq_mul_div]
  norm_num
  ring

/-- On the entire very soft interval, one bound suffices in place of a subdivision. -/
theorem scatteringRatio_lower {s : ℝ} (hs : 3/4 ≤ s) :
    3/5 * s^2 ≤ scatteringRatio s := by
  have hs0 : 0 < s := by linarith
  have hx : 1 ≤ 2*s := by linarith
  have hr : 6/5 ≤ Real.sqrt (2*s) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have he : (2*s) * (6/5) ≤ (2*s)^(2*s) := by
    calc
      _ ≤ 2*s * Real.sqrt (2*s) := mul_le_mul_of_nonneg_left hr (by linarith)
      _ = (2*s) ^ ((1:ℝ) + 1/2) := by
        rw [Real.rpow_add (by linarith : 0 < 2*s), Real.rpow_one, Real.sqrt_eq_rpow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [scatteringRatio_eq hs0]
  convert mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ s/4) using 1
  ring

theorem rationalLower_ge_four {s : ℝ} (hs : 3/4 ≤ s) (hs1 : s ≤ 1) :
    4 ≤ rationalLower s := by
  unfold rationalLower
  rw [le_div_iff₀ (by linarith : 0 < 3 * (3-s))]
  nlinarith [sq_nonneg s]

/-- Theorem 3.5(b), the numerical margin, including its strict comparison. -/
theorem physical_margin {s L : ℝ} (hs : 3/4 ≤ s) (hs1 : s ≤ 1)
    (hL : rationalLower s ≤ L) :
    (25/24) * ((1-4*s)^2/4) ≤ scatteringRatio s * L ∧
    (1-4*s)^2/4 < (25/24) * ((1-4*s)^2/4) := by
  have hl := (rationalLower_ge_four hs hs1).trans hL
  have hsq : (1-4*s)^2 ≤ 9*s^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 7*s-1 by linarith)]
  have hp : 0 < (1-4*s)^2 := sq_pos_of_ne_zero (by linarith)
  constructor
  · calc
      _ ≤ 3/5*s^2*4 := by nlinarith
      _ ≤ _ := mul_le_mul (scatteringRatio_lower hs) hl (by norm_num)
        (le_trans (by positivity) (scatteringRatio_lower hs))
  · linarith

/-- The complementary range includes the Maxwell molecules exponent. -/
theorem physical_margin_easy {s : ℝ} (hs : 0 < s) (hs1 : s < 3/4) :
    (1-4*s)^2 / 4 < 1 := by
  nlinarith [mul_pos (show 0 < 3-4*s by linarith) (show 0 < 1+4*s by linarith)]

/-- The hypotheses in the margin test are attained inside the interval. -/
theorem margin_example : (25/24) * ((1-4*(4/5:ℝ))^2/4) ≤ scatteringRatio (4/5) * (249/55) := by
  exact (physical_margin (by norm_num) (by norm_num) (by norm_num [rationalLower])).1

end Fisher
