-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma inv_lower_bound {x : ℝ} (hx : 0 < x) :
    2 - x ≤ x⁻¹ := by
  rw [← one_div, le_div_iff₀ hx]
  nlinarith only [sq_nonneg (1 - x)]

/-- The entropy lower bound for the two small eigenvalues in dimension three. -/
theorem covariance_gap {a b c H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (htr : a + b + c = 3) (hdet : Real.exp (-2*H) ≤ a*b*c) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 2 / Real.sqrt 3 * Real.exp (-H) ≤ 3-c ∧
      3 ≤ a⁻¹ + b⁻¹ + c⁻¹ := by
  have hpos : 0 < a*b*c := lt_of_lt_of_le (Real.exp_pos _) hdet
  have ha' : 0 < a := by
    apply lt_of_le_of_ne ha
    intro h
    simp [← h] at hpos
  have hb' : 0 < b := by
    apply lt_of_le_of_ne hb
    intro h
    simp [← h] at hpos
  have hc' : 0 < c := by
    apply lt_of_le_of_ne hc
    intro h
    simp [← h] at hpos
  refine ⟨ha', hb', hc', ?_, ?_⟩
  · have he : Real.exp (-H) ^ 2 ≤ a*b*c := by
      rw [sq, ← Real.exp_add, show -H + -H = -2 * H by ring]
      exact hdet
    have hab : 4 * (a*b) ≤ (a+b)^2 := by
      nlinarith only [sq_nonneg (a - b)]
    have hc3 : c ≤ 3 := by
      linarith only [ha, hb, htr]
    have hs : 0 < Real.sqrt 3 := by positivity
    have hsq : (2 * Real.exp (-H))^2 ≤ ((a+b) * Real.sqrt 3)^2 := by
      calc
        (2 * Real.exp (-H))^2 = 4 * Real.exp (-H)^2 := by ring
        _ ≤ 4 * (a*b*c) := mul_le_mul_of_nonneg_left he (by norm_num)
        _ = (4 * (a*b)) * c := by ring
        _ ≤ (a+b)^2 * c := mul_le_mul_of_nonneg_right hab hc
        _ ≤ (a+b)^2 * 3 := mul_le_mul_of_nonneg_left hc3 (sq_nonneg _)
        _ = ((a+b) * Real.sqrt 3)^2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hs,
      show 3 - c = a + b by linarith only [htr]]
    exact le_of_sq_le_sq hsq (mul_nonneg (add_nonneg ha hb) hs.le)
  · linarith only [htr, inv_lower_bound ha', inv_lower_bound hb',
      inv_lower_bound hc']

end Fisher
