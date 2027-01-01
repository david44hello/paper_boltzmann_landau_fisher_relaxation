-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private theorem hell_lipschitz_left {x z y : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    |(x-y)^2/(x+y) - (z-y)^2/(z+y)| ≤ 3 * |x-z| := by
  rcases hy.eq_or_lt with h | h
  · subst y
    have hsq (t : ℝ) : t ^ 2 / t = t := by
      by_cases ht : t = 0
      · simp [ht]
      · apply (div_eq_iff ht).2
        ring
    simp only [sub_zero, add_zero, hsq]
    linarith only [abs_nonneg (x - z)]
  · have hxy : 0 < x + y := add_pos_of_nonneg_of_pos hx h
    have hzy : 0 < z + y := add_pos_of_nonneg_of_pos hz h
    have hp : 0 < (x + y) * (z + y) := mul_pos hxy hzy
    have hle : y ^ 2 ≤ (x + y) * (z + y) := by
      rw [sq]
      exact mul_le_mul (le_add_of_nonneg_left hx) (le_add_of_nonneg_left hz)
        hy hxy.le
    have hr0 : 0 ≤ y ^ 2 / ((x + y) * (z + y)) :=
      div_nonneg (sq_nonneg y) hp.le
    have hr1 : y ^ 2 / ((x + y) * (z + y)) ≤ 1 := by
      apply (div_le_iff₀ hp).2
      simpa only [one_mul] using hle
    have hbound : |1 - 4 * (y ^ 2 / ((x + y) * (z + y)))| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith only [hr0, hr1]
    have heq :
        (x-y)^2/(x+y) - (z-y)^2/(z+y) =
          (1 - 4 * (y ^ 2 / ((x + y) * (z + y)))) * (x-z) := by
      field_simp [hxy.ne', hzy.ne'] <;> ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

theorem hell_lipschitz {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |(a-b)^2/(a+b) - (c-d)^2/(c+d)| ≤ 3 * (|a-c| + |b-d|) := by
  have h₁ := hell_lipschitz_left ha hc hb
  have h₂ := hell_lipschitz_left hb hd hc
  have hsymm (u v : ℝ) : (u-v)^2/(u+v) = (v-u)^2/(v+u) := by
    rw [add_comm u v, show (u-v)^2 = (v-u)^2 by ring]
  rw [hsymm b c, hsymm d c] at h₂
  rw [mul_add]
  exact (abs_sub_le _ ((c-b)^2/(c+b)) _).trans (add_le_add h₁ h₂)

end Fisher
