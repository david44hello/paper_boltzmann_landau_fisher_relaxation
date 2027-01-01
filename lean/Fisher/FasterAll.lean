-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

theorem faster_all {γ q₀ : ℝ} (hg : γ < 2) (y : ℝ → ℝ) (hn : ∀ t ≥ 1, 0 ≤ y t)
    (h : ∀ q > q₀, ∃ C : ℝ, ∀ t ≥ 1, y t ≤
      C * (if 0 ≤ γ then (1+t)^(-q/(2-γ)) else (1+t)^(-(q-(2-γ))/(2-γ)))) :
    ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * y t) atTop (𝓝 0) := by
  intro N hN
  have hd : 0 < 2 - γ := sub_pos.mpr hg
  obtain ⟨q, hq⟩ := exists_gt (max q₀ ((2 - γ) * (N + 2)))
  obtain ⟨hq₀, hlarge⟩ := max_lt_iff.mp hq
  obtain ⟨C, hC⟩ := h q hq₀
  let p : ℝ := if 0 ≤ γ then -q / (2 - γ) else -(q - (2 - γ)) / (2 - γ)
  have hp' : p ≤ -1 - N := by
    unfold p
    split <;> apply (div_le_iff₀ hd).mpr <;> nlinarith only [hd, hlarge]
  have hp : N + p ≤ -1 := by linarith only [hp']
  have htop : Tendsto (fun t : ℝ => 1 + t) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    linarith
  have hinv : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hlim : Tendsto (fun t : ℝ => |C| * (1 + t)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul |C|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ t) N) (hn t ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have hb : 1 ≤ 1 + t := by linarith
    have hb0 : 0 < 1 + t := by linarith
    have hy : y t ≤ C * (1 + t) ^ p := by
      by_cases hγ : 0 ≤ γ <;> simpa [p, hγ] using hC t ht
    have hpow : t ^ N ≤ (1 + t) ^ N :=
      Real.rpow_le_rpow ht0 (by linarith) hN
    calc
      t ^ N * y t ≤ (1 + t) ^ N * (|C| * (1 + t) ^ p) := by
        apply mul_le_mul hpow _ (hn t ht) (Real.rpow_nonneg hb0.le N)
        exact hy.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg hb0.le p))
      _ = |C| * (1 + t) ^ (N + p) := by
        rw [Real.rpow_add hb0, mul_left_comm]
      _ ≤ |C| * (1 + t) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hb hp) (abs_nonneg C)
      _ = |C| * (1 + t)⁻¹ := by
        rw [Real.rpow_neg hb0.le, Real.rpow_one]

end Fisher
