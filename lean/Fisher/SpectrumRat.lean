-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- The rational spectral comparison from values at 6, 10 and 12. -/
theorem spectral_rational {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ψ : ℝ → ℝ)
    (h6 : ψ 6 = 6 / ((1-s)*(2-s)))
    (h12 : ψ 12 = (22+2*s^2) / ((1-s)*(2-s)*(3-s)))
    (hc : ConcaveOn ℝ (Ici 0) ψ) :
    3 < (31-3*s+2*s^2) / (3*(3-s)) ∧
    (31-3*s+2*s^2) / (3*(3-s)) ≤ 3*ψ 10 / ψ 6 := by
  have h₁ : 0 < 1 - s := sub_pos.mpr hs1
  have h₂ : 0 < 2 - s := by linarith
  have h₃ : 0 < 3 - s := by linarith
  have hψ : 0 < ψ 6 := by
    rw [h6]
    positivity
  constructor
  · apply (lt_div_iff₀ (show 0 < 3 * (3 - s) by positivity)).2
    nlinarith only [hs, sq_nonneg s]
  · have hconc := hc.2
      (show (6 : ℝ) ∈ Ici 0 by norm_num [Set.mem_Ici])
      (show (12 : ℝ) ∈ Ici 0 by norm_num [Set.mem_Ici])
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show (1 / 3 : ℝ) * 6 + 2 / 3 * 12 = 10 by norm_num] at hconc
    apply (le_div_iff₀ hψ).2
    calc
      _ = ψ 6 + 2 * ψ 12 := by
        rw [h6, h12]
        field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃]
        <;> ring
      _ ≤ 3 * ψ 10 := by linarith only [hconc]

end Fisher
