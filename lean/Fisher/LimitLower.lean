-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

theorem lower_limit_cut {g h : ℝ → ℝ} {L : ℝ} (ht : Tendsto g (𝓝[>] 0) (𝓝 L))
    (hb : ∀ d > 0, g d ≤ h d) :
    ENNReal.ofReal L ≤ Filter.liminf (fun d => ENNReal.ofReal (h d)) (𝓝[>] (0:ℝ)) := by
  have ht' : Tendsto (fun d => ENNReal.ofReal (g d)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp ht
  have hle : (fun d => ENNReal.ofReal (g d)) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => ENNReal.ofReal (h d)) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact ENNReal.ofReal_le_ofReal (hb d hd)
  rw [← ht'.liminf_eq]
  exact Filter.liminf_le_liminf hle

end Fisher
