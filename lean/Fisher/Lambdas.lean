-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private theorem cutoff_integral_pos {δ : ℝ} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi δ))
    (hp : ∀ t ∈ Ioi δ, 0 < f t) :
    0 < ∫ t in Ioi δ, f t := by
  have hn : ∀ᵐ t ∂volume.restrict (Ioi δ), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  refine (integral_pos_iff_support_of_nonneg_ae hn hi).2 ?_
  have hsub : Ioi δ ⊆ Function.support f := by
    intro t ht
    exact (hp t ht).ne'
  have hm := measure_mono (μ := volume.restrict (Ioi δ)) hsub
  rw [Measure.restrict_apply measurableSet_Ioi, inter_self] at hm
  have hpos : 0 < volume (Ioi δ) := by
    apply isOpen_Ioi.measure_pos volume
    exact ⟨δ + 1, show δ < δ + 1 by linarith⟩
  exact hpos.trans_le hm

private theorem cutoff_integral_tendsto {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun δ : ℝ => ∫ t in Ioi δ, f t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  change Integrable f (volume.restrict (Ioi (0 : ℝ))) at hi
  have h :
      Tendsto
        (fun δ : ℝ =>
          ∫ t, (Ioi δ).indicator f t ∂volume.restrict (Ioi (0 : ℝ)))
        (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    · exact Eventually.of_forall fun δ =>
        hi.aestronglyMeasurable.indicator measurableSet_Ioi
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioi δ
      · simp only [Set.indicator_of_mem ht, le_refl]
      · simp only [Set.indicator_of_notMem ht, norm_zero, norm_nonneg]
    · exact hi.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmem : Iio t ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds
          (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio t from ht))
      have hc : Tendsto (fun _ : ℝ => f t) (𝓝[>] 0) (𝓝 (f t)) :=
        tendsto_const_nhds
      refine hc.congr' ?_
      filter_upwards [hmem] with δ hδ
      exact (Set.indicator_of_mem (show t ∈ Ioi δ from hδ) f).symm
  refine h.congr' ?_
  have hright : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hright] with δ hδ
  have hsub : Ioi δ ⊆ Ioi (0 : ℝ) :=
    Ioi_subset_Ioi (le_of_lt (show 0 < δ from hδ))
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub]

/-- Spectral ratios for bounded mixtures converge to the full ratio. -/
theorem cutoff_ratios (w : ℝ → ℝ)
    (hw : ∀ t > 0, 0 < w t)
    (hi : ∀ x : ℝ, 0 ≤ x → IntegrableOn (fun t => (1 - Real.exp (-t*x))*w t) (Ioi 0)) :
    let P := fun δ x : ℝ => ∫ t in Ioi δ, (1 - Real.exp (-t*x))*w t
    (∀ δ : ℝ, 0 ≤ δ → 0 < P δ 6 ∧ P δ 6 < P δ 10 ∧ 3 < 3 * P δ 10 / P δ 6) ∧
    Tendsto (fun δ => 3 * P δ 10 / P δ 6) (𝓝[>] 0) (𝓝 (3 * P 0 10 / P 0 6)) := by
  intro P
  have hiδ (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
      Integrable (fun t => (1 - Real.exp (-t*x))*w t)
        (volume.restrict (Ioi δ)) :=
    (hi x hx).mono_set (Ioi_subset_Ioi hδ)
  have h6 (δ : ℝ) (hδ : 0 ≤ δ) : 0 < P δ 6 := by
    apply cutoff_integral_pos (hiδ δ 6 hδ (by norm_num))
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hδ ht
    refine mul_pos (sub_pos.mpr ?_) (hw t ht0)
    exact Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · intro δ hδ
    have h6i := hiδ δ 6 hδ (by norm_num)
    have h10i := hiδ δ 10 hδ (by norm_num)
    have hlt : P δ 6 < P δ 10 := by
      apply sub_pos.mp
      dsimp only [P]
      rw [← integral_sub h10i h6i]
      refine cutoff_integral_pos ?_ ?_
      · exact h10i.sub h6i
      · intro t ht
        have ht0 : 0 < t := lt_of_le_of_lt hδ ht
        apply sub_pos.mpr
        apply mul_lt_mul_of_pos_right _ (hw t ht0)
        apply sub_lt_sub_left
        exact Real.exp_lt_exp.mpr (by linarith)
    refine ⟨h6 δ hδ, hlt, (lt_div_iff₀ (h6 δ hδ)).2 ?_⟩
    exact mul_lt_mul_of_pos_left hlt (by norm_num)
  · have ht6 : Tendsto (fun δ => P δ 6) (𝓝[>] 0) (𝓝 (P 0 6)) :=
      cutoff_integral_tendsto (hi 6 (by norm_num))
    have ht10 : Tendsto (fun δ => P δ 10) (𝓝[>] 0) (𝓝 (P 0 10)) :=
      cutoff_integral_tendsto (hi 10 (by norm_num))
    exact (tendsto_const_nhds.mul ht10).div ht6 (h6 0 le_rfl).ne'

end Fisher
