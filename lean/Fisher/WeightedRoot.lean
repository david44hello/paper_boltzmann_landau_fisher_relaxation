-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.PositiveTaylor
public import Fisher.RootGrowth
public import Fisher.WeightIntegrable
public import Fisher.Round

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- A local second-order estimate controls the derivative of the square root
without a lower bound on the original density. -/
theorem weighted_root {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x : V, (1+‖x‖)^n *
      (‖gradient f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖) ≤ C) :
    MemLp (gradient (rootD f)) 2 volume ∧
    ∀ q : ℝ, 0 ≤ q → Integrable (fun x => ‖x‖^q * ‖gradient (rootD f) x‖^2) := by
  have hg := root_decay f hf hp h (positive_taylor f (hf.of_le (by simp)) (fun v => (hp v).le))
  have hs : ContDiff ℝ ∞ (rootD f) := hf.sqrt (fun v => (hp v).ne')
  have hc : Continuous (gradient (rootD f)) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hs.continuous_fderiv (by simp))
  have hm := (hc.norm.pow 2).measurable
  have hd : ∀ n : ℕ, ∃ C : ℝ, ∀ x : V, (1+‖x‖)^n * |‖gradient (rootD f) x‖^2| ≤ C := by
    intro n
    obtain ⟨C,hC⟩ := hg n
    refine ⟨C, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hC x
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_,
    fun q hq => (weight_integrable _ hm hd q hq).2⟩
  simpa using (weight_integrable _ hm hd 0 le_rfl).1

end Fisher
