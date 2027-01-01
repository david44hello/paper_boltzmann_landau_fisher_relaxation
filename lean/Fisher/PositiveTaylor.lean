-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

open scoped ContDiff RealInnerProductSpace

private lemma local_taylor_bound (f : Density) (hf : ContDiff ℝ 2 f)
    (x y : V) (C : ℝ) (hC : 0 < C) (hxy : ‖y - x‖ ≤ 1)
    (h2 : ∀ z : V, ‖z-x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) :
    f y ≤ f x + fderiv ℝ f x (y - x) + C * ‖y - x‖ ^ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ f) :=
    hf'.differentiable (by norm_num)
  have hs := convex_closedBall x ‖y - x‖
  have hx : x ∈ Metric.closedBall x ‖y - x‖ :=
    Metric.mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ Metric.closedBall x ‖y - x‖ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hr : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖z - x‖ ≤ ‖y - x‖ := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hbound : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    intro z hz
    exact h2 z ((hr z hz).trans hxy)
  have hdiff : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    calc
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ := by
        refine hs.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ => hdd w) hbound ?_ ?_ <;> assumption
      _ ≤ C * ‖y - x‖ :=
        mul_le_mul_of_nonneg_left (hr z hz) hC.le
  let g : Density := fun z => f z - fderiv ℝ f x z
  have dg : ∀ z, HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z := by
    intro z
    exact (hd z).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have hgb : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      ‖fderiv ℝ g z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    rw [(dg z).fderiv]
    exact hdiff z hz
  have hrest : ‖g y - g x‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
    refine hs.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (dg z).differentiableAt) hgb ?_ ?_ <;> assumption
  rw [Real.norm_eq_abs] at hrest
  have hle := (le_abs_self (g y - g x)).trans hrest
  dsimp [g] at hle
  rw [map_sub]
  linarith only [hle]

/-- Localized derivative bound for nonnegative smooth functions. -/
theorem positive_taylor (f : Density) (hf : ContDiff ℝ 2 f) (hp : ∀ x, 0 ≤ f x)
    (x : V) (C : ℝ) (hC : 0 < C) (h1 : ‖gradient f x‖ ≤ C)
    (h2 : ∀ z : V, ‖z-x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) :
    ‖gradient f x‖^2 ≤ 4 * C * f x := by
  let y : V := x - (1 / (2 * C)) • gradient f x
  have hy : y - x = -((1 / (2 * C)) • gradient f x) := by
    dsimp [y]
    abel
  have hn : ‖y - x‖ = (1 / (2 * C)) * ‖gradient f x‖ := by
    rw [hy, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * C))]
  have hxy : ‖y - x‖ ≤ 1 := by
    rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * C)]
    linarith only [h1, hC]
  have hlin : fderiv ℝ f x (y - x) =
      -(1 / (2 * C) * ‖gradient f x‖ ^ 2) := by
    rw [hy, map_neg, map_smul, smul_eq_mul, ← inner_gradient_left,
      real_inner_self_eq_norm_sq]
  have h := (hp y).trans (local_taylor_bound f hf x y C hC hxy h2)
  rw [hlin, hn] at h
  have heq :
      f x + -(1 / (2 * C) * ‖gradient f x‖ ^ 2) +
        C * ((1 / (2 * C)) * ‖gradient f x‖) ^ 2 =
      (4 * C * f x - ‖gradient f x‖ ^ 2) / (4 * C) := by
    field_simp
    <;> ring
  rw [heq, le_div_iff₀ (by positivity : 0 < 4 * C), zero_mul] at h
  exact sub_nonneg.mp h

end Fisher
