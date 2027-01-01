-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open Polynomial
open scoped InnerProductSpace

private lemma axis_integrable {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => g (coord axis x)) surf :=
  (hg.comp (coord_continuous axis)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma height_polynomial (p : ℝ[X]) :
    (∫ x, p.eval (coord axis x) ∂surf) = (∫ t in (-1:ℝ)..1, p.eval t) / 2 := by
  induction p using Polynomial.induction_on' with
  | monomial k c =>
    simp only [eval_monomial, integral_const_mul, intervalIntegral.integral_const_mul,
      height_moments]
    ring
  | add p q hp hq =>
    simp only [eval_add]
    rw [integral_add (axis_integrable p.continuous) (axis_integrable q.continuous),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _), hp, hq]
    ring

lemma height_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g (coord axis x) ∂surf) = (∫ t in (-1:ℝ)..1, g t) / 2 := by
  by_contra h
  let ε := |(∫ x, g (coord axis x) ∂surf) - (∫ t in (-1:ℝ)..1, g t) / 2| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn ε he
  have h₁ : ‖∫ x, p.eval (coord axis x) - g (coord axis x) ∂surf‖ ≤ ε * surf.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (hp _ (abs_le.mp (height_bound x))).le
  have h₂ : ‖∫ t in (-1:ℝ)..1, p.eval t - g t‖ ≤ ε * |(1:ℝ) - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact (hp t (Ioc_subset_Icc_self ht)).le
  rw [integral_sub (axis_integrable p.continuous) (axis_integrable hg), height_polynomial,
    Real.norm_eq_abs, probReal_univ, mul_one] at h₁
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), Real.norm_eq_abs] at h₂
  norm_num at h₂
  have h₃ : |(∫ x, g (coord axis x) ∂surf) - (∫ t in (-1:ℝ)..1, g t) / 2| ≤ 2 * ε := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂]
  unfold ε at he h₃
  linarith

/-- Archimedes' projection formula for normalized area on the two-sphere. -/
theorem uniform_height (u : V) (hu : ‖u‖ = 1) :
    Measure.map (fun x : Sphere => ⟪u,(x : V)⟫) surf =
    (2:ℝ≥0∞)⁻¹ • (volume.restrict (Icc (-1:ℝ) 1)) := by
  let A := (ℝ ∙ (u-axis))ᗮ.reflection
  have he : A.symm u = axis := Submodule.reflection_sub (hu.trans axis_norm.symm)
  have := (volume.restrict (Icc (-1:ℝ) 1)).smul_finite
    (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ⊤)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  change (∫ t, f t ∂Measure.map (coord u) surf) = _
  rw [integral_map (coord_continuous u).measurable.aemeasurable
    f.continuous.aestronglyMeasurable,
    ← sphere_integral_invariant A (g := fun x => f (coord u x))
      (f.continuous.comp (coord_continuous u))]
  simp_rw [coord_rotate, he]
  rw [height_continuous f.continuous, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  simp [div_eq_mul_inv, mul_comm]

end Fisher.Sharp
