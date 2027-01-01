-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

open scoped RealInnerProductSpace

/-- The order-two azimuthal moment is sufficient for the full lower bound. -/
theorem azimuth_lower {f : Density} {b : Kernel} (hf : PositiveSphere f)
    (hb : AngularKernel b) (hi : Integrable (pairCost (jumpCost f) b) pairMeasure)
    (hfi : Integrable (fun x : Sphere => ‖logGrad f x‖^2 * f x) surf)
    (isotropic : ∀ (x : Sphere) (y : V), ⟪y,(x:V)⟫ = 0 →
      let a : Sphere → ℝ := fun z => (1-⟪(z:V),(x:V)⟫^2) * b (cosine (x,z))
      let c : Sphere → ℝ := fun z => ⟪(z:V),y⟫^2 * b (cosine (x,z))
      Integrable a surf ∧ Integrable c surf ∧
      (∫ z, a z ∂surf) = B₂ b ∧ (∫ z, c z ∂surf) = B₂ b/2 * ‖y‖^2) :
    B₂ b / 4 * sFisher f ≤ jumpK b f := by
  change Integrable (pairCost (jumpCost f) b) (surf.prod surf) at hi
  rw [sFisher, ← integral_const_mul, jumpK, pairMeasure, integral_prod _ hi]
  refine integral_mono_ae (hfi.const_mul (B₂ b / 4)) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae] with x hx
  let y : V := logGrad f x
  have hy : ⟪y, (x : V)⟫ = 0 :=
    tangent_orthogonal (fun v => Real.log (f v)) x
  let a : Sphere → ℝ := fun z =>
    (1 - ⟪(z : V), (x : V)⟫^2) * b (cosine (x, z))
  let c : Sphere → ℝ := fun z =>
    ⟪(z : V), y⟫^2 * b (cosine (x, z))
  have hm : Integrable a surf ∧ Integrable c surf ∧
      (∫ z, a z ∂surf) = B₂ b ∧
      (∫ z, c z ∂surf) = B₂ b / 2 * ‖y‖^2 :=
    isotropic x y hy
  obtain ⟨ha, hc, ha_eq, hc_eq⟩ := hm
  change B₂ b / 4 * (‖y‖^2 * f x) ≤
    ∫ z : Sphere, pairCost (jumpCost f) b (x, z) ∂surf
  calc
    B₂ b / 4 * (‖y‖^2 * f x) =
        ∫ z, (a z * ‖y‖^2 - c z) * (f x / 2) ∂surf := by
      rw [integral_mul_const, integral_sub (ha.mul_const (‖y‖^2)) hc,
        integral_mul_const, ha_eq, hc_eq]
      ring
    _ ≤ ∫ z : Sphere, pairCost (jumpCost f) b (x, z) ∂surf := by
      refine integral_mono_ae
        (((ha.mul_const (‖y‖^2)).sub hc).mul_const (f x / 2)) hx ?_
      refine Filter.Eventually.of_forall fun z => ?_
      have hbz : 0 ≤ b (cosine (x, z)) :=
        hb.2.1 _ (cosine_mem (x, z))
      have hl := cost_lower (z : V) (x : V) (logGrad f z) y
        (sphere_unit x) hy
      change (a z * ‖y‖^2 - c z) * (f x / 2) ≤
        cost (z : V) (x : V) (logGrad f z) y * f x / 2 * b (cosine (x, z))
      calc
        _ = ((1 - ⟪(z : V), (x : V)⟫^2) * ‖y‖^2 - ⟪(z : V), y⟫^2) *
            f x / 2 * b (cosine (x, z)) := by
          dsimp only [a, c]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hl (hf.2 x).le) (by norm_num)) hbz

end Fisher
