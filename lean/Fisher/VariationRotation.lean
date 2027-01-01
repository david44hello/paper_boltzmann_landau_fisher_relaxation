-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

open scoped Pointwise

/-- Action of an orthogonal transformation on the unit sphere. -/
def act (R : V ≃ₗᵢ[ℝ] V) : Sphere ≃ᵐ Sphere where
  toFun z := ⟨R z, by simp⟩
  invFun z := ⟨R.symm z, by simp⟩
  left_inv z := Subtype.ext (R.symm_apply_apply z)
  right_inv z := Subtype.ext (R.apply_symm_apply z)
  measurable_toFun := (R.continuous.comp continuous_subtypeVal).subtype_mk _ |>.measurable
  measurable_invFun := (R.symm.continuous.comp continuous_subtypeVal).subtype_mk _ |>.measurable

@[simp] theorem coe_act (R : V ≃ₗᵢ[ℝ] V) (z : Sphere) : (act R z : V) = R z := rfl

/-- Orthogonal invariance of normalized surface measure, via the defining cones. -/
theorem act_preserving (R : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (act R) surf surf := by
  refine ⟨(act R).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (act R).measurable hs, surf, smul_apply, smul_apply,
    Measure.toSphere_apply' _ ((act R).measurable hs), Measure.toSphere_apply' _ hs]
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' ((act R) ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, R z, ⟨act R z, hz, rfl⟩, (map_smul R r (z : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, he⟩
      refine ⟨r, hr, R.symm z, ⟨(act R).symm z, ?_, rfl⟩, R.injective ?_⟩
      · simpa using hz
      · rwa [map_smul, R.apply_symm_apply]
  rw [hc, R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

theorem integral_act (R : V ≃ₗᵢ[ℝ] V) (u : Sphere → ℝ) :
    (∫ z, u (act R z) ∂surf) = ∫ z, u z ∂surf :=
  (act_preserving R).integral_comp (act R).measurableEmbedding u

/-- Product of half-turns with axes through a pole and a moving direction. -/
def swing (x w : V) : V ≃ₗᵢ[ℝ] V :=
  (Submodule.reflection (ℝ ∙ x)).trans (Submodule.reflection (ℝ ∙ w))

theorem swing_same (x z : V) : swing x x z = z :=
  (Submodule.reflection_involutive (ℝ ∙ x)) z

theorem swing_apply (x w z : V) : swing x w z =
    (2 * (⟪w, Submodule.reflection (ℝ ∙ x) z⟫ / ⟪w,w⟫)) • w -
    Submodule.reflection (ℝ ∙ x) z := by
  change Submodule.reflection (ℝ ∙ w) _ = _
  rw [Submodule.reflection_singleton_apply, real_inner_self_eq_norm_sq]
  simp [mul_smul, two_smul]

theorem swing_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w z : E → V} {p : E} {n : ℕ∞ω} {x : V}
    (hw : ContDiffAt ℝ n w p) (hz : ContDiffAt ℝ n z p) (hne : w p ≠ 0) :
    ContDiffAt ℝ n (fun t => swing x (w t) (z t)) p := by
  have hr : ContDiffAt ℝ n (fun t => Submodule.reflection (ℝ ∙ x) (z t)) p :=
    (Submodule.reflection (ℝ ∙ x)).contDiff.contDiffAt.comp p hz
  have hpos : ⟪w p, w p⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  simp_rw [swing_apply]
  exact ((contDiffAt_const.mul ((hw.inner ℝ hr).div (hw.inner ℝ hw) hpos)).smul hw).sub hr

/-- Infinitesimal rotation in the plane of the pole and the direction. -/
def spin (x b z : V) : V := ⟪x,z⟫ • b - ⟪b,z⟫ • x

def rotate (x b : V) (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  swing x (x + (t / 2) • b)

@[simp] theorem rotate_zero (x b z : V) : rotate x b 0 z = z := by
  simp [rotate, swing_same]

theorem rotate_deriv (x : Sphere) (b z : V) :
    HasDerivAt (fun t => rotate x b t z) (spin x b z) 0 := by
  let w : ℝ → V := fun t => x.val + (t / 2) • b
  let y := Submodule.reflection (ℝ ∙ (x : V)) z
  have hw : HasDerivAt w ((1 / 2 : ℝ) • b) 0 :=
    ((((hasDerivAt_id' (0:ℝ)).div_const 2).smul_const b).const_add (x : V))
  have hw0 : w 0 = x := by simp [w]
  have hden : ⟪w 0, w 0⟫ ≠ 0 := by simp [hw0]
  have hn := hw.inner ℝ (hasDerivAt_const (0:ℝ) y)
  have hd := hw.inner ℝ hw
  have hr := (((hn.div hd hden).const_mul 2).smul hw).sub_const y
  unfold rotate
  simp_rw [swing_apply]
  convert hr using 1
  have hy : y = (2 * ⟪(x : V),z⟫) • (x : V) - z := by
    simp [y, Submodule.reflection_singleton_apply, two_smul, mul_smul]
  simp only [Pi.div_apply, hw0, hy, spin, inner_zero_right, zero_add, real_inner_smul_left,
    real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, sphere_unit,
    one_pow, div_one, real_inner_comm b (x : V)]
  module

theorem spin_tangent (x b z : V) : ⟪z, spin x b z⟫ = 0 := by
  rw [spin, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm z b, real_inner_comm z x]
  ring

theorem spin_pairing (x b : V) (z : Sphere) (g : Density) :
    fderiv ℝ g z (spin x b z) = ⟪b, transport z x (tangential g z)⟫ := by
  rw [← inner_gradient_left]
  have ht : ⟪tangential g z, spin x b z⟫ = ⟪gradient g z, spin x b z⟫ := by
    rw [tangential, inner_sub_left, real_inner_smul_left, spin_tangent, mul_zero, sub_zero]
  rw [← ht]
  simp only [spin, transport, inner_sub_right, real_inner_smul_right,
    real_inner_comm (z : V) x, real_inner_comm (tangential g z) b,
    real_inner_comm (tangential g z) x]
  ring

end Fisher.Variation
