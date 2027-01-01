-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationRotation
public import Fisher.VariationParam

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

variable {g G : Density} {h : Kernel}

theorem rotation_smooth (hg : COne g) (x : Sphere) (b : V) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : Sphere,
      ContDiffAt ℝ 1 (fun p : ℝ × V => g (rotate x b p.1 p.2)) (t, (z : V)) := by
  have hw : Continuous (fun t : ℝ => (x : V) + (t/2) • b) := by fun_prop
  have hn : (x : V) + ((0:ℝ)/2) • b ≠ 0 := by
    simp only [zero_div, zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by simp)
  filter_upwards [hw.continuousAt.eventually_ne hn] with t ht z
  exact (hg (act (rotate x b t) z)).comp (t, (z : V))
    (swing_smooth (x := x) (w := fun p : ℝ × V => (x : V) + (p.1 / 2) • b)
      (by fun_prop) contDiffAt_snd ht)

theorem rotation_deriv (x : Sphere) (b : V) (z : Sphere) (hg : DifferentiableAt ℝ g z) :
    HasDerivAt (fun t => g (rotate x b t z)) (fderiv ℝ g z (spin x b z)) 0 :=
  hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (rotate_deriv x b z) (rotate_zero _ _ _).symm

theorem jump_act (R : V ≃ₗᵢ[ℝ] V) (h : Kernel) (g : Density) (x : Sphere) :
    jump h g (act R x) =
      ∫ z : Sphere, (g (R z) - g (R x)) * h (cosine (x,z)) ∂surf := by
  rw [jump, ← integral_act R]
  simp only [coe_act, cosine, LinearIsometryEquiv.inner_map_map]

theorem spin_at_pole (x : Sphere) (b : V) (g : Density) :
    fderiv ℝ g x (spin x b x) = ⟪b, tangential g x⟫ := by
  rw [spin_pairing, transport, real_inner_comm (tangential g x) (x : V),
    tangent_orthogonal]
  simp

/-- Derivative along an explicit rotation, moving both arguments so the
zonal factor remains fixed even for a discontinuous kernel. -/
theorem jump_rotation_deriv (hi : IntegrableKernel h) (hg : Smooth g)
    (x : Sphere) (b : V) :
    HasDerivAt (fun t => jump h g (act (rotate x b t) x))
      ⟪b, ∫ z : Sphere, h (cosine (x,z)) • gradDiff g (x,z) ∂surf⟫ 0 := by
  let u := fun p : ℝ × V => g (rotate x b p.1 p.2) - g (rotate x b p.1 x)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : Sphere, ContDiffAt ℝ 1 u (t, (z : V)) := by
    filter_upwards [rotation_smooth hg.one x b] with t ht z
    have he : ContDiffAt ℝ 1 (fun p : ℝ × V => (p.1, (x : V))) (t, (z : V)) := by fun_prop
    have H := (ht x).comp (f := fun p : ℝ × V => (p.1, (x : V))) (t, (z : V)) he
    exact (ht z).sub H
  have hd (z : Sphere) :
      HasDerivAt (fun t => u (t, (z : V))) ⟪b, gradDiff g (x,z)⟫ 0 := by
    have H := (rotation_deriv x b z (hg.one.diff z)).sub
      (rotation_deriv x b x (hg.one.diff x))
    rw [spin_pairing x b z, spin_at_pole] at H
    simp only [gradDiff, inner_sub_right]
    exact H
  simp_rw [jump_act]
  rw [← integral_inner (gradDiff_int hi hg x)]
  simp_rw [real_inner_smul_right, mul_comm (h _)]
  exact integral_deriv (hi.slice x) hu hd

/-- Gradient identity for every differentiable ambient representative of the jump. -/
theorem gradient_of_jump (hi : IntegrableKernel h) (hg : Smooth g)
    (he : ∀ x : Sphere, G x = jump h g x)
    (x : Sphere) (hG : DifferentiableAt ℝ G x) :
    tangential G x = ∫ z : Sphere, h (cosine (x,z)) • gradDiff g (x,z) ∂surf := by
  apply ext_inner_left ℝ
  intro b
  have H := rotation_deriv x b x hG
  rw [spin_at_pole] at H
  have eq : (fun t => G (rotate x b t x)) =
      (fun t => jump h g (act (rotate x b t) x)) := funext fun t => he (act (rotate x b t) x)
  rw [eq] at H
  exact H.unique (jump_rotation_deriv hi hg x b)

def radial (y : V) := ‖y‖⁻¹ • y

private theorem radial_unit (x : Sphere) : radial x = x := by simp [radial]

private theorem radial_one (x : Sphere) : ContDiffAt ℝ 1 radial (x : V) := by
  have hx : (x : V) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem swing_pole (x : Sphere) {y : V} (hy : y ≠ 0) :
    swing x ((x : V) + radial y) x = radial y := by
  have hnorm : ‖(x : V)‖ = ‖-radial y‖ := by
    simp [radial, norm_smul, norm_ne_zero_iff.mpr hy]
  have hh := Submodule.reflection_sub hnorm
  rw [Submodule.reflection_orthogonal_apply, sub_neg_eq_add, neg_inj] at hh
  change Submodule.reflection (ℝ ∙ ((x : V) + radial y))
    (Submodule.reflection (ℝ ∙ (x : V)) (x : V)) = radial y
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]
  exact hh

/-- Radially constant extension of the spherical jump operator. -/
def jumpD (h : Kernel) (g : Density) (y : V) : ℝ :=
  ∫ z : Sphere, (g z - g (radial y)) * h ⟪radial y, (z : V)⟫ ∂surf

theorem jumpD_eq (h : Kernel) (g : Density) (x : Sphere) : jumpD h g x = jump h g x := by
  simp only [jumpD, radial_unit, jump, cosine]

theorem jumpD_one (hi : IntegrableKernel h) (hg : Smooth g) : COne (jumpD h g) := by
  intro x
  let R := fun y : V => swing x ((x : V) + radial y)
  let u := fun p : V × V => g (R p.1 p.2) - g (R p.1 x)
  have hx : (x : V) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hw : ContDiffAt ℝ 1 (fun y => (x : V) + radial y) (x : V) :=
    contDiffAt_const.add (radial_one x)
  have hn : (x : V) + radial x ≠ 0 := by
    rw [radial_unit, ← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hx
  have hu : ∀ᶠ y in 𝓝 (x : V), ∀ z : Sphere, ContDiffAt ℝ 1 u (y, (z : V)) := by
    filter_upwards [hw.eventually (by simp), hw.continuousAt.eventually_ne hn] with y hy hne z
    have ha : ContDiffAt ℝ 1 (fun p : V × V => (x : V) + radial p.1) (y, (z : V)) :=
      hy.comp (f := Prod.fst) (y, (z : V)) contDiffAt_fst
    exact ((hg.one (act (R y) z)).comp (y, (z : V))
      (swing_smooth (x := x) ha contDiffAt_snd hne)).sub
        ((hg.one (act (R y) x)).comp (y, (z : V))
          (swing_smooth (x := x) ha contDiffAt_const hne))
  apply (integral_smooth (hi.slice x) hu).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  have he : R y x = radial y := swing_pole x hy
  rw [jumpD, ← integral_act (R y)]
  simp only [coe_act, u, cosine, ← he, LinearIsometryEquiv.inner_map_map]

/-- Lemma 3.3(a), gradient of the jump with a possibly discontinuous zonal kernel. -/
theorem gradient_jump (hi : IntegrableKernel h) (hg : Smooth g) (x : Sphere) :
    tangential (jumpD h g) x =
      ∫ z : Sphere, h (cosine (x,z)) •
        (transport z x (tangential g z) - tangential g x) ∂surf :=
  gradient_of_jump hi hg (jumpD_eq h g) x ((jumpD_one hi hg).diff x)

end Fisher.Variation
