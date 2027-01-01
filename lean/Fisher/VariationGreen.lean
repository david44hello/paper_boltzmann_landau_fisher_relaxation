-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationGradient

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

variable {u g : Density}

/-- Integration of an infinitesimal rotation against invariant area. -/
theorem integral_spin (hu : COne u) (a : Sphere) (b : V) :
    (∫ z : Sphere, fderiv ℝ u z (spin a b z) ∂surf) = 0 := by
  have h := integral_deriv (integrable_const (μ := surf) (1 : ℝ))
    (rotation_smooth hu a b) (fun z => rotation_deriv a b z (hu.diff z))
  simp only [mul_one] at h
  have he : (fun t => ∫ z : Sphere, u (rotate a b t z) ∂surf) =
      (fun _ : ℝ => ∫ z : Sphere, u z ∂surf) :=
    funext fun t => integral_act (rotate a b t) (fun z => u z)
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem east_norm (i : Fin 3) : ‖east i‖ = 1 := by simp [east]

private def pole (i : Fin 3) : Sphere := ⟨east i, by simp [east_norm]⟩

private theorem resolution (x y : V) :
    ∑ i, ⟪x, east i⟫ * ⟪east i,y⟫ = ⟪x,y⟫ := by
  simpa [EuclideanSpace.basisFun_apply, east] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner x y

private theorem restore (x : V) : ∑ i, ⟪east i,x⟫ • east i = x := by
  simpa [EuclideanSpace.basisFun_apply, east] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x

private theorem spin_sum (x : Sphere) (b : V) :
    ∑ i, ⟪east i,(x : V)⟫ • spin (east i) b x = tanProj x b := by
  have he : ∑ i, ⟪east i,(x : V)⟫ * ⟪east i,(x : V)⟫ = 1 := by
    simpa only [real_inner_comm (east _) (x : V), real_inner_self_eq_norm_sq, sphere_unit,
      one_pow] using resolution x x
  simp only [spin, smul_sub, Finset.sum_sub_distrib, smul_smul]
  rw [← Finset.sum_smul, he, one_smul]
  simp_rw [mul_comm _ ⟪b,(x : V)⟫, mul_smul]
  rw [← Finset.smul_sum, restore]
  rfl

private theorem spin_trace (x : Sphere) (b : V) :
    ∑ i, ⟪east i, spin (east i) b x⟫ = -2 * ⟪b,(x : V)⟫ := by
  simp only [spin, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    east_norm, one_pow, mul_one, Finset.sum_sub_distrib]
  simp_rw [real_inner_comm (x : V) (east _)]
  rw [resolution, real_inner_comm b (x : V)]
  simp
  ring

private def coordTest (u : Density) (i : Fin 3) (y : V) := ⟪east i,y⟫ * u y

private theorem coordTest_one (hu : COne u) (i : Fin 3) : COne (coordTest u i) :=
  fun x => (contDiffAt_const.inner ℝ contDiffAt_id).mul (hu x)

private theorem coordTest_sum (hu : COne u) (x : Sphere) (b : V) :
    ∑ i, fderiv ℝ (coordTest u i) x (spin (east i) b x) =
      fderiv ℝ u x (tanProj x b) - 2 * ⟪b,(x : V)⟫ * u x := by
  have hd (i : Fin 3) : fderiv ℝ (coordTest u i) x =
      ⟪east i,(x : V)⟫ • fderiv ℝ u x + u x • innerSL ℝ (east i) :=
    ((innerSL ℝ (east i)).hasFDerivAt.mul (hu.diff x).hasFDerivAt).fderiv
  have he (i : Fin 3) (v : V) :
      fderiv ℝ (coordTest u i) x v =
        fderiv ℝ u x (⟪east i,(x : V)⟫ • v) + u x * ⟪east i,v⟫ := by
    rw [hd, map_smul]
    rfl
  simp only [he, Finset.sum_add_distrib, ← map_sum, spin_sum, ← Finset.mul_sum, spin_trace]
  ring

/-- The integral of a projected coordinate derivative includes the mean
curvature term for the two-dimensional sphere. -/
theorem integral_projected (hu : COne u) (b : V) :
    (∫ x : Sphere, fderiv ℝ u x (tanProj x b) - 2 * ⟪b,(x : V)⟫ * u x ∂surf) = 0 := by
  simp_rw [← coordTest_sum hu]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_spin (coordTest_one hu i) (pole i) b
  · intro i _
    exact int_sphere ((coordTest_one hu i).cont_deriv.clm_apply (by unfold spin; fun_prop))

private def component (g : Density) (b y : V) :=
  ⟪gradient g y,b⟫ - ⟪gradient g y,y⟫ * ⟪b,y⟫

private theorem component_one (hg : Smooth g) (b : V) : COne (component g b) := by
  intro x
  have h : ContDiffAt ℝ 1 (gradient g) (x : V) := (hg.grad x).of_le (by simp)
  exact (h.inner ℝ contDiffAt_const).sub
    ((h.inner ℝ contDiffAt_id).mul (contDiffAt_const.inner ℝ contDiffAt_id))

private theorem component_eq (g : Density) (b : V) (x : Sphere) :
    component g b x = ⟪tangential g x,b⟫ := by
  rw [component, tangential, inner_sub_left, real_inner_smul_left, real_inner_comm b (x : V)]

private theorem projected_eq (g : Density) (b : V) (x : Sphere) :
    fderiv ℝ g x (tanProj x b) = ⟪tangential g x,b⟫ := by
  rw [← inner_gradient_left, ← component_eq, tanProj, inner_sub_right, real_inner_smul_right,
    component, mul_comm]

private theorem component_deriv (hg : Smooth g) (b : V) (x : Sphere) (v : V) :
    fderiv ℝ (component g b) x v =
      ⟪fderiv ℝ (gradient g) x v, tanProj x b⟫ -
        ⟪gradient g x,(x : V)⟫ * ⟪b,v⟫ - ⟪gradient g x,v⟫ * ⟪b,(x : V)⟫ := by
  have hd := ((hg.grad x).differentiableAt (by simp)).hasFDerivAt
  have hid := hasFDerivAt_id (𝕜 := ℝ) (x : V)
  have hb := hasFDerivAt_const (𝕜 := ℝ) b (x : V)
  have H := (hd.inner ℝ hb).sub ((hd.inner ℝ hid).mul (hb.inner ℝ hid))
  change HasFDerivAt (component g b) _ (x : V) at H
  rw [H.fderiv]
  change (⟪gradient g x,(0 : V)⟫ + ⟪fderiv ℝ (gradient g) x v,b⟫) -
    (⟪gradient g x,(x : V)⟫ * (⟪b,v⟫ + ⟪(0 : V),(x : V)⟫) +
    ⟪b,(x : V)⟫ * (⟪gradient g x,v⟫ + ⟪fderiv ℝ (gradient g) x v,(x : V)⟫)) = _
  rw [inner_zero_right, inner_zero_left, tanProj, inner_sub_right, real_inner_smul_right]
  ring

private theorem component_hess (hg : Smooth g) (i : Fin 3) (x : Sphere) :
    fderiv ℝ (component g (east i)) x (tanProj x (east i)) =
      Hess g x i i - ⟪tangential g x,east i⟫ * ⟪east i,(x : V)⟫ := by
  let v := tanProj x (east i)
  have hv : ⟪v,(x : V)⟫ = 0 := by simp [v, tanProj, inner_sub_left, real_inner_smul_left]
  have he : ⟪east i,v⟫ = ⟪v,v⟫ := by
    calc
      _ = ⟪v,east i⟫ := real_inner_comm _ _
      _ = ⟪v,tanProj x (east i)⟫ := by
        rw [tanProj, inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]
  rw [component_deriv hg]
  change ⟪fderiv ℝ (gradient g) x v,v⟫ - ⟪gradient g x,(x : V)⟫ * ⟪east i,v⟫ -
    ⟪gradient g x,v⟫ * ⟪east i,(x : V)⟫ = _
  have hv' : ⟪gradient g x,v⟫ = ⟪tangential g x,east i⟫ := by
    rw [inner_gradient_left]
    exact projected_eq g _ x
  rw [he, hv']
  rfl

private def flux (g u : Density) (i : Fin 3) (y : V) := component g (east i) y * u y

private theorem flux_one (hg : Smooth g) (hu : COne u) (i : Fin 3) :
    COne (flux g u i) := fun x => (component_one hg _ x).mul (hu x)

private def fluxDiv (g u : Density) (i : Fin 3) (x : Sphere) : ℝ :=
  fderiv ℝ (flux g u i) x (tanProj x (east i)) - 2 * ⟪east i,(x : V)⟫ * flux g u i x

private theorem fluxDiv_cont (hg : Smooth g) (hu : COne u) (i : Fin 3) :
    Continuous (fluxDiv g u i) := by
  have ht : Continuous (fun x : Sphere => tanProj x (east i)) := by
    unfold tanProj
    fun_prop
  have ha : Continuous (fun x : Sphere => 2 * ⟪east i,(x : V)⟫) := by fun_prop
  exact ((flux_one hg hu i).cont_deriv.clm_apply ht).sub (ha.mul (flux_one hg hu i).cont)

private theorem fluxDiv_eq (hg : Smooth g) (hu : COne u) (i : Fin 3) (x : Sphere) :
    fluxDiv g u i x =
      Hess g x i i * u x + ⟪tangential g x,east i⟫ * ⟪east i,tangential u x⟫ -
        3 * (⟪tangential g x,east i⟫ * ⟪east i,(x : V)⟫) * u x := by
  have hd := ((component_one hg (east i)).diff x).hasFDerivAt.mul (hu.diff x).hasFDerivAt
  have he (v : V) : fderiv ℝ (flux g u i) x v =
      component g (east i) x * fderiv ℝ u x v + u x * fderiv ℝ (component g (east i)) x v := by
    change HasFDerivAt (flux g u i) _ (x : V) at hd
    rw [hd.fderiv]
    rfl
  rw [fluxDiv, he, flux, component_eq, component_hess hg, projected_eq,
    real_inner_comm (east i) (tangential u x)]
  ring

private theorem fluxDiv_sum (hg : Smooth g) (hu : COne u) (x : Sphere) :
    ∑ i, fluxDiv g u i x = lap g x * u x + ⟪tangential g x, tangential u x⟫ := by
  simp_rw [fluxDiv_eq hg hu]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    resolution, ← Finset.sum_mul, ← Finset.mul_sum, resolution, tangent_orthogonal,
    mul_zero, zero_mul, sub_zero]
  rfl

/-- Spherical integration by parts for the projected Hessian trace. -/
theorem green (hg : Smooth g) (hu : COne u) : Green g u := by
  have hi : Integrable (fun x : Sphere => lap g x * u x) surf :=
    int_sphere (hg.laplacian.mul hu.cont)
  have hj : Integrable (fun x : Sphere => ⟪tangential g x,tangential u x⟫) surf :=
    int_sphere (hg.one.tan.inner hu.tan)
  rw [Green, ← add_eq_zero_iff_eq_neg, ← integral_add hi hj]
  simp_rw [← fluxDiv_sum hg hu]
  rw [integral_finsetSum _ (fun i _ => int_sphere (fluxDiv_cont hg hu i))]
  exact Finset.sum_eq_zero fun i _ => integral_projected (flux_one hg hu i) (east i)

end Fisher.Variation
