-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterAngle

@[expose] public section

/-!
For a force of order q > 2 the potential exponent is p = q − 1. The
coordinate x is the squared ratio of impact parameter to turning radius.
The reciprocal radial substitution identifies the deflection integral
with a decreasing function of x. Its inverse gives the impact parameter
at a prescribed angle and hence the angular cross-section.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace Fisher.Scatter

variable {p x r ρ t y : ℝ}

/-- Radius of closest approach in turning-point coordinates. -/
def radius (p x : ℝ) : ℝ := (1-x) ^ (-s p)

/-- Impact parameter in turning-point coordinates. -/
def impact (p x : ℝ) : ℝ := √(impactSq p x)

def radicand (p ρ r : ℝ) : ℝ := 1 - ρ^2 / r^2 - 1 / r^p

def IsTurningPoint (p ρ r : ℝ) : Prop := 0 < r ∧ radicand p ρ r = 0

theorem radius_pos (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < radius p x :=
  rpow_pos_of_pos (sub_pos.mpr hx.2) _

theorem impactSq_pos (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < impactSq p x :=
  mul_pos hx.1 (rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem impact_pos (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < impact p x :=
  sqrt_pos.mpr (impactSq_pos p hx)

theorem impact_sq (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : impact p x ^ 2 = impactSq p x :=
  sq_sqrt (impactSq_pos p hx).le

theorem impact_eq (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : impact p x = √x * radius p x := by
  apply (sqrt_eq_iff_eq_sq (impactSq_pos p hx).le (mul_nonneg (sqrt_nonneg _) (radius_pos p hx).le)).2
  rw [mul_pow, sq_sqrt hx.1.le, radius, ← rpow_two, ← rpow_mul (sub_nonneg.mpr hx.2.le)]
  rw [impactSq, show -s p * 2 = -2*s p by ring]

theorem turning_coordinate (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    (impact p x / radius p x)^2 = x := by
  rw [impact_eq p hx, mul_div_cancel_right₀ _ (radius_pos p hx).ne', sq_sqrt hx.1.le]

theorem radius_power (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    1 / (radius p x) ^ p = 1-x := by
  rw [radius, ← rpow_mul (sub_nonneg.mpr hx.2.le),
    show -s p * p = -1 by unfold s; field_simp, rpow_neg_one, one_div, inv_inv]

theorem isTurningPoint (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    IsTurningPoint p (impact p x) (radius p x) := by
  refine ⟨radius_pos p hx, ?_⟩
  rw [radicand, ← div_pow, turning_coordinate p hx, radius_power hp hx, sub_self]

theorem hasDerivAt_impactSq (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (impactSq p) (impactSlope p x) x := by
  have hx' := sub_pos.mpr hx.2
  have hid := hasDerivAt_id' x
  have hr := (hid.const_sub 1).rpow_const (p := -2*s p) (.inl hx'.ne')
  convert hid.mul hr using 1
  · rfl
  · unfold impactSlope
    rw [rpow_sub hx', rpow_one, show -2*s p = -(2*s p) by ring, rpow_neg hx'.le,
      rpow_add hx' 1, rpow_one]
    field_simp
    ring

theorem hasDerivAt_impact (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (impact p) (impactSlope p x / (2 * impact p x)) x :=
  (hasDerivAt_impactSq p hx).sqrt (impactSq_pos p hx).ne'

theorem impactSlope_pos (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < impactSlope p x :=
  div_pos (numerator_pos hp hx) (rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem strictMonoOn_impact (hp : 1 ≤ p) : StrictMonoOn (impact p) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hx => (hasDerivAt_impact p hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(hasDerivAt_impact p hx).deriv]
  exact div_pos (impactSlope_pos hp hx) (mul_pos two_pos (impact_pos p hx))

theorem impact_bijOn (hp : 1 ≤ p) : BijOn (impact p) (Ioo 0 1) (Ioi 0) := by
  refine ⟨fun _ hx => impact_pos p hx, (strictMonoOn_impact hp).injOn, ?_⟩
  intro ρ hρ
  change 0 < ρ at hρ
  have hs : 0 < 2*s p := mul_pos two_pos (s_pos hp)
  let g := fun x : ℝ => x - ρ^2 * (1-x) ^ (2*s p)
  have hg : Continuous g := by
    unfold g
    exact continuous_id.sub (continuous_const.mul
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hs.le))
  have h0 : 0 ∈ Ioo (g 0) (g 1) := by
    simp [g, zero_rpow hs.ne']
    positivity
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn h0
  have hx' := sub_pos.mpr hx.2
  refine ⟨x, hx, (sqrt_eq_iff_eq_sq (impactSq_pos p hx).le hρ.le).2 ?_⟩
  rw [impactSq, show -2*s p = -(2*s p) by ring, rpow_neg hx'.le, ← div_eq_mul_inv,
    div_eq_iff (by positivity)]
  exact sub_eq_zero.mp he

theorem strictMonoOn_radicand (hp : 1 ≤ p) (ρ : ℝ) :
    StrictMonoOn (radicand p ρ) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  have h₁ : ρ^2 / b^2 ≤ ρ^2 / a^2 := by gcongr
  have h₂ : 1 / b^p < 1 / a^p :=
    one_div_lt_one_div_of_lt (by positivity) (rpow_lt_rpow ha.le hab (by positivity))
  unfold radicand
  linarith

theorem turningPoint_unique (hp : 1 ≤ p) (hr : IsTurningPoint p ρ r)
    (ht : IsTurningPoint p ρ t) : r = t :=
  (strictMonoOn_radicand hp ρ).injOn hr.1 ht.1 (hr.2.trans ht.2.symm)

/-- Turning-point coordinate of a positive impact parameter. -/
def impactParam (p : ℝ) : ℝ → ℝ := Function.invFunOn (impact p) (Ioo 0 1)

theorem impactParam_mem (hp : 1 ≤ p) (hρ : 0 < ρ) : impactParam p ρ ∈ Ioo (0:ℝ) 1 :=
  (impact_bijOn hp).surjOn.mapsTo_invFunOn hρ

theorem impact_impactParam (hp : 1 ≤ p) (hρ : 0 < ρ) : impact p (impactParam p ρ) = ρ :=
  (impact_bijOn hp).invOn_invFunOn.right hρ

theorem impactParam_impact (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    impactParam p (impact p x) = x :=
  (impact_bijOn hp).invOn_invFunOn.left hx

def turningPoint (p ρ : ℝ) : ℝ := radius p (impactParam p ρ)

theorem turningPoint_spec (hp : 1 ≤ p) (hρ : 0 < ρ) :
    IsTurningPoint p ρ (turningPoint p ρ) := by
  have h := isTurningPoint hp (impactParam_mem hp hρ)
  rwa [impact_impactParam hp hρ] at h

theorem turningPoint_iff (hp : 1 ≤ p) (hρ : 0 < ρ) :
    IsTurningPoint p ρ r ↔ r = turningPoint p ρ := by
  exact ⟨fun h => turningPoint_unique hp h (turningPoint_spec hp hρ),
    fun h => h.symm ▸ turningPoint_spec hp hρ⟩

theorem contDiffOn_impact (p : ℝ) : ContDiffOn ℝ ∞ (impact p) (Ioo 0 1) := by
  intro x hx
  have h0 := sub_pos.mpr hx.2
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.sqrt _ (impactSq_pos p hx).ne'
  unfold impactSq
  fun_prop (disch := positivity)

theorem hasDerivAt_impactParam (hp : 1 ≤ p) (hρ : 0 < ρ) :
    HasDerivAt (impactParam p) (impactSlope p (impactParam p ρ) / (2 * ρ))⁻¹ ρ := by
  have hx := impactParam_mem hp hρ
  have hm : StrictMonoOn (impactParam p) (Ioi 0) := by
    intro a ha b hb hab
    apply lt_of_not_ge
    intro h
    have hle := (strictMonoOn_impact hp).monotoneOn
      (impactParam_mem hp hb) (impactParam_mem hp ha) h
    rw [impact_impactParam hp ha, impact_impactParam hp hb] at hle
    exact hab.not_ge hle
  have hc : ContinuousAt (impactParam p) ρ := by
    apply hm.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hρ)
    apply mem_of_superset (isOpen_Ioo.mem_nhds hx)
    exact fun x h => ⟨impact p x, impact_pos p h, impactParam_impact hp h⟩
  have hd := hasDerivAt_impact p hx
  rw [impact_impactParam hp hρ] at hd
  apply hd.of_local_left_inverse hc (div_pos (impactSlope_pos hp hx) (by positivity)).ne'
  filter_upwards [Ioi_mem_nhds hρ] with z hz
  exact impact_impactParam hp hz

/-- Integrand of the radial deflection integral with unit potential normalization. -/
def radialDensity (p ρ r : ℝ) : ℝ := 1 / (r^2 * √(radicand p ρ r))

/-- Deflection angle as a function of impact parameter. -/
def deflection (p ρ : ℝ) : ℝ :=
  π - 2 * ρ * ∫ r in Ioi (turningPoint p ρ), radialDensity p ρ r

theorem radicand_factor (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    radicand p (impact p x) (radius p x / t) = (1-t) * Q p x t := by
  have hr := radius_pos p hx
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have he : impact p x ^ 2 / (radius p x / t)^2 = x * t^2 := by
    rw [← div_pow, div_div_eq_mul_div, mul_comm (impact p x), mul_div_assoc, mul_pow,
      turning_coordinate p hx, mul_comm]
  have hf : 1 / (radius p x / t)^p = (1-x) * t^p := by
    rw [div_rpow hr.le ht0.le, div_div_eq_mul_div, mul_comm 1,
      mul_div_assoc, radius_power hp hx, mul_comm]
  rw [radicand, he, hf, Q, f, ite_eq_right ht.2.ne]
  field_simp
  ring

private theorem radial_change_bij (hr : 0 < r) :
    BijOn (fun t => r / t) (Ioo (0:ℝ) 1) (Ioi r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    show r < r/t
    rw [lt_div_iff₀ ht.1]
    exact mul_lt_of_lt_one_right hr ht.2
  · intro a ha b hb he
    simpa [hr.ne'] using congrArg (fun u => r / u) he
  · intro u hu
    have hru : r < u := hu
    have hu0 := hr.trans hru
    exact ⟨r/u, ⟨div_pos hr hu0, (div_lt_one hu0).mpr hru⟩, by field_simp⟩

private theorem radial_change_deriv (r : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun u => r/u) (-r / t^2) (Ioo 0 1) t := by
  apply HasDerivAt.hasDerivWithinAt
  simpa using! (hasDerivAt_const t r).div (hasDerivAt_id' t) ht.1.ne'

private theorem radial_change_density (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    EqOn (fun t => |-radius p x / t^2| • radialDensity p (impact p x) (radius p x / t))
      (fun t => angleDensity p x t / impact p x) (Ioo 0 1) := by
  intro t ht
  have hx0 := hx.1
  have hr := radius_pos p hx
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hq := Q_ge_one hp (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht)
  have hn : -radius p x / t^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  dsimp only
  rw [smul_eq_mul, radialDensity, radicand_factor hp hx ht, sqrt_mul ht1.le, angleDensity,
    abs_of_nonpos hn, impact_eq p hx]
  field_simp

/-- The reciprocal substitution transforms the improper radial integral into
the finite turning-point integral, including integrability at both ends. -/
theorem radial_integral (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (radialDensity p (impact p x)) (Ioi (radius p x)) ∧
    (∫ r in Ioi (radius p x), radialDensity p (impact p x) r) = A p x / impact p x := by
  have hb := radial_change_bij (radius_pos p hx)
  have hd := fun (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) => radial_change_deriv (radius p x) ht
  have he := radial_change_density hp hx
  rw [← hb.image_eq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hb.injOn,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hb.injOn,
    integrableOn_congr_fun he measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
    integral_div]
  exact ⟨(angleDensity_integrable hp hx).div_const _, rfl⟩

theorem radial_integrable (hp : 1 ≤ p) (hρ : 0 < ρ) :
    IntegrableOn (radialDensity p ρ) (Ioi (turningPoint p ρ)) := by
  have hi := (radial_integral hp (impactParam_mem hp hρ)).1
  rwa [impact_impactParam hp hρ] at hi

theorem deflection_impact (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    deflection p (impact p x) = theta p x := by
  rw [deflection, turningPoint, impactParam_impact hp hx, (radial_integral hp hx).2, theta]
  have := impact_pos p hx
  field_simp

theorem deflection_eq (hp : 1 ≤ p) (hρ : 0 < ρ) :
    deflection p ρ = theta p (impactParam p ρ) := by
  have h := deflection_impact hp (impactParam_mem hp hρ)
  rwa [impact_impactParam hp hρ] at h

theorem deflection_mem (hp : 1 ≤ p) (hρ : 0 < ρ) : deflection p ρ ∈ Ioo (0:ℝ) π := by
  rw [deflection_eq hp hρ]
  exact theta_mem hp (impactParam_mem hp hρ)

theorem hasDerivAt_deflection (hp : 1 ≤ p) (hρ : 0 < ρ) :
    HasDerivAt (deflection p) (-G p (impactParam p ρ) * (2 * ρ) /
      impactSlope p (impactParam p ρ)) ρ := by
  have hd := (hasDerivAt_theta hp (impactParam_mem hp hρ)).comp ρ (hasDerivAt_impactParam hp hρ)
  rw [inv_div, ← mul_div_assoc] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hρ] with u hu
  exact deflection_eq hp hu

theorem strictAntiOn_deflection (hp : 1 ≤ p) : StrictAntiOn (deflection p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ h => (hasDerivAt_deflection hp h).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro ρ hρ
  have hx := impactParam_mem hp hρ
  rw [(hasDerivAt_deflection hp hρ).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (G_pos hp hx))
    (mul_pos two_pos hρ)) (impactSlope_pos hp hx)

/-- Inverse of the physical deflection angle on the open angular interval. -/
def impactAtAngle (p y : ℝ) : ℝ := impact p (angleParam p y)

theorem impactAtAngle_pos (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) : 0 < impactAtAngle p y :=
  impact_pos p (angleParam_mem hp hy)

theorem deflection_impactAtAngle (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    deflection p (impactAtAngle p y) = y := by
  rw [impactAtAngle, deflection_impact hp (angleParam_mem hp hy), theta_angleParam hp hy]

theorem impactAtAngle_deflection (hp : 1 ≤ p) (hρ : 0 < ρ) :
    impactAtAngle p (deflection p ρ) = ρ :=
  (strictAntiOn_deflection hp).injOn (impactAtAngle_pos hp (deflection_mem hp hρ)) hρ
    (deflection_impactAtAngle hp (deflection_mem hp hρ))

theorem deflection_bijOn (hp : 1 ≤ p) : BijOn (deflection p) (Ioi 0) (Ioo 0 π) :=
  ⟨fun _ h => deflection_mem hp h, (strictAntiOn_deflection hp).injOn,
    fun y hy => ⟨impactAtAngle p y, impactAtAngle_pos hp hy, deflection_impactAtAngle hp hy⟩⟩

theorem hasDerivAt_impactAtAngle (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    HasDerivAt (impactAtAngle p) (impactSlope p (angleParam p y) / (2 * impactAtAngle p y) *
      (-G p (angleParam p y))⁻¹) y :=
  (hasDerivAt_impact p (angleParam_mem hp hy)).comp y (hasDerivAt_angleParam hp hy)

/-- The parametric cross-section is the impact-parameter Jacobian of the
inverse of the radial deflection integral. -/
theorem angularKernel_eq_crossSection (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    angularKernel p (cos y) = -impactAtAngle p y / sin y * deriv (impactAtAngle p) y := by
  have hr := impactAtAngle_pos hp hy
  have hg := G_pos hp (angleParam_mem hp hy)
  have hs := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  rw [angularKernel, arccos_cos hy.1.le hy.2.le, paramKernel, theta_angleParam hp hy,
    (hasDerivAt_impactAtAngle hp hy).deriv]
  field_simp

end Fisher.Scatter
