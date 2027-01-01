-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailEnergy
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- A fixed smooth profile, zero on a neighbourhood of the unit ball
and equal to the energy outside the ball of radius two. -/
def profile (v : V) := ‖v‖^2 * Real.smoothTransition ((‖v‖^2 - 2)/2)

def cutoffTest (R : ℝ) (v : V) := R^2 * profile (R⁻¹ • v)

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have he : ContDiff ℝ ∞ (fun v : V => ‖v‖^2) := contDiff_id.norm_sq ℝ
  exact he.mul (Real.smoothTransition.contDiff.comp ((he.sub contDiff_const).div_const _))

theorem grad_smooth {ψ : Density} (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ 1 (gradient ψ) :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (h.fderiv_right (by simp))

theorem energy_gradient : gradient (fun x : V => ‖x‖^2) = (fun x => (2:ℝ) • x) := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, fderiv_norm_sq_apply, real_inner_smul_left]
  simp

theorem energy_hessian (v : V) :
    fderiv ℝ (gradient (fun x : V => ‖x‖^2)) v = (2:ℝ) • ContinuousLinearMap.id ℝ V := by
  rw [energy_gradient]
  exact ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul (2:ℝ)).fderiv

theorem profile_out {v : V} (hv : 2 < ‖v‖) : profile v = ‖v‖^2 := by
  unfold profile
  rw [Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ (‖v‖^2 - 2)/2), mul_one]

/-- Fixed Hessian bound for every rescaled cutoff, including the exterior
where the Hessian is twice the identity. -/
def profileBound : ℝ :=
  max (sSup ((fun v => ‖fderiv ℝ (gradient profile) v‖) '' Metric.closedBall (0:V) 2)) 2

theorem profileBound_pos : 0 < profileBound :=
  lt_of_lt_of_le zero_lt_two (le_max_right _ _)

theorem bounded_profile : Test profile profileBound := by
  have hd := grad_smooth profile_smooth
  have hc := (hd.continuous_fderiv one_ne_zero).norm
  have hC := (isCompact_closedBall (0:V) 2).bddAbove_image hc.continuousOn
  refine ⟨profile_smooth.differentiable (by simp), hd.differentiable one_ne_zero, fun v => ?_⟩
  unfold profileBound
  rcases le_or_gt ‖v‖ 2 with h|h
  · exact (le_csSup hC (mem_image_of_mem _ (show v ∈ Metric.closedBall (0:V) 2 by
      simpa [Metric.mem_closedBall]))).trans (le_max_left _ _)
  · have he : profile =ᶠ[𝓝 v] fun x => ‖x‖^2 :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
        (fun x hx => profile_out hx)
    rw [he.gradient.fderiv_eq, energy_hessian, norm_smul]
    simp

theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoffTest R) :=
  contDiff_const.mul (profile_smooth.comp (show ContDiff ℝ ∞ (fun x : V => R⁻¹ • x) by fun_prop))

theorem cutoff_gradient {R B : ℝ} (hR : 0 < R) (h : Test profile B) :
    gradient (cutoffTest R) = fun v => R • gradient profile (R⁻¹ • v) := by
  funext v
  have hs := (hasFDerivAt_id (𝕜 := ℝ) v).const_smul R⁻¹
  have hh := ((h.diff (R⁻¹ • v)).hasFDerivAt.comp v hs).const_mul (R^2)
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  unfold cutoffTest
  erw [hh.fderiv]
  change R^2 * fderiv ℝ profile (R⁻¹ • v) (R⁻¹ • w) = _
  rw [map_smul, smul_eq_mul]
  field_simp

theorem cutoff_test {R B : ℝ} (hR : 0 < R) (h : Test profile B) : Test (cutoffTest R) B := by
  refine ⟨(cutoff_smooth R).differentiable (by simp),
    (grad_smooth (cutoff_smooth R)).differentiable one_ne_zero, fun v => ?_⟩
  have hs := (hasFDerivAt_id (𝕜 := ℝ) v).const_smul R⁻¹
  have hh := ((h.grad (R⁻¹ • v)).hasFDerivAt.comp v hs).const_smul R
  have he : fderiv ℝ (gradient (cutoffTest R)) v = fderiv ℝ (gradient profile) (R⁻¹ • v) := by
    rw [cutoff_gradient hR h]
    erw [hh.fderiv]
    ext1 w
    change R • fderiv ℝ (gradient profile) (R⁻¹ • v) (R⁻¹ • w) = _
    rw [map_smul, smul_inv_smul₀ hR.ne']
  rw [he]
  exact h.bound _

theorem scaled_norm {R : ℝ} (hR : 0 < R) (v : V) : ‖R⁻¹ • v‖ = ‖v‖ / R := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), div_eq_mul_inv, mul_comm]

theorem cutoff_eq {R : ℝ} (hR : 0 < R) (v : V) : cutoffTest R v =
    ‖v‖^2 * Real.smoothTransition (((‖v‖ / R)^2 - 2)/2) := by
  unfold cutoffTest profile
  rw [scaled_norm hR, ← mul_assoc, show R^2 * (‖v‖ / R)^2 = ‖v‖^2 by field_simp]

theorem cutoff_zero {R : ℝ} (hR : 0 < R) {v : V} (hv : (‖v‖ / R)^2 ≤ 2) :
    cutoffTest R v = 0 := by
  rw [cutoff_eq hR, Real.smoothTransition.zero_of_nonpos (by linarith :
    ((‖v‖/R)^2 - 2)/2 ≤ 0), mul_zero]

theorem cutoff_localized {R : ℝ} (hR : 0 < R) : Localized (cutoffTest R) R := by
  right
  intro v hv
  have hv' : (‖v‖/R)^2 < 2 := by
    have h₀ : 0 ≤ ‖v‖/R := by positivity
    nlinarith [(div_le_one hR).mpr hv]
  have hc : Continuous (fun x : V => (‖x‖ / R)^2) := by fun_prop
  have he : cutoffTest R =ᶠ[𝓝 v] fun _ => (0:ℝ) :=
    (hc.continuousAt.eventually (gt_mem_nhds hv')).mono fun _ hx => cutoff_zero hR hx.le
  rw [he.gradient_eq, he.gradient.fderiv_eq]
  simp [gradient]

theorem cutoff_full {R : ℝ} (hR : 0 < R) {v : V} (hv : 2 * R < ‖v‖) :
    cutoffTest R v = ‖v‖^2 := by
  unfold cutoffTest
  rw [profile_out (by rw [scaled_norm hR]; exact (lt_div_iff₀ hR).mpr hv), scaled_norm hR]
  field_simp

theorem cutoff_sandwich {R : ℝ} (hR : 0 < R) (v : V) :
    outside (2*R) v ≤ cutoffTest R v ∧ cutoffTest R v ≤ outside R v := by
  constructor
  · unfold outside
    split
    next hv => exact (cutoff_full hR hv).ge
    next => rw [cutoff_eq hR]; exact mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)
  · unfold outside
    split
    · rw [cutoff_eq hR]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.smoothTransition.le_one _)
    next h =>
      apply le_of_eq
      apply cutoff_zero hR
      have h₀ : 0 ≤ ‖v‖/R := by positivity
      nlinarith [(div_le_one hR).mpr (le_of_not_gt h)]

end Fisher.LandauTail
