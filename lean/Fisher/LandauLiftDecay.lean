-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftEstimates

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

variable {f : Density} {K C M γ : ℝ}

private theorem continuous_form {s F : V × ℝ → Density}
    (hs : Continuous (Function.uncurry s)) (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    Continuous (fun x => form (s x) (F x)) := by
  have hc := hs.mul (lap_smooth hF).continuous
  let H := fun x (ξ : Sphere) => s x ξ * lap (F x) ξ
  have h : Continuous (Function.uncurry H) :=
    hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  simpa only [Measure.restrict_univ, H, form] using
    (continuous_parametric_integral_of_continuous (μ := surf) h isCompact_univ)

private theorem measurable_center (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (γ : ℝ) (i : Fin 3) : Measurable (centerFlux γ f i) := by
  have h := continuous_form (smooth_center hf hp i).continuous (smooth_fiber hf)
  exact ((measurable_snd.pow_const γ).mul (measurable_snd.pow_const (2:ℕ))).mul h.measurable

private theorem measurable_center_div (hg : SphereGreen)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (γ : ℝ) (i : Fin 3) : Measurable (centerDiv γ f i) := by
  let H := fun (r : ℝ) (m : V) => form (center f (m,r) i) (fiber f (m,r))
  have hc : Continuous (Function.uncurry H) :=
    (continuous_form (smooth_center hf hp i).continuous (smooth_fiber hf)).comp continuous_swap
  have hd := (measurable_fderiv_apply_const_with_param ℝ hc (east i)).comp measurable_swap
  have he : centerDiv γ f i = fun x => x.2 ^ γ * x.2 ^ 2 *
      fderiv ℝ (H x.2) x.1 (east i) := by
    funext x
    exact (center_flux_deriv hg hf hp γ x i).2.trans
      (congrArg (_ * ·) (center_form hg hf hp x i).2.symm)
  rw [he]
  exact ((measurable_snd.pow_const γ).mul (measurable_snd.pow_const (2:ℕ))).mul hd

private theorem positive_r : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

private theorem measurable_radius_div (hg : SphereGreen)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (γ : ℝ) : AEStronglyMeasurable (radiusDiv γ f) polarVolume := by
  let H := fun (m : V) (r : ℝ) => form (dilation (fiber f (m,r))) (fiber f (m,r))
  have hc : Continuous (Function.uncurry H) :=
    continuous_form (smooth_dilation hf hp).continuous (smooth_fiber hf)
  have hd := measurable_deriv_with_param hc
  have hm : Measurable (fun x : V × ℝ => x.2 ^ γ *
      ((γ+1) * H x.1 x.2 + x.2 * deriv (H x.1) x.2)) :=
    (measurable_snd.pow_const γ).mul
      ((measurable_const.mul hc.measurable).add (measurable_snd.mul hd))
  refine hm.aestronglyMeasurable.congr (positive_r.mono fun x hx => ?_)
  dsimp only [H]
  rw [(radius_flux_deriv hg hf hp γ x hx).2, (radius_form hg hf hp x hx).2]

private theorem power_four {x : V × ℝ} (γ : ℝ) (hr : 0 < x.2) :
    x.2 ^ γ * x.2^4 * weight x = polarWeight γ x := by
  rw [polarWeight, Real.rpow_add hr]
  norm_cast

theorem center_integrable (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (b : LogBound f K) (i : Fin 3) :
    Integrable (centerFlux γ f i) polarVolume ∧ Integrable (centerDiv γ f i) polarVolume := by
  have hi := polarWeight_integrable hlo hhi
  constructor
  · refine (hi.const_mul (2*K*(6*K+K^2)*C^2)).mono'
      (measurable_center hf hp γ i).aestronglyMeasurable (positive_r.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, centerFlux, abs_mul,
      abs_of_nonneg (show 0 ≤ x.2 ^ γ * x.2^2 by positivity), ← power_four γ hx]
    exact (mul_le_mul_of_nonneg_left (center_estimate b hg hf hp bf hx i).1
      (by positivity)).trans_eq (by ring)
  · refine (hi.const_mul ((2*K*(6*K+K^2) + K^2 + 2*K^3)*C^2)).mono'
      (measurable_center_div hg hf hp γ i).aestronglyMeasurable (positive_r.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, (center_flux_deriv hg hf hp γ x i).2, abs_mul,
      abs_of_nonneg (show 0 ≤ x.2 ^ γ * x.2^2 by positivity), ← power_four γ hx]
    exact (mul_le_mul_of_nonneg_left (center_estimate b hg hf hp bf hx i).2
      (by positivity)).trans_eq (by ring)

theorem radius_integrable (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (b : LogBound f K) : Integrable (radiusDiv γ f) polarVolume := by
  refine ((polarWeight_integrable hlo hhi).const_mul
    (((|γ+1|+2)*K*(6*K+K^2) + 4*K^2 + 2*K^3)*C^2)).mono'
    (measurable_radius_div hg hf hp γ) (positive_r.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, (radius_flux_deriv hg hf hp γ x hx).2,
    abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le γ), ← power_four γ hx]
  exact (mul_le_mul_of_nonneg_left (radius_estimate b hg hf hp bf hx γ).2
    (by positivity)).trans_eq (by ring)

theorem radius_limits (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (b : LogBound f K) (m : V) :
    Tendsto (fun r => radiusFlux γ f (m,r)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => radiusFlux γ f (m,r)) atTop (𝓝 0) := by
  have h (r : ℝ) (hr : 0 < r) :
      ‖radiusFlux γ f (m,r)‖ ≤ K*(6*K+K^2)*C^2 * (r * polarWeight γ (m,r)) := by
    rw [Real.norm_eq_abs, radiusFlux, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _),
      ← power_four (x := (m,r)) γ hr]
    dsimp only
    rw [Real.rpow_add hr γ 1, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (radius_estimate b hg hf hp bf (x := (m,r)) hr γ).1
      (by positivity : 0 ≤ r ^ γ * r)).trans_eq (by dsimp only; ring)
  obtain ⟨h₀,ht⟩ := polarWeight_limits hlo hhi m
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact ⟨squeeze_zero_norm' (hpos.mono h) (by simpa using h₀.const_mul (K*(6*K+K^2)*C^2)),
    squeeze_zero_norm' ((eventually_gt_atTop (0:ℝ)).mono h)
      (by simpa using ht.const_mul (K*(6*K+K^2)*C^2))⟩

theorem weak_integrable (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (b : LogBound f K) (ht : BoundedTest (test f) M) :
    Integrable (weakDensity γ f (test f)) polarVolume := by
  have hs : Continuous (Function.uncurry (pairSum (test f))) :=
    (ht.smooth.continuous.comp (f := fun z : (V × ℝ) × V => z.1.1 + (z.1.2 / 2) • z.2)
      (by fun_prop)).add (ht.smooth.continuous.comp
      (f := fun z : (V × ℝ) × V => z.1.1 - (z.1.2 / 2) • z.2) (by fun_prop))
  have hm : Measurable (weakDensity γ f (test f)) :=
    ((measurable_snd.pow_const (2:ℕ)).mul (measurable_const.mul
      (measurable_snd.pow_const γ))).mul (continuous_form hs (smooth_fiber hf)).measurable
  have hM := (norm_nonneg _).trans (ht.value 0)
  refine ((polarWeight_integrable hlo hhi).const_mul (4*M*(6*K+K^2)*C^2)).mono'
    hm.aestronglyMeasurable (positive_r.mono fun x hx => ?_)
  have hv (ξ : Sphere) : |pairSum (test f) x ξ| ≤ 2 * M := by
    rw [← Real.norm_eq_abs, pairSum, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (ht.value _) (ht.value _))
  change ‖x.2 ^ 2 * (2 * x.2 ^ γ) * form (pairSum (test f) x) (fiber f x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ x.2^2 * (2 * x.2 ^ γ) by positivity),
    ← power_four γ hx]
  exact (mul_le_mul_of_nonneg_left (b.form hf hp bf hx (by positivity) hv)
    (by positivity)).trans_eq (by ring)

/-- The fluxes, their derivatives and the full production are integrable.
No boundary hypothesis is required beyond the spatial estimates. -/
theorem boundary_of_bounds (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (b : LogBound f K) (ht : BoundedTest (test f) M) :
    Boundary γ f := by
  have hu := weak_integrable hlo hhi hf hp bf b ht
  have hc := center_integrable hg hlo hhi hf hp bf b
  have hr := radius_integrable hg hlo hhi hf hp bf b
  have hs : Integrable (fun x => ∑ i, centerDiv γ f i x) polarVolume :=
    integrable_finsetSum _ fun i _ => (hc i).2
  have h := radius_limits hg hlo hhi hf hp bf b
  refine ⟨⟨M, ht⟩, ?_, fun i => (hc i).1, fun i => (hc i).2, hr,
    fun m => (h m).1, fun m => (h m).2⟩
  refine ((hu.sub (hr.const_mul 8)).sub (hs.const_mul 2)).congr
    (positive_r.mono fun x hx => ?_)
  simp only [Pi.sub_apply, polar_balance hg hf hp γ x hx, add_sub_cancel_right]

end Fisher.LandauLift
