-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceRoot
public import Fisher.CovarianceIntegrability

@[expose] public section
noncomputable section
open MeasureTheory Filter Real
namespace Fisher.Covariance

def gaussianFactor (a x : ℝ) : ℝ :=
  (√(2 * π * a))⁻¹ * exp (-(2 * a)⁻¹ * x ^ 2)

/-- Centered Gaussian with diagonal covariance in the chosen frame. -/
def axisGaussian (θ : Fin 3 → ℝ) (x : V) : ℝ := ∏ i, gaussianFactor (θ i) (x i)

private theorem gaussian_factor_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < gaussianFactor a x := by
  unfold gaussianFactor
  positivity

private theorem gaussian_factor_mass {a : ℝ} (ha : 0 < a) :
    (∫ x, gaussianFactor a x) = 1 := by
  unfold gaussianFactor
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
    show π * (2 * a) = 2 * π * a by ring, inv_mul_cancel₀ (by positivity)]

private theorem gaussian_factor_log {a : ℝ} (ha : 0 < a) (x : ℝ) :
    log (gaussianFactor a x) =
      -(log (2 * π) + log a) / 2 - (2 * a)⁻¹ * x ^ 2 := by
  rw [gaussianFactor, log_mul (by positivity) (by positivity), log_exp, log_inv,
    log_sqrt (by positivity), log_mul (by positivity) ha.ne']
  ring

variable {θ : Fin 3 → ℝ} {μ : Measure V} {f : Density} {g : V → V}

theorem axis_gaussian_mass (hp : ∀ i, 0 < θ i) :
    (∫ x, axisGaussian θ x) = 1 := by
  let F : (Fin 3 → ℝ) → ℝ := fun x => ∏ i, gaussianFactor (θ i) (x i)
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).integral_comp' F
  refine he.trans ?_
  unfold F
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ)
    (fun i => gaussianFactor (θ i))]
  simp only [gaussian_factor_mass (hp _), Finset.prod_const_one]

private def correction (a x : ℝ) := -(log a) / 2 + (1 / 2 - (2 * a)⁻¹) * x ^ 2

private theorem gaussian_log_ratio (hp : ∀ i, 0 < θ i) (x : V) :
    log (axisGaussian θ x) - log (gauss x) = ∑ i, correction (θ i) (x i) := by
  rw [axisGaussian, log_prod (fun i _ => (gaussian_factor_pos (hp i) (x i)).ne'),
    gauss, log_mul (by positivity) (by positivity), log_rpow (by positivity), log_exp,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, gaussian_factor_log (hp _), correction]
  ring

private theorem correction_mean [IsProbabilityMeasure μ] (h : Axes μ θ)
    (hp : ∀ i, 0 < θ i) :
    Integrable (fun x => log (axisGaussian θ x) - log (gauss x)) μ ∧
    (∫ x, log (axisGaussian θ x) - log (gauss x) ∂μ) = -log (∏ i, θ i) / 2 := by
  have hi (i : Fin 3) : Integrable (fun x : V => correction (θ i) (x i)) μ :=
    (integrable_const _).add ((h.coord i).integrable_sq.const_mul _)
  have he (i : Fin 3) : (∫ x : V, correction (θ i) (x i) ∂μ) =
      -log (θ i) / 2 + (θ i - 1) / 2 := by
    unfold correction
    rw [integral_add (integrable_const _) ((h.coord i).integrable_sq.const_mul _),
      integral_const_mul, h.variance, integral_const]
    simp only [probReal_univ, one_smul]
    have hi' := (hp i).ne'
    field_simp
  simp only [gaussian_log_ratio hp]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), log_prod (fun i _ => (hp i).ne')]
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    h.trace_eq, Finset.sum_neg_distrib]
  norm_num

private theorem entropy_comparison {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hm : 0 < m) :
    p * (log q - log m) + p - q ≤ p * log (p / m) := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he]
    simpa using hq.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [log_div hq.ne' hp.ne', mul_sub p (q / p), mul_div_cancel₀ _ hp.ne'] at h
  rw [log_div hp.ne' hm.ne']
  linarith

private theorem gauss_mass : (∫ x, gauss x) = 1 := by
  have hp : ∀ _ : Fin 3, (0 : ℝ) < 1 := fun _ => one_pos
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (axis_gaussian_mass
    (θ := fun _ => 1) hp)
  have hq : 0 < axisGaussian (fun _ => 1) x :=
    Finset.prod_pos fun i _ => gaussian_factor_pos one_pos (x i)
  have he := gaussian_log_ratio (θ := fun _ => 1) hp x
  norm_num [correction, sub_eq_zero] at he
  exact (Real.log_injOn_pos hq (show 0 < gauss x by unfold gauss; positivity) he).symm

private theorem weighted_log_gauss (hf : Normalized f) :
    Integrable (fun x => f x * log (gauss x)) := by
  have hi : Integrable (fun x => ‖x‖ ^ 2 * f x) :=
    Integrable.of_integral_ne_zero (by rw [hf.energy]; norm_num)
  refine (((density_integrable hf).mul_const ((-(3 : ℝ) / 2) * log (2 * π))).sub
    (hi.div_const 2)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  conv_rhs =>
    rw [gauss, log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity)]
  ring

/-- The relative entropy integrand is absolutely integrable under the
normalization and finite Fisher information hypotheses. -/
theorem entropy_integrable (hf : Normalized f) (hg : RootGrad f g) :
    Integrable (fun x => f x * log (f x / gauss x)) := by
  have hi := density_integrable hf
  have hq := Integrable.of_integral_ne_zero (gauss_mass.trans_ne one_ne_zero)
  have hpos (x) : 0 < gauss x := by unfold gauss; positivity
  have hm := hi.aestronglyMeasurable.aemeasurable
  refine integrable_of_le_of_le ?_ ?_ ?_ (hi.sub hq)
    ((integrable_density_log_pos hf hg).sub (weighted_log_gauss hf))
  · exact (hm.mul (hm.div hq.aestronglyMeasurable.aemeasurable).log).aestronglyMeasurable
  · filter_upwards [hf.nonneg] with x hx
    simpa using entropy_comparison hx (hpos x) (hpos x)
  · filter_upwards [hf.nonneg] with x hx
    change f x * log (f x / gauss x) ≤ f x * max (log (f x)) 0 - f x * log (gauss x)
    rcases hx.eq_or_lt with he | he
    · simp [← he]
    rw [log_div he.ne' (hpos x).ne', mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (le_max_left _ _) hx) le_rfl

/-- Entropy controls the determinant of the covariance in principal axes. -/
theorem entropy_determinant (hf : Normalized f) (hg : RootGrad f g) (hp : Principal f) :
    exp (-2 * entropy f) ≤ ∏ i, variances f i := by
  let _ := law_probability hf
  have h := law_axes hf hp
  have hv := variance_pos h (density_score hf hg)
  obtain ⟨hi, he⟩ := correction_mean h hv
  rw [integrable_law hf] at hi
  rw [integral_law hf] at he
  have hq := axis_gaussian_mass hv
  have hqi := Integrable.of_integral_ne_zero (hq.trans_ne one_ne_zero)
  have hfi := density_integrable hf
  have hH := entropy_integrable hf hg
  have hb : (∫ x, f x * (log (axisGaussian (variances f) x) - log (gauss x)) + f x -
      axisGaussian (variances f) x) ≤ entropy f := by
    refine integral_mono_ae ((hi.add hfi).sub hqi) hH ?_
    filter_upwards [hf.nonneg] with x hx
    exact entropy_comparison hx
      (Finset.prod_pos fun i _ => gaussian_factor_pos (hv i) (x i)) (by unfold gauss; positivity)
  rw [integral_sub, integral_add hi hfi, he, hf.mass, hq] at hb
  · rw [← log_le_log_iff (exp_pos _) (Finset.prod_pos fun i _ => hv i), log_exp]
    linarith
  · exact hi.add hfi
  · exact hqi

end Fisher.Covariance
