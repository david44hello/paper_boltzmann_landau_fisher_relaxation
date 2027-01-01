-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpHeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open Real

lemma height_integral {u : V} (hu : ‖u‖ = 1) {g : ℝ → ℝ}
    (hg : Measurable g) :
    (∫ x : Sphere, g ⟪u,(x : V)⟫ ∂surf) = (∫ t in (-1:ℝ)..1, g t) / 2 := by
  have hm : Measurable fun x : Sphere => ⟪u,(x : V)⟫ := by fun_prop
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, uniform_height u hu,
    integral_smul_measure, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]
  simp [div_eq_mul_inv, mul_comm]

lemma slope_continuous (n : ℕ) : Continuous (slope n) := by
  unfold slope
  fun_prop

lemma polar_continuous (n : ℕ) : Continuous fun a => profileEnergy n (cos a) * sin a := by
  have hs := slope_continuous n
  have hf := (profile_smooth n).continuous
  have hp (a : ℝ) : profile n (cos a) ≠ 0 := by linarith [(profile_range n (abs_cos_le_one a)).1]
  unfold profileEnergy
  fun_prop (disch := exact hp _)

theorem polar_fisher (n : ℕ) :
    sFisher (chebyshev n) = (∫ a in (0:ℝ)..π, profileEnergy n (cos a) * sin a) / 2 := by
  have hg : Measurable (profileEnergy n) := by
    have hs := (slope_continuous n).measurable
    have hf := (profile_smooth n).continuous.measurable
    unfold profileEnergy
    fun_prop
  change (∫ x, energy (chebyshev n) x ∂surf) = _
  simp_rw [energy_eq]
  rw [height_integral axis_norm hg]
  have hcont : ContinuousOn (profileEnergy n) (cos '' uIcc 0 π) := by
    refine ContinuousOn.div (g := profile n) ?_ (profile_smooth n).continuous.continuousOn ?_
    · have hs := slope_continuous n
      fun_prop
    · rintro _ ⟨a, _, rfl⟩
      linarith [(profile_range n (abs_cos_le_one a)).1]
  have he := intervalIntegral.integral_comp_mul_deriv' (f := cos) (f' := fun a => -sin a)
    (fun x _ => hasDerivAt_cos x) (by fun_prop) hcont
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, cos_zero, cos_pi] at he
  rw [intervalIntegral.integral_symm, ← he, neg_neg]

private lemma middle_sine {a : ℝ} (ha : a ∈ Icc (π/4) (3*π/4)) :
    1/2 ≤ sin a ∧ 1/2 ≤ sin a ^ 2 := by
  have h : sin (π/4) ≤ sin a := by
    rcases le_total a (π/2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h ha.1
    rw [← sin_pi_sub a]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith [ha.2])
  rw [sin_pi_div_four] at h
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]

private lemma middle_lower (n : ℕ) {a : ℝ} (ha : a ∈ Icc (π/4) (3*π/4)) :
    (n:ℝ)^2 / 24 * sin (2*n*a)^2 - 1/12 ≤ profileEnergy n (cos a) * sin a := by
  obtain ⟨hs, hs2⟩ := middle_sine ha
  have hc : (sin a * cos a * cos (2*n*a))^2 ≤ 1/4 := by
    rw [show sin a * cos a = sin (2*a)/2 by rw [sin_two_mul]; ring]
    have h₁ : sin (2*a)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (2*a), sq_nonneg (cos (2*a))]
    have h₂ : cos (2*n*a)^2 ≤ 1 := by
      nlinarith [sin_sq_add_cos_sq (2*n*a), sq_nonneg (sin (2*n*a))]
    rw [mul_pow, div_pow]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (sin (2*a)))]
  have hb : (n:ℝ)^2 / 4 * sin (2*n*a)^2 ≤ (n * sin a ^ 2 * sin (2*n*a))^2 := by
    rw [mul_pow, mul_pow, div_mul_eq_mul_div]
    have h : 1/4 ≤ (sin a ^ 2)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h
      (mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (sin (2*n*a))))]
  have hw : (n:ℝ)^2 / 24 * sin (2*n*a)^2 - 1/12 ≤ (slope n (cos a) * sin a)^2 / 3 := by
    rw [slope_cos]
    linarith only [hc, hb, sq_nonneg
      ((n:ℝ) * sin a^2 * sin (2*n*a) - 2 * (sin a * cos a * cos (2*n*a)))]
  refine hw.trans ?_
  have hr := profile_range n (abs_cos_le_one a)
  have hp : 0 < profile n (cos a) := by linarith [hr.1]
  rw [profileEnergy, ← sin_sq, ← mul_pow, div_mul_eq_mul_div, le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left (show profile n (cos a) ≤ 3 * sin a by
    linarith [hr.2]) (sq_nonneg (slope n (cos a) * sin a))]

private lemma middle_oscillation {n : ℕ} (hn : 4 ≤ n) :
    (∫ a in π/4..3*π/4, sin (2*n*a)^2) = π/4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hzero (k : ℕ) (x : ℝ) (hx : 2*x = k*π) : sin x * cos x = 0 := by
    have h := sin_nat_mul_pi k
    rw [← hx, sin_two_mul] at h
    linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) (by positivity : 2*(n:ℝ) ≠ 0),
    integral_sin_sq, hzero n _ (by ring), hzero (3*n) _ (by push_cast; ring), smul_eq_mul]
  field_simp
  ring

/-- Quantitative quadratic growth on the explicit even polynomials. -/
theorem chebyshev_fisher_lower {n : ℕ} (hn : 4 ≤ n) :
    (n:ℝ)^2 / 100 ≤ sFisher (chebyshev n) := by
  let g := fun a => profileEnergy n (cos a) * sin a
  have hcont : Continuous g := polar_continuous n
  have ha : π/4 ≤ 3*π/4 := by linarith [pi_pos]
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 π)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hs := sin_nonneg_of_nonneg_of_le_pi ha.1.le ha.2
    have hp : 0 < profile n (cos a) := by linarith [(profile_range n (abs_cos_le_one a)).1]
    change 0 ≤ profileEnergy n (cos a) * sin a
    rw [profileEnergy, ← sin_sq]
    positivity
  have hi := intervalIntegral.integral_mono_interval (by positivity : 0 ≤ π/4) ha
    (by linarith [pi_pos] : 3*π/4 ≤ π) hpos (hcont.intervalIntegrable _ _)
  have hm := intervalIntegral.integral_mono_on (μ := volume) ha
    (f := fun a => (n:ℝ)^2 / 24 * sin (2*n*a)^2 - 1/12)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _)
    (fun _ hx => middle_lower n hx)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_const), intervalIntegral.integral_const_mul, middle_oscillation hn,
    intervalIntegral.integral_const, smul_eq_mul] at hm
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [polar_fisher]
  change _ ≤ (∫ a in (0:ℝ)..π, g a) / 2
  have hn2 : (16:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  nlinarith only [hm.trans hi, hn2, mul_le_mul_of_nonneg_right pi_gt_three.le
    (show 0 ≤ (n:ℝ)^2 - 4 by linarith)]

theorem chebyshev_growth :
    Tendsto (fun n => sFisher (chebyshev n) / sMass (chebyshev n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/150))
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (sMass_positive (chebyshev_positive n))]
  nlinarith [chebyshev_fisher_lower hn,
    mul_le_mul_of_nonneg_left (chebyshev_mass n).2 (Nat.cast_nonneg (α := ℝ) n)]

end Fisher.Sharp
