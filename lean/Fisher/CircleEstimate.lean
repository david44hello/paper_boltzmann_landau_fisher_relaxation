-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Real

namespace Fisher.CircleEstimate

/-!
For a circle of length π, translation by θ changes the nth Fourier mode by a
factor of modulus 2 |sin(nθ)|, while differentiation gives a factor of modulus
2 |n|. The inequality for integer multiples of the sine compares these factors.
Parseval's identity then gives the estimate over one period.
-/

/-- The sine of an integer multiple is controlled by the sine of the angle. -/
theorem abs_sin_int_mul_le (n : ℤ) (θ : ℝ) :
    |Real.sin (n * θ)| ≤ |(n : ℝ)| * |Real.sin θ| := by
  have aux (k : ℕ) : |Real.sin (k * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  cases n with
  | ofNat k => simpa using aux k
  | negSucc k =>
    simpa only [Int.cast_negSucc, neg_mul, Real.sin_neg, abs_neg, Nat.abs_cast] using aux (k + 1)

/-- The change of a single Fourier mode under a shift, for a circle of length π. -/
theorem norm_fourier_sub_one (n : ℤ) (θ : ℝ) :
    ‖AddCircle.fourier n (θ : AddCircle π) - 1‖ = 2 * |Real.sin (n * θ)| := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [AddCircle.fourier_coe_apply,
    show 2 * (π : ℂ) * Complex.I * n * θ / π = Complex.I * ((2 * (n * θ) : ℝ) : ℂ) by
      push_cast
      field_simp,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem fourier_cancel_shift (n : ℤ) (θ t : ℝ) :
    AddCircle.fourier n (θ : AddCircle π) * AddCircle.fourier (-n) ((t + θ : ℝ) : AddCircle π) =
      AddCircle.fourier (-n) (t : AddCircle π) := by
  rw [add_comm t θ, AddCircle.coe_add, AddCircle.fourier_apply (n := -n), smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, ← AddCircle.fourier_apply, ← AddCircle.fourier_apply,
    ← mul_assoc, ← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero, one_mul]

/-- On the interval of one period, taking a translated difference multiplies
each Fourier coefficient by the corresponding character minus one. -/
theorem fourierCoeffOn_shift_sub {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f π) (θ : ℝ) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.pi_pos (fun t => f (t + θ) - f t) n =
      (AddCircle.fourier n (θ : AddCircle π) - 1) * AddCircle.fourierCoeffOn Real.pi_pos f n := by
  let w (t : ℝ) := AddCircle.fourier (-n) (t : AddCircle π) * f t
  have hw : Continuous w :=
    ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' π)).mul hf
  have hwper : Function.Periodic w π := by
    intro t
    simp only [w, AddCircle.coe_add_period, hp t]
  have hshift : (∫ t in (0 : ℝ)..π, w (t + θ)) = ∫ t in (0 : ℝ)..π, w t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm π θ,
      hwper.intervalIntegral_add_eq θ 0, zero_add]
  have hmul (t : ℝ) :
      AddCircle.fourier (-n) (t : AddCircle π) * (f (t + θ) - f t) =
        AddCircle.fourier n (θ : AddCircle π) * w (t + θ) - w t := by
    unfold w
    rw [← mul_assoc, fourier_cancel_shift, mul_sub]
  have hc : Continuous (fun t : ℝ => AddCircle.fourier n (θ : AddCircle π) * w (t + θ)) :=
    continuous_const.mul (hw.comp (continuous_id.add continuous_const))
  rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  simp only [smul_eq_mul, Complex.real_smul]
  rw [funext hmul,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hshift]
  unfold w
  ring

private theorem coeff_deriv {f g : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : Function.Periodic f π) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeffOn Real.pi_pos g n =
      2 * Complex.I * n * AddCircle.fourierCoeffOn Real.pi_pos f n := by
  have hend : f π = f 0 := by simpa only [zero_add] using hp 0
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt Real.pi_pos hn (fun t _ => hf t)
    (hg.intervalIntegrable _ _), hend, sub_self, mul_zero, Complex.ofReal_zero, sub_zero]
  field_simp [Complex.I_ne_zero]
  ring

private theorem coeff_bound {f g : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : Function.Periodic f π) (θ : ℝ) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn Real.pi_pos (fun t => f (t + θ) - f t) n‖ ^ 2 ≤
      Real.sin θ ^ 2 * ‖AddCircle.fourierCoeffOn Real.pi_pos g n‖ ^ 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rw [fourierCoeffOn_shift_sub hc hp, norm_mul, norm_fourier_sub_one]
  by_cases hn : n = 0
  · subst n
    simpa using mul_nonneg (sq_nonneg (Real.sin θ))
      (sq_nonneg ‖AddCircle.fourierCoeffOn Real.pi_pos g 0‖)
  rw [coeff_deriv hf hg hp hn, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_I, Complex.norm_intCast, mul_one]
  calc
    _ ≤ (2 * (|(n : ℝ)| * |Real.sin θ|) * ‖AddCircle.fourierCoeffOn Real.pi_pos f n‖) ^ 2 := by
      gcongr
      exact abs_sin_int_mul_le n θ
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs (Real.sin θ)]
      ring

private theorem parseval {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n => ‖AddCircle.fourierCoeffOn Real.pi_pos f n‖ ^ 2)
      (π⁻¹ * ∫ t in (0 : ℝ)..π, ‖f t‖ ^ 2) := by
  have hL : MemLp f 2 (volume.restrict (Set.Ioc 0 π)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  simpa only [sub_zero, smul_eq_mul] using AddCircle.hasSum_sq_fourierCoeffOn Real.pi_pos hL

/-- The translation estimate on the circle for a complex-valued function
with continuous derivative. -/
theorem bound_complex {f g : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : Function.Periodic f π) (θ : ℝ) :
    (∫ t in (0 : ℝ)..π, ‖f (t + θ) - f t‖ ^ 2) ≤
      Real.sin θ ^ 2 * (∫ t in (0 : ℝ)..π, ‖g t‖ ^ 2) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hd : Continuous (fun t => f (t + θ) - f t) :=
    (hc.comp (continuous_id.add continuous_const)).sub hc
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr Real.pi_pos)).mp
  rw [mul_left_comm π⁻¹ (Real.sin θ ^ 2)]
  exact hasSum_le (coeff_bound hf hg hp θ) (parseval hd) ((parseval hg).mul_left _)

/-- Sharp translation estimate for a π-periodic continuously differentiable function. -/
theorem bound {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hp : Function.Periodic v Real.pi) (θ : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, (v (t + θ) - v t) ^ 2) ≤
      Real.sin θ ^ 2 * (∫ t in (0 : ℝ)..Real.pi, (deriv v t) ^ 2) := by
  have hf (t : ℝ) : HasDerivAt (fun x => (v x : ℂ)) (Complex.ofReal (deriv v t)) t :=
    (hv.differentiable one_ne_zero t).hasDerivAt.ofReal_comp
  have hg : Continuous (fun t => Complex.ofReal (deriv v t)) :=
    Complex.continuous_ofReal.comp hv.continuous_deriv_one
  have hp' : Function.Periodic (fun t => (v t : ℂ)) π := fun t => congrArg Complex.ofReal (hp t)
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    bound_complex hf hg hp' θ

private theorem first_mode_energy (a : ℝ) :
    (∫ t in (0 : ℝ)..π, (-Real.sin (2 * t + a) * 2) ^ 2) = 2 * π := by
  simp_rw [mul_pow, neg_sq]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_add (fun x => Real.sin x ^ 2) (by norm_num : (2 : ℝ) ≠ 0) a,
    smul_eq_mul, integral_sin_sq, mul_zero, zero_add, add_comm (2 * π) a,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- For every shift the first cosine mode attains the bound, so the coefficient
of the derivative energy is the least possible one. -/
theorem optimal (θ : ℝ) :
    IsLeast {C : ℝ | ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → Function.Periodic v π →
      (∫ t in (0 : ℝ)..π, (v (t + θ) - v t) ^ 2) ≤
        C * (∫ t in (0 : ℝ)..π, (deriv v t) ^ 2)} (Real.sin θ ^ 2) := by
  refine ⟨fun _ hv hp => bound hv hp θ, ?_⟩
  intro C hC
  let v (t : ℝ) := Real.cos (2 * t)
  have hv : ContDiff ℝ 1 v := by
    unfold v
    fun_prop
  have hp : Function.Periodic v π := by
    intro t
    simp only [v, mul_add, Real.cos_add_two_pi]
  have hd (t : ℝ) : deriv v t = -Real.sin (2 * t) * 2 :=
    (hasDerivAt_const_mul (x := t) (2 : ℝ)).cos.deriv
  have he : (∫ t in (0 : ℝ)..π, (deriv v t) ^ 2) = 2 * π := by
    simpa only [hd, add_zero] using first_mode_energy 0
  have hdiff (t : ℝ) :
      (v (t + θ) - v t) ^ 2 = Real.sin θ ^ 2 * (-Real.sin (2 * t + θ) * 2) ^ 2 := by
    unfold v
    rw [Real.cos_sub_cos, show (2 * (t + θ) + 2 * t) / 2 = 2 * t + θ by ring,
      show (2 * (t + θ) - 2 * t) / 2 = θ by ring]
    ring
  have h := hC v hv hp
  rw [funext hdiff, intervalIntegral.integral_const_mul, first_mode_energy, he] at h
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * π)).mp h

end Fisher.CircleEstimate
