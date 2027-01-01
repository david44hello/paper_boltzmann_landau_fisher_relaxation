-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationGreen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

private def powerMoment (x : Sphere) (n : ℕ) : ℝ :=
  ∫ z : Sphere, cosine (x,z)^n ∂surf

private theorem cosine_cont_left (x : Sphere) :
    Continuous (fun z : Sphere => cosine (x,z)) :=
  cosine_cont.comp (continuous_const.prodMk continuous_id)

private theorem power_step (x : Sphere) (n : ℕ) :
    ((n : ℝ) + 2) * powerMoment x (n+1) = (n : ℝ) * powerMoment x (n-1) := by
  let u : Density := fun z => ⟪(x : V),z⟫^n
  have hu : COne u := fun _ => (contDiffAt_const.inner ℝ contDiffAt_id).pow n
  have he (z : Sphere) : fderiv ℝ u z (tanProj z x) - 2 * ⟪(x : V),(z : V)⟫ * u z =
      (n : ℝ) * cosine (x,z)^(n-1) - ((n : ℝ) + 2) * cosine (x,z)^(n+1) := by
    have hd : fderiv ℝ u z = (n • (⟪(x : V),(z : V)⟫ ^ (n-1))) • innerSL ℝ (x : V) :=
      ((innerSL ℝ (x : V)).hasFDerivAt.pow n).fderiv
    have hv : fderiv ℝ u z (tanProj z x) =
        ((n : ℝ) * ⟪(x : V),(z : V)⟫^(n-1)) * ⟪(x : V),tanProj z x⟫ := by
      rw [hd, nsmul_eq_mul]
      rfl
    rw [hv, tanProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sphere_unit]
    cases n <;> simp [u, cosine, pow_succ]
    ring
  have hi (n : ℕ) : Integrable (fun z : Sphere => cosine (x,z)^n) surf :=
    int_sphere ((cosine_cont_left x).pow n)
  have H := integral_projected hu x
  simp_rw [he] at H
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul] at H
  exact (sub_eq_zero.mp H).symm

private theorem power_eq (x : Sphere) (n : ℕ) :
    2 * ((n : ℝ) + 1) * powerMoment x n = 1 - (-1 : ℝ)^(n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num [powerMoment]
    | succ m =>
      have h : 2 * (m : ℝ) * powerMoment x (m-1) = 1 - (-1 : ℝ)^m := by
        cases m with
        | zero => norm_num
        | succ k => simpa using ih k (by omega)
      rw [Nat.cast_succ, pow_succ (-1 : ℝ) (m+1), pow_succ (-1 : ℝ) m]
      linear_combination 2 * power_step x m + h

private theorem integral_cosine_pow (x : Sphere) (n : ℕ) :
    2 * (∫ z : Sphere, cosine (x,z)^n ∂surf) = ∫ c in Icc (-1:ℝ) 1, c^n := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_pow, one_pow, eq_div_iff (by positivity)]
  change 2 * powerMoment x n * _ = _
  linear_combination power_eq x n

open Polynomial in
private theorem integral_cosine_poly (x : Sphere) (p : ℝ[X]) :
    2 * (∫ z : Sphere, p.eval (cosine (x,z)) ∂surf) =
      ∫ c in Icc (-1:ℝ) 1, p.eval c := by
  have hi (q : ℝ[X]) : Integrable (fun z : Sphere => q.eval (cosine (x,z))) surf :=
    int_sphere (q.continuous.comp (cosine_cont_left x))
  have hj (q : ℝ[X]) : Integrable (fun c => q.eval c) (volume.restrict (Icc (-1:ℝ) 1)) :=
    q.continuous.continuousOn.integrableOn_compact isCompact_Icc
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    rw [integral_add (hi p) (hi q), mul_add, hp, hq, integral_add (hj p) (hj q)]
  | monomial n a =>
    simp_rw [eval_monomial]
    rw [integral_const_mul, integral_const_mul, mul_left_comm, integral_cosine_pow]

private theorem integral_cosine_cont (x : Sphere) {f : ℝ → ℝ} (hf : Continuous f) :
    2 * (∫ z : Sphere, f (cosine (x,z)) ∂surf) =
      ∫ c in Icc (-1:ℝ) 1, f c := by
  apply sub_eq_zero.mp
  by_contra hn
  let d := 2 * (∫ z : Sphere, f (cosine (x,z)) ∂surf) - ∫ c in Icc (-1:ℝ) 1, f c
  have hd : 0 < |d| := abs_pos.mpr hn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn
    (|d| / 5) (by positivity)
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun z : Sphere => g (cosine (x,z))) surf :=
    int_sphere (hg.comp (cosine_cont_left x))
  have hj (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable g (volume.restrict (Icc (-1:ℝ) 1)) :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hs := norm_integral_le_of_norm_le_const (μ := surf)
    (f := fun z : Sphere => p.eval (cosine (x,z)) - f (cosine (x,z))) (C := |d| / 5)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (hp _ (cosine_mem (x,z))).le)
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-1:ℝ) 1)
    (f := fun t => p.eval t - f t) (C := |d| / 5) (by simp)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (hp t ht).le)
  rw [integral_sub (hi _ p.continuous) (hi _ hf), Real.norm_eq_abs,
    probReal_univ, mul_one] at hs
  rw [integral_sub (hj _ p.continuous) (hj _ hf), Real.norm_eq_abs,
    Real.volume_real_Icc_of_le (by norm_num)] at ht
  have he := integral_cosine_poly x p
  have hbound : |d| ≤ 4 * (|d| / 5) := by
    rw [abs_le]
    dsimp only [d] at *
    constructor
    · linarith only [(abs_le.mp hs).2, (abs_le.mp ht).1, he]
    · linarith only [(abs_le.mp hs).1, (abs_le.mp ht).2, he]
  linarith only [hd, hbound]

/-- The pole coordinate is uniform on the interval. This identifies the
exceptional sets for a kernel specified only almost everywhere. -/
theorem cosine_law (x : Sphere) :
    Measure.map (fun z : Sphere => cosine (x,z)) surf =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1) := by
  have : ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)).Regular :=
    Measure.Regular.smul (by simp)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hc : Continuous (fun t => f t) := f.continuous
  rw [integral_map (cosine_cont_left x).aemeasurable hc.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  linarith only [integral_cosine_cont x hc]

theorem pair_cosine_law :
    Measure.map cosine (surf.prod surf) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply cosine_cont.measurable hs, Measure.prod_apply (cosine_cont.measurable hs)]
  have he (x : Sphere) : surf (Prod.mk x ⁻¹' (cosine ⁻¹' s)) =
      ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)) s := by
    rw [← cosine_law x, Measure.map_apply (cosine_cont_left x).measurable hs]
    rfl
  simp_rw [he]
  simp

/-- Both identities apply to every integrable kernel, including any
essentially bounded representative on the interval. -/
theorem integrableKernel_of_integrableOn {h : Kernel}
    (hi : IntegrableOn h (Icc (-1:ℝ) 1)) : IntegrableKernel h := by
  have hin : Integrable h ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)) :=
    Integrable.smul_measure hi (by simp)
  constructor
  · intro x
    rw [← cosine_law x] at hin
    exact hin.comp_measurable (cosine_cont_left x).measurable
  · rw [← pair_cosine_law] at hin
    exact hin.comp_measurable cosine_cont.measurable

end Fisher.Variation
