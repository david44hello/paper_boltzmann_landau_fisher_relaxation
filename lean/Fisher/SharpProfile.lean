-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpCutoff

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open Polynomial Polynomial.Chebyshev Real

/-- The zonal polynomial of degree `2*n+2` from Proposition 4.3. -/
def profile (n : ℕ) (t : ℝ) : ℝ :=
  1 + (1 - t^2) * (T ℝ (2*n)).eval t / 2

def axis : V := EuclideanSpace.single 2 1

lemma axis_norm : ‖axis‖ = 1 := by simp [axis]

def chebyshev (n : ℕ) : Density := fun x => profile n ⟪axis,x⟫

theorem chebyshev_formula (n : ℕ) (x : V) :
    chebyshev n x = 1 + (1 - x 2 ^ 2) * (T ℝ (2*n)).eval (x 2) / 2 := by
  simp [chebyshev, profile, axis, EuclideanSpace.inner_single_left]

lemma height_bound (x : Sphere) : |⟪axis, (x : V)⟫| ≤ 1 := by
  simpa [axis_norm, sphere_unit] using abs_real_inner_le_norm axis (x : V)

lemma profile_range (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) : profile n t ∈ Icc (1/2:ℝ) (3/2) := by
  have h := abs_eval_T_real_le_one (2*n) ht
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have ha : |(1 - t^2) * (T ℝ (2*n)).eval t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht2)]
    nlinarith [sq_nonneg t]
  unfold profile
  constructor <;> linarith [abs_le.mp ha]

lemma chebyshev_range (n : ℕ) : InRange (chebyshev n) :=
  fun x => profile_range n (height_bound x)

lemma chebyshev_even (n : ℕ) : EvenSphere (chebyshev n) := by
  intro x
  simp [chebyshev, profile, inner_neg_right, T_eval_neg, Int.negOnePow_two_mul]

lemma profile_smooth (n : ℕ) : ContDiff ℝ ∞ (profile n) := by
  have h : ContDiff ℝ ∞ (fun t => (T ℝ (2*n)).eval t) := by
    simpa using (T ℝ (2*n)).contDiff_aeval (𝕜 := ℝ) ∞
  unfold profile
  fun_prop

theorem chebyshev_positive (n : ℕ) : PositiveSphere (chebyshev n) := by
  have h : ContDiff ℝ ∞ (chebyshev n) :=
    (profile_smooth n).comp (InnerProductSpace.toDual ℝ V axis).contDiff
  exact ⟨fun _ => h.contDiffAt, fun x => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (chebyshev_range n x).1⟩

theorem chebyshev_mass (n : ℕ) : sMass (chebyshev n) ∈ Icc (1/2:ℝ) (3/2) :=
  mass_bounds (chebyshev_positive n) (chebyshev_range n)

/-- Ordinary derivative of the polynomial in the height variable. -/
def slope (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t^2) * (T ℝ (2*n)).derivative.eval t / 2 - t * (T ℝ (2*n)).eval t

lemma profile_deriv (n : ℕ) (t : ℝ) : HasDerivAt (profile n) (slope n t) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_sub 1).mul
    ((T ℝ (2*n)).hasDerivAt t)).div_const 2
  convert (h.const_add 1) using 1
  · rfl
  unfold slope
  norm_num
  ring

/-- No division by the polar sine is needed, even at a pole. -/
theorem slope_cos (n : ℕ) (a : ℝ) :
    slope n (cos a) = n * sin a * sin (2*n*a) - cos a * cos (2*n*a) := by
  have h := U_real_cos a (2*n-1)
  push_cast at h
  rw [sub_add_cancel] at h
  unfold slope
  rw [T_derivative_eq_U, eval_mul, eval_intCast, T_real_cos, ← sin_sq, ← h]
  push_cast
  ring

lemma slope_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    |slope n t| ≤ 2*n := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have h := cos_arccos hl hu
  generalize arccos t = a at h
  subst t
  rw [slope_cos]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ) * 1 * 1 + 1 * 1 := by
      gcongr <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _
    _ ≤ _ := by linarith

def logSlope (n : ℕ) (t : ℝ) : ℝ := slope n t / profile n t

lemma logSlope_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    |logSlope n t| ≤ 4*n := by
  have hr := (profile_range n ht).1
  have hp : 0 < profile n t := by linarith
  rw [logSlope, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [slope_bound hn ht, Nat.cast_nonneg (α := ℝ) n]

def meridian (x : Sphere) : V := axis - ⟪axis, (x : V)⟫ • (x : V)

lemma meridian_sq (x : Sphere) : ‖meridian x‖^2 = 1 - ⟪axis, (x : V)⟫^2 := by
  rw [meridian, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sphere_unit,
    axis_norm, real_inner_smul_right]
  ring

lemma meridian_norm (x : Sphere) : ‖meridian x‖ ≤ 1 := by
  nlinarith [meridian_sq x, sq_nonneg ⟪axis, (x : V)⟫]

lemma chebyshev_logGrad (n : ℕ) (x : Sphere) :
    logGrad (chebyshev n) x = logSlope n ⟪axis,(x : V)⟫ • meridian x := by
  let L := InnerProductSpace.toDual ℝ V axis
  have hlog : HasDerivAt (fun t => log (profile n t)) (logSlope n (L x)) (L x) :=
    (profile_deriv n _).log ((chebyshev_positive n).2 x).ne'
  have hg : gradient (fun v => log (chebyshev n v)) x = logSlope n (L x) • axis := by
    change (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ ((fun t => log (profile n t)) ∘ L) x) = _
    rw [(hlog.comp_hasFDerivAt _ L.hasFDerivAt).fderiv, map_smul]
    simp [L]
  unfold logGrad tangential meridian
  rw [hg, real_inner_smul_left, smul_sub, smul_smul]
  rfl

lemma chebyshev_logGrad_bound {n : ℕ} (hn : 1 ≤ n) (x : Sphere) :
    ‖logGrad (chebyshev n) x‖ ≤ 4*n := by
  rw [chebyshev_logGrad, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul (logSlope_bound hn (height_bound x)) (meridian_norm x)
    (norm_nonneg _) (by positivity)

def profileEnergy (n : ℕ) (t : ℝ) : ℝ := slope n t ^ 2 * (1-t^2) / profile n t

lemma energy_eq (n : ℕ) (x : Sphere) :
    energy (chebyshev n) x = profileEnergy n ⟪axis,(x : V)⟫ := by
  rw [energy, chebyshev_logGrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, meridian_sq]
  have hp : 0 < profile n ⟪axis,(x : V)⟫ := (chebyshev_positive n).2 x
  unfold profileEnergy logSlope chebyshev
  field_simp

lemma profileEnergy_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    profileEnergy n t ≤ 8 * (n:ℝ)^2 := by
  have hl := (profile_range n ht).1
  rw [profileEnergy, div_le_iff₀ (by linarith : 0 < profile n t)]
  have h : slope n t ^ 2 ≤ (2*(n:ℝ))^2 := sq_le_sq' (abs_le.mp (slope_bound hn ht)).1
    (abs_le.mp (slope_bound hn ht)).2
  nlinarith [mul_nonneg (sq_nonneg (slope n t)) (sq_nonneg t),
    mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]

theorem chebyshev_fisher_upper {n : ℕ} (hn : 1 ≤ n) :
    sFisher (chebyshev n) ≤ 8 * (n:ℝ)^2 := by
  have h : ∀ x : Sphere, energy (chebyshev n) x ≤ 8 * (n:ℝ)^2 :=
    fun x => (energy_eq n x).trans_le (profileEnergy_le hn (height_bound x))
  simpa [sFisher, energy] using integral_mono (integrable_energy (chebyshev_positive n))
    (integrable_const _) h

end Fisher.Sharp
