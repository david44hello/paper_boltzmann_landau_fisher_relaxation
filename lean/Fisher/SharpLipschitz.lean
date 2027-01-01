-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open Polynomial Polynomial.Chebyshev

private lemma U_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(U ℝ (2*n-1)).eval t| ≤ 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show (2:ℤ) * (n+1) - 1 = 2*n-1+2 by ring, U_eq_two_mul_T_add_U,
      eval_add, eval_mul, eval_ofNat]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), Nat.cast_succ]
    linarith [abs_eval_T_real_le_one (2*n-1+2) ht]

lemma T_deriv_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(T ℝ (2*n)).derivative.eval t| ≤ 4 * (n:ℝ)^2 := by
  rw [T_derivative_eq_U, eval_mul, eval_intCast, abs_mul]
  push_cast
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left (U_bound n ht) (Nat.cast_nonneg (α := ℝ) n)]

/-- The Chebyshev differential equation cancels the second derivative
at the ends of the height interval. -/
lemma slope_deriv (n : ℕ) (t : ℝ) : HasDerivAt (slope n)
    (-((1 + 2 * (n:ℝ)^2) * (T ℝ (2*n)).eval t) -
      3/2 * t * (T ℝ (2*n)).derivative.eval t) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_sub 1).mul
    ((T ℝ (2*n)).derivative.hasDerivAt t)).div_const 2
  have he := one_sub_X_sq_mul_iterate_derivative_T_eval (2*n) 0 t
  norm_num [Function.iterate_succ_apply] at he
  convert h.sub ((hasDerivAt_id' t).mul ((T ℝ (2*n)).hasDerivAt t)) using 1
  · rfl
  norm_num
  linarith only [he]

lemma slope_deriv_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    |deriv (slope n) t| ≤ 9 * (n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [(slope_deriv n t).deriv]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1+2*(n:ℝ)^2),
    abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  calc
    _ ≤ (1+2*(n:ℝ)^2)*1 + 3/2 * 1 * (4 * (n:ℝ)^2) := by
      gcongr
      · exact abs_eval_T_real_le_one _ ht
      · exact T_deriv_bound n ht
    _ ≤ _ := by nlinarith

lemma logSlope_lipschitz {n : ℕ} (hn : 1 ≤ n) {t u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 1) :
    |logSlope n t - logSlope n u| ≤ 34*(n:ℝ)^2 * |t-u| := by
  let d := fun x => deriv (slope n) x / profile n x - logSlope n x ^ 2
  have hd (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt (logSlope n) (d x) x := by
    have hp : profile n x ≠ 0 := by linarith [(profile_range n (abs_le.mpr hx)).1]
    have hs := (slope_deriv n x).differentiableAt.hasDerivAt
    convert hs.div (profile_deriv n x) hp using 1
    · rfl
    unfold d logSlope
    field_simp
  have hb (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ‖d x‖ ≤ 34*(n:ℝ)^2 := by
    have hx' := abs_le.mpr hx
    have hr := (profile_range n hx').1
    have hp : 0 < profile n x := by linarith
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hp, abs_of_nonneg (sq_nonneg (logSlope n x))]
    have h₁ : |deriv (slope n) x| / profile n x ≤ 18 * (n:ℝ)^2 := by
      rw [div_le_iff₀ hp]
      nlinarith [slope_deriv_bound hn hx', mul_le_mul_of_nonneg_right hr (sq_nonneg (n:ℝ))]
    have h₂ := logSlope_bound hn hx'
    nlinarith [sq_le_sq' (neg_le_of_abs_le h₂) (le_of_abs_le h₂)]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) hb (abs_le.mp hu) (abs_le.mp ht)

lemma height_lipschitz (x y : Sphere) :
    |⟪axis,(x : V)⟫ - ⟪axis,(y : V)⟫| ≤ ‖(x : V) - y‖ := by
  rw [← inner_sub_right]
  simpa [axis_norm] using abs_real_inner_le_norm axis ((x : V) - y)

lemma meridian_lipschitz (x y : Sphere) :
    ‖meridian x - meridian y‖ ≤ 2 * ‖(x : V) - y‖ := by
  have he : meridian x - meridian y =
      (⟪axis,(y : V)⟫ - ⟪axis,(x : V)⟫) • (y : V) - ⟪axis,(x : V)⟫ • ((x : V) - y) := by
    unfold meridian
    module
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, sphere_unit, abs_sub_comm]
  linarith [height_lipschitz x y,
    mul_le_mul_of_nonneg_right (height_bound x) (norm_nonneg ((x : V)-y))]

/-- Ambient Lipschitz control with chordal distance, valid on the whole sphere. -/
theorem logGrad_lipschitz {n : ℕ} (hn : 1 ≤ n) (x y : Sphere) :
    ‖logGrad (chebyshev n) x - logGrad (chebyshev n) y‖ ≤
    42 * (n:ℝ)^2 * ‖(x : V)-y‖ := by
  let a := logSlope n ⟪axis,(x : V)⟫
  let b := logSlope n ⟪axis,(y : V)⟫
  have ha : |a| ≤ 4 * n := logSlope_bound hn (height_bound x)
  have hab : |a-b| ≤ 34 * (n:ℝ)^2 * ‖(x : V)-y‖ :=
    (logSlope_lipschitz hn (height_bound x) (height_bound y)).trans
      (mul_le_mul_of_nonneg_left (height_lipschitz x y) (by positivity))
  rw [chebyshev_logGrad, chebyshev_logGrad]
  change ‖a • meridian x - b • meridian y‖ ≤ _
  rw [show a • meridian x - b • meridian y =
    a • (meridian x - meridian y) + (a-b) • meridian y by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 4 * (n:ℝ) * (2 * ‖(x : V)-y‖) + (34 * (n:ℝ)^2 * ‖(x : V)-y‖) * 1 :=
      add_le_add (mul_le_mul ha (meridian_lipschitz x y) (norm_nonneg _) (by positivity))
        (mul_le_mul hab (meridian_norm y) (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
        (norm_nonneg ((x : V)-y))]

end Fisher.Sharp
