-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

/-! A smooth two-sided truncation in the square-root variable.
For 0 < δ ≤ 1 the logarithm of the regularized density stays between
log δ and -log δ. The logarithmic derivative vanishes at zero.
This allows approximation before composition, using only the smooth chain rule. -/

def regular (δ t : ℝ) : ℝ := (t^2 + δ) / (1 + δ*t^2)

def slope (δ t : ℝ) : ℝ := 2*t*(1-δ^2) / ((t^2 + δ) * (1 + δ*t^2))

variable {δ : ℝ}

lemma regular_pos (hδ : 0 < δ) (t : ℝ) : 0 < regular δ t := by
  unfold regular
  positivity

lemma regular_upper (hδ : 0 < δ) (h₁ : δ ≤ 1) (t : ℝ) :
    regular δ t ≤ 1 / δ := by
  unfold regular
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith

lemma regular_le (hδ : 0 < δ) (h₁ : δ ≤ 1) (t : ℝ) :
    regular δ t ≤ t^2 + 1 := by
  unfold regular
  exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
    (by gcongr)

lemma regular_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (regular δ) := by
  unfold regular
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun t => by positivity)

lemma slope_continuous (hδ : 0 < δ) : Continuous (slope δ) := by
  unfold slope
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

lemma log_regular_deriv (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun r => Real.log (regular δ r)) (slope δ t) t := by
  have hsq : HasDerivAt (fun r : ℝ => r^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hd := (hsq.add_const δ).div ((hsq.const_mul δ).const_add (1 : ℝ))
    (show (1 : ℝ) + δ*t^2 ≠ 0 by positivity)
  convert! hd.log (regular_pos hδ t).ne' using 1
  simp only [slope, Pi.div_apply]
  field_simp
  ring

/-- Tangential log-gradient of the smooth positive test. -/
lemma logGrad_regular (hδ : 0 < δ) {φ : Density} (hφ : ContDiff ℝ ∞ φ) (x : Sphere) :
    logGrad (fun v => regular δ (φ v)) x = slope δ (φ x) • tangential φ x := by
  have hd := (log_regular_deriv hδ (φ x)).comp_hasFDerivAt (x : V)
    (hφ.differentiable (by simp) x).hasFDerivAt
  have hg : gradient (fun v => Real.log (regular δ (φ v))) (x : V) =
      slope δ (φ x) • gradient φ x := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
    exact DFunLike.congr_fun hd.fderiv v
  unfold logGrad tangential
  rw [hg, real_inner_smul_left, smul_sub, smul_smul]

private lemma slope_abs (hδ : 0 < δ) (h₁ : δ ≤ 1) (t : ℝ) :
    |slope δ t| ≤ 2*|t| / (t^2 + δ) := by
  have hsq : 0 ≤ 1 - δ^2 := by nlinarith
  rw [slope, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg hsq, abs_of_pos (by positivity : 0 < (t^2 + δ) * (1 + δ*t^2)),
    ← div_div, mul_div_right_comm]
  refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))

lemma slope_bound (hδ : 0 < δ) (h₁ : δ ≤ 1) (t : ℝ) : |slope δ t| ≤ 2 / δ := by
  refine (slope_abs hδ h₁ t).trans ?_
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith only [sq_nonneg (|t| - δ), sq_abs t, sq_nonneg t,
    mul_le_mul_of_nonneg_left h₁ hδ.le, hδ]

lemma slope_le_score (hδ : 0 < δ) (h₁ : δ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |slope δ t| ≤ 2 / t := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, slope]
  refine (slope_abs hδ h₁ t).trans ?_
  rw [abs_of_pos h, div_le_div_iff₀ (by positivity) h]
  nlinarith

lemma regular_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => regular (d n) t) atTop (𝓝 (t^2)) := by
  simpa [regular] using! ((hd.const_add (t^2)).div ((hd.mul_const (t^2)).const_add 1)
    (by simp))

lemma slope_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => slope (d n) t) atTop (𝓝 (2 / t)) := by
  by_cases ht : t = 0
  · simp [ht, slope]
  have hc : ContinuousAt (fun r => slope r t) 0 := by
    unfold slope
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [ht])
  have h : slope 0 t = 2 / t := by
    simp only [slope, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, zero_mul, mul_one]
    field_simp
  rw [← h]
  exact hc.tendsto.comp hd

end Fisher.WeakSphere
