-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

lemma bracket_pos (v : V) : 0 < bracket v := by unfold bracket; positivity

lemma bracket_pow (q : ℝ) (v : V) :
    bracket v ^ q = (1 + ‖v‖ ^ 2) ^ (q / 2) := by
  rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma continuous_bracket_pow (q : ℝ) : Continuous (fun v => bracket v ^ q) := by
  exact Continuous.rpow_const (by unfold bracket; fun_prop)
    (fun v => Or.inl (bracket_pos v).ne')

private lemma weight_of_growth {w : Density} (hc : Continuous w)
    (h : ∀ᶠ t : ℝ in atTop, ∀ v : V, 1 + ‖v‖ ^ 2 = t →
      ‖w v‖ ≤ Real.exp ((1/4) * t)) : GaussianWeight w := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  let B : Density := fun v => Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)
  have hB : Integrable B := .of_integral_ne_zero (by
    unfold B
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    positivity)
  let A : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)/2) * Real.exp (1/4)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    (f := fun v => w v * gauss v / B v)
    ((hc.mul continuous_gauss).div (by fun_prop)
      (fun v => (Real.exp_pos _).ne')).continuousOn
  have hp : 0 < A := by unfold A; positivity
  have hb (v : V) : ‖w v * gauss v‖ ≤ max A C * B v := by
    have hpos : 0 < B v := Real.exp_pos _
    by_cases hv : ‖v‖ ≤ R
    · have h' := hC v (by simpa using hv)
      rw [norm_div, Real.norm_of_nonneg hpos.le] at h'
      exact (div_le_iff₀ hpos).mp (h'.trans (le_max_right _ _))
    have he := hR (1 + ‖v‖ ^ 2) (by nlinarith) v rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A C) hpos.le)
    rw [norm_mul, Real.norm_of_nonneg (gauss_pos v).le]
    refine (mul_le_mul_of_nonneg_right he (gauss_pos v).le).trans_eq ?_
    unfold A B gauss
    rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  refine ⟨hc, (hB.const_mul _).mono' (hc.mul continuous_gauss).aestronglyMeasurable
    (.of_forall hb), max A C, fun v => (hb v).trans ?_⟩
  exact mul_le_of_le_one_right (hp.le.trans (le_max_left _ _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))

theorem polynomial_weight (q : ℝ) : GaussianWeight (fun v => bracket v ^ q) := by
  apply weight_of_growth (continuous_bracket_pow q)
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop (q / 2) (b := 1/4)
    (by norm_num)).bound (by norm_num : (0 : ℝ) < 1)] with t ht
  intro v hv
  rw [bracket_pow, hv]
  simpa only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using ht

theorem exponential_weight {β : ℝ} (hβ : β < 2) (a : ℝ) :
    GaussianWeight (fun v => Real.exp (a * bracket v ^ β)) := by
  apply weight_of_growth (Real.continuous_exp.comp (continuous_const.mul (continuous_bracket_pow β)))
  have ht : Tendsto (fun t : ℝ => a * t ^ (-(1 - β / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1 - β / 2 by linarith)).const_mul a
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    eventually_gt_atTop (0 : ℝ)] with t ht' ht0
  intro v hv
  simp only [Function.comp_apply, Pi.mul_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp, bracket_pow, hv]
  have ha := mul_le_mul_of_nonneg_right ht'.le ht0.le
  rwa [mul_assoc, ← Real.rpow_add_one ht0.ne', show -(1 - β/2) + 1 = β/2 by ring] at ha

theorem quadratic_weight : GaussianWeight (fun v : V => 1 + ‖v‖ ^ 2) := by
  simpa only [show (fun v : V => bracket v ^ (2 : ℝ)) = fun v => 1 + ‖v‖ ^ 2 from
    funext fun v => by rw [bracket_pow, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]]
    using polynomial_weight 2

end Fisher.InitApprox
