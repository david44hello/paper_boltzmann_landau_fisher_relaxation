-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def tail (v : V) : ℝ := ((1 + ‖v‖ ^ 2) ^ 2)⁻¹

def relativeWeight (z : V) : ℝ :=
  (Metric.ball (0 : V) 1).indicator (fun y => ‖y‖ ^ (-(1 : ℝ))) z + tail z

theorem tail_pos (v : V) : 0 < tail v := by unfold tail; positivity

theorem tail_integrable : Integrable tail := by
  have hi : Integrable (fun m : V => (1 + ‖m‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  convert hi using 1
  ext m
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

theorem relativeWeight_pos (v : V) : 0 < relativeWeight v :=
  add_pos_of_nonneg_of_pos (indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) v)
    (tail_pos v)

theorem relativeWeight_integrable : Integrable relativeWeight := by
  have hi : IntegrableOn (fun y : V => ‖y‖ ^ (-(1 : ℝ))) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by norm_num [V])
      (by norm_num [V]) (.of_forall fun y => ?_) (measurable_id.norm.pow_const _).aestronglyMeasurable
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (hi.integrable_indicator measurableSet_ball).add tail_integrable

theorem target_weight {p : ℝ} (hp : -1 ≤ p) (hp' : p ≤ 3) (v w : V) (hne : v ≠ w) :
    ‖v - w‖ ^ p * envelope (Holder.centerRadius (v, w)) ≤
      4 * tail v * relativeWeight (v - w) := by
  let m := (1 / 2 : ℝ) • (v + w)
  let z := v - w
  let Q := 1 + ‖m‖ ^ 2 + ‖z‖ ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv : 1 + ‖v‖ ^ 2 ≤ 2 * Q := by
    dsimp [Q, m, z]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real]
    have h := norm_sub_sq_real v w
    nlinarith [sq_nonneg ‖v - w‖, sq_nonneg ‖w‖]
  have h₁ : (Q ^ 2)⁻¹ ≤ 4 * tail v := by
    unfold tail
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) hv 2]
  have h₂ : ‖z‖ ^ p / Q ^ 4 ≤ relativeWeight z := by
    by_cases h : ‖z‖ < 1
    · rw [relativeWeight, indicator_of_mem (show z ∈ Metric.ball (0 : V) 1 from by simpa using h)]
      have he := Real.rpow_le_rpow_of_exponent_ge hz h.le hp
      have hq : 1 ≤ Q := by dsimp [Q]; nlinarith
      exact (div_le_self (by positivity) (one_le_pow₀ hq)).trans
        (he.trans (le_add_of_nonneg_right (tail_pos z).le))
    · have he := Real.rpow_le_rpow_of_exponent_le (le_of_not_gt h)
        (show p ≤ ((4 : ℕ) : ℝ) by norm_num; linarith)
      rw [Real.rpow_natCast] at he
      have hh : 1 + ‖z‖ ^ 2 ≤ Q := by unfold Q; nlinarith
      have hi : ‖z‖ ^ 2 ≤ Q := by linarith
      rw [relativeWeight, indicator_of_notMem (show z ∉ Metric.ball (0 : V) 1 from by simpa using h),
        zero_add, tail]
      field_simp
      calc
        _ ≤ Q ^ 2 * Q ^ 2 := by
          have : ‖z‖ ^ p ≤ Q ^ 2 := he.trans (by nlinarith [pow_le_pow_left₀ (by positivity) hi 2])
          gcongr
        _ = _ := by ring
  change ‖z‖ ^ p * (Q ^ 6)⁻¹ ≤ 4 * tail v * relativeWeight z
  rw [show ‖z‖ ^ p * (Q ^ 6)⁻¹ = (Q ^ 2)⁻¹ * (‖z‖ ^ p / Q ^ 4) by field_simp]
  exact mul_le_mul h₁ h₂ (by positivity) (mul_nonneg (by norm_num) (tail_pos _).le)

end Fisher.BoltzLift
