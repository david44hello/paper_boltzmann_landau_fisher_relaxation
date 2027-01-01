-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Scalar comparison that converts an exponential envelope to any polynomial moment. -/
theorem power_exp {q a β r : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hb : 0 < β) (hr : 0 ≤ r) :
    r ^ q ≤ (q / (Real.exp 1 * a * β)) ^ (q / β) * Real.exp (a * r ^ β) := by
  have hea := mul_pos (Real.exp_pos 1) ha
  have hden := mul_pos hea hb
  have hbase := div_pos hq hden
  have hpow := Real.rpow_pos_of_pos hbase (q / β)
  rcases hr.eq_or_lt with h | hr
  · subst r
    rw [Real.zero_rpow hq.ne']
    exact (mul_pos hpow (Real.exp_pos _)).le
  · have hp := Real.rpow_pos_of_pos hr β
    have har := mul_pos ha hp
    have harb := mul_pos har hb
    have hx := div_pos harb hq
    have h := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div harb.ne' hq.ne', Real.log_mul har.ne' hb.ne',
      Real.log_mul ha.ne' hp.ne', Real.log_rpow hr] at h
    have hscaled := mul_le_mul_of_nonneg_left h (div_pos hq hb).le
    have hexp := Real.exp_pos (a * r ^ β)
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr q) (mul_pos hpow hexp)).mp
    rw [Real.log_mul hpow.ne' hexp.ne', Real.log_rpow hr, Real.log_rpow hbase,
      Real.log_exp, Real.log_div hq.ne' hden.ne', Real.log_mul hea.ne' hb.ne',
      Real.log_mul (Real.exp_pos 1).ne' ha.ne', Real.log_exp]
    field_simp at hscaled ⊢
    linarith only [hscaled]

end Fisher
