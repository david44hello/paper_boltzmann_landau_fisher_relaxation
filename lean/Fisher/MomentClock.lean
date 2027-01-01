-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Time integrals for all soft potential exponents. -/
theorem soft_clock {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    (∫ r in Ioc 0 t, (1+r)^(-s)) =
      if s = 1 then Real.log (1+t) else ((1+t)^(1-s) - 1)/(1-s) := by
  rw [← intervalIntegral.integral_of_le ht.le]
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (-s)) (1 : ℝ),
    add_zero]
  split_ifs with h
  · subst s
    have hn : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + t) := by
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + t)]
      exact fun h0 => (not_le_of_gt zero_lt_one) h0.1
    simp only [Real.rpow_neg_one]
    rw [integral_inv hn, div_one]
  · have hlt : -1 < -s := neg_lt_neg (lt_of_le_of_ne hs1 h)
    rw [integral_rpow (Or.inl hlt), Real.one_rpow,
      show -s + 1 = 1 - s by ring]

/-- A lower estimate valid for every positive exponent, on the full time interval. -/
theorem soft_clock_lower {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t * (1+t)^(-s) ≤ ∫ r in Ioc 0 t, (1+r)^(-s) := by
  have hc : ContinuousOn (fun r : ℝ => (1+r)^(-s)) (Icc 0 t) := by
    have ha : Continuous (fun r : ℝ => 1 + r) :=
      continuous_const.add continuous_id
    refine ha.continuousOn.rpow_const ?_
    intro r hr
    exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos hr.1))
  calc
    t * (1+t)^(-s) = ∫ _r in Ioc (0 : ℝ) t, (1+t)^(-s) := by
      rw [← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ ∫ r in Ioc 0 t, (1+r)^(-s) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
      · exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · intro r hr
        exact Real.rpow_le_rpow_of_nonpos
          (add_pos one_pos hr.1) (add_le_add_right hr.2 1) (neg_nonpos.mpr hs.le)

end Fisher
