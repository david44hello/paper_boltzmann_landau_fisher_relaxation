-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma rpow_tangent {x : ℝ} (hx : 0 < x) (t : ℝ) :
    t * Real.log x + 1 ≤ x ^ t := by
  rw [Real.rpow_def_of_pos hx, mul_comm t]
  exact Real.add_one_le_exp _

theorem exponent_gap {x q d : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d) :
    x^q - x^(q-d) ≤ d * x^(q+1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h : 1 - x ^ (-d) ≤ d * x := by
    calc
      1 - x ^ (-d) ≤ 1 - (-d * Real.log x + 1) :=
        sub_le_sub_left (rpow_tangent hx0 (-d)) 1
      _ = d * Real.log x := by ring
      _ ≤ d * x := mul_le_mul_of_nonneg_left hlog hd
  rw [sub_eq_add_neg q d, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
  calc
    x ^ q - x ^ q * x ^ (-d) = x ^ q * (1 - x ^ (-d)) := by ring
    _ ≤ x ^ q * (d * x) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx0.le q)
    _ = d * (x ^ q * x) := by ring

private lemma rpow_unit_upper {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    x ^ a ≤ 1 + a * x := by
  have h : 1 ≤ (1 - a) * x ^ (-a) + a * x ^ (1 - a) := by
    calc
      (1 : ℝ) = (1 - a) * (-a * Real.log x + 1) +
          a * ((1 - a) * Real.log x + 1) := by ring
      _ ≤ (1 - a) * x ^ (-a) + a * x ^ (1 - a) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (rpow_tangent hx (-a)) (sub_nonneg.mpr ha'))
          (mul_le_mul_of_nonneg_left (rpow_tangent hx (1 - a)) ha)
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le a)
  rw [one_mul, add_mul, mul_assoc (1 - a), mul_assoc a,
    ← Real.rpow_add hx, ← Real.rpow_add hx, neg_add_cancel, sub_add_cancel,
    Real.rpow_zero, Real.rpow_one, mul_one] at hm
  exact hm.trans (add_le_add (sub_le_self 1 ha) le_rfl)

theorem exponent_raise {x q a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    x^(q+a) ≤ x^q + a * x^(q+1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
  calc
    x ^ q * x ^ a ≤ x ^ q * (1 + a * x) :=
      mul_le_mul_of_nonneg_left (rpow_unit_upper hx0 ha ha')
        (Real.rpow_nonneg hx0.le q)
    _ = x ^ q + a * (x ^ q * x) := by ring

end Fisher
