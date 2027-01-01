-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Uniform short-time bound for the Laplace weight from the lower spectral density. -/
theorem laplace_lower {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (ρ : ℝ → ℝ) (hρ : ∀ r > 1/4, 0 ≤ ρ r)
    (hl : ∀ r, 1/2 ≤ r → r ^ s / 540 ≤ ρ r)
    (hi : IntegrableOn (fun r => ρ r * Real.exp (-r*t)) (Ioi (1/4))) :
    1/1700 * t^(-1-s) ≤ ∫ r in Ioi (1/4), ρ r * Real.exp (-r*t) := by
  have hcut : 1 ≤ 1 / t := by
    rw [le_div_iff₀ ht, one_mul]
    exact ht1
  have hhalf : (1 : ℝ) / 2 ≤ 1 / t :=
    le_trans (by norm_num) hcut
  have hsub : Ioi (1 / t) ⊆ Ioi (1 / 4 : ℝ) :=
    Ioi_subset_Ioi (le_trans (by norm_num) hhalf)
  have hc : (1 : ℝ) / 1700 ≤ Real.exp (-1) / 540 := by
    rw [Real.exp_neg, ← one_div (Real.exp 1), div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith only [Real.exp_one_lt_d9]
  have hscale : t ^ (-1 - s) = (1 / t) ^ s / t := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_one,
      one_div, Real.inv_rpow ht.le]
    simp only [div_eq_mul_inv, mul_comm]
  have hmul : -t * (1 / t) = -1 := by
    rw [neg_mul, mul_one_div, div_self ht.ne']
  have heq : Real.exp (-1) / 540 * t ^ (-1 - s) =
      ∫ r in Ioi (1 / t), (1 / t) ^ s / 540 * Real.exp (-t * r) := by
    rw [hscale, integral_const_mul, integral_exp_mul_Ioi]
    · rw [hmul]
      simp only [div_eq_mul_inv, inv_neg]
      ring
    · exact neg_lt_zero.mpr ht
  have hint : IntegrableOn
      (fun r : ℝ => (1 / t) ^ s / 540 * Real.exp (-t * r)) (Ioi (1 / t)) := by
    by_contra hn
    have hpos : 0 < Real.exp (-1) / 540 * t ^ (-1 - s) := by
      positivity
    exact hpos.ne' (heq.trans (integral_undef hn))
  calc
    1 / 1700 * t ^ (-1 - s) ≤ Real.exp (-1) / 540 * t ^ (-1 - s) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)
    _ = ∫ r in Ioi (1 / t), (1 / t) ^ s / 540 * Real.exp (-t * r) := heq
    _ ≤ ∫ r in Ioi (1 / t), ρ r * Real.exp (-r*t) := by
      refine setIntegral_mono_on hint (hi.mono_set hsub)
        measurableSet_Ioi ?_
      intro r hr
      change 1 / t < r at hr
      rw [show -t * r = -r * t by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact le_trans
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hr.le hs.le) (by norm_num))
        (hl r (hhalf.trans hr.le))
    _ ≤ ∫ r in Ioi (1 / 4), ρ r * Real.exp (-r*t) := by
      refine setIntegral_mono_set hi ?_ (ae_of_all _ fun _ hx => hsub hx)
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact ae_of_all _ fun r hr => mul_nonneg (hρ r hr) (Real.exp_pos _).le

end Fisher
