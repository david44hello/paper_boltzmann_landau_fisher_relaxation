-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private def heatKernel (z : ℝ) (ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.exp (-p.2 * z)) * (ρ p.1 * Real.exp (-p.1 * p.2))

private theorem heatKernel_nonneg {z : ℝ} (hz : 0 < z) (ρ : ℝ → ℝ)
    (hpos : ∀ r > 1/4, 0 ≤ ρ r) {r t : ℝ}
    (hr : 1/4 < r) (ht : 0 < t) :
    0 ≤ heatKernel z ρ (r, t) := by
  have he : Real.exp (-t * z) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hz.le)
  exact mul_nonneg (sub_nonneg.mpr he)
    (mul_nonneg (hpos r hr) (Real.exp_pos _).le)

open Real in
private theorem heatKernel_section {z : ℝ} (hz : 0 < z) (ρ : ℝ → ℝ)
    {r : ℝ} (hr : 1/4 < r) :
    Integrable (fun t => heatKernel z ρ (r, t))
        (volume.restrict (Ioi (0 : ℝ))) ∧
      (∫ t in Ioi (0 : ℝ), heatKernel z ρ (r, t)) =
        z / (r * (z + r)) * ρ r := by
  have hr0 : 0 < r := by linarith
  have hzr : 0 < z + r := add_pos hz hr0
  have hexp (a : ℝ) (ha : a < 0) :
      Integrable (fun t : ℝ => Real.exp (a * t))
        (volume.restrict (Ioi (0 : ℝ))) := by
    by_contra h
    have he : (∫ t in Ioi (0 : ℝ), Real.exp (a * t)) = 0 :=
      integral_undef h
    rw [integral_exp_mul_Ioi] at he
    · simp [ha.ne, div_eq_zero_iff] at he
    all_goals linarith
  have h1 := hexp (-r) (neg_lt_zero.mpr hr0)
  have h2 := hexp (-(z + r)) (neg_lt_zero.mpr hzr)
  have heq : (fun t : ℝ => heatKernel z ρ (r, t)) =
      (fun t : ℝ =>
        (Real.exp (-r * t) - Real.exp (-(z + r) * t)) * ρ r) := by
    funext t
    change (1 - Real.exp (-t * z)) * (ρ r * Real.exp (-r * t)) = _
    rw [show -(z + r) * t = -t * z + -r * t by ring, Real.exp_add]
    ring
  rw [heq]
  refine ⟨(h1.sub h2).mul_const (ρ r), ?_⟩
  rw [integral_mul_const, integral_sub h1 h2,
    integral_exp_mul_Ioi, integral_exp_mul_Ioi]
  · simp only [mul_zero, Real.exp_zero]
    field_simp [hr0.ne', hzr.ne'] <;> ring
  all_goals linarith

private theorem heatKernel_integrable {z : ℝ} (hz : 0 < z) (ρ : ℝ → ℝ)
    (hm : Continuous ρ) (hpos : ∀ r > 1/4, 0 ≤ ρ r)
    (hi : IntegrableOn (fun r => z/(r*(z+r))*ρ r) (Ioi (1/4))) :
    Integrable (heatKernel z ρ)
      ((volume.restrict (Ioi (1/4 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (heatKernel z ρ) := by
    unfold heatKernel
    fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (heatKernel_section hz ρ (mem_Ioi.mp hr)).1
  · refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change z / (r * (z + r)) * ρ r =
      ∫ t in Ioi (0 : ℝ), ‖heatKernel z ρ (r, t)‖
    rw [← (heatKernel_section hz ρ (mem_Ioi.mp hr)).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Real.norm_of_nonneg
      (heatKernel_nonneg hz ρ hpos (mem_Ioi.mp hr) (mem_Ioi.mp ht))).symm

/-- From a positive Stieltjes representation to a Bernstein representation. -/
theorem stieltjes_heat {z : ℝ} (hz : 0 < z) (ρ : ℝ → ℝ)
    (hm : Continuous ρ) (hpos : ∀ r > 1/4, 0 ≤ ρ r)
    (hi : IntegrableOn (fun r => z/(r*(z+r))*ρ r) (Ioi (1/4))) :
    let w := fun t : ℝ => ∫ r in Ioi (1/4:ℝ), ρ r * Real.exp (-r*t)
    IntegrableOn (fun t => (1 - Real.exp (-t*z))*w t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), (1 - Real.exp (-t*z))*w t) =
        ∫ r in Ioi (1/4:ℝ), z/(r*(z+r))*ρ r := by
  intro w
  have hp := heatKernel_integrable hz ρ hm hpos hi
  have hw : (fun t : ℝ => (1 - Real.exp (-t * z)) * w t) =
      (fun t : ℝ => ∫ r in Ioi (1/4 : ℝ), heatKernel z ρ (r, t)) := by
    funext t
    simp only [w, heatKernel, integral_const_mul]
  rw [hw]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hp, integral_prod _ hp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (heatKernel_section hz ρ (mem_Ioi.mp hr)).2

end Fisher
