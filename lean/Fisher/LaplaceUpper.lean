-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private theorem laplace_power_bound {s t r : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hr : 1/4 ≤ r) :
    r ^ s ≤ (1 + t ^ (-s)) * (2 * Real.exp (t * (r - 1/4) / 2)) := by
  let x := t * (r - 1/4)
  have hx : 0 ≤ x := mul_nonneg ht.le (sub_nonneg.mpr hr)
  have hr0 : 0 ≤ r := by linarith
  have htx : t⁻¹ * x = r - 1/4 := by
    dsimp [x]
    field_simp
  have hbound : r ≤ max 1 t⁻¹ * (1 + x) := by
    rw [mul_add, mul_one]
    have h1 : (1 : ℝ) ≤ max 1 t⁻¹ := le_max_left _ _
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) t⁻¹) hx
    rw [htx] at h2
    linarith
  have hmax0 : 0 ≤ max 1 t⁻¹ :=
    le_trans zero_le_one (le_max_left _ _)
  have hx1 : 0 ≤ 1 + x := by linarith
  have hmax : (max 1 t⁻¹) ^ s ≤ 1 + t ^ (-s) := by
    rcases le_total (1 : ℝ) t⁻¹ with h | h
    · rw [max_eq_right h, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
  have hexp : (1 + x) ^ s ≤ 2 * Real.exp (x / 2) := by
    calc
      (1 + x) ^ s ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hs1.le
      _ ≤ 2 * Real.exp (x / 2) := by
        rw [Real.rpow_one]
        linarith [Real.add_one_le_exp (x / 2)]
  calc
    r ^ s ≤ (max 1 t⁻¹ * (1 + x)) ^ s :=
      Real.rpow_le_rpow hr0 hbound hs.le
    _ = (max 1 t⁻¹) ^ s * (1 + x) ^ s :=
      Real.mul_rpow hmax0 hx1
    _ ≤ (1 + t ^ (-s)) * (2 * Real.exp (x / 2)) :=
      mul_le_mul hmax hexp (Real.rpow_nonneg hx1 s) (by positivity)

private theorem laplace_pointwise_bound {s t C r a : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hC : 0 < C)
    (hr : 1/4 ≤ r) (ha : a ≤ C * r ^ s) :
    a * Real.exp (-r * t) ≤
      (2 * C * (1 + t ^ (-s)) * Real.exp (-t / 8)) *
        Real.exp ((-t / 2) * r) := by
  calc
    a * Real.exp (-r * t) ≤
        (C * ((1 + t ^ (-s)) * (2 * Real.exp (t * (r - 1/4) / 2)))) *
          Real.exp (-r * t) :=
      mul_le_mul_of_nonneg_right
        (ha.trans (mul_le_mul_of_nonneg_left
          (laplace_power_bound hs hs1 ht hr) hC.le))
        (Real.exp_pos _).le
    _ = 2 * C * (1 + t ^ (-s)) *
        (Real.exp (t * (r - 1/4) / 2) * Real.exp (-r * t)) := by
      ring
    _ = (2 * C * (1 + t ^ (-s)) * Real.exp (-t / 8)) *
        Real.exp ((-t / 2) * r) := by
      rw [← Real.exp_add,
        show t * (r - 1/4) / 2 + -r * t = -t / 8 + (-t / 2) * r by ring,
        Real.exp_add]
      ring

open Real in
private theorem laplace_majorant_integral {s t C : ℝ} (ht : 0 < t) :
    (∫ r in Ioi (1/4 : ℝ),
      (2 * C * (1 + t ^ (-s)) * Real.exp (-t / 8)) *
        Real.exp ((-t / 2) * r)) =
      4 * C * (t⁻¹ + t ^ (-1 - s)) * Real.exp (-t / 4) := by
  have hneg : -t / 2 < 0 := by linarith
  have hp : t ^ (-1 - s) = t⁻¹ * t ^ (-s) := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_one,
      Real.rpow_neg ht.le, div_eq_mul_inv]
  have he : Real.exp (-t / 4) =
      Real.exp (-t / 8) * Real.exp ((-t / 2) * (1/4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hp, he, integral_const_mul, integral_exp_mul_Ioi] <;> try exact hneg
  field_simp <;> ring

/-- Exponential decay of the weight of the mixture, with a uniform explicit factor. -/
theorem laplace_upper {s t C : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hC : 0 < C)
    (ρ : ℝ → ℝ) (hm : Continuous ρ)
    (hρ : ∀ r > 1/4, 0 ≤ ρ r)
    (hu : ∀ r > 1/4, ρ r ≤ C * r ^ s) :
    IntegrableOn (fun r => ρ r * Real.exp (-r*t)) (Ioi (1/4)) ∧
    (∫ r in Ioi (1/4:ℝ), ρ r * Real.exp (-r*t)) ≤
      4 * C * (t⁻¹ + t^(-1-s)) * Real.exp (-t/4) := by
  let A := 2 * C * (1 + t ^ (-s)) * Real.exp (-t / 8)
  have hval : (∫ r in Ioi (1/4 : ℝ), A * Real.exp ((-t / 2) * r)) =
      4 * C * (t⁻¹ + t ^ (-1 - s)) * Real.exp (-t / 4) :=
    laplace_majorant_integral ht
  have hmaj : IntegrableOn (fun r : ℝ => A * Real.exp ((-t / 2) * r))
      (Ioi (1/4)) := by
    by_contra hn
    unfold IntegrableOn at hn
    have hp : 0 < 4 * C * (t⁻¹ + t ^ (-1 - s)) * Real.exp (-t / 4) := by
      positivity
    exact hp.ne' (hval.symm.trans (integral_undef hn))
  have hle : ∀ r ∈ Ioi (1/4 : ℝ),
      ρ r * Real.exp (-r * t) ≤ A * Real.exp ((-t / 2) * r) := by
    intro r hr
    have hr' : 1/4 < r := hr
    exact laplace_pointwise_bound hs hs1 ht hC hr'.le (hu r hr')
  have hint : IntegrableOn (fun r => ρ r * Real.exp (-r * t))
      (Ioi (1/4)) := by
    have hc : Continuous (fun r : ℝ => ρ r * Real.exp (-r * t)) := by
      fun_prop
    have hmem : ∀ᵐ r ∂(volume.restrict (Ioi (1/4 : ℝ))),
        r ∈ Ioi (1/4 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    unfold IntegrableOn at hmaj ⊢
    refine Integrable.mono_nonneg hmaj hc.aestronglyMeasurable ?_ ?_
    · filter_upwards [hmem] with r hr
      exact mul_nonneg (hρ r hr) (Real.exp_pos _).le
    · filter_upwards [hmem] with r hr
      exact hle r hr
  refine ⟨hint, ?_⟩
  calc
    (∫ r in Ioi (1/4 : ℝ), ρ r * Real.exp (-r * t)) ≤
        ∫ r in Ioi (1/4 : ℝ), A * Real.exp ((-t / 2) * r) :=
      setIntegral_mono_on hint hmaj measurableSet_Ioi hle
    _ = 4 * C * (t⁻¹ + t ^ (-1 - s)) * Real.exp (-t / 4) :=
      hval

end Fisher
