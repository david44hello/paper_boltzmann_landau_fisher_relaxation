-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

open Real

/-- A positive heat mixture defines a concave spectral function. -/
theorem heat_concave (w : ℝ → ℝ) (hw : ∀ t > 0, 0 ≤ w t)
    (hi : ∀ x : ℝ, 0 ≤ x →
      IntegrableOn (fun t => (1 - Real.exp (-t*x))*w t) (Ioi 0)) :
    ConcaveOn ℝ (Ici 0) (fun x => ∫ t in Ioi 0, (1 - Real.exp (-t*x))*w t) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hxy : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hix : Integrable (fun t => (1 - Real.exp (-t*x))*w t)
      (volume.restrict (Ioi 0)) := hi x hx
  have hiy : Integrable (fun t => (1 - Real.exp (-t*y))*w t)
      (volume.restrict (Ioi 0)) := hi y hy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hix.const_mul a) (hiy.const_mul b)]
  refine setIntegral_mono_on ((hix.const_mul a).add (hiy.const_mul b))
    (hi _ hxy) measurableSet_Ioi ?_
  intro t ht
  have he := convexOn_exp.2 (mem_univ (-t * x)) (mem_univ (-t * y)) ha hb hab
  simp only [smul_eq_mul] at he
  rw [show a * (-t * x) + b * (-t * y) = -t * (a * x + b * y) by ring] at he
  have hc : a * (1 - Real.exp (-t * x)) + b * (1 - Real.exp (-t * y)) ≤
      1 - Real.exp (-t * (a * x + b * y)) := by
    linarith only [he, hab]
  calc
    _ = (a * (1 - Real.exp (-t * x)) + b * (1 - Real.exp (-t * y))) * w t := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (hw t ht)

end Fisher
