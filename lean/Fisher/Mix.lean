-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Interchange of a nonnegative kernel mixture and its quadratic form. -/
theorem pair_mixture {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (c g : X → ℝ) (h : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (b : ℝ → ℝ) (δ : ℝ)
    (hm : AEStronglyMeasurable (fun p : X × ℝ => g p.1 * (h p.2 (c p.1) * w p.2))
      (μ.prod (volume.restrict (Ioi δ))))
    (hn : ∀ x, ∀ t > δ, 0 ≤ g x * (h t (c x) * w t))
    (hh : ∀ᵐ x ∂μ, IntegrableOn (fun t => h t (c x) * w t) (Ioi δ) ∧
      (∫ t in Ioi δ, h t (c x) * w t) = b (c x))
    (hi : Integrable (fun x => g x * b (c x)) μ) :
    IntegrableOn (fun t => (∫ x, g x * h t (c x) ∂μ) * w t) (Ioi δ) ∧
    (∫ t in Ioi δ, (∫ x, g x * h t (c x) ∂μ) * w t) =
      ∫ x, g x * b (c x) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi δ)
  let F : X × ℝ → ℝ := fun p => g p.1 * (h p.2 (c p.1) * w p.2)
  have hδ : ∀ᵐ t ∂ν, t ∈ Ioi δ :=
    ae_restrict_mem measurableSet_Ioi
  have hsec : (fun x => ∫ t, F (x, t) ∂ν) =ᵐ[μ]
      (fun x => g x * b (c x)) := by
    filter_upwards [hh] with x hx
    change (∫ t in Ioi δ, g x * (h t (c x) * w t)) = g x * b (c x)
    rw [integral_const_mul, hx.2]
  have hF : Integrable F (μ.prod ν) := by
    have hmF : AEStronglyMeasurable F (μ.prod ν) := hm
    refine (integrable_prod_iff hmF).2 ⟨?_, ?_⟩
    · filter_upwards [hh] with x hx
      have ht : Integrable (fun t => h t (c x) * w t) ν := hx.1
      exact ht.const_mul (g x)
    · apply hi.congr
      filter_upwards [hsec] with x hx
      calc
        g x * b (c x) = ∫ t, F (x, t) ∂ν := hx.symm
        _ = ∫ t, ‖F (x, t)‖ ∂ν := by
          apply integral_congr_ae
          filter_upwards [hδ] with t ht
          exact (Real.norm_of_nonneg (hn x t ht)).symm
  have heq : (fun t => (∫ x, g x * h t (c x) ∂μ) * w t) =
      (fun t => ∫ x, F (x, t) ∂μ) := by
    funext t
    change (∫ x, g x * h t (c x) ∂μ) * w t =
      ∫ x, g x * (h t (c x) * w t) ∂μ
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_assoc _ _ _
  rw [heq]
  constructor
  · change Integrable (fun t => ∫ x, F (x, t) ∂μ) ν
    first
    | exact hF.integral_prod_left
    | exact hF.integral_prod_right
  · calc
      (∫ t, ∫ x, F (x, t) ∂μ ∂ν) = ∫ p, F p ∂(μ.prod ν) :=
        (integral_prod_symm F hF).symm
      _ = ∫ x, ∫ t, F (x, t) ∂ν ∂μ := integral_prod F hF
      _ = ∫ x, g x * b (c x) ∂μ := integral_congr_ae hsec

end Fisher
