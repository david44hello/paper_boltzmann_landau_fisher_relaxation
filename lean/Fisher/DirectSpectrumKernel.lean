-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.DirectSpectrumRotation
public import Fisher.VariationZonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.DirectSpectrum

open Variation

/-- Integral of the compensating weight for any measurable angular kernel. -/
lemma sine_weight {b : Kernel} (hb : AngularKernel b) :
    Integrable (fun p => (1 - cosine p ^ 2) * b (cosine p)) pairMeasure ∧
    (∫ p, (1 - cosine p ^ 2) * b (cosine p) ∂pairMeasure) = B₂ b := by
  let g : Kernel := fun c => (1 - c ^ 2) * b c
  have hg : Measurable g := Measurable.mul (by fun_prop) hb.1
  refine ⟨(integrableKernel_of_integrableOn (h := g) hb.2.2).pair, ?_⟩
  change (∫ p, g (cosine p) ∂surf.prod surf) = (∫ c in Icc (-1:ℝ) 1, g c) / 2
  rw [← integral_map cosine_cont.aemeasurable hg.aestronglyMeasurable,
    pair_cosine_law, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- Integrate a pointwise bound on the orthogonal averages. Tonelli gives
integrability from the averaged estimate, even when the kernel has infinite mass. -/
theorem integrate_average {F : Pair → ℝ} (hF : Continuous F) (hn : ∀ p, 0 ≤ F p)
    {K : ℝ} (hK : ∀ p, (∫ R, F (turnPair R p) ∂frames) ≤ (1 - cosine p ^ 2) * K)
    {b : Kernel} (hb : AngularKernel b) :
    Integrable (pairCost F b) pairMeasure ∧
      (∫ p, pairCost F b p ∂pairMeasure) ≤ B₂ b * K := by
  let : IsProbabilityMeasure pairMeasure := by unfold pairMeasure; infer_instance
  let : SFinite frames := inferInstance
  let : SFinite pairMeasure := inferInstance
  let J : Pair × Orth → ℝ := fun z => pairCost F b (turnPair z.2 z.1)
  have hm : Measurable (pairCost F b) := hF.measurable.mul (hb.1.comp cosine_cont.measurable)
  have hj : AEStronglyMeasurable J (pairMeasure.prod frames) :=
    (hm.comp (turnPair_continuous continuous_snd continuous_fst).measurable).aestronglyMeasurable
  have hj0 (p : Pair) (R : Orth) : 0 ≤ J (p,R) :=
    mul_nonneg (hn _) (hb.2.1 _ (cosine_mem _))
  have he (p : Pair) (R : Orth) : J (p,R) = F (turnPair R p) * b (cosine p) := by
    simp only [J, pairCost, turnPair_cosine]
  have hle (p : Pair) : (∫ R, J (p,R) ∂frames) ≤ (1 - cosine p ^ 2) * b (cosine p) * K := by
    simp_rw [he]
    rw [integral_mul_const, mul_right_comm (1 - cosine p ^ 2)]
    exact mul_le_mul_of_nonneg_right (hK p) (hb.2.1 _ (cosine_mem p))
  obtain ⟨hi, hw⟩ := sine_weight hb
  have hav : Integrable (fun p => ∫ R, J (p,R) ∂frames) pairMeasure :=
    (hi.mul_const K).mono_nonneg hj.integral_prod_right'
      (ae_of_all _ fun p => integral_nonneg (hj0 p)) (ae_of_all _ hle)
  have hprod : Integrable J (pairMeasure.prod frames) := by
    rw [integrable_prod_iff hj]
    constructor
    · refine ae_of_all _ fun p => ?_
      simp_rw [he]
      have hc : Continuous (fun R => F (turnPair R p)) :=
        hF.comp (turnPair_continuous continuous_id continuous_const)
      exact (integrable_frames hc).mul_const _
    · simpa only [Real.norm_of_nonneg (hj0 _ _)] using hav
  constructor
  · obtain ⟨R,hR⟩ := hprod.prod_left_ae.exists
    have hr := turnPair_preserving R
    have h := (integrable_map_measure hm.aestronglyMeasurable hr.measurable.aemeasurable).mpr hR
    rwa [hr.map_eq] at h
  · have hs (R : Orth) : (∫ p, J (p,R) ∂pairMeasure) = ∫ p, pairCost F b p ∂pairMeasure := by
      have hr := turnPair_preserving R
      change (∫ p, pairCost F b (turnPair R p) ∂pairMeasure) = _
      rw [← integral_map hr.measurable.aemeasurable hm.aestronglyMeasurable, hr.map_eq]
    have h := integral_integral_swap (f := fun p R => J (p,R)) hprod
    simp_rw [hs] at h
    have hbound := integral_mono hav (hi.mul_const K) hle
    rw [integral_mul_const, hw, h] at hbound
    simpa using hbound

end Fisher.DirectSpectrum
