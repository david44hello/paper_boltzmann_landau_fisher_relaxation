-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Transfer
public import Fisher.CutoffLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma B₂_cut_le {b : Kernel} (hb : AngularKernel b) (n : ℕ) :
    B₂ (fun t => min (b t) (n:ℝ)) ≤ B₂ b := by
  have hw : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ 1 - t^2 := by
    intro t ht
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  have hle : ∀ t ∈ Icc (-1:ℝ) 1,
      (1 - t^2) * min (b t) (n:ℝ) ≤ (1 - t^2) * b t := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw t ht)
  have hi : IntegrableOn (fun t => (1 - t^2) * min (b t) (n:ℝ))
      (Icc (-1:ℝ) 1) := by
    refine Integrable.mono_nonneg hb.2.2 ?_ ?_ ?_
    · have hm : Measurable (fun t : ℝ => 1 - t^2) := by fun_prop
      have hc : Measurable (fun t => min (b t) (n:ℝ)) :=
        hb.1.min measurable_const
      exact (hm.mul hc).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (hw t ht) (le_min (hb.2.1 t ht) (Nat.cast_nonneg n))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hle t ht
  unfold B₂
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_on hi hb.2.2 measurableSet_Icc hle) (by norm_num)

/-- Extension of the bounded-kernel estimate to an integrable angular moment. -/
theorem jump_poincare {f : Density} {b : Kernel} (hf : PositiveSphere f)
    (hb : AngularKernel b) (hgl : Integrable (pairCost (hellCost f) b) pairMeasure)
    (bounded : ∀ n : ℕ,
      let c : Kernel := fun t => min (b t) (n:ℝ)
      let g : Pair → ℝ := fun p => (Real.sqrt (f p.2) - Real.sqrt (f p.1))^2
      Integrable (pairCost g c) pairMeasure ∧
      (∫ p, pairCost g c p ∂pairMeasure) ≤ B₂ c / 8 * sFisher f) :
    let g : Pair → ℝ := fun p => (Real.sqrt (f p.2) - Real.sqrt (f p.1))^2
    1/2 * jumpH b f ≤ ∫ p, pairCost g b p ∂pairMeasure ∧
      (∫ p, pairCost g b p ∂pairMeasure) ≤ B₂ b / 8 * sFisher f := by
  let g : Pair → ℝ := fun p => (Real.sqrt (f p.2) - Real.sqrt (f p.1))^2
  have hg : ∀ᵐ p ∂pairMeasure, 0 ≤ g p :=
    Eventually.of_forall fun p => sq_nonneg _
  have hbp : ∀ᵐ p ∂pairMeasure, 0 ≤ b (cosine p) :=
    Eventually.of_forall fun p => hb.2.1 _ (cosine_mem p)
  have hlim : Integrable (pairCost g b) pairMeasure ∧
      (∫ p, pairCost g b p ∂pairMeasure) ≤ B₂ b / 8 * sFisher f := by
    refine cutoff_limit pairMeasure g (fun p => b (cosine p))
      (C := B₂ b / 8 * sFisher f) hg hbp ?_ ?_
    · intro n
      exact (bounded n).1
    · intro n
      exact (bounded n).2.trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (B₂_cut_le hb n) (by norm_num))
          (sFisher_nonneg hf))
  refine ⟨?_, hlim.2⟩
  unfold jumpH
  rw [← integral_const_mul]
  refine integral_mono (hgl.const_mul (1 / 2 : ℝ)) hlim.1 ?_
  intro p
  change (1 / 2 : ℝ) * (hellCost f p * b (cosine p)) ≤ g p * b (cosine p)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hellinger_root (hf.2 p.2).le (hf.2 p.1).le)
    (hb.2.1 _ (cosine_mem p))

end Fisher
