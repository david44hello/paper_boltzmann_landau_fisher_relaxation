-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ T a c C : ℝ} {f : Flow} {b : Kernel}

/-- Rate of decrease of the regularized absolute entropy. -/
def rate (T : ℝ) (f : Flow) (n : ℕ) (t : ℝ) :=
  ∫ v, test (regularize n (f t)) v * timeD T f t v

theorem time_chain (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T)
    (hC : 0 < C) (n : ℕ) (hsp : ∀ t ∈ Icc a c, SpatialBounds (regularize n (f t)) C) :
    IntegrableOn (rate T f n) (Icc a c) ∧
    (∫ t in Icc a c, rate T f n t) =
      absoluteEntropy (regularize n (f a)) - absoluteEntropy (regularize n (f c)) := by
  have hs : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  let g := regularize n ∘ f
  let R := fun t v => test (g t) v * timeD T f t v
  let H := fun t v => -(g t v * Real.log (g t v))
  have hp (t) (ht : t ∈ Icc a c) (v) : 0 < g t v := regularize_pos (h.positive t (hs ht)) n v
  have hg : ContinuousOn (Function.uncurry g) (Icc a c ×ˢ univ) :=
    (h.continuous.mono (Set.prod_mono hs (Subset.refl _))).add
      (continuousOn_const.mul (background_smooth.continuous.comp continuous_snd).continuousOn)
  have hq : ContinuousOn (Function.uncurry (timeD T f)) (Icc a c ×ˢ univ) :=
    (continuousMultilinearCurryFin0 ℝ V ℝ).continuous.comp_continuousOn
      ((hd 0).2.2.2.mono (Set.prod_mono hs (Subset.refl _)))
  have hR : ContinuousOn (Function.uncurry R) (Icc a c ×ˢ univ) :=
    (continuousOn_const.add (hg.log (fun z hz => (hp z.1 hz.1 z.2).ne'))).neg.mul hq
  obtain ⟨D, hD, hqD⟩ := strip_decay (hd 0).2.1 ha hac hc
  simp only [norm_iteratedFDeriv_zero] at hqD
  let μ := (volume.restrict (Icc a c)).prod (volume : Measure V)
  have hm : AEStronglyMeasurable (Function.uncurry R) μ := by
    rw [show μ = (volume.prod (volume : Measure V)).restrict (Icc a c ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ _]
    exact hR.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Icc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hi : Integrable (Function.uncurry R) μ := by
    have hB := (majorant_integrable tail_integrable (weighted_tail C) n).const_mul D
    refine (hB.comp_snd _).mono' hm ?_
    filter_upwards [ht] with z hz
    change ‖test (g z.1) z.2 * timeD T f z.1 z.2‖ ≤ D * (majorant C n z.2 * tail z.2)
    rw [norm_mul]
    have hu := log_test_bound (h.positive z.1 (hs hz)) hC n (hsp z.1 hz) z.2
    have hv := (hqD z.1 hz z.2).trans (mul_le_mul_of_nonneg_left (background_le_tail z.2) hD.le)
    exact (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)).trans
      (le_of_eq (by ring))
  have hv (v : V) : (∫ t in Icc a c, R t v) = H c v - H a v := by
    have hgv : ContinuousOn (fun t => g t v) (Icc a c) :=
      hg.comp (continuous_id.continuousOn.prodMk continuousOn_const)
        (fun _ ht => ⟨ht, mem_univ _⟩)
    have hrv : ContinuousOn (fun t => R t v) (Icc a c) :=
      hR.comp (continuous_id.continuousOn.prodMk continuousOn_const)
        (fun _ ht => ⟨ht, mem_univ _⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => H t v) hac
      (Real.continuous_mul_log.comp_continuousOn hgv).neg ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
        (hrv.integrableOn_compact isCompact_Icc))
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨d, hd', _⟩ := h.pde t (hs ht') v
    have hg' : HasDerivAt (fun r => g r v) (timeD T f t v) t := by
      unfold timeD
      rw [hd'.derivWithin (uniqueDiffOn_Ioc 0 T t (hs ht'))]
      exact ((hd'.mono hs).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).add_const _
    have h' := ((Real.hasDerivAt_mul_log (hp t ht' v).ne').comp t hg').neg
    simpa only [Function.comp_def, R, H, test, neg_mul, add_comm] using! h'
  have he (t) (ht : t ∈ Icc a c) : Integrable (H t) :=
    (entropy_integrable (regularize_smooth (h.smooth t (hs ht)) n).continuous
      (hp t ht) hC (hsp t ht)).neg
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ t in Icc a c, ∫ v, R t v) = _
  rw [integral_integral_swap hi]
  simp_rw [hv]
  rw [integral_sub (he c (right_mem_Icc.mpr hac)) (he a (left_mem_Icc.mpr hac))]
  dsimp only [H, g, Function.comp_apply, absoluteEntropy]
  rw [integral_neg, integral_neg]
  ring

end Fisher.BoltzH
