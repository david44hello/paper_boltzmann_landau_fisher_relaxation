-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- A time dependent family of slices with an integrable speed bound. -/
structure PathBounds (a c δ C : ℝ) (g q : Flow) (M : Density) : Prop where
  slices : ∀ t ∈ Icc a c, Slice (g t) δ C
  derivative : ∀ t ∈ Icc a c, ∀ v,
    HasDerivWithinAt (fun s => g s v) (q t v) (Icc a c) t
  measurable : ∀ t ∈ Icc a c, Measurable (q t)
  speed : ∀ t ∈ Icc a c, ∀ v, ‖q t v‖ ≤ M v
  integrable : Integrable M

namespace PathBounds

variable {a c δ C : ℝ} {g q : Flow} {M : Density}

theorem velocity_lipschitz (h : PathBounds a c δ C g q M)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) (v : V) :
    ‖g s v - g t v‖ ≤ M v * ‖s - t‖ :=
  (convex_Icc a c).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => h.derivative x hx v) (fun x hx => h.speed x hx v) ht hs

theorem pairing_lipschitz (h : PathBounds a c δ C g q M)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) {u : Density} (hu : Slice u δ C) :
    ‖pairing u (g s) - pairing u (g t)‖ ≤ (2922 * C / δ * ∫ v, M v) * ‖s - t‖ := by
  rw [pairing, pairing, ← integral_sub (hu.test_integrable (h.slices s hs).integrable)
      (hu.test_integrable (h.slices t ht).integrable),
    ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((h.integrable.const_mul _).mul_const _) (.of_forall fun v => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul (hu.variation_bound v) (h.velocity_lipschitz hs ht v) (norm_nonneg _)
    (by have := hu.positive; have := hu.bound_pos; positivity)

/-- Taking the supporting score at each of the two endpoints gives
two one-sided estimates with the same Lipschitz constant. -/
theorem absolutelyContinuous (h : PathBounds a c δ C g q M) (hac : a ≤ c) :
    AbsolutelyContinuousOnInterval (fun t => -scoreInfo (g t)) a c := by
  let K := 2922 * C / δ * ∫ v, M v
  have hle {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) :
      -scoreInfo (g s) - -scoreInfo (g t) ≤ K * ‖s - t‖ := by
    have hu := h.slices t ht
    have hL := h.pairing_lipschitz hs ht hu
    rw [Real.norm_eq_abs, hu.pairing_self] at hL
    exact (sub_le_sub (hu.support (h.slices s hs)) le_rfl).trans (le_of_abs_le hL)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal K)
  rw [uIcc_of_le hac]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  refine le_trans (b := K * ‖s - t‖) (abs_le.mpr ⟨?_, hle hs ht⟩)
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))
  rw [neg_le, neg_sub, norm_sub_rev]
  exact hle ht hs

theorem test_derivative (h : PathBounds a c δ C g q M) {u : Density} (hu : Slice u δ C)
    {t : ℝ} (ht : t ∈ Ioo a c) :
    HasDerivAt (fun s => pairing u (g s)) (pairing u (q t)) t := by
  let F := fun s v => -firstVariation u v * g s v
  let D := fun s v => -firstVariation u v * q s v
  have hn : Ioo a c ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [hn] with s hs
    exact (hu.test_integrable (h.slices s (Ioo_subset_Icc_self hs)).integrable).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D t) volume :=
    ((firstVariation_measurable hu.smooth.continuous).neg.mul
      (h.measurable t (Ioo_subset_Icc_self ht))).aestronglyMeasurable
  have hB : ∀ᵐ v, ∀ s ∈ Ioo a c, ‖D s v‖ ≤ 2922 * C / δ * M v := by
    filter_upwards with v
    intro s hs
    dsimp only [D]
    rw [norm_mul]
    exact mul_le_mul (hu.variation_bound v) (h.speed s (Ioo_subset_Icc_self hs) v)
      (norm_nonneg _) ((norm_nonneg _).trans (hu.variation_bound v))
  have hD : ∀ᵐ v, ∀ s ∈ Ioo a c, HasDerivAt (fun x => F x v) (D s v) s := by
    filter_upwards with v
    intro s hs
    exact ((h.derivative s (Ioo_subset_Icc_self hs) v).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (hu.test_integrable (h.slices t (Ioo_subset_Icc_self ht)).integrable)
    hd hB (h.integrable.const_mul _) hD).2

/-- At a differentiability point the frozen supporting functional touches
the negative information from above, hence has the same derivative. -/
theorem derivative_ae (h : PathBounds a c δ C g q M) (hac : a ≤ c) :
    deriv (fun t => -scoreInfo (g t)) =ᵐ[volume.restrict (Icc a c)]
      (fun t => pairing (g t) (q t)) := by
  let I := fun t => -scoreInfo (g t)
  have hd := (h.absolutelyContinuous hac).ae_differentiableAt
  rw [uIcc_of_le hac] at hd
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := c))]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hd] with t ht hdt
  have ht' := Ioo_subset_Icc_self ht
  have hu := h.slices t ht'
  let P := fun s => pairing (g t) (g s)
  have hex : IsLocalMax (fun s => I s - P s) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    change I s - P s ≤ I t - P t
    rw [show P t = I t from hu.pairing_self, sub_self]
    exact sub_nonpos.mpr (hu.support (h.slices _ hs))
  have he := (hdt ht').hasDerivAt.sub (h.test_derivative hu ht)
  exact sub_eq_zero.mp (he.deriv.symm.trans hex.deriv_eq_zero)

end PathBounds

/-- The chain rule needs only the zeroth order time decay. Measurability
of the velocitywise time derivative follows from the cutoff equation. -/
theorem time_variation {T γ a c : ℝ} {b : Kernel} {f : Flow}
    (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f)
    (hreg : LiftRegularity T f) (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T) (n : ℕ) :
    TimeVariation T f a c n := by
  have hs : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  have hf (t) (ht : t ∈ Icc a c) := h.smooth t (hs ht)
  obtain ⟨C, hC, hsp⟩ := spatial_bounds hf hreg ha hac hc
  obtain ⟨D, _, hD⟩ := strip_decay (hreg.2 0 (by decide)) ha hac hc
  simp only [norm_iteratedFDeriv_zero] at hD
  have hpath : PathBounds a c (ε n) C (regularize n ∘ f) (timeD T f)
      (fun v => D * background v) := by
    refine ⟨fun t ht => ⟨regularize_smooth (hf t ht) n,
      fun v => le_add_of_nonneg_left (h.positive t (hs ht) v).le, hsp t ht n, ε_pos n, hC⟩,
      ?_, ?_, hD, background_integrable.const_mul D⟩
    · intro t ht v
      obtain ⟨d, hd, _⟩ := h.pde t (hs ht) v
      unfold timeD
      rw [hd.derivWithin (uniqueDiffOn_Ioc 0 T t (hs ht))]
      exact (hd.mono hs).add_const _
    · intro t ht
      exact measurable_of_tendsto_metrizable
        (fun k => cutoffQ_measurable hb γ k (hf t ht).continuous)
        (tendsto_pi_nhds.mpr fun v => (equation_cutoff h (hs ht) v).2)
  exact ⟨hpath.absolutelyContinuous hac, hpath.derivative_ae hac⟩

end Fisher.BoltzLift
