-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestExchange
public import Fisher.BoltzTestRate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

theorem cutoff_pairing {b : Kernel} {ψ f : Density} {γ : ℝ} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f))
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) (n : ℕ) :
    (∫ v, ψ v * velocityRate γ (boundedSymm b n) f v) =
      ∫ z, integrand γ (boundedSymm b n) ψ f z := by
  obtain ⟨ht, hw⟩ := integrable_weak hb hp hm hi hs hc n
  rw [← regroup ht, weak_exchange hb hp hm hi hs hc, eventMeasure, integral_prod _ hw]
  exact integral_congr_ae (.of_forall (event_average hb hs n γ f))

theorem velocity_domination {γ T : ℝ} {b : Kernel} {f : Flow} (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ M : Density, Integrable M ∧ ∀ n v, |velocityRate γ (boundedSymm b n) (f t) v| ≤ M v := by
  have hf := h.smooth t ht
  have hγ₁ := hγ'.trans zero_le_one
  obtain ⟨C, _, hC⟩ := BoltzLift.spatial_bounds
    (fun s (hs : s ∈ Icc t t) => h.smooth s ⟨ht.1.trans_le hs.1, hs.2.trans ht.2⟩)
    hd.lift ht.1 le_rfl ht.2
  have hu := (hC t (left_mem_Icc.mpr le_rfl) 0).remove_background hf
  rcases (B_nonneg hb).eq_or_lt with hB | hB
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun n v => ?_⟩
    rw [velocityRate, integral_prod _ (BoltzLift.cutoff_finite hb hγ.le hγ₁ hf hu n v)]
    suffices he : (∫ w, ∫ σ, boltzIntegrand γ (boundedSymm b n) (f t) v (w,σ) ∂surf) = 0 by
      rw [he, abs_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [volume.ae_ne v] with w hw
    have hr : 0 < (Holder.centerRadius (v,w)).2 := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
    have ha := BoltzLift.jump_average zones hb n hu hf _ hr (BoltzLift.incoming v w hw.symm)
    rw [← hB, mul_zero, abs_nonpos_iff] at ha
    simp_rw [BoltzLift.collision_jump _ _ _ v w hw.symm]
    rw [integral_const_mul, ha, mul_zero]
    rfl
  · exact ⟨_, BoltzLift.envelope_integrable b (C+180),
      (BoltzLift.angular_control zones hb hB hγ.le hγ₁ hf hu).bound⟩

/-- The cutoff equation gives the weak pairing with the full angular kernel
at each interior time. -/
theorem pairing_timeD {γ T : ℝ} {b : Kernel} {f : Flow} (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ v, ψ v * timeD T f t v) = R γ b f ψ t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hp := h.positive t ht'
  have hm := (h.smooth t ht').continuous.measurable
  have hi := collision_weight_integrable (k := 2) (by norm_num) hγ (hγ'.trans zero_le_one)
    (hd 0).1 ht' hm hp
  obtain ⟨M, hM, hbound⟩ := velocity_domination hγ hγ' hb h hd ht'
  obtain ⟨K,hK⟩ := hs.continuous.bounded_above_of_compact_support hc
  have hl : Tendsto (fun n => ∫ v, ψ v * velocityRate γ (boundedSymm b n) (f t) v)
      atTop (𝓝 (∫ v, ψ v * timeD T f t v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (hs.continuous.measurable.mul (BoltzLift.cutoffQ_measurable hb γ n
        (h.smooth t ht').continuous)).aestronglyMeasurable) (hM.const_mul K) ?_
      (.of_forall fun v => (velocity_limit h ht v).const_mul _)
    intro n
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul (hK v) (by rw [Real.norm_eq_abs]; exact hbound n v)
      (norm_nonneg _) ((norm_nonneg _).trans (hK v))
  simp_rw [cutoff_pairing hb hp hm hi hs.continuous hc] at hl
  exact tendsto_nhds_unique hl (rate_limit hb hs hc hp hm hi)

/-- Differentiation of the time pairing against an arbitrary smooth
compactly supported velocity test. -/
theorem pairing_derivative {γ T : ℝ} {b : Kernel} {f : Flow} (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ v, ψ v * f r v) (R γ b f ψ t) t := by
  rw [← pairing_timeD hγ hγ' hb h hd hs hc ht]
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have ha : 0 < t/2 := half_pos ht.1
  have hn := Ioo_mem_nhds (show t/2 < t from half_lt_self ht.1) ht.2
  obtain ⟨C, hC⟩ := (hd 0).2.1 (t/2) T ha (by linarith [ht.1,ht.2]) le_rfl 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC
  have hi := hs.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hu : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun v => ψ v * f r v) volume := by
    filter_upwards [hn] with r hr
    exact (hs.continuous.mul (h.smooth r ⟨ha.trans hr.1,hr.2.le⟩).continuous).aestronglyMeasurable
  have h₀ : Integrable (fun v => ψ v * f t v) :=
    (hs.continuous.mul (h.smooth t ht').continuous).integrable_of_hasCompactSupport hc.mul_right
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => ψ v * f r v) (F' := fun r v => ψ v * timeD T f r v)
    hn hu h₀ (hs.continuous.mul (spatial_timeD hd ht')).aestronglyMeasurable
    (.of_forall fun v r hr => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC r (Ioo_subset_Icc_self hr) v) (norm_nonneg _))
    (hi.norm.mul_const C)
    (.of_forall fun v r hr => (timeD_derivative h
      (show r ∈ Ioo 0 T from ⟨ha.trans hr.1,hr.2⟩) v).const_mul _)).2

end Fisher.BoltzTest
