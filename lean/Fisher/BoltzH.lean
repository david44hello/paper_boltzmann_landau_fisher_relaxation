-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHInitial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ T : ℝ} {f : Flow} {b : Kernel}

/-- Entropy dissipation on any time interval, including those starting
at time zero. The collision density is jointly integrable in time, both
velocities and the scattering direction. -/
theorem entropy_on_interval (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ r ∈ Icc 0 T, Normalized (f r))
    (h₀ : ContinuousWithinAt (fun r => entropy (f r)) (Icc 0 T) 0)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ T) :
    Integrable (fun z : ℝ × Event => entropyIntegrand γ b (f z.1) z.2)
        ((volume.restrict (Ioc a c)).prod eventMeasure) ∧
    (∀ᵐ r ∂volume.restrict (Ioc a c), Integrable (entropyIntegrand γ b (f r)) eventMeasure) ∧
    IntegrableOn (fun r => Povzner.dissipation γ b (f r)) (Ioc a c) ∧
    entropy (f c) + (∫ r in Ioc a c, Povzner.dissipation γ b (f r)) ≤ entropy (f a) := by
  have hbound : entropy (f c) ≤ entropy (f a) ∧
      (∫⁻ r in Ioc a c, production γ b (f r)) ≤
        ENNReal.ofReal (4 * (entropy (f a) - entropy (f c))) := by
    rcases ha.eq_or_lt with he | hp
    · subst a
      exact entropy_initial hb hγ hγ' h hd hn h₀ ⟨hac, hc⟩
    obtain ⟨hle, hbnd⟩ := entropy_strip hb hγ hγ' h hd hn hp hac.le hc
    exact ⟨hle, (lintegral_mono_set Ioc_subset_Icc_self).trans hbnd⟩
  obtain ⟨hi, hae, hD, hle⟩ := dissipation_of_bound hb h measurableSet_Ioc
    (Ioc_subset_Ioc ha hc) (sub_nonneg.mpr hbound.1) hbound.2
  exact ⟨hi, hae, hD, by linarith⟩

/-- Smooth Boltzmann H-theorem for soft potentials and the Maxwell endpoint.
The initial relative entropy is finite by hypothesis and serves as the
entropy ceiling. Dissipation uses the normalized angular probability. -/
theorem entropy_law (hb : AngularKernel b) (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ r ∈ Icc 0 T, Normalized (f r))
    (h₀ : ContinuousWithinAt (fun r => entropy (f r)) (Icc 0 T) 0)
    (hfin : Integrable (fun v => f 0 v * Real.log (f 0 v / gauss v))) :
    (∀ t ∈ Icc 0 T, Integrable (fun v => f t v * Real.log (f t v / gauss v))) ∧
    (∀ t ∈ Ioc 0 T, IntegrableOn (fun r => Povzner.dissipation γ b (f r)) (Ioc 0 t)) ∧
    (∀ t ∈ Ioc 0 T, 0 ≤ Povzner.dissipation γ b (f t)) ∧
    (∀ t ∈ Ioc 0 T, entropy (f t) +
      (∫ r in Ioc 0 t, Povzner.dissipation γ b (f r)) ≤ entropy (f 0)) ∧
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (entropyIntegrand γ b (f t)) eventMeasure) := by
  have hs (t) (ht : t ∈ Ioc 0 T) :=
    entropy_on_interval hb hγ.le (hγ'.trans zero_le_one) h hd hn h₀ le_rfl ht.1 ht.2
  refine ⟨?_, fun t ht => (hs t ht).2.2.1, ?_, fun t ht => (hs t ht).2.2.2, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      exact hfin
    have ht' : t ∈ Ioc 0 T := ⟨hp, ht.2⟩
    have hf := h.smooth t ht'
    have hpos := h.positive t ht'
    obtain ⟨C, hC, hsp⟩ := spatial_bounds
      (fun r hr => h.smooth r ⟨hp.trans_le hr.1, hr.2.trans ht.2⟩) hd.lift hp le_rfl ht.2
    exact (relative_entropy (hn t ht) hpos (entropy_integrable hf.continuous hpos
      (by linarith : 0 < C + 180)
      ((hsp t (left_mem_Icc.mpr le_rfl) 0).remove_background hf))).1
  · intro t ht
    exact div_nonneg (integral_nonneg (production_nonneg hb (h.positive t ht) γ)) (by norm_num)
  · rcases lt_or_ge 0 T with hT | hT
    · exact (hs T ⟨hT, le_rfl⟩).2.1
    · simp [Ioc_eq_empty_of_le hT]

end Fisher.BoltzH
