-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTest
public import Fisher.BoltzmannGrowth
public import Fisher.TimeCompact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Fisher.BoltzPass
open BoltzTest LandauTail RoughInfo

variable {γ B T H : ℝ} {b : Kernel} {f : Flow} {ψ : Density}

/-- The Hessian of a scalar test has the same operator norm in the dual
and gradient descriptions. This gives the H⁴ bound used in time. -/
theorem hessianSup_le_h4 (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    hessianSup ψ ≤ embeddingConstant * testH4 ψ := by
  apply hessianSup_le
  intro v
  have he := (InnerProductSpace.toDual ℝ V).symm.norm_iteratedFDeriv_comp_left
    (fderiv ℝ ψ) v 1
  simp only [norm_iteratedFDeriv_one] at he
  rw [← he]
  exact (h4_test hs hc).bound v

private theorem continuous_pairing {Q : Collision} (h : Classical Q γ T f)
    (hd : DecayOnStrips T f 0) (hs : Continuous ψ) (hc : HasCompactSupport ψ)
    (h₀ : ContinuousWithinAt (fun t => pairing (f t) ψ) (Ici 0) 0) :
    ContinuousOn (fun t => pairing (f t) ψ) (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    exact h₀.mono Icc_subset_Ici_self
  obtain ⟨a, ha, hat⟩ := exists_between hp
  obtain ⟨M, hM⟩ := hd a T ha (hat.le.trans ht.2) le_rfl 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hM
  have hi := hs.integrable_of_hasCompactSupport (μ := volume) hc
  have hu : ContinuousOn (fun r => pairing (f r) ψ) (Icc a T) := by
    refine continuousOn_of_dominated (F := fun r v => ψ v * f r v)
      (fun r hr => (hs.mul (h.smooth r ⟨ha.trans_le hr.1, hr.2⟩).continuous).aestronglyMeasurable)
      (fun r hr => ae_of_all _ fun v => ?_) (hi.norm.mul_const M) (ae_of_all _ fun v => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM r hr v) (norm_nonneg _)
    · exact continuousOn_const.mul (h.continuous.comp
        (continuous_id.prodMk (continuous_const (y := v))).continuousOn
        (fun _ hr => ⟨⟨ha.trans_le hr.1, hr.2⟩, mem_univ _⟩))
  refine (hu t ⟨hat.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat)]
    with r hr hr' using ⟨hr'.le, hr.2⟩

/-- The Boltzmann equation tested on every closed time subinterval,
including those beginning at the initial trace. -/
theorem boltzmann_pairing_estimate (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (hb : AngularKernel b) (hB : B₂ b ≤ B) (hT : 0 < T)
    (h : SmoothBoltzmann b γ T H f)
    (h₀ : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContinuousWithinAt (fun t => ∫ v, φ v * f t v) (Ici 0) 0) :
    PairingEstimate f T ((1 + 25 * B) * embeddingConstant) (boltzmannD γ b f) (R γ b f) := by
  have hB₀ := (B_nonneg hb).trans hB
  let K := (1 + 25 * B) * embeddingConstant
  have hK : 0 ≤ K := mul_nonneg (by positivity) embeddingConstant_nonneg
  have hr (φ : Density) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        |R γ b f φ t| ≤ K * testH4 φ * (Real.sqrt (boltzmannD γ b f t) + 1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h.production] with t ht he
    refine (rate_bound hγ hγ' hb hB h.classical h.decay hs hc ⟨ht.1, ht.2.le⟩
      (h.interior t ht) he).trans ?_
    unfold K boltzmannD
    rw [mul_assoc (1 + 25 * B) embeddingConstant]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hessianSup_le_h4 hs hc) (by positivity)) (by positivity)
  refine ⟨fun _ hs _ => measurable_R hb h.classical hs.continuous, hr, ?_⟩
  intro φ hs hc u v hu huv hv
  have hd := h.entropy.dissipation T ⟨hT, le_rfl⟩
  have hi : IntegrableOn (R γ b f φ) (Ioc 0 T) := by
    have h₂ : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 T) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine ((Integrable.add hd h₂).const_mul (K * testH4 φ)).mono'
      (measurable_R hb h.classical hs.continuous) ?_
    filter_upwards [hr φ hs hc, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [Real.norm_eq_abs]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (Real.sqrt_nonneg _)))
    change Real.sqrt (boltzmannD γ b f t) + 1 ≤ boltzmannD γ b f t + 2
    nlinarith only [Real.sq_sqrt (h.entropy.nonneg t ht'),
      sq_nonneg (Real.sqrt (boltzmannD γ b f t) - 1), h.entropy.nonneg t ht']
  symm
  rw [← intervalIntegral.integral_of_le huv]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    ((continuous_pairing h.classical (h.decay 0).1 hs.continuous hc (h₀ φ hs hc)).mono
      (Icc_subset_Icc hu hv)) ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (hi.mono_set (Ioc_subset_Ioc hu hv)))
  exact fun t ht => pairing_derivative hγ hγ' hb h.classical h.decay hs hc
    ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩

end Fisher.BoltzPass
