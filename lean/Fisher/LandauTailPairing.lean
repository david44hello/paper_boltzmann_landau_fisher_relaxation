-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailKernel
public import Fisher.LandauTailDissipation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

variable {ψ g : Density} {B γ T : ℝ} {f : Flow}

/-- The weak remainder is controlled by the square root of the actual
entropy dissipation. The added one avoids division at equilibrium. -/
theorem collision_remainder (h : Test ψ B) (hg : Rapid g) (hn : Normalized g)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hi : Integrable (pair g (dissKernel γ g)) pairs) :
    |collision ψ γ g - ∫ u, weightedTerm ψ (splitWeight γ) g u ∂pairs| ≤
      2*B * (Real.sqrt (dissipation γ g) + 1) := by
  let K := Real.sqrt (dissipation γ g) + 1
  have hk : 0 < K := by unfold K; positivity
  have hb := h.nonneg
  have hD := dissipation_nonneg (fun v => (hg.positive v).le) γ
  have hd : dissipation γ g ≤ K^2 := by
    unfold K
    nlinarith [Real.sq_sqrt hD, Real.sqrt_nonneg (dissipation γ g)]
  have hw := (weak_integral h hg hγ.1).1
  have hq := (weighted_bound h (split_multiplier hγ) hg hn (Or.inl rfl : Localized ψ 0)).1
  let E := fun u => weakTerm ψ γ g u - weightedTerm ψ (splitWeight γ) g u
  have he : Integrable E pairs := hw.sub hq
  have hm := (mass_integrable hn).mul_prod (mass_integrable hn)
  have hr : Integrable (fun u : V × V =>
      pair g (dissKernel γ g) u + K^2 * (g u.1 * g u.2)) pairs :=
    hi.add (hm.const_mul _)
  have h₁ : (∫ u, K * ‖E u‖ ∂pairs) ≤
      ∫ u, B * (pair g (dissKernel γ g) u + K^2 * (g u.1 * g u.2)) ∂pairs := by
    apply integral_mono (he.norm.const_mul _) (hr.const_mul _)
    intro u
    dsimp only
    rw [Real.norm_eq_abs]
    exact remainder_bound h hg hγ.1 hk u.1 u.2
  rw [integral_const_mul, integral_const_mul B, integral_add hi (hm.const_mul _),
    integral_const_mul, integral_prod_mul g g, hn.mass, mul_one, mul_one] at h₁
  change K * _ ≤ B * (dissipation γ g + K^2) at h₁
  unfold collision
  rw [← integral_sub hw hq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm E).trans ?_
  apply le_of_mul_le_mul_left _ hk
  change _ ≤ K * (2*B*K)
  linarith only [h₁, mul_le_mul_of_nonneg_left hd hb]

theorem collision_bound (h : Test ψ B) (hg : Rapid g) (hn : Normalized g)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hi : Integrable (pair g (dissKernel γ g)) pairs) :
    |collision ψ γ g| ≤ 578*B * (Real.sqrt (dissipation γ g) + 1) := by
  have hr := collision_remainder h hg hn hγ hi
  have hq := (weighted_bound h (split_multiplier hγ) hg hn (Or.inl rfl : Localized ψ 0)).2
  rw [tail_zero hn] at hq
  have hb := mul_nonneg h.nonneg (Real.sqrt_nonneg (dissipation γ g))
  rw [abs_le] at hr hq ⊢
  constructor <;> linarith only [hr.1,hr.2,hq.1,hq.2,hb]

/-- Landau time test estimate over the full soft range, including Coulomb
and Maxwell. The numerical constant is independent of the potential. -/
theorem time_test (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => tested ψ (f r)) (collision ψ γ (f t)) t ∧
      |collision ψ γ (f t)| ≤ 578*B * (Real.sqrt (dissipation γ (f t)) + 1) := by
  have hg := rapid_strips hc (fun n _ => (hs n).1) ht
  exact ⟨weak_derivative h hc hs.lift hγ.1 ht, collision_bound h hg
    (hn t ⟨ht.1.le,ht.2.le⟩) hγ (dissipation_integrable hc hs.lift hγ ⟨ht.1,ht.2.le⟩)⟩

/-- The genuine dissipation is continuous on compact positive-time strips. -/
theorem continuous_dissipation (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f) :
    ContinuousOn (fun t => dissipation γ (f t)) (Ioc 0 T) := by
  intro t ht
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  obtain ⟨H,hH,hb⟩ := soft_strip hc hs.lift ha (ha'.le.trans ht.2) le_rfl hγ
  refine continuousWithinAt_of_dominated (μ := pairs)
    (F := fun r => pair (f r) (dissKernel γ (f r))) ?_ ?_ hH
    (ae_of_all _ (fun u => continuous_diss_integrand hc hs u t ht))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (dissipation_integrable hc hs.lift hγ hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha')]
      with r hr hr'
    exact ae_of_all _ (hb r ⟨hr'.le,hr.2⟩)

end Fisher.LandauTail
