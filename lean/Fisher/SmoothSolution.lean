-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RawMoment
public import Fisher.LandauMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open LandauMoment
variable {T γ H B C t q : ℝ} {f : Flow} {Q : Collision} {D : ℝ → ℝ}

theorem EntropyLaw.upper (h : EntropyLaw f T H D) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    entropy (f t) ≤ H := by
  have hi : 0 ≤ ∫ u in Ioc 0 t, D u :=
    setIntegral_nonneg measurableSet_Ioc (fun u hu => h.nonneg u ⟨hu.1,hu.2.trans ht.2⟩)
  exact (le_add_of_nonneg_right hi).trans ((h.bound t ht).trans h.initial)

theorem relative_entropy_nonneg {g : Density} (h : Normalized g)
    (hi : Integrable (fun v => g v * Real.log (g v / gauss v))) : 0 ≤ entropy g := by
  have hm := Covariance.density_integrable h
  have hga : Integrable gauss := .of_integral_ne_zero (by rw [Sobolev.gauss_mass]; norm_num)
  have hz : (∫ v, g v - gauss v) = 0 := by
    rw [integral_sub hm hga,h.mass,Sobolev.gauss_mass,sub_self]
  apply hz.ge.trans
  apply integral_mono_ae (hm.sub hga) hi
  filter_upwards [h.nonneg] with v hv
  change g v - gauss v ≤ g v * Real.log (g v / gauss v)
  have hg := Sobolev.gauss_pos v
  rcases hv.eq_or_lt with h0 | hp
  · rw [← h0,zero_mul]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hg hp)
  rw [Real.log_div hg.ne' hp.ne'] at hlog
  rw [Real.log_div hp.ne' hg.ne']
  have h' := mul_le_mul_of_nonneg_left hlog hp.le
  rw [mul_sub (g v) (gauss v / g v),mul_div_cancel₀ _ hp.ne'] at h'
  linarith

namespace SmoothSolution

theorem strip (h : SmoothSolution Q γ T H f D) : StripData f T H :=
  strip_data h.classical h.decay.lift h.measurable
    (fun _ ht => h.normalized _ ⟨ht.1.le,ht.2⟩) h.entropy.upper

theorem start (h : SmoothSolution Q γ T H f D) (hT : 0 ≤ T) : Normalized (f 0) :=
  h.normalized 0 ⟨le_rfl,hT⟩

theorem ceiling (h : SmoothSolution Q γ T H f D) (hT : 0 ≤ T) : 0 ≤ H :=
  (relative_entropy_nonneg (h.start hT) h.entropy.finite).trans h.entropy.initial

theorem interior (h : SmoothSolution Q γ T H f D) : ∀ t ∈ Ioo 0 T, Normalized (f t) :=
  fun t ht => h.normalized t ⟨ht.1.le,ht.2.le⟩

theorem entropy_budget (h : SmoothSolution Q γ T H f D) (ht : t ∈ Ioc 0 T) :
    (∫ u in Ioc 0 t, D u) ≤ H := by
  have hn := h.strip.normalized _ ht
  have hg := classical_root (h.classical.smooth t ht) (h.classical.positive t ht) (h.strip.root t ht)
  have hi := relative_entropy_nonneg hn (Covariance.entropy_integrable hn hg)
  exact (le_add_of_nonneg_left hi).trans ((h.entropy.bound t ht).trans h.entropy.initial)

theorem weight_continuous (h : SmoothSolution Q γ T H f D)
    (h0 : ContinuousWithinAt (fun r => weightMoment q (f r)) (Icc 0 T) 0) :
    ContinuousOn (fun r => weightMoment q (f r)) (Icc 0 T) := by
  intro r hr
  rcases hr.1.eq_or_lt with hz|hp
  · subst r
    exact h0
  obtain ⟨a,ha,ha'⟩ := exists_between hp
  obtain ⟨g,hg,hb⟩ := strip_bound (h.decay 0).1 ha (ha'.le.trans hr.2) le_rfl (q/2)
  have he (u : ℝ) : weightMoment q (f u) = ∫ v, W (f u) (q/2) v := by
    rw [integral_W, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp_rw [he]
  have hl : ∀ᶠ u in 𝓝[Icc 0 T] r, u ∈ Icc a T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha')]
      with u hu hu' using ⟨hu'.le,hu.2⟩
  refine continuousWithinAt_of_dominated (μ := volume)
    (F := fun u => W (f u) (q/2)) ?_ ?_ hg (ae_of_all _ fun v => ?_)
  · filter_upwards [hl] with u hu
    exact (W_measurable (h.classical.smooth u ⟨ha.trans_le hu.1,hu.2⟩).continuous.measurable
      _).aestronglyMeasurable
  · filter_upwards [hl] with u hu
    exact ae_of_all _ fun v => hb v u hu
  · have hc : ContinuousWithinAt (fun u => f u v) (Icc 0 T) r := by
      have ct : ContinuousOn (fun u => f u v) (Ioc 0 T) :=
        h.classical.continuous.comp (continuous_id.continuousOn.prodMk continuousOn_const)
          (fun _ hu => ⟨hu,mem_univ _⟩)
      exact (ct r ⟨hp,hr.2⟩).mono_of_mem_nhdsWithin
        (hl.mono fun _ hu => ⟨ha.trans_le hu.1,hu.2⟩)
    exact continuousWithinAt_const.mul hc

end SmoothSolution

end Fisher
