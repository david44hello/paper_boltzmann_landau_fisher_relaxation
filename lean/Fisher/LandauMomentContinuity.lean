-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentDissipation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

theorem continuous_value {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f) (v : V) :
    ContinuousOn (fun t => f t v) (Ioc 0 T) :=
  hc.continuous.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem continuous_gradient {T : ℝ} {f : Flow} (hs : SchwartzStrips T f) (v : V) :
    ContinuousOn (fun t => gradient (f t) v) (Ioc 0 T) := by
  have h : ContinuousOn (fun t => iteratedFDeriv ℝ 1 (f t) v) (Ioc 0 T) :=
    (hs 1).2.2.1.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have he (t : ℝ) :
      continuousMultilinearCurryFin1 ℝ V ℝ (iteratedFDeriv ℝ 1 (f t) v) = fderiv ℝ (f t) v := by
    ext u
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have h' := (continuousMultilinearCurryFin1 ℝ V ℝ).continuous.comp_continuousOn h
  simp only [Function.comp_def, he] at h'
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn h'

theorem continuous_log_gradient {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hs : SchwartzStrips T f) (v : V) :
    ContinuousOn (fun t => gradient (logD (f t)) v) (Ioc 0 T) := by
  have h := ((continuous_value hc v).inv₀ (fun t ht => (hc.positive t ht v).ne')).smul
    (continuous_gradient hs v)
  exact h.congr fun t ht =>
    log_grad ((hc.smooth t ht).differentiable (by simp) v) (hc.positive t ht v)

theorem continuous_diss_integrand {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hs : SchwartzStrips T f) (u : V × V) :
    ContinuousOn (fun t => pair (f t) (dissKernel γ (f t)) u) (Ioc 0 T) := by
  have hg := (continuous_log_gradient hc hs u.1).sub (continuous_log_gradient hc hs u.2)
  have hp : Continuous (project (u.1-u.2)) := by unfold project tanProj; fun_prop
  have hq : ContinuousOn (fun t => score (f t) u.1 u.2) (Ioc 0 T) :=
    hp.comp_continuousOn hg
  exact (continuousOn_const.mul (hq.norm.pow 2)).mul
    ((continuous_value hc u.1).mul (continuous_value hc u.2))

/-- Continuity of the coefficient in the very soft moment inequality,
up to the upper endpoint of each compact positive-time strip. -/
theorem dissipation_continuousOn {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hs : SchwartzStrips T f) (hγ : γ ∈ Ico (-3:ℝ) (-2)) :
    ContinuousOn (fun t => dissipation γ (f t)) (Ioc 0 T) := by
  intro t ht
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  obtain ⟨H,hH,hb⟩ := diss_strip_bound hc ha (ha'.le.trans ht.2) le_rfl
    (fun n _ => (hs n).1) hγ
  refine continuousWithinAt_of_dominated (μ := pairs)
    (F := fun r => pair (f r) (dissKernel γ (f r))) ?_ ?_ hH
    (ae_of_all _ (fun u => continuous_diss_integrand hc hs u t ht))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hm := (hc.smooth r hr).continuous.measurable
    exact ((diss_measurable (f r) γ).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha')]
      with r hr hr'
    exact ae_of_all _ (hb r ⟨hr'.le,hr.2⟩)

end Fisher.LandauMoment
