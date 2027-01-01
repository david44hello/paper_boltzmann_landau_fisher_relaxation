-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailContinuity
public import Fisher.LandauTailRadial
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

variable {T : ℝ} {f : Flow}

theorem tail_in_time (hc : Classical .landau 0 T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (R : ℝ) : IntegrableOn (fun r => tail R (f r)) (Icc 0 T) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine (integrableOn_const (C := (3:ℝ)) measure_Ioc_lt_top.ne).mono'
    ((continuous_tail hc hn R).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hb := tail_bounds (hn t ⟨ht.1.le,ht.2⟩) R
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

theorem primitive_derivative {Y : ℝ → ℝ} (h : ContinuousOn Y (Ioc 0 T))
    (hi : IntegrableOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ u in (0:ℝ)..r, Y u) (Y t) t := by
  have hc : ContinuousOn Y (Ioo 0 T) := h.mono Ioo_subset_Ioc_self
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le ht.1.le]
  exact hi.mono_set (Icc_subset_Icc_right ht.2.le)

theorem cutoff_derivative {R : ℝ} (hR : 0 < R)
    (hc : Classical .landau 0 T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (hs : SchwartzStrips T f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => tested (cutoffTest R) (f r)) (collision (cutoffTest R) 0 (f t)) t ∧
      |collision (cutoffTest R) 0 (f t)| ≤ 48 * profileBound * tail R (f t) := by
  have hg := rapid_strips hc (fun n _ => (hs n).1) ht
  have h := cutoff_test hR bounded_profile
  exact ⟨weak_derivative h hc hs.lift (by norm_num) ht,
    maxwell_bound h hg (hn t ⟨ht.1.le,ht.2.le⟩) (cutoff_localized hR)⟩

/-- Maxwell Landau energy recursion for a single solution, valid at every
positive radius. The constant uses only the fixed cutoff profile. -/
theorem fixed_recursion {R : ℝ} (hR : 0 < R)
    (hc : Classical .landau 0 T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (hs : SchwartzStrips T f) (h₀ : EnergyTrace T f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    tail (2*R) (f t) ≤ tail R (f 0) + (48*profileBound) * ∫ u in Ioc 0 t, tail R (f u) := by
  have hT := ht.1.trans ht.2
  let Y := fun r => tail R (f r)
  let A := fun r => tested (cutoffTest R) (f r)
  let J := fun r => ∫ u in (0:ℝ)..r, Y u
  let G := fun r => A r - 48*profileBound * J r
  have hi : IntegrableOn Y (Icc 0 T) := tail_in_time hc hn R
  have hJ : ContinuousOn J (Icc 0 T) := by
    have h' : IntegrableOn Y (uIcc 0 T) := by rwa [uIcc_of_le hT]
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h'
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) : ∃ d, HasDerivAt G d r ∧ d ≤ 0 := by
    obtain ⟨ha,hb⟩ := cutoff_derivative hR hc hn hs hr
    have hj := primitive_derivative (continuous_tail hc hn R) hi hr
    exact ⟨_, ha.sub (hj.const_mul (48*profileBound)), sub_nonpos.mpr ((le_abs_self _).trans hb)⟩
  have hm : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (f := G) (convex_Icc _ _)
      ((continuous_cutoff hc hn h₀ hR).sub (continuousOn_const.mul hJ))
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d,hd',_⟩ := hd r hr
      exact hd'.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d,hd',hneg⟩ := hd r hr
      rwa [hd'.deriv]
  have hstep := hm (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  simp only [G, J, A, Y, intervalIntegral.integral_same, mul_zero, sub_zero,
    intervalIntegral.integral_of_le ht.1] at hstep
  linarith only [hstep, (tested_sandwich hR (hn t ht)).1,
    (tested_sandwich hR (hn 0 ⟨le_rfl,hT⟩)).2]

end Fisher.LandauTail
