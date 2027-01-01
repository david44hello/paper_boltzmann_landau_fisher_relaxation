-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.AngularResults
public import Fisher.AdmissibleHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Scatter

variable {p : ℝ}

theorem physical_open (hp : 1 < p) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    collisionKernel p c = angularKernel p c := by
  rw [collisionKernel, indicator_of_mem (Ioo_subset_Ico_self hc), physicalKernel_eq hp.le hc]

theorem kernel_measurable (hp : 1 < p) : Measurable (collisionKernel p) := by
  classical
  have he : collisionKernel p = piecewise (Ico (-1:ℝ) 1) (physicalKernel p) (fun _ => (0:ℝ)) := by
    funext x
    by_cases hx : x ∈ Ico (-1:ℝ) 1 <;> simp [collisionKernel, hx]
  rw [he]
  exact (continuousOn_physicalKernel hp.le).measurable_piecewise
    continuous_const.continuousOn measurableSet_Ico

theorem kernel_nonnegative (hp : 1 < p) (x : ℝ) : 0 ≤ collisionKernel p x := by
  by_cases h : x ∈ Ico (-1:ℝ) 1
  · rw [collisionKernel, indicator_of_mem h]
    exact (mul_pos (cLower_pos hp) (powerKernel_pos h.2)).le.trans
      (physical_comparison hp h).1
  · rw [collisionKernel, indicator_of_notMem h]

theorem kernel_angular (hp : 1 < p) : AngularKernel (collisionKernel p) := by
  have hs := Scatter.s_pos hp.le
  refine angular_dominated (sine_kernel hs (s_lt_one_of_one_lt hp))
    (kernel_measurable hp) (fun x _ => kernel_nonnegative hp x) (C := cUpper p) ?_
  intro x hx
  rw [physical_open hp hx]
  exact (cosine_comparison hp hx).2

theorem kernel_second_positive (hp : 1 < p) : 0 < B₂ (collisionKernel p) := by
  have hb := kernel_angular hp
  have hpos (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      0 < (1-x^2)*collisionKernel p x := by
    rw [physical_open hp hx]
    exact mul_pos (by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)])
      (lt_of_lt_of_le (mul_pos (cLower_pos hp) (powerKernel_pos hx.2)) (cosine_comparison hp hx).1)
  have hi : IntegrableOn (fun x => (1-x^2)*collisionKernel p x) (Ioo (-1:ℝ) 1) :=
    hb.2.2.mono_set Ioo_subset_Icc_self
  rw [B₂, integral_Icc_eq_integral_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply div_pos _ (by norm_num)
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · have hs : Ioo (-1:ℝ) 1 ⊆ Function.support (fun x => (1-x^2)*collisionKernel p x) :=
      fun x hx => (hpos x hx).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    norm_num
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hpos x hx).le

theorem physical_lower (hp : 1 < p) :
    ScaledBelow (cLower p) (symm (sinePower (Scatter.s p))) (symm (collisionKernel p)) := by
  filter_upwards [off_poles] with z hz
  have hneg : -cosine z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [symm, symm, physical_open hp hz, physical_open hp hneg]
  exact Scatter.even_comparison hp hz |>.1

theorem physical_very_soft_best (hp : 1 < p) (hpr : p ≤ 4/3)
    (hs : SineInputs (Scatter.s p)) :
    scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ≤ best (collisionKernel p) ∧
    25/24 * ((1-4*Scatter.s p)^2/4) ≤ scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ∧
    (1-4*Scatter.s p)^2/4 < 25/24 * ((1-4*Scatter.s p)^2/4) := by
  have hb := kernel_angular hp
  have hs1 := s_lt_one_of_one_lt hp
  have hs0 : 3/4 ≤ Scatter.s p :=
    (le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  obtain ⟨cert,hL,-⟩ := hs.spectral (Scatter.s_pos hp.le) hs1
  have hl : ScaledBelow (cLower p) (sinePower (Scatter.s p)) (collisionKernel p) := by
    filter_upwards [off_poles] with z hz
    rw [physical_open hp hz]
    exact (cosine_comparison hp hz).1
  have hu : ∀ᵐ z ∂pairMeasure, collisionKernel p (cosine z) ≤
      cUpper p * sinePower (Scatter.s p) (cosine z) := by
    filter_upwards [off_poles] with z hz
    rw [physical_open hp hz]
    exact (cosine_comparison hp hz).2
  obtain ⟨hc,hr,ht⟩ := physical_soft hs0 hs1 (cLower_pos hp) (cUpper_pos hp)
    (comparison_ratio hp (by linarith)) hL hb.pairAdmissible cert hl hu
  exact ⟨hc.le_best ((show 0 ≤ 25/24 * ((1-4*Scatter.s p)^2/4) by positivity).trans hr)
    (hb.nontrivialJump (kernel_second_positive hp)),hr,ht⟩

theorem physical_other_best (hp : 4/3 < p) (hj : BoundedSpectrum (collisionKernel p)) :
    1 ≤ best (collisionKernel p) ∧ (1-4*Scatter.s p)^2 / 4 < 1 := by
  have hp1 : 1 < p := by linarith
  have hs : Scatter.s p < 3/4 := (div_lt_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  exact ⟨(general_best (kernel_angular hp1) (kernel_second_positive hp1) hj).1,
    physical_margin_easy (Scatter.s_pos hp1.le) hs⟩

end Fisher
