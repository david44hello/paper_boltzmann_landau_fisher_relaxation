-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma angular_weight_nonneg {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ 1 - x^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

private lemma angular_weight_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < 1 - x^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

/-- A smooth positive kernel on a closed cosine interval has finite positive
second angular moment. -/
theorem continuous_kernel {b : Kernel} (hm : Measurable b)
    (hc : ContinuousOn b (Icc (-1:ℝ) 1)) (hp : ∀ x ∈ Icc (-1:ℝ) 1, 0 < b x) :
    AngularKernel b ∧ 0 < B₂ b := by
  have hw : Continuous (fun x : ℝ => 1 - x^2) := by
    fun_prop
  have hf : ContinuousOn (fun x : ℝ => (1 - x^2) * b x) (Icc (-1:ℝ) 1) :=
    hw.continuousOn.mul hc
  have hi : IntegrableOn (fun x : ℝ => (1 - x^2) * b x) (Icc (-1:ℝ) 1) := by
    first
    | exact hf.integrableOn_compact isCompact_Icc
    | exact hf.integrableOn_isCompact isCompact_Icc
    | exact hf.integrableOn_Icc
  refine ⟨⟨hm, fun x hx => (hp x hx).le, hi⟩, ?_⟩
  have hn : 0 ≤ᵐ[volume.restrict (Icc (-1:ℝ) 1)]
      (fun x : ℝ => (1 - x^2) * b x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (angular_weight_nonneg hx) (hp x hx).le
  have hsub : Ioo (-1:ℝ) 1 ⊆ Icc (-1:ℝ) 1 :=
    fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hs : Ioo (-1:ℝ) 1 ⊆
      Function.support (fun x : ℝ => (1 - x^2) * b x) := by
    intro x hx
    exact (mul_pos (angular_weight_pos hx) (hp x (hsub hx))).ne'
  unfold B₂
  refine div_pos ?_ (by norm_num)
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

theorem angular_dominated {b c : Kernel} (hb : AngularKernel b) (hc : Measurable c)
    (hn : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ c x) {C : ℝ}
    (hu : ∀ x ∈ Ioo (-1:ℝ) 1, c x ≤ C * b x) :
    AngularKernel c := by
  refine ⟨hc, hn, ?_⟩
  have hw : Continuous (fun x : ℝ => 1 - x^2) := by
    fun_prop
  have heq : Ioo (-1:ℝ) 1 =ᵐ[volume] Icc (-1:ℝ) 1 :=
    Ioo_ae_eq_Icc
  have hmem : ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 1),
      x ∈ Ioo (-1:ℝ) 1 := by
    rw [← Measure.restrict_congr_set heq]
    exact ae_restrict_mem measurableSet_Ioo
  have hi : Integrable (fun x : ℝ => (1 - x^2) * b x)
      (volume.restrict (Icc (-1:ℝ) 1)) := hb.2.2
  unfold IntegrableOn
  refine (hi.const_mul C).mono_nonneg ?_ ?_ ?_
  · exact (hw.measurable.mul hc).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (angular_weight_nonneg hx) (hn x hx)
  · filter_upwards [hmem] with x hx
    change (1 - x^2) * c x ≤ C * ((1 - x^2) * b x)
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hu x hx) (angular_weight_pos hx).le

end Fisher
