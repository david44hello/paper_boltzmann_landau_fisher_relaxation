-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Bornology
open scoped Real Topology Interval
open Complex (I)

namespace Fisher.Spectral

/- Close an interval by the other three sides of the rectangle of height R.
   Only the imaginary part on the real axis will need to be integrable. -/

private theorem rectangle_identity {F : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im})
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z) {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ in -R..R, F x) =
      (∫ x : ℝ in -R..R, F (x + R * I)) -
        I * (∫ y : ℝ in 0..R, F (R + y * I)) +
        I * (∫ y : ℝ in 0..R, F (-(R : ℂ) + y * I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    (-(R : ℂ)) ((R : ℂ) + R * I)
  have hb : ContinuousOn F
      ([[(-(R : ℂ)).re, ((R : ℂ) + R * I).re]] ×ℂ
       [[(-(R : ℂ)).im, ((R : ℂ) + R * I).im]]) := by
    apply hc.mono
    intro z hz
    have hy := (Complex.mem_reProdIm.mp hz).2
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im,
      Complex.mul_I_im, Complex.ofReal_re, zero_add, uIcc_of_le hR.le] at hy
    exact hy.1
  specialize h hb (fun z hz => (hd z (by
    have hy := (Complex.mem_reProdIm.mp hz).2
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im,
      Complex.mul_I_im, Complex.ofReal_re, zero_add, min_eq_left hR.le] at hy
    exact hy.1)).differentiableWithinAt)
  simp [smul_eq_mul] at h
  linear_combination h

/-- When z F(z) tends to zero, the three edges above the real line have
    vanishing total contribution. -/
theorem tendsto_upper_rectangle {F : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im})
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hdec : Tendsto (fun z => z * F z) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, F x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, _, hA⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (Metric.tendsto_nhds.mp hdec (ε/5) (by positivity))
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with R hRA hR
  have hb (z : ℂ) (hz : R ≤ ‖z‖) : ‖F z‖ ≤ ε / 5 / R := by
    have hv : dist (z * F z) 0 < ε / 5 := hA (hRA.trans hz)
    rw [dist_zero_right, norm_mul, mul_comm] at hv
    exact (le_div_iff₀ hR).mpr ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans hv.le)
  have ht : ‖∫ x : ℝ in -R..R, F (x + R * I)‖ ≤ 2 * (ε / 5) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 5 / R)
      fun x _ => hb _ ?_).trans_eq ?_
    · simpa using Complex.im_le_norm ((x : ℂ) + R * I)
    · rw [abs_of_pos (by linarith : 0 < R - -R)]
      field_simp
      ring
  have hv (a : ℝ) (ha : |a| = R) :
      ‖I * (∫ y : ℝ in 0..R, F (a + y * I))‖ ≤ ε / 5 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 5 / R)
      fun y _ => hb _ ?_).trans_eq ?_
    · simpa [ha] using Complex.abs_re_le_norm ((a : ℂ) + y * I)
    · rw [sub_zero, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  have hleft := hv (-R) (by simp [abs_of_pos hR])
  rw [Complex.ofReal_neg] at hleft
  rw [dist_zero_right, rectangle_identity hc hd hR]
  refine (norm_add_le _ _).trans_lt ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ht (hv R (abs_of_pos hR))))
    hleft).trans_lt ?_
  linarith

/-- The imaginary part on the real boundary integrates to zero. We parametrize
    it by minus the real coordinate so a cut on the left corresponds to positive r. -/
theorem integral_im_upper_eq_zero {F : ℂ → ℂ}
    (hc : ContinuousOn F {z | 0 ≤ z.im})
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hdec : Tendsto (fun z => z * F z) (cobounded ℂ) (𝓝 0))
    (hi : Integrable (fun r : ℝ => (F (-(r : ℂ))).im)) :
    (∫ r : ℝ, (F (-(r : ℂ))).im) = 0 := by
  have hf : Continuous (fun r : ℝ => F (r : ℂ)) :=
    hc.comp_continuous Complex.continuous_ofReal (by intro x; simp)
  have h := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_upper_rectangle hc hd hdec)
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    tendsto_id) (h.congr' ?_)
  refine Eventually.of_forall fun R => ?_
  change (∫ x : ℝ in -R..R, F x).im = ∫ x : ℝ in -R..R, (F (-(x : ℂ))).im
  have hrev := intervalIntegral.integral_comp_neg (a := -R) (b := R)
    (fun x : ℝ => (F x).im)
  rw [neg_neg] at hrev
  simp only [Complex.ofReal_neg] at hrev
  rw [hrev]
  exact (Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (-R) R)).symm

end Fisher.Spectral
