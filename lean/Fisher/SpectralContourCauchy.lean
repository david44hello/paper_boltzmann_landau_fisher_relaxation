-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SpectralContourRectangle

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Bornology
open scoped Real Topology Interval
open Complex (I)

namespace Fisher.Spectral

/- The divided differences remove the two boundary poles. Adding a term with
   its pole at -i cancels the remaining term of order 1/z at infinity. Its
   imaginary part on the real line is a multiple of the Cauchy density. -/

private def regularized (f : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  dslope f (a : ℂ) z - dslope f 0 z + f a / (z + I)

private lemma add_I_ne {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

private lemma dslope_continuous_upper {f : ℂ → ℂ} {a : ℂ}
    (hc : ContinuousOn f {z | 0 ≤ z.im}) (ha : DifferentiableAt ℂ f a) :
    ContinuousOn (dslope f a) {z | 0 ≤ z.im} := by
  intro z hz
  rcases eq_or_ne z a with rfl | h
  · exact (continuousAt_dslope_same.mpr ha).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne h).mpr (hc z hz)

private lemma regularized_continuous {f : ℂ → ℂ} {a : ℝ}
    (hc : ContinuousOn f {z | 0 ≤ z.im}) (hd₀ : DifferentiableAt ℂ f 0)
    (hda : DifferentiableAt ℂ f a) :
    ContinuousOn (regularized f a) {z | 0 ≤ z.im} := by
  exact ((dslope_continuous_upper hc hda).sub (dslope_continuous_upper hc hd₀)).add
    (continuousOn_const.div (continuousOn_id.add continuousOn_const) (fun _ hz => add_I_ne hz))

private lemma regularized_diff {f : ℂ → ℂ} (a : ℝ)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (regularized f a) z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have ha : z ≠ (a : ℂ) := fun h => by simp [h] at hz
  exact (((differentiableAt_dslope_of_ne ha).mpr (hd z hz)).sub
    ((differentiableAt_dslope_of_ne hn).mpr (hd z hz))).add
      (differentiableAt_const (f a) |>.div (differentiableAt_id.add_const I) (add_I_ne hz.le))

private lemma dslope_tendsto_zero {f : ℂ → ℂ} (a : ℂ)
    (hdec : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 0)) :
    Tendsto (dslope f a) (cobounded ℂ) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have h := (hdec.sub (hi.const_mul (f a))).div ((hi.const_mul a).const_sub 1) (by simp)
  simp only [mul_zero, sub_zero, zero_div] at h
  refine h.congr' ?_
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  filter_upwards [eventually_ne_of_tendsto_norm_atTop (f := id) hn 0,
    eventually_ne_of_tendsto_norm_atTop (f := id) hn a] with z hz hza
  change z ≠ 0 at hz
  change z ≠ a at hza
  simp only [Pi.div_apply]
  rw [dslope_of_ne _ hza, slope_def_field,
    show 1 - a * z⁻¹ = (z - a)/z by field_simp]
  field_simp

private lemma regularized_decay {f : ℂ → ℂ} (a : ℝ) (h₀ : f 0 = 0)
    (hdec : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z => z * regularized f a z) (cobounded ℂ) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => (z + I)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded I)
  have h := ((dslope_tendsto_zero (a : ℂ) hdec).const_mul (a : ℂ)).sub
    ((hi.const_mul (f a)).const_mul I)
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_of_tendsto_norm_atTop (f := id)
    tendsto_norm_cobounded_atTop (-I)] with z hz
  have ha := sub_smul_dslope f (a : ℂ) z
  have hb := sub_smul_dslope f 0 z
  have hI : (z + I) * (f a * (z + I)⁻¹) = f a := by
    have hn : z + I ≠ 0 := by simpa using sub_ne_zero.mpr hz
    rw [mul_comm (f a), mul_inv_cancel_left₀ hn]
  rw [smul_eq_mul] at ha
  rw [smul_eq_mul, h₀, sub_zero, sub_zero] at hb
  rw [regularized, div_eq_mul_inv]
  linear_combination -ha + hb - hI

private lemma regularized_im {f : ℂ → ℂ} {a p : ℝ}
    (h₀ : f 0 = 0) (ha : f a = ↑p) {r : ℝ} (hr : r ≠ 0) (hra : r ≠ -a) :
    (regularized f a (-(r : ℂ))).im =
      a / (r * (a + r)) * (f (-(r : ℂ))).im - p * (1 + r^2)⁻¹ := by
  have hz : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr)
  have hz' : -(r : ℂ) ≠ (a : ℂ) := by
    rw [← Complex.ofReal_neg, Ne, Complex.ofReal_inj]
    exact fun h => hra (neg_eq_iff_eq_neg.mp h)
  have hp : ((p : ℂ) / (-(r : ℂ) + I)).im = -(p * (1 + r^2)⁻¹) := by
    rw [Complex.div_im]
    simp [Complex.normSq_apply, sq, add_comm, div_eq_mul_inv]
  rw [regularized, dslope_of_ne _ hz', dslope_of_ne _ hz, slope_def_field, slope_def_field,
    ha, h₀, sub_zero, sub_zero, Complex.add_im, hp, Complex.sub_im,
    show -(r : ℂ) - a = ↑(-r-a : ℝ) by push_cast; rfl, Complex.div_ofReal_im,
    Complex.sub_im, Complex.ofReal_im, sub_zero, ← Complex.ofReal_neg, Complex.div_ofReal_im]
  have hne : a + r ≠ 0 := by exact fun h => hra (by linarith)
  rw [show -r - a = -(a+r) by ring]
  field_simp
  ring

/-- A sublinear function holomorphic in the upper half-plane is recovered
    at a real point from its imaginary boundary values, provided it vanishes
    at zero and is real and differentiable at the two interpolation points. -/
theorem stieltjes_of_sublinear {f : ℂ → ℂ} {a p : ℝ} {d : ℝ → ℝ}
    (hc : ContinuousOn f {z | 0 ≤ z.im})
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hd₀ : DifferentiableAt ℂ f 0) (hda : DifferentiableAt ℂ f a)
    (h₀ : f 0 = 0) (ha : f a = ↑p)
    (hdec : Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 0))
    (hbd : ∀ r : ℝ, (f (-(r : ℂ))).im = π * d r)
    (hi : Integrable (fun r : ℝ => a / (r * (a + r)) * d r)) :
    p = ∫ r : ℝ, a / (r * (a + r)) * d r := by
  let g (r : ℝ) := a / (r * (a + r)) * d r
  have he : (fun r : ℝ => (regularized f a (-(r : ℂ))).im) =ᵐ[volume]
      (fun r => π * g r - p * (1 + r^2)⁻¹) := by
    filter_upwards [volume.ae_ne 0, volume.ae_ne (-a)] with r hr hra
    rw [regularized_im h₀ ha hr hra, hbd]
    unfold g
    ring
  have h := integral_im_upper_eq_zero (regularized_continuous hc hd₀ hda)
    (regularized_diff a hd) (regularized_decay a h₀ hdec)
    (((hi.const_mul π).sub (integrable_inv_one_add_sq.const_mul p)).congr he.symm)
  rw [integral_congr_ae he, integral_sub (hi.const_mul π) (integrable_inv_one_add_sq.const_mul p),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at h
  exact mul_left_cancel₀ Real.pi_ne_zero ((mul_comm π p).trans (sub_eq_zero.mp h).symm)

end Fisher.Spectral
