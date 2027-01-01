-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Spectral
public import Fisher.SpectralContourCauchy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Bornology
open scoped Real Topology Interval
open Complex (I)

namespace Fisher.Spectral

/-- Continuity up to the upper lip, including the branch point. -/
theorem continuousOn_psiC_upper {s : ℝ} (hs : 0 < s) :
    ContinuousOn (psiC s) {z | 0 ≤ z.im} := by
  let w (z : ℂ) := (z + 1/4).sqrt + 1/2
  have hc : ContinuousOn w {z | 0 ≤ z.im} := by
    let g (z : ℂ) := (↑(Real.sqrt ((‖z‖ + z.re) / 2)) : ℂ) +
      ↑(Real.sqrt ((‖z‖ - z.re) / 2)) * I + 1/2
    have hg : Continuous (fun z : ℂ => g (z + 1/4)) := by unfold g; fun_prop
    refine hg.continuousOn.congr ?_
    intro z hz
    have him : 0 ≤ (z + 1/4).im := by simpa using (show 0 ≤ z.im from hz)
    unfold w g
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_left him, one_mul]
  intro z hz
  have hw : 0 ≤ (w z).re := by
    rw [show w z = (z + 1/4).sqrt + 1/2 from rfl, Complex.add_re, Complex.sqrt,
      Complex.cpow_inv_two_re]
    norm_num
    positivity
  exact (differentiableAt_symbolAt hs hw).continuousAt.tendsto.comp (hc z hz)

/-- Sublinear growth in every direction, including along the cut. -/
theorem psiC_div_tendsto_zero {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    Tendsto (fun z => psiC s z / z) (cobounded ℂ) (𝓝 0) := by
  let C := (16 * (Real.Gamma (1-s) / Real.Gamma (1+s)) + 1) / s
  have hc : 0 ≤ C := by
    have hm := Real.Gamma_pos_of_pos (show 0 < 1-s by linarith)
    have hp := Real.Gamma_pos_of_pos (show 0 < 1+s by linarith)
    unfold C
    positivity
  have h : Tendsto (fun z : ℂ => C * (2:ℝ)^s * ‖z‖^(-(1-s))) (cobounded ℂ) (𝓝 0) := by
    have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp hnorm).const_mul (C * (2:ℝ)^s)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have hn : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have ha : (1 + ‖z‖)^s ≤ (2 * ‖z‖)^s :=
    Real.rpow_le_rpow (by positivity) (by linarith) hs.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le] at ha
  rw [norm_div, neg_sub, Real.rpow_sub_one hn.ne', ← mul_div_assoc, mul_assoc C]
  exact div_le_div_of_nonneg_right ((psiC_bound hs ht z).trans
    (mul_le_mul_of_nonneg_left ha hc)) hn.le

/-- The boundary density includes the real interval to the right of the cut
    by extending it by zero. -/
theorem psiC_neg_im {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (psiC s (-(r : ℂ))).im = π * rho s r := by
  rcases le_or_gt (1/4 : ℝ) r with hr | hr
  · rw [psiC_neg s hr, rho]
    field_simp
  rw [rho_eq_zero hs.le hr.le, mul_zero]
  have hz : -(r : ℂ) + 1/4 ∈ Complex.slitPlane := by
    left
    norm_num
    linarith
  apply Complex.conj_eq_iff_im.mp
  rw [← psiC_conj s hz, map_neg, Complex.conj_ofReal]

/-- Absolute convergence of the Stieltjes integral. Its tail is bounded by
    a constant times r raised to the power s - 2. -/
theorem stieltjes_integrable {s a : ℝ} (hs : 0 < s) (ht : s < 1) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => a / (r * (a + r)) * rho s r) (Ioi (1/4)) := by
  let C := 4 / Real.Gamma (1+s)^2
  have hm : Measurable (fun r : ℝ => a / (r * (a + r)) * rho s r) := by
    have hρ := (continuous_rho hs).measurable
    fun_prop
  have h := (integrableOn_Ioi_rpow_of_lt (show s-2 < -1 by linarith)
    (show (0 : ℝ) < 1/4 by norm_num)).const_mul (a * C)
  refine Integrable.mono' h hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 1/4 < r at hr
  have hr₀ : 0 < r := by linarith
  have hρ := rho_pos hs ht hr
  have hk : a / (r * (a+r)) ≤ a / (r*r) := by
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    gcongr
    linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a / (r * (a+r)) * rho s r)]
  calc
    _ ≤ a / (r*r) * (C * r^s) := mul_le_mul hk (rho_upper hs ht hr) hρ.le (by positivity)
    _ = a * C * r^(s-2) := by
      rw [Real.rpow_sub hr₀, Real.rpow_two]
      ring

/-- Stieltjes representation of the sine-power symbol at every positive argument. -/
theorem psi_stieltjes {s a : ℝ} (hs : 0 < s) (ht : s < 1) (ha : 0 < a) :
    psi s a = ∫ r in Ioi (1/4 : ℝ), (a / (r * (a + r))) * rho s r := by
  have hz : ∀ r : ℝ, r ∉ Ioi (1/4 : ℝ) → a / (r * (a + r)) * rho s r = 0 := by
    intro r hr
    rw [rho_eq_zero hs.le (le_of_not_gt hr), mul_zero]
  have hi := (stieltjes_integrable hs ht ha).integrable_of_forall_notMem_eq_zero hz
  have hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (psiC s) z := by
    intro z him
    apply differentiableAt_psiC hs
    right
    simpa using him.ne'
  have h₀ : psiC s 0 = 0 := by simpa [psi_zero hs ht] using psiC_of_nonneg s le_rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine stieltjes_of_sublinear (continuousOn_psiC_upper hs) hd
    (differentiableAt_psiC hs ?_) (differentiableAt_psiC hs ?_) h₀
    (psiC_of_nonneg s ha.le) (psiC_div_tendsto_zero hs ht) (psiC_neg_im hs) hi
  · left
    norm_num
  · left
    norm_num
    positivity

end Fisher.Spectral
