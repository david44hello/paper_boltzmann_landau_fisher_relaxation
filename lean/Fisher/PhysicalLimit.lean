-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.SymmetricLimit
public import Fisher.LimitLower
public import Fisher.LateHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {p s δ : ℝ}

theorem heat_at_infty {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    Tendsto (fun t => heatKernel t x) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n => (2*(n:ℝ)+1)*Spectral.legendre n x
  have ha : a 0 = 1 := by simp [a, Spectral.legendre, Polynomial.shiftedLegendre]
  have he (t : ℝ) (n : ℕ) :
      Real.exp (-t*(n*(n+1:ℝ))) * a n =
      (2*(n:ℝ)+1) * Real.exp (-t*((n:ℝ)*(n+1))) * Spectral.legendre n x := by
    unfold a
    ring
  have h := series_at_infty a ha (by
    simpa only [neg_one_mul,neg_mul,he 1] using
      (HeatIdentify.hasSum_sphericalHeat (show (0:ℝ)<1 by norm_num) hx).summable
      |>.congr (fun n => by simp only [a, neg_one_mul, neg_mul]; ring))
  simp_rw [he] at h
  exact h

theorem truncated_pos (hs : 0 < s) (hs1 : s < 1) (hd : 0 < δ)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : 0 < truncated s δ x := by
  have hi : IntegrableOn (fun t => heatKernel t x * omegaWeight s t) (Ioi δ) :=
    HeatIdentify.integrable_cutoff hs hs1 heat_series (omega_bernstein hs hs1) heat_continuous hd hx
  unfold truncated
  apply (integral_pos_iff_support_of_nonneg_ae _ hi).2
  · obtain ⟨T,hT⟩ := eventually_atTop.mp ((heat_at_infty hx).eventually
      (lt_mem_nhds (show (0:ℝ)<1 by norm_num)))
    have hsub : Ioi (max δ T) ⊆ Function.support (fun t => heatKernel t x * omegaWeight s t) := by
      intro t ht
      obtain ⟨htd,htT⟩ := max_lt_iff.mp ht
      exact (mul_pos (hT _ htT.le) (omega_pos hs hs1 (hd.trans htd))).ne'
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr
      (Ioi_subset_Ioi (le_max_left _ _)),Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (heat_series.nonneg t (hd.trans ht) _ hx) (omega_pos hs hs1 (hd.trans ht)).le

theorem ratio_best (hp : 1 < p) (hpr : p ≤ 4/3) (hd : 0 < δ)
    (ht : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f)
    (hj : BoundedSpectrum (truncated (Scatter.s p) δ)) :
    scatteringRatio (Scatter.s p) * lambdaCut (Scatter.s p) δ ≤ best (ratioCut p δ) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have hb := cutoff_angular hs hs1 hd
  have h := cutoff_certificate hs hs1 hd hb (cutoff_second_mode hs hs1 hd)
    ((subordination hs hs1).cutoff δ hd) ht hb.pairAdmissible hj
  apply (ratio_certificate hp hpr hd hb h).le_best _ (ratio_nontrivial hp hd)
  rw [show scatteringRatio (Scatter.s p) = Scatter.cLower p / Scatter.cUpper p from
    (Scatter.comparison_ratio hp (show p ≤ 2 by linarith)).symm]
  have h3 := ((cutoff_spec hs hs1 (bernstein_exact hs hs1)).1 δ hd.le).2.2
  exact mul_nonneg (div_nonneg (Scatter.cLower_pos hp).le (Scatter.cUpper_pos hp).le) (by linarith)

/-- The lower limit in Theorem 3.5(b), taken in the extended nonnegative reals. -/
theorem ratio_liminf (hp : 1 < p) (hpr : p ≤ 4/3)
    (ht : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f)
    (hj : ∀ d > 0, BoundedSpectrum (truncated (Scatter.s p) d)) :
    ENNReal.ofReal (25/24*((1-4*Scatter.s p)^2/4)) ≤
      Filter.liminf (fun d => ENNReal.ofReal (best (ratioCut p d))) (𝓝[>] 0) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have h₀ : 3/4 ≤ Scatter.s p :=
    (le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  have h := (cutoff_spec hs hs1 (bernstein_exact hs hs1)).2
  exact (ENNReal.ofReal_le_ofReal (physical_ratio_exact h₀ hs1).1).trans
    (lower_limit_cut (h.const_mul _) fun d hd => ratio_best hp hpr hd ht (hj d hd))

def clipped (p δ : ℝ) : Kernel := fun x => min (symm (collisionKernel p) x) δ⁻¹

theorem clipped_angular (hp : 1 < p) (hd : 0 < δ) : AngularKernel (clipped p δ) := by
  have hb := symm_angular (kernel_angular hp)
  apply angular_dominated hb (hb.1.min measurable_const) _ (C := 1)
  · intro x _
    rw [one_mul]
    exact min_le_left _ _
  · exact fun x hx => le_min (hb.2.1 _ hx) (by positivity)

theorem clipped_best (hp : 4/3 < p) (hd : 0 < δ) (hj : BoundedSpectrum (clipped p δ)) :
    1 ≤ best (clipped p δ) := by
  have h1 : 1 < p := by linarith
  have hb := clipped_angular h1 hd
  refine (general_best hb ?_ hj).1
  have hpos (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < (1-x^2)*clipped p δ x := by
    have hx' : 0 < collisionKernel p x := by
      rw [physical_open h1 hx]
      exact (mul_pos (Scatter.cLower_pos h1) (Scatter.powerKernel_pos hx.2)).trans_le
        (Scatter.cosine_comparison h1 hx).1
    exact mul_pos (by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)])
      (lt_min (div_pos (add_pos_of_pos_of_nonneg hx' (kernel_nonnegative h1 (-x)))
        (by norm_num)) (by positivity))
  have hi := hb.2.2.mono_set Ioo_subset_Icc_self
  rw [B₂, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply div_pos _ (by norm_num)
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · have hs : Ioo (-1:ℝ) 1 ⊆ Function.support (fun x => (1-x^2)*clipped p δ x) :=
      fun x hx => (hpos x hx).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    norm_num
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hpos x hx).le

end Fisher
