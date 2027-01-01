-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxNormalize

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakTime

open Sobolev Sobolev.Gaussian InitApprox

/-- A smooth cutoff of the values of a real function. -/
private def clip (B : ℝ) (hB : 0 ≤ B) : ContDiffBump (0 : ℝ) :=
  ⟨B + 1, B + 2, by positivity, by linarith⟩

private lemma clip_bound {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    |clip B hB y * y| ≤ B + 2 := by
  rcases le_total |y| (B + 2) with hy | hy
  · rw [abs_mul, abs_of_nonneg (clip B hB).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (clip B hB).le_one).trans hy
  · rw [(clip B hB).zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hy), zero_mul, abs_zero]
    positivity

private lemma clip_error {B x : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) (y : ℝ) :
    |x - clip B hB y * y| ≤ (2 * B + 2) * |x - y| := by
  by_cases hy : |y| ≤ B + 1
  · have he : clip B hB y = 1 := (clip B hB).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hy)
    rw [he, one_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have h : 1 ≤ |x - y| := by
    have ht := abs_sub_le y x 0
    rw [sub_zero, sub_zero, abs_sub_comm y] at ht
    linarith
  exact (abs_sub _ _).trans ((add_le_add hx (clip_bound hB y)).trans
    (by nlinarith))

/-- Approximate an essentially bounded measurable test in Gaussian L¹ by
smooth compactly supported tests with an index-independent uniform bound.
The unweighted L¹ approximation is applied to the test times the Maxwellian. -/
theorem gaussian_test_approximation {ψ : Density} (hψ : MemLp ψ ⊤ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Density, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ v, |φ v| ≤ lpNorm ψ ⊤ volume + 2) ∧
      (∫ v, |ψ v - φ v| * gauss v) < ε := by
  let B := lpNorm ψ ⊤ volume
  have hB : 0 ≤ B := lpNorm_nonneg
  let C := 2 * B + 2
  have hc : 0 < C := by unfold C; positivity
  have ih : Integrable (fun v => ψ v * gauss v) :=
    gauss_int.bdd_mul hψ.aestronglyMeasurable (ae_le_lpNorm_exponent_top hψ)
  have ht : 0 < ε / 2 / C := by positivity
  obtain ⟨g, hk, hd, herr⟩ := (memLp_one_iff_integrable.mpr ih).exist_eLpNorm_sub_le
    (by norm_num) le_rfl ht
  let r : Density := fun v => g v / gauss v
  have hr : ContDiff ℝ ∞ r := hd.div smooth_gauss (fun v => (gauss_pos v).ne')
  let φ : Density := fun v => clip B hB (r v) * r v
  have hs : ContDiff ℝ ∞ φ := ((clip B hB).contDiff.comp hr).mul hr
  have hφ : HasCompactSupport φ := by
    apply hk.mono
    intro v hv he
    apply hv
    simp [φ, r, he]
  refine ⟨φ, hs, hφ, fun v => clip_bound hB (r v), ?_⟩
  let e : Density := (fun v => ψ v * gauss v) - g
  have ie : Integrable e := ih.sub (hd.continuous.integrable_of_hasCompactSupport hk)
  have he : (∫ v, ‖e v‖) ≤ ε / 2 / C := by
    rw [← lpNorm_one_eq_integral_norm ie.aestronglyMeasurable, ← toReal_eLpNorm]
    exact ENNReal.toReal_le_of_le_ofReal ht.le herr
  have bound : ∀ᵐ v, |ψ v - φ v| * gauss v ≤ C * ‖e v‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top hψ] with v hv
    have hm := gauss_pos v
    have h := mul_le_mul_of_nonneg_right (clip_error hB hv (r v)) hm.le
    have heq : |ψ v - r v| * gauss v = ‖e v‖ := by
      rw [Real.norm_eq_abs]
      change _ = |ψ v * gauss v - g v|
      conv_lhs => rhs; rw [← abs_of_pos hm]
      rw [← abs_mul, sub_mul, show r v * gauss v = g v from div_mul_cancel₀ _ hm.ne']
    rw [mul_assoc, heq] at h
    exact h
  have i : Integrable (fun v => |ψ v - φ v| * gauss v) := by
    have j := ih.sub ((hs.continuous.mul continuous_gauss).integrable_of_hasCompactSupport
      hφ.mul_right)
    refine j.norm.congr (.of_forall fun v => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, Real.norm_eq_abs, ← sub_mul,
      abs_mul, abs_of_pos (gauss_pos v)]
  refine (integral_mono_ae i (ie.norm.const_mul C) bound).trans_lt ?_
  rw [integral_const_mul, mul_comm]
  exact ((le_div_iff₀ hc).mp he).trans_lt (half_lt_self hε)

end Fisher.WeakTime
