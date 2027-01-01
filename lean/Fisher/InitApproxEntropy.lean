-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

/-- Entropy bound on ratios. Where the approximant exceeds twice the
original ratio the excess alone controls its entropy quadratically. -/
lemma mul_log_bound {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x + (d + 2)) :
    |y * Real.log y| ≤ 2 * |x * Real.log x| + 4 * x + (40 + 8 * d ^ 2) := by
  apply abs_le.mpr
  constructor
  · linarith [Real.self_sub_one_le_mul_log hy, abs_nonneg (x * Real.log x), sq_nonneg d]
  by_cases h1 : y ≤ 1
  · exact (Real.mul_log_nonpos hy h1).trans (by positivity)
  have hy' : 0 < y := by linarith
  rcases le_or_gt y (2 * x) with h2 | h2
  · have hx' : 0 < x := by linarith
    have hlog := Real.log_le_log hy' h2
    rw [Real.log_mul (by norm_num) hx'.ne'] at hlog
    have hl : Real.log y ≤ 2 + Real.log x := by
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * x) * Real.log y := mul_le_mul_of_nonneg_right h2
        (Real.log_nonneg (by linarith))
      _ ≤ (2 * x) * (2 + Real.log x) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by linarith [le_abs_self (x * Real.log x), sq_nonneg d]
  · have hd : y ≤ 2 * (d + 2) := by linarith
    have hsq := (sq_le_sq₀ hy (hy.trans hd)).mpr hd
    nlinarith [sq_nonneg (d - 2), mul_le_mul_of_nonneg_left (Real.log_le_self hy) hy,
      abs_nonneg (x * Real.log x)]

lemma relative_bound {x y d m : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ x + (d + 2) * m) :
    |y * Real.log (y / m)| ≤
      2 * |x * Real.log (x / m)| + 4 * x + (40 + 8 * d ^ 2) * m := by
  have h' : y / m ≤ x / m + (d + 2) := by
    rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ x hm.ne']
    exact h
  have hi := mul_le_mul_of_nonneg_right
    (mul_log_bound (div_nonneg hx hm.le) (div_nonneg hy hm.le) h') hm.le
  have he (z : ℝ) : |z / m * Real.log (z / m)| * m = |z * Real.log (z / m)| := by
    calc
      _ = |z / m * Real.log (z / m) * m| := by rw [abs_mul _ m, abs_of_pos hm]
      _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hm.ne']
  rwa [he, add_mul, add_mul, mul_assoc 2, he, mul_assoc 4, div_mul_cancel₀ _ hm.ne'] at hi

lemma continuous_entropy_at (v : V) :
    Continuous (fun t : ℝ => t * Real.log (t / gauss v)) := by
  have h := Real.Continuous.mul_log
    ((continuous_id' : Continuous (fun x : ℝ => x)).div_const (gauss v))
  convert! h.const_mul (gauss v) using 1
  ext t
  rw [← mul_assoc, mul_div_cancel₀ _ (gauss_pos v).ne']

lemma continuous_entropyDensity {g : Density} (hg : Continuous g) :
    Continuous (entropyDensity g) := by
  have h := Real.Continuous.mul_log (hg.div continuous_gauss (fun v => (gauss_pos v).ne'))
  convert! continuous_gauss.mul h using 1
  ext v
  simp only [entropyDensity, Pi.mul_apply, Pi.div_apply]
  rw [← mul_assoc, mul_div_cancel₀ _ (gauss_pos v).ne']

/-- Recovery holds even for the signed entropy densities in strong L¹. -/
theorem Controlled.entropy_recovery {f d : Density} {g : ℕ → Density}
    (h : Controlled f g d) (hi : Integrable (entropyDensity f)) :
    Recovery (entropyDensity f) (fun n => entropyDensity (g n)) := by
  obtain ⟨C, hC⟩ := (polynomial_weight 0).bounded
  simp only [Real.rpow_zero, one_mul] at hC
  have he := h.error.integrable_sq.mul_bdd continuous_gauss.aestronglyMeasurable
    (.of_forall hC)
  have hb : Integrable (fun v => 2 * |entropyDensity f v| + 4 * f v +
      (40 + 8 * d v ^ 2) * gauss v) := by
    refine (((hi.abs.const_mul 2).add ((int_of_normalized h.normalized).const_mul 4)).add
      ((gauss_int.const_mul 40).add (he.const_mul 8))).congr (.of_forall fun v => ?_)
    simp only [Pi.add_apply]
    ring
  refine recovery_of_bound hi
    (fun n => (continuous_entropyDensity (h.continuous n)).aestronglyMeasurable) hb ?_ ?_
  · intro n
    filter_upwards [h.normalized.nonneg, h.bound] with v hv hb'
    rw [Real.norm_eq_abs]
    exact relative_bound (gauss_pos v) hv (h.nonneg n v) (hb' n)
  · filter_upwards [h.limit] with v hv using ((continuous_entropy_at v).tendsto _).comp hv

end Fisher.InitApprox
