-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailRadial
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- Radial multiplier for the part integrated by parts. Its transition
lies strictly away from the diagonal. -/
def splitWeight (γ t : ℝ) := Real.smoothTransition (2*t-1) * t^(γ/2)

theorem split_smooth (γ : ℝ) : Differentiable ℝ (splitWeight γ) := by
  intro t
  by_cases ht : t = 0
  · subst t
    have he : splitWeight γ =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with x hx
      exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (show 2*x-1 ≤ 0 by linarith)) _
    exact (differentiableAt_const _).congr_of_eventuallyEq he
  have h : Differentiable ℝ (fun x : ℝ => 2*x-1) := by fun_prop
  exact ((step_diff.comp h) t).mul (differentiableAt_id.rpow_const (Or.inl ht))

theorem split_multiplier {γ : ℝ} (hγ : γ ∈ Icc (-3:ℝ) 0) :
    Multiplier (splitWeight γ) 4 := by
  refine ⟨split_smooth _, fun t ht => ?_⟩
  have hs := Real.smoothTransition.nonneg (2*t-1)
  unfold splitWeight
  rw [abs_of_nonneg (by positivity)]
  rcases le_or_gt (2*t-1) 0 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]; norm_num
  have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ t by linarith) (show γ/2 ≤ 0 by linarith [hγ.2])
  have he := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (show (-2:ℝ) ≤ γ/2 by linarith [hγ.1])
  refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
    (hh.trans (he.trans ?_))
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_two]
  norm_num

theorem split_term (ψ g : Density) (γ : ℝ) (v w : V) :
    weightedTerm ψ (splitWeight γ) g (v,w) =
      Real.smoothTransition (2*‖v-w‖^2 - 1) * weakTerm ψ γ g (v,w) := by
  rw [weighted_eq]
  by_cases he : v = w
  · subst w; simp [weakTerm]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  simp only [weakTerm, flux, real_inner_smul_right, splitWeight, ← norm_pow_half]
  rw [Real.rpow_add hp, Real.rpow_two]
  ring

/-- Scaled Cauchy inequality for the near contribution. -/
theorem scaled_inner {B r K Z : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r) (hk : 0 < K)
    (hz : 0 ≤ Z) (hzr : Z * r^2 ≤ 1) {a b : V} (ha : ‖a‖ ≤ B * r) :
    K * (1/2 * Z * |⟪a,b⟫|) ≤ B * (1/2 * Z * ‖b‖^2 + K^2) := by
  have h₁ := (abs_real_inner_le_norm a b).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ : K*r*‖b‖ ≤ ‖b‖^2 + K^2*r^2 := by
    nlinarith only [sq_nonneg (‖b‖-K*r), mul_nonneg (mul_nonneg hk.le hr) (norm_nonneg b)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hk.le hz)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb hz)
  have h₅ := mul_le_mul_of_nonneg_left hzr (mul_nonneg hb (sq_nonneg K))
  linarith only [h₃,h₄,h₅,mul_nonneg hb (sq_nonneg K)]

variable {ψ g : Density} {γ B K : ℝ}

theorem weak_score (hg : Rapid g) (ψ : Density) (γ : ℝ) (v w : V) :
    |weakTerm ψ γ g (v,w)| =
      1/2 * ‖v-w‖^(γ+2) * |⟪gradient ψ v - gradient ψ w,score g v w⟫| * (g v * g w) := by
  simp only [weakTerm, flux_score hg, real_inner_smul_right, abs_mul, abs_neg,
    abs_of_pos (hg.positive v), abs_of_pos (hg.positive w),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v-w)) (γ+2)),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem remainder_bound (h : Test ψ B) (hg : Rapid g) (hγ : -3 ≤ γ)
    (hk : 0 < K) (v w : V) :
    K * |weakTerm ψ γ g (v,w) - weightedTerm ψ (splitWeight γ) g (v,w)| ≤
      B * (pair g (dissKernel γ g) (v,w) + K^2 * (g v * g w)) := by
  have hb := h.nonneg
  have hv := hg.positive v
  have hw := hg.positive w
  rw [split_term]
  rcases lt_or_ge ‖v-w‖ 1 with hr|hr
  · have hs : |1 - Real.smoothTransition (2*‖v-w‖^2 - 1)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
    have he (c u : ℝ) : u - c*u = (1-c)*u := by ring
    rw [he, abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hs) hk.le).trans ?_
    rw [weak_score hg]
    have hi := scaled_inner hb (norm_nonneg (v-w)) hk
      (Real.rpow_nonneg (norm_nonneg _) _) (near_kernel hγ (norm_nonneg _) hr)
      (b := score g v w) (h.grad_sub v w)
    simp only [pair, dissKernel]
    linarith only [mul_le_mul_of_nonneg_right hi (mul_pos hv hw).le]
  · rw [Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ 2*‖v-w‖^2 - 1),
      one_mul, sub_self, abs_zero, mul_zero]
    simp only [pair, dissKernel]
    positivity

end Fisher.LandauTail
