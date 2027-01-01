-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentIntegral
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

/-- Bernoulli's inequality at exponent k gives a difference bound valid on
both sides of k = 2 without any negative power of the smaller energy. -/
theorem power_diff {k x y : ℝ} (hk : 1 < k) (hy : 0 < y) (hxy : y ≤ x) :
    x^(k-1) - y^(k-1) ≤ k * x^(k-2) * (x-y) := by
  have hx := hy.trans_le hxy
  have ht : 0 < y/x := div_pos hy hx
  have ht' : y/x ≤ 1 := (div_le_one hx).mpr hxy
  have h₁ := one_add_mul_self_le_rpow_one_add (show -1 ≤ y/x - 1 by linarith) hk.le
  rw [show 1 + (y/x - 1) = y/x by ring] at h₁
  have h₂ := h₁.trans (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith : k-1 ≤ k))
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx.le (k-1))
  rw [← Real.mul_rpow ht.le hx.le, div_mul_cancel₀ _ hx.ne'] at h₃
  have hh : y/x * x^(k-1) = x^(k-2) * y := by
    rw [show k-2 = k-1-1 by ring, Real.rpow_sub_one hx.ne' (k-1)]
    ring
  linarith only [h₃, congrArg (fun t : ℝ => k*t) hh, congrArg (fun t : ℝ => k*t)
    (show x^(k-2)*x = x^(k-1) by rw [show k-2 = k-1-1 by ring, pow_step hx])]

theorem s_diff {v w : V} (hxy : s w ≤ s v) :
    s v - s w ≤ 2 * ‖v-w‖ * ‖v‖ := by
  unfold s at *
  have hn : ‖w‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have ht := norm_le_norm_sub_add v w
  nlinarith [mul_le_mul_of_nonneg_right (show ‖v‖ - ‖w‖ ≤ ‖v-w‖ by linarith)
    (show 0 ≤ ‖v‖ + ‖w‖ by positivity), mul_le_mul_of_nonneg_left hn (norm_nonneg (v-w))]

theorem areaSq_nonneg (v w : V) : 0 ≤ areaSq v w := by
  unfold areaSq
  have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ‖v‖ * ‖w‖)).mpr
    (abs_real_inner_le_norm v w)
  rwa [sq_abs, mul_pow, ← sub_nonneg] at h

theorem drift_lower {v w : V} {k : ℝ} (hk : 1 < k) (hxy : s w ≤ s v) :
    -(8*k * s v^(k-1) * ‖v-w‖^2) ≤ drift k (s v) (s w) (areaSq v w) := by
  have hx := s_pos v
  have hy := s_pos w
  have hk₀ : 0 < k := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (power_diff hk hy hxy) (sub_nonneg.mpr hxy)
  have h₂ : (s v - s w)^2 ≤ 4 * ‖v-w‖^2 * s v := by
    have h := (sq_le_sq₀ (sub_nonneg.mpr hxy) (by positivity)).mpr (s_diff hxy)
    unfold s at *
    nlinarith only [h, sq_nonneg ‖v-w‖]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ k * s v^(k-2) by positivity)
  have h₄ : 0 ≤ (2*k-2) * (s v^(k-2) + s w^(k-2)) * areaSq v w :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (areaSq_nonneg _ _)
  have h₅ : s v^(k-2)*s v = s v^(k-1) := by
    rw [show k-2 = k-1-1 by ring, pow_step hx]
  unfold drift
  linarith only [h₁, h₃, h₄, congrArg (fun t => 8*k*t*‖v-w‖^2) h₅]

theorem outer_abs_ordered {v w : V} {k : ℝ} (hk : 1 < k) (γ : ℝ)
    (hxy : s w ≤ s v) :
    |outer k γ v w| ≤ 8*k^2 * (4:ℝ)^(max (γ/2+1) 0) * s v^(low k γ + 1) := by
  have hx := s_pos v
  have hk₀ : 0 < k := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · unfold outer
    split
    · exact neg_nonpos.mpr (by positivity)
    next hout =>
      have h₁ := drift_lower hk hxy
      have h₂ := kernel_upper (γ := γ) (sq_nonneg ‖v-w‖) hx (dist_le_s hxy) (fun h => by
        have hdist : 1 ≤ ‖v-w‖ := le_of_not_gt (fun h' => hout ⟨h,h'⟩)
        nlinarith)
      unfold production
      rw [norm_pow_half, show low k γ + 1 = (k-1) + max (γ/2+1) 0 by unfold low; ring,
        Real.rpow_add hx]
      have h₃ := mul_le_mul_of_nonneg_left h₁
        (show 0 ≤ k * (‖v-w‖^2)^(γ/2) by positivity)
      have h₄ := mul_le_mul_of_nonneg_left h₂
        (show 0 ≤ 8*k^2 * s v^(k-1) by positivity)
      linarith only [h₃, h₄]
  · refine (outer_upper hk γ hxy).trans ?_
    gcongr
    norm_num

theorem outer_measurable (k γ : ℝ) : Measurable (Function.uncurry (outer k γ)) := by
  change Measurable (fun u : V × V => outer k γ u.1 u.2)
  unfold outer
  refine Measurable.ite ?_ measurable_const ?_
  · exact (MeasurableSet.const (γ < -2)).inter
      (measurableSet_lt (show Measurable (fun u : V × V => ‖u.1-u.2‖) by fun_prop)
        (show Measurable (fun _ : V × V => (1:ℝ)) from measurable_const))
  · unfold production drift s areaSq
    fun_prop

theorem outer_integrable {k : ℝ} (hk : 1 < k) (γ : ℝ) {f : Density}
    (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f) :
    Integrable (pair f (outer k γ)) pairs := by
  let a := low k γ + 1
  let B := 8*k^2 * (4:ℝ)^(max (γ/2+1) 0)
  have hB : 0 ≤ B := by unfold B; positivity
  have h₀ : Integrable f := by simpa only [W_zero] using hi 0
  have h₁ := (hi a).mul_prod h₀
  have h₂ := h₀.mul_prod (hi a)
  refine ((h₁.add h₂).const_mul B).mono' ?_ (ae_of_all _ ?_)
  · exact (outer_measurable k γ).aestronglyMeasurable.mul
      (h₀.mul_prod h₀).aestronglyMeasurable
  rintro ⟨v,w⟩
  have hv := hf v
  have hw := hf w
  have hx := s_pos v
  have hy := s_pos w
  have hu : |outer k γ v w| ≤ B * (s v^a + s w^a) := by
    rcases le_total (s w) (s v) with h|h
    · exact (outer_abs_ordered hk γ h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB)
    · rw [outer_comm]
      exact (outer_abs_ordered hk γ h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hB)
  simp only [Real.norm_eq_abs, pair, abs_mul, abs_of_nonneg hv, abs_of_nonneg hw, Pi.add_apply, W]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hv hw)]

theorem production_integrable {k γ : ℝ} (hk : 1 < k) (hγ : -2 ≤ γ) {f : Density}
    (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f) :
    Integrable (pair f (production k γ)) pairs := by
  have he : outer k γ = production k γ := by
    funext v w
    simp [outer, not_lt.mpr hγ]
  exact he ▸ outer_integrable hk γ hf hi

end Fisher.LandauMoment
