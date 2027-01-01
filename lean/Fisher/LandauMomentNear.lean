-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentRegular
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

def test (k : ℝ) (v : V) := s v ^ k

theorem test_gradient (k : ℝ) (v : V) :
    gradient (test k) v = (2*k*s v^(k-1)) • v := by
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1:ℝ)).rpow_const
    (p := k) (Or.inl (s_pos v).ne')
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left]
  unfold test s
  rw [h.fderiv]
  simp [innerSL_apply_apply]
  ring

theorem grad_diff_ordered {v w : V} {k : ℝ} (hk : 1 < k) (hxy : s w ≤ s v) :
    ‖gradient (test k) v - gradient (test k) w‖ ≤ 6*k^2 * s v^(k-1) * ‖v-w‖ := by
  have hx := s_pos v
  have hy := s_pos w
  have hk₀ : 0 < k := by linarith
  have hv : ‖v‖^2 ≤ s v := by unfold s; linarith
  have hmono := Real.rpow_le_rpow hy.le hxy (show 0 ≤ k-1 by linarith)
  have ha := mul_le_mul_of_nonneg_right (power_diff hk hy hxy) (norm_nonneg v)
  have hb := mul_le_mul_of_nonneg_left (s_diff hxy)
    (show 0 ≤ k * s v^(k-2) * ‖v‖ by positivity)
  have hc := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2*k * s v^(k-2) * ‖v-w‖ by positivity)
  have hstep : s v^(k-2)*s v = s v^(k-1) := by
    rw [show k-2 = k-1-1 by ring, pow_step hx]
  have hd : (s v^(k-1) - s w^(k-1)) * ‖v‖ ≤ 2*k * s v^(k-1) * ‖v-w‖ := by
    linarith only [ha, hb, hc, congrArg (fun t => 2*k*t*‖v-w‖) hstep]
  rw [test_gradient, test_gradient, show (2*k*s v^(k-1)) • v - (2*k*s w^(k-1)) • w =
    (2*k*(s v^(k-1) - s w^(k-1))) • v + (2*k*s w^(k-1)) • (v-w) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (show 0 ≤ 2*k by positivity) (sub_nonneg.mpr hmono)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*k*s w^(k-1))]
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*k by positivity)
  have hf := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2*k*‖v-w‖ by positivity)
  have hg := mul_le_mul_of_nonneg_right hk.le
    (show 0 ≤ 2*k*s v^(k-1)*‖v-w‖ by positivity)
  linarith only [he, hf, hg]

def gradCost (k : ℝ) := (6*k^2)^2 * (4:ℝ)^k

theorem gradCost_pos {k : ℝ} (hk : 1 < k) : 0 < gradCost k := by
  have : 0 < k := by linarith
  unfold gradCost
  positivity

theorem near_weights {v w : V} (hr : ‖v-w‖ < 1) : s v ≤ 4 * s w := by
  nlinarith [norm_nonneg (v-w), s_le_dist v w, one_le_s w]

theorem near_grad_sq {v w : V} {k : ℝ} (hk : 2 ≤ k) (hr : ‖v-w‖ < 1) :
    ‖gradient (test k) v - gradient (test k) w‖^2 ≤
      gradCost k * (s v^k * s w^(k-2)) * ‖v-w‖^2 := by
  have hx := s_pos v
  have hy := s_pos w
  have hk' : 1 < k := by linarith
  have hpow (x : ℝ) (h : 0 < x) : (x^(k-1))^2 = x^k * x^(k-2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h.le, ← Real.rpow_add h]
    congr 1
    ring
  rcases le_total (s w) (s v) with h | h
  · have h₁ := grad_diff_ordered hk' h
    have h₂ := Real.rpow_le_rpow hx.le (near_weights hr) (show 0 ≤ k-2 by linarith)
    rw [Real.mul_rpow (by norm_num) hy.le] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (show k-2 ≤ k by linarith))
      (Real.rpow_nonneg hy.le _))
    refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₁).trans ?_
    rw [mul_pow, mul_pow, hpow _ hx]
    unfold gradCost
    linarith only [mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ (6*k^2)^2 * s v^k * ‖v-w‖^2 by positivity)]
  · have h₁ := grad_diff_ordered hk' h
    rw [norm_sub_rev w v, norm_sub_rev (gradient (test k) w)] at h₁
    have h₂ := Real.rpow_le_rpow hy.le (near_weights (v := w) (w := v)
      (by rwa [norm_sub_rev])) (show 0 ≤ k by linarith)
    rw [Real.mul_rpow (by norm_num) hx.le] at h₂
    refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₁).trans ?_
    rw [mul_pow, mul_pow, hpow _ hy]
    unfold gradCost
    linarith only [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (6*k^2)^2 * s w^(k-2) * ‖v-w‖^2 by positivity)]

/-- Weak form localized to the unit neighbourhood of the diagonal. -/
def near (k γ : ℝ) (f : Density) (v w : V) :=
  if ‖v-w‖ < 1 then
    -(1/2:ℝ) * ‖v-w‖^(γ+2) * ⟪gradient (test k) v - gradient (test k) w, score f v w⟫
  else 0

theorem near_kernel {r γ : ℝ} (hγ : -3 ≤ γ) (hr : 0 ≤ r) (hr' : r < 1) :
    r^(γ+2) * r^2 ≤ 1 := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h]; simp
  rw [← Real.rpow_two, ← Real.rpow_add h]
  exact Real.rpow_le_one hr hr'.le (by linarith)

theorem inner_young {M : ℝ} (hM : 0 < M) (u a : V) :
    |⟪u,a⟫| ≤ M * ‖a‖^2 + ‖u‖^2 / M := by
  refine (abs_real_inner_le_norm u a).trans ?_
  rw [add_comm (M * ‖a‖^2), ← sub_le_iff_le_add, le_div_iff₀ hM]
  nlinarith only [sq_nonneg (‖u‖ - M*‖a‖), sq_nonneg ‖u‖, sq_nonneg (M*‖a‖)]

theorem near_bound {k γ M : ℝ} (hk : 2 ≤ k) (hγ : -3 ≤ γ) (hM : 0 < M)
    (f : Density) (v w : V) :
    |near k γ f v w| ≤ M * dissKernel γ f v w + (gradCost k / (2*M)) * (s v^k * s w^(k-2)) := by
  have hx := s_pos v
  have hy := s_pos w
  have hC := gradCost_pos (show 1 < k by linarith)
  unfold near dissKernel
  split
  next hr =>
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h₁ := mul_le_mul_of_nonneg_left
      (inner_young hM (gradient (test k) v - gradient (test k) w) (score f v w))
      (show 0 ≤ 1/2 * ‖v-w‖^(γ+2) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (near_grad_sq hk hr)
      (Real.rpow_nonneg (norm_nonneg (v-w)) (γ+2))
    have h₃ := mul_le_mul_of_nonneg_left (near_kernel hγ (norm_nonneg _) hr)
      (show 0 ≤ gradCost k * (s v^k * s w^(k-2)) by positivity)
    refine h₁.trans ?_
    field_simp
    linarith only [h₂, h₃]
  next =>
    rw [abs_zero]
    positivity

theorem gradient_measurable (g : Density) : Measurable (gradient g) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ g)

theorem score_measurable (f : Density) : Measurable (fun u : V × V => score f u.1 u.2) := by
  have hg := gradient_measurable (logD f)
  unfold score project normal tanProj
  fun_prop

theorem near_measurable (k γ : ℝ) (f : Density) :
    Measurable (fun u : V × V => near k γ f u.1 u.2) := by
  have hg := gradient_measurable (test k)
  have hs := score_measurable f
  unfold near
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (show Measurable (fun u : V × V => ‖u.1-u.2‖) by fun_prop)
      (show Measurable (fun _ : V × V => (1:ℝ)) from measurable_const)
  · fun_prop

theorem near_integral_bound {k γ : ℝ} (hk : 2 ≤ k) (hγ : -3 ≤ γ) {f : Density}
    (hn : Normalized f) (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f)
    (hD : Integrable (pair f (dissKernel γ f)) pairs) :
    Integrable (pair f (near k γ f)) pairs ∧
      |∫ u, pair f (near k γ f) u ∂pairs| ≤
        dissipation γ f * weightMoment (2*k) f +
          gradCost k / 2 * weightMoment (2*(k-2)) f := by
  let M := weightMoment (2*k) f
  have hM : 0 < M := zero_lt_one.trans_le (moment_ge_one hn hf hi (by linarith : 0 ≤ k))
  let c := gradCost k / (2*M)
  let R := fun u => M * pair f (dissKernel γ f) u + c * tensor f k (k-2) u
  have hR : Integrable R pairs :=
    (hD.const_mul M).add ((tensor_integrable hi k (k-2)).const_mul c)
  have hb : ∀ u, ‖pair f (near k γ f) u‖ ≤ R u := by
    rintro ⟨v,w⟩
    have h := mul_le_mul_of_nonneg_right (near_bound hk hγ hM f v w)
      (mul_nonneg (hf v) (hf w))
    simp only [Real.norm_eq_abs, R, pair, tensor, W, abs_mul, abs_of_nonneg (hf _), c]
    linarith only [h]
  have h₀ : Integrable f := by simpa only [W_zero] using hi 0
  have hN : Integrable (pair f (near k γ f)) pairs :=
    hR.mono' ((near_measurable k γ f).aestronglyMeasurable.mul
      (h₀.mul_prod h₀).aestronglyMeasurable) (ae_of_all _ hb)
  refine ⟨hN, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hN.norm hR hb).trans ?_)
  unfold R dissipation
  rw [integral_add (hD.const_mul _) ((tensor_integrable hi k (k-2)).const_mul _),
    integral_const_mul, integral_const_mul, integral_tensor, integral_W, integral_W]
  unfold c
  change M * _ + gradCost k / (2*M) * (M * _) ≤ _ * M + _
  apply le_of_eq
  field_simp

end Fisher.LandauMoment
