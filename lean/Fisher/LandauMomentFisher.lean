-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentNear
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauMoment

theorem norm_grad (f : Density) (v : V) : ‖gradient f v‖ = ‖fderiv ℝ f v‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map _

theorem log_grad {f : Density} {v : V} (hd : DifferentiableAt ℝ f v) (hv : 0 < f v) :
    gradient (logD f) v = (f v)⁻¹ • gradient f v := by
  unfold gradient logD
  rw [(hd.hasFDerivAt.log hv.ne').fderiv, map_smul]

/-- A local Taylor inequality, using operator norms for both derivatives. -/
theorem taylor_bound {f : Density} (hs : ContDiff ℝ ∞ f) (v u : V) {M : ℝ}
    (hM : 0 < M) (hu : ‖u‖ ≤ 1)
    (h₂ : ∀ w, ‖w-v‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M) :
    ‖f (v+u) - f v - ⟪gradient f v, u⟫‖ ≤ M * ‖u‖ * ‖u‖ := by
  have hd : Differentiable ℝ f := hs.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ f) :=
    (hs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  let S := Metric.closedBall v ‖u‖
  have hv : v ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hvu : v+u ∈ S := by simp [S, Metric.mem_closedBall, dist_eq_norm]
  have hcv : Convex ℝ S := convex_closedBall _ _
  have hb (w : V) (hw : w ∈ S) : ‖fderiv ℝ f w - fderiv ℝ f v‖ ≤ M * ‖u‖ := by
    have hdist : ∀ z ∈ S, ‖z - v‖ ≤ ‖u‖ := by
      intro z hz
      simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hz
    refine (hcv.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd' z)
      (fun z hz => h₂ z ((hdist z hz).trans hu)) hv hw).trans ?_
    exact mul_le_mul_of_nonneg_left (hdist w hw) hM.le
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le' (fun w _ => hd w) hb hv hvu
  rwa [add_sub_cancel_left, ← inner_gradient_left] at h

/-- Nonnegativity converts local first and second derivative bounds into
a bound on the Fisher integrand. -/
theorem local_fisher {f : Density} (hs : ContDiff ℝ ∞ f) (hf : ∀ v, 0 < f v)
    (v : V) {M : ℝ} (hM : 0 < M) (h₁ : ‖fderiv ℝ f v‖ ≤ M)
    (h₂ : ∀ w, ‖w-v‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M) :
    ‖gradient (logD f) v‖^2 * f v ≤ 4*M := by
  let u := -(2*M)⁻¹ • gradient f v
  have hu : ‖u‖ = ‖gradient f v‖ / (2*M) := by
    unfold u
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2*M)⁻¹)]
    ring
  have hu' : ‖u‖ ≤ 1 := by
    rw [hu, div_le_iff₀ (by positivity), norm_grad]
    linarith
  have hi : ⟪gradient f v, u⟫ = -(‖gradient f v‖^2 / (2*M)) := by
    unfold u
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h := taylor_bound hs v u hM hu' h₂
  rw [hu, hi, Real.norm_eq_abs] at h
  have hh := (le_abs_self _).trans h
  field_simp at hh
  have hsq : ‖gradient f v‖^2 ≤ 4*M*f v := by
    linarith only [hh, mul_pos hM (hf (v+u))]
  have hv := hf v
  rw [log_grad (hs.differentiable (by simp) v) hv, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hv).le]
  field_simp
  linarith only [hsq]

theorem derivative_decay {T a b : ℝ} {f : Flow} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {n : ℕ} (hd : DecayOnStrips T f n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ v, s v^2 * ‖iteratedFDeriv ℝ n (f t) v‖ ≤ C := by
  obtain ⟨C,hC⟩ := hd a b ha hab hb 4
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht v => ?_⟩
  have h : bracket v ^ 4 = s v^2 := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul]
    unfold bracket s
    rw [Real.sq_sqrt (by positivity)]
  rw [← h]
  exact (hC t ht v).trans (le_max_right _ _)

def fisherDensity (g : Density) (v : V) := ‖gradient (logD g) v‖^2 * g v

/-- A uniform bound on the Fisher integrand on every compact time strip. -/
theorem fisher_decay {T a b γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (hd₁ : DecayOnStrips T f 1) (hd₂ : DecayOnStrips T f 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ v, fisherDensity (f t) v ≤ K / s v^2 := by
  obtain ⟨A,hA,h₁⟩ := derivative_decay ha hab hb hd₁
  obtain ⟨B,hB,h₂⟩ := derivative_decay ha hab hb hd₂
  let C := A + 16*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4*C, by positivity, fun t ht v => ?_⟩
  have htc : t ∈ Ioc 0 T := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hf := hc.positive t htc
  have hs := hc.smooth t htc
  have hx := s_pos v
  have ha : ‖fderiv ℝ (f t) v‖ ≤ C / s v^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h := h₁ t ht v
    rw [norm_iteratedFDeriv_one] at h
    unfold C
    linarith
  have hb (w : V) (hw : ‖w-v‖ ≤ 1) :
      ‖fderiv ℝ (fderiv ℝ (f t)) w‖ ≤ C / s v^2 := by
    have hy := s_pos w
    have h : s v ≤ 4 * s w := by
      have hw' := s_le_dist v w
      rw [norm_sub_rev] at hw'
      nlinarith [one_le_s w, norm_nonneg (w-v)]
    have hz := (sq_le_sq₀ hx.le (by positivity)).mpr h
    have h' := h₂ t ht w
    rw [show (2:ℕ) = 1+1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show (1:ℕ)+1 = 2 by rfl] at h'
    rw [le_div_iff₀ (by positivity)]
    unfold C
    linarith only [hA, h', mul_le_mul_of_nonneg_right hz
      (norm_nonneg (fderiv ℝ (fderiv ℝ (f t)) w))]
  refine (local_fisher hs hf v (by positivity) ha hb).trans_eq ?_
  ring

end Fisher.LandauMoment
