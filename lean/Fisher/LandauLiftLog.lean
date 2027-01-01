-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftWeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- Uniform bounds on a single smooth logarithm. -/
structure LogBound (f : Density) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  grad : ∀ v, ‖gradient (logD f) v‖ ≤ K
  hess : ∀ v, ‖fderiv ℝ (gradient (logD f)) v‖ ≤ K

variable {f : Density} {K : ℝ} {x : V × ℝ}

theorem tangent_le (u : Density) (ξ : Sphere) : ‖tangential u ξ‖ ≤ ‖gradient u ξ‖ := by
  change ‖tanProj ξ (gradient u ξ)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projected_norm ξ _)

theorem LogBound.lipschitz (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (v w : V) : ‖gradient (logD f) v - gradient (logD f) w‖ ≤ K * ‖v-w‖ := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun y => (hp y).ne'
  exact (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth_gradient hl).differentiable (by simp) z) (fun z _ => b.hess z)
    (mem_univ w) (mem_univ v)

theorem LogBound.fiber_grad (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hr : 0 < x.2) (ξ : Sphere) :
    ‖gradient (logD (fiber f x)) ξ‖ ≤ K * x.2 ∧
    ‖gradient (logD (fiber f x)) ξ‖ ≤ K * x.2 ^ 2 := by
  let v := x.1 + (x.2/2) • (ξ:V)
  let w := x.1 - (x.2/2) • (ξ:V)
  have he : ‖v-w‖ = x.2 := by
    rw [show v-w = x.2 • (ξ:V) by dsimp [v,w]; module, norm_smul,
      Real.norm_of_nonneg hr.le, sphere_unit, mul_one]
  rw [gradient_log_fiber (hf.differentiable (by simp)) hp, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ x.2/2)]
  constructor
  · have hu := (norm_sub_le _ _).trans (add_le_add (b.grad v) (b.grad w))
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x.2/2)).trans_eq (by ring)
  · have hu := b.lipschitz hf hp v w
    rw [he] at hu
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x.2/2)).trans ?_
    nlinarith only [mul_nonneg b.nonneg (sq_nonneg x.2)]

private theorem scaled_dist (hr : 0 < x.2) (v w : V) :
    ‖(x.1 + (x.2/2) • v) - (x.1 + (x.2/2) • w)‖ = x.2/2 * ‖v-w‖ ∧
    ‖(x.1 - (x.2/2) • v) - (x.1 - (x.2/2) • w)‖ = x.2/2 * ‖v-w‖ := by
  constructor
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  · rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_sub_rev]

theorem LogBound.fiber_hess (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hr : 0 < x.2) (ξ : Sphere) :
    ‖fderiv ℝ (gradient (logD (fiber f x))) ξ‖ ≤ K * x.2 ^ 2 := by
  have hk := b.nonneg
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y => ?_)
  have h := b.lipschitz hf hp
  let p := fun y : V => x.1 + (x.2 / 2) • y
  let q := fun y : V => x.1 - (x.2 / 2) • y
  let G := gradient (logD f)
  have h₁ := h (p y) (p ξ)
  have h₂ := h (q y) (q ξ)
  have hv := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [show ‖p y - p ξ‖ = _ from (scaled_dist hr y ξ).1,
      show ‖q y - q ξ‖ = _ from (scaled_dist hr y ξ).2] at hv
  rw [gradient_log_fiber (hf.differentiable (by simp)) hp,
    gradient_log_fiber (hf.differentiable (by simp)) hp, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ x.2/2)]
  change x.2/2 * ‖G (p y) - G (q y) - (G (p ξ) - G (q ξ))‖ ≤ _
  rw [show G (p y) - G (q y) - (G (p ξ) - G (q ξ)) =
    G (p y) - G (p ξ) - (G (q y) - G (q ξ)) by abel]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ x.2/2)).trans ?_
  linarith only [show 0 ≤ K * x.2 ^ 2 * ‖y - (ξ:V)‖ by positivity]

theorem LogBound.center_bounds (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hr : 0 < x.2) (i : Fin 3) (ξ : Sphere) :
    |center f x i ξ| ≤ 2 * K ∧ |centerDeriv f x i ξ| ≤ 2 * K ∧
    ‖tangential (center f x i) ξ‖ ≤ K * x.2 := by
  have hk := b.nonneg
  have he : ‖east i‖ = 1 := by simp [east]
  have hl (a : V) : |⟪a,east i⟫| ≤ ‖a‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [he,mul_one])
  have hd (v : V) : |⟪fderiv ℝ (gradient (logD f)) v (east i),east i⟫| ≤ K :=
    (hl _).trans (((fderiv ℝ (gradient (logD f)) v).le_opNorm _).trans
      (by rw [he,mul_one]; exact b.hess _))
  refine ⟨?_, ?_, (tangent_le _ _).trans ?_⟩
  · rw [two_mul]
    exact (hl _).trans ((norm_add_le _ _).trans (add_le_add (b.grad _) (b.grad _)))
  · rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hd _) (hd _))
  simp only [gradient, LinearIsometryEquiv.norm_map]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y => ?_)
  have h := b.lipschitz hf hp
  let p := fun y : V => x.1 + (x.2 / 2) • y
  let q := fun y : V => x.1 - (x.2 / 2) • y
  have hv := (norm_add_le _ _).trans (add_le_add (h (p y) (p ξ)) (h (q y) (q ξ)))
  rw [show ‖p y - p ξ‖ = _ from (scaled_dist hr y ξ).1,
      show ‖q y - q ξ‖ = _ from (scaled_dist hr y ξ).2] at hv
  rw [Real.norm_eq_abs, center, center, ← inner_sub_left, add_sub_add_comm]
  exact (hl _).trans (hv.trans_eq (by ring))

theorem LogBound.dilation_bounds (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hr : 0 < x.2) (ξ : Sphere) :
    let F := fiber f x
    |dilation F ξ| ≤ K * x.2 ∧ |dilation F ξ| ≤ K * x.2^2 ∧
    |dilationDeriv F ξ| ≤ 2 * K * x.2^2 ∧
    ‖tangential (dilation F) ξ‖ ≤ 2 * K * x.2^2 := by
  let F := fiber f x
  let G := gradient (logD F)
  have hl : ContDiff ℝ ∞ (logD F) :=
    (fiber_smooth hf x).log fun _ => (mul_pos (hp _) (hp _)).ne'
  have hv := b.fiber_grad hf hp hr ξ
  have hh := b.fiber_hess hf hp hr ξ
  have hs : |dilation F ξ| ≤ ‖G ξ‖ := (abs_real_inner_le_norm _ _).trans_eq
    (by rw [sphere_unit, mul_one])
  have hd (v : V) : |⟪fderiv ℝ G ξ v,(ξ:V)⟫| ≤ K * x.2^2 * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sphere_unit, mul_one]
    exact (fderiv ℝ G ξ).le_of_opNorm_le hh v
  refine ⟨hs.trans hv.1, hs.trans hv.2, ?_, (tangent_le _ _).trans ?_⟩
  · have hu := hd ξ
    rw [sphere_unit, mul_one] at hu
    exact (abs_add_le _ _).trans ((add_le_add hu (hs.trans hv.2)).trans_eq (by ring))
  simp only [gradient, LinearIsometryEquiv.norm_map]
  have hk := b.nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖fderiv ℝ (fun y => ⟪G y,id y⟫) ξ v‖ ≤ _
  rw [fderiv_inner_apply ℝ ((smooth_gradient hl).differentiable (by simp) ξ)
    differentiableAt_id, fderiv_id, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hv.2 (norm_nonneg v))) (hd v)).trans_eq (by ring))

end Fisher.LandauLift
