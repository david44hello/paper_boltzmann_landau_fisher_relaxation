-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMoment
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- A twice differentiable test with a bound on the operator norm of its Hessian. -/
structure Test (ψ : Density) (B : ℝ) : Prop where
  diff : Differentiable ℝ ψ
  grad : Differentiable ℝ (gradient ψ)
  bound : ∀ v, ‖fderiv ℝ (gradient ψ) v‖ ≤ B

theorem Test.nonneg {ψ : Density} {B : ℝ} (h : Test ψ B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0)

theorem Test.grad_sub {ψ : Density} {B : ℝ} (h : Test ψ B) (v w : V) :
    ‖gradient ψ v - gradient ψ w‖ ≤ B * ‖v-w‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h.grad x)
    (fun x _ => h.bound x) (mem_univ w) (mem_univ v)

theorem Test.grad_bound {ψ : Density} {B : ℝ} (h : Test ψ B) (v : V) :
    ‖gradient ψ v‖ ≤ ‖gradient ψ 0‖ + B*‖v‖ := by
  have hh := h.grad_sub v 0
  rw [sub_zero] at hh
  linarith only [hh, norm_le_norm_sub_add (gradient ψ v) (gradient ψ 0)]

theorem Test.growth {ψ : Density} {B : ℝ} (h : Test ψ B) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ v, ‖ψ v‖ ≤ C * s v) ∧ (∀ v, ‖gradient ψ v‖ ≤ C * s v) := by
  have hb := h.nonneg
  refine ⟨‖ψ 0‖ + ‖gradient ψ 0‖ + B, by positivity, ?_, ?_⟩
  · intro v
    have hh (z : V) (hz : z ∈ Metric.closedBall (0:V) ‖v‖) :
        ‖fderiv ℝ ψ z‖ ≤ ‖gradient ψ 0‖ + B * ‖v‖ := by
      rw [← norm_grad]
      exact (h.grad_bound _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall] using hz) hb))
    have hp := (convex_closedBall (0:V) ‖v‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => h.diff x) hh (Metric.mem_closedBall_self (norm_nonneg _))
      (show v ∈ Metric.closedBall (0:V) ‖v‖ by simp [Metric.mem_closedBall])
    rw [sub_zero] at hp
    have h₁ := mul_le_mul_of_nonneg_left (norm_le_s v) (norm_nonneg (gradient ψ 0))
    have h₂ := mul_le_mul_of_nonneg_left (one_le_s v) (norm_nonneg (ψ 0))
    unfold s at *
    linarith only [hp, h₁, h₂, hb, norm_le_norm_sub_add (ψ v) (ψ 0)]
  · intro v
    have hx := s_pos v
    linarith only [h.grad_bound v, mul_nonneg (norm_nonneg (ψ 0)) hx.le,
      mul_le_mul_of_nonneg_left (one_le_s v) (norm_nonneg (gradient ψ 0)),
      mul_le_mul_of_nonneg_left (norm_le_s v) hb]

theorem direction_diff {ψ : Density} {B : ℝ} (h : Test ψ B) (w : V) :
    Differentiable ℝ (direction ψ w) := by
  have hz := shift_diff w
  have hu := h.grad.sub_const (gradient ψ w)
  exact ((hz.norm_sq ℝ).smul hu).sub ((hu.inner ℝ hz).smul hz)

theorem direction_swap (ψ : Density) (v w : V) : direction ψ v w = -direction ψ w v := by
  simp only [direction]
  rw [norm_sub_rev w v, ← neg_sub v w, ← neg_sub (gradient ψ v) (gradient ψ w)]
  simp only [inner_neg_left, inner_neg_right, neg_neg, smul_neg]
  module

theorem direction_normal (ψ : Density) (v w : V) : ⟪v-w,direction ψ w v⟫ = 0 := by
  simp only [direction]
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_comm (v-w)]
  ring

theorem direction_inner (ψ : Density) (v w u : V) :
    ⟪u,direction ψ w v⟫ =
      ‖v-w‖^2 * ⟪gradient ψ v - gradient ψ w, project (v-w) u⟫ := by
  simp only [direction]
  rw [inner_sub_right u, real_inner_smul_right, real_inner_smul_right, scaled_project,
    real_inner_comm u (gradient ψ v - gradient ψ w)]

theorem direction_bound {ψ : Density} {B : ℝ} (h : Test ψ B) (v w : V) :
    ‖direction ψ w v‖ ≤ 2*B*‖v-w‖^3 := by
  simp only [direction]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left (h.grad_sub v w) (sq_nonneg ‖v-w‖)
  have h₂ := mul_le_mul_of_nonneg_right
    (abs_real_inner_le_norm (gradient ψ v - gradient ψ w) (v-w)) (norm_nonneg (v-w))
  linarith only [h₁, h₂]

/-- Divergence in the first velocity of the tangential field. -/
theorem direction_div {ψ : Density} {B : ℝ} (h : Test ψ B) (v w : V) :
    divV (direction ψ w) v =
      ‖v-w‖^2 * divV (gradient ψ) v -
        ⟪fderiv ℝ (gradient ψ) v (v-w), v-w⟫ -
        2 * ⟪gradient ψ v - gradient ψ w, v-w⟫ := by
  let U := fun x => gradient ψ x - gradient ψ w
  let Z := fun x => x-w
  have hz : Differentiable ℝ Z := shift_diff w
  have hu : Differentiable ℝ U := h.grad.sub_const (gradient ψ w)
  have hn := hz.norm_sq ℝ
  have hi := hu.inner ℝ hz
  have hu' : fderiv ℝ U v = fderiv ℝ (gradient ψ) v :=
    ((h.grad v).hasFDerivAt.sub_const _).fderiv
  have hdU : divV U v = divV (gradient ψ) v := by unfold divV; rw [hu']
  have hdZ : divV Z v = 3 := by simp [Z, divV, shift_deriv, east]
  have hn' : fderiv ℝ (fun x => ‖Z x‖^2) v (U v) = 2 * ⟪U v,Z v⟫ := by
    rw [(hz v).hasFDerivAt.norm_sq.fderiv]
    simp [Z, shift_deriv, real_inner_comm (U v), inner_sub_right]
  have hi' : fderiv ℝ (fun x => ⟪U x,Z x⟫) v (Z v) =
      ⟪U v,Z v⟫ + ⟪fderiv ℝ (gradient ψ) v (Z v), Z v⟫ := by
    rw [fderiv_inner_apply ℝ (hu v) (hz v), hu']
    rw [show fderiv ℝ Z v (Z v) = Z v from shift_deriv _ _ _]
  unfold direction
  erw [div_sub (hn.smul hu) (hi.smul hz), div_smul (hu v) (hn v), div_smul (hz v) (hi v),
    hdU, hdZ, hn', hi']
  unfold Z U
  ring

theorem lap_bound {ψ : Density} {B : ℝ} (h : Test ψ B) (v : V) :
    |divV (gradient ψ) v| ≤ 3*B := by
  unfold divV
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, B := by
      apply Finset.sum_le_sum
      intro i _
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h₁ := (fderiv ℝ (gradient ψ) v).le_of_opNorm_le (h.bound v) (east i)
      simpa [east] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg (east i))
    _ = _ := by simp

theorem direction_div_bound {ψ : Density} {B : ℝ} (h : Test ψ B) (v w : V) :
    |divV (direction ψ w) v| ≤ 6*B*‖v-w‖^2 := by
  rw [direction_div h]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_left (lap_bound h v) (sq_nonneg ‖v-w‖)
  have h₂ := (abs_real_inner_le_norm (fderiv ℝ (gradient ψ) v (v-w)) (v-w)).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient ψ) v).le_of_opNorm_le
      (h.bound v) (v-w)) (norm_nonneg _))
  have h₃ := (abs_real_inner_le_norm (gradient ψ v - gradient ψ w) (v-w)).trans
    (mul_le_mul_of_nonneg_right (h.grad_sub v w) (norm_nonneg _))
  linarith only [h₁,h₂,h₃]

end Fisher.LandauTail
