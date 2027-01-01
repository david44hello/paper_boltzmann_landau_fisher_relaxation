-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentWeak
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

/-- The denominator-free projection of either velocity onto the plane
perpendicular to their difference. -/
def tangent (w v : V) := ‖v-w‖^2 • w - ⟪w,v-w⟫ • (v-w)

theorem tangent_swap (w v : V) : tangent w v = tangent v w := by
  unfold tangent
  rw [norm_sub_rev w v, ← neg_sub v w, inner_neg_right, neg_smul, smul_neg, neg_neg]
  have he : ⟪v,v-w⟫ = ⟪w,v-w⟫ + ‖v-w‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    ring
  rw [he]
  module

theorem tangent_normal (v w : V) : ⟪v-w,tangent w v⟫ = 0 := by
  unfold tangent
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (v-w) w]
  ring

theorem tangent_area (v w : V) : ⟪v,tangent w v⟫ = areaSq v w := by
  unfold tangent areaSq
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, norm_sub_sq_real,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v]
  ring

theorem shift_diff (w : V) : Differentiable ℝ (fun v : V => v-w) :=
  differentiable_id.sub (differentiable_const w)

theorem shift_deriv (v w z : V) : fderiv ℝ (fun u => u-w) v z = z := by
  erw [((hasFDerivAt_id (𝕜 := ℝ) v).sub_const w).fderiv]
  rfl

theorem tangent_diff (w : V) : Differentiable ℝ (tangent w) := by
  have hd := shift_diff w
  exact ((hd.norm_sq ℝ).smul (differentiable_const w)).sub
    (((differentiable_const w).inner ℝ hd).smul hd)

theorem div_sub {A B : V → V} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (v : V) :
    divV (fun u => A u - B u) v = divV A v - divV B v := by
  change divV (A - B) v = _
  unfold divV
  rw [(hA v).hasFDerivAt.sub (hB v).hasFDerivAt |>.fderiv]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_sub_left]
  rfl

theorem tangent_div (v w : V) : divV (tangent w) v = -2 * ⟪w,v-w⟫ := by
  have hd := shift_diff w
  have h₁ := hd.norm_sq ℝ
  have h₂ := (differentiable_const w).inner ℝ hd
  have h₃ : divV (fun x => x-w) v = 3 := by
    simp [divV, shift_deriv, east]
  have hd₁ : fderiv ℝ (fun x : V => ‖x-w‖^2) v w = 2 * ⟪w,v-w⟫ := by
    rw [(hd v).hasFDerivAt.norm_sq.fderiv]
    simp [shift_deriv, innerSL_apply_apply, real_inner_comm w, inner_sub_right]
  have hd₂ : fderiv ℝ (fun x : V => ⟪w,x-w⟫) v (v-w) = ⟪w,v-w⟫ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const w) (hd v)]
    simp [shift_deriv]
  unfold tangent
  erw [div_sub (h₁.smul (differentiable_const w)) (h₂.smul hd),
    div_smul (differentiableAt_const w) (h₁ v), div_smul (hd v) (h₂ v), h₃, hd₁, hd₂]
  simp [divV]
  ring

def amplitude (k : ℝ) (w v : V) := 2*k * (s v^(k-1) - s w^(k-1))

def field (k : ℝ) (w v : V) := amplitude k w v • tangent w v

theorem amplitude_diff (k : ℝ) (w : V) : Differentiable ℝ (amplitude k w) :=
  ((test_diff (k-1)).sub_const _).const_mul _

theorem field_diff (k : ℝ) (w : V) : Differentiable ℝ (field k w) :=
  (amplitude_diff k w).smul (tangent_diff w)

theorem field_swap (k : ℝ) (w v : V) : field k w v = -field k v w := by
  unfold field amplitude
  rw [tangent_swap, ← neg_sub (s w^(k-1)) (s v^(k-1)), mul_neg, neg_smul]

theorem field_normal (k : ℝ) (v w : V) : ⟪v-w,field k w v⟫ = 0 := by
  unfold field
  rw [real_inner_smul_right, tangent_normal, mul_zero]

theorem amplitude_deriv (k : ℝ) (w v : V) :
    fderiv ℝ (amplitude k w) v (tangent w v) =
      4*k*(k-1) * s v^(k-2) * areaSq v w := by
  have h := (((test_diff (k-1) v).hasFDerivAt.sub_const (s w^(k-1))).const_mul (2*k))
  change fderiv ℝ (fun x => 2*k * (test (k-1) x - s w^(k-1))) v (tangent w v) = _
  rw [h.fderiv]
  change 2*k * fderiv ℝ (test (k-1)) v (tangent w v) = _
  rw [← inner_gradient_left, test_gradient, real_inner_smul_left, tangent_area,
    show k-1-1 = k-2 by ring]
  ring

theorem field_div (k : ℝ) (v w : V) :
    divV (field k w) v = amplitude k w v * (-2 * ⟪w,v-w⟫) +
      4*k*(k-1) * s v^(k-2) * areaSq v w := by
  unfold field
  rw [div_smul (tangent_diff w v) (amplitude_diff k w v), tangent_div, amplitude_deriv]

theorem field_sum (k : ℝ) (v w : V) :
    divV (field k w) v + divV (field k v) w = 2*k * drift k (s v) (s w) (areaSq v w) := by
  rw [field_div, field_div, areaSq_comm w v, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w v]
  unfold amplitude drift
  rw [show ‖v‖^2 = s v - 1 by unfold s; ring,
    show ‖w‖^2 = s w - 1 by unfold s; ring]
  ring

theorem scaled_project (z x y : V) :
    ‖z‖^2 * ⟪x,project z y⟫ = ‖z‖^2 * ⟪x,y⟫ - ⟪x,z⟫ * ⟪y,z⟫ := by
  by_cases h : z = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  unfold project tanProj normal
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  field_simp

theorem tangent_inner (v w u : V) :
    ‖v-w‖^2 * ⟪w,project (v-w) u⟫ = ⟪u,tangent w v⟫ := by
  rw [tangent, inner_sub_right u, real_inner_smul_right, real_inner_smul_right,
    scaled_project, real_inner_comm w u]

theorem tangent_inner' (v w u : V) :
    ‖v-w‖^2 * ⟪v,project (v-w) u⟫ = ⟪u,tangent w v⟫ := by
  rw [tangent_swap, tangent, inner_sub_right u, real_inner_smul_right,
    real_inner_smul_right, norm_sub_rev w v, ← neg_sub v w, inner_neg_right, inner_neg_right,
    scaled_project, real_inner_comm v u]
  ring

theorem field_inner (k : ℝ) (v w u : V) :
    ‖v-w‖^2 * ⟪gradient (test k) v - gradient (test k) w, project (v-w) u⟫ =
      ⟪u, field k w v⟫ := by
  rw [test_gradient, test_gradient, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    field, real_inner_smul_right, amplitude]
  linear_combination (2*k*s v^(k-1)) * tangent_inner' v w u -
    (2*k*s w^(k-1)) * tangent_inner v w u

def transport (k γ : ℝ) (g : Density) (u : V × V) :=
  ‖u.1-u.2‖^γ * ⟪gradient g u.1, field k u.2 u.1⟫ * g u.2

def source (k γ : ℝ) (g : Density) (u : V × V) :=
  ‖u.1-u.2‖^γ * divV (field k u.2) u.1 * (g u.1 * g u.2)

theorem transport_sum (k γ : ℝ) (g : Density) (v w : V) :
    transport k γ g (v,w) + transport k γ g (w,v) = -2 * weak k γ g (v,w) := by
  by_cases he : v = w
  · subst w
    simp [transport, weak, field, amplitude]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  simp only [transport, weak, flux]
  rw [norm_sub_rev w v, field_swap k v w, inner_neg_right, real_inner_smul_right,
    Real.rpow_add hr, Real.rpow_two, mul_assoc (‖v-w‖^γ) (‖v-w‖^2), field_inner, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem source_sum (k γ : ℝ) (g : Density) (v w : V) :
    source k γ g (v,w) + source k γ g (w,v) = 2 * pair g (production k γ) (v,w) := by
  simp only [source, pair, production]
  rw [norm_sub_rev w v]
  linear_combination ‖v-w‖^γ * g v * g w * field_sum k v w

end Fisher.LandauMoment
