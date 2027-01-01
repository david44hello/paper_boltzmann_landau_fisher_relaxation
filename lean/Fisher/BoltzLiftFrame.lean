-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open WithLp

def crossV (v w : V) : V := toLp 2 (crossProduct (ofLp v) (ofLp w))

def axis (i : Fin 3) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => crossV (east i) v
      map_add' := by intros; simp [crossV]
      map_smul' := by intros; simp [crossV] }

theorem axis_apply (i : Fin 3) (v : V) : axis i v = crossV (east i) v := rfl

theorem east_sum (v : V) : ∑ i, ⟪east i, v⟫ • east i = v := by
  simpa only [EuclideanSpace.basisFun_apply, east] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v

theorem east_inner (v w : V) : ∑ i, ⟪v, east i⟫ * ⟪w, east i⟫ = ⟪v,w⟫ := by
  simpa only [EuclideanSpace.basisFun_apply, east, real_inner_comm w] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner v w

theorem east_sq (v : V) : ∑ i, ⟪v, east i⟫ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [sq (⟪v, east _⟫), east_inner, real_inner_self_eq_norm_sq]

theorem axis_cyclic (v w : V) (i : Fin 3) :
    ⟪w, axis i v⟫ = ⟪crossV v w, east i⟫ := by
  rw [real_inner_comm _ w, axis_apply]
  simp only [crossV, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact triple_product_permutation _ _ _

theorem axis_inner (v w : V) (ξ : Sphere) :
    ∑ i, ⟪v, axis i ξ⟫ * ⟪w, axis i ξ⟫ = ⟪v,w⟫ - ⟪v, (ξ : V)⟫ * ⟪w, (ξ : V)⟫ := by
  simp_rw [axis_cyclic]
  rw [east_inner]
  have dot (u z : V) : dotProduct (ofLp u) (ofLp z) = ⟪z,u⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [crossV, crossV, EuclideanSpace.inner_toLp_toLp, star_trivial, cross_dot_cross, dot,
    dot, dot, dot, real_inner_self_eq_norm_sq, sphere_unit, real_inner_comm (ξ : V) w]
  ring

theorem axis_sum (v : V) (ξ : Sphere) :
    ∑ i, ⟪v, axis i ξ⟫ • axis i ξ = v - ⟪v, (ξ : V)⟫ • (ξ : V) := by
  apply ext_inner_left ℝ
  intro w
  simp only [inner_sum, real_inner_smul_right, inner_sub_right, axis_inner, real_inner_comm w v]

theorem axis_acceleration (v : V) : ∑ i, axis i (axis i v) = (-2 : ℝ) • v := by
  have he (i : Fin 3) : axis i (axis i v) = ⟪east i, v⟫ • east i - v := by
    rw [axis_apply, axis_apply]
    have hd (x y : V) : dotProduct (ofLp x) (ofLp y) = ⟪y,x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    unfold crossV
    rw [ofLp_toLp, cross_cross_eq_smul_sub_smul', hd, hd, real_inner_self_eq_norm_sq,
      east_norm, real_inner_comm v]
    simp
  simp_rw [he, Finset.sum_sub_distrib, east_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  module

abbrev Form := V →L[ℝ] V →L[ℝ] ℝ

def trace (H : Form) : ℝ := ∑ i, H (east i) (east i)

/-- The radial direction completes the three infinitesimal rotations to
a resolution of the identity, also for nonsymmetric bilinear forms. -/
theorem axis_trace (H : Form) (ξ : Sphere) :
    ∑ i, H (axis i ξ) (axis i ξ) = trace H - H ξ ξ := by
  have expand (z : V) : H z z = ∑ i, H (east i) (⟪east i, z⟫ • z) := by
    simp only [map_smul, smul_eq_mul]
    conv => lhs; arg 1; rw [← east_sum z]
    simp
  conv_lhs => enter [2, i]; rw [expand]
  rw [Finset.sum_comm, expand (ξ : V), trace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sum, axis_sum, map_sub]

theorem rotation_coord (F : Density) (ξ : Sphere) (i : Fin 3) :
    ⟪rotationScore F ξ, east i⟫ = fderiv ℝ (logD F) ξ (axis i ξ) := by
  change ⟪crossV ξ (logGrad F ξ), east i⟫ = _
  have h : ⟪(ξ : V), axis i ξ⟫ = 0 := by
    rw [axis_cyclic, crossV, cross_self]
    simp
  rw [← axis_cyclic]
  change ⟪tanProj ξ (gradient (logD F) ξ), axis i ξ⟫ = _
  rw [tanProj, inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero, inner_gradient_left]

theorem rotation_dilation (F : Density) (ξ : Sphere) :
    dilationScore F ξ ^ 2 + ‖rotationScore F ξ‖ ^ 2 = ‖gradient (logD F) ξ‖ ^ 2 := by
  let U := gradient (logD F) ξ
  have he (i : Fin 3) : ⟪rotationScore F ξ, east i⟫ = ⟪U, axis i ξ⟫ := by
    rw [rotation_coord, inner_gradient_left]
  rw [← east_sq (rotationScore _ _)]
  simp_rw [he, sq (⟪U, axis _ ξ⟫)]
  rw [axis_inner, real_inner_self_eq_norm_sq]
  change ⟪U, (ξ : V)⟫ ^ 2 + _ = ‖U‖ ^ 2
  ring

theorem variation_sum (a b : ℝ) (s t : V) :
    variation a b s t = ‖s‖ ^ 2 * (b - a) -
      2 * ∑ i, ⟪s, east i⟫ * (b * ⟪t, east i⟫ - a * ⟪s, east i⟫) := by
  simp_rw [show ∀ i, b * ⟪t, east i⟫ - a * ⟪s, east i⟫ =
    ⟪b • t - a • s, east i⟫ from fun i => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]]
  rw [east_inner]
  rfl

end Fisher.BoltzLift
