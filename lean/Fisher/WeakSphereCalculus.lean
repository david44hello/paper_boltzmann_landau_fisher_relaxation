-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereRotation
public import Fisher.WeakSphereDomain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

/-! The smooth and distributional gradients coincide. We derive integration
by parts from invariance under one-parameter groups of rotations. -/

open Approximation

private def generator (a b : V) : V →L[ℝ] V :=
  (innerSL ℝ a).smulRight b - (innerSL ℝ b).smulRight a

private lemma generator_apply (a b x : V) : generator a b x = turn a b x := by
  change ⟪a,x⟫ • b - ⟪b,x⟫ • a = _
  rw [real_inner_comm x a, real_inner_comm x b]
  rfl

private lemma skew (a b : V) (t : ℝ) : t • generator a b ∈ skewAdjoint (V →L[ℝ] V) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [neg_apply, smul_apply, generator_apply, turn, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_comm y a, real_inner_comm y b]
  ring

local instance : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _

private def rotate (a b : V) (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • generator a b),
    let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skew a b t)⟩

private lemma rotate_zero (a b x : V) : rotate a b 0 x = x := by
  change NormedSpace.exp ((0:ℝ) • generator a b) x = x
  have hz : (0:ℝ) • generator a b = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp
  rw [hz, NormedSpace.exp_zero]
  rfl

private lemma rotate_deriv (a b x : V) (t : ℝ) :
    HasDerivAt (fun r => rotate a b r x) (turn a b (rotate a b t x)) t := by
  have h := (hasDerivAt_exp_smul_const' (generator a b) t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at h
  rw [← generator_apply]
  exact h

variable {φ : Density}

private lemma cont_on_sphere (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    Continuous (fun x : Sphere => φ x) :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt.comp continuous_subtypeVal.continuousAt

private lemma cont_deriv (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    Continuous (fun x : Sphere => fderiv ℝ φ (x : V)) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h x).continuousAt_fderiv (by simp)).comp continuous_subtypeVal.continuousAt

private lemma cont_tangent (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    Continuous (tangential φ) := by
  have hg : Continuous (fun x : Sphere => gradient φ x) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (cont_deriv h)
  exact hg.sub ((hg.inner (𝕜 := ℝ) continuous_subtypeVal).smul continuous_subtypeVal)

private def angularDeriv (a b : V) (φ : Density) (x : Sphere) : ℝ :=
  fderiv ℝ φ x (turn a b x)

private lemma cont_angular (a b : V) (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    Continuous (angularDeriv a b φ) :=
  (cont_deriv h).clm_apply (show Continuous (fun x : Sphere => turn a b x) by
    unfold turn; fun_prop)

/-- Differentiate rotation invariance. Compactness gives a single
bound for the derivative along every orbit. -/
theorem integral_rotation_deriv (a b : V) (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    (∫ x : Sphere, fderiv ℝ φ x (turn a b x) ∂surf) = 0 := by
  let R (t : ℝ) := action (rotate a b t)
  let F (t : ℝ) (x : Sphere) := φ (R t x)
  let G (t : ℝ) (x : Sphere) := angularDeriv a b φ (R t x)
  have hF (t : ℝ) : Continuous (F t) := (cont_on_sphere h).comp (R t).continuous
  have hG (t : ℝ) : Continuous (G t) := (cont_angular a b h).comp (R t).continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_angular a b h).continuousOn
  have hd (x : Sphere) (t : ℝ) : HasDerivAt (fun r => F r x) (G t x) t :=
    ((h (R t x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (rotate_deriv a b x t)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := (0:ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (int_cont (hF 0)) (hG 0).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => hC (R t x) (mem_univ _))
    (integrable_const C) (Eventually.of_forall fun x t _ => hd x t)).2
  have he : (fun t => ∫ x, F t x ∂surf) =
      fun _ : ℝ => ∫ x : Sphere, φ x ∂surf :=
    funext fun t => integral_action (rotate a b t) (fun x : Sphere => φ x)
  rw [he] at ht
  have hid : G 0 = angularDeriv a b φ := by
    funext x
    exact congrArg (angularDeriv a b φ) (Subtype.ext (rotate_zero a b x))
  rw [hid] at ht
  exact ht.unique (hasDerivAt_const 0 _)

private def coordinateProduct (i : Fin 3) (φ : Density) (z : V) : ℝ :=
  innerSL ℝ (axis i) z * φ z

private lemma coordinate_smooth (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) (i : Fin 3)
    (x : Sphere) : ContDiffAt ℝ ∞ (coordinateProduct i φ) x :=
  (innerSL ℝ (axis i)).contDiff.contDiffAt.mul (h x)

private lemma angular_product (w : V) (i : Fin 3) (x : Sphere) (h : ContDiffAt ℝ ∞ φ x) :
    angularDeriv (axis i) w (coordinateProduct i φ) x =
      (x : V) i * ((x : V) i * ⟪gradient φ x, w⟫ - ⟪(x : V),w⟫ * gradient φ x i) +
      φ x * ((x : V) i * w i - ⟪(x : V),w⟫) := by
  have haa : ⟪axis i,axis i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [axis]
  unfold angularDeriv coordinateProduct
  rw [fderiv_fun_mul (innerSL ℝ (axis i)).differentiableAt
    (h.differentiableAt (by simp)), (innerSL ℝ (axis i)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, ← inner_gradient_left,
    turn, inner_sub_right, real_inner_smul_right, real_inner_comm (x : V) (axis i),
    real_inner_comm w (axis i), haa, axis_inner, mul_one]

private lemma divergence_identity (w : V) (x : Sphere) (h : ContDiffAt ℝ ∞ φ x) :
    ⟪tangential φ x,w⟫ - 2 * ⟪w,(x : V)⟫ * φ x =
      angularDeriv (axis 0) w (coordinateProduct 0 φ) x +
      angularDeriv (axis 1) w (coordinateProduct 1 φ) x +
      angularDeriv (axis 2) w (coordinateProduct 2 φ) x := by
  simp only [angular_product w _ x h, tangential, inner_sub_left, real_inner_smul_left,
    real_inner_comm (x : V) w]
  have hx := inner_sum (x : V) (x : V)
  rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow] at hx
  linarith only [congrArg (fun z => z * ⟪gradient φ x,w⟫) hx,
    congrArg (fun z => z * ⟪(x : V),w⟫) (inner_sum (gradient φ x) x),
    congrArg (fun z => z * φ x) (inner_sum x w)]

theorem integral_divergence (w : V) (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    (∫ x : Sphere, (⟪tangential φ x,w⟫ - 2 * ⟪w,(x : V)⟫ * φ x) ∂surf) = 0 := by
  let A (i : Fin 3) := angularDeriv (axis i) w (coordinateProduct i φ)
  have hi (i : Fin 3) : Integrable (A i) surf :=
    int_cont (cont_angular _ _ (coordinate_smooth h i))
  have hz (i : Fin 3) : (∫ x, A i x ∂surf) = 0 :=
    integral_rotation_deriv _ _ (coordinate_smooth h i)
  have hsum : (fun x : Sphere => ⟪tangential φ x,w⟫ - 2 * ⟪w,(x : V)⟫ * φ x) =
      A 0 + A 1 + A 2 := funext fun x => divergence_identity w x (h x)
  rw [hsum, integral_add' ((hi 0).add (hi 1)) (hi 2), integral_add' (hi 0) (hi 1),
    hz, hz, hz, add_zero, add_zero]

/-- Smooth functions near the sphere have the projected ambient
gradient as distributional gradient. -/
theorem sobolev_smooth (h : ∀ x : Sphere, ContDiffAt ℝ ∞ φ x) :
    Sobolev (fun x => φ x) (tangential φ) := by
  have hc := cont_on_sphere h
  have ht := cont_tangent h
  refine ⟨hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    Eventually.of_forall (tangent_orthogonal φ), ?_⟩
  intro w ψ hψ
  have hp : ∀ x : Sphere, ContDiffAt ℝ ∞ ψ x := fun _ => hψ.contDiffAt
  have hd := integral_divergence (φ := fun z => φ z * ψ z) w fun x => (h x).mul (hp x)
  have he (x : Sphere) :
      ⟪tangential (fun z => φ z * ψ z) x,w⟫ - 2 * ⟪w,(x : V)⟫ * (φ x * ψ x) =
        ⟪tangential φ x,w⟫ * ψ x +
        φ x * (⟪tangential ψ x,w⟫ - 2 * ⟪w,(x : V)⟫ * ψ x) := by
    simp only [tangential, inner_sub_left, real_inner_smul_left, inner_gradient_left,
      fderiv_fun_mul ((h x).differentiableAt (by simp)) ((hp x).differentiableAt (by simp)),
      add_apply, smul_apply, smul_eq_mul]
    ring
  have hi : Integrable (fun x : Sphere => ⟪tangential φ x,w⟫ * ψ x) surf :=
    int_cont ((ht.inner (𝕜 := ℝ) continuous_const).mul (cont_on_sphere hp))
  have hj : Integrable (fun x : Sphere =>
      φ x * (⟪tangential ψ x,w⟫ - 2 * ⟪w,(x : V)⟫ * ψ x)) surf :=
    int_cont (hc.mul (((cont_tangent hp).inner (𝕜 := ℝ) continuous_const).sub
      ((continuous_const.mul (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal)).mul
        (cont_on_sphere hp))))
  simp_rw [he] at hd
  rw [integral_add hi hj] at hd
  exact eq_neg_of_add_eq_zero_left hd

theorem root_sobolev (h : PositiveSphere φ) :
    Sobolev (fun x => Real.sqrt (φ x)) (tangential (fun z => Real.sqrt (φ z))) :=
  sobolev_smooth (φ := fun z => Real.sqrt (φ z)) fun x =>
    (h.1 x).sqrt (h.2 x).ne'

theorem score_smooth (h : PositiveSphere φ) :
    score (fun x => φ x) (tangential (fun z => Real.sqrt (φ z))) = logGrad φ := by
  funext x
  have hx := h.2 x
  have hd := (h.1 x).differentiableAt (by simp)
  have hcoef : (2 / Real.sqrt (φ x)) * (1 / (2 * Real.sqrt (φ x))) = (φ x)⁻¹ := by
    rw [div_mul_div_comm, mul_one, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, ← sq,
      Real.sq_sqrt hx.le]
    field_simp
  have he : (2 / Real.sqrt (φ x)) • gradient (fun z => Real.sqrt (φ z)) (x : V) =
      gradient (fun z => Real.log (φ z)) (x : V) := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left,
      fderiv_sqrt hd hx.ne', fderiv.log hd hx.ne', smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hcoef]
  unfold score tangential logGrad
  rw [tangential, ← he, smul_sub, real_inner_smul_left, smul_smul]

/-- Agreement of the extended curvature with the smooth pair integral. -/
theorem weakK_smooth (b : Kernel) (h : PositiveSphere φ) :
    weakK b (fun x => φ x) = jumpExtended b φ := by
  rw [weakK_eq (root_sobolev h), score_smooth h]
  rfl

/-- On strictly positive tests the square-root formula also agrees
with the Fisher information computed from the logarithmic gradient. -/
theorem weakI_smooth (h : PositiveSphere φ) :
    weakI (fun x => φ x) = ENNReal.ofReal (sFisher φ) := by
  rw [weakI_eq (root_sobolev h), sFisher, ← integral_const_mul, ← score_smooth h]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards with x
  have hx := h.2 x
  rw [score, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hx.le]
  field_simp
  ring

end Fisher.WeakSphere
