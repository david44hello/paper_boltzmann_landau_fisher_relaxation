-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Holder
public import Fisher.Angular
public import Fisher.Round

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.HolderLift
open Holder
open WithLp

theorem fiber_smooth {f : Density} (hf : ContDiff ℝ ∞ f) (x : V × ℝ) :
    ContDiff ℝ ∞ (fiber f x) :=
  (hf.comp (f := fun w : V => x.1 + (x.2 / 2) • w) (by fun_prop)).mul
    (hf.comp (f := fun w : V => x.1 - (x.2 / 2) • w) (by fun_prop))

theorem fiber_positive {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) : PositiveSphere (fiber f x) :=
  ⟨fun _ => (fiber_smooth hf x).contDiffAt, fun _ => mul_pos (hp _) (hp _)⟩

theorem fiber_even (f : Density) (x : V × ℝ) : EvenSphere (fiber f x) := by
  intro σ
  simp only [fiber, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- The ambient derivative in the angular variable is the relative score
multiplied by half the radius. -/
theorem gradient_log_fiber {f : Density} (hf : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (x : V × ℝ) (w : V) :
    gradient (logD (fiber f x)) w = (x.2 / 2) •
      (gradient (logD f) (x.1 + (x.2 / 2) • w) -
       gradient (logD f) (x.1 - (x.2 / 2) • w)) := by
  have hd : Differentiable ℝ (logD f) := fun v => (hf v).log (hp v).ne'
  have he : logD (fiber f x) = fun y =>
      logD f (x.1 + (x.2 / 2) • y) + logD f (x.1 - (x.2 / 2) • y) :=
    funext fun _ => Real.log_mul (hp _).ne' (hp _).ne'
  have hs := (hasFDerivAt_id (𝕜 := ℝ) w).const_smul (x.2 / 2)
  have h₁ := (hd _).hasFDerivAt.comp w (hs.const_add x.1)
  have h₂ := (hd _).hasFDerivAt.comp w (hs.const_sub x.1)
  apply ext_inner_right ℝ
  intro v
  rw [he, inner_gradient_left, real_inner_smul_left, inner_sub_left,
    inner_gradient_left, inner_gradient_left]
  refine (DFunLike.congr_fun (h₁.add h₂).fderiv v).trans ?_
  change fderiv ℝ (logD f) (x.1 + (x.2 / 2) • w) ((x.2 / 2) • v) +
    fderiv ℝ (logD f) (x.1 - (x.2 / 2) • w) (-((x.2 / 2) • v)) = _
  rw [map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem cross_sq (a b : V) :
    ‖toLp 2 (crossProduct (ofLp a) (ofLp b))‖ ^ 2 =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪b,a⟫ ^ 2 := by
  have dot (u v : V) : dotProduct (ofLp u) (ofLp v) = ⟪v,u⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
    cross_dot_cross, dot, dot, dot, dot, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm a b, sq (⟪a,b⟫)]

/-- The tangential projection and the relative cross product give the same
pointwise Fisher integrand after the change of scale. -/
theorem logGrad_fiber_sq {f : Density} (hf : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (x : V × ℝ) (σ : Sphere) :
    ‖logGrad (fiber f x) σ‖ ^ 2 = 1 / 4 * pairScoreSq f (velocityPair x.1 x.2 σ) := by
  let U := gradient (logD f)
  let z := velocityPair x.1 x.2 σ
  let d := U z.1 - U z.2
  have hv : z.1 - z.2 = x.2 • (σ : V) := by dsimp [z, velocityPair]; module
  have hg : gradient (logD (fiber f x)) σ = (x.2 / 2) • d :=
    gradient_log_fiber hf hp x σ
  change ‖tanProj σ (gradient (logD (fiber f x)) σ)‖ ^ 2 =
    1 / 4 * ‖toLp 2 (crossProduct (ofLp (z.1 - z.2)) (ofLp d))‖ ^ 2
  rw [cross_sq, hv, hg, tanProj, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sphere_unit,
    real_inner_smul_right, real_inner_smul_left]
  ring

/-- The normalized spherical Fisher information is the conditional average
of one quarter of the squared relative cross product. -/
theorem angularInfo_eq {f : Density} (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) :
    angularInfo f x = sFisher (fiber f x) / sMass (fiber f x) := by
  unfold sFisher
  simp_rw [logGrad_fiber_sq hf hp]
  rfl

end Fisher.HolderLift
