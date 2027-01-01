-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

theorem basis_sum (v : V) : ∑ i, ⟪east i,v⟫ • east i = v := by
  apply ext_inner_right ℝ
  intro u
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [inner_coordinates v u]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (east i) v]

theorem sum_sq (v : V) : ∑ i, ⟪east i,v⟫ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coordinates]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (east i) v]

theorem trace_projection (L : V →L[ℝ] V) (ξ : Sphere) :
    ∑ i, ⟪L (tanProj ξ (east i)),tanProj ξ (east i)⟫ =
      (∑ i, ⟪L (east i),east i⟫) - ⟪L ξ,(ξ:V)⟫ := by
  have he : ∑ i, ⟪east i,(ξ:V)⟫ * ⟪L (east i),(ξ:V)⟫ = ⟪L ξ,(ξ:V)⟫ := by
    simp_rw [← real_inner_smul_left, ← map_smul]
    rw [← sum_inner, ← map_sum, basis_sum]
  have he' : ∑ i, ⟪east i,(ξ:V)⟫ * ⟪L ξ,east i⟫ = ⟪L ξ,(ξ:V)⟫ := by
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum, basis_sum]
  have h (i : Fin 3) : ⟪L (tanProj ξ (east i)),tanProj ξ (east i)⟫ =
      ⟪L (east i),east i⟫ - ⟪east i,(ξ:V)⟫ * ⟪L (east i),(ξ:V)⟫ -
      ⟪east i,(ξ:V)⟫ * ⟪L ξ,east i⟫ + ⟪east i,(ξ:V)⟫ ^ 2 * ⟪L ξ,(ξ:V)⟫ := by
    simp only [tanProj, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    he, he', ← Finset.sum_mul, sum_sq, sphere_unit]
  ring

/-- The radial correction in the ambient trace is twice the normal derivative. -/
theorem lap_decomposition (u : Density) (ξ : Sphere) :
    lap u ξ = divV (gradient u) ξ - ⟪fderiv ℝ (gradient u) ξ ξ,(ξ:V)⟫ -
      2 * ⟪gradient u ξ,(ξ:V)⟫ := by
  have he : ∑ i, ⟪tanProj ξ (east i),tanProj ξ (east i)⟫ = 2 := by
    have h := trace_projection (ContinuousLinearMap.id ℝ V) ξ
    have he (i : Fin 3) : ‖east i‖ = 1 := by simp [east]
    simpa [real_inner_self_eq_norm_sq, he, sphere_unit, show (3:ℝ) - 1 = 2 by norm_num] using h
  simp only [lap, Hess, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [trace_projection, he, mul_comm (2:ℝ)]
  rfl

theorem projected_norm (x : Sphere) (v : V) :
    ‖tanProj x v‖ ^ 2 + ⟪v,(x:V)⟫ ^ 2 = ‖v‖ ^ 2 := by
  rw [tanProj, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, sphere_unit]
  ring

variable {f : Density}

theorem div_gradient {u : Density} (hu : ContDiff ℝ ∞ u) (v : V) :
    divV (gradient u) v = ∑ i, fderiv ℝ (fderiv ℝ u) v (east i) (east i) := by
  have hd := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v).hasFDerivAt
  have he : fderiv ℝ (gradient u) v =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) v) :=
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      v hd).fderiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he]
  change ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ u) v (east i)),east i⟫ = _
  exact (DFunLike.congr_fun ((InnerProductSpace.toDual ℝ V).apply_symm_apply _) (east i))

theorem test_formula (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (v : V) :
    -firstVariation f v = 2 * divV (gradient (logD f)) v + ‖gradient (logD f) v‖ ^ 2 := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log (fun y => (hp y).ne')
  have hg := (smooth_gradient hl).differentiable (by simp)
  have he := ((hf.differentiable (by simp) v).hasFDerivAt.smul (hg v).hasFDerivAt).fderiv
  have h := congrFun (gradient_factor hf hp) v
  change gradient f v = f v • gradient (logD f) v at h
  have hL : divV (gradient f) v =
      f v * (divV (gradient (logD f)) v + ‖gradient (logD f) v‖ ^ 2) := by
    unfold divV
    rw [← sum_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : fderiv ℝ (gradient f) v (east i) =
        f v • fderiv ℝ (gradient (logD f)) v (east i) +
        ⟪gradient f v,east i⟫ • gradient (logD f) v := by
      rw [inner_gradient_left, gradient_factor hf hp, he]
      rfl
    rw [hd, h, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (east i) (gradient (logD f) v)]
    ring
  have hn : ‖fderiv ℝ f v‖ = ‖gradient f v‖ := by simp only [gradient, LinearIsometryEquiv.norm_map]
  rw [firstVariation, ← div_gradient hf, hL, hn, h, norm_smul, Real.norm_of_nonneg (hp v).le]
  have := hp v
  field_simp
  ring

theorem pairSum_trace {u : Density} (hu : ContDiff ℝ ∞ u) (x : V × ℝ) (y : V) :
    divV (gradient (pairSum u x)) y =
      (x.2 / 2) ^ 2 * pairSum (divV (gradient u)) x y := by
  have hg := (smooth_gradient hu).differentiable (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (x.2/2)
  have h₁ := (hg _).hasFDerivAt.comp y (hs.const_add x.1)
  have h₂ := (hg _).hasFDerivAt.comp y (hs.const_sub x.1)
  let p := x.1 + (x.2/2) • y
  let q := x.1 - (x.2/2) • y
  have h (w : V) : fderiv ℝ (gradient (pairSum u x)) y w =
      (x.2/2) • (fderiv ℝ (gradient u) p ((x.2/2) • w) -
        fderiv ℝ (gradient u) q (-((x.2/2) • w))) := by
    rw [funext (pairSum_gradient hu x)]
    exact DFunLike.congr_fun ((h₁.sub h₂).const_smul (x.2/2)).fderiv w
  change divV (gradient (pairSum u x)) y =
    (x.2/2)^2 * (divV (gradient u) p + divV (gradient u) q)
  unfold divV
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, map_neg, map_smul, map_smul, real_inner_smul_left, inner_sub_left,
    inner_neg_left, real_inner_smul_left, real_inner_smul_left]
  dsimp only [p,q]
  ring

/-- The derivative of the dilation score along log radius. -/
def dilationDeriv (F : Density) : Density := fun y =>
  ⟪fderiv ℝ (gradient (logD F)) y y,y⟫ + dilation F y

/-- Diagonal entries of the Hessian of the logarithm in the center. -/
def centerDeriv (f : Density) (x : V × ℝ) (i : Fin 3) : Density :=
  pairSum (fun v => ⟪fderiv ℝ (gradient (logD f)) v (east i),east i⟫) x

def test (f : Density) : Density := fun v => -firstVariation f v

theorem log_fiber (hp : ∀ v, 0 < f v) (x : V × ℝ) :
    logD (fiber f x) = pairSum (logD f) x :=
  funext fun _ => Real.log_mul (hp _).ne' (hp _).ne'

theorem center_trace (f : Density) (x : V × ℝ) (y : V) :
    ∑ i, centerDeriv f x i y = pairSum (divV (gradient (logD f))) x y := by
  simp only [centerDeriv, pairSum, divV, Finset.sum_add_distrib]

theorem center_norm (f : Density) (x : V × ℝ) (y : V) :
    ∑ i, center f x i y ^ 2 =
      ‖gradient (logD f) (x.1 + (x.2/2) • y) + gradient (logD f) (x.1 - (x.2/2) • y)‖^2 := by
  rw [← sum_sq]
  exact Finset.sum_congr rfl fun i _ => by unfold center; rw [real_inner_comm]

theorem angular_energy (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (ξ : Sphere) :
    let F := fiber f x
    qGrad (logD F) ξ + dilation F ξ ^ 2 = (x.2/2)^2 *
      ‖gradient (logD f) (x.1 + (x.2/2) • (ξ:V)) -
        gradient (logD f) (x.1 - (x.2/2) • (ξ:V))‖^2 := by
  dsimp only [qGrad, dilation]
  rw [projected_norm, gradient_log_fiber (hf.differentiable (by simp)) hp,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem angular_trace (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (ξ : Sphere) :
    let F := fiber f x
    lap (logD F) ξ + dilationDeriv F ξ + dilation F ξ =
      (x.2/2)^2 * ∑ i, centerDeriv f x i ξ := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  dsimp only [dilationDeriv, dilation]
  rw [lap_decomposition, log_fiber hp, pairSum_trace hl, center_trace]
  ring

/-- Pointwise decomposition before integrating by parts. Multiplication
by the squared radius avoids divisions at the origin. -/
theorem test_split (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (ξ : Sphere) :
    let F := fiber f x
    2 * x.2 ^ 2 * pairSum (test f) x ξ =
      x.2 ^ 2 * (∑ i, (2 * centerDeriv f x i ξ + center f x i ξ ^ 2)) +
        4 * (2 * dilationDeriv F ξ + 2 * dilation F ξ + dilation F ξ ^ 2) +
        4 * (2 * lap (logD F) ξ + qGrad (logD F) ξ) := by
  have h₁ := angular_trace hf hp x ξ
  have h₂ := angular_energy hf hp x ξ
  dsimp only at h₁ h₂ ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, center_trace, center_norm,
    norm_add_sq_real]
  rw [norm_sub_sq_real] at h₂
  rw [center_trace] at h₁
  simp only [pairSum, test, test_formula hf hp] at h₁ ⊢
  linarith only [h₁, h₂]

end Fisher.LandauLift
