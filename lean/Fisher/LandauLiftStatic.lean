-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.HolderLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- Green's formula for the round Laplacian. -/
def SphereGreen : Prop :=
  ∀ u v : Density, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    (∫ ξ : Sphere, u ξ * lap v ξ ∂surf) =
      -(∫ ξ : Sphere, ⟪tangential u ξ, tangential v ξ⟫ ∂surf)

/-- Trace of the exponential chain rule on the unit sphere. -/
def SphereChain : Prop :=
  ∀ F : Density, ContDiff ℝ ∞ F → (∀ y, 0 < F y) → ∀ ξ : Sphere,
    lap F ξ = F ξ * (lap (logD F) ξ + qGrad (logD F) ξ)

theorem smooth_gradient {u : Density} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gradient u) :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (hu.fderiv_right (by simp))

theorem continuous_lap {u : Density} (hu : ContDiff ℝ ∞ u) :
    Continuous (lap u) := by
  have h := (smooth_gradient hu).continuous_fderiv (by simp)
  have hg := (smooth_gradient hu).continuous
  change Continuous (fun x => ∑ i, Hess u x i i)
  apply continuous_finsetSum
  intro i _
  unfold Hess tanProj
  clear hu
  fun_prop

theorem continuous_tangential {u : Density} (hu : ContDiff ℝ ∞ u) :
    Continuous (tangential u) := by
  have hg := (smooth_gradient hu).continuous
  unfold tangential
  fun_prop

theorem tangent_mul {u v : Density} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (ξ : Sphere) :
    tangential (fun y => u y * v y) ξ =
      u ξ • tangential v ξ + v ξ • tangential u ξ := by
  have he : gradient (fun y => u y * v y) ξ =
      u ξ • gradient v ξ + v ξ • gradient u ξ := by
    have hd := (((hu.differentiable (by simp) ξ).hasFDerivAt).mul
      (hv.differentiable (by simp) ξ).hasFDerivAt).fderiv
    change gradient (u * v) ξ = _
    unfold gradient
    rw [hd, map_add, map_smul, map_smul]
  unfold tangential
  rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  module

theorem tangent_log {F : Density} (hF : ContDiff ℝ ∞ F) (hp : ∀ y, 0 < F y)
    (ξ : Sphere) : tangential F ξ = F ξ • logGrad F ξ := by
  have he : F ξ • gradient (logD F) ξ = gradient F ξ := by
    have hd := ((hF.differentiable (by simp) ξ).hasFDerivAt.log (hp ξ).ne').fderiv
    unfold gradient logD
    rw [hd, map_smul, smul_inv_smul₀ (hp ξ).ne']
  unfold logD at he
  unfold logGrad tangential
  rw [smul_sub, smul_smul, ← real_inner_smul_left, he]

/-- The negative first variation of one squared score. For the dilation
score the extra term comes from differentiating the collision rate. -/
def scoreVariation (F s : Density) (k : ℝ) : ℝ :=
  (∫ ξ : Sphere, (s ξ * s ξ) * lap F ξ ∂surf) -
    2 * (∫ ξ : Sphere, s ξ * lap (fun y => F y * s y) ξ ∂surf) -
    2 * k * (∫ ξ : Sphere, s ξ * lap F ξ ∂surf)

theorem score_identity (hg : SphereGreen) {F s : Density}
    (hF : ContDiff ℝ ∞ F) (hs : ContDiff ℝ ∞ s) (k : ℝ) :
    scoreVariation F s k =
      ∫ ξ : Sphere, 2 * F ξ * ‖tangential s ξ‖ ^ 2 +
        2 * k * ⟪tangential s ξ, tangential F ξ⟫ ∂surf := by
  have hi {u v : Density} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      Integrable (fun ξ => ⟪tangential u ξ, tangential v ξ⟫) surf :=
    ((continuous_tangential hu).inner (𝕜 := ℝ) (continuous_tangential hv)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold scoreVariation
  rw [hg _ _ (hs.mul hs) hF, hg _ _ hs (hF.mul hs), hg _ _ hs hF,
    ← integral_neg, ← integral_neg, ← integral_neg, ← integral_const_mul, ← integral_const_mul]
  erw [
    ← integral_sub ((hi (hs.mul hs) hF).neg) ((hi hs (hF.mul hs)).neg.const_mul _),
    ← integral_sub (((hi (hs.mul hs) hF).neg).sub ((hi hs (hF.mul hs)).neg.const_mul _))
      ((hi hs hF).neg.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Pi.sub_apply, Pi.neg_apply, tangent_mul hs hs, tangent_mul hF hs, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The angular part of the negative Fisher variation, with the factor
from the pair operator and the symmetry factor both included. -/
def angularVariation (F : Density) : ℝ :=
  4 * ∫ ξ : Sphere, (2 * lap (logD F) ξ + qGrad (logD F) ξ) * lap F ξ ∂surf

theorem angular_identity (hc : SphereChain) {F : Density}
    (hF : ContDiff ℝ ∞ F) (hp : ∀ y, 0 < F y) (hr : RoundCalculus F) :
    angularVariation F = 8 * gammaTwo F := by
  have hl : ContDiff ℝ ∞ (logD F) := hF.log (fun y => (hp y).ne')
  have hL : Continuous (lap (logD F)) := continuous_lap hl
  have hQ : Continuous (qGrad (logD F)) := by
    have hd := (smooth_gradient hl).continuous
    unfold qGrad tanProj
    fun_prop
  have hi {u : Density} (hu : Continuous u) : Integrable (fun ξ : Sphere => u ξ * F ξ) surf :=
    ((hu.mul hF.continuous).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : angularVariation F = 4 * (2 * lap2 F + 3 * mixed F + quartic F) := by
    unfold angularVariation lap2 mixed quartic weighted
    congr 1
    erw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi (hL.pow 2)).const_mul _) ((hi (hL.mul hQ)).const_mul _),
      ← integral_add (((hi (hL.pow 2)).const_mul _).add ((hi (hL.mul hQ)).const_mul _))
        (hi (hQ.pow 2))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hc F hF hp ξ]
    ring
  linarith only [he, hr.bochner, hr.lap_ibp, hr.grad_ibp]

/-- A radial square in the logarithmic radius variable. -/
theorem radial_square (γ : ℝ) (X Y : V) :
    8 * ‖X‖ ^ 2 + 8 * γ * ⟪X,Y⟫ + 2 * γ ^ 2 * ‖Y‖ ^ 2 =
      2 * ‖(2 : ℝ) • X + γ • Y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem radial_bound (hg : SphereGreen) {F s : Density}
    (hF : ContDiff ℝ ∞ F) (hp : ∀ y, 0 < F y) (hs : ContDiff ℝ ∞ s) (γ : ℝ) :
    -(2 * γ ^ 2) * sFisher F ≤ 4 * scoreVariation F s γ := by
  have ht := continuous_tangential hs
  have hv := continuous_tangential hF
  have hf : PositiveSphere F := ⟨fun _ => hF.contDiffAt, fun _ => hp _⟩
  have hi : Integrable (fun ξ : Sphere => 2 * F ξ * ‖tangential s ξ‖ ^ 2 +
      2 * γ * ⟪tangential s ξ, tangential F ξ⟫) surf := by
    have hc := hF.continuous
    exact ((((continuous_const.mul (hc.comp continuous_subtypeVal)).mul (ht.norm.pow 2)).add
      (continuous_const.mul (ht.inner (𝕜 := ℝ) hv)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [score_identity hg hF hs, sFisher, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (((sphere_integrable hf).1).const_mul _) (hi.const_mul _) ?_
  intro ξ
  dsimp only
  rw [tangent_log hF hp ξ, real_inner_smul_right]
  have hb := radial_square γ (tangential s ξ) (logGrad F ξ)
  have h := mul_nonneg (hp ξ).le (show 0 ≤ 8 * ‖tangential s ξ‖ ^ 2 +
      8 * γ * ⟪tangential s ξ,logGrad F ξ⟫ + 2 * γ ^ 2 * ‖logGrad F ξ‖ ^ 2 by
    rw [hb]
    positivity)
  linarith only [h]

/-- The derivative of log F under a dilation of the relative velocity. -/
def dilation (F : Density) : Density := fun ξ => ⟪gradient (logD F) ξ, ξ⟫

/-- The three derivatives of log F under joint translations. -/
def center (g : Density) (x : V × ℝ) (i : Fin 3) : Density := fun ξ =>
  ⟪gradient (logD g) (x.1 + (x.2 / 2) • ξ) +
    gradient (logD g) (x.1 - (x.2 / 2) • ξ), east i⟫

/-- Negative Fisher variation in polar coordinates, including the radial
Jacobian but with the area of the unit sphere factored out. -/
def production (γ : ℝ) (g : Density) (x : V × ℝ) : ℝ :=
  let F := fiber g x
  x.2 ^ (γ - 2) * ((x.2 ^ 2 * ∑ i, scoreVariation F (center g x i) 0) +
    4 * scoreVariation F (dilation F) γ + angularVariation F) * x.2 ^ 2

theorem defect_nonneg (hΓ : GammaTwoBound) {γ : ℝ} (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    {F : Density} (hF : PositiveSphere F) (he : EvenSphere F) :
    0 ≤ landauDefect γ F := by
  have hm := sMass_positive hF
  have hi := sFisher_nonneg hF
  have h : 0 ≤ 40 - 2 * γ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ γ + 3 by linarith) (show 0 ≤ 3 - γ by linarith)]
  exact le_trans (by positivity) (landau_sphere hΓ hF he γ)

theorem production_bound (hg : SphereGreen) (hc : SphereChain)
    (hr : ∀ F, PositiveSphere F → EvenSphere F → RoundCalculus F)
    {g : Density} (hd : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    (γ : ℝ) (x : V × ℝ) (hx : 0 < x.2) :
    raw γ (landauDefect γ) g x ≤ production γ g x := by
  let F := fiber g x
  have hF : ContDiff ℝ ∞ F := fiber_smooth hd x
  have hFp : ∀ y, 0 < F y := fun y => mul_pos (hp _) (hp _)
  have hm (i : Fin 3) : ContDiff ℝ ∞ (center g x i) := by
    have hl := smooth_gradient (show ContDiff ℝ ∞ (logD g) from hd.log (fun y => (hp y).ne'))
    exact ((hl.comp (f := fun y : V => x.1 + (x.2 / 2) • y) (by fun_prop)).add
      (hl.comp (f := fun y : V => x.1 - (x.2 / 2) • y) (by fun_prop))).inner ℝ contDiff_const
  have hz : 0 ≤ x.2 ^ 2 * ∑ i, scoreVariation F (center g x i) 0 := by
    apply mul_nonneg (sq_nonneg _)
    refine Finset.sum_nonneg fun i _ => ?_
    rw [score_identity hg hF (hm i)]
    refine integral_nonneg fun ξ => ?_
    simp only [mul_zero, zero_mul, add_zero]
    exact mul_nonneg (by have := hFp ξ; positivity) (sq_nonneg _)
  have hs : ContDiff ℝ ∞ (dilation F) := by
    have hl := smooth_gradient (show ContDiff ℝ ∞ (logD F) from hF.log (fun y => (hFp y).ne'))
    exact hl.inner ℝ contDiff_id
  have ha := angular_identity hc hF hFp (hr F (fiber_positive hd hp x) (fiber_even g x))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg hx.le _)) (sq_nonneg _)
  change 8 * gammaTwo F - 2 * γ ^ 2 * sFisher F ≤
    x.2 ^ 2 * (∑ i, scoreVariation F (center g x i) 0) +
      4 * scoreVariation F (dilation F) γ + angularVariation F
  linarith only [hz, ha, radial_bound hg hF hFp hs γ]

theorem gradient_factor {F : Density} (hF : ContDiff ℝ ∞ F) (hp : ∀ v, 0 < F v) :
    gradient F = F • gradient (logD F) := by
  funext v
  have hd := ((hF.differentiable (by simp) v).hasFDerivAt.log (hp v).ne').fderiv
  change gradient F v = F v • gradient (logD F) v
  unfold gradient logD
  rw [hd, map_smul, smul_inv_smul₀ (hp v).ne']

theorem hess_factor {F : Density} (hF : ContDiff ℝ ∞ F) (hp : ∀ v, 0 < F v)
    (x : V) (i j : Fin 3) :
    Hess F x i j = F x * (Hess (logD F) x i j +
      (tanProj x (gradient (logD F) x)) i * (tanProj x (gradient (logD F) x)) j) := by
  have hl : ContDiff ℝ ∞ (logD F) := hF.log (fun v => (hp v).ne')
  have hd := ((hF.differentiable (by simp) x).hasFDerivAt.smul
    ((smooth_gradient hl).differentiable (by simp) x).hasFDerivAt).fderiv
  have hproj (u : V) (k : Fin 3) : ⟪u, tanProj x (east k)⟫ = (tanProj x u) k := by
    have he (v : V) : ⟪v, east k⟫ = v k := by
      simp [east, EuclideanSpace.inner_single_right]
    rw [← he, tanProj, inner_sub_right, real_inner_smul_right, tanProj, inner_sub_left,
      real_inner_smul_left, real_inner_comm (east k) x, mul_comm ⟪east k,x⟫]
  have he (u : V) : fderiv ℝ (gradient F) x u =
      F x • fderiv ℝ (gradient (logD F)) x u +
      ⟪gradient F x, u⟫ • gradient (logD F) x := by
    rw [inner_gradient_left, gradient_factor hF hp, hd]
    rfl
  have hv : gradient F x = F x • gradient (logD F) x :=
    congrFun (gradient_factor hF hp) x
  dsimp only [Hess]
  rw [he, hv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, hproj (gradient (logD F) x),
    hproj (gradient (logD F) x)]
  ring

theorem sphere_chain : SphereChain := by
  intro F hF hp ξ
  unfold lap qGrad
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hess_factor hF hp, sq]

end Fisher.LandauLift
