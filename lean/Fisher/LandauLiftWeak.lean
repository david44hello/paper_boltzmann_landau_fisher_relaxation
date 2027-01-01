-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftIntegrated

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

open Holder

/-- A smooth test with bounded value and first derivative. -/
structure BoundedTest (u : Density) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  value : ∀ v, ‖u v‖ ≤ K
  deriv : ∀ v, ‖fderiv ℝ u v‖ ≤ K

variable {γ C K : ℝ} {f u : Density}

theorem flux_integrable (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (bf : JetBound f C) : Integrable (Function.uncurry (flux γ f)) := by
  have hh : Measurable (Function.uncurry (flux γ f)) := by
    have hg := (smooth_gradient hf).continuous.measurable
    have hd : Measurable (fun z : V × V => z.1 - z.2) := measurable_fst.sub measurable_snd
    have hp : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
    have h := hf.continuous.measurable
    have he : Function.uncurry (flux γ f) = fun z : V × V =>
        matrix γ (z.1-z.2) (f z.2 • gradient f z.1 - f z.1 • gradient f z.2) :=
      funext fun _ => (matrix_apply _ _ _).symm
    rw [he]
    exact hp.measurable.comp (((matrix_measurable γ).comp hd).prodMk
      (((h.comp measurable_snd).smul (hg.comp measurable_fst)).sub
        ((h.comp measurable_fst).smul (hg.comp measurable_snd))))
  have hm : Measurable (fun z : V × V => current γ f z.1 z.2) := by
    have he : (fun z : V × V => current γ f z.1 z.2) =
        Function.uncurry (flux γ f) ∘ fun z : V × V => (z.1,z.1-z.2) := by
      ext z
      simp only [Function.comp_apply, Function.uncurry, current, matrix_apply,
        flux, relative, sub_sub_cancel]
    exact he.symm ▸ (hh.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd)))
  have hi : Integrable (fun z : V × V => current γ f z.1 z.2) (volume.prod volume) :=
    ((decay_integrable.const_mul (2 * C ^ 2)).mul_prod (majorant_integrable hlo hhi)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => current_bound bf γ z.1 z.2)
  have he (v z : V) : current γ f v z = flux γ f v (v-z) := by
    rw [current, matrix_apply, flux, sub_sub_cancel]
    rfl
  change Integrable _ (volume.prod volume)
  rw [integrable_prod_iff hh.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun v => ?_, ?_⟩
  · change Integrable (flux γ f v)
    rw [← integrable_comp_sub_left _ v]
    simpa only [he] using (show Integrable (fun z => current γ f v z)
      from current_integrable hlo hhi hf bf v)
  · refine hi.integral_norm_prod_left.congr (ae_of_all _ fun v => ?_)
    simp only [he, Function.uncurry]
    exact integral_sub_left_eq_self (fun w => ‖flux γ f v w‖) volume v

theorem inner_coordinates (a b : V) :
    ⟪a,b⟫ = ∑ i, ⟪a,east i⟫ * ⟪east i,b⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [east, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    dotProduct, mul_comm]

private theorem ibp (hu : BoundedTest u K) {F : V → V}
    (hF : Differentiable ℝ F) (hi : Integrable F) (hd : Integrable (fderiv ℝ F)) :
    (∫ v, u v * divV F v) = -(∫ v, ⟪gradient u v,F v⟫) := by
  have h := hu.smooth.differentiable (by simp)
  have he (i : Fin 3) : ‖east i‖ = 1 := by simp [east]
  have h₀ : Integrable (fun v => u v • F v) :=
    hi.bdd_smul K hu.smooth.continuous.aestronglyMeasurable (ae_of_all _ hu.value)
  have h₁ (i : Fin 3) : Integrable (fun v => fderiv ℝ u v (east i) • F v) := by
    have hm : Continuous (fun v => fderiv ℝ u v (east i)) :=
      (hu.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    refine hi.bdd_smul K hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    exact ((fderiv ℝ u v).le_opNorm _).trans (by rw [he, mul_one]; exact hu.deriv _)
  have h₂ (i : Fin 3) : Integrable (fun v => u v • fderiv ℝ F v (east i)) :=
    (((ContinuousLinearMap.apply ℝ V (east i)).integrable_comp hd)).bdd_smul
      K hu.smooth.continuous.aestronglyMeasurable (ae_of_all _ hu.value)
  have hA (i : Fin 3) : Integrable (fun v => ⟪east i,u v • fderiv ℝ F v (east i)⟫) :=
    (h₂ i).const_inner (east i)
  have hB (i : Fin 3) : Integrable (fun v => ⟪east i,fderiv ℝ u v (east i) • F v⟫) :=
    (h₁ i).const_inner (east i)
  have ha (v : V) : u v * divV F v =
      ∑ i, ⟪east i,u v • fderiv ℝ F v (east i)⟫ := by
    simp only [divV, Finset.mul_sum, real_inner_smul_right, real_inner_comm (east _)]
  have hb (v : V) : ⟪gradient u v,F v⟫ =
      ∑ i, ⟪east i,fderiv ℝ u v (east i) • F v⟫ := by
    rw [inner_coordinates]
    simp only [inner_gradient_left, real_inner_smul_right]
  simp_rw [ha, hb]
  rw [integral_finsetSum _ (fun i _ => hA i), integral_finsetSum _ (fun i _ => hB i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_inner (h₂ i), integral_inner (h₁ i),
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (h₁ i) (h₂ i) h₀
      (fun v _ => h v) (fun v _ => hF v), inner_neg_right]

theorem flux_swap (γ : ℝ) (f : Density) (v w : V) : flux γ f w v = -flux γ f v w := by
  have he : normal (w-v) = -normal (v-w) := by
    rw [← neg_sub v w, normal, norm_neg, smul_neg]
    rfl
  rw [flux, flux, project, project, he, norm_sub_rev w v, ← neg_sub (f w • gradient f v)]
  simp only [tanProj, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
  module

def symPair (γ : ℝ) (f u : Density) (z : V × V) : ℝ :=
  -(1/2:ℝ) * ⟪gradient u z.1 - gradient u z.2,flux γ f z.1 z.2⟫

theorem weak_pair (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (bf : JetBound f C) (hu : BoundedTest u K) :
    Integrable (symPair γ f u) ∧
      (∫ v, u v * collision γ f v) = ∫ z, symPair γ f u z := by
  have hfl := flux_integrable hlo hhi hf bf
  have hi : Integrable (averaged γ f) := hfl.integral_prod_left
  have hd : Differentiable ℝ (averaged γ f) :=
    fun v => (averaged_hasFDerivAt hlo hhi hf bf v).differentiableAt
  have hd' : Integrable (fderiv ℝ (averaged γ f)) := by
    apply (decay_integrable.const_mul (4 * C^2 * ∫ z, majorant γ z)).mono'
      (measurable_fderiv _ _).aestronglyMeasurable
    filter_upwards with v
    rw [mul_right_comm]
    exact averaged_derivative_bound hlo hhi hf bf v
  let H := fun z : V × V => ⟪gradient u z.1,flux γ f z.1 z.2⟫
  have hH : Integrable H (volume.prod volume) := by
    have hm : Measurable (fun z : V × V => gradient u z.1) :=
      (smooth_gradient hu.smooth).continuous.measurable.comp measurable_fst
    refine (hfl.norm.const_mul K).mono' (hm.aestronglyMeasurable.inner (𝕜 := ℝ)
      hfl.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hg : ‖gradient u z.1‖ ≤ K := by
      simpa only [gradient, LinearIsometryEquiv.norm_map] using hu.deriv z.1
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hs : symPair γ f u = fun z => -(1/2:ℝ) * (H z + H z.swap) := by
    funext z
    dsimp only [symPair, H, Prod.fst_swap, Prod.snd_swap]
    rw [flux_swap γ f z.1 z.2, inner_neg_right, inner_sub_left, sub_eq_add_neg]
  have hsw : Integrable (fun z => H z.swap) (volume.prod volume) := hH.swap
  rw [hs]
  refine ⟨(hH.add hsw).const_mul _, ?_⟩
  have he : (∫ z, H z) = ∫ v, ⟪gradient u v,averaged γ f v⟫ := by
    rw [show (volume : Measure (V × V)) = volume.prod volume from rfl, integral_prod H hH]
    refine integral_congr_ae (hfl.prod_right_ae.mono fun v hv => ?_)
    exact integral_inner hv (gradient u v)
  rw [collision, ibp hu hd hi hd', integral_const_mul,
    show (volume : Measure (V × V)) = volume.prod volume from rfl,
    integral_add hH hsw, integral_prod_swap]
  change _ = -(1/2:ℝ) * ((∫ z, H z) + (∫ z, H z))
  rw [he]
  ring

/-- Sum of a one-particle test over a collision pair. -/
def pairSum (u : Density) (x : V × ℝ) : Density := fun y =>
  u (x.1 + (x.2/2) • y) + u (x.1 - (x.2/2) • y)

theorem pairSum_smooth (hu : ContDiff ℝ ∞ u) (x : V × ℝ) :
    ContDiff ℝ ∞ (pairSum u x) :=
  (hu.comp (f := fun y : V => x.1 + (x.2/2) • y) (by fun_prop)).add
    (hu.comp (f := fun y : V => x.1 - (x.2/2) • y) (by fun_prop))

theorem pairSum_gradient (hu : ContDiff ℝ ∞ u) (x : V × ℝ) (y : V) :
    gradient (pairSum u x) y = (x.2/2) • (gradient u (x.1 + (x.2/2) • y) -
      gradient u (x.1 - (x.2/2) • y)) := by
  have hd := hu.differentiable (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (x.2/2)
  have h₁ := (hd _).hasFDerivAt.comp y (hs.const_add x.1)
  have h₂ := (hd _).hasFDerivAt.comp y (hs.const_sub x.1)
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left, inner_sub_left,
    inner_gradient_left, inner_gradient_left]
  refine (DFunLike.congr_fun (h₁.add h₂).fderiv w).trans ?_
  change fderiv ℝ u (x.1 + (x.2/2) • y) ((x.2/2) • w) +
    fderiv ℝ u (x.1 - (x.2/2) • y) (-((x.2/2) • w)) = _
  rw [map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem fiber_gradient (hf : ContDiff ℝ ∞ f) (x : V × ℝ) (y : V) :
    gradient (fiber f x) y = (x.2/2) •
      (f (x.1 - (x.2/2) • y) • gradient f (x.1 + (x.2/2) • y) -
       f (x.1 + (x.2/2) • y) • gradient f (x.1 - (x.2/2) • y)) := by
  have hd := hf.differentiable (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (x.2/2)
  have h₁ := (hd _).hasFDerivAt.comp y (hs.const_add x.1)
  have h₂ := (hd _).hasFDerivAt.comp y (hs.const_sub x.1)
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  refine (DFunLike.congr_fun (h₁.mul h₂).fderiv w).trans ?_
  change f (x.1 + (x.2/2) • y) * fderiv ℝ f (x.1 - (x.2/2) • y) (-((x.2/2) • w)) +
    f (x.1 - (x.2/2) • y) * fderiv ℝ f (x.1 + (x.2/2) • y) ((x.2/2) • w) = _
  rw [map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem projected_product (ξ : Sphere) (a b : V) (r : ℝ) :
    ⟪tanProj ξ (r • a), tanProj ξ (r • b)⟫ = r^2 * ⟪a,tanProj ξ b⟫ := by
  simp only [tanProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_unit, real_inner_comm b (ξ : V)]
  ring

theorem symPair_fiber (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (γ : ℝ) (x : V × ℝ) (hr : 0 < x.2) (ξ : Sphere) :
    symPair γ f u (velocityPair x.1 x.2 ξ) =
      -(2 * x.2 ^ γ) * ⟪tangential (pairSum u x) ξ,tangential (fiber f x) ξ⟫ := by
  let p := velocityPair x.1 x.2 ξ
  have hd : p.1 - p.2 = x.2 • (ξ : V) := by dsimp [p, velocityPair]; module
  have hn : ‖p.1 - p.2‖ = x.2 := by
    rw [hd, norm_smul, Real.norm_of_nonneg hr.le, sphere_unit, mul_one]
  have he : normal (p.1 - p.2) = ξ := by rw [normal, hn, hd, inv_smul_smul₀ hr.ne']
  change -(1/2:ℝ) * ⟪gradient u p.1 - gradient u p.2,flux γ f p.1 p.2⟫ =
    -(2 * x.2 ^ γ) * ⟪tanProj ξ (gradient (pairSum u x) ξ),tanProj ξ (gradient (fiber f x) ξ)⟫
  rw [pairSum_gradient hu, fiber_gradient hf, projected_product, flux, project, he, hn,
    real_inner_smul_right, Real.rpow_add hr, Real.rpow_two]
  dsimp only [p, velocityPair]
  ring

/-- Weak form in center and radius. The normalization uses probability
measure on the unit sphere and includes the radial Jacobian. -/
def weakDensity (γ : ℝ) (f u : Density) (x : V × ℝ) :=
  x.2 ^ 2 * (2 * x.2 ^ γ) *
    ∫ ξ : Sphere, pairSum u x ξ * lap (fiber f x) ξ ∂surf

theorem weak_polar (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (bf : JetBound f C) (hu : BoundedTest u K) :
    (∫ v, u v * collision γ f v) =
      4 * Real.pi * ∫ m : V, ∫ r in Ioi (0:ℝ), weakDensity γ f u (m,r) := by
  obtain ⟨hi,he⟩ := weak_pair hlo hhi hf bf hu
  rw [he, integral_polar_pair hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h (ξ : Sphere) := symPair_fiber hf hu.smooth γ (m,r) hr ξ
  dsimp only at h
  simp_rw [h]
  rw [integral_const_mul, weakDensity,
    hg _ _ (pairSum_smooth hu.smooth _) (fiber_smooth hf _)]
  dsimp only
  ring

end Fisher.LandauLift
