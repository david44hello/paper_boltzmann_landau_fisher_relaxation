-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftDirections

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

private theorem form_sum {F s t : Density} (hF : ContDiff ℝ ∞ F)
    (hs : Continuous s) (ht : Continuous t) (a : ℝ) :
    form (fun y => a * s y + t y) F = a * form s F + form t F := by
  have hi {u : Density} (hu : Continuous u) :
      Integrable (fun ξ : Sphere => u ξ * lap F ξ) surf :=
    ((hu.mul (continuous_lap hF)).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold form
  rw [← integral_const_mul, ← integral_add ((hi hs).const_mul a) (hi ht)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  ring

private theorem form_scale (s F : Density) (a : ℝ) :
    form (fun y => a * s y) F = a * form s F := by
  unfold form
  simp_rw [mul_assoc]
  rw [integral_const_mul]

private theorem form_finite {F : Density} (hF : ContDiff ℝ ∞ F)
    (u : Fin 3 → Density) (hu : ∀ i, Continuous (u i)) :
    form (fun y => ∑ i, u i y) F = ∑ i, form (u i) F := by
  unfold form
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ =>
    (((hu i).mul (continuous_lap hF)).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (.of_compactSpace _)

variable {f : Density}

theorem centerDeriv_continuous (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (i : Fin 3) : Continuous (centerDeriv f x i) := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  have hg := (smooth_gradient hl).fderiv_right (m := ∞) (by simp)
  exact (pairSum_smooth ((hg.clm_apply contDiff_const).inner ℝ contDiff_const) x).continuous

theorem dilationDeriv_continuous (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) : Continuous (dilationDeriv (fiber f x)) := by
  have hl : ContDiff ℝ ∞ (logD (fiber f x)) :=
    (fiber_smooth hf x).log fun _ => (mul_pos (hp _) (hp _)).ne'
  have hg := (smooth_gradient hl).continuous_fderiv (by simp)
  exact ((hg.clm_apply continuous_id).inner (𝕜 := ℝ) continuous_id).add
    (family_smooth (smooth_dilation hf hp) x).continuous

/-- The Cartesian test against the angular Laplacian, before the two
integrations by parts in the unbounded variables. -/
theorem weak_split (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (x : V × ℝ) :
    let F := fiber f x
    let s := dilation F
    2 * x.2 ^ 2 * form (pairSum (test f) x) F =
      x.2 ^ 2 * (∑ i, (2 * form (centerDeriv f x i) F +
        form (fun y => center f x i y * center f x i y) F)) +
      4 * (2 * form (dilationDeriv F) F + (2 * form s F + form (fun y => s y * s y) F)) +
      angularVariation F := by
  let F := fiber f x
  let s := dilation F
  let U := fun i y => 2 * centerDeriv f x i y + center f x i y * center f x i y
  let R := fun y => 2 * dilationDeriv F y + (2 * s y + s y * s y)
  let L := fun y => 2 * lap (logD F) y + qGrad (logD F) y
  have hF := fiber_smooth hf x
  have hl : ContDiff ℝ ∞ (logD F) := hF.log fun _ => (mul_pos (hp _) (hp _)).ne'
  have hq : Continuous (qGrad (logD F)) := by
    have hg := (smooth_gradient hl).continuous
    exact (hg.sub ((hg.inner (𝕜 := ℝ) continuous_id).smul continuous_id)).norm.pow 2
  have hL : Continuous L := (continuous_const.mul (continuous_lap hl)).add hq
  have hs : Continuous s := (family_smooth (smooth_dilation hf hp) x).continuous
  have hd := dilationDeriv_continuous hf hp x
  have hR : Continuous R :=
    (continuous_const.mul hd).add ((continuous_const.mul hs).add (hs.mul hs))
  have hC (i : Fin 3) := (family_smooth (smooth_center hf hp i) x).continuous
  have hU (i : Fin 3) : Continuous (U i) :=
    (continuous_const.mul (centerDeriv_continuous hf hp x i)).add ((hC i).mul (hC i))
  have hsum : Continuous (fun y => ∑ i, U i y) := continuous_finsetSum _ (fun i _ => hU i)
  have he : 2 * x.2 ^ 2 * form (pairSum (test f) x) F =
      form (fun y => x.2 ^ 2 * (∑ i, U i y) + (4 * R y + 4 * L y)) F := by
    rw [← form_scale]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    exact congrArg (· * lap F ξ) (by
      dsimp only [U,R,L,s,F]
      simpa only [sq, add_assoc] using test_split hf hp x ξ)
  have h₁ (i : Fin 3) : form (U i) F = 2 * form (centerDeriv f x i) F +
      form (fun y => center f x i y * center f x i y) F :=
    form_sum hF (centerDeriv_continuous hf hp x i) ((hC i).mul (hC i)) 2
  have h₂ : form R F =
      2 * form (dilationDeriv F) F + (2 * form s F + form (fun y => s y * s y) F) := by
    exact (form_sum hF hd ((continuous_const.mul hs).add (hs.mul hs)) 2).trans
      (congrArg (_ + ·) (form_sum hF hs (hs.mul hs) 2))
  have h₃ : 4 * form L F = angularVariation F := rfl
  dsimp only
  have h4 : Continuous (fun y => 4 * L y) := continuous_const.mul hL
  have hRL : Continuous (fun y => 4 * R y + 4 * L y) := (continuous_const.mul hR).add h4
  have hF' : ContDiff ℝ ∞ F := hF
  rw [he, form_sum hF' hsum hRL, form_finite hF' U hU, form_sum hF' hR h4, form_scale, h₂, h₃]
  simp_rw [h₁]
  rw [add_assoc]

/-- The center and radius boundary terms. -/
def centerFlux (γ : ℝ) (f : Density) (i : Fin 3) (x : V × ℝ) :=
  x.2 ^ γ * x.2 ^ 2 * form (center f x i) (fiber f x)

def radiusFlux (γ : ℝ) (f : Density) (x : V × ℝ) :=
  x.2 ^ (γ + 1) * form (dilation (fiber f x)) (fiber f x)

def centerDiv (γ : ℝ) (f : Density) (i : Fin 3) (x : V × ℝ) :=
  fderiv ℝ (fun m => centerFlux γ f i (m,x.2)) x.1 (east i)

def radiusDiv (γ : ℝ) (f : Density) (x : V × ℝ) :=
  deriv (fun r => radiusFlux γ f (x.1,r)) x.2

theorem center_flux_deriv (hg : SphereGreen) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) (γ : ℝ) (x : V × ℝ) (i : Fin 3) :
    let F := fiber f x
    let s := center f x i
    DifferentiableAt ℝ (fun m => centerFlux γ f i (m,x.2)) x.1 ∧
    centerDiv γ f i x = x.2 ^ γ * x.2 ^ 2 *
      (form (centerDeriv f x i) F + form s (fun y => F y * s y)) := by
  obtain ⟨hd,he⟩ := center_form hg hf hp x i
  have h := hd.hasFDerivAt.const_mul (x.2 ^ γ * x.2 ^ 2)
  exact ⟨h.differentiableAt, (DFunLike.congr_fun h.fderiv (east i)).trans (congrArg (_ * ·) he)⟩

theorem radius_flux_deriv (hg : SphereGreen) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) (γ : ℝ) (x : V × ℝ) (hr : 0 < x.2) :
    let F := fiber f x
    let s := dilation F
    DifferentiableAt ℝ (fun r => radiusFlux γ f (x.1,r)) x.2 ∧
    radiusDiv γ f x = x.2 ^ γ *
      ((γ+1) * form s F + (form (dilationDeriv F) F + form s (fun y => F y * s y))) := by
  obtain ⟨hd,he⟩ := radius_form hg hf hp x hr
  have ht := ((hasDerivAt_id' x.2).rpow_const (p := γ+1) (Or.inl hr.ne')).mul hd.hasDerivAt
  refine ⟨ht.differentiableAt, ht.deriv.trans ?_⟩
  rw [← he, add_sub_cancel_right, Real.rpow_add hr γ 1, Real.rpow_one]
  ring

theorem scoreVariation_eq (F s : Density) (γ : ℝ) :
    scoreVariation F s γ = form (fun y => s y * s y) F -
      2 * form s (fun y => F y * s y) - 2 * γ * form s F := rfl

private theorem center_balance (hg : SphereGreen) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) (γ : ℝ) (x : V × ℝ) :
    let F := fiber f x
    x.2 ^ γ * x.2 ^ 2 * (∑ i, (2 * form (centerDeriv f x i) F +
        form (fun y => center f x i y * center f x i y) F)) =
      x.2 ^ γ * x.2 ^ 2 * (∑ i, scoreVariation F (center f x i) 0) +
        2 * ∑ i, centerDiv γ f i x := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(center_flux_deriv hg hf hp γ x i).2, scoreVariation_eq]
  ring

/-- Local balance after integrating in the angular variable. Both
boundary terms are derivatives of explicit one-dimensional pairings. -/
theorem polar_balance (hg : SphereGreen) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) (γ : ℝ) (x : V × ℝ) (hr : 0 < x.2) :
    weakDensity γ f (test f) x = production γ f x +
      2 * (∑ i, centerDiv γ f i x) + 8 * radiusDiv γ f x := by
  have hrp : x.2 ^ (γ-2) * x.2 ^ 2 = x.2 ^ γ := by
    rw [← Real.rpow_two, ← Real.rpow_add hr, sub_add_cancel]
  have he : production γ f x = x.2 ^ γ *
      (x.2 ^ 2 * (∑ i, scoreVariation (fiber f x) (center f x i) 0) +
      4 * scoreVariation (fiber f x) (dilation (fiber f x)) γ + angularVariation (fiber f x)) := by
    unfold production
    dsimp only
    rw [mul_right_comm, hrp]
  have h₁ := center_balance hg hf hp γ x
  have h₂ := congrArg (x.2 ^ γ * ·) (weak_split hf hp x)
  have h₃ := (radius_flux_deriv hg hf hp γ x hr).2
  have h₄ : weakDensity γ f (test f) x =
      x.2 ^ γ * (2 * x.2 ^ 2 * form (pairSum (test f) x) (fiber f x)) := by
    unfold weakDensity form
    ring
  rw [h₄, he, h₃, scoreVariation_eq _ _ γ]
  dsimp only at h₁ h₂
  linarith only [h₁,h₂]

end Fisher.LandauLift
