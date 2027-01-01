-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftForm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

variable {f : Density}

theorem smooth_fiber (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (fiber f)) :=
  (hf.comp (f := fun z : (V × ℝ) × V => z.1.1 + (z.1.2 / 2) • z.2) (by fun_prop)).mul
    (hf.comp (f := fun z : (V × ℝ) × V => z.1.1 - (z.1.2 / 2) • z.2) (by fun_prop))

theorem smooth_center (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry fun x => center f x i) := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  have hg := smooth_gradient hl
  exact ((hg.comp (f := fun z : (V × ℝ) × V => z.1.1 + (z.1.2 / 2) • z.2) (by fun_prop)).add
    (hg.comp (f := fun z : (V × ℝ) × V => z.1.1 - (z.1.2 / 2) • z.2) (by fun_prop))).inner
      ℝ contDiff_const

theorem smooth_dilation (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    ContDiff ℝ ∞ (Function.uncurry fun x => dilation (fiber f x)) := by
  have he : ContDiff ℝ ∞ (Function.uncurry fun x => logD (fiber f x)) :=
    (smooth_fiber hf).log fun _ => (mul_pos (hp _) (hp _)).ne'
  exact (gradient_smooth he).inner ℝ contDiff_snd

theorem center_derivative (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (i : Fin 3) (y : V) :
    fderiv ℝ (fun m => center f (m,x.2) i y) x.1 (east i) = centerDeriv f x i y := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  have hg := (smooth_gradient hl).differentiable (by simp)
  let p := (x.2 / 2) • y
  let U := gradient (logD f)
  have h₁ := (hg (x.1+p)).hasFDerivAt.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).add_const p)
  have h₂ := (hg (x.1-p)).hasFDerivAt.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).sub_const p)
  have hd : HasFDerivAt (fun m => U (m+p) + U (m-p))
      (fderiv ℝ U (x.1+p) + fderiv ℝ U (x.1-p)) x.1 := h₁.add h₂
  unfold center
  erw [fderiv_inner_apply ℝ hd.differentiableAt (differentiableAt_const (east i)),
    hd.fderiv]
  simp [centerDeriv, pairSum, inner_add_left, U, p]

theorem fiber_center_derivative (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (i : Fin 3) (y : V) :
    fderiv ℝ (fun m => fiber f (m,x.2) y) x.1 (east i) = fiber f x y * center f x i y := by
  let p := (x.2 / 2) • y
  have hd := hf.differentiable (by simp)
  have h₁ := (hd (x.1+p)).hasFDerivAt.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).add_const p)
  have h₂ := (hd (x.1-p)).hasFDerivAt.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).sub_const p)
  refine (DFunLike.congr_fun (h₁.mul h₂).fderiv (east i)).trans ?_
  change f (x.1+p) * fderiv ℝ f (x.1-p) (east i) + f (x.1-p) * fderiv ℝ f (x.1+p) (east i) =
    f (x.1+p) * f (x.1-p) * ⟪gradient (logD f) (x.1+p) + gradient (logD f) (x.1-p),east i⟫
  have he (v : V) : gradient f v = f v • gradient (logD f) v := congrFun (gradient_factor hf hp) v
  rw [← inner_gradient_left, ← inner_gradient_left, he, he, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem center_form (hg : SphereGreen) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (i : Fin 3) :
    let s := center f x i
    let F := fiber f x
    let G := fun m => form (center f (m,x.2) i) (fiber f (m,x.2))
    DifferentiableAt ℝ G x.1 ∧ fderiv ℝ G x.1 (east i) =
      form (centerDeriv f x i) F + form s (fun y => F y * s y) := by
  have he : ContDiff ℝ ∞ (fun m : V => (m,x.2)) := contDiff_id.prodMk contDiff_const
  exact form_direction hg (param_comp (smooth_center hf hp i) he)
    (param_comp (smooth_fiber hf) he) x.1 (east i) (b := centerDeriv f x i)
    (center_derivative hf hp x i) (fiber_center_derivative hf hp x i)

theorem rescale_derivative {S : ℝ → Density} {r : ℝ} (hr : 0 < r) (y : V)
    (he : ∀ t : ℝ, S t y = S r ((t/r) • y)) (hs : Differentiable ℝ (S r)) :
    fderiv ℝ (fun t => S t y) r r = fderiv ℝ (S r) y y := by
  have hd := (((hasDerivAt_id' r).div_const r).smul_const y).hasFDerivAt
  rw [funext he]
  have hv := DFunLike.congr_fun (((hs _).hasFDerivAt.comp r hd).fderiv) r
  refine hv.trans ?_
  change fderiv ℝ (S r) ((r/r) • y) (r • ((1/r) • y)) = _
  rw [div_self hr.ne', one_smul, smul_smul, mul_one_div, div_self hr.ne', one_smul]

theorem fiber_radius_derivative (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (hr : 0 < x.2) (y : V) :
    fderiv ℝ (fun t => fiber f (x.1,t) y) x.2 x.2 =
      fiber f x y * dilation (fiber f x) y := by
  have he (t : ℝ) : fiber f (x.1,t) y = fiber f x ((t/x.2) • y) := by
    simp only [fiber, smul_smul, show x.2 / 2 * (t/x.2) = t/2 by field_simp]
  have hF := fiber_smooth hf x
  have hu : gradient (fiber f x) y = fiber f x y • gradient (logD (fiber f x)) y :=
    congrFun (gradient_factor hF (fun _ => mul_pos (hp _) (hp _))) y
  rw [rescale_derivative (S := fun t => fiber f (x.1,t)) hr y he (hF.differentiable (by simp)),
    ← inner_gradient_left, hu, real_inner_smul_left]
  rfl

theorem dilation_derivative (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (hr : 0 < x.2) (y : V) :
    fderiv ℝ (fun t => dilation (fiber f (x.1,t)) y) x.2 x.2 =
      dilationDeriv (fiber f x) y := by
  have he (t : ℝ) : dilation (fiber f (x.1,t)) y = dilation (fiber f x) ((t/x.2) • y) := by
    simp only [dilation, gradient_log_fiber (hf.differentiable (by simp)) hp,
      smul_smul, show x.2 / 2 * (t/x.2) = t/2 by field_simp,
      real_inner_smul_right, real_inner_smul_left]
    field_simp
  have hl : ContDiff ℝ ∞ (logD (fiber f x)) :=
    (fiber_smooth hf x).log (fun _ => (mul_pos (hp _) (hp _)).ne')
  have hd := (family_smooth (smooth_dilation hf hp) x).differentiable (by simp)
  rw [rescale_derivative (S := fun t => dilation (fiber f (x.1,t))) hr y he hd]
  change fderiv ℝ (fun w : V => ⟪gradient (logD (fiber f x)) w,w⟫) y y = _
  erw [fderiv_inner_apply ℝ ((smooth_gradient hl).differentiable (by simp) y) differentiableAt_id,
    fderiv_id, add_comm]
  rfl

theorem radius_form (hg : SphereGreen) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (hr : 0 < x.2) :
    let s := dilation (fiber f x)
    let F := fiber f x
    let G := fun r => form (dilation (fiber f (x.1,r))) (fiber f (x.1,r))
    DifferentiableAt ℝ G x.2 ∧ x.2 * deriv G x.2 =
      form (dilationDeriv F) F + form s (fun y => F y * s y) := by
  have he : ContDiff ℝ ∞ (fun r : ℝ => (x.1,r)) := contDiff_const.prodMk contDiff_id
  have h := form_direction hg (param_comp (smooth_dilation hf hp) he)
    (param_comp (smooth_fiber hf) he) x.2 x.2 (b := dilationDeriv (fiber f x))
    (dilation_derivative hf hp x hr) (fiber_radius_derivative hf hp x hr)
  refine ⟨h.1, ?_⟩
  rw [fderiv_eq_smul_deriv] at h
  exact h.2

end Fisher.LandauLift
