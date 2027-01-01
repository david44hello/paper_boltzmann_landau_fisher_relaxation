-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftSplit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- The round Laplacian paired with a test on the sphere. -/
def form (s F : Density) : ℝ := ∫ ξ : Sphere, s ξ * lap F ξ ∂surf

theorem form_comm (hg : SphereGreen) {s F : Density}
    (hs : ContDiff ℝ ∞ s) (hF : ContDiff ℝ ∞ F) : form s F = form F s := by
  rw [form, form, hg _ _ hs hF, hg _ _ hF hs]
  simp_rw [real_inner_comm (tangential s _)]

theorem form_int {s F : Density} (hs : ContDiff ℝ ∞ s) (hF : ContDiff ℝ ∞ F) :
    Integrable (fun ξ : Sphere => s ξ * lap F ξ) surf :=
  ((hs.continuous.mul (continuous_lap hF)).comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem form_sub {s t F : Density} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (hF : ContDiff ℝ ∞ F) : form (fun y => s y - t y) F = form s F - form t F := by
  unfold form
  rw [← integral_sub (form_int hs hF) (form_int ht hF)]
  simp_rw [sub_mul]

section SmoothFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spatial_smooth {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : E → V → G} (h : ContDiff ℝ ∞ (Function.uncurry U)) :
    ContDiff ℝ ∞ (fun z : E × V => fderiv ℝ (U z.1) z.2) := by
  have hp : ContDiff ℝ ∞ (Function.uncurry (fun z : E × V => U z.1)) :=
    h.comp (f := fun z : (E × V) × V => (z.1.1,z.2)) (by fun_prop)
  exact hp.fderiv contDiff_snd (by simp)

theorem gradient_smooth {F : E → Density} (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun x => gradient (F x)) :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (spatial_smooth h)

theorem lap_smooth {F : E → Density} (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun x => lap (F x)) := by
  have hg := gradient_smooth h
  have hd := spatial_smooth hg
  have ht (i : Fin 3) : ContDiff ℝ ∞ (fun z : E × V => tanProj z.2 (east i)) :=
    contDiff_const.sub ((contDiff_const.inner ℝ contDiff_snd).smul contDiff_snd)
  change ContDiff ℝ ∞ (fun z : E × V => ∑ i, Hess (F z.1) z.2 i i)
  refine ContDiff.sum (fun i _ => ?_)
  exact (((hd.clm_apply (ht i)).inner ℝ (ht i)).sub
    ((hg.inner ℝ contDiff_snd).mul ((ht i).inner ℝ (ht i))))

theorem family_smooth {F : E → Density} (h : ContDiff ℝ ∞ (Function.uncurry F)) (x : E) :
    ContDiff ℝ ∞ (F x) :=
  h.comp (f := fun y : V => (x,y)) (contDiff_const.prodMk contDiff_id)

theorem param_smooth {F : E → Density} (h : ContDiff ℝ ∞ (Function.uncurry F)) (v : V) :
    ContDiff ℝ ∞ (fun x => F x v) :=
  h.comp (f := fun x : E => (x,v)) (contDiff_id.prodMk contDiff_const)

theorem sphere_derivative {F : E → Density} (h : ContDiff ℝ ∞ (Function.uncurry F))
    (x : E) : HasFDerivAt (fun p => ∫ ξ : Sphere, F p ξ ∂surf)
      (∫ ξ : Sphere, fderiv ℝ (fun p => F p ξ) x ∂surf) x ∧
      Integrable (fun ξ : Sphere => fderiv ℝ (fun p => F p ξ) x) surf := by
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun z : E × V => fun p => F p z.2)) :=
    h.comp (f := fun z : (E × V) × E => (z.2,z.1.2)) (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun z : E × V => fderiv ℝ (fun p => F p z.2) z.1) :=
    ht.fderiv contDiff_fst (by simp)
  have he : Continuous (fun z : E × Sphere => (z.1,(z.2 : V))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hm : Continuous (fun z : E × Sphere => fderiv ℝ (fun p => F p z.2) z.1) :=
    hd.continuous.comp he
  constructor
  · have hc := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
      (𝕜 := ℝ) (F := fun p (ξ : Sphere) => F p ξ) (x₀ := x) (μ := surf) (u := univ)
      univ_mem (k := univ) isCompact_univ (measure_ne_top _ univ) (Subset.refl _)
      (h.continuous.comp he).continuousOn
      (fun ξ _ => ((param_smooth h ξ).differentiable (by simp)).differentiableOn)
      hm.continuousOn
    simpa only [Measure.restrict_univ] using hc
  · exact (hm.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- Differentiate the paired Laplacian using self-adjointness. At the
base point the moving test minus the frozen test is zero, so the derivative
of the moving Laplacian drops out. -/
theorem form_derivative (hg : SphereGreen) {s F : E → Density}
    (hs : ContDiff ℝ ∞ (Function.uncurry s)) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (x d : E) :
    DifferentiableAt ℝ (fun p => form (s p) (F p)) x ∧
    fderiv ℝ (fun p => form (s p) (F p)) x d =
      form (fun y => fderiv ℝ (fun p => s p y) x d) (F x) +
      form (fun y => fderiv ℝ (fun p => F p y) x d) (s x) := by
  let H : E → Density := fun p y => (s p y - s x y) * lap (F p) y
  let J : E → Density := fun p y => F p y * lap (s x) y
  have hu := family_smooth hs x
  have hH : ContDiff ℝ ∞ (Function.uncurry H) :=
    (hs.sub (hu.comp contDiff_snd)).mul (lap_smooth hF)
  have hJ : ContDiff ℝ ∞ (Function.uncurry J) :=
    hF.mul ((family_smooth (lap_smooth hs) x).comp contDiff_snd)
  have he : (fun p => form (s p) (F p)) = fun p =>
      (∫ ξ : Sphere, H p ξ ∂surf) + (∫ ξ : Sphere, J p ξ ∂surf) := by
    funext p
    change _ = form (fun y => s p y - s x y) (F p) + form (F p) (s x)
    rw [form_sub (family_smooth hs p) hu (family_smooth hF p),
      form_comm hg (family_smooth hF p) hu, sub_add_cancel]
  obtain ⟨hd, hi⟩ := sphere_derivative hH x
  obtain ⟨hd', hi'⟩ := sphere_derivative hJ x
  rw [he]
  refine ⟨(hd.add hd').differentiableAt, ?_⟩
  have hv := DFunLike.congr_fun (hd.add hd').fderiv d
  refine hv.trans ?_
  change (∫ ξ : Sphere, fderiv ℝ (fun p => H p ξ) x ∂surf) d +
    (∫ ξ : Sphere, fderiv ℝ (fun p => J p ξ) x ∂surf) d = _
  rw [ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hi']
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have h₁ := (param_smooth hs ξ).differentiable (by simp) x
    have h₂ := (param_smooth (lap_smooth hF) ξ).differentiable (by simp) x
    refine (DFunLike.congr_fun (((h₁.hasFDerivAt.sub_const (s x ξ)).mul
      h₂.hasFDerivAt).fderiv) d).trans ?_
    change (s x ξ - s x ξ) * _ + lap (F x) ξ * fderiv ℝ (fun p => s p ξ) x d = _
    rw [sub_self, zero_mul, zero_add, mul_comm]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    refine (DFunLike.congr_fun (((param_smooth hF ξ).differentiable (by simp) x).hasFDerivAt.mul_const
      (lap (s x) ξ)).fderiv d).trans ?_
    exact mul_comm _ _

end SmoothFamily

theorem form_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : SphereGreen) {s F : E → Density}
    (hs : ContDiff ℝ ∞ (Function.uncurry s)) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (x d : E) {b : Density}
    (h₁ : ∀ y, fderiv ℝ (fun p => s p y) x d = b y)
    (h₂ : ∀ y, fderiv ℝ (fun p => F p y) x d = F x y * s x y) :
    DifferentiableAt ℝ (fun p => form (s p) (F p)) x ∧
    fderiv ℝ (fun p => form (s p) (F p)) x d =
      form b (F x) + form (s x) (fun y => F x y * s x y) := by
  obtain ⟨hd,he⟩ := form_derivative hg hs hF x d
  refine ⟨hd, he.trans ?_⟩
  rw [funext h₁, funext h₂]
  have hu := family_smooth hs x
  exact congrArg (form b (F x) + ·) (form_comm hg ((family_smooth hF x).mul hu) hu)

theorem param_comp {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → Density} {p : G → E}
    (h : ContDiff ℝ ∞ (Function.uncurry F)) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (Function.uncurry fun z => F (p z)) :=
  h.comp (f := fun z : G × V => (p z.1,z.2)) ((hp.comp contDiff_fst).prodMk contDiff_snd)

end Fisher.LandauLift
