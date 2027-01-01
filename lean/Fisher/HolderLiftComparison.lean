-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HolderLiftMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.HolderLift
open Holder

/-- A radial weight times a function of the normalized angular information. -/
def radial (γ : ℝ) (P : ℝ → ℝ) (f : Density) (x : V × ℝ) : ℝ :=
  x.2 ^ (γ - 2) * P (angularInfo f x)

private theorem radial_nonneg {P : ℝ → ℝ} {f : Density} (γ : ℝ)
    (hP : ∀ u, 0 ≤ u → 0 ≤ P u) (hp : ∀ v, 0 < f v) {x : V × ℝ} (hr : 0 < x.2) :
    0 ≤ radial γ P f x :=
  mul_nonneg (Real.rpow_nonneg hr.le _) (hP _ (angularInfo_nonneg (fun v => (hp v).le) x))

private theorem dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {C : ℝ} {g d : α → ℝ} (hC : 0 < C) (hg : AEStronglyMeasurable g μ)
    (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) (hd : Integrable d μ)
    (hle : ∀ᵐ x ∂μ, C * g x ≤ d x) :
    Integrable g μ ∧ C * (∫ x, g x ∂μ) ≤ ∫ x, d x ∂μ := by
  have hi : Integrable (fun x => C * g x) μ :=
    hd.mono_nonneg (aestronglyMeasurable_const.mul hg)
      (hg₀.mono fun _ h => mul_nonneg hC.le h) hle
  rw [← integral_const_mul]
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') g).mp hi,
    integral_mono_ae hi hd hle⟩

/-- Integrate a spherical estimate against the polar Jacobian. Finiteness of
the raw dissipation implies finiteness of the normalized weighted quantity. -/
theorem static_lift {f : Density} {γ C : ℝ} {D : Density → ℝ} {P : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hC : 0 < C) (hm : Measurable P) (hP : ∀ u, 0 ≤ u → 0 ≤ P u)
    (hbound : ∀ x : V × ℝ, 0 < x.2 →
      C * (sMass (fiber f x) * P (sFisher (fiber f x) / sMass (fiber f x))) ≤ D (fiber f x))
    (hi : Integrable (raw γ D f) polarVolume) :
    Integrable (radial γ P f) (fiberMeasure f) ∧
    C * (∫ x, radial γ P f x ∂fiberMeasure f) ≤
      4 * Real.pi * ∫ m : V, ∫ r in Ioi (0 : ℝ), raw γ D f (m, r) := by
  obtain ⟨hiff, he⟩ := polar_transfer hf.continuous hp (radial γ P f)
  rw [hiff, he, ← integral_prod _ hi, ← integral_const_mul (4 * Real.pi)]
  have hr : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have hg : Measurable (radial γ P f) :=
    (measurable_snd.pow_const (γ - 2)).mul (hm.comp (measurable_angularInfo hf.continuous.measurable))
  refine dominated hC ((measurable_polarDensity hf.continuous.measurable).mul hg).aestronglyMeasurable
    (hr.mono fun x hx => mul_nonneg (polarDensity_nonneg hp x) (radial_nonneg γ hP hp hx))
    (hi.const_mul _) ?_
  filter_upwards [hr] with x hx
  unfold polarDensity radial raw
  rw [angularInfo_eq hf hp]
  have hr' := Real.rpow_nonneg hx.le (γ - 2)
  convert mul_le_mul_of_nonneg_left (hbound x hx)
    (by positivity : 0 ≤ 4 * Real.pi * x.2 ^ 2 * x.2 ^ (γ - 2)) using 1 <;> ring

section Parametric
variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem measurable_gradient_log_param {g : T → Density}
    (hg : Continuous (Function.uncurry g)) (hp : ∀ t v, 0 < g t v) :
    Measurable (fun z : T × V => gradient (logD (g z.1)) z.2) := by
  have hl : Continuous (Function.uncurry (fun t => logD (g t))) :=
    hg.log fun z => (hp z.1 z.2).ne'
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp
    (measurable_fderiv_with_param ℝ hl)

theorem measurable_logGrad_param {g : T → Density}
    (hg : Continuous (Function.uncurry g)) (hp : ∀ t v, 0 < g t v) :
    Measurable (fun z : T × Sphere => logGrad (g z.1) z.2) := by
  have hd := measurable_gradient_log_param hg hp
  have hv : Measurable (fun z : T × Sphere => (z.2 : V)) :=
    measurable_subtypeVal.comp measurable_snd
  have hu := hd.comp (measurable_fst.prodMk hv)
  exact hu.sub ((hu.inner (𝕜 := ℝ) hv).smul hv)

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem continuous_fiber_param {f : T → Density} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (fun z : T × (V × ℝ) => fiber (f z.1) z.2)) :=
    (hf.comp (f := fun y : (T × (V × ℝ)) × V =>
      (y.1.1, y.1.2.1 + (y.1.2.2 / 2) • y.2)) (by fun_prop)).mul
    (hf.comp (f := fun y : (T × (V × ℝ)) × V =>
      (y.1.1, y.1.2.1 - (y.1.2.2 / 2) • y.2)) (by fun_prop))

theorem measurable_angularInfo_param {f : T → Density} (hf : Continuous (Function.uncurry f))
    (hd : ∀ t, Differentiable ℝ (f t)) (hp : ∀ t v, 0 < f t v) :
    Measurable (fun z : T × (V × ℝ) => angularInfo (f z.1) z.2) := by
  let g := fun z : T × (V × ℝ) => fiber (f z.1) z.2
  have hg : Continuous (Function.uncurry g) := continuous_fiber_param hf
  have hm := measurable_logGrad_param hg (fun z _ => mul_pos (hp z.1 _) (hp z.1 _))
  have hF : Measurable (fun z : (T × (V × ℝ)) × Sphere => g z.1 z.2) :=
    hg.measurable.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  simp_rw [angularInfo_eq (hd _) (hp _)]
  exact ((((hm.norm.pow_const (2 : ℕ)).mul hF).stronglyMeasurable.integral_prod_right'
    (ν := surf)).measurable).div (hF.stronglyMeasurable.integral_prod_right' (ν := surf)).measurable

/-- The integral against the time-dependent fiber law is measurable, even
before any finiteness assumption on dissipation. -/
theorem measurable_radial_integral {f : T → Density} (hf : Continuous (Function.uncurry f))
    (hd : ∀ t, Differentiable ℝ (f t)) (hp : ∀ t v, 0 < f t v)
    (γ : ℝ) {P : ℝ → ℝ} (hm : Measurable P) :
    Measurable (fun t => ∫ x, radial γ P (f t) x ∂fiberMeasure (f t)) := by
  have hc (t : T) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have h : Measurable (fun z : T × (V × ℝ) => polarDensity (f z.1) z.2 *
      radial γ P (f z.1) z.2) :=
    (measurable_polarDensity_param hf.measurable).mul
      ((measurable_snd.snd.pow_const (γ - 2)).mul (hm.comp (measurable_angularInfo_param hf hd hp)))
  simp_rw [(polar_transfer (hc _) (hp _) _).2]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := polarVolume)).measurable

end Parametric

/-- Time integration of the spherical comparison under a finite raw
dissipation bound. Both finiteness conclusions are part of the result. -/
theorem integrated_lift {f : Flow} {a b γ C : ℝ} {D : Density → ℝ} {P : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hd : ∀ t ∈ Icc a b, Differentiable ℝ (f t)) (hp : ∀ t ∈ Icc a b, ∀ v, 0 < f t v)
    (hC : 0 < C) (hm : Measurable P) (hP : ∀ u, 0 ≤ u → 0 ≤ P u)
    (hbound : ∀ t ∈ Icc a b, ∀ x : V × ℝ, 0 < x.2 →
      C * (sMass (fiber (f t) x) * P (sFisher (fiber (f t) x) / sMass (fiber (f t) x))) ≤
        D (fiber (f t) x))
    (hi : Integrable (fun z : ℝ × V × ℝ => raw γ D (f z.1) z.2)
      ((volume.restrict (Icc a b)).prod polarVolume)) :
    (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (radial γ P (f t)) (fiberMeasure (f t))) ∧
    IntegrableOn (fun t => ∫ x, radial γ P (f t) x ∂fiberMeasure (f t)) (Icc a b) ∧
    C * (∫ t in Icc a b, ∫ x, radial γ P (f t) x ∂fiberMeasure (f t)) ≤
      4 * Real.pi * ∫ t in Icc a b, ∫ m : V, ∫ r in Ioi (0 : ℝ), raw γ D (f t) (m, r) := by
  have hstrip : Continuous (fun z : Icc a b × V => f z.1 z.2) :=
    hc.comp_continuous (f := fun z : Icc a b × V => (z.1.val, z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hmeas : AEMeasurable (fun t => ∫ x, radial γ P (f t) x ∂fiberMeasure (f t))
      (volume.restrict (Icc a b)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (measurable_radial_integral (f := fun t : Icc a b => f t) hstrip
        (fun t => hd t t.property) (fun t => hp t t.property) γ hm)
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := a) (b := b))
  have hstatic := (ht.and hi.prod_right_ae).mono fun t h =>
    static_lift (hd t h.1) (hp t h.1) hC hm hP (hbound t h.1) (D := D) (γ := γ) h.2
  have hint : IntegrableOn (fun t => ∫ m : V, ∫ r in Ioi (0 : ℝ), raw γ D (f t) (m, r))
      (Icc a b) :=
    hi.integral_prod_left.congr (hi.prod_right_ae.mono fun _ h => integral_prod _ h)
  refine ⟨hstatic.mono fun _ h => h.1, ?_⟩
  rw [← integral_const_mul (4 * Real.pi)]
  refine dominated hC hmeas.aestronglyMeasurable ?_ (hint.const_mul _) (hstatic.mono fun _ h => h.2)
  filter_upwards [ht] with t h
  exact integral_nonneg_of_ae ((radius_pos_ae (f t)).mono fun _ hx =>
    radial_nonneg γ hP (hp t h) hx)

/-- Convert an extended bound on nonnegative polar dissipation to
a finite real bound. Tonelli and Fubini use the same positive radial ray. -/
theorem finite_raw {d : ℝ × V × ℝ → ℝ} {t₁ t₂ A B : ℝ} (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable d ((volume.restrict (Icc t₁ t₂)).prod polarVolume))
    (hnonneg : 0 ≤ᵐ[(volume.restrict (Icc t₁ t₂)).prod polarVolume] d)
    (ha : ENNReal.ofReal B + ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc t₁ t₂, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (d (t, m, r))) ≤
      ENNReal.ofReal A) :
    Integrable d ((volume.restrict (Icc t₁ t₂)).prod polarVolume) ∧
    B + 4 * Real.pi * (∫ t in Icc t₁ t₂, ∫ m : V, ∫ r in Ioi (0 : ℝ), d (t, m, r)) ≤ A := by
  let μ := (volume.restrict (Icc t₁ t₂)).prod polarVolume
  have hlin : (∫⁻ z, ENNReal.ofReal (d z) ∂μ) =
      ∫⁻ t in Icc t₁ t₂, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (d (t, m, r)) := by
    rw [lintegral_prod _ hm.aemeasurable.ennreal_ofReal]
    exact lintegral_congr_ae (hm.prodMk_left.mono fun _ h =>
      lintegral_prod _ h.aemeasurable.ennreal_ofReal)
  rw [← hlin] at ha
  have hlt : ENNReal.ofReal (4 * Real.pi) * (∫⁻ z, ENNReal.ofReal (d z) ∂μ) < ⊤ :=
    lt_of_le_of_lt (le_trans le_add_self ha) ENNReal.ofReal_lt_top
  have hi : Integrable d μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm hnonneg).mp
      (ENNReal.lt_top_of_mul_ne_top_right hlt.ne (by positivity)).ne
  have hreal : (∫ z, d z ∂μ) = ∫ t in Icc t₁ t₂, ∫ m : V, ∫ r in Ioi (0 : ℝ), d (t, m, r) := by
    rw [integral_prod _ hi]
    exact integral_congr_ae (hi.prod_right_ae.mono fun _ h => integral_prod _ h)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg, hreal] at ha
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hA).mp (ENNReal.ofReal_add_le.trans ?_)⟩
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
  exact ha

theorem measurable_raw {f : Flow} {D : Density → ℝ} {a b : ℝ} (γ : ℝ)
    (hd : Measurable (fun z : Icc a b × V × ℝ => D (fiber (f z.1) z.2))) :
    AEStronglyMeasurable (fun z : ℝ × V × ℝ => raw γ D (f z.1) z.2)
      ((volume.restrict (Icc a b)).prod polarVolume) := by
  have hm : Measurable (fun z : Icc a b × V × ℝ => raw γ D (f z.1) z.2) :=
    ((measurable_snd.snd.pow_const (γ - 2)).mul hd).mul (measurable_snd.snd.pow_const (2 : ℕ))
  rw [Measure.restrict_prod_eq_prod_univ]
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype (measurableSet_Icc.prod MeasurableSet.univ)
  exact hm.comp ((measurable_subtypeVal.fst.subtype_mk (h := fun z => z.property.1)).prodMk
    measurable_subtypeVal.snd)

theorem raw_nonneg {f : Flow} {D : Density → ℝ} {a b : ℝ} (γ : ℝ)
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a b, ∀ v, 0 < f t v)
    (hD : ∀ g : Density, PositiveSphere g → EvenSphere g → 0 ≤ D g) :
    0 ≤ᵐ[(volume.restrict (Icc a b)).prod polarVolume]
      (fun z : ℝ × V × ℝ => raw γ D (f z.1) z.2) := by
  have htime : ∀ᵐ z ∂(volume.restrict (Icc a b)).prod polarVolume, z.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hr : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [htime, Measure.quasiMeasurePreserving_snd.ae hr] with z hz hrz
  have hg := fiber_positive (hf z.1 hz) (hp z.1 hz) z.2
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hrz.le _) (hD _ hg (fiber_even _ _)))
    (sq_nonneg _)

end Fisher.HolderLift
