-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HolderLiftBoltzmann
public import Fisher.Regular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.HolderLift
open Holder

/-- The spherical estimate used for the Landau lift, including the
quadratic gain from the fourth power of the logarithmic gradient. -/
def GammaTwoBound : Prop :=
  ∀ g : Density, PositiveSphere g → EvenSphere g →
    5 * sFisher g + sFisher g ^ 2 / (16 * sMass g) ≤ gammaTwo g

/-- Deduction from the round sphere identities and the even spectral gap. -/
theorem gammaTwo_bound (h : ∀ g : Density, PositiveSphere g → EvenSphere g → RoundCalculus g) :
    GammaTwoBound := by
  intro g hg he
  obtain ⟨hi, hq, _⟩ := sphere_integrable hg
  have hq' := quartic_lower hg hi hq
  refine le_trans ?_ (local_bound hg he (h g hg he))
  rw [div_mul_eq_div_div_swap]
  exact add_le_add_right (div_le_div_of_nonneg_right hq' (by norm_num)) _

/-- One half of the angular production minus the radial loss in the
polar splitting of Landau dissipation. -/
def landauDefect (γ : ℝ) (g : Density) : ℝ :=
  8 * gammaTwo g - 2 * γ ^ 2 * sFisher g

private def polynomial (γ u : ℝ) := (40 - 2 * γ ^ 2) * u + 1 / 2 * u ^ 2

private theorem polynomial_nonneg {γ : ℝ} (hγ : 0 ≤ 40 - 2 * γ ^ 2) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ polynomial γ u := by
  intro u hu
  exact add_nonneg (mul_nonneg hγ hu) (by positivity)

theorem landau_sphere {g : Density} (hΓ : GammaTwoBound)
    (hg : PositiveSphere g) (he : EvenSphere g) (γ : ℝ) :
    sMass g * ((40 - 2 * γ ^ 2) * (sFisher g / sMass g) +
      1 / 2 * (sFisher g / sMass g) ^ 2) ≤ landauDefect γ g := by
  have hm := sMass_positive hg
  calc
    _ = (40 - 2 * γ ^ 2) * sFisher g + sFisher g ^ 2 / (2 * sMass g) := by
      field_simp
    _ ≤ landauDefect γ g := by
      unfold landauDefect
      have h := hΓ g hg he
      rw [show sFisher g ^ 2 / (2 * sMass g) =
          8 * (sFisher g ^ 2 / (16 * sMass g)) by field_simp; ring]
      linarith only [h]

/-- Static Landau lift, valid in particular for a regularization whose
total mass differs from one. -/
theorem landau_static {f : Density} {γ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hγ : 0 ≤ 40 - 2 * γ ^ 2) (hΓ : GammaTwoBound)
    (hi : Integrable (raw γ (landauDefect γ) f) polarVolume) :
    Integrable (landauWeight γ (angularInfo f)) (fiberMeasure f) ∧
    (∫ x, landauWeight γ (angularInfo f) x ∂fiberMeasure f) ≤
      4 * Real.pi * ∫ m : V, ∫ r in Ioi (0 : ℝ), raw γ (landauDefect γ) f (m, r) := by
  obtain ⟨hint, hle⟩ := static_lift (γ := γ) (P := polynomial γ) (D := landauDefect γ)
    (hf.differentiable (by simp)) hp one_pos (by unfold polynomial; fun_prop) (polynomial_nonneg hγ)
    (fun x _ => by
      rw [one_mul]
      exact landau_sphere hΓ (fiber_positive hf hp x) (fiber_even f x) γ) hi
  rw [one_mul] at hle
  exact ⟨hint, hle⟩

/-- Integration of the Landau comparison on a compact time interval.
The right side is the polar dissipation before applying the spherical bound. -/
theorem landau_integrated {f : Flow} {a b γ : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a b, ∀ v, 0 < f t v)
    (hγ : 0 ≤ 40 - 2 * γ ^ 2) (hΓ : GammaTwoBound)
    (hi : Integrable (fun z : ℝ × V × ℝ => raw γ (landauDefect γ) (f z.1) z.2)
      ((volume.restrict (Icc a b)).prod polarVolume)) :
    (∀ᵐ t ∂volume.restrict (Icc a b),
      Integrable (landauWeight γ (angularInfo (f t))) (fiberMeasure (f t))) ∧
    IntegrableOn (fun t => ∫ x, landauWeight γ (angularInfo (f t)) x ∂fiberMeasure (f t))
      (Icc a b) ∧
    (∫ t in Icc a b, ∫ x, landauWeight γ (angularInfo (f t)) x ∂fiberMeasure (f t)) ≤
      4 * Real.pi * ∫ t in Icc a b, ∫ m : V, ∫ r in Ioi (0 : ℝ),
        raw γ (landauDefect γ) (f t) (m, r) := by
  obtain ⟨hspace, htime, hle⟩ := integrated_lift (γ := γ) (P := polynomial γ)
    (D := landauDefect γ) hc (fun t ht => (hf t ht).differentiable (by simp)) hp
    one_pos (by unfold polynomial; fun_prop) (polynomial_nonneg hγ)
    (fun t ht x _ => by
      rw [one_mul]
      exact landau_sphere hΓ (fiber_positive (hf t ht) (hp t ht) x) (fiber_even _ x) γ) hi
  rw [one_mul] at hle
  exact ⟨hspace, htime, hle⟩

private theorem measurable_directional {T : Type*} [MeasurableSpace T]
    {U : T → V → V} (hm : Measurable (fun z : T × V => U z.1 z.2))
    (hd : ∀ t, Differentiable ℝ (U t)) {w : T × Sphere → V} (hw : Measurable w) :
    Measurable (fun z : T × Sphere => fderiv ℝ (U z.1) z.2 (w z)) := by
  have hv : Measurable (fun z : T × Sphere => (z.2 : V)) :=
    measurable_subtypeVal.comp measurable_snd
  let q := fun (r : ℝ) (z : T × Sphere) =>
    r⁻¹ • (U z.1 ((z.2 : V) + r • w z) - U z.1 z.2)
  refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] (0 : ℝ)) ?_ ?_
  · intro r
    have ha := hm.comp (measurable_fst.prodMk (hv.add ((measurable_const (a := r)).smul hw)))
    have hb := hm.comp (measurable_fst.prodMk hv)
    exact (measurable_const (a := r⁻¹)).smul (ha.sub hb)
  · exact tendsto_pi_nhds.mpr fun z =>
      ((hd z.1 z.2).hasFDerivAt.hasLineDerivAt (w z)).tendsto_slope_zero

private theorem measurable_hessNorm_param {T : Type*} [MeasurableSpace T]
    {G : T → Density} (hm : Measurable (fun z : T × V => gradient (G z.1) z.2))
    (hd : ∀ t, Differentiable ℝ (gradient (G t))) :
    Measurable (fun z : T × Sphere => hessNorm (G z.1) z.2) := by
  have hv : Measurable (fun z : T × Sphere => (z.2 : V)) :=
    measurable_subtypeVal.comp measurable_snd
  have hw (i : Fin 3) : Measurable (fun z : T × Sphere => tanProj z.2 (east i)) := by
    unfold tanProj
    fun_prop
  have hu : Measurable (fun z : T × Sphere => gradient (G z.1) z.2) :=
    hm.comp (measurable_fst.prodMk hv)
  have hdw (i : Fin 3) := measurable_directional (U := fun t => gradient (G t)) hm hd (hw i)
  unfold hessNorm
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable (fun z : T × Sphere => Hess (G z.1) z.2 i j) :=
    ((hdw i).inner (𝕜 := ℝ) (hw j)).sub
      ((hu.inner (𝕜 := ℝ) hv).mul ((hw i).inner (𝕜 := ℝ) (hw j)))
  exact h.pow_const (2 : ℕ)

/-- Joint continuity of the density and spatial smoothness suffice for
measurability of the Landau defect. Measurability of second derivatives
follows by taking limits along lines. -/
theorem measurable_landauDefect {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {g : T → Density} (hc : Continuous (Function.uncurry g))
    (hg : ∀ t, ContDiff ℝ ∞ (g t)) (hp : ∀ t v, 0 < g t v) (γ : ℝ) :
    Measurable (fun t => landauDefect γ (g t)) := by
  have hd (t : T) : Differentiable ℝ (gradient (logD (g t))) := by
    have hl : ContDiff ℝ ∞ (logD (g t)) := (hg t).log (fun v => (hp t v).ne')
    exact (InnerProductSpace.toDual ℝ V).symm.differentiable.comp
      ((hl.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
  have hH := measurable_hessNorm_param (G := fun t => logD (g t))
    (measurable_gradient_log_param hc hp) hd
  have hq := (measurable_logGrad_param hc hp).norm.pow_const (2 : ℕ)
  have hF : Measurable (fun z : T × Sphere => g z.1 z.2) :=
    hc.measurable.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hΓ : Measurable (fun t => gammaTwo (g t)) :=
    (((hH.add hq).mul hF).stronglyMeasurable.integral_prod_right' (ν := surf)).measurable
  have hI : Measurable (fun t => sFisher (g t)) :=
    ((hq.mul hF).stronglyMeasurable.integral_prod_right' (ν := surf)).measurable
  exact (measurable_const.mul hΓ).sub (measurable_const.mul hI)

/-- Landau lift from the extended polar bound with the curvature term.
There is no additional hypothesis on the integrability of the polar
dissipation or the normalized angular information. -/
theorem landau_of_lintegral {f : Flow} {a b γ : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a b, ∀ v, 0 < f t v)
    (hγ : 0 ≤ 40 - 2 * γ ^ 2) (hΓ : GammaTwoBound)
    (ha : ENNReal.ofReal (fisherInfo (gradient (rootD (f b)))) + ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc a b, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (landauDefect γ) (f t) (m, r))) ≤
      ENNReal.ofReal (fisherInfo (gradient (rootD (f a))))) :
    (∀ᵐ t ∂volume.restrict (Icc a b),
      Integrable (landauWeight γ (angularInfo (f t))) (fiberMeasure (f t))) ∧
    IntegrableOn (fun t => ∫ x, landauWeight γ (angularInfo (f t)) x ∂fiberMeasure (f t))
      (Icc a b) ∧
    fisherInfo (gradient (rootD (f b))) +
      (∫ t in Icc a b, ∫ x, landauWeight γ (angularInfo (f t)) x ∂fiberMeasure (f t)) ≤
      fisherInfo (gradient (rootD (f a))) := by
  have hstrip : Continuous (Function.uncurry (fun t : Icc a b => f t)) :=
    hc.comp_continuous (f := fun z : Icc a b × V => (z.1.val, z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hd := measurable_landauDefect (continuous_fiber_param hstrip)
    (fun z => fiber_smooth (hf z.1 z.1.property) z.2)
    (fun z _ => mul_pos (hp z.1 z.1.property _) (hp z.1 z.1.property _)) γ
  have hD (g : Density) (hg : PositiveSphere g) (he : EvenSphere g) : 0 ≤ landauDefect γ g :=
    le_trans (mul_nonneg (sMass_positive hg).le
      (polynomial_nonneg hγ _ (div_nonneg (sFisher_nonneg hg) (sMass_positive hg).le)))
      (landau_sphere hΓ hg he γ)
  have hI : 0 ≤ fisherInfo (gradient (rootD (f a))) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hi, hraw⟩ := finite_raw hI (measurable_raw (f := f) (D := landauDefect γ) γ hd)
    (raw_nonneg γ hf hp hD) ha
  obtain ⟨hspace, htime, hle⟩ := landau_integrated hc hf hp hγ hΓ hi
  exact ⟨hspace, htime, (add_le_add_right hle _).trans hraw⟩

end Fisher.HolderLift
