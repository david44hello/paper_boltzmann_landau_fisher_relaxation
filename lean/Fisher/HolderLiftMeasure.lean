-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HolderLiftFiber

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.HolderLift
open Holder

/-- Lebesgue measure in the center and positive radial variables. -/
abbrev polarVolume : Measure (V × ℝ) :=
  volume.prod (volume.restrict (Ioi (0 : ℝ)))

/-- Density of the law of center and radius with respect to polar volume. -/
def polarDensity (f : Density) (x : V × ℝ) : ℝ :=
  4 * Real.pi * x.2 ^ 2 * sMass (fiber f x)

theorem polarDensity_nonneg {f : Density} (hp : ∀ v, 0 < f v) (x : V × ℝ) :
    0 ≤ polarDensity f x := by
  refine mul_nonneg (by positivity) (integral_nonneg fun σ => ?_)
  exact (mul_pos (hp _) (hp _)).le

private theorem lintegral_polar {G : V × V → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, G z) = ∫⁻ x : V × ℝ, ENNReal.ofReal (x.2 ^ 2) *
      (∫⁻ σ, G (velocityPair x.1 x.2 σ) ∂(volume : Measure V).toSphere) ∂polarVolume := by
  let A := fun x : V × ℝ =>
    ∫⁻ σ, G (velocityPair x.1 x.2 σ) ∂(volume : Measure V).toSphere
  have hm : Measurable A := by
    have hP : Measurable (fun y : (V × ℝ) × Sphere => velocityPair y.1.1 y.1.2 y.2) := by
      unfold velocityPair
      fun_prop
    exact (hG.comp hP).lintegral_prod_right'
  have hp := polar_pair_preserving
  have he : (∫⁻ z, G z) =
      ∫⁻ y : V × Ioi (0 : ℝ), A (y.1, y.2.val) ∂volume.prod (Measure.volumeIoiPow 2) := by
    rw [← hp.map_eq, lintegral_map hG hp.measurable]
    exact lintegral_prod _ (hG.comp hp.measurable).aemeasurable
  change _ = ∫⁻ x : V × ℝ, ENNReal.ofReal (x.2 ^ 2) * A x ∂polarVolume
  rw [he, lintegral_prod _ (by fun_prop), polarVolume, lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro m
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop)]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) * A (m, r))

private theorem lintegral_fiber {f : Density} (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) :
    (∫⁻ σ : Sphere, ENNReal.ofReal (fiber f x σ) ∂(volume : Measure V).toSphere) =
      ENNReal.ofReal (4 * Real.pi * sMass (fiber f x)) := by
  have hP : Continuous (velocityPair x.1 x.2) := by unfold velocityPair; fun_prop
  have hc : Continuous (fun σ : Sphere => fiber f x σ) := (hf.comp hP.fst).mul (hf.comp hP.snd)
  have hi : Integrable (fun σ : Sphere => fiber f x σ) (volume : Measure V).toSphere :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : (volume : Measure V).toSphere.real univ = 4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [V, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (mul_pos (hp _) (hp _)).le),
    sMass, surf, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, ha,
    mul_inv_cancel_left₀ (by positivity : 4 * Real.pi ≠ 0)]

/-- The polar density formula as an equality of measures. It applies also to
unnormalized densities and to observables of unknown integrability. -/
theorem fiberMeasure_eq {f : Density} (hf : Continuous f) (hp : ∀ v, 0 < f v) :
    fiberMeasure f = polarVolume.withDensity (fun x => ENNReal.ofReal (polarDensity f x)) := by
  ext s hs
  have hs' := measurable_centerRadius hs
  rw [fiberMeasure, Measure.map_apply measurable_centerRadius hs, withDensity_apply _ hs',
    withDensity_apply _ hs, ← lintegral_indicator hs', ← lintegral_indicator hs]
  have hG : Measurable (fun z : V × V => ENNReal.ofReal (f z.1 * f z.2)) :=
    ((hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)).ennreal_ofReal
  rw [lintegral_polar (hG.indicator hs')]
  apply lintegral_congr_ae
  have hr : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hr] with x hx
  by_cases h : x ∈ s
  · have hin (σ : Sphere) : velocityPair x.1 x.2 σ ∈ centerRadius ⁻¹' s := by
      rw [mem_preimage, centerRadius_velocityPair _ hx.le]
      exact h
    simp only [indicator_of_mem (hin _), indicator_of_mem h]
    change ENNReal.ofReal (x.2 ^ 2) *
      (∫⁻ σ : Sphere, ENNReal.ofReal (fiber f x σ) ∂(volume : Measure V).toSphere) = _
    rw [lintegral_fiber hf hp, ← ENNReal.ofReal_mul (sq_nonneg _), polarDensity]
    congr 1
    ring
  · have hout (σ : Sphere) : velocityPair x.1 x.2 σ ∉ centerRadius ⁻¹' s := by
      rw [mem_preimage, centerRadius_velocityPair _ hx.le]
      exact h
    simp [indicator_of_notMem (hout _), indicator_of_notMem h]

theorem measurable_polarDensity_param {T : Type*} [MeasurableSpace T] {f : T → Density}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : T × (V × ℝ) => polarDensity (f z.1) z.2) := by
  let P := fun y : (T × (V × ℝ)) × Sphere => velocityPair y.1.2.1 y.1.2.2 y.2
  have hP : Measurable P := by unfold P velocityPair; fun_prop
  have hF := (hf.comp ((measurable_fst.fst).prodMk hP.fst)).mul
    (hf.comp ((measurable_fst.fst).prodMk hP.snd))
  exact (measurable_const.mul (measurable_snd.snd.pow_const (2 : ℕ))).mul
    (hF.stronglyMeasurable.integral_prod_right' (ν := surf)).measurable

theorem measurable_polarDensity {f : Density} (hf : Measurable f) :
    Measurable (polarDensity f) :=
  (measurable_polarDensity_param (f := fun _ : Unit => f) (hf.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

/-- Transfer finiteness as well as the value of a real integral, with no
mass, moment or normalization condition on the input density. -/
theorem polar_transfer {f : Density} (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (g : V × ℝ → ℝ) :
    (Integrable g (fiberMeasure f) ↔
      Integrable (fun x => polarDensity f x * g x) polarVolume) ∧
    (∫ x, g x ∂fiberMeasure f) = ∫ x, polarDensity f x * g x ∂polarVolume := by
  have hm := (measurable_polarDensity hf.measurable).ennreal_ofReal
  have ht : ∀ᵐ x ∂polarVolume, ENNReal.ofReal (polarDensity f x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [fiberMeasure_eq hf hp, integrable_withDensity_iff_integrable_smul' hm ht,
    integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (polarDensity_nonneg hp _), smul_eq_mul, iff_self,
    and_self]

end Fisher.HolderLift
