-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

/-- The time pairing in a form suitable for passing to limits with
varying kinetic exponents. -/
def R (γ : ℝ) (b : Kernel) (f : Flow) (ψ : Density) (t : ℝ) :=
  ∫ z : V × V, ‖z.1-z.2‖ ^ γ * A b ψ z * f t z.1 * f t z.2

theorem measurable_R {γ T : ℝ} {b : Kernel} {f : Flow} (hb : AngularKernel b)
    (h : Classical (.boltzmann b) γ T f) {ψ : Density} (hs : Continuous ψ) :
    AEStronglyMeasurable (R γ b f ψ) (volume.restrict (Ioc 0 T)) := by
  have hf : Continuous (fun z : Ioc 0 T × V => f z.1 z.2) :=
    h.continuous.comp_continuous (f := fun z : Ioc 0 T × V => (z.1.val,z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hm : Measurable (fun z : Ioc 0 T × (V × V) =>
      ‖z.2.1-z.2.2‖ ^ γ * A b ψ z.2 * f z.1 z.2.1 * f z.1 z.2.2) :=
    ((((measurable_snd.fst.sub measurable_snd.snd).norm.pow_const γ).mul
      ((measurable_A hb hs).comp measurable_snd)).mul
      (hf.measurable.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (hf.measurable.comp (measurable_fst.prodMk measurable_snd.snd))
  exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).aestronglyMeasurable

theorem integrand_measurable {b : Kernel} {ψ f : Density} (hb : AngularKernel b)
    (hs : Continuous ψ) (hm : Measurable f) (γ : ℝ) :
    Measurable (integrand γ b ψ f) :=
  ((((measurable_fst.sub measurable_snd).norm.pow_const γ).mul (measurable_A hb hs)).mul
    (hm.comp measurable_fst)).mul (hm.comp measurable_snd)

theorem distance_energy (z : V × V) :
    ‖z.1 - z.2‖ ^ 2 ≤ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  nlinarith [norm_sub_le z.1 z.2, norm_nonneg (z.1-z.2),
    sq_nonneg (‖z.1‖ - ‖z.2‖)]

theorem B_nonneg {b : Kernel} (hb : AngularKernel b) : 0 ≤ B₂ b :=
  (Povzner.truncated hb 0).2.1.trans (Povzner.truncated hb 0).2.2

theorem integrand_bound {b : Kernel} {ψ f : Density} {B : ℝ}
    (hb : AngularKernel b) (hB : B₂ b ≤ B)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hp : ∀ v, 0 < f v)
    (γ : ℝ) (z : V × V) :
    ‖integrand γ b ψ f z‖ ≤ 4 * hessianSup ψ * B * collisionWeight 2 γ f z := by
  have h₁ := hessianSup_nonneg ψ
  have h₂ := (B_nonneg hb).trans hB
  have hu : ‖z.1-z.2‖ ^ 2 ≤ 2 * (s z.1 + s z.2) ^ 2 := by
    unfold s
    nlinarith [distance_energy z, sq_nonneg (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)]
  have hA := (A_bound hb hs hc z).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * hessianSup ψ)) hu
    (sq_nonneg _) (by positivity))
  have hγ := Real.rpow_nonneg (norm_nonneg (z.1-z.2)) γ
  unfold integrand collisionWeight pairDensity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ, abs_of_pos (hp _),
    abs_of_pos (hp _), Real.rpow_two]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hγ)
    (mul_pos (hp z.1) (hp z.2)).le]

theorem integrand_integrable {b : Kernel} {ψ f : Density} {γ : ℝ}
    (hb : AngularKernel b) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f)) :
    Integrable (integrand γ b ψ f) :=
  (hi.const_mul _).mono' (integrand_measurable hb hs.continuous hm γ).aestronglyMeasurable
    (.of_forall (integrand_bound hb le_rfl hs hc hp γ))

theorem rate_limit {b : Kernel} {ψ f : Density} {γ : ℝ}
    (hb : AngularKernel b) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f)) :
    Tendsto (fun n => ∫ z, integrand γ (boundedSymm b n) ψ f z)
      atTop (𝓝 (∫ z, integrand γ b ψ f z)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (integrand_measurable (Povzner.truncated hb n).1 hs.continuous hm γ).aestronglyMeasurable)
    (hi.const_mul (4 * hessianSup ψ * B₂ b))
    (fun n => .of_forall (integrand_bound (Povzner.truncated hb n).1 (Povzner.truncated hb n).2.2 hs hc hp γ)) ?_
  filter_upwards with z
  exact ((tendsto_const_nhds.mul (A_cutoff_limit hb hs hc z)).mul tendsto_const_nhds).mul
    tendsto_const_nhds

end Fisher.BoltzTest
