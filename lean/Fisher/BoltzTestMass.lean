-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestRate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

theorem distinct_ae : ∀ᵐ z : V × V, z.1 ≠ z.2 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact .of_forall fun v => (volume.ae_ne v).mono fun _ hw => hw.symm

theorem angle_range (z : V × V) (σ : Sphere) : angle z.1 z.2 σ ∈ Icc (-1:ℝ) 1 := by
  by_cases h : z.1 = z.2
  · simp [angle, normal, h]
  rw [← cosine_pole z h]
  exact cosine_mem _

theorem sine_sq_nonneg (e : Event) : 0 ≤ 1 - angle e.1.1 e.1.2 e.2 ^ 2 := by
  have he := angle_range e.1 e.2
  nlinarith [sq_le_sq' he.1 he.2]

def angularMass (b : Kernel) (f : Density) (e : Event) :=
  (1 - angle e.1.1 e.1.2 e.2 ^ 2) * symm b (angle e.1.1 e.1.2 e.2) * pairDensity f (pre e)

theorem angularMass_nonneg {b : Kernel} {f : Density} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (e : Event) : 0 ≤ angularMass b f e :=
  mul_nonneg (mul_nonneg (sine_sq_nonneg e) (symm_nonneg hb _ _ _)) (mul_pos (hp _) (hp _)).le

theorem angularMass_measurable {b : Kernel} {f : Density} (hb : AngularKernel b)
    (hm : Measurable f) : Measurable (angularMass b f) := by
  have h : Measurable (fun e : Event => angle e.1.1 e.1.2 e.2) := by
    clear hm
    unfold angle normal
    fun_prop
  exact ((measurable_const.sub (h.pow_const (2 : ℕ))).mul ((symmetric_kernel hb).1.comp h)).mul
    ((hm.comp measurable_fst.fst).mul (hm.comp measurable_fst.snd))

theorem product_mass {f : Density} (hn : Normalized f) :
    Integrable (pairDensity f) ∧ (∫ z, pairDensity f z) = 1 := by
  refine ⟨(integrable_density hn).mul_prod (integrable_density hn), ?_⟩
  unfold pairDensity
  rw [Measure.volume_eq_prod, integral_prod_mul, hn.mass, mul_one]

theorem angularMass_integral {b : Kernel} {f : Density} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hn : Normalized f) :
    Integrable (angularMass b f) eventMeasure ∧
      (∫ e, angularMass b f e ∂eventMeasure) = B₂ b := by
  have hsec (z : V × V) (hz : z.1 ≠ z.2) :
      Integrable (fun σ => angularMass b f (z,σ)) surf ∧
      (∫ σ, angularMass b f (z,σ) ∂surf) = B₂ b * pairDensity f z := by
    obtain ⟨hi,he⟩ := BoltzLift.symm_moment zones hb (pole z)
    have heq : (fun σ => angularMass b f (z,σ)) =
        fun σ => BoltzLift.momentKernel (symm b) (pole z) σ * pairDensity f z := by
      ext σ
      simp only [angularMass, pre, BoltzLift.momentKernel, cosine_pole z hz]
    rw [heq, integral_mul_const, he]
    exact ⟨hi.mul_const _, rfl⟩
  have hi : Integrable (angularMass b f) eventMeasure := by
    refine (integrable_prod_iff (angularMass_measurable hb hm).aestronglyMeasurable).mpr
      ⟨distinct_ae.mono (fun z hz => (hsec z hz).1), ?_⟩
    refine ((product_mass hn).1.const_mul (B₂ b)).congr ?_
    filter_upwards [distinct_ae] with z hz
    simp_rw [Real.norm_of_nonneg (angularMass_nonneg hb hp _), (hsec z hz).2]
  refine ⟨hi, ?_⟩
  rw [eventMeasure, integral_prod _ hi, integral_congr_ae
    (distinct_ae.mono (fun z hz => (hsec z hz).2)), integral_const_mul, (product_mass hn).2, mul_one]

def energyMass (f : Density) (z : V × V) :=
  (‖z.1‖ ^ 2 * f z.1) * f z.2 + f z.1 * (‖z.2‖ ^ 2 * f z.2)

theorem energyMass_integral {f : Density} (hn : Normalized f) :
    Integrable (energyMass f) ∧ (∫ z, energyMass f z) = 6 := by
  have he : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (by rw [hn.energy]; norm_num)
  have hi := integrable_density hn
  refine ⟨(he.mul_prod hi).add (hi.mul_prod he), ?_⟩
  unfold energyMass
  rw [Measure.volume_eq_prod, integral_add (he.mul_prod hi) (hi.mul_prod he),
    integral_prod_mul (fun v => ‖v‖ ^ 2 * f v) f,
    integral_prod_mul f (fun v => ‖v‖ ^ 2 * f v), hn.energy, hn.mass]
  norm_num

theorem distant_bound {γ : ℝ} {b : Kernel} {ψ f : Density} (hγ : γ ≤ 0)
    (hb : AngularKernel b) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (z : V × V) (hz : 1 ≤ ‖z.1-z.2‖) :
    ‖integrand γ b ψ f z‖ ≤ 4 * hessianSup ψ * B₂ b * energyMass f z := by
  have hA := (A_bound hb hs hc z).trans (mul_le_mul_of_nonneg_left (distance_energy z)
    (mul_nonneg (mul_nonneg (by norm_num) (hessianSup_nonneg ψ)) (B_nonneg hb)))
  have hr := Real.rpow_le_one_of_one_le_of_nonpos hz hγ
  have hu := (mul_le_of_le_one_left (abs_nonneg _) hr).trans hA
  rw [integrand, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (hp _), abs_of_pos (hp _), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  unfold energyMass
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos (hp z.1) (hp z.2)).le]

end Fisher.BoltzTest
