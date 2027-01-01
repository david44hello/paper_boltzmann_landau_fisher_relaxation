-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Covariance

/-- The probability law with density f when f is normalized. -/
def velocityLaw (f : Density) : Measure V := volume.withDensity (fun x => ENNReal.ofReal (f x))

def variances (f : Density) (i : Fin 3) : ℝ := ∫ x : V, x i ^ 2 ∂velocityLaw f

/-- Off-diagonal second moments vanish in the chosen frame. -/
def Principal (f : Density) : Prop :=
  ∀ i j : Fin 3, i ≠ j → (∫ x : V, x i * x j ∂velocityLaw f) = 0

/-- The score computed from a weak gradient of the square root, set to zero
where the density vanishes. -/
def rootScore (f : Density) (g : V → V) (x : V) : V :=
  (2 / Real.sqrt (f x)) • g x

variable {f : Density} {g : V → V}

theorem density_integrable (hf : Normalized f) : Integrable f :=
  Integrable.of_integral_ne_zero (by rw [hf.mass]; exact one_ne_zero)

theorem law_probability (hf : Normalized f) : IsProbabilityMeasure (velocityLaw f) := by
  constructor
  rw [velocityLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable hf) hf.nonneg, hf.mass]
  simp

theorem integral_law (hf : Normalized f) (φ : Density) :
    (∫ x, φ x ∂velocityLaw f) = ∫ x, f x * φ x := by
  rw [velocityLaw, integral_withDensity_eq_integral_toReal_smul₀
    (density_integrable hf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem integrable_law (hf : Normalized f) (φ : Density) :
    Integrable φ (velocityLaw f) ↔ Integrable (fun x => f x * φ x) := by
  rw [velocityLaw, integrable_withDensity_iff_integrable_smul₀'
    (density_integrable hf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hf.nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem law_energy (hf : Normalized f) : (∫ x, ‖x‖ ^ 2 ∂velocityLaw f) = 3 := by
  rw [integral_law hf]
  simpa only [mul_comm] using hf.energy

theorem law_second (hf : Normalized f) : MemLp (fun x : V => x) 2 (velocityLaw f) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  exact Integrable.of_integral_ne_zero (by rw [law_energy hf]; norm_num)

theorem law_axes (hf : Normalized f) (hp : Principal f) :
    Axes (velocityLaw f) (variances f) := by
  refine ⟨law_second hf, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [integral_law hf]
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have he := L.integral_comp_comm hf.meanInt
    rw [hf.mean, map_zero] at he
    exact he
  · by_cases hij : i = j
    · subst j
      simp [variances, sq]
    · simpa [hij] using hp i j hij
  · have hc (i : Fin 3) : MemLp (fun x : V => x i) 2 (velocityLaw f) :=
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' (law_second hf)
    exact (integral_sq_coords (F := fun x => x) hc).symm.trans (law_energy hf)

theorem root_score_smul (hf : Normalized f)
    (hz : ∀ᵐ x, f x = 0 → g x = 0) :
    ∀ᵐ x, Real.sqrt (f x) • rootScore f g x = (2 : ℝ) • g x := by
  filter_upwards [hf.nonneg, hz] with x hx hzero
  by_cases h : f x = 0
  · simp [hzero h, rootScore]
  · rw [rootScore, smul_smul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm h))).ne']

theorem root_score_identity (hf : Normalized f) (hz : ∀ᵐ x, f x = 0 → g x = 0) :
    (fun x => f x * ‖rootScore f g x‖ ^ 2) =ᵐ[volume] (fun x => 4 * ‖g x‖ ^ 2) := by
  filter_upwards [hf.nonneg, root_score_smul hf hz] with x hx he
  have he' := congrArg (fun u : V => ‖u‖ ^ 2) he
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hx] at he'
  norm_num at he'
  exact he'

theorem root_score_square (hf : Normalized f) (hg : RootGrad f g)
    (hz : ∀ᵐ x, f x = 0 → g x = 0) : MemLp (rootScore f g) 2 (velocityLaw f) := by
  have hm : AEStronglyMeasurable (rootScore f g) volume := by
    have hs := (density_integrable hf).aestronglyMeasurable.aemeasurable.sqrt
    exact (aemeasurable_const.div hs).aestronglyMeasurable.smul hg.2.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (rootScore f g) (velocityLaw f) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm', integrable_law hf]
  have hi := (memLp_two_iff_integrable_sq_norm hg.2.aestronglyMeasurable).mp hg.2
  exact (hi.const_mul 4).congr (root_score_identity hf hz).symm

theorem relative_root (hf : Normalized f) (hz : ∀ᵐ x, f x = 0 → g x = 0) :
    relative (velocityLaw f) (rootScore f g) = relativeInfo f g := by
  rw [relative, integral_law hf, relativeInfo]
  apply integral_congr_ae
  filter_upwards [hf.nonneg, root_score_smul hf hz] with x hx he
  rw [← he, ← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hx]

theorem weak_score_of_gradient (hf : Normalized f)
    (h : WeakGrad f (fun x => (2 * Real.sqrt (f x)) • g x)) :
    WeakScore (velocityLaw f) (rootScore f g) := by
  intro w φ hc hs
  rw [integral_law hf, integral_law hf, ← h.2.2 w φ hc hs]
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with x hx
  simp only [rootScore, real_inner_smul_left]
  by_cases hz : f x = 0
  · simp [hz]
  · have hpos := (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm hz))).ne'
    field_simp
    rw [Real.sq_sqrt hx]

end Fisher.Covariance
