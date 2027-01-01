-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.DirectSpectrumCircle
public import Fisher.DirectSpectrumKernel
public import Fisher.Curvature
public import Fisher.RoundGrad

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.DirectSpectrum

open Variation

def differenceSq (u : Density) (p : Pair) := (u p.2 - u p.1) ^ 2

lemma differenceSq_cont {u : Density} (hu : COne u) : Continuous (differenceSq u) :=
  ((hu.cont.comp continuous_snd).sub (hu.cont.comp continuous_fst)).pow 2

private lemma truncate_kernel {b : Kernel} (hb : AngularKernel b) (n : ℕ) :
    AngularKernel (fun c => min (b c) (n:ℝ)) := by
  have hm : Measurable (fun c => min (b c) (n:ℝ)) := hb.1.min measurable_const
  have hp (c : ℝ) (hc : c ∈ Icc (-1:ℝ) 1) : 0 ≤ min (b c) (n:ℝ) :=
    le_min (hb.2.1 c hc) (Nat.cast_nonneg _)
  have hw (c : ℝ) (hc : c ∈ Icc (-1:ℝ) 1) : 0 ≤ 1 - c ^ 2 := by
    linarith only [sq_le_sq' hc.1 hc.2]
  refine ⟨hm, hp, Integrable.mono_nonneg hb.2.2
    (Measurable.mul (by fun_prop) hm).aestronglyMeasurable ?_ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    exact mul_nonneg (hw c hc) (hp c hc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw c hc)

/-- After averaging over frames, integrating the initial phase along the
great circle multiplies the fixed-angle average by the length of the interval. -/
theorem phase_integral {F : Pair → ℝ} (hF : Continuous F) (θ : ℝ) (p : Pair)
    (hp : cosine p = Real.cos θ) :
    Integrable (fun R => ∫ t in (0:ℝ)..Real.pi,
      F (turnPair R (equator t, equator (t + θ)))) frames ∧
    (∫ R, (∫ t in (0:ℝ)..Real.pi, F (turnPair R (equator t, equator (t + θ)))) ∂frames) =
      Real.pi * ∫ R, F (turnPair R p) ∂frames := by
  let J : ℝ → Orth → ℝ := fun t R => F (turnPair R (equator t, equator (t + θ)))
  have hc : Continuous (Function.uncurry J) :=
    hF.comp (turnPair_continuous continuous_snd
      ((equator_cont.comp continuous_fst).prodMk
        (equator_cont.comp (continuous_fst.add continuous_const))))
  have hi : Integrable (Function.uncurry J)
      ((volume.restrict (Icc (0:ℝ) Real.pi)).prod frames) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have he (t : ℝ) : (∫ R, J t R ∂frames) = ∫ R, F (turnPair R p) ∂frames :=
    average_eq F _ p ((equator_cosine t θ).trans hp.symm)
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ R, (∫ t in Icc (0:ℝ) Real.pi, J t R) ∂frames) = _
  rw [← integral_integral_swap (f := J) hi]
  simp_rw [he]
  rw [setIntegral_const, Real.volume_real_Icc_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]

section
variable (bound : ∀ {v : ℝ → ℝ} (_hv : ContDiff ℝ 1 v) (_hp : Function.Periodic v Real.pi)
    (θ : ℝ), (∫ t in (0:ℝ)..Real.pi, (v (t+θ)-v t)^2) ≤
      Real.sin θ ^ 2 * (∫ t in (0:ℝ)..Real.pi, (deriv v t)^2))
include bound

/-- Fixed-angle estimate for the mean square increment of an even function. -/
theorem average_difference {u : Density} (hu : COne u) (he : EvenSphere u) (p : Pair) :
    (∫ R, differenceSq u (turnPair R p) ∂frames) ≤
      (1 - cosine p ^ 2) * ((∫ x : Sphere, qGrad u x ∂surf) / 2) := by
  let θ := Real.arccos (cosine p)
  have hc : cosine p = Real.cos θ :=
    (Real.cos_arccos (cosine_mem p).1 (cosine_mem p).2).symm
  have hs : Real.sin θ ^ 2 = 1 - cosine p ^ 2 := by
    rw [hc]
    linarith only [Real.sin_sq_add_cos_sq θ]
  let q : Pair := (equator 0, equator (0 + Real.pi / 2))
  have hq : cosine q = Real.cos (Real.pi / 2) := equator_cosine _ _
  have h₁ := phase_integral (differenceSq_cont hu) θ p hc
  have h₂ := phase_integral (slopeSq_cont hu) (Real.pi / 2) q hq
  have h := integral_mono h₁.1 (h₂.1.const_mul (Real.sin θ ^ 2)) (by
    intro R
    have hR := bound (along_contDiff hu R) (along_periodic he R) θ
    simp_rw [along_deriv_sq hu] at hR
    exact hR)
  rw [integral_const_mul, h₁.2, h₂.2,
    average_slope hu q (hq.trans Real.cos_pi_div_two), hs, mul_left_comm _ Real.pi] at h
  exact le_of_mul_le_mul_left h Real.pi_pos

/-- The sharp even Dirichlet form inequality, with no cutoff on the angular weight. -/
theorem dirichlet {u : Density} (hu : COne u) (he : EvenSphere u)
    {b : Kernel} (hb : AngularKernel b) :
    Integrable (pairCost (differenceSq u) b) pairMeasure ∧
    (∫ p, pairCost (differenceSq u) b p ∂pairMeasure) ≤
      B₂ b / 2 * (∫ x : Sphere, qGrad u x ∂surf) := by
  obtain ⟨hi, h⟩ := integrate_average (differenceSq_cont hu) (fun _ => sq_nonneg _)
    (average_difference bound hu he) hb
  refine ⟨hi, h.trans_eq ?_⟩
  ring

/-- Square-root jump bound for the full angular kernel. -/
theorem root_jump {b : Kernel} (hb : AngularKernel b) {f : Density}
    (hf : PositiveSphere f) (he : EvenSphere f) :
    Integrable (pairCost (differenceSq (rootD f)) b) pairMeasure ∧
    (∫ p, pairCost (differenceSq (rootD f)) b p ∂pairMeasure) ≤ B₂ b / 8 * sFisher f := by
  have hr : COne (rootD f) := fun x => (Smooth.one hf.1 x).sqrt (hf.2 x).ne'
  have hre : EvenSphere (rootD f) := fun x => congrArg Real.sqrt (he x)
  have hinfo : 4 * (∫ x : Sphere, qGrad (rootD f) x ∂surf) = sFisher f := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (root_gradient_square hf))
  obtain ⟨hi,h⟩ := dirichlet bound hr hre hb
  refine ⟨hi, h.trans_eq ?_⟩
  rw [← hinfo]
  ring

/-- The bounded-kernel spectral inequality follows from the scalar estimate
on π-periodic functions by averaging over great circles. -/
theorem spectrum {b : Kernel} (hb : AngularKernel b) : BoundedSpectrum b := by
  intro f hf he n
  exact root_jump bound (truncate_kernel hb n) hf he

end

end Fisher.DirectSpectrum
