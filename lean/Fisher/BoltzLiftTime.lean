-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftLimit
public import Fisher.BoltzLiftWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

theorem background_integrable : Integrable background := by
  have hi : Integrable (fun v : V => (1 + ‖v‖ ^ 2) ^ (-(12 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  convert hi using 1
  ext v
  rw [show -(12 : ℝ) / 2 = -((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

theorem scoreInfo_limit {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    {C : ℝ} (hs : ∀ n, ScoreBounds (regularize n f) C) :
    Tendsto (fun n => scoreInfo (regularize n f)) atTop (𝓝 (scoreInfo f)) := by
  unfold scoreInfo
  refine tendsto_integral_of_dominated_convergence _ ?_ (background_integrable.const_mul C)
    ?_ (ae_of_all _ fun v => ((score_lim hf hp v).norm.pow 2).mul (regularize_lim f v))
  · intro n
    have hm : Measurable (gradient (logD (regularize n f))) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
    exact ((hm.norm.pow_const (2 : ℕ)).mul
      (regularize_smooth hf n).continuous.measurable).aestronglyMeasurable
  · intro n
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (regularize_pos hp n v).le)]
    exact (hs n).fisher v

def errorRate (C : ℝ) (A : Density) (n : ℕ) (f : Flow) (t : ℝ) : ℝ :=
  ∫ v, remainder C A n (f t) v

/-- The relative size of the added background is at most one and tends
to zero wherever the original density is positive. -/
theorem error_limit {a c : ℝ} {f : Flow} {A : Density}
    (hcont : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v) (hA : Integrable A) (C : ℝ) :
    (∀ n, IntegrableOn (errorRate C A n f) (Icc a c)) ∧
      Tendsto (fun n => ∫ t in Icc a c, errorRate C A n f t) atTop (𝓝 0) := by
  let μ := (volume.restrict (Icc a c)).prod (volume : Measure V)
  let R := fun n (z : ℝ × V) => remainder C A n (f z.1) z.2
  let B := fun z : ℝ × V => C * (3 * A z.2)
  have hi : Integrable B μ := ((hA.const_mul 3).const_mul C).comp_snd _
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Icc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    have h₁ : Continuous (fun z : ℝ × V => ε n * background z.2) :=
      continuous_const.mul (background_smooth.continuous.comp continuous_snd)
    have h₂ : ContinuousOn (fun z : ℝ × V => ε n * background z.2 / regularize n (f z.1) z.2)
        (Icc a c ×ˢ univ) :=
      h₁.continuousOn.div (hcont.add h₁.continuousOn)
        (fun z hz => (regularize_pos (hp z.1 hz.1) n z.2).ne')
    refine AEStronglyMeasurable.mul ?_ hi.aestronglyMeasurable
    rw [show μ = (volume.prod (volume : Measure V)).restrict (Icc a c ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ _]
    exact h₂.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hle (n : ℕ) : ∀ᵐ z ∂μ, ‖R n z‖ ≤ ‖B z‖ := by
    filter_upwards [ht] with z hz
    have h := ratio_bound (hp _ hz) n z.2
    change ‖ε n * background z.2 / regularize n (f z.1) z.2 * B z‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hr (n : ℕ) : Integrable (R n) μ := hi.mono (hm n) (hle n)
  refine ⟨fun n => (hr n).integral_prod_left, ?_⟩
  have hl : Tendsto (fun n => ∫ z, R n z ∂μ) atTop (𝓝 (∫ _ : ℝ × V, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ hm hi.norm hle ?_
    filter_upwards [ht] with z hz
    have h := ((ε_lim.mul_const (background z.2)).div (regularize_lim (f z.1) z.2)
      (hp z.1 hz z.2).ne').mul_const (B z)
    simpa [R, remainder, B] using h
  rw [integral_zero] at hl
  exact hl.congr' (Eventually.of_forall fun n => integral_prod (R n) (hr n))

def fisherRate (T : ℝ) (f : Flow) (n : ℕ) (t : ℝ) : ℝ :=
  pairing (regularize n (f t)) (timeD T f t)

/-- Regularized chain rule on a closed time strip. -/
structure TimeVariation (T : ℝ) (f : Flow) (a c : ℝ) (n : ℕ) : Prop where
  ac : AbsolutelyContinuousOnInterval (fun t => -scoreInfo (regularize n (f t))) a c
  derivative : deriv (fun t => -scoreInfo (regularize n (f t))) =ᵐ[volume.restrict (Icc a c)]
    fisherRate T f n

theorem TimeVariation.integrable {a c T : ℝ} {f : Flow} {n : ℕ}
    (h : TimeVariation T f a c n) (hac : a ≤ c) :
    IntegrableOn (fisherRate T f n) (Icc a c) :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp h.ac.intervalIntegrable_deriv).congr
    h.derivative

theorem TimeVariation.integral {a c T : ℝ} {f : Flow} {n : ℕ}
    (h : TimeVariation T f a c n) (hac : a ≤ c) :
    (∫ t in Icc a c, fisherRate T f n t) =
      scoreInfo (regularize n (f a)) - scoreInfo (regularize n (f c)) := by
  have he := h.ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hac, ← integral_Icc_eq_integral_Ioc] at he
  rw [← integral_congr_ae h.derivative, he]
  ring

end Fisher.BoltzLift
