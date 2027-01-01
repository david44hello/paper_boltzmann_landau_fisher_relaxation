-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.AngularResults
public import Fisher.AdmissibleHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- The heat moments are normalized with respect to half Lebesgue measure. -/
def HeatMoments : Prop :=
  ∀ t > 0, ∀ n : ℕ,
    1 / 2 * (∫ x in Icc (-1:ℝ) 1, Spectral.legendre n x * heatKernel t x) =
      Real.exp (-t * (n * (n + 1 : ℝ)))

theorem heat_mode_two (hm : HeatMoments) {t : ℝ} (ht : 0 < t) :
    B₂ (heatKernel t) = 2/3 * (1 - Real.exp (-t * 6)) := by
  have h0 := hm t ht 0
  have hz (x : ℝ) : Spectral.legendre 0 x = 1 := by
    simp [Spectral.legendre, Polynomial.shiftedLegendre]
  simp [hz] at h0
  have h2 := hm t ht 2
  norm_num at h2
  have hi : IntegrableOn (heatKernel t) (Icc (-1:ℝ) 1) := by
    by_contra h; rw [integral_undef h] at h0; norm_num at h0
  have hj : IntegrableOn (fun x => Spectral.legendre 2 x * heatKernel t x) (Icc (-1:ℝ) 1) := by
    by_contra h
    rw [integral_undef h] at h2
    have hp := Real.exp_pos (-(t*6))
    norm_num at h2
    <;> linarith
  rw [moment_normalization, Spectral.B₂_eq_eigenvalue_two, Spectral.eigenvalue_eq_integral,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  simp only [sub_mul, one_mul]
  rw [integral_sub hi hj]
  rw [neg_mul]
  linarith only [h0,h2]

theorem mixture_second_mode {s δ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hd : 0 ≤ δ)
    (hb : AngularKernel (truncated s δ))
    (hheat : ∀ t > 0, AngularKernel (heatKernel t))
    (hm : HeatMoments) (hr : Represents heatKernel (omegaWeight s) δ (truncated s δ)) :
    SecondMode s δ := by
  let g : Pair → ℝ := fun p => 1 - cosine p ^ 2
  have hpos (p : Pair) : 0 ≤ g p := by
    dsimp [g]
    have hp := cosine_mem p
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hp.1)]
  have hcos : Continuous cosine := by unfold cosine; fun_prop
  have hmeas : Measurable (fun p : Pair × ℝ => heatKernel p.2 (cosine p.1)) :=
    hr.measurable.comp (measurable_snd.prodMk (hcos.measurable.comp measurable_fst))
  have hg : Measurable g := measurable_const.sub (hcos.measurable.pow_const _)
  have hi := pair_mixture pairMeasure cosine g heatKernel (omegaWeight s) (truncated s δ) δ
    ((hg.comp measurable_fst).mul
      (hmeas.mul (hr.weight.comp measurable_snd))).aestronglyMeasurable
    (fun p t ht => mul_nonneg (hpos p) (mul_nonneg (hr.nonneg t ht _ (cosine_mem p))
      (hr.weight_nonneg t ht))) hr.formula (RoundMoment.radial_integrable hb)
  unfold SecondMode
  rw [← RoundMoment.radial_integral hb]
  change (∫ x, g x * truncated s δ (cosine x) ∂pairMeasure) = _
  rw [← hi.2, partialSymbol, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := hd.trans_lt ht
  change (∫ p, RoundMoment.radial (heatKernel t) p ∂pairMeasure) * _ = _
  rw [RoundMoment.radial_integral (hheat t ht'), heat_mode_two hm ht']
  ring

end Fisher
