-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.HeatIdentify
public import Fisher.HeatModes
public import Fisher.Variation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open HeatIdentify

variable {s θ δ : ℝ} {f : Density} {F : Flow}

theorem heat_series : HeatKernel heatKernel := heatKernel_sphericalHeat

theorem heat_continuous : ContinuousHeat heatKernel := continuousHeat_sphericalHeat

theorem omega_bernstein (hs : 0 < s) (hs1 : s < 1) :
    BernsteinWeight s (omegaWeight s) :=
  ⟨omega_measurable hs,fun _ ht => (omega_pos hs hs1 ht).le,
    fun z hz => ((bernstein_exact hs hs1 z hz).2).symm⟩

theorem subordination_pointwise (hs : 0 < s) (hs1 : s < 1)
    {x : ℝ} (hx : x ∈ Ico (-1:ℝ) 1) :
    IntegrableOn (fun t => heatKernel t x * omegaWeight s t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), heatKernel t x * omegaWeight s t) = sinePower s x :=
  ⟨integrable_off_pole hs hs1 heat_series (omega_bernstein hs hs1) heat_continuous hx,
    identify_sphericalHeat hs hs1 (omega_bernstein hs hs1) hx⟩

theorem subordination (hs : 0 < s) (hs1 : s < 1) : Subordination s := by
  have hw := omega_bernstein hs hs1
  refine ⟨⟨heat_series.measurable,hw.measurable,heat_series.nonneg,hw.nonneg,
    off_poles.mono fun p hp => subordination_pointwise hs hs1 ⟨hp.1.le,hp.2⟩⟩,?_⟩
  intro u hu
  exact ⟨heat_series.measurable,hw.measurable,fun _ ht => heat_series.nonneg _ (hu.trans ht),
    fun _ ht => hw.nonneg _ (hu.trans ht), ae_of_all _ fun p =>
      ⟨integrable_cutoff hs hs1 heat_series hw heat_continuous hu (cosine_mem p),rfl⟩⟩

theorem heat_angular (t : ℝ) (ht : 0 < t) : AngularKernel (heatKernel t) := by
  have hc : Continuous (fun x : ℝ => 1 - x^2) := by fun_prop
  exact ⟨heat_series.measurable.comp (measurable_const.prodMk measurable_id),
    heat_series.nonneg t ht,
    (hc.continuousOn.mul (heat_continuous t ht)).integrableOn_compact isCompact_Icc⟩

theorem cutoff_smooth (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (truncated s δ) (Icc (-1:ℝ) 1) :=
  contDiffOn_cutoff hs hs1 heat_series (omega_bernstein hs hs1) heat_continuous hδ

theorem cutoff_angular (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) :
    AngularKernel (truncated s δ) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel p.2 p.1 * omegaWeight s p.2) :=
    (heat_series.measurable.comp (measurable_snd.prodMk measurable_fst)).mul
      ((omega_measurable hs).comp measurable_snd)
  have hc : Continuous (fun x : ℝ => 1 - x^2) := by fun_prop
  refine ⟨(hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi δ))).measurable, ?_,
    (hc.continuousOn.mul (cutoff_smooth hs hs1 hδ).continuousOn).integrableOn_compact
      isCompact_Icc⟩
  intro x hx
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun t ht => mul_nonneg (heat_series.nonneg t (hδ.trans ht) x hx)
    (omega_pos hs hs1 (hδ.trans ht)).le

theorem cutoff_second_mode (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) :
    SecondMode s δ :=
  mixture_second_mode hs hs1 hδ.le (cutoff_angular hs hs1 hδ) heat_angular
    heat_series.moment ((subordination hs hs1).cutoff δ hδ)

theorem cutoff_family {p : ℝ} (hp : 1 < p) :
    Scatter.CutoffFamily p (truncated (Scatter.s p)) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have hw := omega_bernstein hs hs1
  exact ⟨fun _ hd => (cutoff_smooth hs hs1 hd).continuousOn,
    fun _ hx => antitoneOn_cutoff hs hs1 heat_series hw heat_continuous hx,
    fun _ he => tendstoUniformlyOn_cutoff hs hs1 heat_series hw heat_continuous he.1,
    tendsto_cutoff_pole hs hs1 heat_series hw heat_continuous⟩

/-- Convexity and first variation along the actual heat semigroup. -/
theorem SphericalHeat.variation (hf : PositiveSphere f) (e : SphericalHeat f heatKernel F) :
    HeatVariation f heatKernel F := by
  refine ⟨fun t ht => Variation.fisher_convex hf (e.smooth t ht), ?_⟩
  intro t ht
  have hm := Variation.Markov.of_mass hf (e.smooth t ht) (heat_angular t ht).1
    (heat_series.nonneg t ht) (e.action t ht) (e.normalized t ht)
  exact hm.variation hf (e.action t ht)

/-- Theorem 4.1 from the classical heat equation and spherical calculus. -/
theorem heat_superlinear (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f)
    (e : SphericalHeat f heatKernel F) (hc : ∀ t > 0, RoundCalculus (F t)) :
    Superlinear s θ f :=
  spherical_dissipation hs hs1 hθ hθs hf he ⟨F,e,e.variation hf,hc⟩
    (subordination hs hs1) (fun _ hd => cutoff_angular hs hs1 hd)

end Fisher
