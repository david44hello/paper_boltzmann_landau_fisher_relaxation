-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHStrip

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ T t : ℝ} {f : Flow} {b : Kernel}

/-- Exhaust the positive time interval by closed strips. Only the relative
entropy is required to be continuous at the initial time. -/
theorem entropy_initial (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ r ∈ Icc 0 T, Normalized (f r))
    (h₀ : ContinuousWithinAt (fun r => entropy (f r)) (Icc 0 T) 0)
    (ht : t ∈ Ioc 0 T) :
    entropy (f t) ≤ entropy (f 0) ∧
    (∫⁻ r in Ioc 0 t, production γ b (f r)) ≤
      ENNReal.ofReal (4 * (entropy (f 0) - entropy (f t))) := by
  let a := fun n => min t (ε n)
  have ha (n) : 0 < a n := lt_min ht.1 (ε_pos n)
  have hat (n) : a n ≤ t := min_le_left _ _
  have hal : Tendsto a atTop (𝓝 0) := by
    simpa only [min_eq_right ht.1.le] using (tendsto_const_nhds (x := t)).min ε_lim
  have he : Tendsto (fun n => entropy (f (a n))) atTop (𝓝 (entropy (f 0))) :=
    h₀.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hal,
      .of_forall fun n => ⟨(ha n).le, (hat n).trans ht.2⟩⟩)
  have hs (n) := entropy_strip hb hγ hγ' h hd hn (ha n) (hat n) ht.2
  refine ⟨ge_of_tendsto he (.of_forall fun n => (hs n).1), ?_⟩
  have heq : Ioc 0 t = ⋃ n, Icc (a n) t := by
    ext r
    constructor
    · intro hr
      obtain ⟨n,hn'⟩ := (hal.eventually (gt_mem_nhds hr.1)).exists
      exact mem_iUnion.mpr ⟨n, hn'.le, hr.2⟩
    · intro hr
      obtain ⟨n,hn'⟩ := mem_iUnion.mp hr
      exact ⟨(ha n).trans_le hn'.1, hn'.2⟩
  have hdir : Directed (· ⊆ ·) (fun n => Icc (a n) t) := by
    intro i j
    rcases le_total (a i) (a j) with hij | hij
    · exact ⟨i, Subset.rfl, Icc_subset_Icc hij le_rfl⟩
    · exact ⟨j, Icc_subset_Icc hij le_rfl, Subset.rfl⟩
  rw [heq, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun n => ?_
  apply ge_of_tendsto (ENNReal.tendsto_ofReal ((he.sub_const (entropy (f t))).const_mul 4))
  filter_upwards [hal.eventually (gt_mem_nhds (ha n))] with m hm
  exact (lintegral_mono_set (Icc_subset_Icc hm.le le_rfl)).trans (hs m).2

local instance : SFinite eventMeasure := Measure.prod.instSFinite

lemma joint_measurable (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f)
    {I : Set ℝ} (hI : MeasurableSet I) (hs : I ⊆ Ioc 0 T) :
    AEStronglyMeasurable (fun z : ℝ × Event => entropyIntegrand γ b (f z.1) z.2)
      ((volume.restrict I).prod eventMeasure) := by
  let μ := (volume.restrict I).prod eventMeasure
  have hm (v : Event → V) (hv : Continuous v) :
      AEMeasurable (fun z : ℝ × Event => f z.1 (v z.2)) μ := by
    have hc : ContinuousOn (fun z : ℝ × Event => f z.1 (v z.2)) (I ×ˢ univ) :=
      h.continuous.comp (continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn
        (fun _ hz => ⟨hs hz.1, mem_univ _⟩)
    rw [show μ = (volume.prod eventMeasure).restrict (I ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ _]
    exact (hc.aestronglyMeasurable (hI.prod MeasurableSet.univ)).aemeasurable
  have hpair (p : Event → V × V) (hp : Continuous p) :
      AEMeasurable (fun z : ℝ × Event => pairDensity (f z.1) (p z.2)) μ :=
    (hm _ hp.fst).mul (hm _ hp.snd)
  have h₁ := hpair pre continuous_fst
  have h₂ := hpair after (by unfold after post; fun_prop)
  have hσ := ((cross_measurable hb γ).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × Event → Event))).aemeasurable (μ := μ)
  exact (hσ.mul ((h₁.sub h₂).mul (h₁.div h₂).log)).aestronglyMeasurable

/-- Convert a finite extended bound into joint integrability, integrability
on almost every time slice, and a bound for the real-valued dissipation. -/
theorem dissipation_of_bound (hb : AngularKernel b) (h : Classical (.boltzmann b) γ T f)
    {I : Set ℝ} (hI : MeasurableSet I) (hs : I ⊆ Ioc 0 T) {L : ℝ} (hL : 0 ≤ L)
    (hbnd : (∫⁻ r in I, production γ b (f r)) ≤ ENNReal.ofReal (4 * L)) :
    Integrable (fun z : ℝ × Event => entropyIntegrand γ b (f z.1) z.2)
        ((volume.restrict I).prod eventMeasure) ∧
    (∀ᵐ r ∂volume.restrict I, Integrable (entropyIntegrand γ b (f r)) eventMeasure) ∧
    IntegrableOn (fun r => Povzner.dissipation γ b (f r)) I ∧
    (∫ r in I, Povzner.dissipation γ b (f r)) ≤ L := by
  let μ := (volume.restrict I).prod eventMeasure
  let F := fun z : ℝ × Event => entropyIntegrand γ b (f z.1) z.2
  have hm : AEStronglyMeasurable F μ := joint_measurable hb h hI hs
  have hn : 0 ≤ᵐ[μ] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)] with z hz
    exact production_nonneg hb (h.positive _ (hs hz)) _ _
  have hl : (∫⁻ z, ENNReal.ofReal (F z) ∂μ) ≤ ENNReal.ofReal (4 * L) := by
    rw [lintegral_prod _ hm.aemeasurable.ennreal_ofReal]
    exact hbnd
  have hi : Integrable F μ :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, hi.prod_right_ae, hi.integral_prod_left.div_const 4, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hl
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hL)).mp hl
  rw [integral_prod F hi] at hle
  unfold Povzner.dissipation
  rw [integral_div]
  change (∫ r in I, ∫ e, F (r,e) ∂eventMeasure) / 4 ≤ L
  linarith

end Fisher.BoltzH
