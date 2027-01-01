-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannRelaxation
public import Fisher.LandauRelaxation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Povzner
variable {g : Density} {u : ℝ → LOne} {G : ℝ → V → V}
    {R : WeakCollision} {D : WeakDissipation} {φ : ℝ → ℝ} {T γ : ℝ}
    {b : Kernel}

theorem WeakEvolution.real_entropy (h : WeakEvolution g u G R D φ) (hT : 0 < T)
    (hm : AEMeasurable (fun t => D (u t) (G t)) (volume.restrict (Ioc 0 T))) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), D (u t) (G t) < ⊤) ∧
    IntegrableOn (fun t => (D (u t) (G t)).toReal) (Ioc 0 T) ∧
    entropy (u T) + (∫ t in Ioc 0 T, (D (u t) (G t)).toReal) ≤ entropy g := by
  have he := h.entropy_bound T hT
  have hi : (∫⁻ t in Ioc 0 T, D (u t) (G t)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (le_add_self.trans he) ENNReal.ofReal_lt_top)
  have hp := ae_lt_top' hm hi
  refine ⟨hp,integrable_toReal_of_lintegral_ne_top hm hi,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hi] at ht
  rw [integral_toReal hm hp]
  have hg : Normalized g := by simpa using h.normalized 0 le_rfl
  have hc : 0 ≤ entropy g := by
    by_contra! hn
    have : entropy g = 0 := integral_undef (by
      intro hx
      exact hn.not_ge (relative_entropy_nonneg hg hx))
    exact hn.ne this
  have huv : Normalized (u T : Density) := by
    simpa only [WeakTime.patch_pos g u hT] using h.normalized T hT.le
  rwa [ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (relative_entropy_nonneg huv (h.finite T hT))] at ht

lemma boltzProduction_congr {f k : Density} (he : f =ᵐ[volume] k) :
    boltzProduction γ b f = boltzProduction γ b k := by
  have hp : ∀ᵐ e ∂eventMeasure, pairDensity f (pre e) = pairDensity k (pre e) := by
    have hh : ∀ᵐ z : V × V, pairDensity f z = pairDensity k z := by
      rw [Measure.volume_eq_prod]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
        Measure.quasiMeasurePreserving_snd.ae he] with z h₁ h₂
      exact congrArg₂ (· * ·) h₁ h₂
    exact Measure.quasiMeasurePreserving_fst.ae hh
  have hq : ∀ᵐ e ∂eventMeasure, pairDensity f (after e) = pairDensity k (after e) :=
    reverse_preserving.quasiMeasurePreserving.ae hp
  unfold boltzProduction
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hp,hq] with e h₁ h₂
  rw [h₁,h₂]

lemma boltzProduction_measurable {f : Flow} (hf : Measurable (Function.uncurry f))
    (hb : AngularKernel b) : Measurable (fun t => boltzProduction γ b (f t)) := by
  have hd {p : Event → V × V} (hp : Measurable p) :
      Measurable (fun z : ℝ × Event => pairDensity (f z.1) (p z.2)) :=
    (hf.comp (measurable_fst.prodMk (hp.fst.comp measurable_snd))).mul
      (hf.comp (measurable_fst.prodMk (hp.snd.comp measurable_snd)))
  have hx := hd (p := pre) measurable_fst
  have hy := hd (p := after) measurable_reverseEvent.fst
  have hm {x y : ℝ × Event → ℝ} (h : Measurable x) (k : Measurable y) :
      Measurable (fun z => extendedProduction (x z) (y z)) := by
    have hx' := measurableSet_eq_fun h (measurable_const (a := (0:ℝ)))
    have hy' := measurableSet_eq_fun k (measurable_const (a := (0:ℝ)))
    exact Measurable.ite ((hx'.inter hy'.compl).union (hx'.compl.inter hy'))
      measurable_const ((h.sub k).mul (h.div k).log).ennreal_ofReal
  have hh := ((cross_measurable hb γ).ennreal_ofReal.comp measurable_snd).mul (hm hx hy)
  haveI : SFinite eventMeasure := Measure.prod.instSFinite
  exact (Measurable.lintegral_prod_right' hh).div_const _

theorem boltzmann_entropy_real (hb : AngularKernel b)
    (h : WeakEvolution g u G R (boltzmannProduction γ b) φ) (hT : 0 < T) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), boltzProduction γ b (u t) < ⊤) ∧
    IntegrableOn (fun t => (boltzProduction γ b (u t)).toReal) (Ioc 0 T) ∧
    entropy (u T) + (∫ t in Ioc 0 T, (boltzProduction γ b (u t)).toReal) ≤ entropy g := by
  obtain ⟨f,hf,he⟩ := h.representative
  refine h.real_entropy hT ((boltzProduction_measurable (γ := γ) hf hb).aemeasurable.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact boltzProduction_congr (he t ht.1)

end Fisher
