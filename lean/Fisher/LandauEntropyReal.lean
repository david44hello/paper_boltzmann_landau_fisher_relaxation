-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.CDHWeak
public import Fisher.WeakEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo WeakTime LandauExtension
variable {γ H K T : ℝ} {g : Density} {u : ℝ → LOne}
  {G : ℝ → V → V} {F : ℕ → Flow}

theorem LandauSolution.global_weak (h : LandauSolution γ H K g F u G) :
    GlobalWeak γ (entropy g) (patch g u) := by
  have hw := h.solution
  refine ⟨hw.normalized,?_,?_,by rw [patch_zero],⟨G,?_,?_⟩,?_⟩
  · obtain ⟨f,hf,he⟩ := hw.representative
    have hm := (Covariance.density_integrable h.initial.normalized).aemeasurable
    refine ⟨fun t => if t = 0 then hm.mk g else f t,?_,?_⟩
    · change Measurable (fun z : ℝ × V => (if z.1 = 0 then hm.mk g else f z.1) z.2)
      simp only [ite_apply]
      exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (hm.measurable_mk.comp measurable_snd) hf
    · intro t ht
      rcases ht.eq_or_lt with rfl|hp
      · simpa only [ite_true,patch_zero] using hm.ae_eq_mk.symm
      · dsimp only
        rw [ite_eq_right hp.ne',patch_pos _ _ hp]
        exact he t hp
  · intro t ht
    rcases ht.eq_or_lt with rfl|hp
    · rw [patch_zero]
      exact h.initial.entropy_recovery.base
    · rw [patch_pos _ _ hp]
      exact hw.finite t hp
  · intro t ht
    rw [patch_pos _ _ ht]
    exact (hw.estimate t ht).rootGrad
  · intro T ht
    rw [patch_zero,patch_pos _ _ ht]
    have he : EqOn (fun t => WeakLandau.production γ (patch g u t) (G t))
        (fun t => WeakLandau.production γ (u t) (G t)) (Ioc 0 T) := by
      intro t hp
      dsimp only
      rw [patch_pos _ _ hp.1]
    rw [setLIntegral_congr_fun measurableSet_Ioc he]
    exact hw.entropy_bound T ht
  · intro T ht ψ hd hc
    obtain ⟨hi,hj,hq⟩ := hw.equation T ht ψ hd hc
    have he : EqOn (fun t => landauCollision γ ψ (u t))
        (fun t => landauCollision γ ψ (patch g u t)) (Ioc 0 T) := by
      intro t hp
      dsimp only
      rw [patch_pos _ _ hp.1]
    refine ⟨hi.congr_fun he measurableSet_Ioc,
      hj.congr_fun (fun t ht => congrArg (· ^ 2) (he ht)) measurableSet_Ioc,?_⟩
    rw [patch_zero,patch_pos _ _ ht,← setIntegral_congr_fun measurableSet_Ioc he]
    exact hq

theorem landau_entropy_real (h : LandauSolution γ H K g F u G) (hT : 0 < T) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), WeakLandau.production γ (u t) (G t) < ⊤) ∧
    IntegrableOn (fun t => (WeakLandau.production γ (u t) (G t)).toReal) (Ioc 0 T) ∧
    entropy (u T) + (∫ t in Ioc 0 T, (WeakLandau.production γ (u t) (G t)).toReal) ≤
      entropy g := by
  have hg (t) (ht : 0 < t) : RootGrad (patch g u t) (G t) := by
    rw [patch_pos _ _ ht]
    exact (h.solution.estimate t ht).rootGrad
  have hm := h.global_weak.production_measurable hg
  have hm' := (aemeasurable_restrict_of_measurable_subtype (μ := volume)
    (f := fun t => WeakLandau.production γ (patch g u t) (G t)) measurableSet_Ioi hm).mono_measure
    (Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ioi 0 from Ioc_subset_Ioi_self) le_rfl)
  refine h.solution.real_entropy hT (hm'.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change WeakLandau.production γ (patch g u t) (G t) = _
  rw [patch_pos _ _ ht.1]

end Fisher
