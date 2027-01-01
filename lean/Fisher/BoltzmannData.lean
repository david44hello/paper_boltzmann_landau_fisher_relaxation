-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzH
public import Fisher.Continuation
public import Fisher.KernelVersions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open InitApprox

variable {b : Kernel} {γ s H T A B L : ℝ} {f : Flow} {g : Density}

/-- Construct the actual entropy law from the equation, including the
almost-everywhere finiteness required to test near grazing angles. -/
theorem RegularBoltzmann.entropic (h : RegularBoltzmann b γ T f)
    (hb : AngularKernel b) (hγ : γ ∈ Ioc (-3:ℝ) 0)
    (hp : Prepared (f 0)) (hm : Measurable (Function.uncurry f))
    (hc : InitialControl f) (hh : entropy (f 0) ≤ H) : SmoothBoltzmann b γ T H f := by
  have hi := Covariance.entropy_integrable hp.normalized hp.rootGrad
  obtain ⟨_,hd,hn,he,hb'⟩ := BoltzH.entropy_law hb hγ.1 hγ.2 h.classical h.decay
    h.normalized (hc.entropy.mono Icc_subset_Ici_self) hi
  refine ⟨⟨h.classical,h.decay,hm,h.normalized,hi,hh,hd,hn,he⟩,?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hb'

/-- The estimates rule out a finite maximal time. Only the regime strictly
above combined order −2 uses the continuation criterion. -/
theorem global_boltzmann (hc : BoltzmannTheory) (hg : SphereAnalysis)
    (r : BoltzmannRange b γ s A L) (h : PowerComparison b s A B)
    (hn : γ < 0) (hl : -2 < γ+2*s) (hp : Prepared g) (hh : entropy g ≤ H) :
    ∃ f : Flow, f 0 = g ∧ GlobalBoltzmann b γ H f := by
  have hb := r.allowed.2.2.1
  obtain ⟨f,hf,hm,hi,hmax⟩ := hc b γ s ⟨r.allowed.1,hn⟩ ⟨r.exponent,r.subunit⟩ hl hb
    (h.versions r.exponent hb) g hp.normalized hp.smooth hp.lower (hp.lower_ball 1)
    (fun q _ => (hp.weighted (polynomial_weight q)).2) hp.tail
  have lift {t} (ht : RegularBoltzmann b γ t f) : SmoothBoltzmann b γ t H f :=
    ht.entropic hb ⟨r.allowed.1,hn.le⟩ (by rwa [hf]) hm hi (by rwa [hf])
  rcases hmax with hglob|⟨S,hS,hreg,hbad⟩
  · exact ⟨f,hf,fun T hT => lift (hglob T hT),hi⟩
  exact (hbad (continuation_bounds r (fun t ht => lift (hreg t ht)) hS hi hg hl)).elim

end Fisher
