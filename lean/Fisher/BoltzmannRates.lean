-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannGrowth
public import Fisher.LandauRates

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder
variable {b : Kernel} {T H γ q t A s L : ℝ} {f : Flow}

theorem physical_range (h : SphereAnalysis) {p : ℝ} (hp : 1 < p) :
    BoltzmannRange (collisionKernel p) (1-4*Scatter.s p) (Scatter.s p)
      (Scatter.cLower p) (best (collisionKernel p)) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have hm := physical_margin_best h hp
  exact ⟨⟨by linarith, by linarith, kernel_angular hp, kernel_second_positive hp⟩,
    hs, hs1, Scatter.cLower_pos hp, physical_lower hp, hm.1, hm.2⟩

namespace BoltzmannRange

theorem coefficient (h : BoltzmannRange b γ s A L) (H : ℝ) :
    0 < boltzmannKappa H A s γ L := boltzmannKappa_pos H h.scale h.subunit h.margin

theorem decay (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hl : BoltzmannLifting)
    (hf : SmoothBoltzmann b γ T H f) :
    ∀ θ ∈ Ioc 0 s, FisherDecay f T γ (boltzmannKappa H A s γ L) θ := by
  intro θ hθ u v hu huv hvT
  obtain ⟨h₁,h₂,hb,hB⟩ := h.allowed
  exact universal_boltzmann h₁ h₂ (hf.ceiling ((hu.trans huv).le.trans hvT))
    h.exponent h.subunit hb hB h.scale h.lower h.margin h.cert hf.classical hf.decay hf.strip
    hl (subordination h.exponent h.subunit) hg.heat hθ.1 hθ.2 u v hu huv hvT

theorem creation_raw (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hl : BoltzmannLifting)
    (hf : SmoothBoltzmann b γ T H f) (ht : t ∈ Ioc 0 T) :
    smoothInfo (f t) ≤ (s*boltzmannKappa H A s γ L)^(-1/s) *
      (∫ r in Ioc 0 t, moment ((2-γ)/s) (f r) ^ (-s)) ^ (-1/s) :=
  fisher_creation_raw (h.decay hg hl hf s ⟨h.exponent,le_rfl⟩) hf.strip.toFiniteFlow
    h.allowed.2.1 h.exponent h.subunit.le (h.coefficient H) ht.1 ht.2

theorem creation (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (hl : BoltzmannLifting) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothBoltzmann b γ T H f →
      MomentAtZero f T (initialOrder γ s) → ∀ t ∈ Ioc 0 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment (initialOrder γ s) (f 0)) * creationRate γ s t := by
  have ha := h.allowed
  obtain ⟨C,hC,hp⟩ := boltzmann_propagation ⟨ha.1,ha.2.1⟩
    (order_of_initial h.exponent h.subunit.le (le_refl (initialOrder γ s)))
  have hk := h.coefficient H
  refine ⟨_,creationConstant_pos h.exponent hk ha.2.2.2 hC γ H,?_⟩
  intro T f hf hm t ht
  have hT := ht.1.le.trans ht.2
  exact creation_from_growth (hp ha hf hm) hf.strip.toFiniteFlow (hf.start hT)
    (h.decay hg hl hf _ ⟨h.exponent,le_rfl⟩) ha.2.2.2 hC (hf.ceiling hT)
    ha.2.1 h.exponent h.subunit.le hk ht

theorem polynomial (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (hl : BoltzmannLifting) (hq : initialOrder γ s ≤ q) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothBoltzmann b γ T H f →
      MomentAtZero f T q → ∀ t ∈ Icc 1 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment q (f 0)) * decayRate γ q t := by
  have ha := h.allowed
  have ho := order_of_initial h.exponent h.subunit.le hq
  obtain ⟨C,hC,hp⟩ := boltzmann_propagation ⟨ha.1,ha.2.1⟩ ho
  have hk := h.coefficient H
  refine ⟨_,polynomialConstant_pos (by linarith [ho.lower] : 0 < q) hk
    ha.2.2.2 hC ha.2.1 H,?_⟩
  intro T f hf hm t ht
  have hT := zero_le_one.trans (ht.1.trans ht.2)
  exact polynomial_from_growth (hp ha hf hm) hf.strip.toFiniteFlow (hf.start hT)
    (h.decay hg hl hf) ha.2.2.2 hC (hf.ceiling hT) ha.2.1 h.exponent h.subunit.le
    hk hq ht.1 ht.2

theorem all_orders (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hl : BoltzmannLifting)
    (hf : ∀ T > 0, SmoothBoltzmann b γ T H f)
    (hm : ∀ T > 0, ∀ q > initialOrder γ s, MomentAtZero f T q) :
    ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * smoothInfo (f t)) atTop (𝓝 0) := by
  refine faster_all (q₀ := initialOrder γ s) (by linarith [h.allowed.2.1] : γ < 2)
    (fun t => smoothInfo (f t)) (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro r hr
  obtain ⟨K,_,hK⟩ := h.polynomial hg hl hr.le H
  refine ⟨K * (1 + weightMoment r (f 0)),?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le ht
  exact hK (hf t ht') (hm t ht' r hr) _ ⟨ht,le_rfl⟩

theorem stretched (h : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hl : BoltzmannLifting)
    (H : ℝ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ (f : Flow) (E₀ : ℝ), 1 ≤ E₀ → Decay.ExpEnvelope f β a E₀ →
      (∀ T > 0, SmoothBoltzmann b γ T H f) →
      ∀ t ≥ 1, smoothInfo (f t) ≤ C * E₀ * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  obtain ⟨K,hK,c,hc,h'⟩ := fisher_stretched h.exponent h.subunit.le h.allowed.2.1 hβ ha
    (h.coefficient H)
  exact ⟨K,hK,c,hc,fun g E hE he hf => h' g E (zero_lt_one.trans_le hE) he
    (fun T hT => (hf T hT).strip.toFiniteFlow) (fun T hT => h.decay hg hl (hf T hT))⟩

end BoltzmannRange

end Fisher
