-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannRough

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo
variable {b : Kernel} {γ s A L H q K β a : ℝ} {g : Density} {F : ℕ → Flow}
    {u : ℝ → LOne} {G : ℝ → V → V}

/-- Theorem 6.4(a). For the same constructed path, the estimate holds
at t ≥ 1 for every q at least the initial order with finite q-moment. -/
theorem boltzmann_rough_polynomial (hs : SphereAnalysis)
    (r : BoltzmannRange b γ s A L) (hγ : γ ≤ 0) (hq : initialOrder γ s ≤ q) (H : ℝ) :
    ∃ C > 0, ∀ {K g F u G}, BoltzmannSolution b γ s A L H K g F u G →
      FiniteMoment q g → ∀ t ≥ 1, relativeInfo (u t) (G t) ≤
        C * (1 + weightMoment q g) * decayRate γ q t := by
  obtain ⟨C,hC,hc⟩ := BoltzmannSequence.polynomial r hs hγ hq (H+1)
  refine ⟨C,hC,?_⟩
  intro K g F u G h hi t ht
  obtain ⟨_,_,hf⟩ := h.sequence
  obtain ⟨_,hl⟩ := h.limit
  exact hl.pass _ (zero_lt_one.trans_le ht) _ (hc hf hi t ht)

theorem boltzmann_rough_all_orders (hs : SphereAnalysis)
    (r : BoltzmannRange b γ s A L) (hγ : γ ≤ 0)
    (h : BoltzmannSolution b γ s A L H K g F u G) (hi : ∀ q > initialOrder γ s, FiniteMoment q g) :
    ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * relativeInfo (u t) (G t)) atTop (𝓝 0) := by
  refine faster_all (q₀ := initialOrder γ s) (by linarith : γ < 2)
    (fun t => relativeInfo (u t) (G t)) (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro q hq
  obtain ⟨C,_,hc⟩ := boltzmann_rough_polynomial hs r hγ hq.le H
  exact ⟨_,hc h (hi q hq)⟩

/-- Theorem 6.4(b), including the varying-exponent Maxwell sequence. -/
theorem boltzmann_rough_stretched (hs : SphereAnalysis)
    (r : BoltzmannRange b γ s A L) (H : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ {K g F u G E}, BoltzmannSolution b γ s A L H K g F u G → 1 ≤ E →
      (∀ n, Decay.ExpEnvelope (F n) β a E) →
      ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by
  obtain ⟨C,hC,c,hc,he⟩ := BoltzmannSequence.stretched r hs hβ ha (H+1)
  refine ⟨C,hC,c,hc,?_⟩
  intro K g F u G E h hE hm
  obtain ⟨_,_,hf⟩ := h.sequence
  obtain ⟨_,hl⟩ := h.limit
  exact he hf hl hE hm

end Fisher
