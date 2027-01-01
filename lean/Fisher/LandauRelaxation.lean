-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.LandauRough

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo

variable {γ H K q T t β a E : ℝ} {F : ℕ → Flow} {g : Density}
  {u : ℝ → LOne} {G : ℝ → V → V}

theorem LandauSolution.pass (h : LandauSolution γ H K g F u G) (ht : 0 < t)
    {y : ℝ} (hr : Rate F t y) : relativeInfo (u t) (G t) ≤ y := by
  obtain ⟨_,hl⟩ := h.limit
  exact hl.pass t ht y hr

/-- One path works for all q ≥ max(2,2−γ) with finite initial q-moment.
The coefficient is independent of the data and the choice of limits. -/
theorem landau_rough_polynomial (hs : SphereFacts) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hq : initialOrder γ 1 ≤ q) (H : ℝ) :
    ∃ C > 0, ∀ {K g F u G}, LandauSolution γ H K g F u G →
      FiniteMoment q g → ∀ t ≥ 1, relativeInfo (u t) (G t) ≤
        C * (1 + weightMoment q g) * decayRate γ q t := by
  obtain ⟨C,hC,hc⟩ := landau_polynomial hs (landau_lift hs)
    ⟨hγ.1,hγ.2.trans zero_le_one⟩ hq (H+1)
  refine ⟨C,hC,?_⟩
  intro K g F u G h hi t ht
  have hp := zero_lt_one.trans_le ht
  refine h.pass hp (converge_moment_rate h.initial hi (.of_forall fun n => ?_))
  exact hc ((h.sequence n).solution t hp)
    ((h.sequence n).moments t hp q ((le_max_left _ _).trans hq)
      ((h.initial.polynomial q hi).1 n)) t ⟨ht,le_rfl⟩

theorem landau_rough_all_orders (hs : SphereFacts) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (h : LandauSolution γ H K g F u G) (hi : ∀ q > initialOrder γ 1, FiniteMoment q g) :
    ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * relativeInfo (u t) (G t)) atTop (𝓝 0) := by
  refine faster_all (q₀ := initialOrder γ 1) (by linarith [hγ.2] : γ < 2)
    (fun t => relativeInfo (u t) (G t)) (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro q hq
  obtain ⟨C,_,hc⟩ := landau_rough_polynomial hs hγ hq.le H
  exact ⟨_,hc h (hi q hq)⟩

/-- Uniform exponential control gives the same stretched rate after extraction. -/
theorem landau_rough_stretched (hs : SphereFacts) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (H : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ {K g F u G E}, LandauSolution γ H K g F u G → 1 ≤ E →
      (∀ n, Decay.ExpEnvelope (F n) β a E) →
      ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by
  obtain ⟨C,hC,c,hc,he⟩ := landau_stretched hs (landau_lift hs)
    ⟨hγ.1,hγ.2.trans zero_le_one⟩ (H+1) hβ ha
  refine ⟨C,hC,c,hc,?_⟩
  intro K g F u G E h hE hm t ht
  exact h.pass (zero_lt_one.trans_le ht) (Rate.constant (.of_forall fun n =>
    he (F n) E hE (hm n) (h.sequence n).solution t ht))

/-- In the soft range the extra exponential bound follows from the
initial datum alone, at half the parameter. -/
theorem landau_rough_automatic (hs : SphereFacts) (hc : CDHBounds)
    (hp : Automatic γ β) (ha : 0 < a) (H : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ {K g F u G}, LandauSolution γ H K g F u G →
      FiniteExponential β a g → ∃ E ≥ 1, (∀ n, Decay.ExpEnvelope (F n) β (a/2) E) ∧
        ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by
  obtain ⟨C,hC,c,hc',he⟩ := landau_rough_stretched hs ⟨hp.1,hp.2.1.le⟩ H hp.2.2.1 (half_pos ha)
  refine ⟨C,hC,c,hc',?_⟩
  intro K g F u G h hi
  obtain ⟨E,hE,hm⟩ := automatic_envelope hc hp ha h.initial hi h.sequence
  exact ⟨E,hE,hm,he h hE hm⟩

end Fisher
