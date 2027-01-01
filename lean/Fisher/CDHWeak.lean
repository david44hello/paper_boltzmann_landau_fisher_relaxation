-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.LandauExtension
public import Fisher.LandauRelaxation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open LandauExtension
variable {γ β a H T : ℝ} {f : Flow}

/-- The two global exponential-moment estimates of Carrapatoso,
Desvillettes and He, Corollaries 7.1 and 8.1. The mass, momentum
and energy have already been normalized. -/
structure CDHWeak : Prop where
  moderate : ∀ γ β a : ℝ, -2 ≤ γ → γ < 0 → 0 < β → 0 < a →
    (β < 2 ∨ (β = 2 ∧ a < 1/(2*Real.exp 1))) → ∃ C > 0, ∀ (f : Flow) (H : ℝ),
      GlobalWeak γ H f → FiniteExponential β a (f 0) → ∀ t > 0,
        FiniteExponential β a (f t) ∧
        expMoment β a (f t) ≤ expMoment β a (f 0) + C * (if β+γ < 0 then t else 1)
  verySoft : ∀ γ β a H : ℝ, -3 ≤ γ → γ < -2 → 0 < β → β < (γ+4)/|γ+1| → 0 < a →
    ∃ C > 0, ∀ f : Flow, GlobalWeak γ H f → FiniteExponential β a (f 0) → ∀ t > 0,
      FiniteExponential β a (f t) ∧
      expMoment β a (f t) ≤ C * expMoment β a (f 0) + C * t

/-- Proposition 6.1(d), moderate potentials. The first term in the bound
is the initial exponential moment. The second is uniform when β+γ ≥ 0. -/
theorem landau_moderate_exponential (hs : SphereFacts) (hc : LandauTheory) (hd : CDHWeak)
    (hg : -2 ≤ γ) (hγ : γ < 0) (hβ : 0 < β) (ha : 0 < a)
    (hba : β < 2 ∨ (β = 2 ∧ a < 1/(2*Real.exp 1))) :
    ∃ C > 0, ∀ {f : Flow} {T H : ℝ}, SmoothLandau γ T H f → LandauTail.EnergyTrace T f →
      FiniteExponential β a (f 0) → ∀ t ∈ Icc 0 T,
        FiniteExponential β a (f t) ∧
        expMoment β a (f t) ≤ expMoment β a (f 0) + C * (if β+γ < 0 then t else 1) := by
  obtain ⟨C,hC,h⟩ := hd.moderate γ β a hg hγ hβ ha hba
  refine ⟨C,hC,?_⟩
  intro f T H hf hz hi t ht
  rcases ht.1.eq_or_lt with rfl|hp
  · exact ⟨hi,le_add_of_nonneg_right (by split_ifs <;> positivity)⟩
  obtain ⟨u,hu,he⟩ := extension hs hc ⟨by linarith,hγ.le⟩ (hp.trans_le ht.2) hf hz
  have h0 : u 0 = f 0 := he ⟨le_rfl,ht.1.trans ht.2⟩
  rw [← he ht,← h0]
  exact h u H hu (h0.symm ▸ hi) t hp

/-- Proposition 6.1(d), very soft potentials including Coulomb. The
growth coefficient can depend on the original entropy ceiling. -/
theorem landau_soft_exponential (hs : SphereFacts) (hc : LandauTheory) (hd : CDHWeak)
    (hg : -3 ≤ γ) (hγ : γ < -2) (hβ : 0 < β) (hl : β < (γ+4)/|γ+1|) (ha : 0 < a) (H : ℝ) :
    ∃ C > 0, ∀ {f : Flow} {T : ℝ}, SmoothLandau γ T H f → LandauTail.EnergyTrace T f →
      FiniteExponential β a (f 0) → ∀ t ∈ Icc 0 T,
        FiniteExponential β a (f t) ∧
        expMoment β a (f t) ≤ C * expMoment β a (f 0) + C * t := by
  obtain ⟨C,hC,h⟩ := hd.verySoft γ β a H hg hγ hβ hl ha
  refine ⟨1+C,by positivity,?_⟩
  intro f T hf hz hi t ht
  have hm : 0 ≤ expMoment β a (f 0) := by
    apply integral_nonneg_of_ae
    filter_upwards [(hf.start (ht.1.trans ht.2)).nonneg] with v hv
    exact mul_nonneg (Real.exp_pos _).le hv
  rcases ht.1.eq_or_lt with rfl|hp
  · exact ⟨hi,by nlinarith⟩
  obtain ⟨u,hu,he⟩ := extension hs hc ⟨hg,by linarith⟩ (hp.trans_le ht.2) hf hz
  have h0 : u 0 = f 0 := he ⟨le_rfl,ht.1.trans ht.2⟩
  obtain ⟨hint,hb⟩ := h u hu (h0.symm ▸ hi) t hp
  rw [h0,he ht] at hb
  rw [he ht] at hint
  exact ⟨hint,by linarith⟩

theorem CDHWeak.smooth (hd : CDHWeak) (hs : SphereFacts) (hc : LandauTheory) : CDHBounds := by
  constructor
  · intro γ β a hγ hg hβ ha hba
    obtain ⟨C,hC,h⟩ := landau_moderate_exponential hs hc hd hγ hg hβ ha hba
    exact ⟨C,hC,fun f H hf hi t ht => h (hf.solution t ht) (hf.energy_trace t) hi t ⟨ht.le,le_rfl⟩⟩
  · intro γ β a H hγ hg hβ hl ha
    obtain ⟨C,hC,h⟩ := landau_soft_exponential hs hc hd hγ hg hβ hl ha H
    exact ⟨C,hC,fun f hf hi t ht => h (hf.solution t ht) (hf.energy_trace t) hi t ⟨ht.le,le_rfl⟩⟩

end Fisher
