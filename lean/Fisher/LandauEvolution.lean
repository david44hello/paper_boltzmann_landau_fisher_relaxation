-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakEvolution
public import Fisher.LandauPass
public import Fisher.LandauTight
public import Fisher.WeakLandau
public import Fisher.LandauTheorem

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo LandauTail
variable {γ H t T : ℝ} {F : ℕ → Flow} {g : Density} {f : Flow} {φ : ℝ → ℝ}

theorem GlobalLandau.energy_trace (h : GlobalLandau γ H f) (T : ℝ) :
    EnergyTrace T f := fun ψ hd hc _ => (h.trace ψ hd hc).mono Icc_subset_Ici_self

theorem GlobalLandau.pairing (h : GlobalLandau γ H f) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hT : 0 < T) :
    PairingEstimate f T (578 * embeddingConstant) (landauD γ f) (landauPairing γ f) :=
  landau_pairing_estimate hγ hT (h.solution T hT) (h.energy_trace T)

theorem GlobalLandau.antitone (h : GlobalLandau γ H f) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hs : SphereFacts) : AntitoneOn (fun t => smoothInfo (f t)) (Ioi 0) := by
  intro r hr t ht hrt
  have hh := h.solution t ht
  have hγ' : γ ∈ Icc (-3:ℝ) 1 := ⟨hγ.1,hγ.2.trans zero_le_one⟩
  exact info_decay (landau_decay hs (landau_lift hs) hγ' hh _ ⟨zero_lt_one,le_rfl⟩)
    hh.strip.toFiniteFlow hγ'.2 zero_lt_one le_rfl (landau_coefficient hγ' H)
    ⟨hr,hrt⟩ ⟨ht,le_rfl⟩ hrt

/-- Passage to the symmetric Hessian and drift form, including Coulomb.
The one gradient selected by compactness works for the entropy and all
subsequent information bounds. -/
theorem landau_evolution (hγ : γ ∈ Icc (-3:ℝ) 0) (hs : SphereFacts)
    (h : ∀ n, GlobalLandau γ H (F n))
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (ht : ∀ a b : ℝ, 0 < a → a ≤ b → TightEnergy (fun n (t : Icc a b) => F n t))
    (hr : ∀ t > 0, Rate F t (φ t)) :
    ∃ k u G, FisherLimit F k u G φ ∧ WeakEvolution g u G
      (landauCollision γ) (WeakLandau.production γ) φ := by
  have hp : ∀ T > 0, ∃ K ≥ 0, ∀ n, PairingEstimate (F n) T K (landauD γ (F n))
      (landauPairing γ (F n)) := fun T hT =>
    ⟨_,mul_nonneg (by norm_num : (0:ℝ) ≤ 578) embeddingConstant_nonneg,
      fun n => (h n).pairing hγ hT⟩
  obtain ⟨k,u,G,hl⟩ := extract_from_pairings (fun n => (h n).solution) hp ht
    (fun n => (h n).antitone hγ hs) hr
  have hm (t : ℝ) (ht : 0 < t) : ∀ᶠ n in atTop, Classical .landau γ t (F (k n)) ∧
      (∀ i ≤ 2, DecayOnStrips t (F (k n)) i) ∧ Normalized (F (k n) t) := by
    apply Eventually.of_forall
    intro n
    have hh := (h (k n)).solution t ht
    exact ⟨hh.classical,fun i _ => (hh.decay i).1,hh.normalized _ ⟨ht.le,le_rfl⟩⟩
  have hb (t : ℝ) (ht : 0 < t) := hl.index.tendsto_atTop.eventually (hr t ht).bounded
  have hi (t : ℝ) (ht : 0 < t) := (hl.strips t t ht le_rfl).tendsto (t := t) ⟨le_rfl,le_rfl⟩
  refine ⟨k,u,G,hl,hl.evolution (fun n => (h n).solution) hp ha ?_ ?_⟩
  · intro T _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact WeakLandau.classical_liminf (U := F ∘ k) hγ.1 (t := t) ⟨ht.1,le_rfl⟩
      (hm t ht.1) (hb t ht.1) (hl.normalized t ht.1) (hl.estimate t ht.1).rootGrad (hi t ht.1)
  · intro ψ hd hc t hpos
    exact (LandauPass.classical_limit (U := F ∘ k) (h4_test hd hc) hγ (t := t)
      ⟨hpos,le_rfl⟩ (hm t hpos) (hb t hpos) (hl.normalized _ hpos) (hi t hpos)).2.2

end Fisher
