-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo
variable {γ H K q T t β a : ℝ} {f : Flow} {F : ℕ → Flow} {g : Density}
  {u : ℝ → LOne} {G : ℝ → V → V}

theorem landau_tight (hγ : γ ∈ Icc (-3:ℝ) 0)
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (hf : ∀ n, GlobalLandau γ H (F n))
    (hi : FiniteMoment (initialOrder γ 1) g) :
    ∀ a b : ℝ, 0 < a → a ≤ b → TightEnergy (fun n (t : Icc a b) => F n t) := by
  intro a b hp hab
  have hb := hp.trans_le hab
  have hs n := (hf n).solution b hb
  rcases hγ.2.eq_or_lt with hz|hn
  · subst γ
    exact landau_tight_two hb hp hs (fun n => (hf n).energy_trace b) ha
  have ho := order_of_initial zero_lt_one le_rfl (le_refl (initialOrder γ 1))
  obtain ⟨C,hC,hm⟩ := landau_propagation ⟨hγ.1,hγ.2.trans zero_le_one⟩ ho
  exact uniform_tight ha hi (ho.soft hn) (by norm_num : (0:ℝ) < 16) hC
    (fun n => (hs n).strip.toFiniteFlow)
    (fun n => hm (hs n) ((hf n).moments b hb _ ho.lower ((ha.polynomial _ hi).1 n))) hp

/-- Theorem 6.2(b), Landau. The creation constant precedes the data.
The budget H+1 is fixed for the entire approximating sequence. -/
theorem landau_rough (hs : SphereFacts) (hc : LandauTheory)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (H : ℝ) :
    ∃ K > 0, ∀ g : Density, Normalized g →
      Integrable (fun v => g v * Real.log (g v / gauss v)) → entropy g ≤ H →
      FiniteMoment (initialOrder γ 1) g → ∃ F u G, LandauSolution γ H K g F u G := by
  obtain ⟨K,hK,h⟩ := landau_creation hs (landau_lift hs) ⟨hγ.1,hγ.2.trans zero_le_one⟩ (H+1)
  refine ⟨K,hK,?_⟩
  intro g hn hi hh hm
  obtain ⟨F,ha,hf⟩ := hc.approximate hγ hn hi hh
  have hr (t : ℝ) (ht : 0 < t) : Rate F t (creationBound γ 1 K g t) :=
    converge_moment_rate ha hm (.of_forall fun n => h ((hf n).solution t ht)
      ((hf n).moments t ht _ (le_max_left _ _) ((ha.polynomial _ hm).1 n)) _ ⟨ht,le_rfl⟩)
  obtain ⟨k,u,G,hl,hw⟩ := landau_evolution hγ hs hf ha (landau_tight hγ ha hf hm) hr
  exact ⟨F,u,G,ha,hf,⟨k,hl⟩,hw⟩

end Fisher
