-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.MaxwellUniform
public import Fisher.BoltzmannEvolution
public import Fisher.RoughData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Representative
variable {b : Kernel} {γ s A B L H q K : ℝ} {g : Density} {F : ℕ → Flow}
    {p η : ℕ → ℝ} {u : ℝ → LOne} {G : ℝ → V → V}

namespace BoltzmannSequence

theorem maxwell (h : BoltzmannSequence b 0 s A L H g F p η) :
    ∃ j, MaxwellSchedule b s A L (fun n => F n 0) j ∧
      ∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T H (F n) := by
  obtain ⟨_,hη,j,hj,hp⟩ := h.cases.resolve_left fun x => lt_irrefl _ x.1
  refine ⟨j,hj,?_⟩
  intro n T ht
  have hs := (h.classical n).solution T ht
  rwa [hη,perturb_zero,hp] at hs

theorem moments (h : BoltzmannSequence b γ s A L H g F p η) :
    ∀ n T, 0 < T → ∀ r > 2, MomentAtZero (F n) T r :=
  fun n _ _ _ hr => (h.classical n).control.moment (by linarith)

theorem tight (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L) (hγ : γ ≤ 0) (hi : FiniteMoment (initialOrder γ s) g) :
    ∀ a c : ℝ, 0 < a → a ≤ c → TightEnergy (fun n (t : Icc a c) => F n t) := by
  rcases hγ.eq_or_lt with hz|hn
  · subst γ
    obtain ⟨_,hj,hf⟩ := h.maxwell
    exact MaxwellUniform.tight r hj h.initial hi hf h.moments
  exact h.soft_tight r hn hi

theorem creation (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hγ : γ ≤ 0) (H : ℝ) :
    ∃ K > 0, ∀ {g F p η}, BoltzmannSequence b γ s A L H g F p η →
      FiniteMoment (initialOrder γ s) g → ∀ t > 0, Rate F t (creationBound γ s K g t) := by
  rcases hγ.eq_or_lt with hz|hn
  · subst γ
    obtain ⟨C,hC,hc⟩ := MaxwellUniform.creation r hg H
    refine ⟨C,hC,?_⟩
    intro g F p η h hi
    obtain ⟨_,hj,hf⟩ := h.maxwell
    exact hc hj h.initial hi hf h.moments
  exact soft_creation r hg hn H

theorem polynomial (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hγ : γ ≤ 0)
    (hq : initialOrder γ s ≤ q) (H : ℝ) :
    ∃ K > 0, ∀ {g F p η}, BoltzmannSequence b γ s A L H g F p η →
      FiniteMoment q g → ∀ t ≥ 1, Rate F t (K * (1 + weightMoment q g) * decayRate γ q t) := by
  rcases hγ.eq_or_lt with hz|hn
  · subst γ
    obtain ⟨C,hC,hc⟩ := MaxwellUniform.polynomial r hg hq H
    refine ⟨C,hC,?_⟩
    intro g F p η h hi
    obtain ⟨_,hj,hf⟩ := h.maxwell
    exact hc hj h.initial hi hf h.moments
  exact soft_polynomial r hg hn hq H

end BoltzmannSequence

/-- Theorem 6.2(b). For −3 < γ ≤ 0 assume two-sided angular comparison,
a strict certificate and the stated classical inputs. -/
theorem boltzmann_creation_weak (hs : SphereAnalysis) (hc : BoltzmannTheory)
    (r : BoltzmannRange b γ s A L) (h : PowerComparison b s A B) (hγ : γ ≤ 0) (H : ℝ) :
    ∃ K > 0, ∀ g : Density, RoughData g (initialOrder γ s) H →
      ∃ F u G, BoltzmannSolution b γ s A L H K g F u G := by
  obtain ⟨K,hK,hr⟩ := BoltzmannSequence.creation r hs hγ (H+1)
  refine ⟨K,hK,?_⟩
  intro g hd
  obtain ⟨F,p,η,hf⟩ := boltzmann_sequence hc hs r h hγ hd.normalized hd.relative hd.entropy_le
  obtain ⟨k,u,G,hl,hw⟩ := boltzmann_evolution hf r hs (hf.tight r hγ hd.finite) (hr hf hd.finite)
  exact ⟨F,u,G,⟨p,η,hf⟩,⟨k,hl⟩,hw⟩

/-- Physical weak existence for 1 < p ≤ 4 uses the separately proved
kernel comparisons and strict margin. -/
theorem physical_creation_weak (hs : SphereAnalysis) (hc : BoltzmannTheory)
    {p : ℝ} (hp : 1 < p) (hp' : p ≤ 4) (H : ℝ) :
    let s := Scatter.s p
    let b := collisionKernel p
    ∃ K > 0, ∀ g : Density, RoughData g (initialOrder (1-4*s) s) H →
      ∃ F u G, BoltzmannSolution b (1-4*s) s (Scatter.cLower p) (best b) H K g F u G := by
  have hγ : 1-4*Scatter.s p ≤ 0 := by
    unfold Scatter.s
    have hpos : 0 < p := by linarith
    field_simp
    linarith
  exact boltzmann_creation_weak hs hc (physical_range hs hp) (physical_comparison_both hp) hγ H

end Fisher
