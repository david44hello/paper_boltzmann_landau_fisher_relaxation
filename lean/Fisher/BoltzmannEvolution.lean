-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannPassage
public import Fisher.BoltzPass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Representative
variable {b : Kernel} {γ s A L H : ℝ} {g : Density} {F : ℕ → Flow}
    {φ : ℝ → ℝ}

/-- One passage to the weak equation, allowing simultaneous variation
of the power of relative velocity and the added angular kernel. -/
theorem boltzmann_evolution {p η : ℕ → ℝ} (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (ht : ∀ a b : ℝ, 0 < a → a ≤ b → TightEnergy (fun n (t : Icc a b) => F n t))
    (hr : ∀ t > 0, Rate F t (φ t)) :
    ∃ k u G, FisherLimit F k u G φ ∧ WeakEvolution g u G
      (BoltzPass.collision γ b) (boltzmannProduction γ b) φ := by
  have hs n T (hT : 0 < T) := ((h.classical n).solution T hT).toSmoothSolution
  have hp : ∀ T > 0, ∃ K ≥ 0, ∀ n, PairingEstimate (F n) T K
      (boltzmannD (p n) (perturb b (η n)) (F n)) (BoltzTest.R (p n) (perturb b (η n)) (F n)) := by
    intro T hT
    have hB := r.max_pos
    refine ⟨(1+25*maxAngular b)*LandauTail.embeddingConstant,
      mul_nonneg (by positivity) LandauTail.embeddingConstant_nonneg,?_⟩
    intro n
    exact BoltzPass.boltzmann_pairing_estimate (h.kinetic n).1 (h.kinetic n).2.le
      (h.angular r n) (h.scale r n) hT ((h.classical n).solution T hT) (h.classical n).control.trace
  obtain ⟨k,u,G,hl⟩ := extract_from_pairings hs hp ht (h.antitone r hg) hr
  refine ⟨k,u,G,hl,hl.evolution hs hp h.initial (fun _ => h.entropy_liminf r hl) ?_⟩
  intro ψ hd hc t hpos
  have hki := hl.index.tendsto_atTop
  have hi := (hl.strips t t hpos le_rfl).tendsto (t := t) ⟨le_rfl,le_rfl⟩
  refine (BoltzPass.perturbed_limit (U := F ∘ k) (s' := 3/4) (η := η ∘ k) (γₙ := p ∘ k)
    hd hc r.allowed.2.2.1 (by norm_num) (h.vanishing.comp hki)
    (.of_forall fun n => ⟨(h.kinetic (k n)).1.le,(h.kinetic (k n)).2.le⟩)
    (h.limit.comp hki) (show t ∈ Ioc 0 t from ⟨hpos,le_rfl⟩) ?_
    (hki.eventually (hr t hpos).bounded) (hl.normalized t hpos) hi).2.2
  exact .of_forall fun n => ⟨(hs (k n) t hpos).classical,
    fun j _ => ((hs (k n) t hpos).decay j).1,(hs (k n) t hpos).normalized _ ⟨hpos.le,le_rfl⟩⟩

end Fisher
