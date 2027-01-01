-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.WeakSphere
public import Fisher.WeakSphereDensity
public import Fisher.SphericalResults

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open WeakSphere
variable {p L : ℝ} {b : Kernel}

theorem Certified.optimal (h : Certified b L) (hl : 0 ≤ L)
    (hn : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ b c) : Certified b (best b) := by
  intro f hf he
  refine ⟨(h f hf he).1,?_⟩
  rcases (jumpH_nonneg hf hn).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact jumpK_nonneg hf hn
  rw [← le_div_iff₀ hp]
  apply csSup_le (show (constants b).Nonempty from ⟨L,hl,h⟩)
  intro l hd
  exact (le_div_iff₀ hp).mpr (hd.2 f hf he).2

/-- Theorem 3.5(c). For 1 < p ≤ 4/3 the cutoff certificate extends
to nonnegative even L¹ densities. Polynomial averages approximate
the even subspace of H¹ by smooth even functions. -/
theorem SphereAnalysis.physical_weak (h : SphereAnalysis)
    (hp : 1 < p) (hp' : p ≤ 4/3) :
    let g := truncated (Scatter.s p)
    let threshold := (1-4*Scatter.s p)^2 / 4
    threshold < 99/98 * threshold ∧
    ∃ d : ℕ → ℝ, Scatter.CutoffSchedule p g (lambdaCut (Scatter.s p)) (lambdaZero (Scatter.s p)) d ∧
      Scatter.CutoffProperties p g d (fun k => Scatter.cutoff p g (d k)) ∧
      ∀ k, let b := Scatter.cutoff p g (d k)
           99/98 * threshold ≤ best b ∧ Certified b (best b) ∧
           ∀ f : Sphere → ℝ, Integrable f surf → 0 ≤ᵐ[surf] f →
            (∀ᵐ x ∂surf, f (-x) = f x) → H b f ≠ ⊤ ∧
            ENNReal.ofReal (best b) * H b f ≤ weakK b f := by
  obtain ⟨d,hδ,hb,hc⟩ := h.physical_cutoffs hp hp'
  have ht := (h.physical_soft_bounds hp hp').2.2.1
  refine ⟨by linarith,d,hδ,hb,?_⟩
  intro k
  obtain ⟨m,hm,hmm⟩ := hb.bounded
  obtain ⟨M,hM⟩ := hmm k
  have hb' : Bounds (Scatter.cutoff p (truncated (Scatter.s p)) (d k)) m M :=
    ⟨hb.continuous k,hm,fun c h => (hM c h).1,fun c h => (hM c h).2⟩
  have hs := Scatter.s_pos hp.le
  have h1 := s_lt_one_of_one_lt hp
  have hk := (hδ.chosen k).pos
  have hj := (truncated_nontrivial hs h1 hk).compare (Scatter.cLower_pos hp)
    (cutoff_angular hs h1 hk) (continuous_pair (hb.continuous k))
    (.of_forall fun z => (hb.comparison k _ (cosine_mem z)).1)
  have hL : 0 ≤ 99/98 * ((1-4*Scatter.s p)^2/4) := by positivity
  have ho := (hc k).optimal hL (fun c h => hm.le.trans (hM c h).1)
  exact ⟨(hc k).le_best hL hj,ho, fun _ hf hn he =>
    ⟨H_ne_top hb' hf hn,certified_weak hb' ho hf hn he⟩⟩

end Fisher
