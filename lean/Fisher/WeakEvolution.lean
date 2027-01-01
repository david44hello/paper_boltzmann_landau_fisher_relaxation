-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakPass
public import Fisher.RateLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo WeakTime

variable {F : ℕ → Flow} {g : Density} {u : ℝ → LOne} {G : ℝ → V → V}
    {k : ℕ → ℕ} {φ : ℝ → ℝ} {H : ℝ} {Q : ℕ → Collision} {p : ℕ → ℝ}
    {B : ℕ → ℝ → ℝ} {U : ℕ → Density → ℝ → ℝ}
    {R : WeakCollision} {D : WeakDissipation}

/-- Both collision laws use this passage through the initial time. -/
theorem FisherLimit.evolution (h : FisherLimit F k u G φ)
    (hs : ∀ n T, 0 < T → SmoothSolution (Q n) (p n) T H (F n) (B n))
    (he : ∀ T > 0, ∃ K ≥ 0, ∀ n, PairingEstimate (F n) T K (B n) (U n))
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (hd : ∀ T > 0, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      D (u t) (G t) ≤ liminf (fun n => ENNReal.ofReal (B (k n) t)) atTop)
    (hr : ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t > 0,
      Tendsto (fun n => U (k n) ψ t) atTop (𝓝 (R ψ (u t)))) :
    WeakEvolution g u G R D φ := by
  refine ⟨?_,?_,h.continuous,?_,h.estimate,?_,?_,?_⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl|hp
    · simpa only [patch_zero] using ha.normalized
    · rw [patch_pos _ _ hp]
      exact h.normalized t hp
  · intro ψ hψ
    refine (weak_limit_global (F := F) ?_ (Covariance.density_integrable ha.normalized)
      (initial_distance ha) h.index h.strips (by rw [patch_zero]) (fun t ht => by
        rw [patch_pos _ _ ht]) hψ).1
    intro T hT
    obtain ⟨K,hK,hp⟩ := he T hT
    refine ⟨H,K * Real.sqrt (2*(H+T)),fun n => (hs n T hT).entropy_test,?_⟩
    intro ψ hψ hc n a b
    exact (pairing_clock hT hK (hs n T hT) (hp n) hψ hc).2.2 _ a.property _ b.property
  · obtain ⟨f,hf,hfu,_⟩ := joint_representative
      (fun n => (hs n 1 zero_lt_one).measurable) h.pointwise
    exact ⟨f,hf,hfu⟩
  · intro t ht
    exact Covariance.entropy_integrable (h.normalized _ ht) (h.estimate _ ht).rootGrad
  · intro T hT
    have ht := entropy_pass (f := patch g u) (G := G) (d := fun t => D (u t) (G t))
      hT (fun n => hs (k n) T hT) (by rw [patch_pos _ _ hT]; exact h.normalized _ hT)
      (by rw [patch_pos _ _ hT]; exact (h.estimate _ hT).rootGrad)
      (by rw [patch_zero]; exact ha.entropy_limit.comp h.index.tendsto_atTop)
      (by rw [patch_pos _ _ hT]; exact h.pointwise _ hT) (hd T hT)
    rwa [patch_zero, patch_pos _ _ hT] at ht
  · intro T hT ψ hsψ hc
    obtain ⟨K,hK,hp⟩ := he T hT
    obtain ⟨hi,hj,_,heq⟩ := test_pass (R := fun t => R ψ (u t)) hT hK
      (fun n => hs n T hT) hp ha h.index (h.strips T T hT le_rfl) hsψ hc
      (fun t ht => hr ψ hsψ hc t ht.1)
    exact ⟨hi,hj,heq⟩

end Fisher
