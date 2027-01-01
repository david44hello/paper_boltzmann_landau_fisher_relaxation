-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.RoughInfo
public import Fisher.SmoothSolution
public import Fisher.WeakClock
public import Fisher.EnergyRecursion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo

/-- Pairings of an approximating solution with compactly supported tests.
The rate here is the scalar collision pairing on a finite interval. -/
structure PairingEstimate (F : Flow) (T K : ℝ) (D : ℝ → ℝ) (R : Density → ℝ → ℝ) : Prop where
  measurable : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    AEStronglyMeasurable (R φ) (volume.restrict (Ioc 0 T))
  rate : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), |R φ t| ≤ K * testH4 φ * (Real.sqrt (D t) + 1)
  evolution : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      pairing (F b) φ - pairing (F a) φ = ∫ t in Ioc a b, R φ t

variable {T K H γ : ℝ} {f : Flow} {D : ℝ → ℝ} {Q : Collision} {R : Density → ℝ → ℝ}

theorem pairing_clock (hT : 0 < T) (hK : 0 ≤ K) (h : SmoothSolution Q γ T H f D)
    (hr : PairingEstimate f T K D R) {φ : Density}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun t => (R φ t)^2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, (R φ t)^2) ≤ 2*(K * testH4 φ)^2 * (H + T) ∧
    ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖pairing (f a) φ - pairing (f b) φ‖ ≤
      (K * Real.sqrt (2*(H+T))) * testH4 φ * Real.sqrt (dist a b) := by
  have hT' : T ∈ Ioc 0 T := ⟨hT,le_rfl⟩
  have hn : 0 ≤ testH4 φ := Real.sqrt_nonneg _
  obtain ⟨hi,hu,he⟩ := weak_clock hT (h.ceiling hT.le) (mul_nonneg hK hn)
    D (R φ) (h.entropy.dissipation _ hT')
    (ae_restrict_of_forall_mem measurableSet_Ioc h.entropy.nonneg)
    (h.entropy_budget hT') (hr.measurable _ hd hc) (hr.rate _ hd hc)
  refine ⟨hi,hu,?_⟩
  intro a ha b hb
  rw [Real.norm_eq_abs,mul_right_comm K _ (testH4 φ)]
  rcases le_total b a with hba|hab
  · rw [hr.evolution _ hd hc b a hb.1 hba ha.2,Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact he b a hb.1 hba ha.2
  · rw [abs_sub_comm,hr.evolution _ hd hc a b ha.1 hab hb.2, dist_comm,
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact he a b ha.1 hab hb.2

/-- Local estimates are needed only on a tail of the approximating sequence.
The collision law and exponent may vary along the sequence. -/
theorem local_bounds_of_estimates {F : ℕ → Flow} {G : ℕ → ℝ → V → V}
    {A : ℕ → Collision} {p : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {U : ℕ → Density → ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ (N : ℕ) (K C : ℝ), 0 ≤ K ∧
      (∀ n, SmoothSolution (A (n+N)) (p (n+N)) b H (F (n+N)) (B (n+N))) ∧
      (∀ n, PairingEstimate (F (n+N)) b K (B (n+N)) (U (n+N))) ∧
      (∀ n t, t ∈ Icc a b → RootGrad (F (n+N) t) (G (n+N) t) ∧
        relativeInfo (F (n+N) t) (G (n+N) t) ≤ C) ∧
      TightEnergy (fun n (t : Icc a b) => F (n+N) t)) : LocalBounds F G := by
  intro a b ha hab
  obtain ⟨N,L,C,hL,hs,hr,hg,ht⟩ := h a b ha hab
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.le
  refine ⟨N,fun n t => (hs n).normalized _ (hsub t.property),
    fun n t => (hg n _ t.property).1,⟨C,fun n t => (hg n _ t.property).2⟩,?_,ht⟩
  refine ⟨L * Real.sqrt (2*(H+b)),?_⟩
  intro φ hd hc n t u
  exact (pairing_clock (ha.trans_le hab) hL (hs n) (hr n) hd hc).2.2
    t (hsub t.property) u (hsub u.property)

end Fisher
