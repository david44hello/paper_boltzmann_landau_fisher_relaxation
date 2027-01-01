-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.EntropyPass
public import Fisher.WeakTime
public import Fisher.WeakPairPass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo

variable {f : Flow} {F : ℕ → Flow} {g : Density} {T H K : ℝ}
  {Q : ℕ → Collision} {γ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {U : ℕ → Density → ℝ → ℝ}
  {u : ℝ → LOne} {k : ℕ → ℕ}

/-- Passage of the time-integrated identity for a fixed test.
Uniform square integrability on the full interval handles the initial
layer even when convergence of the rates is known only at positive times. -/
theorem test_pass (hT : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ n, SmoothSolution (Q n) (γ n) T H (F n) (D n))
    (hr : ∀ n, PairingEstimate (F n) T K (D n) (U n))
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (hk : StrictMono k) (hl : StrongOn F k u (Icc T T))
    {φ : Density} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {R : ℝ → ℝ} (hR : ∀ t ∈ Ioc 0 T, Tendsto (fun n => U (k n) φ t) atTop (𝓝 (R t))) :
    IntegrableOn R (Ioc 0 T) ∧
    IntegrableOn (fun t => R t ^ 2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, R t ^ 2) ≤ 2 * (K * testH4 φ)^2 * (H+T) ∧
    pairing (u T) φ - pairing g φ = ∫ t in Ioc 0 T, R t := by
  have hp (n : ℕ) := pairing_clock hT hK (hs (k n)) (hr (k n)) hd hc
  obtain ⟨hi,hi₂,hb,ht⟩ := weak_pair_pass hT (fun n => U (k n) φ) R
    (Eventually.of_forall fun n => (hp n).1)
    (fun n => (hr (k n)).measurable φ hd hc)
    (Eventually.of_forall fun n => (hp n).2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioc hR)
  refine ⟨hi,hi₂,hb,?_⟩
  have h₀ := (initial_pairings ha hd.continuous hc).comp hk.tendsto_atTop
  have h₁ := pairing_continuous
    (fun n => Covariance.density_integrable ((hs (k n)).normalized T ⟨hT.le,le_rfl⟩))
    (L1.integrable_coeFn (u T)) (hl.tendsto (t := T) ⟨le_rfl,le_rfl⟩) hd.continuous hc
  apply tendsto_nhds_unique (h₁.sub h₀)
  exact ht.congr fun n => ((hr (k n)).evolution φ hd hc 0 T le_rfl hT.le le_rfl).symm

theorem SmoothSolution.entropy_test {A : Collision} {p : ℝ} {B : ℝ → ℝ}
    (h : SmoothSolution A p T H f B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    WeakTime.EntropyBound (f t) H := by
  rcases ht.1.eq_or_lt with hf|hf
  · subst t
    exact ⟨h.normalized _ ht,h.entropy.finite,h.entropy.initial⟩
  have ht' : t ∈ Ioc 0 T := ⟨hf,ht.2⟩
  exact ⟨h.normalized _ ht,Covariance.entropy_integrable (h.normalized _ ht)
    (classical_root (h.classical.smooth t ht') (h.classical.positive t ht') (h.strip.root t ht')),
    h.entropy.upper t ht'⟩

theorem weak_continuity (hT : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ n, SmoothSolution (Q n) (γ n) T H (F n) (D n))
    (hr : ∀ n, PairingEstimate (F n) T K (D n) (U n))
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (hk : StrictMono k) (hl : ∀ a b, 0 < a → a ≤ b → StrongOn F k u (Icc a b))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (WeakTime.patch g u t) ψ) (Icc 0 T) ∧
    TendstoUniformlyOn (fun n t => pairing (F (k n) t) ψ)
      (fun t => pairing (WeakTime.patch g u t) ψ) atTop (Icc 0 T) := by
  apply WeakTime.weak_limit_of_approximation (K := K * Real.sqrt (2*(H+T)))
    (fun n => (hs n).entropy_test) _ ha hk hl hψ
  intro φ hd hc n a b
  exact (pairing_clock hT hK (hs n) (hr n) hd hc).2.2 _ a.property _ b.property

end Fisher
