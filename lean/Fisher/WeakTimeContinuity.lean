-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakTimeEntropy
public import Fisher.RoughInfoTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakTime

open Sobolev RoughInfo

/-- Equicontinuity for smooth tests extends uniformly to all essentially
bounded tests on a relative entropy sublevel. -/
theorem equicontinuous_of_tests {ι X : Type*} [TopologicalSpace X]
    {F : ι → X → Density} {H : ℝ}
    (hf : ∀ i x, EntropyBound (F i x) H)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Equicontinuous (fun i x => pairing (F i x) φ))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    Equicontinuous (fun i x => pairing (F i x) ψ) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨φ, hs, hc, ha⟩ := approximate_pairing H hψ h3
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (ht φ hs hc x) _ h3] with y hy
  intro i
  have hb := ha _ (hf i y)
  rw [dist_comm] at hb
  exact (dist_triangle4 _ (pairing (F i x) φ) (pairing (F i y) φ) _).trans_lt
    (by linarith [ha _ (hf i x), hy i])

/-- Weak L¹ continuity on a time set follows from continuity against
smooth compactly supported tests and a uniform relative entropy bound. -/
theorem continuousOn_of_tests {f : Flow} {S : Set ℝ} {H : ℝ}
    (hf : ∀ t ∈ S, EntropyBound (f t) H)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContinuousOn (fun t => pairing (f t) φ) S)
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (f t) ψ) S := by
  let F := fun (_ : Unit) (t : S) => f t
  have hc (φ : Density) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      Equicontinuous (fun i t => pairing (F i t) φ) := by
    have h : Continuous (fun t : S => pairing (f t) φ) :=
      continuousOn_iff_continuous_domRestrict.mp (ht φ hd hk)
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (h.tendsto x) ε he] with y hy
    exact fun _ => (dist_comm _ _).trans_lt hy
  have he := equicontinuous_of_tests (F := F) (fun _ x => hf x x.property) hc hψ
  exact continuousOn_iff_continuous_domRestrict.mpr (he.continuous ())

/-- The smooth-test time estimate needs no uniform Fisher bound at zero. -/
theorem equicontinuous_of_timeControl {X : Type*} [MetricSpace X]
    {F : ℕ → X → Density} {H K : ℝ} (hf : ∀ n t, EntropyBound (F n t) H)
    (ht : TimeControl F K) {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    Equicontinuous (fun n t => pairing (F n t) ψ) := by
  apply equicontinuous_of_tests hf _ hψ
  intro φ hd hc x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have h : Continuous (fun t => K * testH4 φ * Real.sqrt (dist x t)) := by fun_prop
  have h0 := h.tendsto x
  simp only [dist_self, Real.sqrt_zero, mul_zero] at h0
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with t h'
  intro n
  rw [dist_eq_norm]
  exact (ht φ hd hc n x t).trans_lt h'

/-- Bounded-test pairing is continuous under strong L¹ convergence. -/
theorem pairing_tendsto {F : ℕ → Density} {f ψ : Density}
    (hF : ∀ n, Integrable (F n)) (hf : Integrable f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (hψ : MemLp ψ ⊤ volume) :
    Tendsto (fun n => pairing (F n) ψ) atTop (𝓝 (pairing f ψ)) := by
  have h := hl.const_mul (lpNorm ψ ⊤ volume)
  rw [mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => ?_)
  unfold pairing
  rw [← integral_sub (integrable_test hψ (hF n)) (integrable_test hψ hf)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (ψ • (F n - f)) := integrable_test hψ ((hF n).sub hf)
  have hb := holder_smul hψ (memLp_one_iff_integrable.mpr ((hF n).sub hf)) (r := 1)
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hb
  exact hb

/-- On a compact time space, pointwise strong L¹ convergence suffices for
uniform convergence of each bounded-test pairing. Only the approximants
are required to have bounded entropy. -/
theorem uniform_pairings {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : ℕ → X → Density} {f : X → Density} {H K : ℝ}
    (hf : ∀ n t, EntropyBound (F n t) H) (ht : TimeControl F K)
    (hi : ∀ t, Integrable (f t))
    (hl : ∀ t, Tendsto (fun n => lpNorm (F n t - f t) 1 volume) atTop (𝓝 0))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    Continuous (fun t => pairing (f t) ψ) ∧
      TendstoUniformly (fun n t => pairing (F n t) ψ) (fun t => pairing (f t) ψ) atTop := by
  have he := equicontinuous_of_timeControl hf ht hψ
  have h : Tendsto (fun n t => pairing (F n t) ψ) atTop (𝓝 fun t => pairing (f t) ψ) :=
    tendsto_pi_nhds.mpr fun t => pairing_tendsto
      (fun n => integrable_normalized (hf n t).normalized) (hi t) (hl t) hψ
  exact ⟨h.continuous_of_equicontinuous he, UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he.tendsto_uniformFun_iff_pi _ _).mpr h)⟩

end Fisher.WeakTime
