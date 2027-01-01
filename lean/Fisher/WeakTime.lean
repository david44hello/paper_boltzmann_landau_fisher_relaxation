-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApprox
public import Fisher.RoughInfo
public import Fisher.WeakTimeContinuity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakTime

open RoughInfo InitApprox

@[simp] lemma patch_zero (f₀ : Density) (u : ℝ → LOne) : patch f₀ u 0 = f₀ := by
  simp [patch]

lemma patch_pos (f₀ : Density) (u : ℝ → LOne) {t : ℝ} (ht : 0 < t) :
    patch f₀ u t = (u t : Density) := ite_eq_right ht.ne'

variable {F : ℕ → Flow} {k : ℕ → ℕ} {u : ℝ → LOne} {f₀ : Density} {T H K : ℝ}

/-- Initial convergence supplied by the smooth approximation of Theorem 6.2(b). -/
theorem initial_L1 {g : ℕ → Density} (h : Approximation f₀ g) :
    Tendsto (fun n => lpNorm (g n - f₀) 1 volume) atTop (𝓝 0) := by
  have hi := int_of_normalized h.normalized
  have ht := (h.polynomial 0 (by simpa using hi)).2.1
  simp only [Real.rpow_zero, one_mul] at ht
  refine ht.congr fun n => ?_
  have hg := int_of_normalized (h.prepared n).normalized
  rw [lpNorm_one_eq_integral_norm (hg.sub hi).aestronglyMeasurable]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Weak L¹ continuity through zero and uniform convergence of pairings on
the whole closed interval. Entropy is needed only for the approximants.
The strong estimates on the positive strips may deteriorate at zero. -/
theorem weak_limit
    (hf : ∀ n, ∀ t ∈ Set.Icc 0 T, EntropyBound (F n t) H)
    (ht : TimeControl (fun n (t : Set.Icc 0 T) => F n t) K)
    (hi : Integrable f₀)
    (h0 : Tendsto (fun n => lpNorm (F n 0 - f₀) 1 volume) atTop (𝓝 0))
    (hk : StrictMono k)
    (hs : ∀ a : ℝ, 0 < a → a ≤ T → StrongOn F k u (Set.Icc a T))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (patch f₀ u t) ψ) (Set.Icc 0 T) ∧
    TendstoUniformlyOn (fun n t => pairing (F (k n) t) ψ)
      (fun t => pairing (patch f₀ u t) ψ) atTop (Set.Icc 0 T) := by
  let S := Set.Icc 0 T
  let G := fun n (t : S) => F (k n) t
  let f := fun t : S => patch f₀ u t
  have hG (n : ℕ) (t : S) : EntropyBound (G n t) H := hf _ _ t.property
  have htime : TimeControl G K := fun φ hd hc n => ht φ hd hc (k n)
  have hfi (t : S) : Integrable (f t) := by
    rcases t.property.1.eq_or_lt with he | hp
    · simpa only [f, ← he, patch_zero] using hi
    · rw [show f t = _ from patch_pos f₀ u hp]
      exact L1.integrable_coeFn _
  have hl (t : S) : Tendsto (fun n => lpNorm (G n t - f t) 1 volume) atTop (𝓝 0) := by
    rcases t.property.1.eq_or_lt with he | hp
    · simpa only [G, f, ← he, patch_zero, Function.comp_def] using h0.comp hk.tendsto_atTop
    · rw [show f t = _ from patch_pos f₀ u hp]
      exact (hs t hp t.property.2).tendsto (t := t) ⟨le_rfl, t.property.2⟩
  obtain ⟨hc, hu⟩ := uniform_pairings hG htime hfi hl hψ
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hc,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu⟩

/-- Application to the common subsequence from positive-time compactness
and the single sequence of normalized initial approximations. -/
theorem weak_limit_of_approximation
    (hf : ∀ n, ∀ t ∈ Set.Icc 0 T, EntropyBound (F n t) H)
    (ht : TimeControl (fun n (t : Set.Icc 0 T) => F n t) K)
    (h0 : Approximation f₀ (fun n => F n 0))
    (hk : StrictMono k)
    (hs : ∀ a b : ℝ, 0 < a → a ≤ b → StrongOn F k u (Set.Icc a b))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (patch f₀ u t) ψ) (Set.Icc 0 T) ∧
    TendstoUniformlyOn (fun n t => pairing (F (k n) t) ψ)
      (fun t => pairing (patch f₀ u t) ψ) atTop (Set.Icc 0 T) :=
  weak_limit hf ht (int_of_normalized h0.normalized) (initial_L1 h0) hk (fun a => hs a T) hψ

/-- Global weak continuity and locally uniform convergence of each pairing.
The representative may be chosen jointly measurable and the exceptional
set of velocities may vary with time. Constants are local to each interval. -/
theorem weak_limit_global {f : Flow}
    (hw : ∀ T : ℝ, 0 < T → ∃ H K : ℝ,
      (∀ n, ∀ t ∈ Set.Icc 0 T, EntropyBound (F n t) H) ∧
      TimeControl (fun n (t : Set.Icc 0 T) => F n t) K)
    (hi : Integrable f₀)
    (h0 : Tendsto (fun n => lpNorm (F n 0 - f₀) 1 volume) atTop (𝓝 0))
    (hk : StrictMono k)
    (hs : ∀ a b : ℝ, 0 < a → a ≤ b → StrongOn F k u (Set.Icc a b))
    (hz : f 0 =ᵐ[volume] f₀)
    (hp : ∀ t : ℝ, 0 < t → f t =ᵐ[volume] (u t : Density))
    {ψ : Density} (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (f t) ψ) (Set.Ici 0) ∧
    ∀ T : ℝ, 0 < T → TendstoUniformlyOn (fun n t => pairing (F (k n) t) ψ)
      (fun t => pairing (f t) ψ) atTop (Set.Icc 0 T) := by
  have he (t : ℝ) (ht : 0 ≤ t) : pairing (patch f₀ u t) ψ = pairing (f t) ψ := by
    have ha : f t =ᵐ[volume] patch f₀ u t := by
      rcases ht.eq_or_lt with rfl | h
      · simpa only [patch_zero] using hz
      · rw [patch_pos _ _ h]
        exact hp t h
    apply integral_congr_ae
    filter_upwards [ha] with v hv using congrArg (ψ v * ·) hv.symm
  have hT (b : ℝ) (hb : 0 < b) :
      ContinuousOn (fun t => pairing (f t) ψ) (Set.Icc 0 b) ∧
      TendstoUniformlyOn (fun n t => pairing (F (k n) t) ψ)
        (fun t => pairing (f t) ψ) atTop (Set.Icc 0 b) := by
    obtain ⟨_, _, hn, ht⟩ := hw b hb
    obtain ⟨hc, hl⟩ := weak_limit hn ht hi h0 hk (fun a => hs a b) hψ
    exact ⟨hc.congr (fun t h => (he t h.1).symm),
      hl.congr_right (fun t h => he t h.1)⟩
  refine ⟨?_, fun b hb => (hT b hb).2⟩
  intro t ht
  have ht0 : 0 ≤ t := ht
  apply ((hT (t + 1) (by positivity)).1 t ⟨ht0, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_add_one t))] with s hs0 hs1 using ⟨hs0, hs1.le⟩

end Fisher.WeakTime
