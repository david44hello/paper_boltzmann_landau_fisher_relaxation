-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.RateLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Decay
variable {γ s κ β a E t θ : ℝ} {f : Flow}

lemma exponential_at_theta (hg : γ ≤ 1) (hs : s ≤ 1) (hk : 0 < κ)
    (hβ : 0 < β) (ha : 0 < a) (hE : 0 < E) (he : ExpEnvelope f β a E)
    (hf : ∀ T > 0, FiniteFlow f T)
    (hd : ∀ T > 0, ∀ θ ∈ Ioc 0 s, FisherDecay f T γ κ θ)
    (hθ : θ ∈ Ioc 0 s) (ht : 0 < t) :
    smoothInfo (f t) ≤ E * (1+t) *
      (momentConstant γ β a κ / (θ ^ (1+(2-γ)/β) * t)) ^ (1/θ) := by
  have hpow : PowerExp := fun {q a β r} => @power_exp q a β r
  have hg' : γ < 2 := by linarith
  have h := he.bernoulliFamily (s := s) (y := fun t => smoothInfo (f t)) (κ := κ)
    hpow hg' ha hβ hE (fun u hu v hv =>
      ((hd v hv u hu).dissipation (hf v hv) hg hu.1 (hu.2.trans hs)).bound hk hu.1 hv le_rfl)
  exact h.le_of_envelope hg' hβ ha hk hE
    (fun q hq τ hτ => (moment_of_expMoment hpow hq ha hβ
      (he.normalized τ hτ) (he.integrable τ hτ)).2) he.bound hθ ht

theorem theta_limit {p K : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 γ))
    (hl : Tendsto K atTop (𝓝 κ)) (hg : γ ≤ 1) (hk : 0 < κ)
    (hβ : 0 < β) (ha : 0 < a) (hθ : 0 < θ) (ht : 0 < t) :
    Tendsto (fun n => E * (1+t) *
      (momentConstant (p n) β a (K n) / (θ ^ (1+(2-p n)/β) * t)) ^ (1/θ)) atTop
      (𝓝 (E * (1+t) * (momentConstant γ β a κ / (θ ^ (1+(2-γ)/β) * t)) ^ (1/θ))) := by
  have hg' : 0 < 2 - γ := by linarith
  have hM : Tendsto (fun n => momentConstant (p n) β a (K n)) atTop
      (𝓝 (momentConstant γ β a κ)) := by
    refine Tendsto.div (Tendsto.rpow ((hp.const_sub _).div_const _)
      ((hp.const_sub _).div_const _) ?_) hl hk.ne'
    exact Or.inl (by positivity)
  have hd := ((tendsto_const_nhds (x := θ)).rpow
    (((hp.const_sub 2).div_const β).const_add 1) (Or.inl hθ.ne')).mul_const t
  have hA := momentConstant_pos (by linarith : γ < 2) hβ ha hk
  exact ((hM.div hd (by positivity)).rpow_const (Or.inl (by positivity))).const_mul _

/-- Varying potentials, including the Maxwell limit. First pass to
the limit for each fixed exponent, then optimize. -/
theorem varying_stretched (hs : 0 < s) (hs' : s ≤ 1) (hg : γ ≤ 1)
    (hk : 0 < κ) (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ {F : ℕ → Flow} {k u G φ} {p K : ℕ → ℝ} {E : ℝ},
      FisherLimit F k u G φ → Tendsto p atTop (𝓝 γ) → Tendsto K atTop (𝓝 κ) →
      (∀ n, p n ≤ 1) → (∀ n, 0 < K n) → 1 ≤ E →
      (∀ n, ExpEnvelope (F n) β a E) → (∀ n T, 0 < T → FiniteFlow (F n) T) →
      (∀ n T, 0 < T → ∀ θ ∈ Ioc 0 s, FisherDecay (F n) T (p n) (K n) θ) →
      ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  have hg' : γ < 2 := by linarith
  have hm := momentConstant_pos hg' hβ ha hk
  have hp := add_pos zero_lt_one (div_pos (sub_pos.mpr hg') hβ)
  refine ⟨_,prefactor_pos hm hp s,_,half_pos (rate_pos hm (1+(2-γ)/β)),?_⟩
  intro F k u G φ p K E h hpl hkl hpn hkn hE he hf hd t ht
  have ht' := zero_lt_one.trans_le ht
  rw [neg_mul,← exponent_eq γ hβ]
  apply scalar_decay (y := fun τ => relativeInfo (u τ) (G τ))
    (fun {q a β r} => @power_exp q a β r) hm hp hs (zero_le_one.trans hE) ht
  intro θ hθ
  exact h.pass t ht' _ ⟨_,.of_forall (fun n =>
    exponential_at_theta (hpn n) hs' (hkn n) hβ ha (zero_lt_one.trans_le hE)
      (he n) (hf n) (hd n) hθ ht'),theta_limit hpl hkl hg hk hβ ha hθ.1 ht'⟩

end Fisher
