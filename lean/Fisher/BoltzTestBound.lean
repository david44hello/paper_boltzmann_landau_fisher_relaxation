-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestEquation
public import Fisher.BoltzTestNear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

theorem far_bound {γ : ℝ} {b : Kernel} {ψ f : Density} (hγ : γ ≤ 0)
    (hb : AngularKernel b) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (hn : Normalized f) (n : ℕ)
    (hi : Integrable (weakEvent γ (boundedSymm b n) ψ f) eventMeasure) :
    |∫ e, weakEvent γ (boundedSymm b n) ψ f e - closeEvent γ (boundedSymm b n) ψ f e
      ∂eventMeasure| ≤ 24 * hessianSup ψ * B₂ b := by
  let k := boundedSymm b n
  let W := weakEvent γ k ψ f
  let N := closeEvent γ k ψ f
  have hi' : Integrable (fun e => W e - N e) eventMeasure := hi.sub (close_integrable hi)
  obtain ⟨he,he'⟩ := energyMass_integral hn
  have hB := (Povzner.truncated hb n).2.2
  have hs' := hessianSup_nonneg ψ
  rw [eventMeasure, integral_prod _ hi', ← Real.norm_eq_abs]
  refine le_trans (b := 4 * hessianSup ψ * B₂ k * ∫ z, energyMass f z) ?_ ?_
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (he.const_mul _) (.of_forall fun z => ?_)
    by_cases hz : z ∈ closePairs
    · have heq (σ : Sphere) : W (z,σ) - N (z,σ) = 0 := by
        dsimp only [N, W, closeEvent]
        rw [ite_eq_left (show pre (z,σ) ∈ closePairs from hz), sub_self]
      simp_rw [heq, integral_zero, norm_zero]
      have h₁ := hp z.1
      have h₂ := hp z.2
      have h₃ : 0 ≤ B₂ k := (Povzner.truncated hb n).2.1
      unfold energyMass
      positivity
    · have heq (σ : Sphere) : W (z,σ) - N (z,σ) = W (z,σ) := by
        dsimp only [N, W, closeEvent]
        rw [ite_eq_right (show pre (z,σ) ∉ closePairs from hz), sub_zero]
      simp_rw [heq]
      dsimp [W, k]
      rw [event_average hb hs.continuous]
      exact distant_bound hγ (Povzner.truncated hb n).1 hs hc hp z (le_of_not_gt hz)
  · rw [he']
    unfold k
    linarith only [mul_le_mul_of_nonneg_left hB hs']

theorem cutoff_bound {γ : ℝ} {b : Kernel} {ψ f : Density}
    (hγ : -3 < γ) (hγ' : γ ≤ 0) (hb : AngularKernel b)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hn : Normalized f)
    (hi : Integrable (collisionWeight 2 γ f))
    (hE : Integrable (entropyIntegrand γ b f) eventMeasure) (n : ℕ) :
    |∫ z, integrand γ (boundedSymm b n) ψ f z| ≤
      (1 + 25 * B₂ b) * hessianSup ψ * (Real.sqrt (dissipation γ b f) + 1) := by
  let W := weakEvent γ (boundedSymm b n) ψ f
  let N := closeEvent γ (boundedSymm b n) ψ f
  have hw : Integrable W eventMeasure := (integrable_weak hb hp hm hi hs.continuous hc n).2
  have he : (∫ z, integrand γ (boundedSymm b n) ψ f z) = ∫ e, W e ∂eventMeasure := by
    rw [eventMeasure, integral_prod _ hw]
    exact integral_congr_ae (.of_forall fun z => (event_average hb hs.continuous n γ f z).symm)
  have h₁ := close_bound hb hγ hp hm hn hs hc hE n hw
  have h₂ := far_bound hγ' hb hs hc hp hn n hw
  rw [integral_sub hw (close_integrable hw)] at h₂
  rw [he, ← sub_add_cancel (∫ e, W e ∂eventMeasure) (∫ e, N e ∂eventMeasure)]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  linarith only [mul_nonneg (mul_nonneg (B_nonneg hb) (hessianSup_nonneg ψ))
    (Real.sqrt_nonneg (dissipation γ b f))]

/-- Static time pairing estimate for soft potentials and the Maxwell
endpoint. Entropy integrability is required only for the tested density. -/
theorem static_bound {γ B : ℝ} {b : Kernel} {ψ f : Density}
    (hγ : -3 < γ) (hγ' : γ ≤ 0) (hb : AngularKernel b) (hB : B₂ b ≤ B)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hn : Normalized f)
    (hi : Integrable (collisionWeight 2 γ f))
    (hE : Integrable (entropyIntegrand γ b f) eventMeasure) :
    |∫ z, integrand γ b ψ f z| ≤
      (1 + 25 * B) * hessianSup ψ * (Real.sqrt (dissipation γ b f) + 1) := by
  refine le_trans (b := (1 + 25 * B₂ b) * hessianSup ψ * (Real.sqrt (dissipation γ b f) + 1))
    (le_of_tendsto (rate_limit hb hs hc hp hm hi).abs
      (.of_forall (cutoff_bound hγ hγ' hb hs hc hp hm hn hi hE))) ?_
  have := hessianSup_nonneg ψ
  gcongr

end Fisher.BoltzTest
