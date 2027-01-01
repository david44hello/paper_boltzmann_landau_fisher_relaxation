-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentLimit
public import Fisher.LandauMomentSoft
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

theorem project_smul (x u : V) (c : ℝ) : project x (c • u) = c • project x u := by
  unfold project tanProj
  rw [real_inner_smul_left, mul_smul, smul_sub]

theorem flux_score {g : Density} (hg : Rapid g) (γ : ℝ) (v w : V) :
    flux γ g v w = ‖v-w‖^(γ+2) • ((g v * g w) • score g v w) := by
  have hv := hg.positive v
  have hw := hg.positive w
  unfold flux score
  rw [log_grad (hg.diff v) hv, log_grad (hg.diff w) hw, ← project_smul _ _ (g v * g w), smul_sub,
    ← mul_smul, ← mul_smul, mul_inv_cancel_right₀ hw.ne',
    mul_comm (g v) (g w), mul_inv_cancel_right₀ hv.ne']

theorem weak_split {g : Density} (hg : Rapid g) {γ : ℝ} (hγ : γ < -2) (k : ℝ) :
    weak k γ g = fun u => weakExterior k γ g u + pair g (near k γ g) u := by
  funext u
  unfold weakExterior near pair
  by_cases hr : ‖u.1-u.2‖ < 1
  · simp only [hγ, hr, and_self, ite_true, zero_add, weak, flux_score hg, real_inner_smul_right]
    ring
  · simp [hr]

/-- Classical symmetrized identity for hard and moderately soft potentials. -/
theorem symmetrized_of_classical {T γ k : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : ∀ n ≤ 1, DecayOnStrips T f n) (hd' : DecayOnStrips T (timeD T f) 0)
    (hk : 1 < k) (hγ : -2 ≤ γ) (t : ℝ) (ht : t ∈ Ioo 0 T) : Symmetrized k γ f t := by
  have hγ' : -3 ≤ γ := by linarith
  have h := exterior_identity (rapid_strips hc hd ht) (hc.smooth t ⟨ht.1,ht.2.le⟩)
    (finiteWeights_of_strips hc (hd 0 (by norm_num)) ht) hk hγ'
  have he : weakExterior k γ (f t) = weak k γ (f t) := by
    funext u
    simp [weakExterior, not_lt.mpr hγ]
  have ho : outer k γ = production k γ := by
    funext v w
    simp [outer, not_lt.mpr hγ]
  rw [he, ho] at h
  unfold Symmetrized
  rw [← h]
  exact weak_derivative hc hd hd' ht hγ' hk

/-- Integration by parts restricted to relative distances at least one.
The near term keeps the projected logarithmic derivative. -/
theorem split_of_classical {T γ k : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : ∀ n ≤ 1, DecayOnStrips T f n) (hd' : DecayOnStrips T (timeD T f) 0)
    (hk : 1 < k) (hγ : γ ∈ Ico (-3:ℝ) (-2))
    (t : ℝ) (ht : t ∈ Ioo 0 T) : SplitIdentity k γ f t := by
  have hg := rapid_strips hc hd ht
  have he := exterior_identity hg (hc.smooth t ⟨ht.1,ht.2.le⟩)
    (finiteWeights_of_strips hc (hd 0 (by norm_num)) ht) hk hγ.1
  have h₁ := weakExterior_integrable hg hk hγ.1
  have h₂ : Integrable (pair (f t) (near k γ (f t))) pairs := by
    have hi := ((weak_integral hg hγ.1 hk).1).sub h₁
    rw [weak_split hg hγ.2] at hi
    exact hi.congr (ae_of_all _ (fun u => by simp))
  have h := weak_derivative hc hd hd' ht hγ.1 hk
  rw [weak_split hg hγ.2, integral_add h₁ h₂, he] at h
  exact h

end Fisher.LandauMoment
