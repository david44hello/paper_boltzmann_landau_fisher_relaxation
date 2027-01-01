-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannTheorem

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder

/-- For p > 1, given spherical heat evolution, both physical margins of
Theorem 4.4(b) hold with p equal to the inverse-power exponent minus one. -/
theorem physical_eta (h : SphereAnalysis) {p : ℝ} (hp : 1 < p) :
    let γ := 1 - 4 * Scatter.s p
    let Λ := best (collisionKernel p)
    let η := 1 - γ^2/(4*Λ)
    (p ≤ 4/3 → 1/25 ≤ η) ∧
    (4/3 < p → 0 < 1 - γ^2/4 ∧ 1 - γ^2/4 ≤ η) ∧
    boltzmannFactor (Scatter.cLower p) (Scatter.s p) γ Λ =
      2 * η * Scatter.cLower p * (1 / (54400 * (1 - Scatter.s p))) := by
  intro γ Λ η
  have hm : γ^2 / 4 < Λ := (physical_margin_best h hp).1
  have hΛ : 0 < Λ := lt_of_le_of_lt (by positivity : 0 ≤ γ^2 / 4) hm
  refine ⟨?_,?_,?_⟩
  · intro hsoft
    obtain ⟨hl,hb,hs,_⟩ := h.physical_soft_bounds hp hsoft
    have hs' : γ^2/4 < 25/24 * (γ^2/4) := hs
    exact margin_eta (by linarith) (hb.trans hl)
  · intro hother
    obtain ⟨hl,hb,_⟩ := h.physical_other_bounds hother
    have h₁ : 1 ≤ Λ := hl
    exact ⟨sub_pos.mpr hb,sub_le_sub_left
      (div_le_div_of_nonneg_left (sq_nonneg γ) (by norm_num) (by linarith)) _⟩
  · unfold boltzmannFactor η
    have hs : 0 < 1 - Scatter.s p := sub_pos.mpr (s_lt_one_of_one_lt hp)
    field_simp
    ring

end Fisher
