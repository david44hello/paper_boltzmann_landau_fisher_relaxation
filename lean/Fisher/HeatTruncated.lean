-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.HeatBounds
public import Fisher.HeatCut
public import Fisher.RiccatiLow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

theorem HeatBounds.truncated {M s θ δ : ℝ} {y K w : ℝ → ℝ} (h : HeatBounds M y K)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (huδ : y 0 / M ≤ 4/δ)
    (hw0 : ∀ r > 0, 0 ≤ w r)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, 1/1700*r^(-1-s) ≤ w r)
    (hi : IntegrableOn (fun r => K r * w r) (Ioi δ)) :
    1/1700 / 64 * (M^(-θ) * (y 0)^(1+θ)) ≤ ∫ r in Ioi δ, K r * w r := by
  let u := y 0/M
  have hM := h.mass
  have h0 := h.nonneg 0 le_rfl
  have hu : 0 ≤ u := div_nonneg h0 hM.le
  have hmu : y 0 = M*u := by unfold u; field_simp
  have hm : ∀ z z' : ℝ, δ ≤ z → (∫ r in Ioc z z', K r * w r) ≤ ∫ r in Ioi δ, K r * w r := by
    intro z z' hz
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall
      (fun _ (hx : _ ∈ Ioc z z') => hz.trans_lt hx.1))
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := δ))] with r hr
    have hr0 : 0 < r := hδ.trans hr
    exact mul_nonneg (h.positive hr0) (hw0 r hr0)
  rw [← sPower_mass hM h0 (show u = y 0/M from rfl), ← mul_assoc]
  rcases le_total 8 u with hlarge | hsmall
  · have hup : 0 < u := by linarith
    have hlow : δ ≤ 4/u := by
      rw [le_div_iff₀ hup, mul_comm]
      exact (le_div_iff₀ hδ).mp huδ
    refine le_trans (heat_truncated hlarge hM hθ hθs hs (fun r => K r*w r)
      (hi.mono_set (fun _ hx => hlow.trans_lt hx.1)) ?_) (hm _ _ hlow)
    intro r hr
    have hr0 := hδ.trans (hlow.trans_lt hr.1)
    have hr1 : r ≤ 1 := hr.2.trans ((div_le_one hup).mpr hlarge)
    exact mul_le_mul (h.drop hmu hr0) (hw r ⟨hr0,hr1⟩) (by positivity) (h.positive hr0)
  · refine le_trans (heat_low hM hu hsmall hθ hθs hs (fun r => K r*w r)
      (hi.mono_set (fun _ hx => hδ'.trans_lt hx.1)) ?_) (hm _ _ hδ')
    intro r hr
    have hr0 := hδ.trans (hδ'.trans_lt hr.1)
    rw [← hmu]
    exact mul_le_mul (h.linear hr0) (hw r ⟨hr0,hr.2⟩) (by positivity) (h.positive hr0)

end Fisher
