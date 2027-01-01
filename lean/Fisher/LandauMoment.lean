-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentIdentity
public import Fisher.LandauMomentContinuity
@[expose] public section

/-!
# Landau moment inequalities

The differential estimates of Proposition 6.1 use the normalization
in which the Landau second angular moment is 16. All constants precede
the flow and time horizon in the quantifiers. Spatial and temporal
decay on strips is supplied by `SchwartzStrips.lift`.
-/

noncomputable section
open Set
namespace Fisher.LandauMoment

/-- Part (a), in differential form. The constants are explicit functions
of the two exponents. -/
theorem hard {k γ : ℝ} (hk : 1 < k) (hγ : γ ∈ Icc (0:ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T : ℝ} {f : Flow}, Classical .landau γ T f →
      LiftRegularity T f → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ 16 * (C - c * weightMoment (2*k) (f t)) := by
  have hL := loss_pos hk γ
  have hC := regularCost_pos hk γ
  refine ⟨regularCost k γ / 16, loss k γ / 16, by positivity, by positivity, ?_⟩
  intro T f hc hd hn t ht
  have hf := fun v => (hc.positive t ⟨ht.1,ht.2.le⟩ v).le
  have hi := finiteWeights_of_strips hc (hd.1 0 (by norm_num)) ht
  have hγ' : -2 ≤ γ := by linarith [hγ.1]
  refine ⟨_, symmetrized_of_classical hc (fun n h => hd.1 n (by omega))
    (hd.2 0 (by norm_num)) hk hγ' t ht, ?_⟩
  have h := regular_bound hk hγ' (hn t ht) hf hi (production_integrable hk hγ' hf hi)
  have hm := moment_mono hf hi (show k ≤ high k γ by unfold high; linarith [hγ.1])
  linarith only [h, mul_le_mul_of_nonneg_left hm hL.le]

/-- Part (b), including the endpoint γ = −2. -/
theorem moderate {k γ : ℝ} (hk : 1 < k) (hγ : γ ∈ Ico (-2:ℝ) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {f : Flow}, Classical .landau γ T f →
      LiftRegularity T f → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ 16 * C := by
  have hC := regularCost_pos hk γ
  refine ⟨regularCost k γ / 16, by positivity, ?_⟩
  intro T f hc hd hn t ht
  have hf := fun v => (hc.positive t ⟨ht.1,ht.2.le⟩ v).le
  have hi := finiteWeights_of_strips hc (hd.1 0 (by norm_num)) ht
  refine ⟨_, symmetrized_of_classical hc (fun n h => hd.1 n (by omega))
    (hd.2 0 (by norm_num)) hk hγ.1 t ht, ?_⟩
  have h := regular_bound hk hγ.1 (hn t ht) hf hi (production_integrable hk hγ.1 hf hi)
  have hp : 0 ≤ high k γ := by unfold high; linarith [hγ.1]
  have hm := zero_le_one.trans (moment_ge_one (hn t ht) hf hi hp)
  linarith only [h, mul_nonneg (loss_pos hk γ).le hm]

/-- Part (c), in differential form with the actual Landau entropy dissipation. -/
theorem verySoft {k γ : ℝ} (hk : 2 ≤ k) (hγ : γ ∈ Ico (-3:ℝ) (-2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {f : Flow}, Classical .landau γ T f →
      LiftRegularity T f → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ dissipation γ (f t) * weightMoment (2*k) (f t) + 16 * C := by
  have hk' : 1 < k := by linarith
  have hC := softCost_pos hk' γ
  refine ⟨softCost k γ / 16, by positivity, ?_⟩
  intro T f hc hd hn t ht
  have hf := fun v => (hc.positive t ⟨ht.1,ht.2.le⟩ v).le
  have hi := finiteWeights_of_strips hc (hd.1 0 (by norm_num)) ht
  refine ⟨_, split_of_classical hc (fun n h => hd.1 n (by omega))
    (hd.2 0 (by norm_num)) hk' hγ t ht, ?_⟩
  have h := soft_bound hk hγ (hn t ht) hf hi
    (diss_integrable hc ht (fun n h => hd.1 n (by omega)) hγ)
  have hp := high_pos hk' hγ.1 (fun _ => hk)
  have hm := zero_le_one.trans (moment_ge_one (hn t ht) hf hi hp.le)
  linarith only [h, mul_nonneg (loss_pos hk' γ).le hm]

end Fisher.LandauMoment
