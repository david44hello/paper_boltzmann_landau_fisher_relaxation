-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentNear
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

/-- Classical weak identity after integrating by parts on the unit near
region. The normal component of the Landau flux vanishes on its boundary. -/
def SplitIdentity (k γ : ℝ) (f : Flow) (t : ℝ) : Prop :=
  HasDerivAt (fun r => weightMoment (2*k) (f r))
    ((∫ u, pair (f t) (outer k γ) u ∂pairs) +
      ∫ u, pair (f t) (near k γ (f t)) u ∂pairs) t

def softCost (k γ : ℝ) :=
  cost (high k γ) (loss k γ) (8 * gain k γ + gradCost k / 2)

theorem softCost_pos {k : ℝ} (hk : 1 < k) (γ : ℝ) : 0 < softCost k γ :=
  cost_pos _ (loss_pos hk γ)
    (add_pos (mul_pos (by norm_num) (gain_pos hk γ)) (half_pos (gradCost_pos hk)))

theorem soft_bound {k γ : ℝ} (hk : 2 ≤ k) (hγ : γ ∈ Ico (-3:ℝ) (-2))
    {f : Density} (hn : Normalized f) (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f)
    (hD : Integrable (pair f (dissKernel γ f)) pairs) :
    (∫ u, pair f (outer k γ) u ∂pairs) + (∫ u, pair f (near k γ f) u ∂pairs) ≤
      dissipation γ f * weightMoment (2*k) f + softCost k γ -
        loss k γ * weightMoment (2 * high k γ) f := by
  have hk' : 1 < k := by linarith
  have hp := high_pos hk' hγ.1 (fun _ => hk)
  have h₁ := outer_integral_bound hk' hp hn hf hi (outer_integrable hk' γ hf hi)
  have h₂ := (le_abs_self _).trans (near_integral_bound hk hγ.1 hn hf hi hD).2
  have hB : 0 < 8 * gain k γ + gradCost k / 2 :=
    add_pos (mul_pos (by norm_num) (gain_pos hk' γ)) (half_pos (gradCost_pos hk'))
  have h₃ := absorb_moment hn hf hi hp (low_gap k hγ.1) (loss_pos hk' γ) hB
  have he : low k γ = k-2 := by
    unfold low
    rw [max_eq_right (by linarith [hγ.2] : γ/2 + 1 ≤ 0), add_zero]
  rw [he] at h₁ h₃
  unfold softCost
  linarith only [h₁, h₂, h₃]

end Fisher.LandauMoment
