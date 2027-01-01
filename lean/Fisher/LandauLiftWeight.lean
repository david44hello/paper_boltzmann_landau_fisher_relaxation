-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftBoundary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- A joint majorant for the unweighted pair on each sphere. -/
def weight (x : V × ℝ) : ℝ := decay (7/2) x.1 * (1 + |x.2|) ^ (-(13/2:ℝ))

theorem weight_pos (x : V × ℝ) : 0 < weight x :=
  mul_pos (decay_pos _ _) (by positivity)

theorem weight_pair (x : V × ℝ) (ξ : Sphere) :
    decay 10 (x.1 + (x.2/2) • (ξ:V)) * decay 10 (x.1 - (x.2/2) • (ξ:V)) ≤ weight x := by
  let v := x.1 + (x.2/2) • (ξ:V)
  let w := x.1 - (x.2/2) • (ξ:V)
  have hr : ‖v-w‖ = |x.2| := by
    rw [show v-w = x.2 • (ξ:V) by dsimp [v,w]; module, norm_smul, sphere_unit,
      mul_one, Real.norm_eq_abs]
  have hm : ‖x.1‖ ≤ ‖v‖ + ‖w‖ := by
    have h := norm_add_le v w
    rw [show v+w = (2:ℝ) • x.1 by dsimp [v,w]; module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith [norm_nonneg x.1]
  have hd : 1 + ‖v‖ + ‖w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
    linarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have ha (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ ‖v‖ + ‖w‖) (p : ℝ) (hp : 0 ≤ p) :
      ((1 + ‖v‖) * (1 + ‖w‖)) ^ (-p) ≤ (1+u) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h := mul_le_mul (ha _ (norm_nonneg _) hm (7/2) (by norm_num))
    (ha _ (abs_nonneg _) (hr ▸ norm_sub_le v w) (13/2) (by norm_num))
    (by positivity) (by positivity)
  rw [← Real.rpow_add (by positivity), Real.mul_rpow (by positivity) (by positivity),
    show -(7/2:ℝ) + -(13/2) = -10 by norm_num] at h
  exact h

theorem fiber_weight {f : Density} {C : ℝ} (bf : JetBound f C) (x : V × ℝ) (ξ : Sphere) :
    ‖fiber f x ξ‖ ≤ C ^ 2 * weight x := by
  rw [fiber, norm_mul]
  refine (mul_le_mul (bf.value _) (bf.value _) (norm_nonneg _)
    ((norm_nonneg _).trans (bf.value _))).trans ?_
  rw [mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (weight_pair x ξ) (sq_nonneg _)

def polarWeight (γ : ℝ) (x : V × ℝ) : ℝ := x.2 ^ (γ+4) * weight x

private theorem far_bound {γ : ℝ} (hhi : γ ≤ 1) (x : V × ℝ) (hr : 0 < x.2)
    (hlo : -3 ≤ γ) :
    polarWeight γ x ≤ decay (7/2) x.1 * (1 + |x.2|) ^ (-(3/2:ℝ)) := by
  have h : x.2 ^ (γ+4) ≤ (1 + |x.2|) ^ (5:ℝ) :=
    (Real.rpow_le_rpow hr.le (by linarith [le_abs_self x.2]) (by linarith : 0 ≤ γ+4)).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
  refine (mul_le_mul_of_nonneg_right h (weight_pos x).le).trans_eq ?_
  rw [weight, mul_left_comm, ← Real.rpow_add (by positivity),
    show (5:ℝ) + -(13/2) = -(3/2) by norm_num]

theorem polarWeight_integrable {γ : ℝ} (hlo : -3 ≤ γ) (hhi : γ ≤ 1) :
    Integrable (polarWeight γ) polarVolume := by
  have hi : Integrable (fun r : ℝ => (1 + |r|) ^ (-(3/2:ℝ))) := by
    simp_rw [← Real.norm_eq_abs]
    apply integrable_one_add_norm
    norm_num
  refine (decay_integrable.mul_prod (hi.integrableOn (s := Ioi 0))).mono' ?_ ?_
  · unfold polarWeight weight decay
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hr : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hr] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ polarWeight γ x from
    mul_nonneg (Real.rpow_nonneg hx.le _) (weight_pos _).le)]
  exact far_bound hhi x hx hlo

theorem polarWeight_limits {γ : ℝ} (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (m : V) :
    Tendsto (fun r => r * polarWeight γ (m,r)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => r * polarWeight γ (m,r)) atTop (𝓝 0) := by
  have h₁ (r : ℝ) (hr : 0 < r) : 0 ≤ r * polarWeight γ (m,r) :=
    mul_nonneg hr.le (mul_nonneg (Real.rpow_nonneg hr.le _) (weight_pos _).le)
  have h₂ (r : ℝ) (hr : 0 < r) :
      r * polarWeight γ (m,r) ≤ r * (decay (7/2) m * (1 + r) ^ (-(3/2:ℝ))) := by
    have h := far_bound hhi (m,r) hr hlo
    dsimp only at h
    rw [abs_of_pos hr] at h
    exact mul_le_mul_of_nonneg_left h hr.le
  constructor
  · have ht : ContinuousAt (fun r : ℝ => r * (decay (7/2) m * (1 + r) ^ (-(3/2:ℝ)))) 0 := by
      fun_prop (disch := norm_num)
    have h0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
      (h0.mono h₁) (h0.mono h₂)
  · have ht : Tendsto (fun r : ℝ => (1+r) ^ (-(1/2:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun r : ℝ => decay (7/2) m * (1+r) ^ (-(1/2:ℝ))) atTop (𝓝 0)
        by simpa using ht.const_mul (decay (7/2) m))
      ((eventually_gt_atTop (0:ℝ)).mono h₁) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hd := decay_pos (7/2) m
    refine (h₂ r hr).trans ((mul_le_mul_of_nonneg_right (show r ≤ 1 + r by linarith)
      (by positivity)).trans_eq ?_)
    rw [mul_left_comm, show -(1/2:ℝ) = 1 + -(3/2) by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]

end Fisher.LandauLift
