-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Time
public import Fisher.ClockCompare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- The regularized moment envelope in the two potential ranges. -/
def MomentEnvelope (T γ A : ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioc 0 T, m r ≤ if 0 ≤ γ then A else A * (1+r)

variable {T κ θ t A γ q : ℝ} {m y : ℝ → ℝ}

theorem soft_clock_pos (hθ : 0 < θ) (ht : 0 < t) :
    0 < ∫ r in Ioc 0 t, (1+r)^(-θ) :=
  lt_of_lt_of_le (by positivity) (soft_clock_lower hθ ht)

theorem soft_clock_rate (hg : γ < 0) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t) :
    (∫ r in Ioc 0 t, (1+r)^(-θ)) ^ (-1/θ) = creationRate γ θ t := by
  rw [creationRate, ite_eq_right (not_le.mpr hg), soft_clock hθ hθ1 ht]
  split_ifs with h
  · subst θ
    rw [div_one, Real.rpow_neg_one]
  · have hh : 0 < 1-θ := sub_pos.mpr (lt_of_le_of_ne hθ1 h)
    have hn : 0 < (1+t)^(1-θ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by linarith) hh)
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

theorem Dissipation.creation (d : Dissipation T κ θ m y)
    (hk : 0 < κ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 < t) (htT : t ≤ T)
    (hA : 0 < A) (hm : MomentEnvelope T γ A m) :
    y t ≤ (θ * κ)^(-1/θ) * A * creationRate γ θ t := by
  have hp : ∀ r ∈ Ioc 0 t, 0 < m r := fun r hr =>
    d.moment_pos r ⟨hr.1, hr.2.trans htT⟩
  by_cases hg : 0 ≤ γ
  · rw [creationRate, ite_eq_left hg]
    exact d.compare hk hθ ht htT hA ht fun hi =>
      clock_constant hA hθ ht hi hp (fun r hr => by
        simpa only [ite_eq_left hg] using hm r ⟨hr.1, hr.2.trans htT⟩)
  · rw [← soft_clock_rate (not_le.mp hg) hθ hθ1 ht]
    exact d.compare hk hθ ht htT hA (soft_clock_pos hθ ht) fun hi =>
      clock_power hA hθ ht hi hp (fun r hr => by
        simpa only [ite_eq_right hg] using hm r ⟨hr.1, hr.2.trans htT⟩) le_rfl

/-- Polynomial decay obtained directly from the lower bound on the clock
over the entire interval. -/
theorem Dissipation.polynomial (d : Dissipation T κ θ m y)
    (hk : 0 < κ) (hθ : 0 < θ) (ht : 1 ≤ t) (htT : t ≤ T)
    (hA : 0 < A) (hm : MomentEnvelope T γ A m)
    (hg : γ < 2) (hq : 0 < q) (he : θ = (2-γ)/q) :
    y t ≤ (θ * κ)^(-1/θ) * A * (2:ℝ)^(1/θ) * decayRate γ q t := by
  have ht0 : 0 < t := by linarith
  have hp : ∀ r ∈ Ioc 0 t, 0 < m r := fun r hr =>
    d.moment_pos r ⟨hr.1, hr.2.trans htT⟩
  have ha : 0 < 2-γ := sub_pos.mpr hg
  have hw : -1/θ = -q/(2-γ) := by rw [he]; field_simp
  have h1 : (1+t)/2 ≤ t := by linarith
  have heq : ((1+t)/2)^(-1/θ) = (2:ℝ)^(1/θ) * (1+t)^(-1/θ) := by
    rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
      neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  by_cases h : 0 ≤ γ
  · have hB : 0 < (1+t)/2 := by positivity
    have hc := d.compare hk hθ ht0 htT hA hB (fun hi => by
      refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
      exact clock_constant hA hθ ht0 hi hp fun r hr => by
        simpa only [ite_eq_left h] using hm r ⟨hr.1,hr.2.trans htT⟩)
    rw [heq] at hc
    rw [decayRate, ite_eq_left h, ← hw, mul_assoc _ ((2:ℝ)^(1/θ))]
    exact hc
  · have hB : 0 < ((1+t)/2)*(1+t)^(-θ) := by positivity
    have hc := d.compare hk hθ ht0 htT hA hB (fun hi => by
      refine clock_power hA hθ ht0 hi hp (fun r hr => ?_) ?_
      · simpa only [ite_eq_right h] using hm r ⟨hr.1,hr.2.trans htT⟩
      · exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) (soft_clock_lower hθ ht0))
    have ht1 : 0 < 1+t := by linarith
    have hr : ((1+t)/2 * (1+t)^(-θ)) ^ (-1/θ) =
        (2:ℝ)^(1/θ) * (1+t)^(-(q-(2-γ))/(2-γ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), heq, mul_assoc,
        ← Real.rpow_mul ht1.le, ← Real.rpow_add ht1]
      congr 2
      rw [show -θ*(-1/θ) = 1 by field_simp, hw]
      field_simp
      ring
    rw [hr] at hc
    rw [decayRate, ite_eq_right h, mul_assoc _ ((2:ℝ)^(1/θ))]
    exact hc

end Fisher
