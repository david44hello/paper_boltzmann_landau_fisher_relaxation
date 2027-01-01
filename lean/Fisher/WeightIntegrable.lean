-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Arbitrary polynomial weights of a rapidly decreasing scalar field are integrable. -/
theorem weight_integrable (g : Density) (hm : Measurable g)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ v : V, (1+‖v‖)^n * |g v| ≤ C) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun v => (1+‖v‖)^q * g v) ∧ Integrable (fun v => ‖v‖^q * g v) := by
  have hi : Integrable (fun v : V => (1 + ‖v‖) ^ (-(4 : ℝ))) := by
    apply integrable_one_add_norm
    norm_num [V, finrank_euclideanSpace]
  obtain ⟨n, hn⟩ := exists_nat_gt (q + 4)
  obtain ⟨C, hC⟩ := h n
  have hbound (v : V) :
      (1 + ‖v‖) ^ q * |g v| ≤ C * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
    have hv : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
    have hvpos : 0 < 1 + ‖v‖ := zero_lt_one.trans_le hv
    have hpow := Real.rpow_le_rpow_of_exponent_le hv hn.le
    rw [Real.rpow_natCast] at hpow
    rw [Real.rpow_neg hvpos.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hvpos (4 : ℝ))).2
    rw [mul_right_comm, ← Real.rpow_add hvpos]
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg (g v))).trans (hC v)
  have aux (w : Density) (hw : Measurable w) (hw₀ : ∀ v, 0 ≤ w v)
      (hw₁ : ∀ v, w v ≤ 1 + ‖v‖) :
      Integrable (fun v => w v ^ q * g v) := by
    refine (hi.const_mul C).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact (hw.pow (measurable_const : Measurable (fun _ : V => q))).mul hm
    · filter_upwards with v
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw₀ v) q)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hw₀ v) (hw₁ v) hq)
        (abs_nonneg (g v))).trans (hbound v)
  exact ⟨aux (fun v => 1 + ‖v‖) (measurable_const.add measurable_norm)
      (fun v => add_nonneg zero_le_one (norm_nonneg v)) (fun _ => le_rfl),
    aux (fun v => ‖v‖) measurable_norm (fun v => norm_nonneg v)
      (fun _ => le_add_of_nonneg_left zero_le_one)⟩

end Fisher
