-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterReference

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p x t : ℝ}

@[fun_prop] theorem measurable_f (p : ℝ) : Measurable (f p) := by
  unfold f
  exact Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)

@[fun_prop] theorem measurable_angleDensity (p x : ℝ) : Measurable (angleDensity p x) := by
  unfold angleDensity Q
  fun_prop

theorem angleDensity_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    referenceDensity p x t ≤ angleDensity p x t ∧ angleDensity p x t ≤ referenceDensity 1 x t := by
  obtain ⟨hl, hu⟩ := Q_bounds hp (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht)
  have hx' := hx.1
  have ht' := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hQ : 0 < Q p x t := by linarith [mul_pos hx' ht']
  have h1 : Qc 1 x t = 1+x*t := by unfold Qc; ring
  unfold angleDensity referenceDensity
  rw [h1]
  constructor <;> gcongr

theorem angleDensity_integrable (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (angleDensity p x) (Ioo 0 1) := by
  refine (reference_integral zero_lt_one hx).1.mono' ?_ ?_
  · exact (measurable_angleDensity p x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ angleDensity p x t by unfold angleDensity; positivity)]
    exact (angleDensity_bounds hp hx ht).2

theorem A_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    referenceAngle p x ≤ A p x ∧ A p x ≤ referenceAngle 1 x := by
  have hi := angleDensity_integrable hp hx
  obtain ⟨ip, ep⟩ := reference_integral (zero_lt_one.trans_le hp) hx
  obtain ⟨i1, e1⟩ := reference_integral zero_lt_one hx
  rw [← ep, ← e1]
  exact ⟨setIntegral_mono_on ip hi measurableSet_Ioo fun _ ht => (angleDensity_bounds hp hx ht).1,
    setIntegral_mono_on hi i1 measurableSet_Ioo fun _ ht => (angleDensity_bounds hp hx ht).2⟩

/-- One power of the denominator is controlled by the difference quotient,
and its square root by the value of the affine comparison at the left endpoint. -/
theorem slopeDensity_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    referenceSlope x t / √(d p x) ≤ slopeDensity p x t ∧
    slopeDensity p x t ≤ p * referenceSlope x t := by
  have hx' := hx.1
  have ht' := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hx1 := sub_pos.mpr hx.2
  have hf := f_bounds hp (Ioo_subset_Icc_self ht)
  have hd := d_bounds hp (Ioo_subset_Icc_self hx)
  obtain ⟨hl, hu⟩ := Q_bounds hp (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht)
  have hq : 0 < Q p x t := lt_of_lt_of_le (by positivity) hl
  have hqf : Q p x t ≤ f p t * (1+x*t) := by
    unfold Q
    linarith [mul_nonneg (sub_nonneg.mpr hf.1) (mul_pos hx' (by linarith : 0 < 1+t)).le]
  have hqd : √(Q p x t) ≤ √(d p x) * √(1+x*t) := by
    rw [← sqrt_mul (by linarith [hd.1])]
    apply sqrt_le_sqrt
    apply hu.trans
    unfold Qc
    have h := mul_nonneg (sub_nonneg.mpr hd.1) (mul_pos hx' ht').le
    unfold d at *
    linarith
  have hf' : 0 < f p t := by linarith [hf.1]
  have hd' : 0 < d p x := by linarith [hd.1]
  unfold referenceSlope slopeDensity
  constructor
  · field_simp
    calc
      _ ≤ (√(d p x) * √(1+x*t)) * (f p t * (1+x*t)) := by gcongr
      _ = _ := by rw [mul_comm t x]; ring
  · rw [← mul_div_assoc, mul_one]
    gcongr
    exact hf.2

theorem slopeDensity_integrable (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (slopeDensity p x) (Ioo 0 1) := by
  refine ((reference_slope_integral hx).1.const_mul p).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold slopeDensity Q
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hf := (f_bounds hp (Ioo_subset_Icc_self ht)).1
    have hq := Q_ge_one hp (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht)
    rw [Real.norm_of_nonneg (show 0 ≤ slopeDensity p x t by unfold slopeDensity; positivity)]
    exact (slopeDensity_bounds hp hx ht).2

theorem slopeIntegral_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 / (1+x) / √(d p x) ≤ slopeIntegral p x ∧ slopeIntegral p x ≤ p * (2 / (1+x)) := by
  have hi := slopeDensity_integrable hp hx
  obtain ⟨i1, e1⟩ := reference_slope_integral hx
  rw [← e1, ← integral_div, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (i1.div_const _) hi measurableSet_Ioo fun _ ht =>
    (slopeDensity_bounds hp hx ht).1, setIntegral_mono_on hi (i1.const_mul _) measurableSet_Ioo
      fun _ ht => (slopeDensity_bounds hp hx ht).2⟩

theorem A_mem (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) : A p x ∈ Ioo (0 : ℝ) (π/2) := by
  obtain ⟨hl, hu⟩ := A_bounds hp hx
  exact ⟨lt_of_lt_of_le (reference_trig (zero_lt_one.trans_le hp) hx).1.1 hl,
    lt_of_le_of_lt hu (reference_trig zero_lt_one hx).1.2⟩

theorem theta_mem (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) : theta p x ∈ Ioo (0 : ℝ) π := by
  obtain ⟨hl, hu⟩ := A_mem hp hx
  unfold theta
  constructor <;> linarith

theorem G_pos (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < G p x := by
  have hd := (d_bounds hp (Ioo_subset_Icc_self hx)).1
  have := hx.1
  exact div_pos (lt_of_lt_of_le (by positivity) (slopeIntegral_bounds hp hx).1) (by positivity)

theorem half_sin_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 / (1+x) ≤ sin (theta p x / 2) / (1-x) ∧
    sin (theta p x / 2) / (1-x) ≤ p / D p x := by
  have h := sub_pos.mpr hx.2
  obtain ⟨hl, hu⟩ := A_bounds hp hx
  have ha := A_mem hp hx
  have h1 := reference_trig zero_lt_one hx
  have h2 := reference_trig (zero_lt_one.trans_le hp) hx
  have l := cos_le_cos_of_nonneg_of_le_pi ha.1.le (by linarith [h1.1.2, pi_pos]) hu
  have u := cos_le_cos_of_nonneg_of_le_pi h2.1.1.le (by linarith [ha.2, pi_pos]) hl
  rw [h1.2.1, show D 1 x = 1+x by unfold D d; ring] at l
  rw [h2.2.1] at u
  rw [show theta p x / 2 = π/2 - A p x by unfold theta; ring, sin_pi_div_two_sub,
    le_div_iff₀ h, div_le_iff₀ h]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact ⟨l, u⟩

theorem half_cos_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * √x * √(d p x) / D p x ≤ cos (theta p x / 2) ∧
    cos (theta p x / 2) ≤ 2 * √x / (1+x) := by
  obtain ⟨hl, hu⟩ := A_bounds hp hx
  have ha := A_mem hp hx
  have h1 := reference_trig zero_lt_one hx
  have h2 := reference_trig (zero_lt_one.trans_le hp) hx
  have l := sin_le_sin_of_le_of_le_pi_div_two (by linarith [h2.1.1, pi_pos]) ha.2.le hl
  have u := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1, pi_pos]) h1.1.2.le hu
  rw [h1.2.2, D, show d 1 x = 1 by unfold d; ring, sqrt_one, mul_one] at u
  rw [h2.2.2] at l
  rw [show theta p x / 2 = π/2 - A p x by unfold theta; ring, cos_pi_div_two_sub]
  exact ⟨l, u⟩

theorem cos_mul_G_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    4 / (D p x * (1+x)) ≤ cos (theta p x / 2) * G p x ∧
    cos (theta p x / 2) * G p x ≤ 4 * p / (1+x)^2 := by
  have := hx.1
  have hd := (d_bounds hp (Ioo_subset_Icc_self hx)).1
  have hD := D_ge hp (Ioo_subset_Icc_self hx)
  have hD' : 0 < D p x := by linarith
  have hg := G_pos hp hx
  obtain ⟨cl, cu⟩ := half_cos_bounds hp hx
  obtain ⟨gl, gu⟩ := slopeIntegral_bounds hp hx
  have hcos : 0 ≤ cos (theta p x / 2) := le_trans (by positivity) cl
  unfold G at *
  constructor
  · calc
      _ = (2 * √x * √(d p x) / D p x) * (2 / (1+x) / √(d p x) / √x) := by field_simp; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (2 * √x / (1+x)) * (p * (2 / (1+x)) / √x) := by gcongr
      _ = _ := by field_simp; ring

end Fisher.Scatter
