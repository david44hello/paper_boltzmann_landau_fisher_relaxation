-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

/-- Factor from the derivative of the squared impact parameter. -/
def E (p x : ℝ) : ℝ := (1 + (2*s p - 1)*x) / (1+x) ^ (2*s p - 1)

variable {p x : ℝ}

theorem s_pos (hp : 1 ≤ p) : 0 < s p := by
  unfold s
  positivity

theorem s_le_one (hp : 1 ≤ p) : s p ≤ 1 := by
  rw [s, div_le_iff₀ (by positivity)]
  simpa

theorem numerator_pos (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 1 + (2*s p - 1)*x := by
  linarith [hx.2, mul_pos (s_pos hp) hx.1]

theorem E_pos (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < E p x := by
  have := hx.1
  exact div_pos (numerator_pos hp hx) (by positivity)

private theorem factor_bounds {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 ≤ (1 + a*x) / (1+x)^a ∧ (1 + a*x) / (1+x)^a ≤ (1+a) / (2:ℝ)^a := by
  have hx' := hx.1
  have hw : 0 < 1 + x := by positivity
  constructor
  · rw [one_le_div (by positivity)]
    exact rpow_one_add_le_one_add_mul_self (by linarith) ha ha'
  · have h := rpow_one_add_le_one_add_mul_self (s := (1-x)/(1+x))
      (by have := sub_pos.mpr hx.2; exact le_trans (by norm_num) (by positivity : 0 ≤ (1-x)/(1+x))) ha ha'
    rw [show 1+(1-x)/(1+x) = 2/(1+x) by field_simp; ring, div_rpow (by norm_num) hw.le] at h
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc]
    calc
      _ ≤ (1+a*x) * (1 + a * ((1-x)/(1+x))) := by gcongr
      _ ≤ _ := by
        field_simp
        have hn := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (mul_nonneg hx'.le
          (sub_nonneg.mpr hx.2.le))
        linarith

theorem E_soft (hp : 1 ≤ p) (hp2 : p ≤ 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 ≤ E p x ∧ E p x ≤ s p * (2 : ℝ) ^ (2 - 2*s p) := by
  have h : 0 ≤ 2*s p - 1 := by
    unfold s
    field_simp
    linarith
  have hb := factor_bounds h (by linarith [s_le_one hp]) hx
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [show 2 - 2*s p = 1 - (2*s p - 1) by ring,
    rpow_sub (by norm_num : (0:ℝ) < 2) 1 (2*s p - 1), rpow_one]
  ring

theorem E_hard (hp : 2 < p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2*s p ≤ E p x ∧ E p x ≤ 2 := by
  have hp1 : 1 ≤ p := by linarith
  have h : 0 ≤ 1 - 2*s p := by
    unfold s
    field_simp
    linarith
  have hw : 1 ≤ 1+x := by linarith [hx.1]
  have hx0 := hx.1
  have hn := numerator_pos hp1 hx
  unfold E
  rw [show 2*s p - 1 = -(1 - 2*s p) by ring, Real.rpow_neg (by linarith : 0 ≤ 1+x), div_inv_eq_mul]
  constructor
  · exact le_trans (by nlinarith [hx.2] : 2 * s p ≤ 1 + -(1 - 2*s p)*x)
      (le_mul_of_one_le_right (by linarith) (one_le_rpow hw h))
  · calc
      _ ≤ 1 * (1+x) := by
        apply mul_le_mul _ _ (by positivity) zero_le_one
        · nlinarith
        · simpa using rpow_le_rpow_of_exponent_le hw (by linarith [s_pos hp1] : 1-2*s p ≤ 1)
      _ ≤ 2 := by linarith [hx.2]

theorem comparison_ratio (hp : 1 < p) (hp2 : p ≤ 2) :
    cLower p / cUpper p = (s p) ^ (1 + 2*s p) / (2:ℝ) ^ (2 - 2*s p) := by
  have hp0 : 0 < p := by linarith
  rw [cLower, cUpper, ite_eq_left hp2, ite_eq_left hp2]
  have h : (s p) ^ (1 + 2*s p) = 1 / p ^ (1 + 2*s p) := by
    rw [s, div_rpow zero_le_one hp0.le, one_rpow]
  rw [h, s]
  field_simp

/-- Squared impact parameter in turning-point coordinates. -/
def impactSq (p x : ℝ) : ℝ := x * (1-x) ^ (-2*s p)

/-- Angular cross-section evaluated at the parameter x. -/
def paramKernel (p x : ℝ) : ℝ := impactSlope p x / (2 * sin (theta p x) * G p x)

def ratio (p x : ℝ) : ℝ := paramKernel p x / powerKernel (s p) (cos (theta p x))

theorem powerKernel_pos {σ c : ℝ} (hc : c < 1) : 0 < powerKernel σ c :=
  rpow_pos_of_pos (by linarith) _

theorem powerKernel_half_angle (σ : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) π) :
    powerKernel σ (cos y) = 1 / (sin (y/2) ^ (1 + 2*σ) * sin (y/2)) := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [hy.1] : 0 < y/2) (by linarith [hy.2, pi_pos])
  have he : (1 - cos y)/2 = sin (y/2)^2 := by
    have h := cos_two_mul' (y/2)
    rw [show 2 * (y/2) = y by ring] at h
    linarith [sin_sq_add_cos_sq (y/2)]
  rw [powerKernel, he, ← rpow_two, ← rpow_mul hs.le,
    show (2:ℝ) * (-1-σ) = -((1 + 2*σ) + 1) by ring, rpow_neg hs.le,
    rpow_add hs, rpow_one, one_div]

theorem ratio_formula (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ratio p x = (sin (theta p x / 2) / (1-x)) ^ (1 + 2*s p) *
      (1 + (2*s p - 1)*x) / (4 * (cos (theta p x / 2) * G p x)) := by
  have ht := theta_mem hp hx
  have h0 : 0 < theta p x / 2 := by linarith [ht.1]
  have hπ : theta p x / 2 < π / 2 := by linarith [ht.2]
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show theta p x / 2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], hπ⟩)
  have hg := G_pos hp hx
  have hx1 := sub_pos.mpr hx.2
  have he := sin_two_mul (theta p x / 2)
  rw [show 2 * (theta p x / 2) = theta p x by ring] at he
  rw [ratio, paramKernel, impactSlope, powerKernel_half_angle _ ht, he, div_rpow hs.le hx1.le]
  field_simp
  ring

/-- Uniform comparison before estimating the final elementary factor. -/
theorem ratio_bounds (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    E p x / (16*p) ≤ ratio p x ∧ ratio p x ≤ p ^ (1 + 2*s p) * E p x / 16 := by
  have hx0 := hx.1
  have hw : 0 < 1+x := by positivity
  have hd := D_ge hp (Ioo_subset_Icc_self hx)
  have hd0 := hw.trans_le hd
  have hn := numerator_pos hp hx
  have hs := s_pos hp
  obtain ⟨hl, hu⟩ := half_sin_bounds hp hx
  obtain ⟨gl, gu⟩ := cos_mul_G_bounds hp hx
  have hsi := lt_of_lt_of_le (by positivity) hl
  have hg := lt_of_lt_of_le (by positivity) gl
  rw [ratio_formula hp hx]
  unfold E
  rw [rpow_sub hw, rpow_one]
  constructor
  · calc
      _ = (1 / (1+x)) ^ (1 + 2*s p) * (1 + (2*s p - 1)*x) /
            (4 * (4*p / (1+x)^2)) := by
        rw [div_rpow zero_le_one hw.le, one_rpow, rpow_add hw, rpow_one]
        field_simp
        ring
      _ ≤ _ := by gcongr ?_ ^ _ * _ / (4 * ?_)
  · calc
      _ ≤ (p / D p x) ^ (1 + 2*s p) * (1 + (2*s p - 1)*x) /
            (4 * (4 / (D p x * (1+x)))) := by gcongr ?_ ^ _ * _ / (4 * ?_)
      _ = p ^ (1 + 2*s p) * ((1 + (2*s p - 1)*x) / (D p x ^ (2*s p) / (1+x))) / 16 := by
        rw [div_rpow (by positivity) hd0.le, rpow_add hd0, rpow_one]
        field_simp
        ring
      _ ≤ _ := by gcongr

theorem ratio_comparison (hp : 1 < p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    cLower p ≤ ratio p x ∧ ratio p x ≤ cUpper p := by
  obtain ⟨hl, hu⟩ := ratio_bounds hp.le hx
  unfold cLower cUpper
  split
  next h =>
    obtain ⟨el, eu⟩ := E_soft hp.le h hx
    refine ⟨le_trans ?_ hl, le_trans hu ?_⟩
    · gcongr
    · rw [mul_assoc (p ^ _) (s p)]
      gcongr
  next h =>
    obtain ⟨el, eu⟩ := E_hard (lt_of_not_ge h) hx
    refine ⟨le_trans ?_ hl, le_trans hu ?_⟩
    · calc
        _ = 2*s p / (16*p) := by unfold s; field_simp; ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ p ^ (1 + 2*s p) * 2 / 16 := by gcongr
        _ = p ^ (1 + 2*s p) / 8 := by ring
        _ ≤ _ := by gcongr <;> linarith

theorem parametric_comparison (hp : 1 < p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    cLower p * powerKernel (s p) (cos (theta p x)) ≤ paramKernel p x ∧
    paramKernel p x ≤ cUpper p * powerKernel (s p) (cos (theta p x)) := by
  have ht := theta_mem hp.le hx
  have hc : cos (theta p x) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) ht.2.le ht.1
  obtain ⟨hl, hu⟩ := ratio_comparison hp hx
  exact ⟨(le_div_iff₀ (powerKernel_pos hc)).mp hl, (div_le_iff₀ (powerKernel_pos hc)).mp hu⟩

/-- The constant-coefficient case gives the exact Rutherford half angles and
angular speed. -/
theorem rutherford (hx : x ∈ Ioo (0:ℝ) 1) :
    sin (theta 1 x / 2) = (1-x) / (1+x) ∧ cos (theta 1 x / 2) = 2 * √x / (1+x) ∧
    G 1 x = 2 / (√x * (1+x)) := by
  have e : d 1 x = 1 := by unfold d; ring
  obtain ⟨sl, su⟩ := half_sin_bounds le_rfl hx
  obtain ⟨cl, cu⟩ := half_cos_bounds le_rfl hx
  obtain ⟨gl, gu⟩ := slopeIntegral_bounds le_rfl hx
  rw [D, e] at su
  rw [D, e, sqrt_one, mul_one] at cl
  rw [e, sqrt_one, div_one] at gl
  rw [one_mul] at gu
  refine ⟨?_, le_antisymm cu cl, ?_⟩
  · rw [(div_eq_iff (sub_pos.mpr hx.2).ne').mp (le_antisymm su sl), div_mul_eq_mul_div, one_mul]
  · rw [G, le_antisymm gu gl, div_div, mul_comm (1+x)]

theorem ratio_one (hx : x ∈ Ioo (0:ℝ) 1) : ratio 1 x = 1 / 16 := by
  have h := ratio_bounds le_rfl hx
  have he : E 1 x = 1 := by
    have hx0 := hx.1
    norm_num [E, s]
    positivity
  rw [he, one_rpow, mul_one, one_mul] at h
  exact le_antisymm h.2 h.1

/-- The four-factor ratio relative to Rutherford scattering. -/
theorem normalized_ratio (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    16 * ratio p x =
      (sin (theta p x / 2) / sin (theta 1 x / 2)) ^ (1 + 2*s p) *
      (cos (theta 1 x / 2) / cos (theta p x / 2)) * (G 1 x / G p x) * E p x := by
  obtain ⟨hs, hc, hg⟩ := rutherford hx
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hw : 0 < 1+x := by positivity
  have ht := theta_mem hp hx
  have hsi := sin_pos_of_pos_of_lt_pi (by linarith [ht.1] : 0 < theta p x / 2)
    (by linarith [ht.2, pi_pos])
  have hcos := cos_pos_of_mem_Ioo (show theta p x / 2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩)
  have hG := G_pos hp hx
  have he : sin (theta p x / 2) / ((1-x)/(1+x)) = sin (theta p x / 2) / (1-x) * (1+x) := by
    field_simp
  rw [ratio_formula hp hx, hs, hc, hg, he, mul_rpow (by positivity) hw.le, E,
    rpow_add hw 1, rpow_sub hw, rpow_one]
  field_simp
  ring

end Fisher.Scatter
