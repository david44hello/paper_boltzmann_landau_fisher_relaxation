-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- Lipschitz estimate on each fixed energy shell. The two endpoint
imbalances control the slope of the symmetric power sum. -/
lemma shell_upper {k a b x y S L : ℝ} (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hs : a+b = S) (ht : x+y = S) (hl : |x-y| ≤ L) :
    x^k+y^k-(a^k+b^k) ≤ k^2 * S^(k-2) * L * |x-a| := by
  have hk' : 1 < k := by linarith
  have hp : 0 < k - 1 := by linarith
  have h := slope_bound hy hx hp (A := S^(k-2)) (by
    rw [show k-1-1 = k-2 by ring]
    exact Real.rpow_le_rpow (by positivity) (max_le (by linarith) (by linarith)) (by linarith))
  rw [sub_add_cancel] at h
  have hS : 0 < S := by linarith
  have hh := h.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have h₁ := le_abs_self ((x^(k-1) - y^(k-1)) * (x-a))
  rw [abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) (show 0 ≤ k by linarith)
  have h₃ := tangent hb hy hk'.le
  rw [show y-b = -(x-a) by linarith] at h₃
  linarith [tangent ha hx hk'.le]

lemma imbalance_in (v w : V) :
    s v - s w = ‖v-w‖ * ⟪v+w,normal (v-w)⟫ := by
  by_cases hz : ‖v-w‖ = 0
  · rw [sub_eq_zero.mp (norm_eq_zero.mp hz)]
    simp
  rw [normal, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hz, one_mul,
    inner_sub_right, inner_add_left, inner_add_left, real_inner_comm v w,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, s, s]
  ring

lemma imbalance_out (v w : V) (ω : Sphere) :
    s (post v w ω) - s (post v w (-ω)) = ‖v-w‖ * ⟪v+w,(ω:V)⟫ := by
  have hn : ((-ω : Sphere) : V) = -(ω : V) := rfl
  simp only [s, post, hn, smul_neg, ← sub_eq_add_neg]
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  ring

lemma shell_change {k : ℝ} (hk : 2 ≤ k) (v w : V) (ω : Sphere) (hz : ‖v-w‖ ≠ 0) :
    |changePower k v w ω| ≤ k^2 * (s v + s w)^(k-2) * (‖v-w‖ * ‖v+w‖) *
      |s (post v w ω) - s v| := by
  have hl : |s v - s w| ≤ ‖v-w‖ * ‖v+w‖ := by
    rw [imbalance_in, abs_mul, abs_norm]
    have h := abs_real_inner_le_norm (v+w) (normal (v-w))
    rw [norm_normal hz, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have ht : |s (post v w ω) - s (post v w (-ω))| ≤ ‖v-w‖ * ‖v+w‖ := by
    rw [imbalance_out, abs_mul, abs_norm]
    have h := abs_real_inner_le_norm (v+w) (ω:V)
    rw [sphere_unit, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have h₁ := shell_upper hk (s_pos v) (s_pos w) (s_pos _) (s_pos _) rfl (post_sum v w ω) ht
  have h₂ := shell_upper hk (s_pos _) (s_pos _) (s_pos v) (s_pos w) (post_sum v w ω) rfl hl
  rw [abs_sub_comm] at h₂
  unfold changePower
  exact abs_sub_le_iff.mpr ⟨h₁,h₂⟩

lemma energy_shift (v w : V) (ω : Sphere) :
    2*(s (post v w ω) - s v) = ‖v-w‖ * ⟪v+w, (ω:V) - normal (v-w)⟫ := by
  rw [inner_sub_right]
  linarith [post_sum v w ω, imbalance_in v w, imbalance_out v w ω]

lemma angle_sq (v w : V) (ω : Sphere) (hz : ‖v-w‖ ≠ 0) :
    angle v w ω ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm (normal (v-w)) (ω:V)
  rw [norm_normal hz, sphere_unit, one_mul] at h
  simpa [angle] using sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)

lemma shift_sq (v w : V) (ω : Sphere) (hz : ‖v-w‖ ≠ 0) (hc : 0 ≤ angle v w ω) :
    4 * |s (post v w ω) - s v|^2 ≤ ‖v-w‖^2 * (‖v+w‖^2 * (2*(1-angle v w ω ^ 2))) := by
  have ha := angle_sq v w ω hz
  have hh : ‖(ω:V) - normal (v-w)‖^2 ≤ 2 * (1-angle v w ω ^ 2) := by
    rw [norm_sub_sq_real, norm_normal hz, sphere_unit, real_inner_comm]
    change _ ≤ 2*(1 - ⟪normal (v-w),(ω:V)⟫^2)
    unfold angle at hc ha
    nlinarith
  have h := abs_real_inner_le_norm (v+w) ((ω:V) - normal (v-w))
  have hs := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  rw [mul_pow] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [sq_abs, show (4:ℝ) = 2^2 by norm_num, ← mul_pow, energy_shift, mul_pow]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma change_sq_pos {k : ℝ} (hk : 2 ≤ k) (v w : V) (ω : Sphere)
    (hz : ‖v-w‖ ≠ 0) (hc : 0 ≤ angle v w ω) :
    changePower k v w ω ^ 2 ≤
      2*k^4 * ‖v-w‖^4 * ((s v + s w)^(k-2) * (s v + s w))^2 * (1-angle v w ω ^ 2) := by
  have hh : ‖v+w‖^2 ≤ 2*(s v + s w) := by
    have h := sq_nonneg ‖v-w‖
    rw [norm_sub_sq_real] at h
    rw [norm_add_sq_real, s, s]
    linarith
  have ha := sub_nonneg.mpr (angle_sq v w ω hz)
  have h₁ := sq_le_sq' (neg_le_of_abs_le (shell_change hk v w ω hz))
    (le_of_abs_le (shell_change hk v w ω hz))
  have h₂ := shift_sq v w ω hz hc
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (sq_nonneg (k^2 * (s v+s w)^(k-2) * (‖v-w‖ * ‖v+w‖)))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hh 2)
    (show 0 ≤ k^4 * ‖v-w‖^4 * ((s v + s w)^(k-2))^2 * (1-angle v w ω ^ 2)
      by positivity)
  linarith only [h₁,h₃,h₄]

theorem change_sq {k : ℝ} (hk : 2 ≤ k) (v w : V) (ω : Sphere) (hz : ‖v-w‖ ≠ 0) :
    changePower k v w ω ^ 2 ≤
      2*k^4 * ‖v-w‖^4 * ((s v + s w)^(k-2) * (s v + s w))^2 * (1-angle v w ω ^ 2) := by
  rcases le_total 0 (angle v w ω) with hc | hc
  · exact change_sq_pos hk v w ω hz hc
  have he : angle v w (-ω) = -angle v w ω := by
    unfold angle
    exact inner_neg_right _ _
  have h := change_sq_pos hk v w (-ω) hz (by rw [he]; linarith)
  rw [he, neg_sq, changePower, neg_neg, add_comm (s (post v w (-ω))^k)] at h
  exact h

lemma near_energy (v w : V) (hr : ‖v-w‖ ≤ 1) : s v + s w ≤ 8 * s w := by
  have h := dist_sq_upper (v-w) (-w)
  rw [sub_neg_eq_add, sub_add_cancel, s, s, norm_neg] at h
  unfold s
  nlinarith [norm_nonneg (v-w), sq_nonneg ‖w‖]

def nearCoeff (k : ℝ) := 2 * k^4 * (8:ℝ)^k * (8:ℝ)^(k-2)

lemma nearCoeff_pos {k : ℝ} (hk : 2 ≤ k) : 0 < nearCoeff k := by
  unfold nearCoeff
  positivity

/-- The angular square costs four powers of the relative speed. Evenness
allows the use of the shorter Euclidean chord in place of an arc. -/
theorem near_square {k γ : ℝ} (hk : 2 ≤ k) (hg : -4 < γ)
    (v w : V) (ω : Sphere) (hr : ‖v-w‖ < cutoff k γ) (hz : ‖v-w‖ ≠ 0) :
    ‖v-w‖^γ * changePower k v w ω ^ 2 ≤
      nearCoeff k * s v ^ k * s w ^ (k-2) * (1-angle v w ω ^ 2) := by
  have hv := s_pos v
  have hw := s_pos w
  have hs := add_pos hv hw
  have ha := sub_nonneg.mpr (angle_sq v w ω hz)
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hr' := hr.le.trans (cutoff_le (by linarith : 1 < k))
  have h₁ : ‖v-w‖^γ * ‖v-w‖^4 ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    exact Real.rpow_le_one hp.le hr' (by norm_num; linarith)
  have h₂ : ((s v + s w)^(k-2) * (s v + s w))^2 ≤
      ((8:ℝ)^k * s v ^ k) * ((8:ℝ)^(k-2) * s w ^ (k-2)) := by
    have h₃ := near_energy w v (by rwa [norm_sub_rev])
    rw [add_comm] at h₃
    rw [← Real.mul_rpow (by norm_num) hv.le, ← Real.mul_rpow (by norm_num) hw.le]
    have he : ((s v+s w)^(k-2) * (s v+s w))^2 =
        (s v+s w)^k * (s v+s w)^(k-2) := by
      rw [Real.rpow_sub hs, Real.rpow_two]
      field_simp
    rw [he]
    exact mul_le_mul (Real.rpow_le_rpow hs.le h₃ (by linarith))
      (Real.rpow_le_rpow hs.le (near_energy v w hr') (by linarith)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (change_sq hk v w ω hz) (Real.rpow_nonneg hp.le γ)).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (sq_nonneg _) zero_le_one)
    (show 0 ≤ 2*k^4*(1-angle v w ω ^ 2) by positivity)
  unfold nearCoeff
  linarith only [h₃]

end Fisher.Povzner
