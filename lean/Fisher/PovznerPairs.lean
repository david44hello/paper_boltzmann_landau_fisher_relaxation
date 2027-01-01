-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerAngular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner


/-- Fraction of a pure high energy moment lost at the midpoint. -/
def α (k : ℝ) := 1 - 2 * (1/2:ℝ)^k

lemma α_pos {k : ℝ} (hk : 1 < k) : 0 < α k := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (show (0:ℝ) < 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num) hk
  rw [Real.rpow_one] at h
  unfold α
  linarith

/-- The smaller energy is at most this fraction of the larger one on
the asymmetric region. -/
def ratio (k : ℝ) :=
  min (1/16) (min (α k / (2*k)) ((α k / (8*k^2*2^k)) ^ (min 1 (k-1))⁻¹))

lemma ratio_pos {k : ℝ} (hk : 1 < k) : 0 < ratio k := by
  have := α_pos hk
  have hk' : 0 < k := by linarith
  unfold ratio
  positivity

lemma ratio_le (k : ℝ) : ratio k ≤ 1/16 := min_le_left _ _

lemma ratio_pow {k : ℝ} (hk : 1 < k) :
    8*k^2*2^k * (ratio k) ^ (min 1 (k-1)) ≤ α k := by
  have hα := α_pos hk
  have hp : 0 < min 1 (k-1) := lt_min one_pos (by linarith)
  have h : ratio k ≤ (α k / (8*k^2*2^k)) ^ (min 1 (k-1))⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hh := Real.rpow_le_rpow (ratio_pos hk).le h hp.le
  rw [Real.rpow_inv_rpow (by positivity) hp.ne'] at hh
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hh

lemma gap_high {k x y : ℝ} (hk : 1 < k) (hx : 0 < x) (hy : 0 < y)
    (hr : y ≤ ratio k * x) : α k / 2 * x^k ≤ gap k x y := by
  have hk' : 0 < k := by linarith
  have hyx : y ≤ x := by nlinarith [ratio_le k]
  have h₁ : ratio k ≤ α k / (2*k) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2*k)).mp h₁
  have hh := tangent (show 0 < x/2 by positivity) (show 0 < (x+y)/2 by positivity) hk.le
  have hm := Real.rpow_le_rpow (show 0 ≤ (x+y)/2 by positivity)
    (show (x+y)/2 ≤ x by linarith) (show 0 ≤ k-1 by linarith)
  have h₃ : k * ((x+y)/2)^(k-1) * y ≤ α k / 2 * x^k := by
    calc
      _ ≤ k * x^(k-1) * (ratio k * x) := by gcongr
      _ = (ratio k * (2*k)) / 2 * x^k := by
        rw [Real.rpow_sub_one hx.ne']
        field_simp
      _ ≤ _ := by gcongr
  rw [show x/2 = 1/2*x by ring, Real.mul_rpow (by norm_num) hx.le] at hh
  unfold gap
  have he : α k = 1 - 2*(1/2:ℝ)^k := rfl
  rw [he] at h₃ ⊢
  linarith [Real.rpow_pos_of_pos hy k]

lemma error_high {k x y : ℝ} (hk : 1 < k) (hx : 0 < x) (hy : 0 < y)
    (hr : y ≤ ratio k * x) :
    curvature k x y * (x*y) ≤ 2^k * ratio k ^ (min 1 (k-1)) * x^k := by
  have hρ := ratio_pos hk
  have hyx : y ≤ x := by nlinarith [ratio_le k]
  unfold curvature
  split
  next h =>
    rw [min_eq_left (show 1 ≤ k-1 by linarith), Real.rpow_one]
    calc
      _ ≤ (2*x)^(k-2) * (x*(ratio k*x)) := by
        gcongr; linarith
      _ = (2:ℝ)^(k-2) * ratio k * x^k := by
        rw [Real.mul_rpow (by norm_num) hx.le, Real.rpow_sub hx, Real.rpow_two]
        field_simp
      _ ≤ _ := by gcongr <;> linarith
  next h =>
    rw [min_eq_right hyx, min_eq_right (show k-1 ≤ 1 by linarith)]
    calc
      _ = x*y^(k-1) := by
        rw [Real.rpow_sub hy, Real.rpow_two, Real.rpow_sub_one hy.ne']
        field_simp
      _ ≤ x*(ratio k * x)^(k-1) := by gcongr
      _ = 1 * ratio k ^ (k-1) * x^k := by
        rw [Real.mul_rpow hρ.le hx.le, Real.rpow_sub_one hx.ne']
        field_simp
      _ ≤ _ := by
        have h₂ := Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) (show 0 ≤ k by linarith)
        gcongr

theorem asymmetric {k : ℝ} (hk : 1 < k) (v w : V) (hr : s w ≤ ratio k * s v) :
    envelope k v w ≤ -(α k / 8) * s v ^ k := by
  have h₁ := mul_le_mul_of_nonneg_left (areaSq_le v w)
    (curvature_pos (s_pos v) (s_pos w) k).le
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (error_high hk (s_pos v) (s_pos w) hr)) (sq_nonneg k)
  have h₃ := mul_le_mul_of_nonneg_right (ratio_pow hk) (Real.rpow_pos_of_pos (s_pos v) k).le
  unfold envelope
  linarith [gap_high hk (s_pos v) (s_pos w) hr]

lemma envelope_comm (k : ℝ) (v w : V) : envelope k v w = envelope k w v := by
  unfold envelope gap curvature areaSq
  rw [add_comm (s v), add_comm (s v ^ k), min_comm, real_inner_comm v w, mul_comm (‖v‖^2)]


def expansion (k : ℝ) := 1 + (ratio k)⁻¹

lemma expansion_pos {k : ℝ} (hk : 1 < k) : 0 < expansion k := by
  have := ratio_pos hk
  unfold expansion
  positivity

def comparableCoeff (k : ℝ) :=
  k^2 * (expansion k ^ (k-2) + ratio k ^ (k-2))

lemma comparableCoeff_pos {k : ℝ} (hk : 1 < k) : 0 < comparableCoeff k := by
  have := expansion_pos hk
  have := ratio_pos hk
  unfold comparableCoeff
  positivity

lemma comparable_sum {k x y : ℝ} (hk : 1 < k) (hr : ratio k * y ≤ x) :
    x+y ≤ expansion k * x := by
  have h : y ≤ (ratio k)⁻¹ * x := (le_inv_mul_iff₀ (ratio_pos hk)).mpr hr
  unfold expansion
  linarith

theorem comparable {k : ℝ} (hk : 1 < k) (v w : V)
    (hl : ratio k * s v ≤ s w) (hr : ratio k * s w ≤ s v) :
    envelope k v w ≤ comparableCoeff k * s v ^ (k-2) * s w * ‖v-w‖^2 := by
  have he := expansion_pos hk
  have hρ := ratio_pos hk
  have hv := s_pos v
  have hw := s_pos w
  have hb : curvature k (s v) (s w) ≤
      (expansion k ^ (k-2) + ratio k ^ (k-2)) * s v ^ (k-2) := by
    rw [add_mul, ← Real.mul_rpow he.le hv.le, ← Real.mul_rpow hρ.le hv.le]
    unfold curvature
    split
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow (by positivity) (comparable_sum hk hr) (by linarith)) (by positivity)
    · have hm : ratio k * s v ≤ min (s v) (s w) := le_min (by nlinarith [ratio_le k]) hl
      exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_nonpos (by positivity) hm (by linarith))
  calc
    _ ≤ k^2 * curvature k (s v) (s w) * (s w * ‖v-w‖^2) :=
      (sub_le_self _ (div_nonneg (gap_nonneg hk hv hw) (by norm_num : (0:ℝ) ≤ 2))).trans
        (mul_le_mul_of_nonneg_left (areaSq_le_dist _ _)
          (mul_nonneg (sq_nonneg k) (curvature_pos hv hw k).le))
    _ ≤ k^2 * ((expansion k ^ (k-2) + ratio k ^ (k-2)) * s v ^ (k-2)) *
        (s w * ‖v-w‖^2) := by gcongr
    _ = _ := by unfold comparableCoeff; ring

lemma dist_sq_upper (v w : V) : ‖v-w‖^2 ≤ 2*(s v + s w) := by
  have h := sq_nonneg ‖v+w‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real, s, s]
  linarith

lemma cold_dist (v w : V) (h : s w ≤ (1/16) * s v) :
    s v / 4 ≤ ‖v-w‖^2 ∧ ‖v-w‖^2 ≤ 4*s v ∧ 1 ≤ ‖v-w‖ := by
  have hv := one_le_s v
  have hw := one_le_s w
  have ha := dist_sq_upper (v-w) (-w)
  rw [sub_neg_eq_add, sub_add_cancel, s, s, norm_neg] at ha
  have h' : s v ≤ 5*s w + 2*‖v-w‖^2 := by unfold s; linarith [sq_nonneg ‖w‖]
  have hu := dist_sq_upper v w
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [norm_nonneg (v-w)]

end Fisher.Povzner
