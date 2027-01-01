-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

/-- Squared Japanese bracket. -/
def s (v : V) : ℝ := 1 + ‖v‖ ^ 2

theorem one_le_s (v : V) : 1 ≤ s v := by unfold s; nlinarith

theorem s_pos (v : V) : 0 < s v := zero_lt_one.trans_le (one_le_s v)

theorem bracket_pow (v : V) (p : ℝ) : bracket v ^ (2*p) = s v ^ p := by
  unfold bracket
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  rfl

/-- Squared area of the parallelogram spanned by the two velocities. -/
def areaSq (v w : V) : ℝ := ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫ ^ 2

theorem areaSq_comm (v w : V) : areaSq v w = areaSq w v := by
  unfold areaSq
  rw [real_inner_comm, mul_comm]

theorem areaSq_le (v w : V) : areaSq v w ≤ s v * s w := by
  unfold areaSq s
  nlinarith [sq_nonneg ⟪v,w⟫, sq_nonneg ‖v‖, sq_nonneg ‖w‖]

theorem areaSq_le_dist (v w : V) : areaSq v w ≤ ‖v-w‖^2 * s w := by
  unfold areaSq s
  have h := mul_nonneg (sq_nonneg ‖v-w‖) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [norm_sub_sq_real] at h ⊢
  nlinarith only [h, sq_nonneg (⟪v,w⟫ - ‖w‖^2)]

theorem s_le_dist (v w : V) : s v ≤ 2 * ‖v-w‖^2 + 2 * s w := by
  have h : ‖v‖ ≤ ‖v-w‖ + ‖w‖ := norm_le_norm_sub_add v w
  unfold s
  nlinarith [sq_le_sq₀ (norm_nonneg v) (by positivity : 0 ≤ ‖v-w‖ + ‖w‖) |>.mpr h,
    sq_nonneg (‖v-w‖ - ‖w‖)]

theorem dist_le_s {v w : V} (hw : s w ≤ s v) : ‖v-w‖^2 ≤ 4 * s v := by
  have h := sq_le_sq₀ (norm_nonneg (v-w)) (by positivity : 0 ≤ ‖v‖ + ‖w‖) |>.mpr
    (norm_sub_le v w)
  unfold s at *
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

/-- The bracket in the symmetrized weak Landau formula. -/
def drift (k x y A : ℝ) : ℝ :=
  -2 * (x^(k-1) - y^(k-1)) * (x-y) + (2*k-2) * (x^(k-2) + y^(k-2)) * A

theorem drift_comm (k x y A : ℝ) : drift k x y A = drift k y x A := by
  unfold drift
  ring

/-- Full symmetrized moment production before multiplying by the two densities. -/
def production (k γ : ℝ) (v w : V) : ℝ :=
  k * ‖v-w‖^γ * drift k (s v) (s w) (areaSq v w)

theorem production_comm (k γ : ℝ) (v w : V) :
    production k γ v w = production k γ w v := by
  unfold production
  rw [norm_sub_rev, areaSq_comm, drift_comm]

theorem pow_step {x : ℝ} (hx : 0 < x) (b : ℝ) : x^(b-1) * x = x^b := by
  rw [← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- An explicit threshold for separation in squared energy. -/
def separation (k : ℝ) : ℝ := max 8 (max (4*k) ((4*k)^(1/(k-1))))

theorem separation_ge (k : ℝ) : 8 ≤ separation k := le_max_left _ _

theorem separated_drift {k x y A : ℝ} (hk : 1 < k) (hy : 0 < y)
    (hxy : separation k * y ≤ x) (hA : A ≤ x*y) :
    drift k x y A ≤ -(x^k) := by
  have hk' : 0 < k-1 := by linarith
  have h4 : 0 < 4*k := by linarith
  have h₁ : 4*k*y ≤ x := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right 8 _)) hy.le).trans hxy
  have hx := (mul_pos h4 hy).trans_le h₁
  have h₂ : 4*k * y^(k-1) ≤ x^(k-1) := by
    have ht : (4*k)^(1/(k-1)) * y ≤ x := (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right 8 _)) hy.le).trans hxy
    have hh := Real.rpow_le_rpow (by positivity) ht hk'.le
    rwa [Real.mul_rpow (by positivity) hy.le, ← Real.rpow_mul h4.le,
      div_mul_cancel₀ _ hk'.ne', Real.rpow_one] at hh
  have ha := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ (2*k-2) * (x^(k-2) + y^(k-2)) from
      mul_nonneg (by linarith) (by positivity))
  have hb := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx.le (k-1))
  have hc := mul_le_mul_of_nonneg_right h₂ hx.le
  have hstep (t : ℝ) (ht : 0 < t) : t^(k-2) * t = t^(k-1) := by
    rw [show k-2 = k-1-1 by ring, pow_step ht]
  calc
    drift k x y A ≤ drift k x y (x*y) := add_le_add le_rfl ha
    _ = -2 * (x^k + y^k) + 2*k * (x^(k-1)*y + y^(k-1)*x) := by
      unfold drift
      rw [← pow_step hx k, ← pow_step hy k]
      linear_combination (2*k-2)*y * hstep x hx + (2*k-2)*x * hstep y hy
    _ ≤ -(x^k) := by
      linarith only [hb, hc, pow_step hx k, Real.rpow_nonneg hy.le k]

/-- The dissipative order and the lower order, in powers of the squared bracket. -/
def high (k γ : ℝ) := k + γ/2
def low (k γ : ℝ) := k - 2 + max (γ/2 + 1) 0

def loss (k γ : ℝ) := k * min ((1/4 : ℝ)^(γ/2)) ((4 : ℝ)^(γ/2)) / 2

def gain (k γ : ℝ) :=
  (4*k^2 * (4:ℝ)^(max (γ/2+1) 0) + 2*loss k γ) * separation k

theorem loss_pos {k : ℝ} (hk : 1 < k) (γ : ℝ) : 0 < loss k γ := by
  have : 0 < k := by linarith
  unfold loss
  positivity

theorem gain_pos {k : ℝ} (hk : 1 < k) (γ : ℝ) : 0 < gain k γ := by
  have := loss_pos hk γ
  have : 0 < separation k := by linarith [separation_ge k]
  unfold gain
  positivity

theorem norm_pow_half (u : V) (γ : ℝ) : ‖u‖^γ = (‖u‖^2)^(γ/2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u), show 2 * (γ/2) = γ by ring]

theorem lower_kernel {x z : ℝ} (hx : 0 < x) (h₁ : x ≤ 4*z) (h₂ : z ≤ 4*x)
    (a : ℝ) : min ((1/4 : ℝ)^a) ((4 : ℝ)^a) * x^a ≤ z^a := by
  rcases le_total 0 a with ha|ha
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx.le a)).trans ?_
    rw [← Real.mul_rpow (by norm_num) hx.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ha
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.le a)).trans ?_
    rw [← Real.mul_rpow (by norm_num) hx.le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h₂ ha

theorem separated_production {v w : V} {k : ℝ} (hk : 1 < k) (γ : ℝ)
    (hsep : separation k * s w ≤ s v) :
    production k γ v w ≤ -(2 * loss k γ * s v ^ high k γ) := by
  have hy := s_pos w
  have hx := s_pos v
  have h₁ := (mul_le_mul_of_nonneg_right (separation_ge k) hy.le).trans hsep
  have h₂ : s v ≤ 4 * ‖v-w‖^2 := by linarith [s_le_dist v w]
  have h₃ := lower_kernel hx h₂ (dist_le_s (by linarith : s w ≤ s v)) (γ/2)
  have hk₀ : 0 < k := by linarith
  unfold production
  rw [norm_pow_half]
  calc
    _ ≤ k * (‖v-w‖^2)^(γ/2) * -(s v ^ k) := mul_le_mul_of_nonneg_left
      (separated_drift hk hy hsep (areaSq_le v w)) (by positivity)
    _ ≤ _ := by
      unfold loss high
      rw [Real.rpow_add hx]
      linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ k * s v^k by positivity)]

theorem drift_upper {k x y A z : ℝ} (hk : 1 < k) (hy : 0 < y)
    (hxy : y ≤ x) (hz : 0 ≤ z) (hA : A ≤ z*y) :
    drift k x y A ≤ 4*k * x^(k-1) * z := by
  have hx := hy.trans_le hxy
  have hk₁ : 0 ≤ k-1 := by linarith
  have hmono := Real.rpow_le_rpow hy.le hxy hk₁
  have hn := mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hxy)
  have hstep (t : ℝ) (ht : 0 < t) : t^(k-2) * t = t^(k-1) := by
    rw [show k-2 = k-1-1 by ring, pow_step ht]
  have ha : (x^(k-2) + y^(k-2)) * y ≤ 2 * x^(k-1) := by
    linarith only [mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hx.le (k-2)),
      hstep x hx, hstep y hy, hmono]
  have hb := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ (2*k-2) * (x^(k-2) + y^(k-2)) from
      mul_nonneg (by linarith) (by positivity))
  have hc := mul_le_mul_of_nonneg_left ha (show 0 ≤ (2*k-2)*z from
    mul_nonneg (by linarith) hz)
  unfold drift
  linarith only [hn, hb, hc, mul_nonneg (Real.rpow_nonneg hx.le (k-1)) hz]

/-- The symmetrized formula is used off the unit neighbourhood of the diagonal
for very soft potentials and everywhere for the other potentials. -/
def outer (k γ : ℝ) (v w : V) : ℝ :=
  if γ < -2 ∧ ‖v-w‖ < 1 then 0 else production k γ v w

theorem outer_comm (k γ : ℝ) (v w : V) : outer k γ v w = outer k γ w v := by
  unfold outer
  rw [norm_sub_rev, production_comm]

theorem kernel_upper {z x γ : ℝ} (hz : 0 ≤ z) (hx : 0 < x) (hzx : z ≤ 4*x)
    (hout : γ < -2 → 1 ≤ z) :
    z^(γ/2) * z ≤ (4:ℝ)^(max (γ/2+1) 0) * x^(max (γ/2+1) 0) := by
  rw [← Real.mul_rpow (by norm_num) hx.le]
  rcases eq_or_lt_of_le hz with he|hz'
  · rw [← he, mul_zero]
    positivity
  rw [← Real.rpow_add_one hz'.ne']
  by_cases ha : 0 ≤ γ/2+1
  · rw [max_eq_left ha]
    exact Real.rpow_le_rpow hz hzx ha
  · rw [max_eq_right (le_of_not_ge ha), Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hout (by linarith)) (by linarith)

theorem outer_upper {v w : V} {k : ℝ} (hk : 1 < k) (γ : ℝ) (hxy : s w ≤ s v) :
    outer k γ v w ≤ 4*k^2 * (4:ℝ)^(max (γ/2+1) 0) * s v^(low k γ + 1) := by
  have hx := s_pos v
  have hk₀ : 0 < k := by linarith
  unfold outer
  split
  · positivity
  next hout =>
    have hz := sq_nonneg ‖v-w‖
    have h₁ := drift_upper hk (s_pos w) hxy hz (areaSq_le_dist v w)
    have h₂ := kernel_upper (γ := γ) hz hx (dist_le_s hxy) (fun h => by
      have hdist : 1 ≤ ‖v-w‖ := le_of_not_gt (fun h' => hout ⟨h,h'⟩)
      nlinarith)
    unfold production
    rw [norm_pow_half, show low k γ + 1 = (k-1) + max (γ/2+1) 0 by unfold low; ring,
      Real.rpow_add hx]
    have h₃ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ k * (‖v-w‖^2)^(γ/2) by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ 4*k^2 * s v^(k-1) by positivity)
    linarith only [h₃, h₄]

theorem high_pos {k γ : ℝ} (hk : 1 < k) (hγ : -3 ≤ γ)
    (hsoft : γ < -2 → 2 ≤ k) : 0 < high k γ := by
  unfold high
  by_cases h : γ < -2
  · linarith [hsoft h]
  · linarith

theorem low_gap {γ : ℝ} (k : ℝ) (hγ : -3 ≤ γ) :
    low k γ + 1/2 ≤ high k γ := by
  unfold low high
  rcases le_total (γ/2+1) 0 with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem ordered_outer_bound {v w : V} {k γ : ℝ} (hk : 1 < k)
    (hp : 0 < high k γ) (hxy : s w ≤ s v) :
    outer k γ v w ≤ gain k γ * (s v ^ low k γ * s w) -
      loss k γ * (s v ^ high k γ + s w ^ high k γ) := by
  have hL := loss_pos hk γ
  have hG := gain_pos hk γ
  have hx := s_pos v
  have hy := s_pos w
  have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hxy hp.le) hL.le
  by_cases hsep : separation k * s w ≤ s v
  · have h₁ := (mul_le_mul_of_nonneg_right (separation_ge k) hy.le).trans hsep
    have hdist : ¬ (γ < -2 ∧ ‖v-w‖ < 1) := by
      rintro ⟨_,h⟩
      nlinarith [s_le_dist v w, one_le_s w, norm_nonneg (v-w)]
    rw [outer, ite_eq_right hdist]
    have hgain : 0 ≤ gain k γ * (s v ^ low k γ * s w) := by positivity
    linarith only [separated_production hk γ hsep, hmono, hgain]
  · have hpq : high k γ ≤ low k γ + 1 := by
      unfold high low
      linarith [le_max_left (γ/2+1) 0]
    have hpow := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_s v) hpq) hL.le
    have hscale := mul_le_mul_of_nonneg_left (le_of_not_ge hsep)
      (show 0 ≤ (4*k^2 * (4:ℝ)^(max (γ/2+1) 0) + 2*loss k γ) * s v ^ low k γ
        by positivity)
    have hu := outer_upper hk γ hxy
    rw [Real.rpow_add_one hx.ne'] at hu hpow
    unfold gain
    linarith only [hu, hscale, hmono, hpow]

/-- Symmetric coercive estimate. The two positive products each use exactly
one power of the smaller weight for integration against the energy. -/
theorem outer_bound {k γ : ℝ} (hk : 1 < k) (hp : 0 < high k γ) (v w : V) :
    outer k γ v w ≤ gain k γ * (s v ^ low k γ * s w + s w ^ low k γ * s v) -
      loss k γ * (s v ^ high k γ + s w ^ high k γ) := by
  have hG := gain_pos hk γ
  have hx := s_pos v
  have hy := s_pos w
  rcases le_total (s w) (s v) with h | h
  · exact (ordered_outer_bound hk hp h).trans
      (sub_le_sub (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hG.le) le_rfl)
  · rw [outer_comm, add_comm (s v ^ high k γ)]
    exact (ordered_outer_bound hk hp h).trans
      (sub_le_sub (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hG.le) le_rfl)

end Fisher.LandauMoment
