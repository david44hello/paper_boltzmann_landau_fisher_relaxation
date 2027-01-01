-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftDecay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- Joint polynomial decay in center and relative coordinates. -/
def envelope (x : V × ℝ) : ℝ := ((1 + ‖x.1‖ ^ 2 + x.2 ^ 2) ^ 6)⁻¹

theorem envelope_pos (x : V × ℝ) : 0 < envelope x := by unfold envelope; positivity

theorem two_body_decay (x : V × ℝ) (z : V) (hz : x.2 ≤ 1 ∨ 1 / 2 ≤ ‖z‖ ^ 2)
    (hr : 0 ≤ x.2) :
    background (x.1 + (x.2 / 2) • z) * background (x.1 - (x.2 / 2) • z) ≤
      4 ^ 6 * envelope x := by
  let v := x.1 + (x.2 / 2) • z
  let w := x.1 - (x.2 / 2) • z
  have he : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 2 * ‖x.1‖ ^ 2 + x.2 ^ 2 / 2 * ‖z‖ ^ 2 := by
    dsimp [v, w]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hr' : x.2 ^ 2 ≤ 1 + 2 * x.2 ^ 2 * ‖z‖ ^ 2 := by
    rcases hz with hz | hz
    · nlinarith [mul_nonneg (sq_nonneg x.2) (sq_nonneg ‖z‖)]
    · nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg x.2)]
  have h : 1 + ‖x.1‖ ^ 2 + x.2 ^ 2 ≤ 4 * ((1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    nlinarith only [he, hr', sq_nonneg ‖x.1‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
  have h' := pow_le_pow_left₀ (by positivity) h 6
  rw [mul_pow, mul_pow] at h'
  change background v * background w ≤ _
  unfold background envelope
  field_simp
  linarith only [h']

theorem SpatialBounds.iterated {g : Density} {C : ℝ} (h : SpatialBounds g C)
    (k : ℕ) (hk : k ≤ 2) (v : V) :
    ‖iteratedFDeriv ℝ k g v‖ ≤ C * background v := by
  interval_cases k
  · simpa only [norm_iteratedFDeriv_zero] using h.value v
  · simpa only [norm_iteratedFDeriv_one] using h.first v
  · rw [show (2 : ℕ) = 1 + 1 by decide, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h.second v

private theorem affine_bound {g : Density} {C : ℝ} (h : SpatialBounds g C)
    (hg : ContDiff ℝ ∞ g) (m : V) (r : ℝ) (k : ℕ) (hk : k ≤ 2) (z : V) :
    ‖iteratedFDeriv ℝ k (fun y : V => g (m + r • y)) z‖ ≤
      |r| ^ k * (C * background (m + r • z)) := by
  have h₁ : ContDiff ℝ k (fun w : V => g (m + w)) :=
    (hg.of_le (by simp)).comp (f := fun w => m + w) (by fun_prop)
  rw [iteratedFDeriv_comp_const_smul r h₁, norm_smul, Real.norm_eq_abs, abs_pow,
    iteratedFDeriv_comp_add_left]
  exact mul_le_mul_of_nonneg_left (h.iterated k hk _) (by positivity)

/-- Along any chord joining unit vectors with nonnegative dot product
the energy controls both velocities. For radii at most one the estimate
also holds on chords from the origin. -/
theorem fiber_bound {g : Density} {C : ℝ} (h : SpatialBounds g C)
    (hg : ContDiff ℝ ∞ g) (x : V × ℝ) (hr : 0 < x.2) (z : V)
    (hz : x.2 ≤ 1 ∨ 1 / 2 ≤ ‖z‖ ^ 2) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fiber g x) z‖ ≤ x.2 ^ k * (4 ^ 6 * C ^ 2 * envelope x) := by
  let u := fun y : V => g (x.1 + (x.2 / 2) • y)
  let v := fun y : V => g (x.1 + (-(x.2 / 2)) • y)
  have hu : ContDiff ℝ ∞ u := hg.comp (f := fun y : V => x.1 + (x.2 / 2) • y) (by fun_prop)
  have hv : ContDiff ℝ ∞ v := hg.comp (f := fun y : V => x.1 + (-(x.2 / 2)) • y) (by fun_prop)
  have he : fiber g x = fun y => u y * v y := by
    ext y
    simp [u, v, fiber, sub_eq_add_neg]
  rw [he]
  refine (norm_iteratedFDeriv_mul_le hu hv z (n := k) (by simp)).trans ?_
  let B := (x.2 / 2) ^ k * (4 ^ 6 * C ^ 2 * envelope x)
  have hsum : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * B) =
      x.2 ^ k * (4 ^ 6 * C ^ 2 * envelope x) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    dsimp [B]
    push_cast
    rw [← mul_assoc, ← mul_pow, show 2 * (x.2 / 2) = x.2 by ring]
  rw [← hsum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₁ := affine_bound h hg x.1 (x.2 / 2) i (hi'.trans hk) z
  have h₂ := affine_bound h hg x.1 (-(x.2 / 2)) (k - i) (by omega) z
  rw [abs_of_pos (half_pos hr)] at h₁
  rw [abs_neg, abs_of_pos (half_pos hr)] at h₂
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  rw [neg_smul, ← sub_eq_add_neg]
  have hd := mul_le_mul_of_nonneg_left (two_body_decay x z hz hr.le)
    (show 0 ≤ (x.2 / 2) ^ k * C ^ 2 by positivity)
  rw [← Nat.add_sub_of_le hi', pow_add] at hd
  dsimp only [B]
  rw [← Nat.add_sub_of_le hi', pow_add, Nat.add_sub_cancel_left]
  linarith only [hd]

theorem fiber_second {g : Density} {C : ℝ} (h : SpatialBounds g C)
    (hg : ContDiff ℝ ∞ g) (x : V × ℝ) (hr : 0 < x.2) (z : V)
    (hz : x.2 ≤ 1 ∨ 1 / 2 ≤ ‖z‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ (fiber g x)) z‖ ≤ x.2 ^ 2 * (4 ^ 6 * C ^ 2 * envelope x) := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact fiber_bound h hg x hr z hz 2 le_rfl

theorem fiber_derivative_zero {g : Density} (hg : ContDiff ℝ ∞ g) (x : V × ℝ) :
    fderiv ℝ (fiber g x) 0 = 0 := by
  have he : fiber g x = fun v => fiber g x (-v) := by
    ext v
    simp only [fiber, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  have hf := ((fiber_smooth hg x).differentiable (by simp) (-(0 : V))).hasFDerivAt
  have h := (hf.comp 0 (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).neg).fderiv
  rw [show fiber g x ∘ Neg.neg = fiber g x from he.symm] at h
  ext v
  have hv := DFunLike.congr_fun h v
  simp at hv
  simpa using (show fderiv ℝ (fiber g x) 0 v = 0 by linarith)

theorem fiber_first {g : Density} {C : ℝ} (h : SpatialBounds g C)
    (hg : ContDiff ℝ ∞ g) (x : V × ℝ) (hr : 0 < x.2) (ξ : Sphere) :
    ‖fderiv ℝ (fiber g x) ξ‖ ≤ x.2 ^ 2 * (4 ^ 6 * C ^ 2 * envelope x) := by
  by_cases hs : x.2 ≤ 1
  · have h' := (convex_univ (𝕜 := ℝ) (E := V)).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => (smooth_fderiv (fiber_smooth hg x)).differentiable (by simp) v)
      (fun z _ => fiber_second h hg x hr z (.inl hs)) (mem_univ 0) (mem_univ (ξ : V))
    simpa only [fiber_derivative_zero hg, sub_zero, sphere_unit, mul_one] using h'
  · have h' := fiber_bound h hg x hr ξ (.inr (by rw [sphere_unit]; norm_num)) 1 (by decide)
    rw [norm_iteratedFDeriv_one, pow_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (by have := envelope_pos x; positivity))

end Fisher.BoltzLift
