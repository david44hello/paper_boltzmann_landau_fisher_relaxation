-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftDifferential
public import Fisher.BoltzLiftPairing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open Holder

variable {g : Density} {δ C : ℝ}

theorem velocity_pos (x : V × ℝ) (p : Pair) :
    velocity (1/2) false (state x p) = (velocityPair x.1 x.2 p.1).1 := by
  simp [velocity, state, direction, velocityPair, div_eq_mul_inv, mul_comm]

theorem velocity_neg (x : V × ℝ) (p : Pair) :
    velocity (-1/2) false (state x p) = (velocityPair x.1 x.2 p.1).2 := by
  simp [velocity, state, direction, velocityPair, div_eq_mul_inv, mul_comm, sub_eq_add_neg]

theorem product_false (g : Density) (x : V × ℝ) (p : Pair) :
    product g false (state x p) = fiber g x p.1 := by
  rw [product, velocity_pos, velocity_neg]
  rfl

theorem product_swap (g : Density) (x : V × ℝ) (p : Pair) :
    product g true (state x p) = fiber g x p.2 :=
  product_false g x p.swap

theorem slope_center (g : Density) (x : V × ℝ) (p : Pair) (i : Fin 3) :
    slope g (.center i) false (state x p) = ⟪centerScore g x p.1, east i⟫ := by
  rw [slope, logSlope, logSlope, velocity_pos, velocity_neg]
  dsimp only [centerScore, speed]
  rw [inner_add_left, inner_gradient_left, inner_gradient_left]

theorem Slice.slope_spin (h : Slice g δ C) (x : V × ℝ) (p : Pair) (i : Fin 3) :
    slope g (.spin i) false (state x p) = ⟪rotationScore (fiber g x) p.1, east i⟫ := by
  rw [slope, logSlope, logSlope, velocity_pos, velocity_neg, rotation_coord,
    ← inner_gradient_left (f := logD (fiber g x)),
    gradient_log_fiber (h.smooth.differentiable (by simp)) h.pos, real_inner_smul_left,
    inner_sub_left, inner_gradient_left, inner_gradient_left]
  dsimp only [speed, state, direction, velocityPair]
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem Slice.slope_radial (h : Slice g δ C) (x : V × ℝ) (p : Pair) :
    slope g .dilation false (state x p) = dilationScore (fiber g x) p.1 := by
  rw [slope, logSlope, logSlope, velocity_pos, velocity_neg, dilationScore,
    gradient_log_fiber (h.smooth.differentiable (by simp)) h.pos, real_inner_smul_left,
    inner_sub_left, inner_gradient_left, inner_gradient_left]
  dsimp only [speed, state, direction, velocityPair]
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

def logTrace (g : Density) (v : V) : ℝ := trace (fderiv ℝ (fderiv ℝ (logD g)) v)

theorem Slice.variation_trace (h : Slice g δ C) (v : V) :
    -firstVariation g v = 2 * logTrace g v + ‖gradient (logD g) v‖ ^ 2 := by
  have he (i : Fin 3) (w : V) : score g i w = fderiv ℝ (logD g) w (east i) := by
    unfold logD
    rw [((h.smooth.differentiable (by simp) w).hasFDerivAt.log (h.pos w).ne').fderiv]
    rfl
  have hd (i : Fin 3) : coord (score g i) i v =
      fderiv ℝ (fderiv ℝ (logD g)) v (east i) (east i) := by
    have ht := (((smooth_fderiv h.log_smooth).differentiable (by simp) v).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (east i) v)).fderiv
    rw [coord, funext (he i), ht]
    simp [ContinuousLinearMap.flip_apply]
  rw [h.variation_eq, ← east_sq]
  simp_rw [hd, he, inner_gradient_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

theorem bend_center (g : Density) (x : V × ℝ) (p : Pair) :
    ∑ i, bend g (.center i) (state x p) =
      logTrace g (velocityPair x.1 x.2 p.1).1 + logTrace g (velocityPair x.1 x.2 p.1).2 := by
  simp only [bend, curvature, velocity_pos, velocity_neg, speed, acceleration, map_zero, add_zero,
    Finset.sum_add_distrib]
  rfl

theorem bend_relative (g : Density) (x : V × ℝ) (p : Pair) :
    let y := state x p
    (∑ i, bend g (.spin i) y) + bend g .dilation y + slope g .dilation false y =
      x.2 ^ 2 / 4 * ∑ i, bend g (.center i) y := by
  have aux (s : ℝ) :
      (∑ i, curvature g (.spin i) s false (state x p)) +
      curvature g .dilation s false (state x p) + logSlope g .dilation s false (state x p) =
      (s * x.2) ^ 2 * logTrace g (velocity s false (state x p)) := by
    let v := velocity s false (state x p)
    let H := fderiv ℝ (fderiv ℝ (logD g)) v
    let U := fderiv ℝ (logD g) v
    have he : (∑ i, U (axis i (axis i p.1))) = -2 * U p.1 := by
      rw [← map_sum, axis_acceleration, map_smul, smul_eq_mul]
    have hT := axis_trace H p.1
    dsimp only [H,U,v] at he hT
    simp only [curvature, logSlope, speed, acceleration, map_smul, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, logTrace]
    dsimp only [state, direction, velocity] at he hT ⊢
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hT, he]
    ring
  dsimp only
  rw [bend_center, ← velocity_pos, ← velocity_neg]
  simp only [bend, slope, Finset.sum_add_distrib]
  linarith only [aux (1/2), aux (-1/2)]

theorem Slice.energy_split (h : Slice g δ C) (x : V × ℝ) (p : Pair) :
    let z := velocityPair x.1 x.2 p.1
    let F := fiber g x
    x.2 ^ 2 / 4 * ‖centerScore g x p.1‖ ^ 2 +
      dilationScore F p.1 ^ 2 + ‖rotationScore F p.1‖ ^ 2 =
      x.2 ^ 2 / 2 * (‖gradient (logD g) z.1‖ ^ 2 + ‖gradient (logD g) z.2‖ ^ 2) := by
  dsimp only
  rw [add_assoc, rotation_dilation, gradient_log_fiber (h.smooth.differentiable (by simp)) h.pos]
  dsimp only [centerScore, velocityPair]
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real]
  ring

private theorem Slice.block (h : Slice g δ C) (x : V × ℝ) (p : Pair)
    (j : Fin 3 → Mode) (W : Sphere → V) (a : ℝ)
    (hf : ∀ i, factor (j i) (state x p) = a)
    (hs : ∀ (q : Pair) i, slope g (j i) false (state x q) = ⟪W q.1, east i⟫)
    (hs' : ∀ i, slope g (j i) true (state x p) = ⟪W p.2, east i⟫) :
    let y := state x p
    let F := fiber g x
    (∑ i, directional (j i) (current g (j i)) y) +
      a / 2 * variation (F p.1) (F p.2) (W p.1) (W p.2) =
      a * ((∑ i, bend g (j i) y) + ‖W p.1‖ ^ 2 / 2) * (F p.2 - F p.1) := by
  dsimp only
  simp_rw [h.current_derivative, hf, hs, hs', product_false, product_swap, variation_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Pointwise divergence identity in the center, dilation and rotation
fields. The factor γ + 1 includes the divergence of radial dilation with
respect to the measure with density r to the power γ. -/
theorem Slice.divergence_eq (h : Slice g δ C) (γ : ℝ) (x : V × ℝ) (p : Pair) :
    divergence γ (current g) (state x p) =
      weakValue g x p - differential γ g x p := by
  let z := velocityPair x.1 x.2 p.1
  let y := state x p
  let F := fiber g x
  have hm := h.block x p Mode.center (centerScore g x) (x.2 ^ 2 / 2)
    (fun _ => rfl) (slope_center g x) (slope_center g x p.swap)
  have ha := h.block x p Mode.spin (rotationScore (fiber g x)) 2
    (fun _ => rfl) (h.slope_spin x) (h.slope_spin x p.swap)
  have hs : slope g .dilation true y = dilationScore F p.2 := h.slope_radial x p.swap
  have hd : directional .dilation (current g .dilation) y + (γ + 1) * current g .dilation y +
      radialVariation γ (F p.1) (F p.2) (dilationScore F p.1) (dilationScore F p.2) =
      (2 * (bend g .dilation y + dilationScore F p.1) + dilationScore F p.1 ^ 2) *
        (F p.2 - F p.1) := by
    dsimp only [y, F] at hs ⊢
    rw [h.current_derivative, current, product_false, product_swap, h.slope_radial, hs,
      radialVariation]
    dsimp [factor]
    ring
  have he := h.energy_split x p
  have hb := bend_relative g x p
  dsimp only at hm ha he hb
  rw [h.slope_radial] at hb
  have hv : pairedTest g x p.1 = (∑ i, bend g (.center i) y) +
      (‖gradient (logD g) z.1‖ ^ 2 + ‖gradient (logD g) z.2‖ ^ 2) / 2 := by
    dsimp only [pairedTest, z, y]
    rw [bend_center, sub_eq_add_neg, h.variation_trace, h.variation_trace]
    ring
  dsimp only [weakValue, differential, divergence]
  rw [hv]
  have hbt := congrArg (fun a => a * (F p.2 - F p.1)) hb
  have het := congrArg (fun a => a * (F p.2 - F p.1)) he
  dsimp only [z, y, F] at hd hbt het ⊢
  linarith only [hm, ha, hd, hbt, het]

end Fisher.BoltzLift
