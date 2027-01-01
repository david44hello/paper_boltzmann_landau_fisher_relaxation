-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentPair
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

/-- Density multiplied by a power of the squared bracket. -/
def W (f : Density) (a : ℝ) (v : V) := s v ^ a * f v

def FiniteWeights (f : Density) : Prop := ∀ a, Integrable (W f a)

theorem W_zero (f : Density) : W f 0 = f := by
  funext v
  simp [W]

theorem integral_W (f : Density) (a : ℝ) :
    ∫ v, W f a v = weightMoment (2*a) f := by
  simp only [weightMoment, bracket_pow, W]

theorem W_mono {f : Density} (hf : ∀ v, 0 ≤ f v) {a b : ℝ} (hab : a ≤ b) :
    W f a ≤ W f b := fun v =>
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_s v) hab) (hf v)

theorem moment_mono {f : Density} (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f)
    {a b : ℝ} (hab : a ≤ b) : weightMoment (2*a) f ≤ weightMoment (2*b) f := by
  rw [← integral_W, ← integral_W]
  exact integral_mono (hi a) (hi b) (W_mono hf hab)

theorem moment_ge_one {f : Density} (hn : Normalized f) (hf : ∀ v, 0 ≤ f v)
    (hi : FiniteWeights f) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ weightMoment (2*a) f := by
  simpa only [← integral_W, W_zero, hn.mass] using moment_mono hf hi ha

theorem integral_W_one {f : Density} (hn : Normalized f) : ∫ v, W f 1 v = 4 := by
  have hf : Integrable f := by
    by_contra h
    have := hn.mass
    rw [integral_undef h] at this
    norm_num at this
  have he : Integrable (fun v => ‖v‖^2 * f v) := by
    by_contra h
    have := hn.energy
    rw [integral_undef h] at this
    norm_num at this
  simp only [W, s, Real.rpow_one, add_mul, one_mul, integral_add hf he, hn.mass, hn.energy]
  norm_num

def tensor (f : Density) (a b : ℝ) (u : V × V) := W f a u.1 * W f b u.2

theorem tensor_integrable {f : Density} (hi : FiniteWeights f) (a b : ℝ) :
    Integrable (tensor f a b) pairs := (hi a).mul_prod (hi b)

theorem integral_tensor (f : Density) (a b : ℝ) :
    ∫ u, tensor f a b u ∂pairs = (∫ v, W f a v) * ∫ w, W f b w :=
  integral_prod_mul _ _

theorem outer_integral_bound {k γ : ℝ} (hk : 1 < k) (hp : 0 < high k γ)
    {f : Density} (hn : Normalized f) (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f)
    (hout : Integrable (pair f (outer k γ)) pairs) :
    ∫ u, pair f (outer k γ) u ∂pairs ≤ 8 * gain k γ * weightMoment (2 * low k γ) f -
      2 * loss k γ * weightMoment (2 * high k γ) f := by
  let p := high k γ
  let q := low k γ
  have ha : Integrable (fun u => tensor f q 1 u + tensor f 1 q u) pairs :=
    (tensor_integrable hi q 1).add (tensor_integrable hi 1 q)
  have hb : Integrable (fun u => tensor f p 0 u + tensor f 0 p u) pairs :=
    (tensor_integrable hi p 0).add (tensor_integrable hi 0 p)
  calc
    _ ≤ ∫ u, gain k γ * (tensor f q 1 u + tensor f 1 q u) -
        loss k γ * (tensor f p 0 u + tensor f 0 p u) ∂pairs := by
      apply integral_mono hout ((ha.const_mul _).sub (hb.const_mul _))
      intro u
      have h := mul_le_mul_of_nonneg_right (outer_bound hk hp u.1 u.2)
        (mul_nonneg (hf u.1) (hf u.2))
      simp only [Pi.sub_apply, pair, tensor, W, Real.rpow_one, Real.rpow_zero, one_mul, p, q]
      linarith only [h]
    _ = _ := by
      rw [integral_sub (ha.const_mul _) (hb.const_mul _), integral_const_mul,
        integral_const_mul, integral_add (tensor_integrable hi q 1) (tensor_integrable hi 1 q),
        integral_add (tensor_integrable hi p 0) (tensor_integrable hi 0 p)]
      simp only [integral_tensor, integral_W_one hn, W_zero, hn.mass, integral_W, p, q]
      ring

/-- Cost of absorbing the smaller power using a gap of at least one half. -/
def cost (p A B : ℝ) : ℝ := B * ((B/A)^2)^p

theorem cost_pos (p : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : 0 < cost p A B := by
  unfold cost
  positivity

theorem absorb_pow {p q A B x : ℝ} (hp : 0 < p) (hq : q + 1/2 ≤ p)
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) :
    B * x^q ≤ A * x^p + cost p A B := by
  have hx₀ : 0 < x := by linarith
  rcases le_total x ((B/A)^2) with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hx (show q ≤ p by linarith)).trans
        (Real.rpow_le_rpow hx₀.le h hp.le)) hB.le
  · have hs : B/A ≤ x^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt_of_sq_le h)
    have hb := (div_le_iff₀ hA).mp hs
    refine le_add_of_le_of_nonneg ?_ (cost_pos p hA hB).le
    calc
      _ ≤ (x^(1/2:ℝ) * A) * x^q := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = A * x^(q+1/2) := by rw [Real.rpow_add hx₀]; ring
      _ ≤ A * x^p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hq) hA.le

theorem absorb_moment {f : Density} (hn : Normalized f) (hf : ∀ v, 0 ≤ f v)
    (hi : FiniteWeights f) {p q A B : ℝ} (hp : 0 < p) (hq : q + 1/2 ≤ p)
    (hA : 0 < A) (hB : 0 < B) :
    B * weightMoment (2*q) f ≤ A * weightMoment (2*p) f + cost p A B := by
  have h₀ : Integrable f := by simpa only [W_zero] using hi 0
  calc
    _ = ∫ v, B * W f q v := by rw [integral_const_mul, integral_W]
    _ ≤ ∫ v, A * W f p v + cost p A B * f v := by
      apply integral_mono ((hi q).const_mul _) (((hi p).const_mul _).add (h₀.const_mul _))
      intro v
      have h := mul_le_mul_of_nonneg_right (absorb_pow hp hq hA hB (one_le_s v)) (hf v)
      simp only [Pi.add_apply, W]
      linarith only [h]
    _ = _ := by
      rw [integral_add ((hi p).const_mul _) (h₀.const_mul _), integral_const_mul,
        integral_const_mul, integral_W, hn.mass, mul_one]

/-- Moment identity obtained by symmetrizing the classical Landau equation. -/
def Symmetrized (k γ : ℝ) (f : Flow) (t : ℝ) : Prop :=
  HasDerivAt (fun r => weightMoment (2*k) (f r))
    (∫ u, pair (f t) (production k γ) u ∂pairs) t

def regularCost (k γ : ℝ) := cost (high k γ) (loss k γ) (8 * gain k γ)

/-- A single dissipative estimate covers both hard and moderately soft potentials. -/
theorem regular_bound {k γ : ℝ} (hk : 1 < k) (hγ : -2 ≤ γ)
    {f : Density} (hn : Normalized f) (hf : ∀ v, 0 ≤ f v) (hi : FiniteWeights f)
    (hint : Integrable (pair f (production k γ)) pairs) :
    ∫ u, pair f (production k γ) u ∂pairs ≤ regularCost k γ -
      loss k γ * weightMoment (2 * high k γ) f := by
  have he : outer k γ = production k γ := by
    funext v w
    simp [outer, not_lt.mpr hγ]
  have hp : 0 < high k γ := by unfold high; linarith
  have h₁ := outer_integral_bound hk hp hn hf hi (by rw [he]; exact hint)
  rw [he] at h₁
  have h₂ := absorb_moment hn hf hi hp (low_gap k (by linarith : -3 ≤ γ)) (loss_pos hk γ)
    (show 0 < 8 * gain k γ by have := gain_pos hk γ; positivity)
  unfold regularCost
  linarith only [h₁, h₂]

end Fisher.LandauMoment
