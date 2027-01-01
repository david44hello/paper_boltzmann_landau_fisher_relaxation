-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerNear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- A logarithmic inequality for one pre/post pair. -/
lemma log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ a) :
    (a-b)^2 ≤ a * ((a-b) * Real.log (a/b)) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h₁
  have h₂ : a - b ≤ a * Real.log (a/b) := by
    rw [Real.log_div ha.ne' hb.ne']
    field_simp at h₁
    linarith
  linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)]

lemma log_young {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M z : ℝ) :
    M * ((a-b)*z) ≤ M^2 * ((a-b) * Real.log (a/b)) + a*z^2 + b*z^2 := by
  have aux : ∀ x y u : ℝ, 0 < x → 0 < y → y ≤ x →
      M * ((x-y)*u) ≤ M^2 * ((x-y)*Real.log (x/y)) + x*u^2 := by
    intro x y u hx hy h
    have hl := mul_le_mul_of_nonneg_left (log_bound hx hy h) (sq_nonneg M)
    apply le_of_mul_le_mul_left _ hx
    linarith only [hl, sq_nonneg (M*(x-y) - x*u), sq_nonneg (M*(x-y)), sq_nonneg (x*u)]
  rcases le_total b a with h | h
  · exact (aux a b z ha hb h).trans (le_add_of_nonneg_right (by positivity))
  have h₁ := aux b a (-z) hb ha h
  rw [Real.log_div hb.ne' ha.ne'] at h₁
  rw [Real.log_div ha.ne' hb.ne']
  linarith [show 0 ≤ a*z^2 by positivity]

def nearSection (k γ : ℝ) (b : Kernel) (e : Event) :=
  if ‖e.1.1-e.1.2‖ < cutoff k γ then crossSection γ b e else 0

def nearIntegrand (k γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  nearSection k γ b e * ((pairDensity f (pre e) - pairDensity f (after e)) *
    changePower k e.1.1 e.1.2 e.2)

def nearRate (k γ : ℝ) (b : Kernel) (f : Density) :=
  (∫ e, nearIntegrand k γ b f e ∂eventMeasure) / 4

def quadratic (k γ : ℝ) (b : Kernel) (f : Density) (P : Event → V × V) (e : Event) :=
  nearSection k γ b e * (pairDensity f (P e) * changePower k e.1.1 e.1.2 e.2 ^ 2)

lemma symm_nonneg {b : Kernel} (hb : AngularKernel b) (v w : V) (ω : Sphere) :
    0 ≤ symm b (angle v w ω) := by
  have hm : |angle v w ω| ≤ 1 := by
    by_cases hz : ‖v-w‖ = 0
    · simp [angle, normal, hz]
    have h := abs_real_inner_le_norm (normal (v-w)) (ω:V)
    rw [norm_normal hz, sphere_unit, mul_one] at h
    exact h
  exact div_nonneg (add_nonneg (hb.2.1 _ (abs_le.mp hm))
    (hb.2.1 _ (abs_le.mp (by rwa [abs_neg])))) (by norm_num)

lemma cross_nonneg {b : Kernel} (hb : AngularKernel b) (γ : ℝ) (e : Event) :
    0 ≤ crossSection γ b e := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symm_nonneg hb _ _ _)

lemma entropy_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a-b) * Real.log (a/b) := by
  rw [Real.log_div ha.ne' hb.ne']
  rcases le_total b a with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hb h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.log_le_log ha h))

theorem entropy_pointwise {b : Kernel} {f : Density} (hb : AngularKernel b)
    (hf : ∀ v, 0 < f v) (k γ M : ℝ) (e : Event) :
    M * nearIntegrand k γ b f e ≤ M^2 * entropyIntegrand γ b f e +
      quadratic k γ b f pre e + quadratic k γ b f after e := by
  have hp : ∀ p, 0 < pairDensity f p := fun p => mul_pos (hf p.1) (hf p.2)
  have hc := cross_nonneg hb γ e
  unfold nearIntegrand entropyIntegrand quadratic nearSection
  split
  · linarith only [mul_le_mul_of_nonneg_left
      (log_young (hp (pre e)) (hp (after e)) M (changePower k e.1.1 e.1.2 e.2)) hc]
  · simp only [zero_mul, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hc (entropy_nonneg (hp _) (hp _)))

end Fisher.Povzner
