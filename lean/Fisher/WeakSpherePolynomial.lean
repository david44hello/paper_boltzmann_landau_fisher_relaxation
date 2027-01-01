-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

namespace Approximation

/-! A finite sum of products of smooth functions allows differentiation
under the integral against any L¹ density. -/

private inductive Separated : (V → V → ℝ) → Prop
  | product {p q : Density} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
      Separated fun x y => p x * q y
  | add {k l} (hk : Separated k) (hl : Separated l) :
      Separated fun x y => k x y + l x y

private lemma Separated.const (c : ℝ) : Separated (fun _ _ => c) := by
  simpa using (Separated.product (p := fun _ => c) (q := fun _ => 1)
    contDiff_const contDiff_const)

private lemma Separated.mul {k l} (hk : Separated k) (hl : Separated l) :
    Separated fun x y => k x y * l x y := by
  induction hk with
  | add _ _ ih₁ ih₂ => simp_rw [add_mul]; exact ih₁.add ih₂
  | @product p q hp hq =>
    induction hl with
    | add _ _ ih₁ ih₂ => simp_rw [mul_add]; exact ih₁.add ih₂
    | @product r s hr hs =>
      simp_rw [mul_mul_mul_comm (p _) (q _) (r _) (s _)]
      exact .product (p := fun x => p x * r x) (q := fun x => q x * s x) (hp.mul hr) (hq.mul hs)

def axis (i : Fin 3) : V := EuclideanSpace.single i 1

lemma axis_inner (x : V) (i : Fin 3) : ⟪x, axis i⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_right]

lemma inner_sum (x y : V) : ⟪x,y⟫ = x 0 * y 0 + (x 1 * y 1 + x 2 * y 2) := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

private lemma kernel_sep (n : ℕ) : Separated (kernel n) := by
  have h (i : Fin 3) : Separated (fun x y => ⟪x, axis i⟫ * ⟪y, axis i⟫) :=
    .product (p := fun x => ⟪x, axis i⟫) (q := fun y => ⟪y, axis i⟫)
      (contDiff_id.inner ℝ contDiff_const) (contDiff_id.inner ℝ contDiff_const)
  have hp : Separated peak := by
    simpa only [axis_inner, ← inner_sum] using!
      (Separated.const 1).add ((h 0).add ((h 1).add (h 2)))
  have hs (k : ℕ) : Separated (fun x y => peak x y ^ k) := by
    induction k with
    | zero => simp only [pow_zero]; exact .const 1
    | succ k ih => simp only [pow_succ]; exact ih.mul hp
  exact (Separated.const _).mul (hs n)

private lemma Separated.regular {k} (hk : Separated k) :
    (∀ y, ContDiff ℝ ∞ (fun x => k x y)) ∧ (∀ x, Continuous (k x)) ∧
      ∀ x w, Continuous (fun y => fderiv ℝ (fun z => k z y) x w) := by
  induction hk with
  | @product p q hp hq =>
    refine ⟨fun _ => hp.mul contDiff_const, fun _ => continuous_const.mul hq.continuous, ?_⟩
    intro x w
    simp only [fderiv_mul_const (hp.differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    exact hq.continuous.mul continuous_const
  | @add k l _ _ ih il =>
    refine ⟨fun y => (ih.1 y).add (il.1 y), fun x => (ih.2.1 x).add (il.2.1 x), ?_⟩
    intro x w
    have hd (y : V) := fderiv_fun_add ((ih.1 y).differentiable (by simp) x)
      ((il.1 y).differentiable (by simp) x)
    simp only [hd, add_apply]
    exact (ih.2.2 x w).add (il.2.2 x w)

private def op (k : V → V → ℝ) (u : Sphere → ℝ) (x : V) :=
  ∫ y : Sphere, k x y * u y ∂surf

private lemma Separated.integral {k} (hk : Separated k) {u : Sphere → ℝ} (hu : Integrable u surf) :
    ContDiff ℝ ∞ (op k u) ∧ ∀ x w,
      fderiv ℝ (op k u) x w = ∫ y : Sphere, fderiv ℝ (fun z => k z y) x w * u y ∂surf := by
  induction hk with
  | @product p q hp hq =>
    have he : op (fun x y => p x * q y) u =
        fun x => p x * ∫ y : Sphere, q y * u y ∂surf := by
      ext x
      simp only [op, mul_assoc, integral_const_mul]
    rw [he]
    refine ⟨hp.mul contDiff_const, ?_⟩
    intro x w
    simp only [fderiv_mul_const (hp.differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    simp_rw [mul_right_comm (_ : ℝ) (fderiv ℝ p x w) (u _)]
    rw [integral_mul_const]
  | @add k l hk hl ih il =>
    have he : op (fun x y => k x y + l x y) u = fun x => op k u x + op l u x := by
      funext x
      simp only [op, add_mul]
      exact integral_add (int_mul ((hk.regular.2.1 x).comp continuous_subtypeVal) hu)
        (int_mul ((hl.regular.2.1 x).comp continuous_subtypeVal) hu)
    rw [he]
    refine ⟨ih.1.add il.1, ?_⟩
    intro x w
    have hd (y : V) := fderiv_fun_add ((hk.regular.1 y).differentiable (by simp) x)
      ((hl.regular.1 y).differentiable (by simp) x)
    rw [fderiv_fun_add (ih.1.differentiable (by simp) x) (il.1.differentiable (by simp) x),
      add_apply, ih.2, il.2]
    simp only [hd, add_apply, add_mul]
    exact (integral_add (int_mul ((hk.regular.2.2 x w).comp continuous_subtypeVal) hu)
      (int_mul ((hl.regular.2.2 x w).comp continuous_subtypeVal) hu)).symm

lemma avg_smooth {u : Sphere → ℝ} (hu : Integrable u surf) (n : ℕ) :
    ContDiff ℝ ∞ (avg n u) := ((kernel_sep n).integral hu).1

lemma avg_deriv {u : Sphere → ℝ} (hu : Integrable u surf) (n : ℕ) (x w : V) :
    fderiv ℝ (avg n u) x w =
      ∫ y : Sphere, fderiv ℝ (fun z => kernel n z y) x w * u y ∂surf :=
  ((kernel_sep n).integral hu).2 x w

end Approximation
end Fisher.WeakSphere
