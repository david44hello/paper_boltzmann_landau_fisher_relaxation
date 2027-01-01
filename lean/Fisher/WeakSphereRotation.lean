-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSpherePolynomial
public import Fisher.WeakSphereApprox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

namespace Approximation

/-- The infinitesimal rotation in a coordinate plane. -/
def turn (a b x : V) : V := ⟪x,a⟫ • b - ⟪x,b⟫ • a

def component (a b : V) (g : Sphere → V) (x : Sphere) := ⟪g x, turn a b x⟫

lemma component_eq (a b : V) (g : Sphere → V) (x : Sphere) :
    component a b g x = ⟪(x : V),a⟫ * ⟪g x,b⟫ - ⟪(x : V),b⟫ * ⟪g x,a⟫ := by
  simp only [component, turn, inner_sub_right, real_inner_smul_right]

lemma component_mem {g : Sphere → V} (hg : MemLp g 2 surf) (a b : V) :
    MemLp (component a b g) 2 surf := by
  have hm (w : V) : MemLp (fun x : Sphere => ⟪(x : V),w⟫) ⊤ surf :=
    (show Continuous (fun x : Sphere => ⟪(x : V),w⟫) by fun_prop).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [funext (component_eq a b g)]
  exact ((hm a).mul (hg.inner_const (𝕜 := ℝ) b)).sub
    ((hm b).mul (hg.inner_const (𝕜 := ℝ) a))

lemma component_tangential (a b : V) (φ : Density) (x : Sphere) :
    component a b (tangential φ) x = fderiv ℝ φ x (turn a b x) := by
  have ht : ⟪(x : V), turn a b x⟫ = 0 := by
    simp only [turn, inner_sub_right, real_inner_smul_right]
    ring
  simp only [component, tangential, inner_sub_left, real_inner_smul_left, ht, mul_zero,
    sub_zero, inner_gradient_left]

private def coord (a : V) (z : V) := ⟪z,a⟫

private lemma coord_smooth (a : V) : ContDiff ℝ ∞ (coord a) :=
  contDiff_id.inner ℝ contDiff_const

private lemma coord_deriv (a x v : V) : fderiv ℝ (coord a) x v = ⟪v,a⟫ := by
  have he : coord a = (innerSL ℝ a : V → ℝ) := funext fun z => real_inner_comm a z
  rw [he, (innerSL ℝ a).fderiv]
  exact real_inner_comm v a

private def divergence (b : V) (φ : Density) (x : Sphere) :=
  ⟪tangential φ x, b⟫ - 2 * ⟪b, (x : V)⟫ * φ x

private lemma divergence_sub (a b : V) {φ : Density} (hφ : ContDiff ℝ ∞ φ) (x : Sphere) :
    divergence b (fun z => coord a z * φ z) x - divergence a (fun z => coord b z * φ z) x =
      fderiv ℝ φ x (turn a b x) := by
  have hd (w : V) := fderiv_fun_mul ((coord_smooth w).differentiable (by simp) (x : V))
    (hφ.differentiable (by simp) x)
  simp only [divergence, tangential, inner_sub_left, real_inner_smul_left,
    inner_gradient_left, hd, add_apply, smul_apply, smul_eq_mul, coord_deriv]
  simp only [coord, turn, map_sub, map_smul, smul_eq_mul, real_inner_comm a b,
    real_inner_comm (x : V) b, real_inner_comm (x : V) a]
  ring

variable {u : Sphere → ℝ} {g : Sphere → V}

/-- Test the distributional identity in two constant directions with
coordinate multiples of the test function. Their difference cancels
the divergence terms. -/
lemma rotation_parts (h : Sobolev u g) (a b : V) {φ : Density} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x : Sphere, φ x * component a b g x ∂surf) =
      -(∫ x : Sphere, u x * fderiv ℝ φ x (turn a b x) ∂surf) := by
  let ψ (a : V) : Density := fun z => coord a z * φ z
  have hψ (w : V) : ContDiff ℝ ∞ (ψ w) := (coord_smooth w).mul hφ
  have hl (a b : V) : Integrable (fun x : Sphere => ⟪g x, b⟫ * ψ a x) surf :=
    (h.grad.integrable (by norm_num) |>.inner_const (𝕜 := ℝ) b).mul_of_top_left
      (((hψ a).continuous.comp continuous_subtypeVal).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hr (a b : V) : Integrable (fun x : Sphere => u x * divergence b (ψ a) x) surf := by
    have hc : Continuous (divergence b (ψ a)) := by
      have ht := continuous_tangential (hψ a)
      have hv : Continuous (fun x : Sphere => (x : V)) := continuous_subtypeVal
      exact (ht.inner (𝕜 := ℝ) continuous_const).sub
        ((continuous_const.mul (continuous_const.inner (𝕜 := ℝ) hv)).mul
          ((hψ a).continuous.comp hv))
    exact (h.value.integrable (by norm_num)).mul_of_top_left
      (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hleft : (fun x : Sphere => φ x * component a b g x) =
      fun x : Sphere => ⟪g x,b⟫ * ψ a x - ⟪g x,a⟫ * ψ b x := by
    funext x
    rw [component_eq]
    simp only [ψ, coord]
    ring
  have hright : (fun x : Sphere => u x * fderiv ℝ φ x (turn a b x)) =
      fun x : Sphere => u x * divergence b (ψ a) x - u x * divergence a (ψ b) x := by
    funext x
    rw [← mul_sub, ← divergence_sub a b hφ]
  rw [hleft, hright, integral_sub (hl a b) (hl b a), integral_sub (hr a b) (hr b a),
    h.parts b (ψ a) (hψ a), h.parts a (ψ b) (hψ b)]
  unfold divergence
  ring

private lemma kernel_smooth (n : ℕ) (x : V) : ContDiff ℝ ∞ (kernel n x) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).pow n)

private lemma derivative_kernel (n : ℕ) (x y v : V) :
    fderiv ℝ (fun z => kernel n z y) x v =
      (mass n)⁻¹ * ((n • (peak x y)^(n-1)) * ⟪v,y⟫) := by
  have hd : DifferentiableAt ℝ (fun z => 1 + coord y z) x :=
    ((coord_smooth y).differentiable (by simp) x).const_add _
  change fderiv ℝ (fun z => (mass n)⁻¹ * (1 + coord y z)^n) x v = _
  rw [fderiv_const_mul (hd.fun_pow n), fderiv_fun_pow n hd, fderiv_const_add,
    smul_apply, smul_apply, coord_deriv]
  rfl

lemma rotate_kernel (n : ℕ) (x y a b : V) :
    fderiv ℝ (fun z => kernel n z y) x (turn a b x) =
      -fderiv ℝ (kernel n x) y (turn a b y) := by
  have he : kernel n x = fun z => kernel n z x := funext (kernel_symm n x)
  rw [he, derivative_kernel, derivative_kernel]
  simp only [peak, turn, inner_sub_left, real_inner_smul_left,
    real_inner_comm x y, real_inner_comm y b, real_inner_comm y a,
    real_inner_comm x b, real_inner_comm x a]
  ring

/-- Averaging commutes with all infinitesimal rotations, even with
distributional derivatives on the right. -/
theorem component_avg (h : Sobolev u g) (n : ℕ) (a b : V) (x : Sphere) :
    component a b (tangential (avg n u)) x = avg n (component a b g) x := by
  rw [component_tangential, avg_deriv (h.value.integrable (by norm_num))]
  change _ = ∫ y : Sphere, kernel n x y * component a b g y ∂surf
  rw [rotation_parts h a b (kernel_smooth n x), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [rotate_kernel]
  ring

end Approximation
end Fisher.WeakSphere
