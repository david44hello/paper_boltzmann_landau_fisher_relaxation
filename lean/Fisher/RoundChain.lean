-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.VariationBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

open scoped ContDiff RealInnerProductSpace
open Variation
open InnerProductSpace

private lemma chain_fderiv_apply (g : Density) (x u : V) :
    fderiv ℝ g x u = ⟪gradient g x, u⟫ := by
  change fderiv ℝ g x u = (toDual ℝ V (gradient g x)) u
  rw [toDual_gradient]

private lemma chain_gradient_exp (g : Density) (x : V)
    (hg : ContDiffAt ℝ ∞ g x) :
    gradient (fun y => Real.exp (g y)) =ᶠ[𝓝 x]
      (fun y => Real.exp (g y) • gradient g y) := by
  have h1 : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y := by
    apply h1.eventually <;> simp
  filter_upwards [hn] with y hy
  have he : HasFDerivAt (fun z => Real.exp (g z))
      (Real.exp (g y) • fderiv ℝ g y) y :=
    (hy.differentiableAt (by simp)).hasFDerivAt.exp
  apply (toDual ℝ V).injective
  rw [toDual_gradient, he.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change Real.exp (g y) * fderiv ℝ g y u =
    ⟪Real.exp (g y) • gradient g y, u⟫
  rw [chain_fderiv_apply, real_inner_smul_left]

private lemma chain_gradient_diff (g : Density) (x : V)
    (hg : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ (gradient g) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := by
    exact hg.fderiv_right (by simp)
  let L : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.differentiableAt.comp x (hd.differentiableAt (by simp))

private lemma chain_hess_exp (g : Density) (x : V)
    (hg : ContDiffAt ℝ ∞ g x) (i : Fin 3) :
    Hess (fun y => Real.exp (g y)) x i i =
      Real.exp (g x) *
        (Hess g x i i + ⟪gradient g x, tanProj x (east i)⟫ ^ 2) := by
  have heq := chain_gradient_exp g x hg
  have hd := chain_gradient_diff g x hg
  have he : HasFDerivAt (fun y => Real.exp (g y))
      (Real.exp (g x) • fderiv ℝ g x) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.exp
  have hder := (he.smul hd.hasFDerivAt).congr_of_eventuallyEq heq
  have hder_apply (u : V) :
      fderiv ℝ (gradient (fun y => Real.exp (g y))) x u =
        Real.exp (g x) • (fderiv ℝ (gradient g) x u) +
          (Real.exp (g x) * fderiv ℝ g x u) • gradient g x := by
    rw [hder.fderiv] <;> rfl
  simp only [Hess, hder_apply, heq.eq_of_nhds, inner_add_left,
    real_inner_smul_left, chain_fderiv_apply]
  ring

private lemma chain_east_sum (v : V) :
    (∑ i, ⟪v, east i⟫ ^ 2) = ‖v‖ ^ 2 := by
  have hi (i : Fin 3) : ⟪v, east i⟫ = v i := by
    change (∑ j : Fin 3, ⟪v j, east i j⟫) = v i
    simp [east, Real.inner_apply, ite_mul, mul_ite]
  rw [← real_inner_self_eq_norm_sq]
  change (∑ i, ⟪v, east i⟫ ^ 2) = ∑ i : Fin 3, ⟪v i, v i⟫
  simp only [hi, Real.inner_apply, pow_two]

private lemma chain_proj_sum (x v : V) :
    (∑ i, ⟪v, tanProj x (east i)⟫ ^ 2) = ‖tanProj x v‖ ^ 2 := by
  have h (i : Fin 3) :
      ⟪v, tanProj x (east i)⟫ = ⟪tanProj x v, east i⟫ := by
    simp only [tanProj, inner_sub_right, inner_sub_left,
      inner_smul_right, real_inner_smul_left]
    rw [show ⟪east i, x⟫ = ⟪x, east i⟫ from real_inner_comm _ _]
    ring
  simp_rw [h]
  exact chain_east_sum (tanProj x v)

theorem lap_chain_exp (g : Density) (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) :
    lap (fun y => Real.exp (g y)) x = Real.exp (g x) * (lap g x + qGrad g x) := by
  unfold lap qGrad
  simp_rw [chain_hess_exp g (x : V) hg]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, chain_proj_sum]

end Fisher
