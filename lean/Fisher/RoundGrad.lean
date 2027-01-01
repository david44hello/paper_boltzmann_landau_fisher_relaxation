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

private lemma gradient_of_fderiv_smul {f g : Density} {y : V} {a : ℝ}
    (h : fderiv ℝ f y = a • fderiv ℝ g y) :
    gradient f y = a • gradient g y := by
  unfold gradient
  rw [h, map_smul]

private lemma tanProj_smul_real (y v : V) (a : ℝ) :
    tanProj y (a • v) = a • tanProj y v := by
  unfold tanProj
  rw [real_inner_smul_left, smul_sub, smul_smul]

private lemma qGrad_of_gradient_smul {f g : Density} {y : V} {a : ℝ}
    (h : gradient f y = a • gradient g y) :
    qGrad f y = a ^ 2 * qGrad g y := by
  unfold qGrad
  rw [h, tanProj_smul_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem root_gradient_square {f : Density} (hf : PositiveSphere f) (x : Sphere) :
    4 * qGrad (rootD f) x = ‖logGrad f x‖^2 * f x := by
  have hp : 0 < f x := hf.2 x
  have hs : 0 < Real.sqrt (f x) := Real.sqrt_pos.2 hp
  have hdiff : DifferentiableAt ℝ f (x : V) :=
    COne.diff (Smooth.one hf.1) x
  have hd := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt
    (x : V) hdiff.hasFDerivAt
  have hg : gradient (rootD f) x =
      (1 / (2 * Real.sqrt (f x))) • gradient f x := by
    apply gradient_of_fderiv_smul
    simpa only [rootD, Function.comp_def, one_div] using! hd.fderiv
  have ht : tanProj x (gradient f x) = f x • logGrad f x :=
    score_mul hf x
  have hc : (1 / (2 * Real.sqrt (f x))) * f x =
      Real.sqrt (f x) / 2 := by
    calc
      _ = (1 / (2 * Real.sqrt (f x))) * Real.sqrt (f x) ^ 2 := by
        rw [Real.sq_sqrt hp.le]
      _ = _ := by
        field_simp [hs.ne']
        <;> ring
  have hr : tanProj x (gradient (rootD f) x) =
      (Real.sqrt (f x) / 2) • logGrad f x := by
    rw [hg, tanProj_smul_real, ht, smul_smul, hc]
  rw [qGrad, hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, Real.sq_sqrt hp.le]
  ring

private lemma fderiv_smul_everywhere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : V → E) (a : ℝ) (y : V) :
    fderiv ℝ (fun z => a • u z) y = a • fderiv ℝ u y := by
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hu : DifferentiableAt ℝ u y
  · exact (hu.hasFDerivAt.const_smul a).fderiv
  · have hscaled : ¬ DifferentiableAt ℝ (fun z => a • u z) y := by
      intro h
      have hundo := (h.hasFDerivAt.const_smul a⁻¹).differentiableAt
      change DifferentiableAt ℝ (fun z => a⁻¹ • a • u z) y at hundo
      apply hu
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hundo
    rw [fderiv_zero_of_not_differentiableAt hscaled,
      fderiv_zero_of_not_differentiableAt hu, smul_zero]

theorem lap_scale (g : Density) (a : ℝ) (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) :
    lap (fun y => a * g y) x = a * lap g x ∧
      qGrad (fun y => a * g y) x = a^2 * qGrad g x := by
  have hgrad : gradient (fun y => a * g y) = fun y => a • gradient g y := by
    funext y
    apply gradient_of_fderiv_smul
    exact fderiv_smul_everywhere g a y
  have hd : fderiv ℝ (gradient (fun y => a * g y)) (x : V) =
      a • fderiv ℝ (gradient g) (x : V) := by
    rw [hgrad]
    exact fderiv_smul_everywhere (gradient g) a (x : V)
  have hx : gradient (fun y => a * g y) x = a • gradient g x :=
    congrFun hgrad (x : V)
  have hsmul (L : V →L[ℝ] V) (v : V) : (a • L) v = a • L v := by
    rfl
  constructor
  · unfold lap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only [Hess]
    rw [hd, hx, hsmul, real_inner_smul_left,
      real_inner_smul_left, mul_sub, mul_assoc]
  · exact qGrad_of_gradient_smul hx

end Fisher
