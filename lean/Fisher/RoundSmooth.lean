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

private lemma round_inner_at {u v : V → V} {x : V}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => ⟪u y, v y⟫) x := by
  apply ContDiffAt.inner <;> assumption

private lemma round_proj_at {v : V → V} {x : V}
    (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => tanProj y (v y)) x := by
  have hi : ContDiffAt ℝ ∞ (fun y : V => y) x := contDiffAt_id
  unfold tanProj
  exact hv.sub ((round_inner_at hv hi).smul hi)

private lemma round_east_at (i : Fin 3) (x : V) :
    ContDiffAt ℝ ∞ (fun y : V => tanProj y (east i)) x := by
  exact round_proj_at (v := fun _ : V => east i) contDiffAt_const

private lemma round_hess_smooth {g : Density} (hg : Smooth g) (i j : Fin 3) :
    Smooth (fun x => Hess g x i j) := by
  intro x
  have hgrad := hg.grad x
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (gradient g)) (x : V) :=
    hgrad.fderiv_right (by simp)
  have hi : ContDiffAt ℝ ∞ (fun y : V => y) (x : V) := contDiffAt_id
  have hu := round_east_at i (x : V)
  have hv := round_east_at j (x : V)
  unfold Hess
  exact (round_inner_at (hd.clm_apply hu) hv).sub
    ((round_inner_at hgrad hi).mul (round_inner_at hu hv))

private lemma round_sum_smooth (f : Fin 3 → Density)
    (hf : ∀ i, Smooth (f i)) :
    Smooth (fun x => ∑ i, f i x) := by
  intro x
  simp only [Fin.sum_univ_three]
  exact ((hf 0 x).add (hf 1 x)).add (hf 2 x)

private lemma round_sum_sq_smooth (a : Fin 3 → Fin 3 → Density)
    (ha : ∀ i j, Smooth (a i j)) :
    Smooth (fun x => ∑ i, ∑ j, (a i j x)^2) := by
  refine round_sum_smooth (fun i x => ∑ j, (a i j x)^2) ?_
  intro i
  refine round_sum_smooth (fun j x => (a i j x)^2) ?_
  intro j x
  simp only [pow_two]
  exact (ha i j x).mul (ha i j x)

theorem round_smooth {g : Density} (hg : Smooth g) :
    Smooth (lap g) ∧ Smooth (qGrad g) ∧ Smooth (hessNorm g) ∧ Smooth (tracelessNorm g) := by
  have hl : Smooth (lap g) :=
    round_sum_smooth (fun i x => Hess g x i i) (fun i => round_hess_smooth hg i i)
  refine ⟨hl, ?_, ?_, ?_⟩
  · intro x
    unfold qGrad
    have hp := round_proj_at (hg.grad x)
    simpa only [real_inner_self_eq_norm_sq] using round_inner_at hp hp
  · exact round_sum_sq_smooth (fun i j x => Hess g x i j) (round_hess_smooth hg)
  · refine round_sum_sq_smooth (fun i j x =>
      Hess g x i j - lap g x / 2 * ⟪tanProj x (east i), tanProj x (east j)⟫) ?_
    intro i j x
    have ht : ContDiffAt ℝ ∞ (fun y : V => lap g y / 2) (x : V) := by
      simp only [div_eq_mul_inv]
      exact (hl x).mul contDiffAt_const
    exact (round_hess_smooth hg i j x).sub
      (ht.mul (round_inner_at (round_east_at i (x : V)) (round_east_at j (x : V))))

end Fisher
