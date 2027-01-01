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

private lemma east_coord (i j : Fin 3) :
    east i j = if j = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
  simp [Pi.single_apply]

private lemma inner_coords (u v : V) :
    ⟪u, v⟫ = ∑ i : Fin 3, u i * v i := by
  change (∑ i : Fin 3, ⟪u i, v i⟫) = _
  simp only [Real.inner_apply, mul_comm]

private lemma inner_east (u : V) (i : Fin 3) :
    ⟪u, east i⟫ = u i := by
  rw [inner_coords]
  simp [east_coord, mul_ite]

private lemma east_resolution (u v : V) :
    (∑ i : Fin 3, ⟪u, east i⟫ * ⟪v, east i⟫) = ⟪u, v⟫ := by
  simp only [inner_east]
  exact (inner_coords u v).symm

private lemma proj_adjoint (x : Sphere) (u v : V) :
    ⟪u, tanProj x v⟫ = ⟪tanProj x u, v⟫ := by
  have h : ⟪v, (x : V)⟫ = ⟪(x : V), v⟫ := real_inner_comm _ _
  simp only [tanProj, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h, mul_comm]

private lemma proj_orthogonal (x : Sphere) (u : V) :
    ⟪tanProj x u, (x : V)⟫ = 0 := by
  rw [tanProj, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sphere_unit]
  ring

private lemma proj_inner_proj (x : Sphere) (u v : V) :
    ⟪tanProj x u, tanProj x v⟫ = ⟪tanProj x u, v⟫ := by
  change ⟪tanProj x u, v - ⟪v, (x : V)⟫ • (x : V)⟫ = _
  rw [inner_sub_right, real_inner_smul_right, proj_orthogonal,
    mul_zero, sub_zero]

private lemma proj_resolution (x : Sphere) (u v : V) :
    (∑ j : Fin 3, ⟪u, tanProj x (east j)⟫ *
      ⟪tanProj x v, tanProj x (east j)⟫) =
      ⟪u, tanProj x v⟫ := by
  simp_rw [proj_inner_proj, proj_adjoint]
  exact (east_resolution (tanProj x u) (tanProj x v)).trans
    (proj_inner_proj x u v)

private lemma proj_trace (x : Sphere) :
    (∑ i : Fin 3, ⟪tanProj x (east i), tanProj x (east i)⟫) = 2 := by
  have hdiag (i : Fin 3) :
      ⟪tanProj x (east i), tanProj x (east i)⟫ =
        1 - ⟪(x : V), east i⟫ * ⟪(x : V), east i⟫ := by
    have h : ⟪east i, (x : V)⟫ = ⟪(x : V), east i⟫ :=
      real_inner_comm _ _
    rw [proj_inner_proj, tanProj, inner_sub_left,
      real_inner_smul_left, h, inner_east (east i) i]
    simp [east_coord]
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, east_resolution,
    real_inner_self_eq_norm_sq, sphere_unit]
  norm_num [Finset.sum_const]

private lemma proj_norm_sq (x : Sphere) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      ⟪tanProj x (east i), tanProj x (east j)⟫ ^ 2) = 2 := by
  simp only [pow_two, proj_resolution]
  exact proj_trace x

private lemma hess_proj_contraction (g : Density) (x : Sphere) :
    (∑ i : Fin 3, ∑ j : Fin 3, Hess g x i j *
      ⟪tanProj x (east i), tanProj x (east j)⟫) = lap g x := by
  unfold lap
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Hess, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, proj_resolution]

theorem trace_norm (g : Density) (x : Sphere) :
    hessNorm g x = tracelessNorm g x + (lap g x)^2 / 2 := by
  have hsq (a b : ℝ) :
      (a - lap g x / 2 * b) ^ 2 =
        a ^ 2 - lap g x * (a * b) + (lap g x / 2) ^ 2 * b ^ 2 := by
    ring
  unfold tracelessNorm
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hess_proj_contraction, proj_norm_sq]
  unfold hessNorm
  ring

end Fisher
