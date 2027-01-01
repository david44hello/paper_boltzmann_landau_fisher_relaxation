-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.EvenGapKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.EvenGap

/-! The kernel (1 + x · y)^k has a triangular Laplacian recurrence with
diagonal k(k+1) for the positive Laplacian. Evenness makes the degree-one
average constant, so the remaining diagonal entries start at six.
Weak commutation lets us pass to the limit by averaging the function and
its Laplacian separately. -/

open Variation
open WeakSphere.Approximation

variable {f g : Density}

private lemma T_bound (hf : Smooth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Sphere), ‖T n f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.one.cont.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC pole (mem_univ _)), ?_⟩
  intro n x
  refine (norm_integral_le_of_norm_le ((int_sphere (kernel_cont n x)).mul_const C) ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg n x y)]
    exact mul_le_mul_of_nonneg_left (hC y (mem_univ _)) (kernel_nonneg n x y)
  · rw [integral_mul_const, kernel_int, one_mul]

/-- Both entries of the spherical pairing can be approximated by zonal averages. -/
lemma pair_T_tendsto (hf : Smooth f) (hg : Smooth g) :
    Tendsto (fun n => pair (T n f) (T n g)) atTop (𝓝 (pair f g)) := by
  obtain ⟨A,hA,ha⟩ := T_bound hf
  obtain ⟨B,_,hb⟩ := T_bound hg
  unfold pair
  refine tendsto_integral_of_dominated_convergence (fun _ => A * B)
    (fun n => ((smooth_T n hf).one.cont.mul (smooth_T n hg).one.cont).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul (ha n x) (hb n x) (norm_nonneg _) hA
  · exact Eventually.of_forall fun x =>
      (avg_tendsto_continuous hf.one.cont x).mul (avg_tendsto_continuous hg.one.cont x)

private lemma averaged_gap (hg : Smooth g) (he : EvenSphere g) (n : ℕ) :
    6 * pair (T (n+2) (L g)) (T (n+2) g) ≤ pair (T (n+2) (L g)) (T (n+2) (L g)) := by
  have h := (T_modes hg he (n+1)).gap
  have hu := smooth_T (n+2) hg
  have hv := smooth_T (n+2) (smooth_L hg)
  rw [T_comm n hg hu, T_comm n hg (smooth_L hu), pair_L hv hu, T_comm n hg hv] at h
  exact h

/-- On the unit two-sphere, the Laplacian squared controls six times the
Dirichlet energy of a smooth even function. -/
theorem evenGap (g : Density) (hg : Smooth g) (he : EvenSphere g) :
    6 * (∫ x : Sphere, qGrad g x ∂surf) ≤ squareLap g := by
  have hl := smooth_L hg
  have h : 6 * pair (L g) g ≤ pair (L g) (L g) :=
    le_of_tendsto_of_tendsto
      (((pair_T_tendsto hl hg).comp (tendsto_add_atTop_nat 2)).const_mul 6)
      ((pair_T_tendsto hl hl).comp (tendsto_add_atTop_nat 2))
      (Eventually.of_forall (averaged_gap hg he))
  rw [pair_green hg hg] at h
  simpa only [real_inner_self_eq_norm_sq, tangential, qGrad, tanProj, squareLap,
    pair, L, neg_mul_neg, sq] using h

end Fisher.EvenGap
