-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpLipschitz

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

/-- The discrepancy between the transported and ambient squared costs is
quadratic in the chord length for two tangent vectors. -/
lemma cost_chord (u v x y : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ⟪x,u⟫ = 0) (hy : ⟪y,v⟫ = 0) :
    cost u v x y ≤ ‖x-y‖^2 + 3 * ‖u-v‖^2 * ‖x‖ * ‖y‖ := by
  have hxx : |⟪v,x⟫| ≤ ‖u-v‖ * ‖x‖ := by
    simpa [inner_sub_left, real_inner_comm x u, hx] using abs_real_inner_le_norm (u-v) x
  have hyy : |⟪y,u⟫| ≤ ‖u-v‖ * ‖y‖ := by
    simpa [inner_sub_right, hy, mul_comm] using abs_real_inner_le_norm y (u-v)
  have hp := mul_le_mul hxx hyy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  have hc := mul_le_mul_of_nonneg_left
    (le_of_abs_le (abs_real_inner_le_norm y x)) (sq_nonneg ‖u-v‖)
  have he : cost u v x y =
      ‖x-y‖^2 + ‖u-v‖^2 * ⟪y,x⟫ + 2 * (⟪v,x⟫ * ⟪y,u⟫) := by
    rw [cost, transport, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      norm_sub_sq_real, norm_sub_sq_real, hu, hv, real_inner_comm y x]
    ring
  rw [he]
  linarith only [hc, le_of_abs_le hp]

def halfChordSq (p : Pair) : ℝ := (1 - cosine p) / 2

lemma halfChordSq_nonneg (p : Pair) : 0 ≤ halfChordSq p :=
  div_nonneg (sub_nonneg.mpr (cosine_mem p).2) (by norm_num)

lemma chord_eq (p : Pair) : ‖(p.2 : V) - p.1‖^2 = 4 * halfChordSq p := by
  rw [norm_sub_sq_real, sphere_unit, sphere_unit, halfChordSq, cosine, real_inner_comm]
  ring

lemma chebyshev_cost_bounds {n : ℕ} (hn : 1 ≤ n) (p : Pair) :
    jumpCost (chebyshev n) p ≤ 8000 * (n:ℝ)^4 * halfChordSq p ∧
    jumpCost (chebyshev n) p ≤ 64 * (n:ℝ)^2 := by
  let x := logGrad (chebyshev n) p.2
  let y := logGrad (chebyshev n) p.1
  have hx : ‖x‖ ≤ 4*n := chebyshev_logGrad_bound hn _
  have hy : ‖y‖ ≤ 4*n := chebyshev_logGrad_bound hn _
  have hc : jumpCost (chebyshev n) p ≤ cost p.2 p.1 x y := by
    have hh : 0 ≤ cost p.2 p.1 x y :=
      cost_nonneg _ _ _ _ (sphere_unit _) (sphere_unit _) (tangent_orthogonal _ _)
    have hr : chebyshev n p.1 ≤ 2 := by linarith [(chebyshev_range n p.1).2]
    change cost p.2 p.1 x y * chebyshev n p.1 / 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left hr hh]
  constructor
  · refine hc.trans ((cost_chord _ _ x y (sphere_unit _) (sphere_unit _)
      (tangent_orthogonal _ _) (tangent_orthogonal _ _)).trans ?_)
    calc
      _ ≤ (42 * (n:ℝ)^2 * ‖(p.2 : V) - p.1‖)^2 +
          3 * ‖(p.2 : V) - p.1‖^2 * (4 * (n:ℝ)) * (4 * (n:ℝ)) := by
        gcongr
        exact logGrad_lipschitz hn p.2 p.1
      _ ≤ 8000 * (n:ℝ)^4 * halfChordSq p := by
        rw [mul_pow, chord_eq]
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        have hn2 : (n:ℝ)^2 ≤ (n:ℝ)^4 := by
          nlinarith [show (1:ℝ) ≤ (n:ℝ)^2 by nlinarith, sq_nonneg ((n:ℝ)^2 - 1)]
        linarith only [mul_le_mul_of_nonneg_right hn2 (halfChordSq_nonneg p),
          mul_nonneg (by positivity : 0 ≤ (n:ℝ)^4) (halfChordSq_nonneg p)]
  · refine hc.trans ((cost_upper _ _ x y (sphere_unit _) (sphere_unit _)
      (tangent_orthogonal _ _)).trans ?_)
    nlinarith [norm_nonneg x, norm_nonneg y]

end Fisher.Sharp
