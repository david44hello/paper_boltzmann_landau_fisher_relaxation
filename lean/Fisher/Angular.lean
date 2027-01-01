-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

instance surf_probability : IsProbabilityMeasure surf where
  measure_univ := by
    let μ := (volume : Measure V).toSphere
    have hn : μ univ ≠ 0 := by
      rw [Ne, Measure.measure_univ_eq_zero]
      exact (volume : Measure V).toSphere_ne_zero
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ univ)

def jumpExtended (b : Kernel) (f : Density) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (pairCost (jumpCost f) b p) ∂pairMeasure

lemma sphere_unit (x : Sphere) : ‖(x : V)‖ = 1 := by
  simp

theorem cosine_mem (p : Pair) : cosine p ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm (p.1 : V) (p.2 : V)
  rw [sphere_unit, sphere_unit, one_mul] at h
  exact abs_le.mp h

theorem tangent_orthogonal (f : Density) (x : Sphere) :
    ⟪tangential f x, (x : V)⟫ = 0 := by
  simp [tangential, inner_sub_left, real_inner_smul_left]

/-- Completing the transport square gives the azimuthal lower estimate. -/
theorem cost_lower (u v x y : V) (hv : ‖v‖ = 1) (hy : ⟪y,v⟫ = 0) :
    (1 - ⟪u,v⟫^2) * ‖y‖^2 - ⟪u,y⟫^2 ≤ cost u v x y := by
  have h := sq_nonneg ‖x - transport v u y‖
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (transport v u y)] at h
  simp only [transport, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, hy, real_inner_comm y v, real_inner_self_eq_norm_sq,
    real_inner_comm u v, real_inner_comm v x, real_inner_comm y x, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hv] at h
  simp only [cost, transport, inner_sub_right, real_inner_smul_right, real_inner_comm u y]
  linarith

theorem cost_nonneg (u v x y : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hy : ⟪y,v⟫ = 0) :
    0 ≤ cost u v x y := by
  refine le_trans ?_ (cost_lower u v x y hv hy)
  have h := abs_real_inner_le_norm (u - ⟪u,v⟫ • v) y
  have hsq := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm y v, hy, mul_zero, sub_zero,
    mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hu, hv] at hsq
  linarith

lemma jumpCost_nonneg {f : Density} (hf : PositiveSphere f) (p : Pair) : 0 ≤ jumpCost f p :=
  div_nonneg (mul_nonneg (cost_nonneg _ _ _ _ (sphere_unit _) (sphere_unit _)
    (tangent_orthogonal _ _)) (hf.2 _).le) (by norm_num)

lemma hellCost_nonneg {f : Density} (hf : PositiveSphere f) (p : Pair) : 0 ≤ hellCost f p :=
  div_nonneg (sq_nonneg _) (add_nonneg (hf.2 _).le (hf.2 _).le)

lemma sFisher_nonneg {f : Density} (hf : PositiveSphere f) : 0 ≤ sFisher f :=
  integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hf.2 x).le)

lemma sMass_positive {f : Density} (hf : PositiveSphere f) : 0 < sMass f := by
  have hc : Continuous (fun x : Sphere => f x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hf.1 x).continuousAt.comp continuous_subtypeVal.continuousAt
  have hi : Integrable (fun x : Sphere => f x) surf := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hs : Function.support (fun x : Sphere => f x) = univ :=
    eq_univ_of_forall fun x => (hf.2 x).ne'
  rw [sMass, integral_pos_iff_support_of_nonneg (fun x => (hf.2 x).le) hi, hs]
  simp

/-- A normalized positive even example. -/
theorem constant_sphere :
    PositiveSphere (fun _ => 1) ∧ EvenSphere (fun _ => 1) ∧ sMass (fun _ => 1) = 1 := by
  exact ⟨⟨fun _ => contDiffAt_const, fun _ => one_pos⟩, fun _ => rfl, by simp [sMass]⟩

end Fisher
