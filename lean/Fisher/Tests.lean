-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Physical
public import Fisher.FlowBounds
public import Fisher.Sharp
public import Fisher.Sobolev

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- The equality trajectory for quadratic dissipation. -/
theorem nonzero_clock (T : ℝ) :
    Dissipation T 1 1 (fun _ => 1) (fun r => (1+r)⁻¹) := by
  refine ⟨fun _ _ => one_pos, measurable_const, fun r hr => ?_, ?_⟩
  · exact inv_nonneg.mpr (by linarith [hr.1])
  intro u v hu huv _
  let g := fun x : ℝ => (1+x)⁻¹ ^ (1+(1:ℝ)) / (1:ℝ) ^ (1:ℝ)
  have hp (x : ℝ) (hx : x ∈ Icc u v) : 0 < 1+x := by linarith [hx.1]
  have he (x : ℝ) : g x = (1+x)⁻¹ ^ (2:ℕ) := by
    dsimp [g]
    rw [Real.one_rpow, div_one, show 1+(1:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hi : IntegrableOn g (Icc u v) := by
    have h : ContinuousOn g (Icc u v) := by
      simp_rw [show g = (fun x : ℝ => (1+x)⁻¹ ^ (2:ℕ)) from funext he]
      exact ((continuous_const.add continuous_id).continuousOn.inv₀ (fun x hx =>
        (hp x hx).ne')).pow 2
    exact h.integrableOn_compact isCompact_Icc
  have hderiv : ∀ x ∈ uIcc u v, HasDerivAt (fun z => -(1+z)⁻¹) (g x) x := by
    rw [uIcc_of_le huv.le]
    intro x hx
    convert (((hasDerivAt_id' x).const_add 1).inv (hp x hx).ne').neg using 1
    rw [he]
    field_simp
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mpr hi)
  rw [intervalIntegral.integral_of_le huv.le, ← integral_Icc_eq_integral_Ioc] at heq
  refine ⟨hi, ?_⟩
  change (1+v)⁻¹ + 1 * (∫ r in Icc u v, g r) ≤ (1+u)⁻¹
  rw [heq]
  linarith

/-- A nonconstant density with positive spherical information and finite costs. -/
theorem nonzero_sphere :
    ∃ f : Density, PositiveSphere f ∧ EvenSphere f ∧ 0 < sFisher f ∧
      FinitePair (sinePower (3/4)) f := by
  obtain ⟨hp,he,_,_,hI,hf,_⟩ := Sharp.chebyshev_bounds (n := 4) le_rfl
  exact ⟨_,hp,he,lt_of_lt_of_le (by norm_num) hI.1,(hf _ (by norm_num) (by norm_num)).1⟩

end Fisher
