-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Round

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

def Collision.scale : Collision → ℝ
  | .boltzmann b => B₂ b
  | .landau => 16

theorem SchwartzStrips.lift {T : ℝ} {f : Flow} (h : SchwartzStrips T f) :
    LiftRegularity T f :=
  ⟨fun k _ => (h k).1, fun k _ => (h k).2.1⟩

/-- Pointwise collision invariants for each scattering direction. -/
theorem post_conserves (v w : V) (σ : Sphere) :
    post v w σ + post v w (-σ) = v+w ∧
      ‖post v w σ‖^2 + ‖post v w (-σ)‖^2 = ‖v‖^2 + ‖w‖^2 := by
  have hn : ((-σ : Sphere) : V) = -(σ : V) := rfl
  simp only [post, hn, smul_neg, ← sub_eq_add_neg]
  constructor
  · module
  · rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, sphere_unit,
      div_pow, div_pow, norm_sub_sq_real, norm_add_sq_real]
    ring

end Fisher
