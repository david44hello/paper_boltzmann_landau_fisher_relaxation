-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Sharp
public import Fisher.Curvature
public import Fisher.EvenGrad
public import Fisher.RoundMomentQuadratic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.AngularKernel

open RoundMoment

variable {b : Kernel}

/-- The normalized angular moment and its transverse component. -/
theorem polarMoments (hb : AngularKernel b) : PolarMoments b := by
  intro x y hy
  have ha : (fun z : Sphere => (1-⟪(z:V),(x:V)⟫^2) * b (cosine (x,z))) =
      fun z => radial b (x,z) := by
    funext z
    rw [real_inner_comm (x : V)]
    rfl
  dsimp only
  rw [ha]
  exact ⟨(radial_section hb x).1, transverse_integrable hb x hy,
    (radial_section hb x).2, transverse_integral hb x hy⟩

/-- The quadratic test detects every strictly positive angular moment. -/
theorem nontrivialJump (hb : AngularKernel b) (hB : 0 < B₂ b) : NontrivialJump b :=
  ⟨quadratic, quadratic_positive, quadratic_even, quadratic_jump_positive hb hB⟩

end Fisher.AngularKernel
