-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Round
public import Fisher.Regular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

/-- Continuous differentiability of a representative near each sphere point. -/
def COne (g : Density) : Prop := ∀ x : Sphere, ContDiffAt ℝ 1 g x

variable {f g u : Density}

theorem Smooth.one (hg : Smooth g) : COne g := fun x => (hg x).of_le (by simp)

theorem COne.diff (hg : COne g) (x : Sphere) : DifferentiableAt ℝ g x :=
  (hg x).differentiableAt (by simp)

theorem COne.cont (hg : COne g) : Continuous (fun x : Sphere => g x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hg x).continuousAt.comp continuous_subtypeVal.continuousAt

theorem COne.cont_deriv (hu : COne u) :
    Continuous (fun x : Sphere => fderiv ℝ u x) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((hu x).continuousAt_fderiv (by simp)).comp continuous_subtypeVal.continuousAt

theorem COne.tan (hu : COne u) : Continuous (tangential u) := by
  have hc : Continuous (fun x : Sphere => gradient u x) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp hu.cont_deriv
  have hv : Continuous (fun x : Sphere => (x : V)) := continuous_subtypeVal
  have hi : Continuous (fun x : Sphere => ⟪gradient u x, (x : V)⟫) := hc.inner hv
  exact hc.sub (hi.smul hv)

theorem log_smooth (hf : PositiveSphere f) : Smooth (logD f) :=
  fun x => (hf.1 x).log (hf.2 x).ne'

theorem Smooth.grad (hg : Smooth g) (x : Sphere) : ContDiffAt ℝ ∞ (gradient g) x :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.contDiffAt.comp (x : V)
    ((hg x).fderiv_right (by simp))

theorem Smooth.laplacian (hg : Smooth g) : Continuous (fun x : Sphere => lap g x) := by
  have hc : Continuous (fun x : Sphere => gradient g x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hg.grad x).continuousAt.comp continuous_subtypeVal.continuousAt
  have hd : Continuous (fun x : Sphere => fderiv ℝ (gradient g) x) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((hg.grad x).continuousAt_fderiv (by simp)).comp continuous_subtypeVal.continuousAt
  have hv : Continuous (fun x : Sphere => (x : V)) := continuous_subtypeVal
  apply continuous_finsetSum
  intro i _
  have ht : Continuous (fun x : Sphere => tanProj x (east i)) := by
    unfold tanProj
    fun_prop
  exact ((hd.clm_apply ht).inner ht).sub ((hc.inner hv).mul (ht.inner ht))

theorem score_mul (hf : PositiveSphere f) (x : Sphere) :
    tangential f x = f x • logGrad f x := by
  have hd := ((hf.1 x).differentiableAt (by simp)).hasFDerivAt.log (hf.2 x).ne'
  have hh : gradient (logD f) x = (f x)⁻¹ • gradient f x := by
    apply (InnerProductSpace.toDual ℝ V).injective
    rw [map_smul, toDual_gradient, toDual_gradient]
    exact hd.fderiv
  change _ = _ • tangential (logD f) x
  simp only [tangential, hh, real_inner_smul_left, smul_sub, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ (hf.2 x).ne', one_mul, one_smul]

theorem int_sphere {E : Type*} [NormedAddCommGroup E] {u : Sphere → E}
    (hu : Continuous u) : Integrable u surf :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Green's formula on the unit sphere for a test function and a weight. -/
def Green (g u : Density) : Prop :=
  (∫ x : Sphere, lap g x * u x ∂surf) =
    -(∫ x : Sphere, ⟪tangential g x, tangential u x⟫ ∂surf)

end Fisher.Variation
