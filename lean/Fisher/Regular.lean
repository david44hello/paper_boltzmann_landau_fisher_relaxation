-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

private lemma continuous_sphere_density {f : Density} (hf : PositiveSphere f) :
    Continuous (fun x : Sphere => f x) := by
  have hv : Continuous (fun x : Sphere => (x : V)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (hf.1 x).continuousAt.comp hv.continuousAt

theorem positiveSphere_gradient {f : Density} (hf : PositiveSphere f) :
    Continuous (logGrad f) := by
  let g : Density := fun v => Real.log (f v)
  have hv : Continuous (fun x : Sphere => (x : V)) := by fun_prop
  have hd : Continuous (fun x : Sphere => fderiv ℝ g (x : V)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hlog : ContDiffAt ℝ ∞ g (x : V) :=
      (hf.1 x).log (hf.2 x).ne'
    exact (hlog.continuousAt_fderiv (by simp)).comp hv.continuousAt
  have hg : Continuous (fun x : Sphere => gradient g (x : V)) := by
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp hd
  have hi : Continuous (fun x : Sphere => ⟪gradient g (x : V), (x : V)⟫) :=
    hg.inner hv
  exact hg.sub (hi.smul hv)

private lemma continuous_cost {X : Type*} [TopologicalSpace X]
    {u v x y : X → V} (hu : Continuous u) (hv : Continuous v)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => cost (u p) (v p) (x p) (y p)) := by
  unfold cost transport
  fun_prop

private lemma integrable_sphere_continuous {g : Sphere → ℝ}
    (hg : Continuous g) : Integrable g surf := by
  letI : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  exact integrableOn_univ.mp
    (hg.continuousOn.integrableOn_compact isCompact_univ)

theorem sphere_integrable {f : Density} (hf : PositiveSphere f) :
    Integrable (fun x : Sphere => ‖logGrad f x‖^2 * f x) surf ∧
    Integrable (fun x : Sphere => (‖logGrad f x‖^2)^2 * f x) surf ∧
    Continuous (jumpCost f) ∧ Continuous (hellCost f) := by
  have hc := continuous_sphere_density hf
  have hg := positiveSphere_gradient hf
  have hv : Continuous (fun x : Sphere => (x : V)) := by fun_prop
  have h₁ : Continuous (fun p : Pair => f p.1) :=
    hc.comp continuous_fst
  have h₂ : Continuous (fun p : Pair => f p.2) :=
    hc.comp continuous_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integrable_sphere_continuous ((hg.norm.pow 2).mul hc)
  · exact integrable_sphere_continuous (((hg.norm.pow 2).pow 2).mul hc)
  · have hcost : Continuous (fun p : Pair =>
        cost p.2 p.1 (logGrad f p.2) (logGrad f p.1)) :=
      continuous_cost (hv.comp continuous_snd) (hv.comp continuous_fst)
        (hg.comp continuous_snd) (hg.comp continuous_fst)
    exact (hcost.mul h₁).div_const 2
  · exact ((h₂.sub h₁).pow 2).div (h₂.add h₁)
      (fun p => (add_pos (hf.2 p.2) (hf.2 p.1)).ne')

end Fisher
