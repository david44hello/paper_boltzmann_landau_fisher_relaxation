-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

def tracelessNorm (f : Density) (x : V) : ℝ :=
  ∑ i, ∑ j, (Hess f x i j -
    lap f x / 2 * ⟪tanProj x (east i), tanProj x (east j)⟫)^2

def weighted (f g : Density) : ℝ := ∫ x : Sphere, g x * f x ∂surf

def hessianTerm (f : Density) := weighted f (hessNorm (logD f))
def traceFreeTerm (f : Density) := weighted f (tracelessNorm (logD f))
def quartic (f : Density) := weighted f (fun x => (qGrad (logD f) x)^2)
def rootEnergy (f : Density) : ℝ := ∫ x : Sphere, qGrad (rootD f) x ∂surf
def gammaTwo (f : Density) : ℝ :=
  weighted f (fun x => hessNorm (logD f) x + qGrad (logD f) x)

def lap2 (f : Density) := weighted f (fun x => (lap (logD f) x)^2)
def mixed (f : Density) := weighted f (fun x => lap (logD f) x * qGrad (logD f) x)

def paired (f g h : Density) : ℝ :=
  ∫ x : Sphere, ⟪tangential g x, tangential h x⟫ * f x ∂surf

/-- Standard spherical calculus identities used at one positive test function.
The Bochner formula uses Ricci tensor equal to the metric. -/
structure RoundCalculus (f : Density) : Prop where
  bochner : 1/2 * weighted f (lap (qGrad (logD f))) =
    gammaTwo f + paired f (logD f) (lap (logD f))
  lap_ibp : weighted f (lap (qGrad (logD f))) = mixed f + quartic f
  grad_ibp : paired f (logD f) (lap (logD f)) = -(lap2 f + mixed f)
  chain : squareLap (rootD f) = lap2 f/4 + mixed f/4 + quartic f/16
  split : gammaTwo f = hessianTerm f + sFisher f
  trace : hessianTerm f = traceFreeTerm f + lap2 f/2
  root : 4 * rootEnergy f = sFisher f
  evenGap : EvenSphere f → 6 * rootEnergy f ≤ squareLap (rootD f)

theorem traceFree_nonneg {f : Density} (hf : PositiveSphere f) : 0 ≤ traceFreeTerm f :=
  integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (hf.2 x).le

/-- Lemma 3.1. The identity does not need parity. -/
theorem local_identity {f : Density} (h : RoundCalculus f) :
    gammaTwo f = 3 * squareLap (rootD f) + sFisher f / 2 +
      traceFreeTerm f / 2 + quartic f / 16 := by
  linarith only [h.bochner, h.lap_ibp, h.grad_ibp, h.chain, h.split, h.trace]

theorem local_bound {f : Density} (hf : PositiveSphere f) (he : EvenSphere f)
    (h : RoundCalculus f) :
    5 * sFisher f + quartic f / 16 ≤ gammaTwo f := by
  linarith only [local_identity h, h.root, h.evenGap he, traceFree_nonneg hf]

/-- Weighted scalar variance bound, by integrating a square around the exact mean. -/
theorem quartic_lower {f : Density} (hf : PositiveSphere f)
    (hi : Integrable (fun x : Sphere => qGrad (logD f) x * f x) surf)
    (hq : Integrable (fun x : Sphere => (qGrad (logD f) x)^2 * f x) surf) :
    sFisher f ^ 2 / sMass f ≤ quartic f := by
  let m := sFisher f / sMass f
  have hm := sMass_positive hf
  have hf' : Integrable (fun x : Sphere => f x) surf := by
    exact (show Continuous (fun x : Sphere => f x) from
      continuous_iff_continuousAt.mpr fun x =>
        (hf.1 x).continuousAt.comp continuous_subtypeVal.continuousAt).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hvar : 0 ≤ ∫ x : Sphere, ((qGrad (logD f) x)^2 * f x -
      2*m * (qGrad (logD f) x * f x) + m^2 * f x) ∂surf := by
    refine integral_nonneg fun x => ?_
    simp only [Pi.zero_apply]
    nlinarith only [mul_nonneg (sq_nonneg (qGrad (logD f) x - m)) (hf.2 x).le]
  have ih : Integrable (fun x : Sphere => (qGrad (logD f) x)^2 * f x -
      2*m * (qGrad (logD f) x * f x)) surf := hq.sub (hi.const_mul (2*m))
  rw [integral_add ih (hf'.const_mul (m^2)), integral_sub hq (hi.const_mul (2*m)),
    integral_const_mul, integral_const_mul] at hvar
  change 0 ≤ quartic f - 2*m * sFisher f + m^2 * sMass f at hvar
  dsimp [m] at hvar
  field_simp at hvar ⊢
  linarith

end Fisher
