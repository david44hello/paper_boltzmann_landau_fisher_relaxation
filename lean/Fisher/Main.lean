-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.LandauRelaxation
public import Fisher.RoughData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher


open Holder RoughInfo

/-- Theorem 4.1. Heat dissipation on the sphere with positive even data. -/
theorem Main.angular_theorem {f : Density} (e : HeatExistence) {s θ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f) : Superlinear s θ f :=
  Fisher.angular_theorem sphere_facts e hs hs1 hθ hθs hf he

/-- Theorem 5.2(b). Integrated Landau inequality from positive-time hypotheses. -/
theorem Main.landau_ode {γ θ T H : ℝ} {f : Flow} (hγ : γ ∈ Icc (-3:ℝ) 1)
    (h : PositiveTime .landau γ T H f) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < landauKappa H γ ∧ ClosedDecay f T γ (landauKappa H γ) θ :=
  Fisher.landau_ode hγ sphere_facts h hθ hθ1

/-- Theorem 6.2(b). Weak Landau existence under the classical Cauchy inputs. -/
theorem Main.landau_creation_weak {γ : ℝ} (hc : LandauTheory)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (H : ℝ) :
    ∃ K > 0, ∀ g : Density, RoughData g (initialOrder γ 1) H →
      ∃ F u G, LandauSolution γ H K g F u G :=
  Fisher.landau_creation_weak sphere_facts hc hγ H

/-- Theorem 6.4(a). Polynomial estimate on the constructed Landau path.
For γ < 0 the decay exponent is positive only when q > 2−γ. -/
theorem Main.landau_rough_polynomial {γ q : ℝ} (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hq : initialOrder γ 1 ≤ q) (H : ℝ) :
    ∃ C > 0, ∀ {K g F u G}, LandauSolution γ H K g F u G →
      FiniteMoment q g → ∀ t ≥ 1, relativeInfo (u t) (G t) ≤
        C * (1 + weightMoment q g) * decayRate γ q t :=
  Fisher.landau_rough_polynomial sphere_facts hγ hq H

/-- Theorem 6.4(b). Automatic Landau bound assuming the global moment estimates. -/
theorem Main.landau_rough_automatic {γ β a : ℝ} (hc : CDHBounds)
    (hp : Automatic γ β) (ha : 0 < a) (H : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ {K g F u G}, LandauSolution γ H K g F u G →
      FiniteExponential β a g → ∃ E ≥ 1, (∀ n, Decay.ExpEnvelope (F n) β (a/2) E) ∧
        ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) :=
  Fisher.landau_rough_automatic sphere_facts hc hp ha H

end Fisher
