-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Spectral
public import Fisher.HeatWeight
public import Fisher.Concavity
public import Fisher.SpectrumRat
public import Fisher.HeatSphere
public import Fisher.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

def LaplaceFinite (s : ℝ) : Prop :=
  ∀ t > 0, IntegrableOn (fun r => Spectral.rho s r * Real.exp (-r*t)) (Ioi (1/4))

theorem weight_lower {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hi : LaplaceFinite s)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    1/1700*t^(-1-s) ≤ omegaWeight s t := by
  refine laplace_lower hs hs1 ht.1 ht.2 _ (fun _ hr => (Spectral.rho_pos hs hs1 hr).le)
    ?_ (hi t ht.1)
  intro r hr
  simpa only [one_div, one_mul, mul_comm, div_eq_mul_inv] using Spectral.rho_lower hs hs1 hr

/-- The Stieltjes transform on the positive real axis. -/
def StieltjesFormula (s : ℝ) : Prop :=
  ∀ z > 0, IntegrableOn (fun r => z/(r*(z+r))*Spectral.rho s r) (Ioi (1/4)) ∧
    Spectral.psi s z = ∫ r in Ioi (1/4:ℝ), z/(r*(z+r))*Spectral.rho s r

def BernsteinFormula (s : ℝ) : Prop :=
  ∀ z ≥ 0, IntegrableOn (fun t => (1 - Real.exp (-t*z))*omegaWeight s t) (Ioi 0) ∧
    Spectral.psi s z = partialSymbol s 0 z

theorem symbol_concave {s : ℝ} (hb : BernsteinFormula s)
    (hw : ∀ t > 0, 0 ≤ omegaWeight s t) :
    ConcaveOn ℝ (Ici 0) (Spectral.psi s) := by
  have hc := heat_concave _ hw (fun z hz => (hb z hz).1)
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb' hsum
  have hz : 0 ≤ a • x + b • y := (convex_Ici (0:ℝ)) hx hy ha hb' hsum
  rw [(hb x hx).2, (hb y hy).2, (hb _ hz).2]
  exact hc.2 hx hy ha hb' hsum

theorem symbol_rational {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hb : BernsteinFormula s) (hw : ∀ t > 0, 0 ≤ omegaWeight s t) :
    3 < rationalLower s ∧ rationalLower s ≤ 3*Spectral.psi s 10 / Spectral.psi s 6 :=
  spectral_rational hs hs1 _ (Spectral.psi_six hs hs1) (Spectral.psi_twelve hs hs1)
    (symbol_concave hb hw)

end Fisher
