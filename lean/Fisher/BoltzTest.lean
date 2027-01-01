-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestBound
public import Fisher.BoltzTestPower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

theorem hessianSup_le {ψ : Density} {K : ℝ} (h : ∀ v, ‖fderiv ℝ (fderiv ℝ ψ) v‖ ≤ K) :
    hessianSup ψ ≤ K := by
  apply ciSup_le
  intro v
  rw [show (2:ℕ) = 1+1 by decide, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  exact h v

theorem rate_integrable {γ T : ℝ} {b : Kernel} {f : Flow}
    (hγ : -3 < γ) (hγ' : γ ≤ 0) (hb : AngularKernel b)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Integrable (fun z : V × V => ‖z.1-z.2‖ ^ γ * A b ψ z * f t z.1 * f t z.2) := by
  have hp := h.positive t ht
  have hm := (h.smooth t ht).continuous.measurable
  exact integrand_integrable hb hs hc hp hm
    (collision_weight_integrable (by norm_num) hγ (hγ'.trans zero_le_one) (hd 0).1 ht hm hp)

/-- Theorem 6.2(b), Boltzmann pairing bound at a single time. The same
constant works for any family with angular second moments at most B. -/
theorem rate_bound {γ T B : ℝ} {b : Kernel} {f : Flow}
    (hγ : -3 < γ) (hγ' : γ ≤ 0) (hb : AngularKernel b) (hB : B₂ b ≤ B)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hn : Normalized (f t))
    (hE : Integrable (entropyIntegrand γ b (f t)) eventMeasure) :
    |R γ b f ψ t| ≤
      (1 + 25 * B) * hessianSup ψ * (Real.sqrt (dissipation γ b (f t)) + 1) := by
  have hp := h.positive t ht
  have hm := (h.smooth t ht).continuous.measurable
  exact static_bound hγ hγ' hb hB hs hc hp hm hn
    (collision_weight_integrable (by norm_num) hγ (hγ'.trans zero_le_one) (hd 0).1 ht hm hp) hE

end Fisher.BoltzTest
