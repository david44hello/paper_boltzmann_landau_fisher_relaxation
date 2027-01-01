-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Symbols
public import Fisher.Scatter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Heat assumptions used in transferring the explicit symbol to the angular problem. -/
structure SineInputs (s : ℝ) : Prop where
  stieltjes : StieltjesFormula s
  representation : Represents heatKernel (omegaWeight s) 0 (sinePower s)
  heat : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f
  finite : PairAdmissible (sinePower s)
  spectrum : BoundedSpectrum (sinePower s)

variable {s p : ℝ}

theorem SineInputs.spectral (h : SineInputs s) (hs : 0 < s) (hs1 : s < 1) :
    Certified (sinePower s) (lambdaZero s) ∧
    rationalLower s ≤ lambdaZero s ∧ 3 < rationalLower s :=
  sine_spectral hs hs1 (bernstein hs hs1 h.stieltjes) h.representation
    h.heat h.finite h.spectrum

theorem SineInputs.strong (h : SineInputs s) (hs : 0 < s) (hs1 : s < 1)
    {f : Density} (hf : PositiveSphere f) (he : EvenSphere f) {θ : ℝ}
    (hθ : 0 < θ) (hθs : θ ≤ s) :
    strongConstant s θ * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f ∧
    uniformConstant s * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f :=
  angular_strong hs hs1 hθ hθs hf (h.heat f hf he) (h.finite f hf he)
    h.representation (weight_finite hs hs1)

open Scatter

theorem s_lt_one_of_one_lt (hp : 1 < p) : Scatter.s p < 1 :=
  (div_lt_one (by linarith : 0 < p)).mpr hp

theorem scat_positive (hp : 1 < p) : 0 < cLower p ∧ 0 < cUpper p := by
  have hp0 : 0 < p := by linarith
  have hs := Scatter.s_pos hp.le
  unfold cLower cUpper
  split <;> constructor <;> positivity

/-- Physical comparison on the full very-soft range, including its strict margin.
The exponent p is q-1. -/
theorem physical_very_soft (hp : 1 < p) (hp' : p ≤ 4/3)
    (hpole : ∀ᵐ z ∂pairMeasure, cosine z ∈ Ioo (-1:ℝ) 1)
    (hc : PairAdmissible (angularKernel p)) (h : SineInputs (Scatter.s p)) :
    Certified (angularKernel p) (scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p)) ∧
    25/24 * ((1-4*Scatter.s p)^2/4) ≤ scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ∧
    (1-4*Scatter.s p)^2/4 < 25/24 * ((1-4*Scatter.s p)^2/4) := by
  have hs1 := s_lt_one_of_one_lt hp
  obtain ⟨cert,hL,-⟩ := h.spectral (Scatter.s_pos hp.le) hs1
  have hs : 3/4 ≤ Scatter.s p := by
    exact (le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  obtain ⟨ha,hA⟩ := scat_positive hp
  exact physical_soft hs hs1 ha hA (comparison_ratio hp (by linarith)) hL hc cert
    (hpole.mono fun _ hz => (cosine_comparison hp hz).1)
    (hpole.mono fun _ hz => (cosine_comparison hp hz).2)

theorem margin_eta {L γ : ℝ} (hg : 0 < γ^2)
    (hl : 25/24 * (γ^2/4) ≤ L) : 1/25 ≤ 1 - γ^2/(4*L) := by
  have hp : 0 < L := by linarith
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 4*L)]
  linarith

/-- The complementary range follows from the general spherical inequality. -/
theorem physical_other (hp : 4/3 < p)
    (hb : AngularKernel (angularKernel p)) (ha : PairAdmissible (angularKernel p))
    (hj : BoundedSpectrum (angularKernel p)) (hm : PolarMoments (angularKernel p)) :
    Certified (angularKernel p) 1 ∧ (1-4*Scatter.s p)^2 / 4 < 1 := by
  have hs : Scatter.s p < 3/4 := (div_lt_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  exact ⟨certified_one hb ha hj hm, physical_margin_easy (Scatter.s_pos (by linarith)) hs⟩

end Fisher
