-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Covariance
public import Fisher.CovGap
public import Fisher.SpectralContour
public import Fisher.Physical
public import Fisher.OffPoles
public import Fisher.ScatterCut

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Covariance

/-- Lemma 5.1. Spectral gap and coercivity without any assumption on entropy,
eigenvalues or strength of dissipation. -/
theorem exact_coercivity {f : Density} {g : V → V} (hf : Normalized f)
    (hg : RootGrad f g) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    2 / Real.sqrt 3 * Real.exp (-entropy f) ≤ 3 - eigenvalues f 2 ∧
    ENNReal.ofReal ((3 - eigenvalues f 2) * relativeInfo f g) ≤
      dissipation (velocityLaw f) (rootScore f g) ∧
    ENNReal.ofReal (2 / Real.sqrt 3 * Real.exp (-entropy f) * relativeInfo f g) ≤
      dissipation (velocityLaw f) (rootScore f g) := by
  have h := covariance_gap (eigenvalues_pos hf hg 0).le (eigenvalues_pos hf hg 1).le
    (eigenvalues_pos hf hg 2).le (eigenvalues_sum hf) (covariance_determinant_bound hf hg)
  exact ⟨h.2.2.2.1, covariance_coercivity hf hg h₄, covariance_entropy_coercivity hf hg h₄ h.2.2.2.1⟩

theorem stieltjes_exact {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : StieltjesFormula s :=
  fun _ ha => ⟨Spectral.stieltjes_integrable hs hs1 ha, Spectral.psi_stieltjes hs hs1 ha⟩

/-- Theorem 3.4(b), Bernstein integral on the full nonnegative axis. -/
theorem bernstein_exact {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : BernsteinFormula s :=
  bernstein hs hs1 (stieltjes_exact hs hs1)

theorem spectral_ratio_exact {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    3 < rationalLower s ∧ rationalLower s ≤ lambdaZero s :=
  symbol_rational hs hs1 (bernstein_exact hs hs1) (fun _ ht => (omega_pos hs hs1 ht).le)

/-- Purely numerical part of the very-soft physical inequality, including
the actual Gamma ratio. -/
theorem physical_ratio_exact {s : ℝ} (hs : 3/4 ≤ s) (hs1 : s < 1) :
    (25/24) * ((1-4*s)^2/4) ≤ scatteringRatio s * lambdaZero s ∧
    (1-4*s)^2/4 < (25/24) * ((1-4*s)^2/4) :=
  physical_margin hs hs1.le (spectral_ratio_exact (by linarith) hs1).2

end Fisher
