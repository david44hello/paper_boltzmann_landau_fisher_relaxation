-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Bridge
public import Fisher.RoundMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {b : Kernel} {f : Density} {p s θ : ℝ}

theorem finite_angular : FiniteAngular :=
  fun _ hb => hb.pairAdmissible

/-- Lemma 3.3(c), including the case where the curvature integral is infinite. -/
theorem curvature_extended (hf : PositiveSphere f) (hb : AngularKernel b) :
    ENNReal.ofReal (B₂ b / 4 * sFisher f) ≤ jumpExtended b f := by
  have hp : ∀ᵐ z ∂pairMeasure, 0 ≤ pairCost (jumpCost f) b z :=
    ae_of_all _ fun p => mul_nonneg (jumpCost_nonneg hf p) (hb.2.1 _ (cosine_mem p))
  by_cases hi : Integrable (pairCost (jumpCost f) b) pairMeasure
  · rw [jumpExtended, ← ofReal_integral_eq_lintegral_ofReal hi hp]
    exact ENNReal.ofReal_le_ofReal (curvature_lower hf hb hi hb.polarMoments)
  · have hm := (Sharp.measurable_pairCost hf hb.1).aestronglyMeasurable (μ := pairMeasure)
    have htop : jumpExtended b f = ⊤ := by
      by_contra h
      exact hi ⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (lt_top_iff_ne_top.mpr h)⟩
    rw [htop]
    exact le_top

theorem general_best (hb : AngularKernel b) (hB : 0 < B₂ b) (hj : BoundedSpectrum b) :
    1 ≤ best b ∧ Certified b (best b) := by
  have h := certified_one hb hb.pairAdmissible hj hb.polarMoments
  exact ⟨h.le_best zero_le_one (hb.nontrivialJump hB), certified_best zero_le_one h hb⟩

theorem transfer_best {k : ℝ} (hk : 0 ≤ k) (hb : AngularKernel b)
    (hB : 0 < B₂ b) (hj : BoundedSpectrum b)
    (hle : ∀ g, PositiveSphere g → EvenSphere g → k * sFisher g ≤ jumpK b g) :
    4*k / B₂ b ≤ best b :=
  (transfer_fisher hk hb hB hb.pairAdmissible hj hle).le_best
    (by positivity) (hb.nontrivialJump hB)

theorem sine_inputs (hs : 0 < s) (hs1 : s < 1)
    (hm : Subordination s)
    (ht : ∀ g, PositiveSphere g → EvenSphere g → HeatTheory g)
    (hj : BoundedSpectrum (sinePower s)) : SineInputs s :=
  ⟨stieltjes_exact hs hs1, hm.exactKernel, ht, (sine_kernel hs hs1).pairAdmissible, hj⟩

theorem sine_best (hs : 0 < s) (hs1 : s < 1)
    (hm : Subordination s)
    (ht : ∀ g, PositiveSphere g → EvenSphere g → HeatTheory g)
    (hj : BoundedSpectrum (sinePower s)) :
    lambdaZero s ≤ best (sinePower s) ∧ rationalLower s ≤ lambdaZero s ∧
    3 < rationalLower s := by
  obtain ⟨hl,hr,hr3⟩ := (sine_inputs hs hs1 hm ht hj).spectral hs hs1
  have hB : 0 < B₂ (sinePower s) := by
    rw [sine_moment hs hs1]
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  exact ⟨hl.le_best (by linarith) ((sine_kernel hs hs1).nontrivialJump hB), hr, hr3⟩

theorem spherical_dissipation (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f)
    (ht : HeatTheory f) (hm : Subordination s) (hc : ∀ δ > 0, AngularKernel (truncated s δ)) :
    Superlinear s θ f :=
  superlinear hs hs1 hθ hθs hf he ht hm finite_angular hc

end Fisher
