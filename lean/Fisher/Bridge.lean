-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Exact
public import Fisher.Superlinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Scatter

variable {s p δ : ℝ}

/-- Transfer of a lower bound to the symmetric average for even data. -/
theorem Certified.symmetrize {b : Kernel} {L : ℝ} (h : Certified b L) :
    Certified (symm b) L := by
  intro f hf he
  obtain ⟨hi,hb⟩ := h f hf he
  obtain ⟨hfin,hk,hh⟩ := even_pair hf he hi
  exact ⟨hfin, by rw [hk,hh]; exact hb⟩

/-- Degree two has eigenvalue 6, so the angular moment has multiplier 2/3. -/
def SecondMode (s δ : ℝ) : Prop :=
  B₂ (truncated s δ) = 2/3 * partialSymbol s δ 6

theorem cutoff_certificate (hs : 0 < s) (hs1 : s < 1)
    (hd : 0 < δ) (hb : AngularKernel (truncated s δ))
    (hm : SecondMode s δ) (hrep : Represents heatKernel (omegaWeight s) δ (truncated s δ))
    (ht : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f)
    (hi : PairAdmissible (truncated s δ)) (hj : BoundedSpectrum (truncated s δ)) :
    Certified (truncated s δ) (lambdaCut s δ) := by
  have hbern := bernstein_exact hs hs1
  obtain ⟨h6,h10,_⟩ := (cutoff_spec hs hs1 hbern).1 δ hd.le
  have hp : 0 < B₂ (truncated s δ) := by rw [show B₂ _ = _ from hm]; positivity
  have he : lambdaCut s δ = 4 * (partialSymbol s δ 10 / 2) / B₂ (truncated s δ) := by
    rw [lambdaCut, show B₂ _ = _ from hm]
    field_simp
    <;> ring
  rw [he]
  apply transfer_fisher (by linarith) hb hp hi hj
  intro f hf hfe
  exact heat_spectral_lower hf (ht f hf hfe) hrep (hi f hf hfe) hd.le hbern

theorem unsym_numeric (hp : 1 < p) (hp' : p ≤ 4/3)
    (hu : 99/100 * lambdaZero (Scatter.s p) ≤ lambdaCut (Scatter.s p) δ) :
    99/98 * ((1-4*Scatter.s p)^2 / 4) ≤
      cLower p / (49/48 * cUpper p) * lambdaCut (Scatter.s p) δ := by
  have h₁ := s_lt_one_of_one_lt hp
  have h₀ : 3/4 ≤ Scatter.s p :=
    (le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  have h := (physical_ratio_exact h₀ h₁).1
  have hf : 0 ≤ scatteringRatio (Scatter.s p) :=
    (show 0 ≤ 3/5*(Scatter.s p)^2 by positivity).trans (scatteringRatio_lower h₀)
  have hu' := mul_le_mul_of_nonneg_left hu hf
  rw [show cLower p / (49/48 * cUpper p) = 48/49 * scatteringRatio (Scatter.s p) by
    rw [show scatteringRatio (Scatter.s p) = cLower p / cUpper p from
      (comparison_ratio hp (by linarith)).symm]
    have hA := (scat_positive hp).2
    field_simp]
  linarith only [hu',h]

/-- Theorem 3.5(c) for smooth positive even functions. The uniform choice of
cutoff times makes all kernel requirements hold simultaneously. -/
theorem unsym_cutoffs (hp : 1 < p) (hp' : p ≤ 4/3)
    (hg : CutoffFamily p (truncated (Scatter.s p)))
    (hk : ∀ u > 0, Certified (truncated (Scatter.s p) u) (lambdaCut (Scatter.s p) u))
    (had : ∀ u > 0, PairAdmissible (cutoff p (truncated (Scatter.s p)) u))
    (hn : ∀ u > 0, ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ cutoff p (truncated (Scatter.s p)) u c) :
    let g := truncated (Scatter.s p)
    ∃ d : ℕ → ℝ, CutoffSchedule p g (lambdaCut (Scatter.s p)) (lambdaZero (Scatter.s p)) d ∧
      CutoffProperties p g d (fun k => cutoff p g (d k)) ∧
      ∀ k, Certified (cutoff p g (d k)) (99/98 * ((1-4*Scatter.s p)^2 / 4)) := by
  intro g
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have he := spectral_ratio_exact hs hs1
  have hl : 0 < lambdaZero (Scatter.s p) := by linarith [he.1,he.2]
  have hspec := cutoff_spec hs hs1 (bernstein_exact hs hs1)
  obtain ⟨d, hd, hprops⟩ := exists_cutoffs hp hg hl hspec.2
  refine ⟨d, hd, hprops, ?_⟩
  intro k
  have hk' := (hd.chosen k).pos
  have hδ := (hspec.1 (d k) hk'.le).2.2
  obtain ⟨ha,hA⟩ := scat_positive hp
  have hcert := (hk _ hk').compare (had _ hk') ha.le
    (mul_pos (by norm_num : (0:ℝ)<49/48) hA) (by linarith)
    (ae_of_all _ fun x => (hprops.comparison k _ (cosine_mem x)).1)
    (ae_of_all _ fun x => (hprops.comparison k _ (cosine_mem x)).2)
  exact hcert.weaken (hn _ hk') (unsym_numeric hp hp' (hd.chosen k).spectral)

end Fisher
