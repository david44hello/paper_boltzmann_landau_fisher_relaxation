-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.PhysicalRange
public import Fisher.HeatModes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Scatter
variable {p δ : ℝ} {b : Kernel}

theorem continuous_pair (hb : ContinuousOn b (Icc (-1:ℝ) 1)) : PairAdmissible b := by
  intro f hf _
  have hc : Continuous cosine := by unfold cosine; fun_prop
  have hk : Continuous (fun p => b (cosine p)) := hb.comp_continuous hc cosine_mem
  obtain ⟨_,_,hg,hh⟩ := sphere_integrable hf
  exact ⟨(hg.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (hh.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem symm_angular (hb : AngularKernel b) : AngularKernel (symm b) := by
  have hr : IntegrableOn (fun t => (1-t^2)*b (-t)) (Icc (-1:ℝ) 1) := by
    have h := hb.2.2.comp_neg
    simpa [neg_sq] using h
  refine ⟨(hb.1.add (hb.1.comp measurable_neg)).div_const _, ?_, ?_⟩
  · intro c hc
    exact div_nonneg (add_nonneg (hb.2.1 c hc) (hb.2.1 (-c)
      ⟨by linarith [hc.2],by linarith [hc.1]⟩)) (by norm_num)
  · refine ((hb.2.2.add hr).div_const 2).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply,symm]
    ring

theorem ratio_bounds (hp : 1 < p) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    let r := symm (collisionKernel p) c / symm (sinePower (Scatter.s p)) c
    cLower p ≤ r ∧ r ≤ cUpper p := by
  have hn : -c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hpos : 0 < symm (sinePower (Scatter.s p)) c :=
    div_pos (add_pos (powerKernel_pos hc.2) (powerKernel_pos hn.2)) (by norm_num)
  have he : symm (collisionKernel p) c = evenPart (angularKernel p) c := by
    rw [symm,physical_open hp hc,physical_open hp hn]
    rfl
  dsimp only
  rw [le_div_iff₀ hpos,div_le_iff₀ hpos,he]
  exact even_comparison hp hc

theorem ratio_angular (hp : 1 < p) (hg : AngularKernel (truncated (Scatter.s p) δ)) :
    AngularKernel (ratioCut p δ) := by
  have hk := symm_angular (kernel_angular hp)
  have hs := symm_angular (sine_kernel (Scatter.s_pos hp.le) (s_lt_one_of_one_lt hp))
  have hc := symm_angular hg
  refine angular_dominated hc ((hk.1.div hs.1).mul hc.1) ?_ (C := cUpper p) ?_
  · intro c h
    exact mul_nonneg (div_nonneg (hk.2.1 _ h) (hs.2.1 _ h)) (hc.2.1 _ h)
  · intro c h
    exact mul_le_mul_of_nonneg_right (ratio_bounds hp h).2 (hc.2.1 _ (Ioo_subset_Icc_self h))

theorem ratio_certificate (hp : 1 < p) (hp' : p ≤ 4/3) (hd : 0 < δ)
    (hg : AngularKernel (truncated (Scatter.s p) δ))
    (hcert : Certified (truncated (Scatter.s p) δ) (lambdaCut (Scatter.s p) δ)) :
    Certified (ratioCut p δ) (scatteringRatio (Scatter.s p) * lambdaCut (Scatter.s p) δ) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have hL := ((cutoff_spec hs hs1 (bernstein_exact hs hs1)).1 δ hd.le).2.2
  have hc := symm_angular hg
  rw [show scatteringRatio (Scatter.s p) = cLower p / cUpper p from
    (comparison_ratio hp (by linarith)).symm]
  apply hcert.symmetrize.compare (ratio_angular hp hg).pairAdmissible
    (cLower_pos hp).le (cUpper_pos hp) (by linarith)
  · filter_upwards [off_poles] with z hz
    exact mul_le_mul_of_nonneg_right (ratio_bounds hp hz).1 (hc.2.1 _ (cosine_mem z))
  · filter_upwards [off_poles] with z hz
    exact mul_le_mul_of_nonneg_right (ratio_bounds hp hz).2 (hc.2.1 _ (cosine_mem z))

theorem unsym_bridge (hp : 1 < p) (hp' : p ≤ 4/3)
    (hg : CutoffFamily p (truncated (Scatter.s p)))
    (ha : ∀ u > 0, AngularKernel (truncated (Scatter.s p) u))
    (hk : ∀ u > 0, Certified (truncated (Scatter.s p) u) (lambdaCut (Scatter.s p) u)) :
    let g := truncated (Scatter.s p)
    ∃ d : ℕ → ℝ, CutoffSchedule p g (lambdaCut (Scatter.s p)) (lambdaZero (Scatter.s p)) d ∧
      CutoffProperties p g d (fun k => cutoff p g (d k)) ∧
      ∀ k, Certified (cutoff p g (d k)) (99/98 * ((1-4*Scatter.s p)^2 / 4)) := by
  apply unsym_cutoffs hp hp' hg hk
  · exact fun _ hu => continuous_pair (continuousOn_cutoff hp hg hu)
  · intro u hu c h
    have hn := (ha u hu).2.1 c h
    exact (mul_nonneg (cLower_pos hp).le hn).trans (cutoff_comparison hp hg hu h hn).1

end Fisher
