-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

variable {b : Kernel} {m M L : ℝ} {f g : Sphere → ℝ}

lemma hellinger_nonneg (hb : Bounds b m M) (hn : 0 ≤ᵐ[surf] f) :
    0 ≤ᵐ[pairMeasure] hellinger b f := by
  filter_upwards [ae_fst hn, ae_snd hn] with p h₁ h₂
  exact mul_nonneg (div_nonneg (sq_nonneg _) (add_nonneg h₂ h₁)) (hb.nonneg p)

private lemma diff_le (hb : Bounds b m M) (hf : 0 ≤ᵐ[surf] f) (hg : 0 ≤ᵐ[surf] g) :
    ∀ᵐ p ∂pairMeasure, ‖hellinger b f p - hellinger b g p‖ ≤
      3 * M * (|f p.2 - g p.2| + |f p.1 - g p.1|) := by
  filter_upwards [ae_fst hf, ae_snd hf, ae_fst hg, ae_snd hg] with p h₁ h₂ h₃ h₄
  unfold hellinger
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb.nonneg p),
    mul_right_comm (3 : ℝ) M]
  exact mul_le_mul (hell_lipschitz h₂ h₁ h₄ h₃) (hb.upper _ (cosine_mem p))
    (hb.nonneg p) (by positivity)

lemma hellinger_integrable (hb : Bounds b m M) (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) :
    Integrable (hellinger b f) pairMeasure := by
  refine (((hf.abs.comp_snd surf).add (hf.abs.comp_fst surf)).const_mul (3 * M)).mono'
    (hellinger_measurable hb hf.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [diff_le hb hn (show 0 ≤ᵐ[surf] (0 : Sphere → ℝ) from EventuallyLE.rfl)]
    with p hp
  simpa [hellinger] using hp

theorem H_ne_top (hb : Bounds b m M) (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) :
    H b f ≠ ⊤ :=
  (lintegral_ofReal_ne_top_iff_integrable
    (hellinger_measurable hb hf.aemeasurable).aestronglyMeasurable
    (hellinger_nonneg hb hn)).mpr (hellinger_integrable hb hf hn)

lemma H_toReal (hb : Bounds b m M) (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) :
    (H b f).toReal = ∫ p, hellinger b f p ∂pairMeasure :=
  (integral_eq_lintegral_of_nonneg_ae (hellinger_nonneg hb hn)
    (hellinger_measurable hb hf.aemeasurable).aestronglyMeasurable).symm

/-- Quantitative L¹ continuity, including the diagonal at zero. -/
theorem H_lipschitz (hb : Bounds b m M)
    (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) (hg : Integrable g surf) (hp : 0 ≤ᵐ[surf] g) :
    |(H b f).toReal - (H b g).toReal| ≤ 6 * M * ∫ x, |f x - g x| ∂surf := by
  let d (x : Sphere) := |f x - g x|
  have hi : Integrable d surf := (hf.sub hg).abs
  rw [H_toReal hb hf hn, H_toReal hb hg hp, ← integral_sub (hellinger_integrable hb hf hn)
    (hellinger_integrable hb hg hp), ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le
    (((hi.comp_snd surf).add (hi.comp_fst surf)).const_mul (3*M)) (diff_le hb hn hp))
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (hi.comp_snd surf) (hi.comp_fst surf),
    integral_fun_snd d, integral_fun_fst d]
  simp only [probReal_univ, one_smul, d]
  exact le_of_eq (by ring)

/-- The same certificate bounds the relaxation along every sequence
of smooth positive even tests converging in L¹. -/
theorem bound_liminf (hb : Bounds b m M) (hc : Certified b L)
    (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) {φ : ℕ → Density}
    (hp : ∀ n, PositiveSphere (φ n)) (he : ∀ n, EvenSphere (φ n))
    (hl : Tendsto (fun n => ∫ x : Sphere, |φ n x - f x| ∂surf) atTop (𝓝 0)) :
    ENNReal.ofReal L * H b f ≤ liminf (fun n => jumpExtended b (φ n)) atTop := by
  let F (n : ℕ) (x : Sphere) := φ n x
  have hi (n : ℕ) : Integrable (F n) surf := by
    have hc' : Continuous (F n) := continuous_iff_continuousAt.mpr fun x =>
      ((hp n).1 x).continuousAt.comp continuous_subtypeVal.continuousAt
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn' (n : ℕ) : 0 ≤ᵐ[surf] F n := Eventually.of_forall fun x => ((hp n).2 x).le
  have hh : Tendsto (fun n => H b (F n)) atTop (𝓝 (H b f)) := by
    apply (ENNReal.tendsto_toReal_iff (fun n => H_ne_top hb (hi n) (hn' n))
      (H_ne_top hb hf hn)).mp
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun n => 6*M * ∫ x : Sphere, |φ n x - f x| ∂surf)
        atTop (𝓝 0) := by simpa using hl.const_mul (6*M)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    rw [Real.dist_eq]
    exact H_lipschitz hb (hi n) (hn' n) hf hn
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hh
    (Or.inr ENNReal.ofReal_ne_top)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => smooth_bound hb hc (hp n) (he n))

end Fisher.WeakSphere
