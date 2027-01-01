-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.HellLip

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

/-- The bounds are needed only on the range of the cosine. -/
structure Bounds (b : Kernel) (m M : ℝ) : Prop where
  continuous : ContinuousOn b (Icc (-1 : ℝ) 1)
  positive : 0 < m
  lower : ∀ c ∈ Icc (-1 : ℝ) 1, m ≤ b c
  upper : ∀ c ∈ Icc (-1 : ℝ) 1, b c ≤ M

variable {b : Kernel} {m M L : ℝ} {f : Sphere → ℝ} {g s : Sphere → V}

lemma Bounds.nonneg (hb : Bounds b m M) (p : Pair) : 0 ≤ b (cosine p) :=
  hb.positive.le.trans (hb.lower _ (cosine_mem p))

lemma Bounds.measurable (hb : Bounds b m M) :
    Measurable (fun p => b (cosine p)) := by
  have hc : Continuous cosine := by unfold cosine; fun_prop
  exact (hb.continuous.comp_continuous hc cosine_mem).measurable

lemma score_zero {x : Sphere} (hx : f x = 0) : score f g x = 0 := by simp [score, hx]

lemma weakK_of_not_sobolev (hf : ¬ ∃ g, Sobolev (fun x => Real.sqrt (f x)) g) :
    weakK b f = ⊤ := by simp [weakK, hf]

lemma ae_fst {P : Sphere → Prop} (h : ∀ᵐ x ∂surf, P x) :
    ∀ᵐ p ∂pairMeasure, P p.1 := Measure.quasiMeasurePreserving_fst.ae h

lemma ae_snd {P : Sphere → Prop} (h : ∀ᵐ x ∂surf, P x) :
    ∀ᵐ p ∂pairMeasure, P p.2 := Measure.quasiMeasurePreserving_snd.ae h

lemma curvature_measurable (hb : Bounds b m M) (hf : AEMeasurable f surf)
    (hs : AEMeasurable s surf) : AEMeasurable (curvature b f s) pairMeasure := by
  have h₁ : AEMeasurable (fun p : Pair => s p.1) pairMeasure := hs.comp_fst
  have h₂ : AEMeasurable (fun p : Pair => s p.2) pairMeasure := hs.comp_snd
  have h₃ : AEMeasurable (fun p : Pair => f p.1) pairMeasure := hf.comp_fst
  have h₄ : AEMeasurable (fun p : Pair => b (cosine p)) pairMeasure :=
    hb.measurable.aemeasurable
  have h₅ : AEMeasurable (fun p : Pair => (p.1 : V)) pairMeasure :=
    (continuous_subtypeVal.comp continuous_fst).measurable.aemeasurable
  have h₆ : AEMeasurable (fun p : Pair => (p.2 : V)) pairMeasure :=
    (continuous_subtypeVal.comp continuous_snd).measurable.aemeasurable
  have ht : AEMeasurable (fun p : Pair => transport p.2 p.1 (s p.2)) pairMeasure :=
    ((h₆.inner (𝕜 := ℝ) h₅).smul h₂).sub ((h₅.inner (𝕜 := ℝ) h₂).smul h₆)
  have hc : AEMeasurable (fun p : Pair => cost p.2 p.1 (s p.2) (s p.1)) pairMeasure :=
    ((h₂.norm.pow_const 2).add (h₁.norm.pow_const 2)).sub
      (aemeasurable_const.mul (h₁.inner ht))
  exact ((hc.mul h₃).div_const 2).mul h₄

lemma hellinger_measurable (hb : Bounds b m M) (hf : AEMeasurable f surf) :
    AEMeasurable (hellinger b f) pairMeasure :=
  (((hf.comp_snd.sub hf.comp_fst).pow_const 2).div (hf.comp_snd.add hf.comp_fst)).mul
    hb.measurable.aemeasurable

/-- Apply nonnegativity with the second vector doubled, and then negated. -/
lemma cost_bounds (u v x y : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hy : ⟪y,v⟫ = 0) :
    ‖x‖^2 / 2 - ‖y‖^2 ≤ cost u v x y ∧ cost u v x y ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  have h₁ := cost_nonneg u v x ((2 : ℝ) • y) hu hv (by simp [real_inner_smul_left, hy])
  have h₂ := cost_nonneg u v x (-y) hu hv (by simp [hy])
  simp only [cost, inner_neg_left, norm_neg, real_inner_smul_left,
    norm_smul, Real.norm_ofNat] at h₁ h₂
  unfold cost
  constructor <;> linarith only [h₁, h₂]

lemma score_measurable (hf : AEMeasurable f surf) (hg : AEMeasurable g surf) :
    AEMeasurable (score f g) surf := by
  unfold score
  fun_prop

lemma score_tangent (f : Sphere → ℝ) (hg : ∀ᵐ x ∂surf, ⟪g x, (x : V)⟫ = 0) :
    ∀ᵐ x ∂surf, ⟪score f g x, (x : V)⟫ = 0 := by
  filter_upwards [hg] with x hx
  simp [score, real_inner_smul_left, hx]

/-- A single integrable section based at a point of positive density
controls the unweighted score on the entire sphere. -/
theorem score_memLp (hb : Bounds b m M) (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f)
    (hg : Sobolev (fun x => Real.sqrt (f x)) g) (hk : K b f (score f g) ≠ ⊤) :
    MemLp (score f g) 2 surf := by
  let S := score f g
  have hs : AEMeasurable S surf := score_measurable hf.aemeasurable hg.grad.aemeasurable
  have ht := score_tangent f hg.tangent
  have hnn : 0 ≤ᵐ[pairMeasure] curvature b f S := by
    filter_upwards [ae_fst hn, ae_fst ht] with p hp hpt
    exact mul_nonneg (div_nonneg (mul_nonneg (cost_nonneg _ _ _ _
      (sphere_unit _) (sphere_unit _) hpt) hp) (by norm_num)) (hb.nonneg p)
  have hi : Integrable (curvature b f S) (surf.prod surf) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (curvature_measurable hb hf.aemeasurable hs).aestronglyMeasurable hnn).mp hk
  by_cases hz : f =ᵐ[surf] 0
  · refine MemLp.ae_eq ?_ (MemLp.zero : MemLp (0 : Sphere → V) 2 surf)
    filter_upwards [hz] with x hx
    exact (score_zero hx).symm
  obtain ⟨x, hx, hxt, hxi⟩ : ∃ x, 0 < f x ∧ ⟪S x, (x : V)⟫ = 0 ∧
      Integrable (fun y => curvature b f S (x, y)) surf := by
    by_contra! h
    apply hz
    filter_upwards [hn, ht, hi.prod_right_ae] with x hx hxt hxi
    exact le_antisymm (le_of_not_gt fun hpos => h x hpos hxt hxi) hx
  apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
  refine ((hxi.const_mul (4 / (f x * m))).add (integrable_const (2 * ‖S x‖^2))).mono'
    (hs.norm.pow_const 2).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro y
  have h₁ := (cost_bounds y x (S y) (S x) (sphere_unit _) (sphere_unit _) hxt).1
  have hc := cost_nonneg y x (S y) (S x) (sphere_unit _) (sphere_unit _) hxt
  have h₂ := mul_le_mul_of_nonneg_left (hb.lower _ (cosine_mem (x, y))) hc
  change ‖‖S y‖^2‖ ≤ 4 / (f x * m) * curvature b f S (x, y) + 2 * ‖S x‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [curvature]
  have hm := hb.positive
  field_simp
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ hm.le]

end Fisher.WeakSphere
