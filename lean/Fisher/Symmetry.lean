-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.EvenGrad

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
namespace Fisher

private lemma coe_sphere_neg (x : Sphere) :
    ((-x : Sphere) : V) = -(x : V) := rfl

private lemma antipode_twice (x : Sphere) : - -x = x := by
  apply Subtype.ext
  exact neg_neg (x : V)

private lemma cone_antipode (s : Set Sphere) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun x : Sphere => -x) ⁻¹' s) : Set V) =
      -(Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set V)) := by
  ext v
  change v ∈ Ioo (0 : ℝ) 1 •
      (Subtype.val '' ((fun x : Sphere => -x) ⁻¹' s) : Set V) ↔
    -v ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set V)
  constructor
  · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a, ha, ((-x : Sphere) : V), ⟨-x, hx, rfl⟩, ?_⟩
    exact smul_neg a (x : V)
  · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, h⟩
    refine ⟨a, ha, ((-x : Sphere) : V), ⟨-x, ?_, rfl⟩, ?_⟩
    · change - -x ∈ s
      rwa [antipode_twice]
    · change a • (x : V) = -v at h
      change a • (-(x : V)) = v
      rw [smul_neg, h, neg_neg]

private lemma measurable_antipode :
    Measurable (fun x : Sphere => -x) := by
  have h : Measurable (fun x : Sphere => -(x : V)) :=
    continuous_subtype_val.neg.measurable
  change Measurable (fun x : Sphere =>
    (⟨-(x : V), (-x : Sphere).property⟩ : Sphere))
  exact h.subtype_mk

open MeasureTheory.Measure in
private lemma sphere_measure_antipode (s : Set Sphere) (hs : MeasurableSet s) :
    (volume : Measure V).toSphere ((fun x : Sphere => -x) ⁻¹' s) =
      (volume : Measure V).toSphere s := by
  rw [Measure.toSphere_apply', Measure.toSphere_apply', cone_antipode, measure_neg] <;>
    first | exact measurable_antipode hs | exact hs

/-- The antipode preserves uniform probability. -/
theorem neg_surface : MeasurePreserving (fun x : Sphere => -x) surf surf := by
  refine ⟨measurable_antipode, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_antipode hs]
  unfold surf
  rw [Measure.smul_apply, Measure.smul_apply, sphere_measure_antipode s hs]

private def flipPair (p : Pair) : Pair := (p.1, -p.2)

private lemma flipPair_preserving :
    MeasurePreserving flipPair pairMeasure pairMeasure := by
  exact (MeasurePreserving.id surf).prod neg_surface

private lemma flipPair_involutive : Function.Involutive flipPair := by
  intro p
  change (p.1, - -p.2) = p
  rw [antipode_twice]

private lemma flipPair_embedding : MeasurableEmbedding flipPair := by
  let e : Pair ≃ᵐ Pair :=
    { toFun := flipPair
      invFun := flipPair
      left_inv := flipPair_involutive
      right_inv := flipPair_involutive
      measurable_toFun := flipPair_preserving.measurable
      measurable_invFun := flipPair_preserving.measurable }
  exact e.measurableEmbedding

private lemma cosine_flipPair (p : Pair) :
    cosine (flipPair p) = -cosine p := by
  simp only [cosine, flipPair, coe_sphere_neg, inner_neg_right]

private lemma cost_antipode (u v x y : V) :
    cost (-u) v (-x) y = cost u v x y := by
  simp only [cost, transport, norm_neg, inner_neg_left, inner_neg_right,
    neg_smul, smul_neg, neg_neg]

private lemma jumpCost_flipPair {f : Density} (hf : PositiveSphere f)
    (he : EvenSphere f) (p : Pair) :
    jumpCost f (flipPair p) = jumpCost f p := by
  simp only [jumpCost, flipPair, coe_sphere_neg, sphere_score_odd hf he,
    cost_antipode]

private lemma hellCost_flipPair {f : Density} (he : EvenSphere f) (p : Pair) :
    hellCost f (flipPair p) = hellCost f p := by
  simp only [hellCost, flipPair, coe_sphere_neg, he p.2]

private lemma pairCost_symm_eq {g : Pair → ℝ} (b : Kernel)
    (hg : ∀ p, g (flipPair p) = g p) :
    pairCost g (symm b) = fun p =>
      (2 : ℝ)⁻¹ * (pairCost g b p + pairCost g b (flipPair p)) := by
  funext p
  simp only [pairCost, symm, hg, cosine_flipPair]
  ring

private lemma pairCost_symm_integral {g : Pair → ℝ} {b : Kernel}
    (hg : ∀ p, g (flipPair p) = g p)
    (hi : Integrable (pairCost g b) pairMeasure) :
    Integrable (pairCost g (symm b)) pairMeasure ∧
      (∫ p, pairCost g (symm b) p ∂pairMeasure) =
        ∫ p, pairCost g b p ∂pairMeasure := by
  have hi' : Integrable (fun p => pairCost g b (flipPair p)) pairMeasure := by
    have hmap : Integrable (pairCost g b) (Measure.map flipPair pairMeasure) := by
      rw [flipPair_preserving.map_eq]
      exact hi
    exact (integrable_map_measure hmap.aestronglyMeasurable
      flipPair_preserving.measurable.aemeasurable).mp hmap
  have hint : (∫ p, pairCost g b (flipPair p) ∂pairMeasure) =
      ∫ p, pairCost g b p ∂pairMeasure :=
    flipPair_preserving.integral_comp flipPair_embedding (pairCost g b)
  rw [pairCost_symm_eq b hg]
  constructor
  · exact (hi.add hi').const_mul _
  · rw [integral_const_mul, integral_add hi hi', hint]
    ring

theorem even_pair {f : Density} {b : Kernel} (hf : PositiveSphere f)
    (he : EvenSphere f) (hi : FinitePair b f) :
    FinitePair (symm b) f ∧ jumpK (symm b) f = jumpK b f ∧
    jumpH (symm b) f = jumpH b f := by
  obtain ⟨hk, ek⟩ :=
    pairCost_symm_integral (jumpCost_flipPair hf he) hi.curvature
  obtain ⟨hh, eh⟩ :=
    pairCost_symm_integral (hellCost_flipPair he) hi.hellinger
  exact ⟨⟨hk, hh⟩, ek, eh⟩

end Fisher
