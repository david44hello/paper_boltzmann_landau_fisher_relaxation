-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

open scoped Pointwise

/-- The antipodal map preserves the normalized surface measure. -/
theorem surf_neg : MeasurePreserving Neg.neg surf surf := by
  refine ⟨measurable_neg, ?_⟩
  ext S hS
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' (Neg.neg ⁻¹' S)) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S) : Set V) := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨-σ, hσ, rfl⟩, smul_neg _ _⟩
    · rintro ⟨r, hr, _, ⟨σ, hσ, rfl⟩, he⟩
      refine ⟨r, hr, _, ⟨-σ, by simpa using hσ, rfl⟩, ?_⟩
      change r • (σ : V) = -z at he
      change r • -(σ : V) = z
      rw [smul_neg, he, neg_neg]
  rw [Measure.map_apply measurable_neg hS, surf, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (measurable_neg hS), Measure.toSphere_apply' _ hS,
    hc, Measure.measure_preimage_neg]

/-- Reflection of the second direction in a pair. -/
def reflect : Pair ≃ₜ Pair := (Homeomorph.refl Sphere).prodCongr (Homeomorph.neg Sphere)

theorem reflect_preserving : MeasurePreserving reflect pairMeasure pairMeasure :=
  (MeasurePreserving.id surf).prod surf_neg

theorem cosine_reflect (p : Pair) : cosine (reflect p) = -cosine p :=
  inner_neg_right _ _

private lemma normal_curve (x : Sphere) (v : V) :
    HasDerivAt (fun t : ℝ => normal ((x : V) + t • v)) (tanProj x v) 0 := by
  let u : ℝ → V := fun t => (x : V) + t • v
  have hu : HasDerivAt u v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (x : V)
  have hu0 : u 0 = (x : V) := by simp [u]
  have h0 : ‖u 0‖ = 1 := by rw [hu0, sphere_unit]
  have hn : HasDerivAt (fun t => ‖u t‖) ⟪v, (x : V)⟫ 0 := by
    have h := hu.norm_sq.sqrt (by simp [h0])
    simpa [Real.sqrt_sq, h0, hu0, real_inner_comm v (x : V)] using h
  have h := (hn.inv (by simp [h0])).smul hu
  change HasDerivAt (fun t => normal (u t)) (tanProj x v) 0
  simp only [Pi.inv_apply, sphere_unit, inv_one, one_smul, one_pow, div_one, hu0, neg_smul] at h
  rw [tanProj, sub_eq_add_neg]
  exact h

/-- Evenness is needed only on the sphere. Differentiate along a normalized line,
so no ambient parity condition is imposed on an extension of the density. -/
theorem logGrad_neg {f : Density} (hf : PositiveSphere f) (he : EvenSphere f) (x : Sphere) :
    logGrad f (-x) = -logGrad f x := by
  let g : Density := fun z => Real.log (f z)
  have hg (σ : Sphere) : DifferentiableAt ℝ g (σ : V) :=
    ((hf.1 σ).differentiableAt (by simp)).log (hf.2 σ).ne'
  have hs (z : V) : g (-(normal z)) = g (normal z) := by
    by_cases hz : z = 0
    · simp [hz, normal]
    have hu : ‖normal z‖ = 1 := by
      rw [normal, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    exact congrArg Real.log (he ⟨normal z, by simpa using hu⟩)
  apply ext_inner_right ℝ
  intro v
  let c : ℝ → V := fun t => normal ((x : V) + t • v)
  have hc : c 0 = (x : V) := by simp [c, normal]
  have h₁ := (hg x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (normal_curve x v) hc.symm
  have h₂ := (hg (-x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (normal_curve x v).neg
    (show ((-x : Sphere) : V) = -(c 0) from congrArg Neg.neg hc.symm)
  have heq : g ∘ (-c) = g ∘ c := funext fun t => hs _
  change HasDerivAt (g ∘ (-c)) _ _ at h₂
  rw [heq] at h₂
  have hd := h₂.unique h₁
  change ⟪tangential g (-x), v⟫ = ⟪-tangential g x, v⟫
  change fderiv ℝ g (-(x : V)) (-(tanProj x v)) = fderiv ℝ g (x : V) (tanProj x v) at hd
  simp only [tanProj, map_neg, map_sub, map_smul, smul_eq_mul] at hd
  simp only [tangential, show ((-x : Sphere) : V) = -(x : V) from rfl, inner_neg_left,
    inner_sub_left, real_inner_smul_left, inner_gradient_left, map_neg,
    real_inner_comm v (x : V)]
  linarith

theorem jumpCost_reflect {f : Density} (hf : PositiveSphere f) (he : EvenSphere f) (p : Pair) :
    jumpCost f (reflect p) = jumpCost f p := by
  change jumpCost f (p.1, -p.2) = _
  simp only [jumpCost, logGrad_neg hf he, show ((-p.2 : Sphere) : V) = -(p.2 : V) from rfl,
    cost, transport, norm_neg, inner_neg_left, inner_neg_right, neg_neg, neg_smul, smul_neg]

theorem hellCost_reflect {f : Density} (he : EvenSphere f) (p : Pair) :
    hellCost f (reflect p) = hellCost f p := by
  change hellCost f (p.1, -p.2) = _
  simp only [hellCost, show ((-p.2 : Sphere) : V) = -(p.2 : V) from rfl, he p.2]

end Fisher.Representative
