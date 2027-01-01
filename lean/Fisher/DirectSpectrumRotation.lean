-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationRotation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace InnerProductSpace
namespace Fisher.DirectSpectrum

open Variation

/-- Two ordered pairs on the unit sphere with the same cosine are congruent.
The second reflection fixes the common first point. -/
theorem pair_congruent (p q : Pair) (h : cosine p = cosine q) :
    ∃ A : V ≃ₗᵢ[ℝ] V, A p.1 = q.1 ∧ A p.2 = q.2 := by
  let A := (ℝ ∙ ((p.1 : V) - q.1))ᗮ.reflection
  have ha : A p.1 = q.1 :=
    Submodule.reflection_sub ((sphere_unit _).trans (sphere_unit _).symm)
  let B := (ℝ ∙ (A p.2 - q.2))ᗮ.reflection
  have hb : B q.1 = q.1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      ← ha, A.inner_map_map, ha]
    exact sub_eq_zero.mpr h
  refine ⟨A.trans B, ?_, ?_⟩
  · change B (A p.1) = _
    rw [ha, hb]
  · change B (A p.2) = (q.2 : V)
    exact Submodule.reflection_sub (v := A p.2) (w := (q.2 : V))
      (by rw [A.norm_map, sphere_unit, sphere_unit])

/-- The orthogonal group with its operator norm topology. -/
abbrev Orth := unitary (V →L[ℝ] V)

scoped instance : ContinuousStar (V →L[ℝ] V) where
  continuous_star := ContinuousLinearMap.adjoint.continuous

/-- Haar probability on orthogonal frames. -/
def frames : Measure Orth :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure frames where
  measure_univ := Measure.haarMeasure_self (K₀ :=
    (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Orth))

local instance : Measure.IsMulLeftInvariant frames := by
  unfold frames
  infer_instance

theorem integrable_frames {g : Orth → ℝ} (hg : Continuous g) : Integrable g frames := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun R => hC R (mem_univ _))

/-- Inverse action so that changes of frame use left invariance of Haar measure. -/
def isom (R : Orth) : V ≃ₗᵢ[ℝ] V := Unitary.linearIsometryEquiv R⁻¹

def turn (R : Orth) (x : Sphere) : Sphere := act (isom R) x

def turnPair (R : Orth) (p : Pair) : Pair := (turn R p.1, turn R p.2)

theorem turn_continuous {X : Type*} [TopologicalSpace X] {R : X → Orth} {x : X → Sphere}
    (hR : Continuous R) (hx : Continuous x) : Continuous fun t => turn (R t) (x t) :=
  (hR.inv.subtypeVal.clm_apply hx.subtypeVal).subtype_mk _

theorem turnPair_continuous {X : Type*} [TopologicalSpace X] {R : X → Orth} {p : X → Pair}
    (hR : Continuous R) (hp : Continuous p) : Continuous fun t => turnPair (R t) (p t) :=
  (turn_continuous hR hp.fst).prodMk (turn_continuous hR hp.snd)

theorem turnPair_cosine (R : Orth) (p : Pair) : cosine (turnPair R p) = cosine p :=
  (isom R).inner_map_map p.1 p.2

theorem turnPair_preserving (R : Orth) :
    MeasurePreserving (turnPair R) pairMeasure pairMeasure :=
  (act_preserving (isom R)).prod (act_preserving (isom R))

/-- The orthogonal average of a pair observable depends only on the cosine. -/
theorem average_eq (F : Pair → ℝ) (p q : Pair) (h : cosine p = cosine q) :
    (∫ R, F (turnPair R p) ∂frames) = ∫ R, F (turnPair R q) ∂frames := by
  obtain ⟨A, ha, hb⟩ := pair_congruent p q h
  let S : Orth := (Unitary.linearIsometryEquiv.symm A)⁻¹
  have hs (R : Orth) : isom (S * R) = isom R * A := by
    simp only [isom, S, mul_inv_rev, inv_inv, map_mul, MulEquiv.apply_symm_apply]
  rw [← integral_mul_left_eq_self (fun R => F (turnPair R p)) S]
  apply integral_congr_ae
  filter_upwards with R
  apply congrArg F
  apply Prod.ext <;> apply Subtype.ext
  · change isom (S * R) p.1 = isom R q.1
    rw [hs, LinearIsometryEquiv.coe_mul, Function.comp_apply, ha]
  · change isom (S * R) p.2 = isom R q.2
    rw [hs, LinearIsometryEquiv.coe_mul, Function.comp_apply, hb]

/-- The image of a fixed direction under a random frame has normalized surface law. -/
theorem average_point {g : Sphere → ℝ} (hg : Continuous g) (x : Sphere) :
    (∫ R, g (turn R x) ∂frames) = ∫ y, g y ∂surf := by
  have hc : Continuous (fun z : Sphere × Orth => g (turn z.2 z.1)) :=
    hg.comp (turn_continuous continuous_snd continuous_fst)
  have hi : Integrable (fun z : Sphere × Orth => g (turn z.2 z.1)) (surf.prod frames) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (y : Sphere) : (∫ R, g (turn R y) ∂frames) = ∫ R, g (turn R x) ∂frames :=
    average_eq (fun p => g p.1) (y,y) (x,x) (by simp [cosine])
  have hr (R : Orth) : (∫ y, g (turn R y) ∂surf) = ∫ y, g y ∂surf :=
    integral_act (isom R) g
  have h := integral_integral_swap (f := fun y R => g (turn R y)) hi
  simp_rw [he, hr] at h
  simpa using h

end Fisher.DirectSpectrum
