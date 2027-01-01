-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher

open Module Submodule in
private lemma line_null (x : Sphere) :
    (volume : Measure V) (Submodule.span ℝ {(x : V)} : Set V) = 0 := by
  have hx : (x : V) ≠ 0 := by
    intro h
    have hn := sphere_unit x
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hd : Module.finrank ℝ (Submodule.span ℝ {(x : V)}) = 1 := by
    apply finrank_span_singleton
    exact hx
  have hp : Submodule.span ℝ {(x : V)} ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hd
    norm_num [V, finrank_euclideanSpace] at hd
  apply Measure.addHaar_submodule
  exact hp

private lemma sphere_singleton_null (x : Sphere) :
    (volume : Measure V).toSphere {x} = 0 := by
  have hnull (s : Set V) (hs : s ⊆ (Submodule.span ℝ {(x : V)} : Set V)) :
      (volume : Measure V) s = 0 :=
    measure_mono_null hs (line_null x)
  rw [Measure.toSphere_apply']
  all_goals try exact measurableSet_singleton x
  rw [hnull]
  · simp
  · rintro _ ⟨r, _, v, hv, rfl⟩
    rcases hv with ⟨u, hu, rfl⟩
    have hu' : u = x := hu
    subst u
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))

private lemma surf_singleton_null (x : Sphere) : surf {x} = 0 := by
  simp [surf, Measure.smul_apply, sphere_singleton_null x]

private lemma ae_ne_point (x : Sphere) : ∀ᵐ y ∂surf, y ≠ x := by
  rw [ae_iff]
  refine measure_mono_null ?_ (surf_singleton_null x)
  intro y hy
  exact Classical.byContradiction (show ¬ (y ≠ x) from hy)

private lemma cosine_strict (x y : Sphere) (hsub : (x : V) - (y : V) ≠ 0)
    (hadd : (x : V) + (y : V) ≠ 0) :
    cosine (x, y) ∈ Ioo (-1:ℝ) 1 := by
  have hs : 0 < ‖(x : V) - (y : V)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hsub) _
  have ha : 0 < ‖(x : V) + (y : V)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hadd) _
  rw [norm_sub_sq_real, sphere_unit, sphere_unit] at hs
  rw [norm_add_sq_real, sphere_unit, sphere_unit] at ha
  change -1 < ⟪(x : V), (y : V)⟫ ∧ ⟪(x : V), (y : V)⟫ < 1
  constructor <;> linarith

private lemma ae_cosine_strict (x : Sphere) :
    ∀ᵐ y ∂surf, cosine (x, y) ∈ Ioo (-1:ℝ) 1 := by
  let z : Sphere := ⟨-(x : V), by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, sphere_unit]⟩
  filter_upwards [ae_ne_point x, ae_ne_point z] with y hy hz
  apply cosine_strict x y
  · exact sub_ne_zero.mpr (fun h => hy (Subtype.ext h.symm))
  · intro h
    apply hz
    apply Subtype.ext
    change (y : V) = -(x : V)
    simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using
      congrArg (fun v : V => -(x : V) + v) h

/-- Two independent uniform directions are neither equal nor antipodal almost surely. -/
theorem off_poles : ∀ᵐ p ∂pairMeasure, cosine p ∈ Ioo (-1:ℝ) 1 := by
  have hc : Continuous cosine := by
    unfold cosine
    fun_prop
  unfold pairMeasure
  rw [Measure.ae_prod_iff_ae_ae]
  · exact Eventually.of_forall ae_cosine_strict
  · exact measurableSet_Ioo.preimage hc.measurable

end Fisher
