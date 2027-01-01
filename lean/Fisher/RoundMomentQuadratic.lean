-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Sharp
public import Fisher.EvenGrad
public import Fisher.RoundMomentRegularity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.RoundMoment

open scoped InnerProductSpace
open TopologicalSpace

/-- A fixed strictly positive even quadratic test density. -/
def quadratic : Density := fun v => 1 + ⟪Sharp.axis,v⟫^2

lemma quadratic_positive : PositiveSphere quadratic := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h : ContDiff ℝ ∞ (fun v => ⟪Sharp.axis,v⟫) :=
      (InnerProductSpace.toDual ℝ V Sharp.axis).contDiff
    exact (contDiff_const.add (h.pow 2)).contDiffAt
  · unfold quadratic
    positivity

lemma quadratic_even : EvenSphere quadratic := by
  intro x
  simp [quadratic, inner_neg_right]

/-- Simultaneous rotation of a pair preserves the product distribution. -/
lemma rotate_pair_map (A : V ≃ₗᵢ[ℝ] V) :
    Measure.map (Prod.map (Sharp.onSphere A) (Sharp.onSphere A)) pairMeasure = pairMeasure := by
  have h := (Sharp.onSphere_continuous A).measurable
  rw [pairMeasure, ← Measure.map_prod_map _ _ h h, Sharp.surf_map]

variable {b : Kernel}

/-- A vanishing jump forces equality of the two squared heights on
almost every pair where the kernel is nonzero. -/
lemma zero_jump_axis (hb : AngularKernel b) (hz : jumpH b quadratic = 0) :
    ∀ᵐ p ∂pairMeasure, b (cosine p) ≠ 0 →
      Sharp.coord Sharp.axis p.2 ^ 2 = Sharp.coord Sharp.axis p.1 ^ 2 := by
  have hi := (hb.pairAdmissible quadratic quadratic_positive quadratic_even).hellinger
  have hnn : 0 ≤ pairCost (hellCost quadratic) b :=
    fun p => mul_nonneg (hellCost_nonneg quadratic_positive p) (hb.2.1 _ (cosine_mem p))
  have hae := (integral_eq_zero_iff_of_nonneg hnn hi).mp hz
  filter_upwards [hae] with p hp
  intro hn
  have hc : hellCost quadratic p = 0 := (mul_eq_zero.mp hp).resolve_right hn
  have hpos := add_pos (quadratic_positive.2 p.2) (quadratic_positive.2 p.1)
  have hsq := (div_eq_zero_iff.mp hc).resolve_right hpos.ne'
  have he : quadratic p.2 - quadratic p.1 = 0 := sq_eq_zero_iff.mp hsq
  exact add_left_cancel (sub_eq_zero.mp he : 1 + Sharp.coord Sharp.axis p.2 ^ 2 =
    1 + Sharp.coord Sharp.axis p.1 ^ 2)

lemma zero_jump_direction (hb : AngularKernel b) (hz : jumpH b quadratic = 0) (u : Sphere) :
    ∀ᵐ p ∂pairMeasure, b (cosine p) ≠ 0 →
      Sharp.coord u p.2 ^ 2 = Sharp.coord u p.1 ^ 2 := by
  let A := (ℝ ∙ (Sharp.axis - (u : V)))ᗮ.reflection
  have ha : A.symm Sharp.axis = u :=
    Submodule.reflection_sub (Sharp.axis_norm.trans (sphere_unit u).symm)
  have hm := (Sharp.onSphere_continuous A).measurable
  have h := zero_jump_axis hb hz
  rw [← rotate_pair_map A] at h
  have h' := ae_of_ae_map (hm.prodMap hm).aemeasurable h
  filter_upwards [h'] with p hp
  have he : cosine (Prod.map (Sharp.onSphere A) (Sharp.onSphere A) p) = cosine p :=
    A.inner_map_map p.1 p.2
  rw [he] at hp
  simpa only [Prod.map_fst, Prod.map_snd, Sharp.coord_rotate, ha] using hp

/-- A countable dense set of test directions permits a single exceptional
null set. Continuity then permits choosing the first point as direction. -/
theorem quadratic_jump_positive (hb : AngularKernel b) (hB : 0 < B₂ b) :
    0 < jumpH b quadratic := by
  by_contra! h
  have hz := le_antisymm h (jumpH_nonneg quadratic_positive hb.2.1)
  have : Nonempty Sphere := ⟨⟨Sharp.axis, by simp [Sharp.axis_norm]⟩⟩
  have hall := ae_all_iff.mpr (fun n => zero_jump_direction hb hz (denseSeq Sphere n))
  have hr : radial b =ᵐ[pairMeasure] 0 := by
    filter_upwards [hall] with p hp
    by_cases hn : b (cosine p) = 0
    · simp [radial, hn]
    have he : (fun u : Sphere => Sharp.coord u p.2 ^ 2) =
        (fun u : Sphere => Sharp.coord u p.1 ^ 2) := by
      refine (denseRange_denseSeq Sphere).equalizer ?_ ?_ (funext fun n => hp n hn)
      · unfold Sharp.coord
        fun_prop
      · unfold Sharp.coord
        fun_prop
    have hc : cosine p ^ 2 = 1 := by
      have h' := congrFun he p.1
      simpa [Sharp.coord, cosine, real_inner_self_eq_norm_sq, sphere_unit] using h'
    simp [radial, hc]
  have hh := integral_congr_ae hr
  rw [radial_integral hb, Pi.zero_def, integral_zero] at hh
  exact hB.ne' hh

end Fisher.RoundMoment
