-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Sharp
public import Fisher.EvenGrad

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.RoundMoment

open scoped InnerProductSpace

/-- The integrable angular weight compensating for both poles. -/
def radial (b : Kernel) (p : Pair) : ℝ := (1 - cosine p ^ 2) * b (cosine p)

variable {b : Kernel}

lemma radial_nonneg (hb : AngularKernel b) (p : Pair) : 0 ≤ radial b p := by
  have hh := sq_le_sq' (cosine_mem p).1 (cosine_mem p).2
  exact mul_nonneg (by linarith) (hb.2.1 _ (cosine_mem p))

lemma radial_section (hb : AngularKernel b) (x : Sphere) :
    Integrable (fun z => radial b (x,z)) surf ∧
      (∫ z, radial b (x,z) ∂surf) = B₂ b := by
  let g := fun t => (1-t^2)*b t
  have hg : Measurable g := Measurable.mul (by fun_prop) hb.1
  have hm : Measurable (fun z : Sphere => ⟪(x : V),(z : V)⟫) := by fun_prop
  have hi : Integrable g (Measure.map (fun z : Sphere => ⟪(x : V),(z : V)⟫) surf) := by
    rw [Sharp.uniform_height _ (sphere_unit x), integrable_smul_measure (by norm_num) (by norm_num)]
    exact hb.2.2
  refine ⟨hi.comp_measurable hm, ?_⟩
  change (∫ z : Sphere, g ⟪(x : V),(z : V)⟫ ∂surf) = (∫ t in Icc (-1:ℝ) 1, g t) / 2
  rw [Sharp.height_integral (sphere_unit x) hg,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]

theorem radial_integrable (hb : AngularKernel b) : Integrable (radial b) pairMeasure := by
  have hm : Measurable (radial b) := by
    unfold radial
    exact Measurable.mul (by unfold cosine; fun_prop) (hb.1.comp (by unfold cosine; fun_prop))
  unfold pairMeasure
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (radial_section hb x).1, ?_⟩
  simp_rw [Real.norm_of_nonneg (radial_nonneg hb _), fun x => (radial_section hb x).2]
  exact integrable_const _

theorem radial_integral (hb : AngularKernel b) :
    (∫ p, radial b p ∂pairMeasure) = B₂ b := by
  rw [pairMeasure, integral_prod _ (radial_integrable hb)]
  simp_rw [fun x => (radial_section hb x).2]
  simp

/-- Squared transverse coordinate with the kernel centered at `x`. -/
def transverse (b : Kernel) (x : Sphere) (v : V) (z : Sphere) : ℝ :=
  ⟪(z : V),v⟫^2 * b (cosine (x,z))

lemma transverse_measurable (hm : Measurable b) (x : Sphere) (v : V) :
    Measurable (transverse b x v) := by
  have hc : Measurable (fun z => cosine (x,z)) := by unfold cosine; fun_prop
  exact Measurable.mul (by fun_prop) (hm.comp hc)

lemma transverse_integrable (hb : AngularKernel b) (x : Sphere) {v : V}
    (hv : ⟪v,(x : V)⟫ = 0) : Integrable (transverse b x v) surf := by
  have hm := transverse_measurable hb.1 x v
  refine ((radial_section hb x).1.mul_const (‖v‖^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  have hc := abs_real_inner_le_norm ((z : V) - ⟪(z : V),(x : V)⟫ • (x : V)) v
  have hs := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm v (x : V), hv, mul_zero, sub_zero,
    mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, sphere_unit, sphere_unit] at hs
  have hp := hb.2.1 _ (cosine_mem (x,z))
  unfold transverse radial
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by
    unfold cosine
    rw [real_inner_comm (z : V) (x : V)]
    linarith only [hs]) hp

/-- Reflections normal to the difference of two equally long tangent
vectors exchange their moments without changing the scattering cosine. -/
lemma transverse_eq (b : Kernel) (x : Sphere) {v w : V}
    (hv : ⟪v,(x : V)⟫ = 0) (hw : ⟪w,(x : V)⟫ = 0) (hvw : ‖v‖ = ‖w‖)
    (hm : Measurable b) :
    (∫ z, transverse b x v z ∂surf) = ∫ z, transverse b x w z ∂surf := by
  let A := (ℝ ∙ (v-w))ᗮ.reflection
  have ha : A.symm v = w := Submodule.reflection_sub hvw
  have hx : A.symm x = x :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left, hv, hw, sub_zero]))
  have h := transverse_measurable hm x v
  have hi := integral_map (μ := surf) (Sharp.onSphere_continuous A).measurable.aemeasurable
    h.aestronglyMeasurable
  rw [Sharp.surf_map] at hi
  refine hi.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only [transverse, cosine]
  rw [real_inner_comm v _, real_inner_comm w _]
  change Sharp.coord v (Sharp.onSphere A z) ^ 2 * b (Sharp.coord x (Sharp.onSphere A z)) =
    Sharp.coord w z ^ 2 * b (Sharp.coord x z)
  rw [Sharp.coord_rotate, Sharp.coord_rotate, hx, ha]

lemma transverse_rescale (hb : AngularKernel b) (x : Sphere) {v w : V}
    (hv : ⟪v,(x : V)⟫ = 0) (hw : ⟪w,(x : V)⟫ = 0) (hunit : ‖w‖ = 1) :
    (∫ z, transverse b x v z ∂surf) = ‖v‖^2 * ∫ z, transverse b x w z ∂surf := by
  have ho : ⟪‖v‖ • w,(x : V)⟫ = 0 := by rw [real_inner_smul_left, hw, mul_zero]
  have he : ‖v‖ = ‖‖v‖ • w‖ := by simp [norm_smul, hunit]
  rw [transverse_eq b x hv ho he hb.1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold transverse
  rw [real_inner_smul_right, mul_pow, mul_assoc]

/-- A tangent orthonormal frame and the corresponding decomposition
of the square of the sine of the scattering angle. -/
lemma tangent_frame (x : Sphere) :
    ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,(x : V)⟫ = 0 ∧ ⟪v,(x : V)⟫ = 0 ∧
      ∀ z : Sphere, ⟪(z : V),u⟫^2 + ⟪(z : V),v⟫^2 = 1 - cosine (x,z)^2 := by
  let A := (ℝ ∙ (Sharp.axis - (x : V)))ᗮ.reflection
  have hA : A Sharp.axis = x := Submodule.reflection_sub (Sharp.axis_norm.trans (sphere_unit x).symm)
  let u : V := EuclideanSpace.single 0 1
  let v : V := EuclideanSpace.single 1 1
  refine ⟨A u, A v, by simp [u], by simp [v], ?_, ?_, ?_⟩
  · rw [← hA, A.inner_map_map]
    simp [u, Sharp.axis, EuclideanSpace.inner_single_left]
  · rw [← hA, A.inner_map_map]
    simp [v, Sharp.axis, EuclideanSpace.inner_single_left]
  · intro z
    change _ = 1 - ⟪(x : V),(z : V)⟫^2
    rw [← hA, real_inner_comm (A u), real_inner_comm (A v),
      A.inner_map_eq_flip, A.inner_map_eq_flip, A.inner_map_eq_flip]
    have h := EuclideanSpace.real_norm_sq_eq (A.symm z)
    rw [A.symm.norm_map, sphere_unit, Fin.sum_univ_three] at h
    simp only [u, v, Sharp.axis, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_one, one_mul]
    linarith

theorem transverse_integral (hb : AngularKernel b) (x : Sphere) {y : V}
    (hy : ⟪y,(x : V)⟫ = 0) :
    (∫ z, transverse b x y z ∂surf) = B₂ b / 2 * ‖y‖^2 := by
  obtain ⟨u, v, hu, hv, hux, hvx, he⟩ := tangent_frame x
  have hsum : (fun z => radial b (x,z)) =
      fun z => transverse b x u z + transverse b x v z := by
    funext z
    unfold radial transverse
    rw [← he, add_mul]
  have h := (radial_section hb x).2
  rw [hsum, integral_add (transverse_integrable hb x hux) (transverse_integrable hb x hvx),
    transverse_eq b x hvx hux (hv.trans hu.symm) hb.1] at h
  rw [transverse_rescale hb x hy hux hu]
  linarith only [congrArg (fun a => a * ‖y‖^2) h]

end Fisher.RoundMoment
