-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerMajorant
public import Fisher.PovznerReversal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open scoped InnerProductSpace

lemma perpendicular (n u : V) : ∃ e : V, ‖e‖ = 1 ∧ ⟪n,e⟫ = 0 ∧ ⟪u,e⟫ = 0 := by
  classical
  let K := Submodule.span ℝ ({n,u} : Set V)
  have hK : K < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank (by simp)
    have h : ({n,u} : Set V).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le n ({u} : Set V)
    simpa [V] using (show ({n,u} : Set V).ncard < 3 by omega)
  have h : Kᗮ ≠ ⊥ := fun h => hK.ne (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨e,he,he'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h₁ : ⟪n,e⟫ = 0 := he n (Submodule.subset_span (by simp))
  have h₂ : ⟪u,e⟫ = 0 := he u (Submodule.subset_span (by simp))
  refine ⟨normal e, norm_normal (norm_ne_zero_iff.mpr he'), ?_, ?_⟩ <;>
    simp only [normal, real_inner_smul_right, h₁, h₂, mul_zero]

/-- An orthonormal frame in the transverse plane, oriented so that the
projection of the midpoint is along the first axis. -/
structure Frame (n m : V) where
  u : V
  t : V
  unit_u : ‖u‖ = 1
  unit_t : ‖t‖ = 1
  normal_u : ⟪n,u⟫ = 0
  normal_t : ⟪n,t⟫ = 0
  orthog : ⟪u,t⟫ = 0
  projection : tanProj n m = ‖tanProj n m‖ • u

lemma frame_exists (n m : V) (hn : ‖n‖ = 1) : Nonempty (Frame n m) := by
  have hp : ⟪n,tanProj n m⟫ = 0 := by
    rw [tanProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, real_inner_comm n m]
    ring
  have h : ∃ u : V, ‖u‖ = 1 ∧ ⟪n,u⟫ = 0 ∧ tanProj n m = ‖tanProj n m‖ • u := by
    by_cases hz : ‖tanProj n m‖ = 0
    · obtain ⟨u,hu,hnu,_⟩ := perpendicular n n
      exact ⟨u,hu,hnu, by rw [hz, zero_smul, norm_eq_zero.mp hz]⟩
    · exact ⟨normal (tanProj n m), norm_normal hz, by simp [normal, real_inner_smul_right, hp],
        by rw [normal, smul_inv_smul₀ hz]⟩
  obtain ⟨u,hu,hnu,hp'⟩ := h
  obtain ⟨t,ht,hnt,hut⟩ := perpendicular n u
  exact ⟨⟨u,t,hu,ht,hnu,hnt,hut,hp'⟩⟩

def Frame.point {n m : V} (F : Frame n m) (θ : ℝ) :=
  Real.cos θ • F.u + Real.sin θ • F.t

lemma Frame.point_unit {n m : V} (F : Frame n m) (θ : ℝ) : ‖F.point θ‖ = 1 := by
  have h : ‖F.point θ‖^2 = 1 := by
    rw [Frame.point, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      F.orthog, norm_smul, norm_smul, F.unit_u, F.unit_t, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (F.point θ)]

lemma Frame.point_orthogonal {n m : V} (F : Frame n m) (θ : ℝ) : ⟪n,F.point θ⟫ = 0 := by
  simp [Frame.point, inner_add_right, real_inner_smul_right, F.normal_u, F.normal_t]

lemma Frame.point_projection {n m : V} (F : Frame n m) (θ : ℝ) :
    ⟪m,F.point θ⟫ = ‖tanProj n m‖ * Real.cos θ := by
  have h : ⟪tanProj n m, F.point θ⟫ = ⟪m,F.point θ⟫ := by
    simp only [tanProj, inner_sub_left, real_inner_smul_left, F.point_orthogonal, mul_zero,
      sub_zero]
  rw [← h, F.projection, real_inner_smul_left, Frame.point, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, F.orthog, real_inner_self_eq_norm_sq, F.unit_u,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), F.unit_u]
  ring

def mid (v w : V) := (1/2:ℝ) • (v+w)

def transverse (v w : V) : Frame (axis v w) (mid v w) :=
  Classical.choice (frame_exists _ _ (sphere_unit _))

lemma axis_relative (v w : V) : ‖v-w‖ • (axis v w:V) = v-w := by
  by_cases hz : ‖v-w‖ = 0
  · rw [hz, zero_smul, norm_eq_zero.mp hz]
  · simp only [axis, incoming, ite_eq_right hz, normal, smul_inv_smul₀ hz]

lemma mid_dot (v w : V) :
    ‖v-w‖ * ⟪mid v w,(axis v w:V)⟫ = (s v - s w)/2 := by
  rw [← real_inner_smul_right, axis_relative, mid, real_inner_smul_left,
    inner_sub_right, inner_add_left, inner_add_left, real_inner_comm v w,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, s, s]
  ring

lemma transverse_area (v w : V) :
    (‖v-w‖ * ‖tanProj (axis v w) (mid v w)‖)^2 = areaSq v w := by
  have h : ‖tanProj (axis v w) (mid v w)‖^2 =
      ‖mid v w‖^2 - ⟪mid v w,(axis v w:V)⟫^2 := by
    rw [tanProj, norm_sub_sq_real, real_inner_smul_right, norm_smul, sphere_unit,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [mul_pow, h, mul_sub, ← mul_pow _ ⟪mid v w,(axis v w:V)⟫, mid_dot, mid, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_sub_sq_real, norm_add_sq_real, s, s, areaSq]
  ring

def direction (v w : V) (c θ : ℝ) :=
  c • (axis v w:V) + Real.sqrt (1-c^2) • (transverse v w).point θ

lemma direction_unit (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) :
    ‖direction v w c θ‖ = 1 := by
  have hh := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
  have h : ‖direction v w c θ‖^2 = 1 := by
    rw [direction, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      Frame.point_orthogonal, norm_smul, norm_smul, sphere_unit, Frame.point_unit,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
      Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (direction v w c θ)]

def ray (v w : V) (c θ : ℝ) : Sphere :=
  if hc : |c| ≤ 1 then ⟨direction v w c θ, by
    rw [Metric.mem_sphere, dist_zero_right]; exact direction_unit _ _ hc _⟩ else axis v w

lemma ray_measurable (v w : V) (c : ℝ) : Measurable (ray v w c) := by
  unfold ray
  by_cases h : |c| ≤ 1
  · simp only [dite_eq_left h]
    apply Measurable.subtype_mk
    unfold direction Frame.point
    fun_prop
  · simp only [dite_eq_right h]
    exact measurable_const

lemma ray_angle (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) (hz : ‖v-w‖ ≠ 0) :
    angle v w (ray v w c θ) = c := by
  have ha : (axis v w:V) = normal (v-w) := by simp only [axis, incoming, ite_eq_right hz]
  simp only [angle, ← ha, ray, dite_eq_left hc, direction, inner_add_right, real_inner_smul_right,
    Frame.point_orthogonal, real_inner_self_eq_norm_sq, sphere_unit]
  ring

def amplitude (v w : V) (c : ℝ) :=
  Real.sqrt (1-c^2) * Real.sqrt (areaSq v w)

theorem ray_deviation (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) :
    deviation v w c (ray v w c θ) = amplitude v w c * Real.cos θ := by
  have ha : Real.sqrt (areaSq v w) = ‖v-w‖ * ‖tanProj (axis v w) (mid v w)‖ := by
    rw [← transverse_area, Real.sqrt_sq (by positivity)]
  have h : s (post v w (ray v w c θ)) = (s v+s w)/2 +
      ‖v-w‖ * ⟪mid v w, (ray v w c θ:V)⟫ := by
    rw [mid, real_inner_smul_left]
    linarith [post_sum v w (ray v w c θ), imbalance_out v w (ray v w c θ)]
  rw [deviation, h, amplitude, ha, mix]
  simp only [ray, dite_eq_left hc, direction, inner_add_right, real_inner_smul_right,
    Frame.point_projection]
  linarith only [congrArg (fun x : ℝ => c*x) (mid_dot v w)]

/-- Uniform parameter on a full turn. -/
def turn : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • (volume.restrict (Ioc 0 (2*Real.pi)))

instance turn_probability : IsProbabilityMeasure turn where
  measure_univ := by
    rw [turn, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ENNReal.inv_mul_cancel]
    · exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    · exact ENNReal.ofReal_ne_top

lemma turn_cos : (∫ θ, Real.cos θ ∂turn) = 0 := by
  rw [turn, integral_smul_measure, ← intervalIntegral.integral_of_le (by positivity),
    integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero, smul_zero]

lemma turn_cos_sq : (∫ θ, Real.cos θ ^ 2 ∂turn) = 1/2 := by
  rw [turn, integral_smul_measure, ← intervalIntegral.integral_of_le (by positivity),
    integral_cos_sq, Real.sin_two_pi, Real.sin_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp
  ring

def circle (v w : V) (c : ℝ) := turn.map (ray v w c)

theorem circle_azimuth (v w : V) {c : ℝ} (hc : |c| ≤ 1) : Azimuth v w c (circle v w c) := by
  have h := ray_measurable v w c
  have hd : Continuous (deviation v w c) :=
    (continuous_s.comp (continuous_post v w)).sub continuous_const
  constructor
  · exact ⟨by rw [circle, Measure.map_apply h MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · rw [circle, integral_map h.aemeasurable hd.aestronglyMeasurable]
    simp only [ray_deviation v w hc, integral_const_mul, turn_cos, mul_zero]
  · rw [circle, integral_map h.aemeasurable
      (show Continuous (fun ω => deviation v w c ω ^ 2) from hd.pow 2).aestronglyMeasurable]
    simp only [ray_deviation v w hc, mul_pow, integral_const_mul, turn_cos_sq]
    have hh := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
    rw [amplitude, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by
      rw [← transverse_area]; positivity)]
    ring

def deflectedEnergy (v w : V) (c θ : ℝ) :=
  if |c| ≤ 1 then mix (s v) (s w) c + amplitude v w c * Real.cos θ else s v

lemma deflectedEnergy_eq (v w : V) (c θ : ℝ) :
    s (post v w (ray v w c θ)) = deflectedEnergy v w c θ := by
  unfold deflectedEnergy
  split
  next hc =>
    have h := ray_deviation v w hc θ
    unfold deviation at h
    linarith
  next hc =>
    simp only [ray, dite_eq_right hc]
    have he : post v w (axis v w) = v := by
      rw [post, show ‖v-w‖/2 = 1/2 * ‖v-w‖ by ring, mul_smul, axis_relative]
      module
    rw [he]

/-- Although the transverse frame involves a choice, the energy test has a
measurable expression independent of that choice. -/
theorem circle_polar (k : ℝ) : PolarFamily circle k := by
  refine ⟨fun v w _ hc => circle_azimuth v w (abs_le.mpr hc), ?_⟩
  let D := fun p : ((V × V) × ℝ) × ℝ => deflectedEnergy p.1.1.1 p.1.1.2 p.1.2 p.2
  have hd : Measurable D := by
    unfold D deflectedEnergy mix amplitude areaSq s
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    all_goals fun_prop
  let G := fun p : ((V × V) × ℝ) × ℝ =>
    D p ^ k + (s p.1.1.1 + s p.1.1.2 - D p) ^ k - (s p.1.1.1 ^ k + s p.1.1.2 ^ k)
  have hg : Measurable G := by
    unfold G s
    fun_prop
  have he : (fun p : (V × V) × ℝ =>
      ∫ ω, changePower k p.1.1 p.1.2 ω ∂circle p.1.1 p.1.2 p.2) =
      (fun p => ∫ θ, G (p,θ) ∂turn) := by
    funext p
    obtain ⟨⟨v,w⟩,c⟩ := p
    rw [circle, integral_map (ray_measurable v w c).aemeasurable
      (continuous_changePower k v w).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with θ
    have h : s (post v w (-ray v w c θ)) = s v + s w - s (post v w (ray v w c θ)) := by
      linarith [post_sum v w (ray v w c θ)]
    simp only [changePower, h, deflectedEnergy_eq, G, D]
  rw [he]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

end Fisher.Povzner
