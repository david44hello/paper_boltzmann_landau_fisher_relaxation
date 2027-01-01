-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift

/-- Polynomial decay in the velocity variable. -/
def decay (p : ℝ) (v : V) : ℝ := (1 + ‖v‖) ^ (-p)

theorem decay_pos (p : ℝ) (v : V) : 0 < decay p v :=
  Real.rpow_pos_of_pos (by positivity) _

theorem decay_le {p : ℝ} (hp : 0 ≤ p) (v : V) : decay p v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hp)

theorem decay_integrable : Integrable (decay (7/2)) := by
  apply integrable_one_add_norm
  norm_num [V, finrank_euclideanSpace]

theorem decay_pair (v z : V) :
    decay 10 v * decay 10 (v-z) ≤ decay (7/2) v * decay (13/2) z := by
  have h : 1 + ‖z‖ ≤ (1 + ‖v‖) * (1 + ‖v-z‖) := by
    have h' := norm_sub_le v (v-z)
    rw [sub_sub_cancel] at h'
    nlinarith only [h', mul_nonneg (norm_nonneg v) (norm_nonneg (v-z))]
  have hz : decay (13/2) v * decay (13/2) (v-z) ≤ decay (13/2) z := by
    unfold decay
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
  have he (x : V) : decay 10 x = decay (7/2) x * decay (13/2) x := by
    unfold decay
    rw [← Real.rpow_add (by positivity)]
    norm_num
  rw [he v, he (v-z), mul_mul_mul_comm]
  exact mul_le_mul (mul_le_of_le_one_right (decay_pos _ _).le (decay_le (by norm_num) _))
    hz (mul_nonneg (decay_pos _ _).le (decay_pos _ _).le) (decay_pos _ _).le

/-- The singular part is integrable even for the Coulomb kernel. -/
theorem integrable_near {γ : ℝ} (hlo : -3 ≤ γ) :
    IntegrableOn (fun z : V => ‖z‖ ^ (γ + 2)) (Metric.ball 0 1) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure V) (f := fun r : ℝ => r ^ (γ+2))]
  have hc : Continuous (fun r : ℝ => r ^ (γ+4)) :=
    continuous_id.rpow_const fun _ => Or.inr (by linarith)
  apply ((hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set
    Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [smul_eq_mul, V, finrank_euclideanSpace, Fintype.card_fin]
  rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]
  congr 1
  norm_num
  ring

/-- A single majorant in the translated variable for all velocity
derivatives needed to form the divergence. -/
def majorant (γ : ℝ) (z : V) : ℝ := ‖z‖ ^ (γ + 2) * decay (13/2) z

theorem majorant_nonneg (γ : ℝ) (z : V) : 0 ≤ majorant γ z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (decay_pos _ _).le

theorem majorant_integrable {γ : ℝ} (hlo : -3 ≤ γ) (hhi : γ ≤ 1) :
    Integrable (majorant γ) := by
  have hi := (integrable_indicator_iff measurableSet_ball).mpr (integrable_near hlo)
  refine (hi.add decay_integrable).mono' ?_ (ae_of_all _ fun z => ?_)
  · unfold majorant decay
    exact ((measurable_norm.pow_const _).mul
      ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
  rw [Real.norm_of_nonneg (majorant_nonneg γ z), Pi.add_apply]
  by_cases h : z ∈ Metric.ball (0 : V) 1
  · rw [indicator_of_mem h]
    exact le_add_of_le_of_nonneg (mul_le_of_le_one_right
      (Real.rpow_nonneg (norm_nonneg _) _) (decay_le (by norm_num) _)) (decay_pos _ _).le
  rw [indicator_of_notMem h, zero_add]
  have hz : 1 ≤ ‖z‖ := by simpa using h
  have he : ‖z‖ ^ (γ+2) ≤ (1 + ‖z‖) ^ (3 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hz (by linarith : γ + 2 ≤ 3)).trans
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num))
  unfold majorant
  refine (mul_le_mul_of_nonneg_right he (decay_pos _ _).le).trans_eq ?_
  unfold decay
  rw [← Real.rpow_add (by positivity)]
  norm_num

/-- The matrix multiplying the relative gradient. The value at zero
uses the same convention as the collision operator. -/
def matrix (γ : ℝ) (z : V) : V →L[ℝ] V :=
  ‖z‖ ^ (γ+2) • (ContinuousLinearMap.id ℝ V -
    (innerSL ℝ (normal z)).smulRight (normal z))

theorem matrix_apply (γ : ℝ) (z u : V) :
    matrix γ z u = ‖z‖ ^ (γ+2) • project z u := by
  change ‖z‖ ^ (γ+2) • (u - ⟪normal z,u⟫ • normal z) = _
  rw [real_inner_comm]
  rfl

theorem matrix_measurable (γ : ℝ) : Measurable (matrix γ) := by
  have hn : Measurable normal := measurable_norm.inv.smul measurable_id
  have hc : Continuous (fun v : V => (innerSL ℝ v).smulRight v) := by fun_prop
  exact (measurable_norm.pow_const _).smul (measurable_const.sub (hc.measurable.comp hn))

theorem matrix_norm (γ : ℝ) (z : V) : ‖matrix γ z‖ ≤ ‖z‖ ^ (γ+2) := by
  have hn : ‖normal z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz, normal]
    simp [normal, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h := Real.rpow_nonneg (norm_nonneg z) (γ+2)
  apply ContinuousLinearMap.opNorm_le_bound _ h
  intro u
  rw [matrix_apply, norm_smul, Real.norm_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ h
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [project, tanProj, norm_sub_sq_real, norm_smul, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [sq_nonneg ⟪u,normal z⟫, mul_le_of_le_one_right
    (sq_nonneg ⟪u,normal z⟫) (show ‖normal z‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hn)]

end Fisher.LandauLift
