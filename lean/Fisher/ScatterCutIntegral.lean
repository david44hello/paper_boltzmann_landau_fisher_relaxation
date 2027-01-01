-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Scatter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p x t c : ℝ}

theorem A_eq_sqrt_mul (p x : ℝ) : A p x = √x * angleIntegral p x := by
  rw [angleIntegral, ← integral_const_mul]
  simp only [A, angleDensity, ← mul_div_assoc, mul_one]

private theorem integrable_inv_sqrt :
    IntegrableOn (fun t : ℝ => 1 / √(1-t)) (Ioo 0 1) := by
  have hc : ContinuousOn (fun t => -2 * √(1-t)) (Icc (0:ℝ) 1) := by fun_prop
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => -2 * √(1-t)) (1 / √(1-t)) t := by
    intro t ht
    have ht1 := sub_pos.mpr ht.2
    convert (((hasDerivAt_id' t).const_sub 1).sqrt ht1.ne').const_mul (-2:ℝ) using 1
    ring
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hc hd (by intros; positivity)).mono_set
    Ioo_subset_Ioc_self

private theorem angle_integral_bound (hp : 1 ≤ p) (hx : x ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖1 / (√(1-t) * √(Q p x t))‖ ≤ 1 / √(1-t) := by
  have ht1 := sub_pos.mpr ht.2
  have hQ := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
  have hs : 1 ≤ √(Q p x t) := by simpa using sqrt_le_sqrt hQ
  rw [norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hs)

theorem continuousOn_angleIntegral (hp : 1 ≤ p) :
    ContinuousOn (angleIntegral p) (Icc 0 1) := by
  refine continuousOn_of_dominated (F := fun x t => 1 / (√(1-t) * √(Q p x t)))
    ?_ ?_ integrable_inv_sqrt ?_
  · intro x hx
    apply Measurable.aestronglyMeasurable
    unfold Q
    fun_prop
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact angle_integral_bound hp hx ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 := sub_pos.mpr ht.2
    apply ContinuousOn.div continuousOn_const
    · unfold Q
      fun_prop
    · intro x hx
      have := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
      positivity

theorem continuousOn_slopeIntegral (hp : 1 ≤ p) :
    ContinuousOn (slopeIntegral p) (Icc 0 1) := by
  refine continuousOn_of_dominated (F := slopeDensity p) ?_ ?_
    (integrable_inv_sqrt.const_mul p) ?_
  · intro x hx
    apply Measurable.aestronglyMeasurable
    unfold slopeDensity Q
    fun_prop
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 := sub_pos.mpr ht.2
    have hQ := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
    have hs : 1 ≤ √(Q p x t) := by simpa using sqrt_le_sqrt hQ
    obtain ⟨hf, hf'⟩ := f_bounds hp (Ioo_subset_Icc_self ht)
    unfold slopeDensity
    rw [norm_of_nonneg (by positivity), ← mul_div_assoc, mul_one]
    have hden : √(1-t) ≤ √(1-t) * √(Q p x t) * Q p x t :=
      le_trans (le_mul_of_one_le_right (by positivity) hs)
        (le_mul_of_one_le_right (by positivity) hQ)
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 := sub_pos.mpr ht.2
    unfold slopeDensity
    apply ContinuousOn.div continuousOn_const
    · unfold Q
      fun_prop
    · intro x hx
      have := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
      positivity

theorem angleIntegral_pos (hp : 1 ≤ p) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < angleIntegral p x := by
  have hi : IntegrableOn (fun t : ℝ => 1 / (√(1-t) * √(Q p x t))) (Ioo 0 1) := by
    refine integrable_inv_sqrt.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Q
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact angle_integral_bound hp hx ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => by simp; positivity) hi).2
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume
    (nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1))) (measure_mono ?_)
  intro t ht
  have ht1 := sub_pos.mpr ht.2
  have hq := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
  exact ⟨show 1 / (√(1-t) * √(Q p x t)) ≠ 0 by positivity, ht⟩

theorem slopeIntegral_zero (hp : 1 ≤ p) :
    slopeIntegral p 0 = angleIntegral p 0 := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hf := (f_bounds hp (Ioo_subset_Icc_self ht)).1
  simp only [slopeDensity, Q, zero_mul, zero_add, sub_zero, one_mul]
  field_simp

theorem regularKernel_zero (hp : 1 ≤ p) :
    regularKernel p 0 = 1 / (4 * (angleIntegral p 0)^2) := by
  simp [regularKernel, impactSlope, theta_zero, A_eq_sqrt_mul, slopeIntegral_zero hp, sq, mul_assoc]

theorem regularKernel_eq (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    regularKernel p x = paramKernel p x := by
  have hx0 := hx.1
  have ha := (A_mem hp hx).1
  have he : sinc (A p x) * angleIntegral p x = cos (theta p x / 2) / √x := by
    rw [show theta p x / 2 = π/2 - A p x by unfold theta; ring,
      cos_pi_div_two_sub, sinc_of_ne_zero ha.ne']
    field_simp
    rw [A_eq_sqrt_mul]
    ring
  have hd := sin_two_mul (theta p x/2)
  rw [show 2 * (theta p x/2) = theta p x by ring] at hd
  rw [regularKernel, he, paramKernel, hd, G]
  ring

theorem continuousOn_regularKernel (hp : 1 ≤ p) :
    ContinuousOn (regularKernel p) (Ico 0 1) := by
  have ht := (continuousOn_theta hp).mono Ico_subset_Icc_self
  have hi := (continuousOn_angleIntegral hp).mono Ico_subset_Icc_self
  have hg := (continuousOn_slopeIntegral hp).mono Ico_subset_Icc_self
  have ha : ContinuousOn (A p) (Ico 0 1) := by
    simp_rw [show A p = fun x => √x * angleIntegral p x from funext (A_eq_sqrt_mul p)]
    fun_prop
  unfold regularKernel
  apply ContinuousOn.div
  · unfold impactSlope
    apply ContinuousOn.div
    · fun_prop
    · exact (continuousOn_const.sub continuousOn_id).rpow_const
        (fun x hx => Or.inl (sub_pos.mpr hx.2).ne')
    · intro x hx
      exact (rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne'
  · fun_prop
  · intro x hx
    have hi' := angleIntegral_pos hp (Ico_subset_Icc_self hx)
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp only [theta_zero, sin_pi_div_two, A_eq_sqrt_mul, sqrt_zero, zero_mul, sinc_zero,
        slopeIntegral_zero hp]
      positivity
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨h, hx.2⟩
    obtain ⟨hl, hu⟩ := theta_mem hp hx'
    have hsin := sin_pos_of_pos_of_lt_pi (by linarith : 0 < theta p x / 2) (by linarith [pi_pos])
    obtain ⟨al, au⟩ := A_mem hp hx'
    have hsinc := sinc_pos (x := A p x) (by rw [abs_of_pos al]; linarith [pi_pos])
    have hs : 0 < slopeIntegral p x := by
      have hG := G_pos hp hx'
      rw [G, lt_div_iff₀ (by positivity), zero_mul] at hG
      exact hG
    positivity

end Fisher.Scatter
