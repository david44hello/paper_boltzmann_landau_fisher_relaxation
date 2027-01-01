-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Bernoulli
public import Fisher.MomentClock

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Integrated dissipation, with finiteness required only on intervals away from zero. -/
structure Dissipation (T κ θ : ℝ) (m y : ℝ → ℝ) : Prop where
  moment_pos : ∀ r ∈ Ioc 0 T, 0 < m r
  measurable : Measurable m
  nonneg : ∀ r ∈ Ioc 0 T, 0 ≤ y r
  decay : ∀ u v : ℝ, 0 < u → u < v → v ≤ T →
    IntegrableOn (fun r => y r ^ (1+θ) / m r ^ θ) (Icc u v) ∧
    y v + κ * (∫ r in Icc u v, y r ^ (1+θ) / m r ^ θ) ≤ y u

variable {T κ θ t A : ℝ} {m y : ℝ → ℝ}

theorem Dissipation.drop (d : Dissipation T κ θ m y) (u v : ℝ)
    (hu : 0 < u) (huv : u < v) (hv : v ≤ T) :
    IntegrableOn (fun r => κ * m r ^ (-θ) * y r ^ (1+θ)) (Ioc u v) ∧
    y v + (∫ r in Ioc u v, κ * m r ^ (-θ) * y r ^ (1+θ)) ≤ y u := by
  obtain ⟨hi, hle⟩ := d.decay u v hu huv hv
  have he : (fun r => κ * m r ^ (-θ) * y r ^ (1+θ)) =ᵐ[volume.restrict (Ioc u v)]
      (fun r => κ * (y r ^ (1+θ) / m r ^ θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.rpow_neg (d.moment_pos r ⟨hu.trans hr.1, hr.2.trans hv⟩).le]
    ring
  refine ⟨((hi.mono_set Ioc_subset_Icc_self).const_mul κ).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, ← integral_Icc_eq_integral_Ioc]
  exact hle

theorem Dissipation.coefficient (d : Dissipation T κ θ m y)
    (hk : 0 < κ) (hθ : 0 < θ) (ht : 0 < t) (htT : t ≤ T) (hyt : 0 < y t) :
    IntegrableOn (fun r => m r ^ (-θ)) (Ioc 0 t) ∧ 0 < ∫ r in Ioc 0 t, m r ^ (-θ) := by
  have hm : Measurable (fun r => κ * m r ^ (-θ)) :=
    measurable_const.mul (d.measurable.pow_const _)
  have ha : ∀ r ∈ Ioc 0 T, 0 ≤ κ * m r ^ (-θ) := fun r hr =>
    mul_nonneg hk.le (Real.rpow_nonneg (d.moment_pos r hr).le _)
  have hi := bernoulli_integrable hθ _ y hm ha d.nonneg d.drop ht htT hyt
  have hi' : IntegrableOn (fun r => m r ^ (-θ)) (Ioc 0 t) := by
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
      using hi.const_mul κ⁻¹
  refine ⟨hi', ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae _ hi']
  · have he : Ioc 0 t ⊆ Function.support (fun r => m r ^ (-θ)) := fun r hr =>
      (Real.rpow_pos_of_pos (d.moment_pos r ⟨hr.1, hr.2.trans htT⟩) _).ne'
    apply lt_of_lt_of_le _ (measure_mono he)
    rw [Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr ht
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      Real.rpow_nonneg (d.moment_pos r ⟨hr.1, hr.2.trans htT⟩).le _

/-- General inverse-power estimate up to time t, including an infinite clock. -/
theorem Dissipation.bound (d : Dissipation T κ θ m y)
    (hk : 0 < κ) (hθ : 0 < θ) (ht : 0 < t) (htT : t ≤ T) :
    y t ≤ (θ * κ * ∫ r in Ioc 0 t, m r ^ (-θ)) ^ (-1 / θ) := by
  have ha : ∀ r ∈ Ioc 0 T, 0 ≤ κ * m r ^ (-θ) := fun r hr =>
    mul_nonneg hk.le (Real.rpow_nonneg (d.moment_pos r hr).le _)
  rcases (d.nonneg t ⟨ht,htT⟩).eq_or_lt with h0 | hyt
  · rw [← h0]
    apply Real.rpow_nonneg
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc ?_)
    exact fun r hr => Real.rpow_nonneg (d.moment_pos r ⟨hr.1,hr.2.trans htT⟩).le _
  obtain ⟨_,hi⟩ := d.coefficient hk hθ ht htT hyt
  rw [mul_assoc, ← integral_const_mul]
  exact bernoulli_integral hθ (fun r => κ * m r ^ (-θ)) y ha d.nonneg d.drop ht htT
    (by rw [integral_const_mul]; exact mul_pos hk hi)

/-- Apply any positive lower bound on the integral when y(t) is nonzero. -/
theorem Dissipation.compare (d : Dissipation T κ θ m y)
    (hk : 0 < κ) (hθ : 0 < θ) (ht : 0 < t) (htT : t ≤ T)
    (hA : 0 < A) {B : ℝ} (hB : 0 < B)
    (hc : IntegrableOn (fun r => m r ^ (-θ)) (Ioc 0 t) →
      A ^ (-θ) * B ≤ ∫ r in Ioc 0 t, m r ^ (-θ)) :
    y t ≤ (θ * κ)^(-1/θ) * A * B^(-1/θ) := by
  rcases (d.nonneg t ⟨ht,htT⟩).eq_or_lt with h0 | hyt
  · rw [← h0]; positivity
  have hb := hc (d.coefficient hk hθ ht htT hyt).1
  apply le_trans (d.bound hk hθ ht htT)
  calc
    _ ≤ (θ * κ * (A ^ (-θ) * B)) ^ (-1 / θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hb (by positivity)) (by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hB.le, ← Real.rpow_mul hA.le,
        show -θ * (-1/θ) = 1 by field_simp, Real.rpow_one, mul_assoc]

end Fisher
