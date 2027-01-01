-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

theorem clock_power {A B θ t : ℝ} {m : ℝ → ℝ}
    (hA : 0 < A) (hθ : 0 < θ) (ht : 0 < t)
    (hi : IntegrableOn (fun r => m r ^ (-θ)) (Ioc 0 t))
    (hm : ∀ r ∈ Ioc 0 t, 0 < m r)
    (hbound : ∀ r ∈ Ioc 0 t, m r ≤ A * (1+r))
    (hB : B ≤ ∫ r in Ioc 0 t, (1+r)^(-θ)) :
    A ^ (-θ) * B ≤ ∫ r in Ioc 0 t, m r ^ (-θ) := by
  have hbase : ContinuousOn (fun r : ℝ => 1 + r) (Icc 0 t) := by
    fun_prop
  have hc : ContinuousOn (fun r : ℝ => A ^ (-θ) * (1+r) ^ (-θ)) (Icc 0 t) := by
    refine continuousOn_const.mul (hbase.rpow_const ?_)
    intro r hr
    exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos hr.1))
  have hj : IntegrableOn (fun r : ℝ => A ^ (-θ) * (1+r) ^ (-θ)) (Ioc 0 t) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    A ^ (-θ) * B ≤ A ^ (-θ) * (∫ r in Ioc 0 t, (1+r)^(-θ)) :=
      mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hA.le _)
    _ = ∫ r in Ioc 0 t, A ^ (-θ) * (1+r) ^ (-θ) := by
      rw [integral_const_mul]
    _ ≤ ∫ r in Ioc 0 t, m r ^ (-θ) := by
      refine setIntegral_mono_on hj hi measurableSet_Ioc ?_
      intro r hr
      have hr' : 0 ≤ 1 + r := add_nonneg zero_le_one hr.1.le
      rw [← Real.mul_rpow hA.le hr']
      exact Real.rpow_le_rpow_of_nonpos (hm r hr) (hbound r hr) (neg_nonpos.mpr hθ.le)

theorem clock_constant {A θ t : ℝ} {m : ℝ → ℝ}
    (hA : 0 < A) (hθ : 0 < θ) (ht : 0 < t)
    (hi : IntegrableOn (fun r => m r ^ (-θ)) (Ioc 0 t))
    (hm : ∀ r ∈ Ioc 0 t, 0 < m r)
    (hbound : ∀ r ∈ Ioc 0 t, m r ≤ A) :
    A ^ (-θ) * t ≤ ∫ r in Ioc 0 t, m r ^ (-θ) := by
  have hc : ContinuousOn (fun _ : ℝ => A ^ (-θ)) (Icc 0 t) :=
    continuousOn_const
  have hj : IntegrableOn (fun _ : ℝ => A ^ (-θ)) (Ioc 0 t) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    A ^ (-θ) * t = ∫ _r in Ioc 0 t, A ^ (-θ) := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left ht.le,
        smul_eq_mul, mul_comm]
    _ ≤ ∫ r in Ioc 0 t, m r ^ (-θ) := by
      refine setIntegral_mono_on hj hi measurableSet_Ioc ?_
      intro r hr
      exact Real.rpow_le_rpow_of_nonpos (hm r hr) (hbound r hr) (neg_nonpos.mpr hθ.le)

end Fisher
