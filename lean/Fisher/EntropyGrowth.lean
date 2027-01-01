-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Time dependent moment estimate with an integrable coefficient. -/
theorem entropy_gronwall {T H C : ℝ} (hT : 0 < T) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (m D : ℝ → ℝ) (hc : ContinuousOn m (Icc 0 T)) (hm : 0 ≤ m 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt m d t ∧ d ≤ D t*m t + C)
    (hD : ContinuousOn D (Ioc 0 T)) (hn : ∀ t ∈ Ioc 0 T, 0 ≤ D t)
    (hi : IntegrableOn D (Ioc 0 T)) (hI : (∫ t in Ioc 0 T, D t) ≤ H) :
    m T ≤ Real.exp H * (m 0 + C*T) := by
  let A : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, D r
  have hAc : ContinuousOn A (Icc 0 T) := by
    have hi' : IntegrableOn D (uIcc 0 T) := by
      rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hi
    rw [← uIcc_of_le hT.le]
    exact intervalIntegral.continuousOn_primitive_interval hi'
  have hA0 : A 0 = 0 := by
    simp [A]
  have hAT : A T ≤ H := by
    unfold A
    rw [intervalIntegral.integral_of_le hT.le]
    exact hI
  have hAn : ∀ t ∈ Ioo 0 T, 0 ≤ A t := by
    intro t ht
    unfold A
    rw [intervalIntegral.integral_of_le ht.1.le]
    apply setIntegral_nonneg measurableSet_Ioc
    intro r hr
    exact hn r ⟨hr.1, hr.2.trans ht.2.le⟩
  have hAd : ∀ t ∈ Ioo 0 T, HasDerivAt A (D t) t := by
    intro t ht
    have htmem : Ioc (0 : ℝ) T ∈ 𝓝 t :=
      Ioc_mem_nhds ht.1 ht.2
    have hint : IntervalIntegrable D volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      exact hi.mono_set (Ioc_subset_Ioc le_rfl ht.2.le)
    exact intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioc 0 T, htmem, hi.aestronglyMeasurable⟩
      (hD.continuousAt htmem)
  let F : ℝ → ℝ := fun t => Real.exp (-A t) * m t - C * t
  have hFc : ContinuousOn F (Icc 0 T) := by
    have hec : ContinuousOn (fun t => Real.exp (-A t)) (Icc 0 T) :=
      Real.continuous_exp.comp_continuousOn hAc.neg
    have hlin : Continuous (fun t : ℝ => C * t) :=
      continuous_const.mul continuous_id
    exact (hec.mul hc).sub hlin.continuousOn
  have hFd : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨d, hmd, hdle⟩ := hd t ht
    have he : HasDerivAt (fun s => Real.exp (-A s))
        (Real.exp (-A t) * (-D t)) t :=
      (hAd t ht).neg.exp
    have hCt : HasDerivAt (fun s : ℝ => C * s) C t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul C
    have hexp : Real.exp (-A t) ≤ 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (neg_nonpos.mpr (hAn t ht)))
    refine ⟨_, (he.mul hmd).sub hCt, ?_⟩
    calc
      _ = Real.exp (-A t) * (d - D t * m t) - C := by ring
      _ ≤ 0 := by
        apply sub_nonpos.mpr
        calc
          Real.exp (-A t) * (d - D t * m t)
              ≤ Real.exp (-A t) * C :=
            mul_le_mul_of_nonneg_left (by linarith only [hdle])
              (Real.exp_pos _).le
          _ ≤ C := mul_le_of_le_one_left hC hexp
  have hanti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hFc ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hdt, _⟩ := hFd t ht
      exact hdt.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hdt, hdle⟩ := hFd t ht
      rw [hdt.deriv]
      exact hdle
  have hFT : F T ≤ F 0 :=
    hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have hbound : Real.exp (-A T) * m T ≤ m 0 + C * T := by
    apply sub_le_iff_le_add.mp
    simpa only [F, hA0, neg_zero, Real.exp_zero, one_mul, mul_zero, sub_zero]
      using hFT
  calc
    m T = Real.exp (A T) * (Real.exp (-A T) * m T) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (A T) * (m 0 + C * T) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ ≤ Real.exp H * (m 0 + C * T) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAT)
        (add_nonneg hm (mul_nonneg hC hT.le))

end Fisher
