-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterCutIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p c : ℝ}

theorem cosParam_spec (hp : 1 ≤ p) (hc : c ∈ Ico (-1:ℝ) 1) :
    cosParam p c ∈ Ico (0:ℝ) 1 ∧ theta p (cosParam p c) = arccos c := by
  rcases hc.1.eq_or_lt with e | h
  · subst c
    simp [cosParam, theta_zero]
  have hθ : arccos c ∈ Ioo (0:ℝ) π := ⟨arccos_pos.mpr hc.2, arccos_lt_pi.mpr h⟩
  rw [cosParam, ite_eq_right h.ne']
  exact ⟨Ioo_subset_Ico_self (angleParam_mem hp hθ), theta_angleParam hp hθ⟩

theorem continuousOn_cosParam (hp : 1 ≤ p) : ContinuousOn (cosParam p) (Ico (-1) 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with e | h
  · subst c
    change Tendsto _ _ (𝓝 (cosParam p (-1)))
    rw [show cosParam p (-1) = 0 by simp [cosParam]]
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ha.trans_le (cosParam_spec hp hz).1.1
    · intro b hb
      obtain ⟨u, hu, hub⟩ := exists_between (lt_min hb zero_lt_one)
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu, (lt_min_iff.mp hub).2⟩
      have hθ : theta p u < arccos (-1) := by
        rw [arccos_neg_one]
        exact (theta_mem hp hu').2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_arccos.continuousAt.eventually (lt_mem_nhds hθ))] with z hz hθz
      obtain ⟨hx, he⟩ := cosParam_spec hp hz
      apply lt_trans _ (lt_min_iff.mp hub).1
      apply lt_of_not_ge
      intro hle
      have ha := (strictAntiOn_theta hp).antitoneOn (Ioo_subset_Icc_self hu')
        (Ico_subset_Icc_self hx) hle
      rw [he] at ha
      exact (not_lt.mpr ha) hθz
  have hθ : arccos c ∈ Ioo (0:ℝ) π := ⟨arccos_pos.mpr hc.2, arccos_lt_pi.mpr h⟩
  have ha := (hasDerivAt_angleParam hp hθ).continuousAt.comp (x := c) continuous_arccos.continuousAt
  apply ContinuousAt.continuousWithinAt
  apply ha.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z hz
  exact ite_eq_right (show z ≠ -1 from ne_of_gt hz)

theorem physicalKernel_eq (hp : 1 ≤ p) (hc : c ∈ Ioo (-1:ℝ) 1) :
    physicalKernel p c = angularKernel p c := by
  have hθ : arccos c ∈ Ioo (0:ℝ) π := ⟨arccos_pos.mpr hc.2, arccos_lt_pi.mpr hc.1⟩
  rw [physicalKernel, cosParam, ite_eq_right hc.1.ne', regularKernel_eq hp (angleParam_mem hp hθ)]
  rfl

theorem physicalKernel_neg_one (hp : 1 ≤ p) :
    physicalKernel p (-1) = 1 / (4 * (angleIntegral p 0)^2) := by
  simp [physicalKernel, cosParam, regularKernel_zero hp]

theorem continuousOn_physicalKernel (hp : 1 ≤ p) :
    ContinuousOn (physicalKernel p) (Ico (-1) 1) :=
  (continuousOn_regularKernel hp).comp (continuousOn_cosParam hp) fun _ h => (cosParam_spec hp h).1

theorem tendsto_angularKernel_neg_one (hp : 1 ≤ p) :
    Tendsto (angularKernel p) (𝓝[>] (-1)) (𝓝 (1 / (4 * (angleIntegral p 0)^2))) := by
  have h : (-1:ℝ) ∈ Ico (-1:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [← physicalKernel_neg_one hp]
  have he : Ioo (-1:ℝ) 1 ∈ 𝓝[>] (-1:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have ht := (continuousOn_physicalKernel hp _ h).mono_of_mem_nhdsWithin
    (mem_of_superset he Ioo_subset_Ico_self)
  exact ht.tendsto.congr' (eventually_of_mem he fun _ hc => physicalKernel_eq hp hc)

theorem physical_comparison (hp : 1 < p) (hc : c ∈ Ico (-1:ℝ) 1) :
    cLower p * powerKernel (s p) c ≤ physicalKernel p c ∧
      physicalKernel p c ≤ cUpper p * powerKernel (s p) c := by
  rcases hc.1.eq_or_lt with e | h
  · subst c
    have ht := tendsto_angularKernel_neg_one hp.le
    rw [← physicalKernel_neg_one hp.le] at ht
    have hw : ContinuousAt (powerKernel (s p)) (-1) := by
      unfold powerKernel
      fun_prop (disch := norm_num)
    have hw' := hw.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1:ℝ)))
    have he : ∀ᶠ c in 𝓝[>] (-1:ℝ), cLower p * powerKernel (s p) c ≤ angularKernel p c ∧
        angularKernel p c ≤ cUpper p * powerKernel (s p) c :=
      eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1)) fun _ h => cosine_comparison hp h
    exact ⟨le_of_tendsto_of_tendsto (hw'.const_mul _) ht (he.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto ht (hw'.const_mul _) (he.mono fun _ h => h.2)⟩
  have hc' : c ∈ Ioo (-1:ℝ) 1 := ⟨h, hc.2⟩
  rw [physicalKernel_eq hp.le hc']
  exact cosine_comparison hp hc'

theorem cLower_pos (hp : 1 < p) : 0 < cLower p := by
  unfold cLower
  split <;> positivity

theorem cLower_le_cUpper (hp : 1 < p) : cLower p ≤ cUpper p := by
  obtain ⟨hl, hu⟩ := physical_comparison hp (c := -1) ⟨le_rfl, by norm_num⟩
  exact le_of_mul_le_mul_right (hl.trans hu) (powerKernel_pos (by norm_num))

theorem cUpper_pos (hp : 1 < p) : 0 < cUpper p :=
  (cLower_pos hp).trans_le (cLower_le_cUpper hp)

theorem powerKernel_ge_one (hp : 1 < p) (hc : c ∈ Ico (-1:ℝ) 1) :
    1 ≤ powerKernel (s p) c := by
  apply one_le_rpow_of_pos_of_le_one_of_nonpos
  · linarith [hc.2]
  · linarith [hc.1]
  · linarith [s_pos hp.le]

theorem tendsto_physicalKernel_one (hp : 1 < p) :
    Tendsto (physicalKernel p) (𝓝[<] 1) atTop := by
  have ht : Tendsto (fun c : ℝ => (1-c)/2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun c : ℝ => (1-c)/2) 1 := by fun_prop
      simpa using h.continuousWithinAt (s := Iio 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact div_pos (sub_pos.mpr hc) two_pos
  have hw : Tendsto (powerKernel (s p)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith [s_pos hp.le] : -1 - s p < 0)).comp ht
  refine tendsto_atTop_mono' _ ?_ (hw.const_mul_atTop (cLower_pos hp))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1)] with c hc
  exact (physical_comparison hp (Ioo_subset_Ico_self hc)).1

end Fisher.Scatter
