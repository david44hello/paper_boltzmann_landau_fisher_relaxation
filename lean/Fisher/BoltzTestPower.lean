-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestRate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

/-- The inverse-power angular perturbation has finite second moment
throughout the subcritical exponent range. -/
theorem sinePower_kernel {s' : ℝ} (hs : s' < 1) : AngularKernel (sinePower s') := by
  have hm : Measurable (sinePower s') := by unfold sinePower; fun_prop
  refine ⟨hm, fun c hc => Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hc.2) (by norm_num)) _, ?_⟩
  have hi : IntervalIntegrable (fun x => x ^ (-s')) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hj : IntervalIntegrable (fun c : ℝ => (1-c) ^ (-s')) volume (-1) 1 := by
    convert (hi.comp_sub_left 1).symm using 1 <;> norm_num
  have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hj
  refine ((hk.integrable.div_const ((2:ℝ) ^ (-s'))).const_mul 4).mono'
    ((measurable_const.sub (measurable_id.pow_const (2 : ℕ))).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (1:ℝ))]
    with c hc hne
  have ht := sub_pos.mpr (lt_of_le_of_ne hc.2 hne)
  have ht' : 0 < (1-c) / 2 := half_pos ht
  have he : ((1-c) / 2) ^ (-s') = ((1-c) / 2) ^ (-1-s') * ((1-c) / 2) := by
    rw [← Real.rpow_add_one ht'.ne', show -1-s'+1 = -s' by ring]
  have h : (1-c^2) * sinePower s' c = (2*(1+c)) * ((1-c) / 2) ^ (-s') := by
    rw [he, sinePower]
    ring
  have hl : 0 ≤ 2*(1+c) := by linarith [hc.1]
  have hu : 2*(1+c) ≤ 4 := by linarith [hc.2]
  rw [h, Real.norm_of_nonneg (mul_nonneg hl (Real.rpow_nonneg ht'.le _)),
    Real.div_rpow ht.le (by norm_num)]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- Measurability, uniform quadratic growth and pointwise convergence for
vanishing angular perturbations. No sign constraint on the coefficients
is needed for convergence of the angular averages. -/
theorem power_pairing_data {b : Kernel} (hb : AngularKernel b) {s' : ℝ} (hs' : s' < 1)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    let Aₙ := fun n => A (fun c => b c + η n * sinePower s' c) ψ
    let C := 2 * hessianSup ψ * (B₂ b + B₂ (sinePower s'))
    0 ≤ C ∧ (∀ᶠ n in atTop, Measurable (Aₙ n) ∧ ∀ᵐ z, |Aₙ n z| ≤ C * ‖z.1-z.2‖ ^ 2) ∧
      (∀ᵐ z, Tendsto (fun n => Aₙ n z) atTop (𝓝 (A b ψ z))) := by
  have hd := sinePower_kernel hs'
  have hH := hessianSup_nonneg ψ
  have hB := B_nonneg hb
  have hD := B_nonneg hd
  dsimp only
  refine ⟨by positivity, ?_, .of_forall (A_limit hb hd hs hc hη)⟩
  have h₁ : ∀ᶠ n in atTop, |η n| < 1 := hη.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  filter_upwards [h₁] with n hn
  rw [funext (A_add_smul hb hd hs hc (η n))]
  refine ⟨(measurable_A hb hs.continuous).add
    (measurable_const.mul (measurable_A hd hs.continuous)), .of_forall fun z => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (A_bound hb hs hc z)
    ((mul_le_of_le_one_left (abs_nonneg _) hn.le).trans (A_bound hd hs hc z))).trans ?_
  exact le_of_eq (by ring)

end Fisher.BoltzTest
