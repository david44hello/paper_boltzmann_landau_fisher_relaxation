-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxCorrection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

theorem Prepared.positive {g : Density} (hg : Prepared g) (v : V) : 0 < g v := by
  obtain ⟨c, hc, h⟩ := hg.lower
  exact (mul_pos hc (gauss_pos v)).trans_le (h v)

lemma smooth_gauss : ContDiff ℝ ∞ gauss := by
  unfold gauss
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const (2 : ℝ)).exp

/-- Add a Maxwellian reserve to a corrected ratio, then divide by total mass. -/
def restore (u : tests) (δ : ℝ) : Density :=
  (1 + δ)⁻¹ • ((u.val : Density) * gauss + δ • gauss)

lemma restore_apply (u : tests) (δ : ℝ) (v : V) :
    restore u δ v = (u.val v + δ) / (1 + δ) * gauss v := by
  simp only [restore, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  ring

lemma restore_data {u : tests} (hu : testData u = target) {δ : ℝ} (hδ : 0 < δ) :
    data (restore u δ) = target := by
  unfold restore
  rw [data_smul, data_add (bounded_data u.val) (gauss_data_int.smul _), data_smul,
    data_of_normalized gauss_normalized]
  change (1 + δ)⁻¹ • (testData u + δ • target) = _
  rw [hu, show target + δ • target = (1 + δ) • target by rw [add_smul, one_smul],
    inv_smul_smul₀ (by positivity)]

lemma prepared_restore {u : tests} (hu : testData u = target) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (he : 0 < ε) (hl : ∀ v, ε ≤ u.val v + δ) : Prepared (restore u δ) := by
  have hd : ContDiff ℝ ∞ (u.val : Density) := u.property.1
  have hk : HasCompactSupport (u.val : Density) := u.property.2
  have hlow (v : V) : ε / (1 + δ) * gauss v ≤ restore u δ v := by
    rw [restore_apply]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hl v)
      (by positivity)) (gauss_pos v).le
  have hp (v : V) : 0 ≤ restore u δ v :=
    (mul_nonneg (by positivity) (gauss_pos v).le).trans (hlow v)
  refine ⟨normalized_of_data (.of_forall hp) ?_ (restore_data hu hδ), ?_,
    ⟨_, by positivity, hlow⟩, ⟨(‖u.val‖ + δ) / (1 + δ), by positivity, ?_⟩,
    ⟨(1 + δ)⁻¹ * δ, by positivity, ?_⟩⟩
  · exact ((bounded_data u.val).add (gauss_data_int.smul δ)).smul _
  · exact contDiff_const.smul ((hd.mul smooth_gauss).add (contDiff_const.smul smooth_gauss))
  · intro v
    rw [restore_apply]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add_left (u.val.apply_le_norm v) _) (by positivity)) (gauss_pos v).le
  · rw [restore, smul_add, smul_smul, add_sub_cancel_right]
    exact HasCompactSupport.smul_left (f := fun _ => (1 + δ)⁻¹) hk.mul_right

lemma restore_upper (k c : tests) (hk : ∀ v, 0 ≤ k.val v)
    {δ : ℝ} (hδ : ‖c.val‖ ≤ δ) (v : V) :
    restore (k + c) δ v ≤ k.val v * gauss v + 2 * gauss v := by
  have hp := (norm_nonneg _).trans hδ
  rw [restore_apply, ← add_mul]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 1 + δ)).mpr ?_)
    (gauss_pos _).le
  change k.val v + c.val v + δ ≤ _
  nlinarith [hk v, c.val.apply_le_norm v]

/-- Correct a sequence of nonnegative compact smooth ratios with converging
moments. The correction vanishes at every velocity and its increase of the
density is bounded by two Maxwellians, independently of the sequence. -/
theorem normalize_sequence (k : ℕ → tests) (hk : ∀ n v, 0 ≤ (k n).val v)
    (ht : Tendsto (fun n => testData (k n)) atTop (𝓝 target)) :
    ∃ g : ℕ → Density, (∀ n, Prepared (g n)) ∧
      (∀ n v, g n v ≤ (k n).val v * gauss v + 2 * gauss v) ∧
      ∀ v x, Tendsto (fun n => (k n).val v * gauss v) atTop (𝓝 x) →
        Tendsto (fun n => g n v) atTop (𝓝 x) := by
  obtain ⟨R, hR⟩ := exists_correction
  let c := fun n => R (target - testData (k n))
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c, Function.comp_def] using
      (R.continuous.tendsto _).comp ((tendsto_const_nhds (x := target)).sub ht)
  let δ := fun n => ‖(c n).val‖ + 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : ‖(c n).val‖ < δ n := by unfold δ; simp; positivity
  have hn : Tendsto (fun n => ‖(c n).val‖) atTop (𝓝 0) := by
    have he : Continuous (fun u : tests => ‖u.val‖) := by fun_prop
    simpa [Function.comp_def] using (he.tendsto 0).comp hc
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hn.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => restore (k n + c n) (δ n), ?_,
    fun n => restore_upper _ _ (hk n) (hp n).le, ?_⟩
  · intro n
    apply prepared_restore _ ((norm_nonneg _).trans_lt (hp n))
      (sub_pos.mpr (hp n))
    · intro v
      change _ ≤ (k n).val v + (c n).val v + δ n
      linarith [hk n v, (c n).val.neg_norm_le_apply v]
    · rw [map_add, show testData (c n) = _ from hR _, add_sub_cancel]
  · intro v x hx
    have hv : Tendsto (fun n => (c n).val v) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
          (fun n => norm_nonneg _) (fun n => (c n).val.norm_coe_le_norm v))
    have h := ((hx.add (hv.mul_const (gauss v))).add (hδ.mul_const (gauss v))).div
      (tendsto_const_nhds.add hδ) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [zero_mul, add_zero, div_one] at h
    refine h.congr' (.of_forall fun n => ?_)
    simp only [Pi.div_apply]
    rw [restore_apply]
    change _ = ((k n).val v + (c n).val v + δ n) / (1 + δ n) * gauss v
    ring

end Fisher.InitApprox
