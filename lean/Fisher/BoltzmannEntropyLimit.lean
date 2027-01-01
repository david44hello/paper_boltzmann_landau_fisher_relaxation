-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannGrowth
public import Fisher.ZeroLog
public import Fisher.PositiveShift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Povzner

variable {F : ℕ → Density} {f : Density} {b : Kernel} {γ : ℝ} {B : ℕ → Kernel} {p : ℕ → ℝ}

theorem pre_tendsto (ht : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (f v))) :
    ∀ᵐ e ∂eventMeasure, Tendsto (fun n => pairDensity (F n) (pre e)) atTop
      (𝓝 (pairDensity f (pre e))) := by
  have h : ∀ᵐ z : V × V, Tendsto (fun n => pairDensity (F n) z) atTop (𝓝 (pairDensity f z)) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hx hy
    exact hx.mul hy
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem post_tendsto (ht : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (f v))) :
    ∀ᵐ e ∂eventMeasure, Tendsto (fun n => pairDensity (F n) (after e)) atTop
      (𝓝 (pairDensity f (after e))) :=
  reverse_preserving.quasiMeasurePreserving.ae (pre_tendsto ht)

theorem pre_distinct : ∀ᵐ e ∂eventMeasure, 0 < ‖e.1.1-e.1.2‖ := by
  have h : ∀ᵐ z : V × V, 0 < ‖z.1-z.2‖ := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm
    exact ae_of_all _ fun v => ((volume : Measure V).ae_ne v).mono fun _ hw =>
      norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem angle_interval (e : Event) : angle e.1.1 e.1.2 e.2 ∈ Icc (-1:ℝ) 1 := by
  have hn : ‖normal (e.1.1-e.1.2)‖ ≤ 1 := by
    unfold normal
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases hz : ‖e.1.1-e.1.2‖ = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  apply abs_le.mp
  unfold angle
  exact (abs_real_inner_le_norm _ _).trans (by rwa [sphere_unit,mul_one])

theorem cross_tendsto (hp : Tendsto p atTop (𝓝 γ))
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, Tendsto (fun n => symm (B n) x) atTop (𝓝 (symm b x))) :
    ∀ᵐ e ∂eventMeasure, Tendsto (fun n => crossSection (p n) (B n) e) atTop
      (𝓝 (crossSection γ b e)) := by
  filter_upwards [pre_distinct] with e he
  exact (tendsto_const_nhds.rpow hp (Or.inl he.ne')).mul (hb _ (angle_interval e))

theorem boltz_diss_liminf (h : AngularKernel b) (hb : ∀ n, AngularKernel (B n))
    (hp : ∀ n v, 0 < F n v)
    (hi : ∀ n, Integrable (entropyIntegrand (p n) (B n) (F n)) eventMeasure)
    (ht : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (f v)))
    (hc : ∀ᵐ e ∂eventMeasure, Tendsto (fun n => crossSection (p n) (B n) e) atTop
      (𝓝 (crossSection γ b e))) :
    boltzProduction γ b f ≤ liminf (fun n => ENNReal.ofReal
      (Povzner.dissipation (p n) (B n) (F n))) atTop := by
  let G := fun n e => ENNReal.ofReal (entropyIntegrand (p n) (B n) (F n) e)
  have hm (n : ℕ) : AEMeasurable (G n) eventMeasure :=
    (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf (n : ℕ) (z : V × V) : 0 < pairDensity (F n) z := mul_pos (hp n _) (hp n _)
  have hnn (n : ℕ) (e : Event) : 0 ≤ entropyIntegrand (p n) (B n) (F n) e :=
    mul_nonneg (cross_nonneg (hb n) _ _) (entropy_nonneg (hf n _) (hf n _))
  have he (n : ℕ) : ENNReal.ofReal (Povzner.dissipation (p n) (B n) (F n)) =
      (4:ℝ≥0∞)⁻¹ * ∫⁻ e, G n e ∂eventMeasure := by
    rw [Povzner.dissipation,ENNReal.ofReal_div_of_pos (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hnn n)), div_eq_mul_inv,mul_comm]
    norm_num [G]
  simp_rw [he]
  rw [boltzProduction,div_eq_mul_inv,mul_comm,ENNReal.liminf_const_mul_of_ne_top (by finiteness)]
  apply mul_le_mul_right
  apply le_trans _ (lintegral_liminf_le' (u := atTop) hm)
  apply lintegral_mono_ae
  filter_upwards [pre_tendsto ht, post_tendsto ht, hc] with e h₁ h₂ h₃
  have hL := production_lower (fun n => hf n (pre e)) (fun n => hf n (after e)) h₁ h₂
  have hmul (n : ℕ) : G n e = ENNReal.ofReal (crossSection (p n) (B n) e) *
      ENNReal.ofReal ((pairDensity (F n) (pre e) - pairDensity (F n) (after e)) *
        Real.log (pairDensity (F n) (pre e) / pairDensity (F n) (after e))) :=
    ENNReal.ofReal_mul (cross_nonneg (hb n) _ _)
  simp_rw [hmul]
  exact scaled_negligible hL h₃ (cross_nonneg h _ _) le_rfl

end Fisher
