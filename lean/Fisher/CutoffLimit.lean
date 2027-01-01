-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Pass a linear weighted estimate from bounded to unbounded nonnegative kernels. -/
theorem cutoff_limit {X : Type} [MeasurableSpace X] (μ : Measure X) (g b : X → ℝ)
    {C : ℝ} (hpos : ∀ᵐ x ∂μ, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hi : ∀ n : ℕ, Integrable (fun x => g x * min (b x) (n:ℝ)) μ)
    (hC : ∀ n : ℕ, (∫ x, g x * min (b x) (n:ℝ) ∂μ) ≤ C) :
    Integrable (fun x => g x * b x) μ ∧ (∫ x, g x * b x ∂μ) ≤ C := by
  let f : ℕ → X → ℝ := fun n x => g x * min (b x) (n : ℝ)
  have hf : ∀ n, Integrable (f n) μ := hi
  have hfn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x := by
    intro n
    filter_upwards [hpos, hb] with x hx hy
    exact mul_nonneg hx (le_min hy (Nat.cast_nonneg n))
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ g x * b x := by
    filter_upwards [hpos, hb] with x hx hy
    exact mul_nonneg hx hy
  have hC0 : 0 ≤ C :=
    (integral_nonneg_of_ae (hfn 0)).trans (hC 0)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x * b x)) := by
    refine ae_of_all μ fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (b x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have hbm : b x ≤ (m : ℝ) := hn.le.trans (Nat.cast_le.mpr hm)
    simp only [f, min_eq_left hbm]
  have hmeas : AEStronglyMeasurable (fun x => g x * b x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hf n).aestronglyMeasurable) hlim
  let F : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x)
  have hFm : ∀ n, AEMeasurable (F n) μ :=
    fun n => (hf n).aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ x ∂μ, Monotone (fun n => F n x) := by
    filter_upwards [hpos] with x hx
    intro i j hij
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl (Nat.cast_le.mpr hij)) hx)
  have hsup : ∀ᵐ x ∂μ, ENNReal.ofReal (g x * b x) = ⨆ n, F n x := by
    filter_upwards [hpos] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (b x)
    apply le_antisymm
    · refine le_iSup_of_le n ?_
      simp only [F, f, min_eq_left hn.le, le_refl]
    · refine iSup_le fun n => ?_
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hx)
  have hbound : (∫⁻ x, ENNReal.ofReal (g x * b x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, ⨆ n, F n x ∂μ := lintegral_congr_ae hsup
      _ = ⨆ n, ∫⁻ x, F n x ∂μ := lintegral_iSup' hFm hmono
      _ ≤ ENNReal.ofReal C := by
        refine iSup_le fun n => ?_
        change (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≤ ENNReal.ofReal C
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hfn n)]
        exact ENNReal.ofReal_le_ofReal (hC n)
  have hint : Integrable (fun x => g x * b x) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc
      (∫⁻ x, ENNReal.ofReal ‖g x * b x‖ ∂μ) =
          ∫⁻ x, ENNReal.ofReal (g x * b x) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hnonneg] with x hx
        simp only [Real.norm_eq_abs, abs_of_nonneg hx]
      _ ≤ ENNReal.ofReal C := hbound
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hC0).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact hbound

end Fisher
