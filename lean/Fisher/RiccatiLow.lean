-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Dissipation integrated on [1/2,1] for low Fisher data and a cutoff. -/
theorem heat_low {M u s θ : ℝ} (hM : 0 < M) (hu : 0 ≤ u) (hu8 : u ≤ 8)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (D : ℝ → ℝ) (hi : IntegrableOn D (Ioc (1/2) 1))
    (hl : ∀ r ∈ Ioc (1/2:ℝ) 1,
      (1-Real.exp (-10*r)) * (M*u) / 2 * (1/1700*r^(-1-s)) ≤ D r) :
    1/1700 / 64 * M * u^(1+θ) ≤ ∫ r in Ioc (1/2:ℝ) 1, D r := by
  have huθ : u ^ θ ≤ (8 : ℝ) := by
    calc
      u ^ θ ≤ (8 : ℝ) ^ θ := Real.rpow_le_rpow hu hu8 hθ.le
      _ ≤ (8 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hθs.trans hs.le)
      _ = 8 := Real.rpow_one _
  have hc : IntegrableOn (fun _ : ℝ => M * u / (4 * 1700))
      (Ioc (1/2 : ℝ) 1) := by
    apply integrableOn_const
    · simp [Real.volume_Ioc]
    · change ‖M * u / (4 * 1700)‖ₑ ≠ ∞
      simp
  calc
    1/1700 / 64 * M * u^(1+θ) ≤ 1/1700 / 64 * M * (u * 8) := by
      rw [Real.rpow_add_of_nonneg hu (by norm_num : (0 : ℝ) ≤ 1) hθ.le,
        Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left huθ hu) (by positivity)
    _ = ∫ _r in Ioc (1/2 : ℝ) 1, M * u / (4 * 1700) := by
      rw [setIntegral_const, smul_eq_mul]
      change _ = (volume (Ioc (1/2 : ℝ) 1)).toReal * (M * u / (4 * 1700))
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      ring
    _ ≤ ∫ r in Ioc (1/2 : ℝ) 1, D r := by
      apply setIntegral_mono_on hc hi measurableSet_Ioc
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hrpow : 1 ≤ r ^ (-1 - s) := by
        calc
          (1 : ℝ) = r ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ r ^ (-1 - s) :=
            Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 (by linarith)
      have hexp : Real.exp (-10 * r) ≤ 1 / 2 := by
        have hlarge : 2 ≤ Real.exp (10 * r) := by
          calc
            (2 : ℝ) ≤ 10 * r + 1 := by linarith [hr.1]
            _ ≤ Real.exp (10 * r) := Real.add_one_le_exp _
        rw [show -10 * r = -(10 * r) by ring, Real.exp_neg]
        simpa only [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlarge)
      have hdiff : 1 / 2 ≤ 1 - Real.exp (-10 * r) := by linarith
      have hdiff0 : 0 ≤ 1 - Real.exp (-10 * r) := by linarith
      have hMu : 0 ≤ M * u := mul_nonneg hM.le hu
      calc
        M * u / (4 * 1700) = (1/2) * (M*u) / 2 * (1/1700 * 1) := by
          ring
        _ ≤ (1-Real.exp (-10*r)) * (M*u) / 2 * (1/1700*r^(-1-s)) := by
          exact mul_le_mul
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiff hMu) (by norm_num))
            (mul_le_mul_of_nonneg_left hrpow (by norm_num))
            (by norm_num)
            (div_nonneg (mul_nonneg hdiff0 hMu) (by norm_num))
        _ ≤ D r := hl r hr

end Fisher
