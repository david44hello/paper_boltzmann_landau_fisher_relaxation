-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- A positive-width window for the truncated high-Fisher estimate. -/
theorem heat_truncated {u M s θ : ℝ} (hu : 8 ≤ u) (hM : 0 < M)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (D : ℝ → ℝ) (hd : IntegrableOn D (Ioc (4/u) (8/u)))
    (hl : ∀ r ∈ Ioc (4/u) (8/u),
      M * (r/8*u^2) / (1+r/8*u) / 2 * (1/1700*r^(-1-s)) ≤ D r) :
    1/1700 / 64 * M * u^(1+θ) ≤ ∫ r in Ioc (4/u) (8/u), D r := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := hθ.le.trans hθs
  have hθ1 : θ ≤ 1 := hθs.trans hs.le
  have h8 : (8 : ℝ) ^ θ ≤ 8 := by
    calc
      (8 : ℝ) ^ θ ≤ (8 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 8 := Real.rpow_one _
  let c : ℝ := M * u^2 / (32 * 1700) * (u^θ / 8)
  have hpoint : ∀ r ∈ Ioc (4/u) (8/u), c ≤ D r := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by positivity : 0 < 4/u) hr.1
    have hru : r * u ≤ 8 := (le_div_iff₀ hu0).mp hr.2
    have hden : 1 + r/8*u ≤ 2 := by linarith only [hru]
    have hden0 : 0 < 1 + r/8*u := by positivity
    have hur : u / 8 ≤ 1 / r := by
      rw [le_div_iff₀ hr0]
      linarith only [hru]
    have hpow : u^θ / 8 ≤ r ^ (-s) := by
      calc
        u^θ / 8 ≤ u^θ / (8 : ℝ)^θ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h8
        _ = (u / 8)^θ := by
          rw [Real.div_rpow hu0.le (by norm_num)]
        _ ≤ (u / 8)^s :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hθs
        _ ≤ (1 / r)^s :=
          Real.rpow_le_rpow (by positivity) hur hs0
        _ = r ^ (-s) := by
          rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hr0.le,
            Real.one_rpow, one_div, Real.rpow_neg hr0.le]
    have hexp : r ^ (-s) = r * r ^ (-1-s) := by
      rw [show -s = (1 : ℝ) + (-1-s) by ring,
        Real.rpow_add hr0, Real.rpow_one]
    calc
      c ≤ M * u^2 / (32 * 1700) * r ^ (-s) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = M * (r/8*u^2) / 2 / 2 * (1/1700*r^(-1-s)) := by
        rw [hexp]
        ring
      _ ≤ M * (r/8*u^2) / (1+r/8*u) / 2 * (1/1700*r^(-1-s)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hden0 hden)
          (by norm_num)
      _ ≤ D r := hl r hr
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioc (4/u) (8/u)) := by
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hlen : 0 ≤ 8/u - 4/u := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by norm_num) hu0.le)
  calc
    1/1700 / 64 * M * u^(1+θ) = ∫ _r in Ioc (4/u) (8/u), c := by
      rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
        max_eq_left hlen, Real.rpow_add hu0, Real.rpow_one]
      unfold c
      field_simp <;> ring
    _ ≤ ∫ r in Ioc (4/u) (8/u), D r :=
      setIntegral_mono_on hc hd measurableSet_Ioc hpoint

end Fisher
