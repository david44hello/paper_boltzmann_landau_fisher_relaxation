-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma heat_window_pointwise {u M s r : ℝ} (hu : 0 < u) (hM : 0 < M)
    (hr : r ∈ Ioc 0 (8/u)) :
    M * u^2 / (32 * 1700) * r^(-s) ≤
      M * (r/8*u^2) / (1+r/8*u) / 2 * (1/1700*r^(-1-s)) := by
  have hr0 : 0 < r := hr.1
  have hru : r * u ≤ 8 := (le_div_iff₀ hu).mp hr.2
  have hden : 1 + r/8*u ≤ 2 := by linarith
  have hpow : r * r^(-1-s) = r^(-s) := by
    calc
      r * r^(-1-s) = r^(1:ℝ) * r^(-1-s) := by rw [Real.rpow_one]
      _ = r^(-s) := by
        rw [← Real.rpow_add hr0, show (1:ℝ) + (-1-s) = -s by ring]
  calc
    M * u^2 / (32 * 1700) * r^(-s) =
        M * (r/8*u^2) / 2 / 2 * (1/1700*r^(-1-s)) := by
      rw [← hpow]
      ring
    _ ≤ M * (r/8*u^2) / (1+r/8*u) / 2 * (1/1700*r^(-1-s)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma heat_window_identity {u M s : ℝ} (hu : 0 < u) (hs : s < 1) :
    M * u^2 / (32 * 1700) * ((8/u)^(1-s) / (1-s)) =
      1/1700 / (4 * (1-s)) * M * u * (u/8)^s := by
  have hbase : 0 < 8/u := by positivity
  have hs1 : 0 < 1-s := by linarith
  have hus : 0 < u^s := by positivity
  have h8s : 0 < (8:ℝ)^s := by positivity
  rw [Real.rpow_sub hbase, Real.rpow_one,
    Real.div_rpow (by norm_num : (0:ℝ) ≤ 8) hu.le,
    Real.div_rpow hu.le (by norm_num : (0:ℝ) ≤ 8)]
  field_simp <;> ring

open intervalIntegral in
private lemma heat_window_integral {u M s : ℝ} (hu : 0 < u) (hs : s < 1) :
    (∫ r in Ioc 0 (8/u), M * u^2 / (32 * 1700) * r^(-s)) =
      1/1700 / (4 * (1-s)) * M * u * (u/8)^s := by
  have hbase : 0 ≤ 8/u := by positivity
  have hneg : -1 < -s := by linarith
  have hint : (∫ r in (0:ℝ)..(8/u), r^(-s)) =
      ((8/u)^(-s+1) - (0:ℝ)^(-s+1)) / (-s+1) := by
    apply integral_rpow
    exact Or.inl hneg
  rw [MeasureTheory.integral_const_mul,
    ← intervalIntegral.integral_of_le hbase, hint,
    show -s + 1 = 1-s by ring,
    Real.zero_rpow (by linarith : 1-s ≠ 0), sub_zero]
  exact heat_window_identity hu hs

private lemma heat_window_integrable {u M s : ℝ} (hu : 0 < u) (hM : 0 < M)
    (hs : s < 1) :
    IntegrableOn (fun r : ℝ => M * u^2 / (32 * 1700) * r^(-s))
      (Ioc 0 (8/u)) := by
  have hs1 : 0 < 1-s := by linarith
  have hp : 0 < 1/1700 / (4 * (1-s)) * M * u * (u/8)^s := by
    positivity
  by_contra h
  have hz : (∫ r in Ioc 0 (8/u), M * u^2 / (32 * 1700) * r^(-s)) = 0 :=
    MeasureTheory.integral_undef h
  rw [heat_window_integral hu hs] at hz
  exact hp.ne' hz

private lemma heat_window_exponent {u M s θ : ℝ} (hu : 8 ≤ u) (hM : 0 < M)
    (hθs : θ ≤ s) (hs : s < 1) :
    1/1700 / (4 * (8:ℝ)^θ * (1-s)) * M * u^(1+θ) ≤
      1/1700 / (4 * (1-s)) * M * u * (u/8)^s := by
  have hu0 : 0 < u := by linarith
  have hs1 : 0 < 1-s := by linarith
  have h8θ : 0 < (8:ℝ)^θ := by positivity
  have hub : 1 ≤ u/8 := by linarith
  calc
    1/1700 / (4 * (8:ℝ)^θ * (1-s)) * M * u^(1+θ) =
        1/1700 / (4 * (1-s)) * M * u * (u/8)^θ := by
      rw [Real.rpow_add hu0, Real.rpow_one,
        Real.div_rpow hu0.le (by norm_num : (0:ℝ) ≤ 8)]
      field_simp <;> ring
    _ ≤ 1/1700 / (4 * (1-s)) * M * u * (u/8)^s := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hub hθs) (by positivity)

/-- Small-time integration of a heat dissipation lower bound when u ≥ 8. -/
theorem heat_window {u M s θ : ℝ} (hu : 8 ≤ u) (hM : 0 < M)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (D : ℝ → ℝ) (hd : IntegrableOn D (Ioc 0 (8/u)))
    (hl : ∀ r ∈ Ioc 0 (8/u),
      M * (r/8*u^2) / (1+r/8*u) / 2 * (1/1700*r^(-1-s)) ≤ D r) :
    1/1700 / (4 * (8:ℝ)^θ * (1-s)) * M * u^(1+θ) ≤
      ∫ r in Ioc 0 (8/u), D r := by
  have hu0 : 0 < u := by linarith
  calc
    _ ≤ 1/1700 / (4 * (1-s)) * M * u * (u/8)^s :=
      heat_window_exponent hu hM hθs hs
    _ = ∫ r in Ioc 0 (8/u), M * u^2 / (32 * 1700) * r^(-s) :=
      (heat_window_integral hu0 hs).symm
    _ ≤ ∫ r in Ioc 0 (8/u), D r := by
      refine setIntegral_mono_on (heat_window_integrable hu0 hM hs)
        hd measurableSet_Ioc ?_
      intro r hr
      exact (heat_window_pointwise (s := s) hu0 hM hr).trans (hl r hr)

end Fisher
