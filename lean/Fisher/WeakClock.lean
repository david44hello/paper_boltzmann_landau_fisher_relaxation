-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma clock_finite (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc a b)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma clock_integral_const (a b c : ℝ) (hab : a ≤ b) :
    (∫ _t in Ioc a b, c) = (b - a) * c := by
  rw [setIntegral_const]
  change (volume (Ioc a b)).toReal * c = _
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma clock_sq_bound {x d C : ℝ} (hd : 0 ≤ d)
    (hx : |x| ≤ C * (Real.sqrt d + 1)) :
    x ^ 2 ≤ 2 * C ^ 2 * (d + 1) := by
  calc
    x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ (C * (Real.sqrt d + 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = C ^ 2 * (Real.sqrt d + 1) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (2 * (d + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      nlinarith only [Real.sq_sqrt hd, sq_nonneg (Real.sqrt d - 1)]
    _ = 2 * C ^ 2 * (d + 1) := by ring

private lemma clock_integral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → ℝ) (hu : Integrable u (volume.restrict (Ioc a b)))
    (hu2 : Integrable (fun t => u t ^ 2) (volume.restrict (Ioc a b))) :
    (∫ t in Ioc a b, u t) ^ 2 ≤
      (∫ t in Ioc a b, u t ^ 2) * (b - a) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    simp
  letI := clock_finite a b
  let L := b - a
  let m := ∫ t in Ioc a b, u t
  have hL : 0 < L := sub_pos.mpr hlt
  have hf : Integrable (fun t => L ^ 2 * u t ^ 2)
      (volume.restrict (Ioc a b)) :=
    hu2.const_mul (L ^ 2)
  have hg : Integrable (fun t => (2 * L * m) * u t)
      (volume.restrict (Ioc a b)) :=
    hu.const_mul (2 * L * m)
  have hk : Integrable (fun _ : ℝ => m ^ 2)
      (volume.restrict (Ioc a b)) :=
    integrable_const _
  have hfg : Integrable (fun t => L ^ 2 * u t ^ 2 - (2 * L * m) * u t)
      (volume.restrict (Ioc a b)) :=
    hf.sub hg
  have hpos : 0 ≤ ∫ t in Ioc a b,
      (L ^ 2 * u t ^ 2 - (2 * L * m) * u t + m ^ 2) := by
    apply integral_nonneg
    intro t
    change 0 ≤ L ^ 2 * u t ^ 2 - (2 * L * m) * u t + m ^ 2
    calc
      0 ≤ (L * u t - m) ^ 2 := sq_nonneg _
      _ = L ^ 2 * u t ^ 2 - (2 * L * m) * u t + m ^ 2 := by ring
  rw [integral_add hfg hk, integral_sub hf hg, integral_const_mul,
    integral_const_mul, clock_integral_const a b (m ^ 2) hab] at hpos
  change 0 ≤ L ^ 2 * (∫ t in Ioc a b, u t ^ 2) -
    (2 * L * m) * m + L * m ^ 2 at hpos
  apply le_of_mul_le_mul_left _ hL
  change L * m ^ 2 ≤ L * ((∫ t in Ioc a b, u t ^ 2) * L)
  linear_combination hpos

theorem weak_clock {T H C : ℝ} (hT : 0 < T) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (D u : ℝ → ℝ) (hd : IntegrableOn D (Ioc 0 T))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ D t)
    (hh : (∫ t in Ioc 0 T, D t) ≤ H) (hu : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), |u t| ≤ C * (Real.sqrt (D t) + 1)) :
    IntegrableOn (fun t => u t ^ 2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, (u t)^2) ≤ 2*C^2*(H+T) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      |∫ t in Ioc a b, u t| ≤ C * Real.sqrt (2*(H+T)) * Real.sqrt (b-a) := by
  letI := clock_finite 0 T
  have hD : Integrable D (volume.restrict (Ioc 0 T)) := hd
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc 0 T)) := integrable_const _
  have hdom : Integrable (fun t => 2 * C ^ 2 * (D t + 1))
      (volume.restrict (Ioc 0 T)) :=
    (hD.add h1).const_mul (2 * C ^ 2)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      u t ^ 2 ≤ 2 * C ^ 2 * (D t + 1) := by
    filter_upwards [hn, hb] with t ht hut
    exact clock_sq_bound ht hut
  have hu2 : Integrable (fun t => u t ^ 2)
      (volume.restrict (Ioc 0 T)) := by
    refine hdom.mono' ?_ ?_
    · have heq : (fun t => u t ^ 2) = u * u := by
        funext t
        exact pow_two (u t)
      rw [heq]
      exact hu.mul hu
    · filter_upwards [hbound] with t ht
      change ‖u t ^ 2‖ ≤ 2 * C ^ 2 * (D t + 1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact ht
  have htotal : (∫ t in Ioc 0 T, u t ^ 2) ≤ 2 * C ^ 2 * (H + T) := by
    calc
      (∫ t in Ioc 0 T, u t ^ 2)
          ≤ ∫ t in Ioc 0 T, 2 * C ^ 2 * (D t + 1) :=
        integral_mono_ae hu2 hdom hbound
      _ = 2 * C ^ 2 * ((∫ t in Ioc 0 T, D t) + T) := by
        rw [integral_const_mul, integral_add hD h1,
          clock_integral_const 0 T 1 hT.le, sub_zero, mul_one]
      _ ≤ 2 * C ^ 2 * (H + T) :=
        mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by positivity)
  have hui : IntegrableOn u (Ioc 0 T) := by
    refine (hu2.add h1).mono' hu ?_
    filter_upwards with t
    change ‖u t‖ ≤ u t ^ 2 + 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u t + 1)],
      by nlinarith [sq_nonneg (u t - 1)]⟩
  refine ⟨hu2, htotal, ?_⟩
  intro a b ha hab hbT
  have hsub : Ioc a b ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨ha.trans_lt ht.1, ht.2.trans hbT⟩
  have hu2on : IntegrableOn (fun t => u t ^ 2) (Ioc 0 T) := hu2
  have hshort : (∫ t in Ioc a b, u t ^ 2) ≤
      (∫ t in Ioc 0 T, u t ^ 2) := by
    refine setIntegral_mono_set hu2on ?_ ?_
    · exact ae_of_all _ fun t => sq_nonneg (u t)
    · exact ae_of_all _ fun _ ht => hsub ht
  have hcs := clock_integral_cauchy_schwarz hab u
    (hui.mono_set hsub) (hu2on.mono_set hsub)
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsum : 0 ≤ 2 * (H + T) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt hlen]
  calc
    (∫ t in Ioc a b, u t) ^ 2
        ≤ (∫ t in Ioc a b, u t ^ 2) * (b - a) := hcs
    _ ≤ (2 * C ^ 2 * (H + T)) * (b - a) :=
      mul_le_mul_of_nonneg_right (hshort.trans htotal) hlen
    _ = C ^ 2 * (2 * (H + T)) * (b - a) := by ring

end Fisher
