-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private theorem antitoneOn_Ici_of_hasDerivAt_nonpos (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ r, 0 < r → ∃ d, HasDerivAt f d r ∧ d ≤ 0) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hc
  · rw [interior_Ici]
    intro r hr
    obtain ⟨d, hder, _⟩ := hd r hr
    exact hder.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro r hr
    obtain ⟨d, hder, hdle⟩ := hd r hr
    rw [hder.deriv]
    exact hdle

/-- Riccati comparison for nonnegative heat trajectories. -/
theorem heat_riccati {M : ℝ} (hM : 0 < M) (y : ℝ → ℝ)
    (hy : ∀ r, 0 ≤ r → 0 ≤ y r) (hc : ContinuousOn y (Ici 0))
    (hd : ∀ r, 0 < r → ∃ d, HasDerivAt y d r ∧ y r ^ 2 / (8*M) ≤ -d)
    {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ y 0 / (1 + t / (8*M) * y 0) := by
  have h8 : 0 < 8 * M := by positivity
  have hanti : AntitoneOn y (Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos y hc
    intro r hr
    obtain ⟨d, hder, hdle⟩ := hd r hr
    refine ⟨d, hder, ?_⟩
    exact neg_nonneg.mp ((div_nonneg (sq_nonneg (y r)) h8.le).trans hdle)
  have hden : 0 < 1 + t / (8*M) * y 0 :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (div_nonneg ht h8.le) (hy 0 le_rfl))
  by_cases hz : y t = 0
  · rw [hz]
    exact div_nonneg (hy 0 le_rfl) hden.le
  have hyt : 0 < y t := lt_of_le_of_ne (hy t ht) (Ne.symm hz)
  have hypos : ∀ r ∈ Icc (0 : ℝ) t, 0 < y r := by
    intro r hr
    exact hyt.trans_le
      (hanti (mem_Ici.mpr hr.1) (mem_Ici.mpr ht) hr.2)
  have hy0 : 0 < y 0 := hypos 0 ⟨le_rfl, ht⟩
  let f : ℝ → ℝ := fun r => (y r)⁻¹ - r / (8*M)
  have hfc : ContinuousOn f (Icc 0 t) := by
    have hyc : ContinuousOn y (Icc 0 t) :=
      hc.mono (fun _ hr => mem_Ici.mpr hr.1)
    have hlin : Continuous (fun r : ℝ => r / (8*M)) := by
      fun_prop
    exact (hyc.inv₀ (fun r hr => (hypos r hr).ne')).sub hlin.continuousOn
  have hfd : ∀ r ∈ Ioo (0 : ℝ) t, ∃ d, HasDerivAt f d r ∧ 0 ≤ d := by
    intro r hr
    obtain ⟨d, hder, hdle⟩ := hd r hr.1
    have hpr : 0 < y r := hypos r ⟨hr.1.le, hr.2.le⟩
    have hinv : HasDerivAt (fun s => (y s)⁻¹) (-d / y r ^ 2) r := by
      simpa only [neg_div] using! hder.inv hpr.ne'
    refine ⟨-d / y r ^ 2 - 1 / (8*M), ?_, sub_nonneg.mpr ?_⟩
    · exact hinv.sub ((hasDerivAt_id' r).div_const (8*M))
    · apply (le_div_iff₀ (pow_pos hpr 2)).mpr
      rw [div_mul_eq_mul_div, one_mul]
      exact hdle
  have hmono : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t) hfc
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d, hder, _⟩ := hfd r hr
      exact hder.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d, hder, hdle⟩ := hfd r hr
      rw [hder.deriv]
      exact hdle
  have hcmp : f 0 ≤ f t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hineq : (y 0)⁻¹ + t / (8*M) ≤ (y t)⁻¹ := by
    apply le_sub_iff_add_le.mp
    simpa only [f, zero_div, sub_zero] using hcmp
  apply (le_div_iff₀ hden).mpr
  calc
    y t * (1 + t / (8*M) * y 0) =
        ((y 0)⁻¹ + t / (8*M)) * (y 0 * y t) := by
      rw [add_mul, ← mul_assoc (y 0)⁻¹, inv_mul_cancel₀ hy0.ne']
      ring
    _ ≤ (y t)⁻¹ * (y 0 * y t) :=
      mul_le_mul_of_nonneg_right hineq (mul_pos hy0 hyt).le
    _ = y 0 := by
      rw [mul_comm (y 0) (y t), ← mul_assoc, inv_mul_cancel₀ hyt.ne', one_mul]

/-- Exponential comparison for the same trajectory with linear decay. -/
theorem heat_linear {k : ℝ} (y : ℝ → ℝ) (hc : ContinuousOn y (Ici 0))
    (hd : ∀ r, 0 < r → ∃ d, HasDerivAt y d r ∧ k * y r ≤ -d)
    {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ Real.exp (-k*t) * y 0 := by
  let f : ℝ → ℝ := fun r => Real.exp (k*r) * y r
  have hfc : ContinuousOn f (Ici 0) := by
    have he : Continuous (fun r : ℝ => Real.exp (k*r)) := by
      fun_prop
    exact he.continuousOn.mul hc
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos f hfc
    intro r hr
    obtain ⟨d, hder, hdle⟩ := hd r hr
    have hkr : HasDerivAt (fun s : ℝ => k*s) k r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul k
    refine ⟨_, hkr.exp.mul hder, ?_⟩
    have hle : k * y r + d ≤ 0 := by
      linarith only [hdle]
    calc
      _ = Real.exp (k*r) * (k * y r + d) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hcmp : f t ≤ f 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hb : Real.exp (k*t) * y t ≤ y 0 := by
    simpa [f] using hcmp
  rw [neg_mul, Real.exp_neg, mul_comm _ (y 0), ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact hb

end Fisher
