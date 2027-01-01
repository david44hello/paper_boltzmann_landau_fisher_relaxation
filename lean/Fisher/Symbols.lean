-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HeatResults
public import Fisher.LaplaceUpper
public import Fisher.Stieltjes
public import Fisher.Lambdas

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {s : ℝ}

/-- The explicit large-time majorant and absolute convergence of the Laplace transform. -/
theorem density_laplace (hs : 0 < s) (hs1 : s < 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => Spectral.rho s r * Real.exp (-r*t)) (Ioi (1/4:ℝ)) ∧
    omegaWeight s t ≤ 4 * (4 / Real.Gamma (1+s)^2) *
      (t⁻¹ + t^(-1-s)) * Real.exp (-t/4) :=
  laplace_upper hs hs1 ht
    (div_pos (by norm_num)
      (pow_pos (Real.Gamma_pos_of_pos (by linarith : 0 < 1+s)) 2))
    _ (Spectral.continuous_rho hs) (fun _ hr => (Spectral.rho_pos hs hs1 hr).le)
    (fun _ hr => Spectral.rho_upper hs hs1 hr)

theorem weight_finite (hs : 0 < s) (hs1 : s < 1) : LaplaceFinite s :=
  fun _ ht => (density_laplace hs hs1 ht).1

theorem omega_pos (hs : 0 < s) (hs1 : s < 1) {t : ℝ} (ht : 0 < t) :
    0 < omegaWeight s t := by
  have hpos (r : ℝ) (hr : r ∈ Ioi (1/4:ℝ)) : 0 < Spectral.rho s r * Real.exp (-r*t) :=
    mul_pos (Spectral.rho_pos hs hs1 hr) (Real.exp_pos _)
  rw [omegaWeight, integral_pos_iff_support_of_nonneg_ae _
    (weight_finite hs hs1 t ht)]
  · have he : Ioi (1/4:ℝ) ⊆ Function.support (fun r => Spectral.rho s r * Real.exp (-r*t)) :=
      fun r hr => (hpos r hr).ne'
    apply lt_of_lt_of_le _ (measure_mono he)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hpos r hr).le

theorem omega_measurable (hs : 0 < s) : Measurable (omegaWeight s) := by
  have h : Continuous (fun p : ℝ × ℝ => Spectral.rho s p.2 * Real.exp (-p.2*p.1)) :=
    ((Spectral.continuous_rho hs).comp continuous_snd).mul (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (1/4:ℝ)))).measurable

theorem short_time (hs : 0 < s) (hs1 : s < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    1/1700 * t^(-1-s) ≤ omegaWeight s t :=
  weight_lower hs hs1 (weight_finite hs hs1) t ⟨ht,ht1⟩

theorem bernstein (hs : 0 < s) (hs1 : s < 1) (h : StieltjesFormula s) : BernsteinFormula s := by
  intro z hz
  rcases hz.eq_or_lt with hz | hz
  · subst z
    simp [Spectral.psi_zero hs hs1, partialSymbol]
  obtain ⟨hi, he⟩ := h z hz
  obtain ⟨h1, h2⟩ := stieltjes_heat hz _ (Spectral.continuous_rho hs)
    (fun _ hr => (Spectral.rho_pos hs hs1 hr).le) hi
  exact ⟨h1, he.trans h2.symm⟩

theorem cutoff_spec (hs : 0 < s) (hs1 : s < 1) (hb : BernsteinFormula s) :
    (∀ δ : ℝ, 0 ≤ δ → 0 < partialSymbol s δ 6 ∧
      partialSymbol s δ 6 < partialSymbol s δ 10 ∧ 3 < lambdaCut s δ) ∧
    Tendsto (lambdaCut s) (𝓝[>] 0) (𝓝 (lambdaZero s)) := by
  rw [lambdaZero, (hb 10 (by norm_num)).2, (hb 6 (by norm_num)).2]
  exact cutoff_ratios _ (fun _ ht => omega_pos hs hs1 ht) (fun _ hx => (hb _ hx).1)

end Fisher
