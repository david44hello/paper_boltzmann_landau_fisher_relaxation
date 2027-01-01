-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxEntropy
public import Fisher.InitApproxSchwartz

/-!
# Smooth initial data for Theorem 6.2(b)

Truncate the density relative to the Maxwellian and approximate each ratio
in L² with summable errors. A smooth approximation to the absolute value
preserves compact support. Correct the five moments by a continuous linear
choice of test functions and add a vanishing Maxwellian reserve to preserve
positivity. The same L² majorant controls the positive excess for every
moment order and controls the relative entropy integrand quadratically.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

variable {f : Density} {g : ℕ → Density}

/-- Initial data approximation in Theorem 6.2(b). Only normalization and
integrability of the relative entropy integrand are required. -/
theorem initial_approximation (hf : Normalized f)
    (hi : Integrable (fun v => f v * Real.log (f v / gauss v))) :
    ∃ g : ℕ → Density, Approximation f g := by
  obtain ⟨g, d, hg, h⟩ := controlled_approximation hf
  exact ⟨g, hf, hg, h.limit, h.entropy_recovery hi, fun hw hi => h.weighted hw hi,
    fun hw hp hi => h.moment_bound hw hp hi⟩

theorem Approximation.entropy_limit (h : Approximation f g) :
    Tendsto (fun n => entropy (g n)) atTop (𝓝 (entropy f)) :=
  h.entropy_recovery.integral

/-- Strong weighted L¹ convergence with the absolute value on the densities. -/
theorem Approximation.weighted_L1 (h : Approximation f g) {w : Density}
    (hw : GaussianWeight w) (hp : ∀ v, 0 ≤ w v) (hi : Integrable (fun v => w v * f v)) :
    (∀ n, Integrable (fun v => w v * |g n v - f v|)) ∧
    Tendsto (fun n => ∫ v, w v * |g n v - f v|) atTop (𝓝 0) := by
  have hr := h.weighted hw hi
  have he (n : ℕ) (v : V) : w v * |g n v - f v| = |w v * g n v - w v * f v| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp v)]
  simp_rw [he]
  exact ⟨fun n => ((hr.integrable n).sub hi).abs, hr.distance⟩

/-- No moment order is fixed when the approximants are chosen. -/
theorem Approximation.polynomial (h : Approximation f g) (q : ℝ)
    (hi : Integrable (fun v => bracket v ^ q * f v)) :
    (∀ n, Integrable (fun v => bracket v ^ q * g n v)) ∧
    Tendsto (fun n => ∫ v, bracket v ^ q * |g n v - f v|) atTop (𝓝 0) ∧
    Tendsto (fun n => weightMoment q (g n)) atTop (𝓝 (weightMoment q f)) := by
  have hw := polynomial_weight q
  have hr := h.weighted hw hi
  exact ⟨hr.integrable, (h.weighted_L1 hw (fun v =>
    Real.rpow_nonneg (bracket_pos v).le _) hi).2, hr.integral⟩

/-- The unshifted polynomial moments and the corresponding weighted L¹ errors. -/
theorem Approximation.homogeneous (h : Approximation f g) {q : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun v => ‖v‖ ^ q * f v)) :
    (∀ n, Integrable (fun v => ‖v‖ ^ q * g n v)) ∧
    Tendsto (fun n => ∫ v, ‖v‖ ^ q * |g n v - f v|) atTop (𝓝 0) ∧
    Tendsto (fun n => moment q (g n)) atTop (𝓝 (moment q f)) := by
  have hw := homogeneous_weight hq
  have hr := h.weighted hw hi
  exact ⟨hr.integrable, (h.weighted_L1 hw (fun v =>
    Real.rpow_nonneg (norm_nonneg v) _) hi).2, hr.integral⟩

/-- Recovery of stretched-exponential moments at the original parameter. -/
theorem Approximation.exponential (h : Approximation f g) {β : ℝ} (hβ : β < 2) (a : ℝ)
    (hi : Integrable (fun v => Real.exp (a * bracket v ^ β) * f v)) :
    (∀ n, Integrable (fun v => Real.exp (a * bracket v ^ β) * g n v)) ∧
    Tendsto (fun n => ∫ v, Real.exp (a * bracket v ^ β) * |g n v - f v|) atTop (𝓝 0) ∧
    Tendsto (fun n => expMoment β a (g n)) atTop (𝓝 (expMoment β a f)) := by
  have hw := exponential_weight hβ a
  have hr := h.weighted hw hi
  exact ⟨hr.integrable, (h.weighted_L1 hw (fun _ => (Real.exp_pos _).le) hi).2,
    hr.integral⟩

/-- A stretched-exponential envelope constant independent of the initial datum. -/
def envelopeConstant (β a : ℝ) : ℝ :=
  1 + weightError (fun v => Real.exp (a * bracket v ^ β))

lemma envelopeConstant_pos {β : ℝ} (hβ : β < 2) (a : ℝ) : 0 < envelopeConstant β a :=
  add_pos_of_pos_of_nonneg zero_lt_one (exponential_weight hβ a).error_nonneg

/-- The initial envelope holds at the full parameter, uniformly in the index. -/
theorem Approximation.envelope (h : Approximation f g) {β a : ℝ}
    (hβ : β < 2) (ha : 0 < a)
    (hi : Integrable (fun v => Real.exp (a * bracket v ^ β) * f v)) :
    ∀ n, expMoment β a (g n) ≤ envelopeConstant β a * expMoment β a f := by
  have h1 : 1 ≤ expMoment β a f := by
    rw [← h.normalized.mass]
    apply integral_mono_ae (int_of_normalized h.normalized) hi
    filter_upwards [h.normalized.nonneg] with v hv
    exact le_mul_of_one_le_left hv (Real.one_le_exp_iff.mpr
      (mul_nonneg ha.le (Real.rpow_nonneg (bracket_pos v).le _)))
  intro n
  calc
    _ ≤ expMoment β a f + weightError (fun v => Real.exp (a * bracket v ^ β)) :=
      h.moment_bound (exponential_weight hβ a) (fun _ => (Real.exp_pos _).le) hi n
    _ ≤ _ := by
      rw [envelopeConstant, add_mul, one_mul]
      exact add_le_add_right
        (le_mul_of_one_le_right (exponential_weight hβ a).error_nonneg h1) _

/-- The automatic initial envelope for soft potentials at half parameter,
with a constant depending only on the exponent and parameter. -/
theorem Approximation.half_envelope (h : Approximation f g) {β a : ℝ}
    (hβ : β < 2) (ha : 0 < a)
    (hi : Integrable (fun v => Real.exp (a * bracket v ^ β) * f v)) :
    (∀ n, Integrable (fun v => Real.exp (a / 2 * bracket v ^ β) * g n v)) ∧
    ∀ n, expMoment β (a / 2) (g n) ≤ envelopeConstant β a * expMoment β a f := by
  have hg (n : ℕ) := ((h.prepared n).weighted (exponential_weight hβ (a / 2))).1
  refine ⟨hg, fun n => le_trans ?_ (h.envelope hβ ha hi n)⟩
  apply integral_mono (hg n) ((h.exponential hβ a hi).1 n)
  intro v
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith) (Real.rpow_nonneg (bracket_pos v).le _))) ((h.prepared n).positive v).le

end Fisher.InitApprox
