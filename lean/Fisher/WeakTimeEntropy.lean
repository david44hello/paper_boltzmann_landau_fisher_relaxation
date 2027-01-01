-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakTimeTests
public import Fisher.InitApproxEntropy
public import Fisher.RoughInfoSpatial

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakTime

open Sobolev Sobolev.Gaussian InitApprox RoughInfo

/-- Integrability is included explicitly because a divergent real Bochner
integral has the default value zero. -/
structure EntropyBound (f : Density) (H : ℝ) : Prop where
  normalized : Normalized f
  finite : Integrable (fun v => f v * Real.log (f v / gauss v))
  bound : entropy f ≤ H

/-- Nonnegative relative entropy integrand with the same integral for
probability densities. -/
def gap (f : Density) : Density := fun v => entropyDensity f v - f v + gauss v

variable {f ψ φ : Density} {H B δ : ℝ}

lemma EntropyBound.gap_integrable (h : EntropyBound f H) : Integrable (gap f) :=
  (h.finite.sub (int_of_normalized h.normalized)).add gauss_int

lemma EntropyBound.integral_gap (h : EntropyBound f H) :
    (∫ v, gap f v) = entropy f := by
  have hi := int_of_normalized h.normalized
  have hg : Integrable (entropyDensity f) := h.finite
  have hj : Integrable (fun v => entropyDensity f v - f v) := h.finite.sub hi
  unfold gap
  rw [integral_add hj gauss_int, integral_sub hg hi, h.normalized.mass, gauss_mass, sub_add_cancel]
  rfl

lemma gap_nonneg {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    0 ≤ x * Real.log (x / m) - x + m := by
  have h := mul_le_mul_of_nonneg_right
    (Real.self_sub_one_le_mul_log (div_nonneg hx hm.le)) hm.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hm.ne', mul_right_comm,
    div_mul_cancel₀ _ hm.ne'] at h
  linarith

/-- Split at a fixed density ratio. Above the threshold the entropy
controls the whole error, and below it the Gaussian controls the density. -/
lemma ratio_estimate {x m b : ℝ} (hx : 0 ≤ x) (hm : 0 < m)
    (hb : 0 ≤ b) (hB : b ≤ B) (hδ : 0 < δ) :
    b * x ≤ Real.exp (1 + B / δ) * (b * m) +
      δ * (x * Real.log (x / m) - x + m) := by
  rcases le_or_gt x (Real.exp (1 + B / δ) * m) with h | h
  · have ha := mul_le_mul_of_nonneg_left h hb
    rw [mul_left_comm] at ha
    exact ha.trans (le_add_of_nonneg_right (mul_nonneg hδ.le (gap_nonneg hx hm)))
  · have hl := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hm).mpr h.le)
    rw [Real.log_exp] at hl
    have hc : B ≤ (Real.log (x / m) - 1) * δ :=
      (div_le_iff₀ hδ).mp (by linarith)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    linarith [mul_le_mul_of_nonneg_right (hB.trans hc) hx, mul_pos hδ hm]

lemma integrable_test (hψ : MemLp ψ ⊤ volume) (hf : Integrable f) :
    Integrable (fun v => ψ v * f v) :=
  hf.bdd_mul hψ.aestronglyMeasurable (ae_le_lpNorm_exponent_top hψ)

/-- Quantitative uniform integrability against an essentially bounded
nonnegative weight. -/
theorem EntropyBound.weighted_bound (h : EntropyBound f H)
    (hψ : MemLp ψ ⊤ volume) (hb : ∀ᵐ v, 0 ≤ ψ v ∧ ψ v ≤ B) (hδ : 0 < δ) :
    (∫ v, ψ v * f v) ≤ Real.exp (1 + B / δ) * (∫ v, ψ v * gauss v) + δ * H := by
  have hi := integrable_test hψ (int_of_normalized h.normalized)
  have hj := integrable_test hψ gauss_int
  calc
    _ ≤ ∫ v, Real.exp (1 + B / δ) * (ψ v * gauss v) + δ * gap f v := by
      apply integral_mono_ae hi ((hj.const_mul _).add (h.gap_integrable.const_mul δ))
      filter_upwards [h.normalized.nonneg, hb] with v hv hv'
      exact ratio_estimate hv (gauss_pos v) hv'.1 hv'.2 hδ
    _ ≤ _ := by
      rw [integral_add (hj.const_mul _) (h.gap_integrable.const_mul δ),
        integral_const_mul, integral_const_mul, h.integral_gap]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h.bound hδ.le) _

lemma EntropyBound.pairing_bound (h : EntropyBound f H)
    (hψ : MemLp ψ ⊤ volume) (hφ : MemLp φ ⊤ volume)
    (hb : ∀ᵐ v, |ψ v - φ v| ≤ B) (hδ : 0 < δ) :
    dist (pairing f ψ) (pairing f φ) ≤
      Real.exp (1 + B / δ) * (∫ v, |ψ v - φ v| * gauss v) + δ * H := by
  have hi := int_of_normalized h.normalized
  have j : MemLp (fun v => |ψ v - φ v|) ⊤ volume := (hψ.sub hφ).norm
  have h' := h.weighted_bound j (hb.mono fun _ hv => ⟨abs_nonneg _, hv⟩) hδ
  rw [pairing, pairing, dist_eq_norm, ← integral_sub (integrable_test hψ hi)
    (integrable_test hφ hi)]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) h')
  apply integral_congr_ae
  filter_upwards [h.normalized.nonneg] with v hv
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hv]

/-- A single smooth compactly supported test approximates a bounded test in
all pairings over the entire relative entropy sublevel. -/
theorem approximate_pairing (H : ℝ) (hψ : MemLp ψ ⊤ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Density, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ f : Density, EntropyBound f H → dist (pairing f ψ) (pairing f φ) < ε := by
  let δ := (ε / 2) / (|H| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hdH : δ * H ≤ ε / 2 := by
    calc
      _ ≤ δ * (|H| + 1) := mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self H]) hd.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let B := 2 * lpNorm ψ ⊤ volume + 2
  let K := Real.exp (1 + B / δ)
  have hK : 0 < K := Real.exp_pos _
  obtain ⟨φ, hs, hc, hb, he⟩ := gaussian_test_approximation hψ
    (show 0 < ε / 2 / K by positivity)
  have hab : ∀ᵐ v, |ψ v - φ v| ≤ B := by
    filter_upwards [ae_le_lpNorm_exponent_top hψ] with v hv
    rw [Real.norm_eq_abs] at hv
    unfold B
    linarith [abs_sub (ψ v) (φ v), hb v]
  refine ⟨φ, hs, hc, fun f hf => (hf.pairing_bound hψ
    (hs.continuous.memLp_top_of_hasCompactSupport hc volume) hab hd).trans_lt ?_⟩
  have ht := (lt_div_iff₀ hK).mp he
  rw [mul_comm _ K] at ht
  change K * _ + δ * H < ε
  linarith

end Fisher.WeakTime
