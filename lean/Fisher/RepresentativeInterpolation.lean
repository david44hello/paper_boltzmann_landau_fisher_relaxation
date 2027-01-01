-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

open Real

private lemma memLp_power {f : Density} (hi : Integrable f) (hf : ∀ᵐ v, 0 ≤ f v)
    {a : ℝ} (ha : 0 < a) :
    MemLp (fun v => f v ^ a) (ENNReal.ofReal a⁻¹) volume := by
  have hm := (memLp_one_iff_integrable.mpr hi).norm_rpow_div
    (q := ENNReal.ofReal a) (Or.inl one_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal ha.le, one_div, ← ENNReal.ofReal_inv_of_pos ha] at hm
  refine (memLp_congr_ae ?_).mp hm
  filter_upwards [hf] with v hv
  rw [Real.norm_of_nonneg hv]

private lemma geometric_integral {f g : Density} (hf : Integrable f) (hg : Integrable g)
    (hn : ∀ᵐ v, 0 ≤ f v) (hm : ∀ᵐ v, 0 ≤ g v) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Integrable (fun v => f v ^ a * g v ^ (1 - a)) ∧
    (∫ v, f v ^ a * g v ^ (1 - a)) ≤ (∫ v, f v) ^ a * (∫ v, g v) ^ (1 - a) := by
  have hb := sub_pos.mpr ha'
  have hpq := HolderConjugate.inv_one_sub_inv ha ha'
  have hu := memLp_power hf hn ha
  have hv := memLp_power hg hm hb
  have := hpq.ennrealOfReal
  refine ⟨hu.integrable_mul hv, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (hn.mono fun _ hx => rpow_nonneg hx a) (hm.mono fun _ hx => rpow_nonneg hx (1 - a)) hu hv
  have he (u : Density) (h : ∀ᵐ v, 0 ≤ u v) (t : ℝ) (ht : 0 < t) :
      (∫ v, (u v ^ t) ^ t⁻¹) = ∫ v, u v :=
    integral_congr_ae (h.mono fun _ hx => rpow_rpow_inv hx ht.ne')
  simpa only [he f hn a ha, he g hm (1 - a) hb, one_div, inv_inv] using h

/-- Above combined order −2 one can interpolate at an exponent strictly between
the continuation threshold and three. -/
theorem continuation_exponent {γ s : ℝ} (h : -2 < γ + 2 * s) :
    ∃ p : ℝ, max 1 (3 / (3 + γ + 2 * s)) < p ∧ p < 3 ∧ (3 - p) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hd : 1 < 3 + γ + 2 * s := by linarith
  have hc : max 1 (3 / (3 + γ + 2 * s)) < (3 : ℝ) :=
    max_lt (by norm_num) ((div_lt_iff₀ (by linarith : 0 < 3 + γ + 2 * s)).mpr (by linarith))
  obtain ⟨p, hl, hu⟩ := exists_between hc
  exact ⟨p, hl, hu, by constructor <;> linarith [(max_lt_iff.mp hl).1]⟩

/-- Weighted interpolation between a moment and the cubic integral. Both integrability
and the quantitative estimate hold for every real weight order. -/
theorem weighted_interpolation {f : Density} {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 3)
    (hf : ∀ᵐ v, 0 ≤ f v) (h₃ : MemLp f 3 volume) (k : ℝ)
    (hk : Integrable (fun v => bracket v ^ (k / ((3 - p) / 2)) * f v)) :
    let a := (3 - p) / 2
    Integrable (fun v => bracket v ^ k * f v ^ p) ∧
    (∫ v, bracket v ^ k * f v ^ p) ≤
      weightMoment (k / a) f ^ a * (∫ v, f v ^ 3) ^ (1 - a) := by
  intro a
  have ha : 0 < a := by unfold a; linarith [hp.2]
  have ha' : a < 1 := by unfold a; linarith [hp.1]
  have hb (v : V) : 0 ≤ bracket v := sqrt_nonneg _
  have hc : Integrable (fun v => f v ^ 3) := by
    have h : MemLp f (↑(3 : ℕ) : ℝ≥0∞) volume := by norm_num; exact h₃
    refine (h.integrable_norm_pow (by decide)).congr ?_
    filter_upwards [hf] with v hv
    rw [Real.norm_of_nonneg hv]
  have hw := geometric_integral hk hc
    (hf.mono fun v hv => mul_nonneg (rpow_nonneg (hb v) _) hv)
    (hf.mono fun _ hv => pow_nonneg hv 3) ha ha'
  have he : (fun v => (bracket v ^ (k / a) * f v) ^ a * (f v ^ 3) ^ (1 - a))
      =ᵐ[volume] (fun v => bracket v ^ k * f v ^ p) := by
    filter_upwards [hf] with v hv
    rw [mul_rpow (rpow_nonneg (hb v) _) hv, ← rpow_mul (hb v), div_mul_cancel₀ _ ha.ne',
      ← rpow_natCast_mul hv, mul_assoc, ← rpow_add_of_nonneg hv ha.le
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha'.le))]
    rw [show a + (↑(3 : ℕ) : ℝ) * (1 - a) = p by unfold a; push_cast; ring]
  exact ⟨hw.1.congr he, (integral_congr_ae he).symm.trans_le hw.2⟩

/-- Weighted Lᵖ membership with the weight placed on the function. -/
theorem weighted_memLp {f : Density} {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 3)
    (hf : ∀ᵐ v, 0 ≤ f v) (h₃ : MemLp f 3 volume) (k : ℝ)
    (hk : Integrable (fun v => bracket v ^ (k * p / ((3 - p) / 2)) * f v)) :
    MemLp (fun v => bracket v ^ k * f v) (ENNReal.ofReal p) volume := by
  have hi := (weighted_interpolation hp hf h₃ (k * p) hk).1
  have hb (v : V) : 0 ≤ bracket v := sqrt_nonneg _
  have hp' : 0 < p := by linarith [hp.1]
  have h := memLp_power hi
    (hf.mono fun v hv => mul_nonneg (rpow_nonneg (hb v) _) (rpow_nonneg hv _))
    (inv_pos.mpr hp')
  rw [inv_inv] at h
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hf] with v hv
  rw [rpow_mul (hb v), ← mul_rpow (rpow_nonneg (hb v) _) hv,
    rpow_rpow_inv (mul_nonneg (rpow_nonneg (hb v) _) hv) hp'.ne']

end Fisher.Representative
