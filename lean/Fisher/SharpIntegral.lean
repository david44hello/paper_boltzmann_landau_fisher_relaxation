-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpCost
public import Fisher.SharpGrowth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open Real

lemma halfChord_continuous : Continuous halfChordSq := by
  unfold halfChordSq cosine
  fun_prop

/-- Squared half-chord length is uniform on the unit interval. -/
theorem map_halfChord :
    Measure.map halfChordSq pairMeasure = volume.restrict (Ioc (0:ℝ) 1) := by
  unfold pairMeasure
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hc := f.continuous.comp halfChord_continuous
  have hi : Integrable (fun p => f (halfChordSq p)) (surf.prod surf) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_map halfChord_continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable, integral_prod _ hi]
  have he (x : Sphere) : (∫ y, f (halfChordSq (x,y)) ∂surf) = ∫ z in Ioc (0:ℝ) 1, f z := by
    change (∫ y : Sphere, f ((1-⟪(x : V),(y : V)⟫)/2) ∂surf) = _
    rw [height_integral (sphere_unit x) (g := fun t => f ((1-t)/2))
      (by have := f.continuous; fun_prop), intervalIntegral.integral_comp_sub_left
      (fun t => f (t/2)) 1, intervalIntegral.integral_comp_div f (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [he]
  simp

/-- Radial majorant with transition at the inverse squared frequency. -/
def envelope (s N z : ℝ) : ℝ :=
  if z ≤ N⁻¹ then 8000 * N^2 * z^(-s) else 64 * N * z^(-1-s)

lemma envelope_majorizes {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (p : Pair) :
    pairCost (jumpCost (chebyshev n)) (sinePower s) p ≤
      envelope s ((n:ℝ)^2) (halfChordSq p) := by
  obtain ⟨h₁, h₂⟩ := chebyshev_cost_bounds hn p
  have hz := halfChordSq_nonneg p
  have hz' := rpow_nonneg hz (-1-s)
  change jumpCost (chebyshev n) p * halfChordSq p ^ (-1-s) ≤ _
  unfold envelope
  split_ifs
  · refine (mul_le_mul_of_nonneg_right h₁ hz').trans_eq ?_
    have he : halfChordSq p ^ (-s) = halfChordSq p ^ (-1-s) * halfChordSq p := by
      rw [← rpow_add_one' hz (by linarith : -1-s+1 ≠ 0), show -1-s+1 = -s by ring]
    rw [he]
    ring
  · exact mul_le_mul_of_nonneg_right h₂ hz'

def kernelConstant (s : ℝ) : ℝ := 8000 / (1-s) + 64 / s

theorem envelope_integral {N s : ℝ} (hN : 1 ≤ N) (hs : 0 < s) (hs' : s < 1) :
    IntegrableOn (envelope s N) (Ioc (0:ℝ) 1) ∧
    (∫ z in Ioc (0:ℝ) 1, envelope s N z) ≤ kernelConstant s * N ^ (1+s) := by
  have hN' : 0 < N := by linarith
  have h₀ : 0 < N⁻¹ := by positivity
  have h₁ : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have h₂ : (0:ℝ) ∉ uIcc N⁻¹ 1 := by rw [uIcc_of_le h₁]; exact fun h => h₀.not_ge h.1
  have hnear : EqOn (fun z : ℝ => 8000 * N^2 * z^(-s)) (envelope s N) (uIoo 0 N⁻¹) := by
    rw [uIoo_of_le h₀.le]
    intro z hz
    rw [envelope, ite_eq_left hz.2.le]
  have hfar : EqOn (fun z : ℝ => 64 * N * z^(-1-s)) (envelope s N) (uIoo N⁻¹ 1) := by
    rw [uIoo_of_le h₁]
    intro z hz
    rw [envelope, ite_eq_right (not_le.mpr hz.1)]
  have hi : IntervalIntegrable (envelope s N) volume 0 N⁻¹ :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).const_mul _).congr_uIoo hnear
  have hj : IntervalIntegrable (envelope s N) volume N⁻¹ 1 :=
    ((intervalIntegral.intervalIntegrable_rpow (r := -1-s) (Or.inr h₂)).const_mul _).congr_uIoo hfar
  refine ⟨(hi.trans hj).1, ?_⟩
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,
    ← intervalIntegral.integral_congr_uIoo hnear, ← intervalIntegral.integral_congr_uIoo hfar,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -s)),
    integral_rpow (Or.inr ⟨by linarith, h₂⟩),
    zero_rpow (by linarith : -s+1 ≠ 0), sub_zero, one_rpow, rpow_add_one h₀.ne',
    show -1-s+1 = -s by ring, ← rpow_neg_eq_inv_rpow, neg_neg,
    rpow_add hN', rpow_one, kernelConstant]
  have he : 8000 * N^2 * (N^s * N⁻¹ / (-s+1)) = 8000 / (1-s) * (N*N^s) := by
    rw [neg_add_eq_sub]
    field_simp
  rw [he, add_mul, div_neg, ← neg_div, neg_sub]
  refine add_le_add le_rfl ?_
  field_simp
  linarith

lemma power_hellinger {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Integrable (pairCost (hellCost (chebyshev n)) (sinePower s)) pairMeasure := by
  have hi : Integrable (fun z : ℝ => 16 * (n:ℝ)^2 * z^(-s))
      (Measure.map halfChordSq pairMeasure) := by
    rw [map_halfChord]
    exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < -s)).const_mul _).1
  have hb : Measurable (sinePower s) := by unfold sinePower; fun_prop
  refine (hi.comp_measurable halfChord_continuous.measurable).mono'
    (measurable_hellinger (chebyshev_positive n) hb).aestronglyMeasurable ?_
  filter_upwards with p
  have hD (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖slope n t‖ ≤ 2*n := by
    rw [Real.norm_eq_abs]
    exact slope_bound hn (abs_le.mpr ht)
  have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (profile_deriv n x).hasDerivWithinAt) hD
    (abs_le.mp (height_bound p.1)) (abs_le.mp (height_bound p.2))
  simp only [Real.norm_eq_abs] at h
  have hd : |chebyshev n p.2 - chebyshev n p.1| ≤ 2 * (n:ℝ) * ‖(p.2 : V)-p.1‖ :=
    h.trans (mul_le_mul_of_nonneg_left (height_lipschitz p.2 p.1) (by positivity))
  have hsquare := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  rw [mul_pow, chord_eq] at hsquare
  have hz := halfChordSq_nonneg p
  have hpow := rpow_nonneg hz (-1-s)
  change ‖hellCost (chebyshev n) p * halfChordSq p ^ (-1-s)‖ ≤
    16 * (n:ℝ)^2 * halfChordSq p ^ (-s)
  rw [Real.norm_of_nonneg (mul_nonneg (hellCost_nonneg (chebyshev_positive n) p) hpow)]
  refine (mul_le_mul_of_nonneg_right
    ((hellinger_le_sq (chebyshev_range n) p).trans hsquare) hpow).trans_eq ?_
  have he : halfChordSq p ^ (-s) = halfChordSq p ^ (-1-s) * halfChordSq p := by
    rw [← rpow_add_one' hz (by linarith : -1-s+1 ≠ 0), show -1-s+1 = -s by ring]
  rw [he]
  ring

theorem power_kernel_bound {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    FinitePair (sinePower s) (chebyshev n) ∧
    jumpK (sinePower s) (chebyshev n) ≤ kernelConstant s * (n:ℝ) ^ (2+2*s) := by
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hi, he⟩ := envelope_integral (N := (n:ℝ)^2) (by nlinarith) hs hs'
  have hu : Integrable (envelope s ((n:ℝ)^2)) (Measure.map halfChordSq pairMeasure) := by
    rw [map_halfChord]
    exact hi
  have hm := halfChord_continuous.measurable
  have hv := hu.comp_measurable hm
  have hb : Measurable (sinePower s) := by unfold sinePower; fun_prop
  have hk : Integrable (pairCost (jumpCost (chebyshev n)) (sinePower s)) pairMeasure := by
    refine hv.mono' (measurable_pairCost (chebyshev_positive n) hb).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (show 0 ≤ pairCost (jumpCost (chebyshev n)) (sinePower s) p from
      mul_nonneg (jumpCost_nonneg (chebyshev_positive n) p) (rpow_nonneg (halfChordSq_nonneg p) _))]
    exact envelope_majorizes hn hs p
  refine ⟨⟨hk, power_hellinger hn hs hs'⟩, (integral_mono hk hv (envelope_majorizes hn hs)).trans ?_⟩
  rw [Function.comp_def, ← integral_map hm.aemeasurable hu.aestronglyMeasurable, map_halfChord,
    show 2+2*s = (2:ℕ)*(1+s) by push_cast; ring, rpow_natCast_mul (by positivity)]
  exact he

/-- Conversion of the frequency estimate to a homogeneous power estimate. -/
theorem frequency_to_power {n : ℕ} (hn : 4 ≤ n)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    kernelConstant s * (n:ℝ) ^ (2+2*s) ≤
      (kernelConstant s * 100 * (150:ℝ)^s) * power s (chebyshev n) := by
  have hk : 0 ≤ kernelConstant s := by
    unfold kernelConstant
    have : 0 < 1-s := by linarith
    positivity
  have hi : (n:ℝ)^2 ≤ 100 * sFisher (chebyshev n) := by
    linarith [chebyshev_fisher_lower hn]
  have hm := sMass_positive (chebyshev_positive n)
  have hu : (n:ℝ)^2 ≤ 150 * (sFisher (chebyshev n) / sMass (chebyshev n)) := by
    rw [← mul_div_assoc, le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_left (chebyshev_mass n).2 (sq_nonneg (n:ℝ))]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := sFisher_nonneg (chebyshev_positive n)
  rw [power_eq (chebyshev_positive n) hs.le, show 2+2*s = (2:ℕ)*(1+s) by push_cast; ring,
    Real.rpow_natCast_mul hn'.le, Real.rpow_add (by positivity), Real.rpow_one]
  calc
    _ ≤ kernelConstant s * (100 * sFisher (chebyshev n) *
        (150 * (sFisher (chebyshev n) / sMass (chebyshev n))) ^ s) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 150) (div_nonneg hp hm.le)]
      ring

theorem power_obstruction {s θ c : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hθ : s < θ) (hc : 0 < c) :
    ∀ᶠ n in atTop, jumpK (sinePower s) (chebyshev n) < c * power θ (chebyshev n) := by
  refine obstruction hs.le hθ hc chebyshev_growth (Eventually.of_forall chebyshev_positive)
    (C := kernelConstant s * 100 * (150:ℝ)^s) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (power_kernel_bound (show 1 ≤ n by omega) hs hs').2.trans (frequency_to_power hn hs hs')

end Fisher.Sharp
