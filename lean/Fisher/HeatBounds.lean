-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RicFlow
public import Fisher.HeatWindow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Scalar data obtained by differentiating the spherical Fisher information.
Here K is the dissipation for the heat kernel at a single time. -/
structure HeatBounds (M : ℝ) (y K : ℝ → ℝ) : Prop where
  mass : 0 < M
  nonneg : ∀ r, 0 ≤ r → 0 ≤ y r
  cont : ContinuousOn y (Ici 0)
  diss : ∀ r, 0 < r → ∃ d, HasDerivAt y d r ∧ 10 * y r ≤ -d ∧ y r ^ 2 / (8*M) ≤ -d
  support : ∀ r, 0 < r → y 0 - y r ≤ 2*K r

theorem constant_le {s θ : ℝ} (hθ : θ ≤ s) (hs : s < 1) :
    uniformConstant s ≤ strongConstant s θ := by
  have h8 : (8:ℝ)^θ ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (hθ.trans hs.le)).trans_eq (Real.rpow_one _)
  have hs' : 0 < 1-s := by linarith
  unfold uniformConstant strongConstant
  field_simp
  nlinarith only [h8]

variable {M s θ : ℝ} {y K : ℝ → ℝ}

theorem HeatBounds.linear (h : HeatBounds M y K) {r : ℝ} (hr : 0 < r) :
    (1 - Real.exp (-10*r)) * y 0 / 2 ≤ K r := by
  have hx := heat_linear (k := 10) y h.cont (fun t ht => by
    obtain ⟨d, hd, hle, -⟩ := h.diss t ht
    exact ⟨d, hd, hle⟩) hr.le
  linarith only [hx, h.support r hr]

theorem HeatBounds.positive (h : HeatBounds M y K) {r : ℝ} (hr : 0 < r) : 0 ≤ K r := by
  have hle : Real.exp (-10*r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact le_trans (div_nonneg (mul_nonneg (sub_nonneg.mpr hle)
    (h.nonneg _ le_rfl)) (by norm_num)) (h.linear hr)

theorem HeatBounds.drop (h : HeatBounds M y K) {u r : ℝ} (hu : y 0 = M*u)
    (hr : 0 < r) : M * (r/8*u^2) / (1+r/8*u) / 2 ≤ K r := by
  have hx := heat_riccati h.mass y h.nonneg h.cont (fun t ht => by
    obtain ⟨d, hd, -, hle⟩ := h.diss t ht
    exact ⟨d, hd, hle⟩) hr.le
  have hm := h.mass
  have hu' : 0 ≤ u := by
    have h0 := h.nonneg 0 le_rfl
    rw [hu] at h0
    exact nonneg_of_mul_nonneg_right h0 hm
  have hx' := h.support r hr
  rw [hu, show r/(8*M)*(M*u) = r/8*u by field_simp] at hx
  rw [hu] at hx'
  calc
    _ = (M*u - M*u/(1+r/8*u))/2 := by
      have hp : 0 < 1+r/8*u := by positivity
      field_simp
      ring
    _ ≤ _ := by linarith only [hx,hx']

lemma linear_drop_short {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r/2 ≤ 1 - Real.exp (-10*r) := by
  have he : 1+r ≤ Real.exp (10*r) := by linarith [Real.add_one_le_exp (10*r)]
  rw [neg_mul, Real.exp_neg, ← one_div]
  have h : 1 / Real.exp (10*r) ≤ 1 / (1+r) := one_div_le_one_div_of_le (by linarith) he
  have h' : 1/(1+r) ≤ 1-r/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1+r)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  linarith

/-- The linear part alone controls the small-data branch of the full mixture. -/
theorem HeatBounds.low (h : HeatBounds M y K) {w : ℝ → ℝ}
    (hs : s < 1) (hw : ∀ r ∈ Ioc (0:ℝ) 1, 1/1700*r^(-1-s) ≤ w r)
    (hi : IntegrableOn (fun r => K r * w r) (Ioc (0:ℝ) 1)) :
    1/1700 * y 0 / (4 * (1-s)) ≤ ∫ r in Ioc (0:ℝ) 1, K r * w r := by
  have hy := h.nonneg 0 le_rfl
  have hrp : -1 < -s := by linarith
  have hrI : IntegrableOn (fun r : ℝ => r ^ (-s)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hrp).1
  have he : (∫ r in Ioc (0:ℝ) 1, r^(-s)) = 1 / (1-s) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      integral_rpow (Or.inl hrp), Real.one_rpow, Real.zero_rpow (by linarith : -s+1 ≠ 0)]
    ring
  calc
    _ = ∫ r in Ioc (0:ℝ) 1, (1/1700 * y 0 / 4) * r^(-s) := by
      rw [integral_const_mul, he]
      have hp : 0 < 1-s := by linarith
      field_simp
    _ ≤ _ := by
      apply setIntegral_mono_on (hrI.const_mul _) hi measurableSet_Ioc
      intro r hr
      have hr0 := hr.1
      have hkr : r/2 * y 0 / 2 ≤ K r :=
        le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (linear_drop_short hr0 hr.2) hy) (by norm_num)) (h.linear hr0)
      have heq : r^(-s) = r * r^(-1-s) := by
        rw [show -s = (1:ℝ)+(-1-s) by ring, Real.rpow_add hr0, Real.rpow_one]
      rw [heq]
      convert mul_le_mul hkr (hw r hr) (by positivity) (h.positive hr0) using 1
      ring

lemma sPower_mass {u info θ : ℝ} (hM : 0 < M) (hi : 0 ≤ info) (hu : u = info/M) :
    M * u^(1+θ) = M^(-θ) * info^(1+θ) := by
  rw [hu, Real.div_rpow hi hM.le, Real.rpow_add hM, Real.rpow_one,
    Real.rpow_neg hM.le]
  field_simp

theorem HeatBounds.full (h : HeatBounds M y K) {w : ℝ → ℝ} (hθ : 0 < θ)
    (hθs : θ ≤ s) (hs : s < 1) (hw0 : ∀ r > 0, 0 ≤ w r)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, 1/1700*r^(-1-s) ≤ w r)
    (hi : IntegrableOn (fun r => K r * w r) (Ioi 0)) :
    strongConstant s θ * (M^(-θ) * (y 0)^(1+θ)) ≤ ∫ r in Ioi 0, K r * w r := by
  let u := y 0/M
  have hM := h.mass
  have h0 := h.nonneg 0 le_rfl
  have hu : 0 ≤ u := div_nonneg h0 hM.le
  have hmu : y 0 = M*u := by unfold u; field_simp
  have hm : ∀ z, (∫ r in Ioc 0 z, K r * w r) ≤ ∫ r in Ioi 0, K r * w r := by
    intro z
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall (fun _ (hx : _ ∈ Ioc 0 z) => hx.1))
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    exact mul_nonneg (h.positive hr) (hw0 r hr)
  rw [← sPower_mass hM h0 (show u = y 0/M from rfl), ← mul_assoc]
  rcases le_total 8 u with hlarge | hsmall
  · refine le_trans (heat_window hlarge hM hθ hθs hs (fun r => K r*w r)
      (hi.mono_set Ioc_subset_Ioi_self) ?_) (hm _)
    intro r hr
    have hr0 := hr.1
    have hr1 : r ≤ 1 := hr.2.trans ((div_le_one (by linarith : 0 < u)).mpr hlarge)
    exact mul_le_mul (h.drop hmu hr0) (hw r ⟨hr0,hr1⟩) (by positivity) (h.positive hr0)
  · refine le_trans ?_ ((h.low hs hw (hi.mono_set Ioc_subset_Ioi_self)).trans (hm 1))
    have hp : u ^ θ ≤ (8:ℝ)^θ := Real.rpow_le_rpow hu hsmall hθ.le
    rw [Real.rpow_add_of_nonneg hu (by norm_num) hθ.le, Real.rpow_one, hmu]
    unfold strongConstant
    have hpos : 0 < 1-s := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hp hu,
      mul_le_mul_of_nonneg_left hp (mul_nonneg hM.le hu)]

end Fisher
