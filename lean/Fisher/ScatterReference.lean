-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

/-- Constant-coefficient replacement for the denominator. -/
def Qc (c x t : ℝ) : ℝ := x * (1 + t) + (1 - x) * c

def d (c x : ℝ) : ℝ := c * (1 - x) + x

def D (c x : ℝ) : ℝ := d c x + x

def referenceDensity (c x t : ℝ) : ℝ := √x / (√(1 - t) * √(Qc c x t))

def referenceSlope (x t : ℝ) : ℝ := 1 / (√(1 - t) * √(1 + x*t) * (1 + x*t))

def G (p x : ℝ) : ℝ := slopeIntegral p x / √x

def referenceAngle (c x : ℝ) : ℝ := 2 * arcsin (√x / √(D c x))

variable {p c x t : ℝ}

theorem f_bounds (hp : 1 ≤ p) (ht : t ∈ Icc (0 : ℝ) 1) : f p t ∈ Icc 1 p := by
  unfold f
  split
  · exact ⟨hp, le_rfl⟩
  next h =>
    have hpos := sub_pos.mpr (lt_of_le_of_ne ht.2 h)
    have hpow := one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith [ht.1]) hp
    rw [show 1 + (t - 1) = t by ring] at hpow
    exact ⟨(le_div_iff₀ hpos).2 (by linarith [rpow_le_self_of_le_one ht.1 ht.2 hp]),
      (div_le_iff₀ hpos).2 (by linarith)⟩

theorem d_bounds (hp : 1 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) : d p x ∈ Icc 1 p := by
  unfold d
  constructor
  · nlinarith [hx.2]
  · nlinarith [hx.1]

theorem D_ge (hp : 1 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) : 1 + x ≤ D p x :=
  add_le_add_left (d_bounds hp hx).1 x

theorem Q_bounds (hp : 1 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 + x*t ≤ Q p x t ∧ Q p x t ≤ Qc p x t := by
  have h := f_bounds hp ht
  unfold Q Qc
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hx.2)]
  · gcongr
    · exact sub_nonneg.mpr hx.2
    · exact h.2

theorem Q_ge_one (hp : 1 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ Q p x t :=
  (le_add_of_nonneg_right (mul_nonneg hx.1 ht.1)).trans (Q_bounds hp hx ht).1

private theorem integrate_positive_deriv {g v : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (v t) t)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ v t) :
    IntegrableOn v (Ioo 0 1) ∧ (∫ t in Ioo (0 : ℝ) 1, v t) = g 1 - g 0 := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi)

private theorem reference_primitive (hc : 0 < c) (hx : x ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => -2 * arcsin (√x * √(1-u) / √(D c x))) (referenceDensity c x t) t := by
  have hx' := hx.1
  have ht' := sub_pos.mpr ht.2
  have hD : 0 < D c x := add_pos (add_pos (mul_pos hc (sub_pos.mpr hx.2)) hx') hx'
  have hQ : 0 < Qc c x t := by
    unfold Qc
    have := ht.1
    have := sub_pos.mpr hx.2
    positivity
  have he : 1 - (√x * √(1-t) / √(D c x))^2 = Qc c x t / D c x := by
    rw [div_pow, mul_pow, sq_sqrt hx'.le, sq_sqrt ht'.le, sq_sqrt hD.le]
    field_simp
    unfold Qc D d
    ring
  have hpos := div_pos hQ hD
  rw [← he] at hpos
  have h := (((hasDerivAt_id' t).const_sub 1).sqrt ht'.ne').const_mul (√x) |>.div_const (√(D c x))
  have hh := ((hasDerivAt_arcsin (x := √x * √(1-t) / √(D c x))
    (by intro e; rw [e] at hpos; norm_num at hpos)
    (by intro e; rw [e] at hpos; norm_num at hpos)).comp t h).const_mul (-2 : ℝ)
  unfold referenceDensity
  convert hh using 1
  · rfl
  rw [he, sqrt_div hQ.le]
  field_simp

theorem reference_integral (hc : 0 < c) (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (referenceDensity c x) (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, referenceDensity c x t) = referenceAngle c x := by
  have h := integrate_positive_deriv (by fun_prop) (fun _ ht => reference_primitive hc hx ht)
    (by intros; unfold referenceDensity; positivity)
  simpa [referenceAngle] using h

private theorem slope_primitive (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => (-2 / (1+x)) * (√(1-u) / √(1+x*u))) (referenceSlope x t) t := by
  have hx' := hx.1
  have ht' := sub_pos.mpr ht.2
  have ht0 := ht.1
  have hm : 0 < 1+x*t := by positivity
  have h := ((hasDerivAt_id' t).const_sub 1).sqrt ht'.ne'
  have k := (((hasDerivAt_id' t).const_mul x).const_add 1).sqrt hm.ne'
  convert (h.div k (sqrt_pos.mpr hm).ne').const_mul (-2 / (1+x)) using 1
  dsimp [referenceSlope]
  rw [sq_sqrt hm.le]
  field_simp
  rw [mul_comm t x, sq_sqrt hm.le, sq_sqrt ht'.le]
  ring

theorem reference_slope_integral (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (referenceSlope x) (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, referenceSlope x t) = 2 / (1+x) := by
  have hc : ContinuousOn (fun u => (-2 / (1+x)) * (√(1-u) / √(1+x*u))) (Icc (0:ℝ) 1) := by
    have := hx.1
    fun_prop (disch := intros t ht; have := ht.1; positivity)
  have h := integrate_positive_deriv hc (fun _ ht => slope_primitive hx ht)
    (by intro t ht; have := ht.1; have := hx.1; unfold referenceSlope; positivity)
  simpa [neg_div] using h

theorem reference_trig (hc : 0 < c) (hx : x ∈ Ioo (0 : ℝ) 1) :
    referenceAngle c x ∈ Ioo (0 : ℝ) (π / 2) ∧
    cos (referenceAngle c x) = c * (1-x) / D c x ∧
    sin (referenceAngle c x) = 2 * √x * √(d c x) / D c x := by
  have hx' := hx.1
  have hd : 0 < d c x := add_pos (mul_pos hc (sub_pos.mpr hx.2)) hx'
  have hD : 0 < D c x := add_pos hd hx'
  have hz : 0 < √x / √(D c x) := by positivity
  have hz1 : √x / √(D c x) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact sqrt_le_sqrt (le_add_of_nonneg_left hd.le)
  have hs := sin_arcsin (by linarith : -1 ≤ √x / √(D c x)) hz1
  have he : 1 - (√x / √(D c x))^2 = d c x / D c x := by
    rw [div_pow, sq_sqrt hx'.le, sq_sqrt hD.le]
    field_simp
    unfold D
    ring
  have hcos : cos (referenceAngle c x) = c * (1-x) / D c x := by
    rw [referenceAngle, cos_two_mul', hs, cos_arcsin, he, sq_sqrt (by positivity), div_pow,
      sq_sqrt hx'.le, sq_sqrt hD.le]
    unfold d
    ring
  refine ⟨⟨mul_pos two_pos (arcsin_pos.mpr hz), ?_⟩, hcos, ?_⟩
  · by_contra! h
    have hi : referenceAngle c x ≤ π := by
      unfold referenceAngle
      linarith [arcsin_le_pi_div_two (√x / √(D c x))]
    have hle := cos_le_cos_of_nonneg_of_le_pi (by positivity) hi h
    rw [cos_pi_div_two, hcos] at hle
    have := sub_pos.mpr hx.2
    exact (not_lt.mpr hle) (by positivity)
  · rw [referenceAngle, sin_two_mul, hs, cos_arcsin, he, sqrt_div hd.le]
    rw [← sq_sqrt hD.le] -- combine the two equal square-root denominators
    rw [sqrt_sq (by positivity)]
    ring

theorem angleDensity_one_integral (p : ℝ) :
    IntegrableOn (angleDensity p 1) (Ioo 0 1) ∧ A p 1 = π/2 := by
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt arcsin (angleDensity p 1 t) t := by
    intro t ht
    have he : angleDensity p 1 t = 1 / √(1 - t^2) := by
      simp only [angleDensity, Q, sqrt_one, sub_self, one_mul, zero_mul, add_zero]
      rw [← sqrt_mul (sub_nonneg.mpr ht.2.le), show (1-t)*(1+t) = 1-t^2 by ring]
    rw [he]
    exact hasDerivAt_arcsin (by linarith [ht.1]) ht.2.ne
  have h := integrate_positive_deriv continuous_arcsin.continuousOn hd
    (by intros; unfold angleDensity; positivity)
  simpa [A] using h

end Fisher.Scatter
