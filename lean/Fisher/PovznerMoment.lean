-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerFar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner


variable {μ : V → V → ℝ → Measure Sphere} {k γ : ℝ} {b : Kernel} {f : Density}

/-- Integrability of the weighted density at exponent 2p. -/
def FiniteMoment (p : ℝ) (f : Density) := Integrable (fun v => s v ^ p * f v)

lemma integral_s_pow (p : ℝ) (f : Density) :
    (∫ v, s v ^ p * f v) = weightMoment (2*p) f := by
  simp only [weightMoment, s_pow]

lemma integrable_density (hf : Normalized f) : Integrable f :=
  Integrable.of_integral_ne_zero (by rw [hf.mass]; norm_num)

lemma shifted_energy (hf : Normalized f) :
    Integrable (fun v => s v * f v) ∧ (∫ v, s v * f v) = 4 := by
  have hi : Integrable (fun v => ‖v‖^2 * f v) :=
    Integrable.of_integral_ne_zero (by rw [hf.energy]; norm_num)
  simp only [s, add_mul, one_mul]
  exact ⟨(integrable_density hf).add hi, by
    rw [integral_add (integrable_density hf) hi, hf.mass, hf.energy]; norm_num⟩

lemma cold_energy (hf : Normalized f) :
    Integrable (fun v => (8 - s v) * f v) ∧ (∫ v, (8 - s v) * f v) = 4 := by
  obtain ⟨hi,he⟩ := shifted_energy hf
  have h := (integrable_density hf).const_mul 8
  simp only [sub_mul]
  exact ⟨h.sub hi, by rw [integral_sub h hi, integral_const_mul, hf.mass, he]; norm_num⟩

lemma pair_nonneg (hf : Normalized f) : ∀ᵐ p : V × V, 0 ≤ f p.1 * f p.2 := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.nonneg,
    Measure.quasiMeasurePreserving_snd.ae hf.nonneg] with p hp hq using mul_nonneg hp hq

def pairRate (K : V → V → ℝ) (f : Density) (p : V × V) := K p.1 p.2 * (f p.1 * f p.2)

def farRate (μ : V → V → ℝ → Measure Sphere) (k γ : ℝ) (b : Kernel) (f : Density) :=
  (∫ p, pairRate (far μ k γ b) f p) / 2

/-- Integrated far-pair moment inequality before absorption. At and above
γ = -2 the far rate already includes the full collision integral. -/
theorem far_moment (hk : 1 < k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : AngularData μ k b) (hf : Normalized f)
    (hl : FiniteMoment (lowerPower k γ) f) (ht : FiniteMoment (topPower k γ) f)
    (hfar : Integrable (pairRate (far μ k γ b) f)) :
    farRate μ k γ b f ≤ B₂ b *
      (2 * farCoeff k γ * weightMoment (2 * lowerPower k γ) f -
        2 * drag k γ * weightMoment (2 * topPower k γ) f) := by
  obtain ⟨hi,he⟩ := shifted_energy hf
  obtain ⟨hj,hj'⟩ := cold_energy hf
  unfold FiniteMoment at hl ht
  have h₁ := (hl.mul_prod hi).const_mul (farCoeff k γ)
  have h₂ := (ht.mul_prod hj).const_mul (drag k γ)
  have h := integral_mono_ae hfar ((h₁.sub h₂).const_mul (B₂ b)) (by
    filter_upwards [pair_nonneg hf] with p hp
    exact (mul_le_mul_of_nonneg_right (far_pointwise hk hg hb hB hμ p.1 p.2) hp).trans
      (le_of_eq (by simp only [Pi.sub_apply]; ring)))
  rw [Measure.volume_eq_prod, integral_const_mul, integral_sub' h₁ h₂,
    integral_const_mul, integral_const_mul,
    integral_prod_mul (fun v => s v ^ lowerPower k γ * f v) (fun w => s w * f w),
    integral_prod_mul (fun v => s v ^ topPower k γ * f v) (fun w => (8 - s w) * f w),
    he, hj', integral_s_pow, integral_s_pow] at h
  rw [farRate, Measure.volume_eq_prod]
  linarith


lemma weighted_measurable (hf : Normalized f) (p : ℝ) :
    AEStronglyMeasurable (fun v => s v ^ p * f v) volume :=
  (continuous_s.rpow_const (fun _ => Or.inl (s_pos _).ne')).aestronglyMeasurable.mul
    (integrable_density hf).aestronglyMeasurable

lemma finite_lower {p q : ℝ} (hf : Normalized f) (hp : p ≤ q) (hq : FiniteMoment q f) :
    FiniteMoment p f := by
  refine Integrable.mono' hq (weighted_measurable hf p) ?_
  filter_upwards [hf.nonneg] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (s_pos v) p).le hv)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_s _) hp) hv

lemma moment_mono {p q : ℝ} (hf : Normalized f) (hp : p ≤ q) (hq : FiniteMoment q f) :
    weightMoment (2*p) f ≤ weightMoment (2*q) f := by
  rw [← integral_s_pow, ← integral_s_pow]
  refine integral_mono_ae (finite_lower hf hp hq) hq ?_
  filter_upwards [hf.nonneg] with v hv using
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_s _) hp) hv

lemma moment_nonneg (hf : Normalized f) (p : ℝ) : 0 ≤ weightMoment p f := by
  unfold weightMoment
  apply integral_nonneg_of_ae
  filter_upwards [hf.nonneg] with v hv using
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hv

def absorbCoeff (A c p q : ℝ) := A * (1 + (A/c)^((q-p)⁻¹)) ^ max p 0

lemma absorbCoeff_pos {A c p q : ℝ} (hA : 0 < A) (hc : 0 < c) :
    0 < absorbCoeff A c p q := by unfold absorbCoeff; positivity

lemma absorb_power {A c p q x : ℝ} (hA : 0 < A) (hc : 0 < c) (hp : p < q) (hx : 1 ≤ x) :
    A*x^p - c*x^q ≤ absorbCoeff A c p q := by
  have hx' : 0 < x := by linarith
  have ht := sub_pos.mpr hp
  rcases le_total x ((A/c)^((q-p)⁻¹)) with h | h
  · refine (sub_le_self _ (by positivity : 0 ≤ c*x^q)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact (Real.rpow_le_rpow_of_exponent_le hx (le_max_left p 0)).trans
      (Real.rpow_le_rpow hx'.le (by linarith) (le_max_right _ _))
  · have h₁ := Real.rpow_le_rpow (by positivity) h ht.le
    rw [Real.rpow_inv_rpow (by positivity) ht.ne', Real.rpow_sub hx'] at h₁
    have h₂ := (div_le_div_iff₀ hc (Real.rpow_pos_of_pos hx' p)).mp h₁
    exact (sub_nonpos.mpr (by linarith)).trans (absorbCoeff_pos hA hc).le


/-- Absorb the lower moment into an arbitrarily small multiple of the
coercive moment. This includes negative lower orders. -/
theorem absorb_moment {A c p q : ℝ} (hA : 0 < A) (hc : 0 < c) (hp : p < q)
    (hf : Normalized f) (hq : FiniteMoment q f) :
    A * weightMoment (2*p) f - c * weightMoment (2*q) f ≤ absorbCoeff A c p q := by
  have hl := finite_lower hf hp.le hq
  unfold FiniteMoment at hl hq
  have h := integral_mono_ae ((hl.const_mul A).sub (hq.const_mul c))
    ((integrable_density hf).const_mul (absorbCoeff A c p q)) (by
      filter_upwards [hf.nonneg] with v hv
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (absorb_power hA hc hp (one_le_s v)) hv)
      simp only [Pi.sub_apply]; ring)
  rwa [integral_sub' (hl.const_mul A) (hq.const_mul c), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_s_pow, integral_s_pow, hf.mass, mul_one] at h

def farConstant (k γ : ℝ) :=
  absorbCoeff (2 * farCoeff k γ) (drag k γ) (lowerPower k γ) (topPower k γ)

lemma farConstant_pos (hk : 1 < k) : 0 < farConstant k γ :=
  absorbCoeff_pos (mul_pos (by norm_num) (farCoeff_pos hk)) (drag_pos hk)

theorem far_absorbed (hk : 1 < k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : AngularData μ k b) (hf : Normalized f)
    (ht : FiniteMoment (topPower k γ) f) (hfar : Integrable (pairRate (far μ k γ b) f)) :
    farRate μ k γ b f ≤ B₂ b *
      (farConstant k γ - drag k γ * weightMoment (2*k + γ) f) := by
  have hp := power_gap (k := k) hg
  have h := absorb_moment (mul_pos (by norm_num : (0:ℝ) < 2) (farCoeff_pos (γ := γ) hk))
    (drag_pos (γ := γ) hk) hp hf ht
  refine (far_moment hk hg hb hB hμ hf (finite_lower hf hp.le ht) ht hfar).trans
    (mul_le_mul_of_nonneg_left ?_ hB.le)
  rw [show 2*k + γ = 2 * topPower k γ by unfold topPower; ring, farConstant]
  linarith

end Fisher.Povzner
