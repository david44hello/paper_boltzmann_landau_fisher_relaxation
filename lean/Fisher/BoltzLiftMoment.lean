-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftChord
public import Fisher.BoltzLiftVelocity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- Archimedes' spherical zone theorem for normalized area on the unit
two-sphere. The height in any fixed unit direction is uniform. -/
def SphericalZoneFormula : Prop :=
  ∀ ξ : Sphere, MeasurePreserving (fun σ : Sphere => cosine (ξ, σ)) surf
    ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1))

def momentKernel (b : Kernel) (ξ σ : Sphere) : ℝ :=
  (1 - cosine (ξ, σ) ^ 2) * b (cosine (ξ, σ))

theorem angular_moment (hz : SphericalZoneFormula) {b : Kernel} (hb : AngularKernel b)
    (ξ : Sphere) : Integrable (momentKernel b ξ) surf ∧
      (∫ σ, momentKernel b ξ σ ∂surf) = B₂ b := by
  let F := fun c => (1 - c ^ 2) * b c
  let μ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)
  have hi : Integrable F μ := hb.2.2.smul_measure (by finiteness)
  have h := hz ξ
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  have hm : AEStronglyMeasurable F (surf.map (fun σ => cosine (ξ, σ))) := by
    rw [h.map_eq]
    exact hi.aestronglyMeasurable
  change (∫ σ, F (cosine (ξ, σ)) ∂surf) = _
  rw [← integral_map h.measurable.aemeasurable hm, h.map_eq, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, B₂, F]
  ring

theorem polar_envelope {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 6) :
    Integrable (fun x : V × ℝ => x.2 ^ p * envelope x) polarVolume := by
  have hm : Integrable (fun m : V => ((1 + ‖m‖ ^ 2) ^ 2)⁻¹) := tail_integrable
  have hr : Integrable (fun r : ℝ => (1 + r ^ 2)⁻¹) := by
    have hi : Integrable (fun r : ℝ => (1 + ‖r‖ ^ 2) ^ (-(2 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num)
    convert hi using 1
    ext r
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_one, Real.norm_eq_abs, sq_abs]
  refine (hm.mul_prod hr.integrableOn).mono' (by unfold envelope; fun_prop) ?_
  filter_upwards [positive_radius] with x hx
  have h₁ : 1 ≤ 1 + x.2 ^ 2 := by nlinarith
  have h₂ : x.2 ^ p ≤ (1 + x.2 ^ 2) ^ 3 := by
    rcases le_total x.2 1 with h | h
    · exact (Real.rpow_le_one hx.le h hp).trans (one_le_pow₀ h₁)
    · refine (Real.rpow_le_rpow_of_exponent_le h hp').trans ?_
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (6 : ℕ) = 2 * 3 by decide, pow_mul]
      gcongr
      linarith
  have hen := envelope_pos x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hen.le)]
  refine (mul_le_mul_of_nonneg_right h₂ hen.le).trans ?_
  unfold envelope
  field_simp
  calc
    _ ≤ (1 + ‖x.1‖ ^ 2 + x.2 ^ 2) ^ 4 * (1 + ‖x.1‖ ^ 2 + x.2 ^ 2) ^ 2 := by
      gcongr ?_ ^ 4 * ?_ ^ 2 <;> nlinarith [sq_nonneg ‖x.1‖, sq_nonneg x.2]
    _ = _ := by ring

theorem hell_measurable {g : Density} (hg : Continuous g) {b : Kernel} (hb : Measurable b) :
    Measurable (fun x => jumpH b (fiber g x)) := by
  have hf : Continuous (Function.uncurry (fiber g)) :=
    (hg.comp (f := fun z : (V × ℝ) × V => z.1.1 + (z.1.2 / 2) • z.2) (by fun_prop)).mul
      (hg.comp (f := fun z : (V × ℝ) × V => z.1.1 - (z.1.2 / 2) • z.2) (by fun_prop))
  have h₁ : Measurable (fun z : (V × ℝ) × Pair => fiber g z.1 z.2.1) :=
    hf.measurable.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd.fst))
  have h₂ : Measurable (fun z : (V × ℝ) × Pair => fiber g z.1 z.2.2) :=
    hf.measurable.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd.snd))
  have hcos : Measurable cosine := by unfold cosine; fun_prop
  have hm : Measurable (fun z : (V × ℝ) × Pair =>
      pairCost (hellCost (fiber g z.1)) b z.2) :=
    (((h₂.sub h₁).pow_const (2 : ℕ)).div (h₂.add h₁)).mul ((hb.comp hcos).comp measurable_snd)
  let : SFinite pairMeasure := by unfold pairMeasure; infer_instance
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := pairMeasure)).measurable

theorem Slice.hell_integral {b : Kernel} {L C δ : ℝ} {g : Density} (h : Slice g δ C)
    (hz : SphericalZoneFormula) (hb : AngularKernel b) (hc : Certified b L)
    (x : V × ℝ) (hr : 0 < x.2) :
    jumpH b (fiber g x) ≤ (6 * chordBound C x * (C / δ * x.2)) * B₂ b := by
  let F := pairCost (hellCost (fiber g x)) b
  let K := 6 * chordBound C x * (C / δ * x.2)
  have hi : Integrable F (surf.prod surf) :=
    (hc _ (fiber_positive h.smooth h.pos x) (fiber_even g x)).1.hellinger
  change (∫ p, F p ∂surf.prod surf) ≤ K * B₂ b
  rw [integral_prod _ hi]
  refine le_trans (b := ∫ _ : Sphere, K * B₂ b ∂surf) ?_ (by simp)
  refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
  filter_upwards [hi.prod_right_ae] with ξ hξ
  obtain ⟨hi', he⟩ := angular_moment hz hb ξ
  rw [← he, ← integral_const_mul]
  refine integral_mono hξ (hi'.const_mul _) fun σ => ?_
  exact (mul_le_mul_of_nonneg_right (h.hell_bound x hr (ξ, σ))
    (hb.2.1 _ (cosine_mem (ξ, σ)))).trans (by rw [mul_assoc]; exact le_rfl)

theorem Slice.hell_integrable {b : Kernel} {γ L C δ : ℝ} {g : Density} (h : Slice g δ C)
    (hz : SphericalZoneFormula) (hb : AngularKernel b) (hc : Certified b L)
    (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) :
    Integrable (raw γ (jumpH b) g) polarVolume := by
  have hi := polar_envelope (p := γ + 3) (by linarith) (by linarith)
  have hm : Measurable (raw γ (jumpH b) g) :=
    ((measurable_snd.pow_const (γ - 2)).mul (hell_measurable h.smooth.continuous hb.1)).mul
      (measurable_snd.pow_const (2 : ℕ))
  refine (hi.const_mul (6 * (4 ^ 6 * C ^ 2) * (C / δ) * B₂ b)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [positive_radius] with x hx
  have hH : 0 ≤ jumpH b (fiber g x) := integral_nonneg fun p =>
    mul_nonneg (hellCost_nonneg (fiber_positive h.smooth h.pos x) p) (hb.2.1 _ (cosine_mem p))
  have hR := Real.rpow_nonneg hx.le (γ - 2)
  unfold raw
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.hell_integral hz hb hc x hx) hR) (sq_nonneg _)).trans ?_
  rw [show γ + 3 = (γ - 2) + ((5 : ℕ) : ℝ) by norm_num; ring, Real.rpow_add hx,
    Real.rpow_natCast]
  unfold chordBound
  exact le_of_eq (by ring)

end Fisher.BoltzLift
