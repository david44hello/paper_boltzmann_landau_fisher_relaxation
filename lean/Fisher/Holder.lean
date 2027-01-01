-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace Fisher.Holder

section Interpolation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma memLp_root {p : ℝ} (hp : 0 < p) {f : α → ℝ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hfi : Integrable f μ) :
    MemLp (fun x => f x ^ p⁻¹) (ENNReal.ofReal p) μ := by
  have hm := (hfi.aemeasurable.pow_const p⁻¹).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  refine hfi.congr ?_
  filter_upwards [hf] with x hx
  change f x = ‖f x ^ p⁻¹‖ ^ p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), Real.rpow_inv_rpow hx hp.ne']

private lemma integral_root_mul_root {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : α → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    Integrable (fun x => f x ^ p⁻¹ * g x ^ q⁻¹) μ ∧
    (∫ x, f x ^ p⁻¹ * g x ^ q⁻¹ ∂μ) ^ p ≤
      (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ^ (p - 1) := by
  have hf' := memLp_root hpq.pos hf hfi
  have hg' := memLp_root hpq.symm.pos hg hgi
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal
  refine ⟨hf'.integrable_mul hg', ?_⟩
  have hf0 : ∀ᵐ x ∂μ, 0 ≤ f x ^ p⁻¹ := hf.mono fun _ h => Real.rpow_nonneg h _
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x ^ q⁻¹ := hg.mono fun _ h => Real.rpow_nonneg h _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hg0 hf' hg'
  have hfp : (∫ x, (f x ^ p⁻¹) ^ p ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hf.mono fun _ h => Real.rpow_inv_rpow h hpq.ne_zero)
  have hgq : (∫ x, (g x ^ q⁻¹) ^ q ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hg.mono fun _ h => Real.rpow_inv_rpow h hpq.symm.ne_zero)
  rw [hfp, hgq, one_div, one_div] at h
  have hfg : 0 ≤ ∫ x, f x ^ p⁻¹ * g x ^ q⁻¹ ∂μ :=
    integral_nonneg_of_ae ((hf0.and hg0).mono fun _ h => mul_nonneg h.1 h.2)
  have hF := integral_nonneg_of_ae hf
  have hG := integral_nonneg_of_ae hg
  refine (Real.rpow_le_rpow hfg h hpq.nonneg).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hF _) (Real.rpow_nonneg hG _),
    Real.rpow_inv_rpow hF hpq.ne_zero, ← Real.rpow_mul hG,
    mul_comm q⁻¹, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]

/-- Weighted Hölder before division by the radial moment. Finiteness of the two
weighted integrals already implies integrability of the unweighted information. -/
theorem weighted_holder {r u : α → ℝ} {γ θ : ℝ} (hθ : 0 < θ)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hu : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hd : Integrable (fun x => r x ^ (γ - 2) * u x ^ (1 + θ)) μ)
    (hm : Integrable (fun x => r x ^ ((2 - γ) / θ)) μ) :
    Integrable u μ ∧
    (∫ x, u x ∂μ) ^ (1 + θ) ≤
      (∫ x, r x ^ (γ - 2) * u x ^ (1 + θ) ∂μ) *
      (∫ x, r x ^ ((2 - γ) / θ) ∂μ) ^ θ := by
  have hp : 1 < 1 + θ := by linarith
  have hpq : Real.HolderConjugate (1 + θ) ((1 + θ) / θ) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr (by rw [add_sub_cancel_left])
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ r x ^ (γ - 2) * u x ^ (1 + θ) :=
    (hr.and hu).mono fun _ h =>
      mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2 _)
  have hm0 : ∀ᵐ x ∂μ, 0 ≤ r x ^ ((2 - γ) / θ) :=
    hr.mono fun _ h => Real.rpow_nonneg h.le _
  obtain ⟨hi, hle⟩ := integral_root_mul_root hpq hd0 hm0 hd hm
  have heq : (fun x => (r x ^ (γ - 2) * u x ^ (1 + θ)) ^ (1 + θ)⁻¹ *
      (r x ^ ((2 - γ) / θ)) ^ ((1 + θ) / θ)⁻¹) =ᵐ[μ] u := by
    filter_upwards [hr, hu] with x hx hy
    rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy _),
      Real.rpow_rpow_inv hy hpq.ne_zero, mul_right_comm,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    have hc : (γ - 2) * (1 + θ)⁻¹ + (2 - γ) / θ * ((1 + θ) / θ)⁻¹ = 0 := by
      field_simp
      ring
    rw [hc, Real.rpow_zero, one_mul]
  rw [integral_congr_ae heq, add_sub_cancel_left] at hle
  exact ⟨hi.congr heq, hle⟩

/-- The moment order in the dissipation estimate is in the convex range. -/
theorem one_le_moment_order {γ θ : ℝ} (hγ : γ ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    1 ≤ (2 - γ) / θ :=
  (le_div_iff₀ hθ).mpr (by linarith)

theorem holderConstant_pos (H₀ γ : ℝ) : 0 < holderConstant H₀ γ := by
  unfold holderConstant
  positivity

private lemma entropy_factor_le {H₀ θ : ℝ} (hH : 0 ≤ H₀) (hθ₁ : θ ≤ 1) :
    (Real.exp (-H₀) / Real.sqrt 3) ^ 2 ≤
      (Real.exp (-H₀) / Real.sqrt 3) ^ (1 + θ) := by
  have he : Real.exp (-H₀) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH)
  have hs : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one (by positivity : 0 < Real.sqrt 3)).mpr (he.trans hs)) (by linarith)

/-- Static Hölder lower bound for the weighted dissipation. Both input integrals
on the right of weighted Hölder are finite. No normalization of the measure is needed. -/
theorem holder_lower_bound {r u : α → ℝ} {γ θ H₀ I M : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hH : 0 ≤ H₀) (hI : 0 ≤ I)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hu : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hd : Integrable (fun x => r x ^ (γ - 2) * u x ^ (1 + θ)) μ)
    (hm : Integrable (fun x => r x ^ ((2 - γ) / θ)) μ)
    (hcoercive : Real.exp (-H₀) / Real.sqrt 3 * I ≤ ∫ x, u x ∂μ)
    (hmoment : (∫ x, r x ^ ((2 - γ) / θ) ∂μ) ≤ (2 : ℝ) ^ ((2 - γ) / θ) * M) :
    holderConstant H₀ γ * (I ^ (1 + θ) / M ^ θ) ≤
      ∫ x, r x ^ (γ - 2) * u x ^ (1 + θ) ∂μ := by
  have hd0 : 0 ≤ ∫ x, r x ^ (γ - 2) * u x ^ (1 + θ) ∂μ :=
    integral_nonneg_of_ae ((hr.and hu).mono fun _ h =>
      mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2 _))
  have hm0 : 0 ≤ ∫ x, r x ^ ((2 - γ) / θ) ∂μ :=
    integral_nonneg_of_ae (hr.mono fun _ h => Real.rpow_nonneg h.le _)
  have hM := nonneg_of_mul_nonneg_right (hm0.trans hmoment) (by positivity)
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM, Real.zero_rpow hθ.ne', div_zero, mul_zero]
    exact hd0
  have h := calc
    (Real.exp (-H₀) / Real.sqrt 3) ^ 2 * I ^ (1 + θ)
        ≤ (Real.exp (-H₀) / Real.sqrt 3) ^ (1 + θ) * I ^ (1 + θ) :=
          mul_le_mul_of_nonneg_right (entropy_factor_le hH hθ₁) (by positivity)
    _ = (Real.exp (-H₀) / Real.sqrt 3 * I) ^ (1 + θ) :=
          (Real.mul_rpow (by positivity) hI).symm
    _ ≤ (∫ x, u x ∂μ) ^ (1 + θ) := Real.rpow_le_rpow (by positivity) hcoercive (by positivity)
    _ ≤ _ := (weighted_holder hθ hr hu hd hm).2
    _ ≤ (∫ x, r x ^ (γ - 2) * u x ^ (1 + θ) ∂μ) *
          ((2 : ℝ) ^ ((2 - γ) / θ) * M) ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hmoment hθ.le) hd0
  rw [Real.mul_rpow (by positivity) hM.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    div_mul_cancel₀ _ hθ.ne'] at h
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by positivity)).mpr h)
  rw [holderConstant, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end Interpolation

section Product

/-- Two-point Jensen inequality applied after the triangle inequality. -/
theorem norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    {q : ℝ} (hq : 1 ≤ q) (v w : E) :
    ‖v - w‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖v‖ ^ q + ‖w‖ ^ q) := by
  have hj := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (norm_nonneg v))
    (Set.mem_Ici.mpr (norm_nonneg w)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  calc
    ‖v - w‖ ^ q ≤ (‖v‖ + ‖w‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) (by linarith)
    _ = (2 : ℝ) ^ q * (1 / 2 * ‖v‖ + 1 / 2 * ‖w‖) ^ q := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ q * (1 / 2 * ‖v‖ ^ q + 1 / 2 * ‖w‖ ^ q) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma product_nonneg {f : Density} (hf0 : ∀ᵐ v, 0 ≤ f v) :
    ∀ᵐ z : V × V, 0 ≤ f z.1 * f z.2 := by
  have hv : ∀ᵐ z : V × V, 0 ≤ f z.1 := Measure.quasiMeasurePreserving_fst.ae hf0
  have hw : ∀ᵐ z : V × V, 0 ≤ f z.2 := Measure.quasiMeasurePreserving_snd.ae hf0
  exact (hv.and hw).mono fun _ h => mul_nonneg h.1 h.2

/-- A density of unit mass with finite raw moment of order `q ≥ 1` has an
integrable relative-radius moment under its product density, bounded by
`2 ^ q` times the original moment. -/
theorem product_radius_moment {q : ℝ} (hq : 1 ≤ q) {f : Density}
    (hf0 : ∀ᵐ v, 0 ≤ f v) (hmass : ∫ v, f v = 1)
    (hm : Integrable (fun v => ‖v‖ ^ q * f v)) :
    Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ q * (f z.1 * f z.2)) ∧
    (∫ z : V × V, ‖z.1 - z.2‖ ^ q * (f z.1 * f z.2)) ≤ (2 : ℝ) ^ q * moment q f := by
  have hf := integrable_of_integral_eq_one hmass
  let g : Density := fun v => ‖v‖ ^ q * f v
  let majorant := fun z : V × V =>
    (2 : ℝ) ^ (q - 1) * (g z.1 * f z.2 + f z.1 * g z.2)
  have hmaj : Integrable majorant :=
    ((hm.mul_prod hf).add (hf.mul_prod hm)).const_mul _
  have hprod := product_nonneg hf0
  have hle : ∀ᵐ z : V × V, ‖z.1 - z.2‖ ^ q * (f z.1 * f z.2) ≤ majorant z := by
    filter_upwards [hprod] with z hz
    refine (mul_le_mul_of_nonneg_right (norm_sub_rpow_le hq z.1 z.2) hz).trans_eq ?_
    dsimp [majorant, g]
    ring
  have hi : Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ q * (f z.1 * f z.2)) := by
    refine hmaj.mono_nonneg ?_ ?_ hle
    · have hr : Measurable (fun z : V × V => ‖z.1 - z.2‖ ^ q) := by fun_prop
      exact hr.aestronglyMeasurable.mul (hf.mul_prod hf).aestronglyMeasurable
    · exact hprod.mono fun _ h => mul_nonneg (by positivity) h
  refine ⟨hi, (integral_mono_ae hi hmaj hle).trans_eq ?_⟩
  unfold majorant
  rw [Measure.volume_eq_prod, integral_const_mul, integral_add (hm.mul_prod hf) (hf.mul_prod hm),
    integral_prod_mul g f, integral_prod_mul f g, hmass,
    Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  change (2 : ℝ) ^ q / 2 * (moment q f * 1 + 1 * moment q f) = _
  ring

end Product

section Fibers

@[fun_prop]
theorem measurable_centerRadius : Measurable centerRadius := by
  unfold centerRadius
  fun_prop

/-- Transfer of integrability and integrals from the fibers to the original pair. -/
theorem fiber_change_of_variables {f : Density} (hf : Normalized f) {φ : V × ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (fiberMeasure f)) :
    (Integrable φ (fiberMeasure f) ↔
      Integrable (fun z : V × V => φ (centerRadius z) * (f z.1 * f z.2))) ∧
    (∫ x, φ x ∂fiberMeasure f) =
      ∫ z : V × V, φ (centerRadius z) * (f z.1 * f z.2) := by
  have hi := integrable_of_integral_eq_one hf.mass
  have hF : AEMeasurable (fun z : V × V => ENNReal.ofReal (f z.1 * f z.2)) volume :=
    (hi.mul_prod hi).aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ z : V × V, ENNReal.ofReal (f z.1 * f z.2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z : V × V => (ENNReal.ofReal (f z.1 * f z.2)).toReal • φ (centerRadius z))
      =ᵐ[volume] fun z => φ (centerRadius z) * (f z.1 * f z.2) := by
    filter_upwards [product_nonneg hf.nonneg] with z hz
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]
  unfold fiberMeasure at hφ ⊢
  rw [integrable_map_measure hφ measurable_centerRadius.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hF htop,
    integral_map measurable_centerRadius.aemeasurable hφ,
    integral_withDensity_eq_integral_toReal_smul₀ hF htop]
  exact ⟨integrable_congr he, integral_congr_ae he⟩

theorem fiberMeasure_probability {f : Density} (hf : Normalized f) :
    IsProbabilityMeasure (fiberMeasure f) := by
  have h := (fiber_change_of_variables hf (φ := fun _ => 1) aestronglyMeasurable_const).2
  rw [integral_const, smul_eq_mul, mul_one] at h
  apply isProbabilityMeasure_iff_real.mpr
  simp only [one_mul] at h
  rw [h, Measure.volume_eq_prod, integral_prod_mul f f, hf.mass, one_mul]

theorem radius_pos_ae (f : Density) : ∀ᵐ x ∂fiberMeasure f, 0 < x.2 := by
  unfold fiberMeasure
  rw [ae_map_iff measurable_centerRadius.aemeasurable
    (measurableSet_lt measurable_const measurable_snd)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ z : V × V, 0 < ‖z.1 - z.2‖
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm
  exact ae_of_all _ fun v => ((volume : Measure V).ae_ne v).mono fun _ hw =>
    norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)

/-- The radial moment is the product moment, hence it is controlled by the
one-particle raw moment. -/
theorem fiber_radius_moment {q : ℝ} (hq : 1 ≤ q) {f : Density} (hf : Normalized f)
    (hm : Integrable (fun v => ‖v‖ ^ q * f v)) :
    Integrable (fun x => x.2 ^ q) (fiberMeasure f) ∧
    (∫ x, x.2 ^ q ∂fiberMeasure f) ≤ (2 : ℝ) ^ q * moment q f := by
  obtain ⟨hi, he⟩ := fiber_change_of_variables hf (φ := fun x => x.2 ^ q)
    (measurable_snd.pow_const q).aestronglyMeasurable
  obtain ⟨hi', hle⟩ := product_radius_moment hq hf.nonneg hf.mass hm
  exact ⟨hi.mpr hi', he.trans_le hle⟩

/-- In the density application the denominator in the Hölder estimate is positive. -/
theorem moment_pos {q : ℝ} {f : Density} (hf : Normalized f)
    (hm : Integrable (fun v => ‖v‖ ^ q * f v)) : 0 < moment q f := by
  have h0 : ∀ᵐ v, 0 ≤ ‖v‖ ^ q * f v := hf.nonneg.mono fun _ h => mul_nonneg (by positivity) h
  refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae h0 hm).mp h.symm
  have hz : f =ᵐ[volume] fun _ => 0 := by
    filter_upwards [he, (volume : Measure V).ae_ne 0] with v hv hv0
    exact (mul_eq_zero.mp hv).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv0) _).ne'
  have hmass := hf.mass
  rw [integral_congr_ae hz, integral_zero] at hmass
  exact zero_ne_one hmass

end Fibers

section Polar

open Set

theorem centerRadius_velocityPair (m : V) {r : ℝ} (hr : 0 ≤ r) (σ : Sphere) :
    centerRadius (velocityPair m r σ) = (m, r) := by
  have hσ : ‖(σ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  dsimp [centerRadius, velocityPair]
  refine Prod.ext ?_ ?_
  · dsimp
    module
  · change ‖m + (r / 2) • (σ : V) - (m - (r / 2) • (σ : V))‖ = r
    rw [show m + (r / 2) • (σ : V) - (m - (r / 2) • (σ : V)) = r • (σ : V) by module,
      norm_smul, Real.norm_of_nonneg hr, hσ, mul_one]

private theorem polar_vector_preserving :
    MeasurePreserving (fun x : Ioi (0 : ℝ) × Sphere => x.1.val • (x.2 : V))
      ((Measure.volumeIoiPow 2).prod (volume : Measure V).toSphere) volume := by
  have h := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have hrev := h.symm (homeomorphUnitSphereProd V).toMeasurableEquiv
  have hcoe : MeasurePreserving (Subtype.val : ({0}ᶜ : Set V) → V)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [map_comap_subtypeVal (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hd : Module.finrank ℝ V - 1 = 2 := by simp [V]
  rw [hd] at hrev
  exact (hcoe.comp hrev).comp Measure.measurePreserving_swap

private theorem center_relative_preserving :
    MeasurePreserving (fun z : V × V =>
      (z.1 + (1 / 2 : ℝ) • z.2, z.1 - (1 / 2 : ℝ) • z.2)) volume volume := by
  have hshift : MeasurePreserving (fun z : V × V => (z.1, z.2 - (1 / 2 : ℝ) • z.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun x y : V => y - (1 / 2 : ℝ) • x)
      (MeasurePreserving.id volume) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun x => (measurePreserving_sub_right volume ((1 / 2 : ℝ) • x)).map_eq)
  have h := (measurePreserving_add_prod (volume : Measure V) volume).comp
    (hshift.comp Measure.measurePreserving_swap)
  convert h using 1
  funext z
  exact Prod.ext (by dsimp; module) rfl

/-- Center-of-mass and polar changes of variables for three-dimensional velocities.
The radial measure is Lebesgue measure on the positive ray weighted by `r²`. -/
theorem polar_pair_preserving :
    MeasurePreserving (fun z : (V × Ioi (0 : ℝ)) × Sphere =>
      velocityPair z.1.1 z.1.2 z.2)
      ((volume.prod (Measure.volumeIoiPow 2)).prod (volume : Measure V).toSphere) volume := by
  have h := center_relative_preserving.comp
    (((MeasurePreserving.id (volume : Measure V)).prod polar_vector_preserving).comp
      (measurePreserving_prodAssoc _ _ _))
  convert h using 1
  funext z
  change velocityPair z.1.1 z.1.2 z.2 =
    (z.1.1 + (1 / 2 : ℝ) • (z.1.2.val • (z.2 : V)), z.1.1 - (1 / 2 : ℝ) • (z.1.2.val • (z.2 : V)))
  rw [smul_smul, show (1 / 2 : ℝ) * z.1.2.val = z.1.2.val / 2 by ring]
  rfl

private lemma sphere_area : (volume : Measure V).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp [V, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private lemma integral_toSphere (g : Sphere → ℝ) :
    (∫ σ, g σ ∂(volume : Measure V).toSphere) = 4 * Real.pi * ∫ σ, g σ ∂surf := by
  rw [surf, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← Measure.real, sphere_area, mul_inv_cancel_left₀ (by positivity : 4 * Real.pi ≠ 0)]

private lemma integral_radial (g : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * g r)]
  exact integral_congr_ae (ae_of_all _ fun r => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul])

private lemma integral_polar_eq {G : V × V → ℝ} (hG : Integrable G) :
    (∫ z, G z) = ∫ y : V × Ioi (0 : ℝ),
      (∫ σ, G (velocityPair y.1 y.2 σ) ∂(volume : Measure V).toSphere)
        ∂volume.prod (Measure.volumeIoiPow 2) := by
  have hp := polar_pair_preserving
  have hg := hG.aestronglyMeasurable
  rw [← hp.map_eq] at hg
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hg]
  exact integral_prod _ (hp.integrable_comp_of_integrable hG)

/-- Polar integration with respect to the normalized spherical measure. -/
theorem integral_polar_pair {G : V × V → ℝ} (hG : Integrable G) :
    (∫ z, G z) = ∫ m : V, ∫ r in Ioi (0 : ℝ),
      4 * Real.pi * r ^ 2 * ∫ σ, G (velocityPair m r σ) ∂surf := by
  have hi := polar_pair_preserving.integrable_comp_of_integrable hG
  refine (integral_polar_eq hG).trans ((integral_prod _ hi.integral_prod_left).trans ?_)
  apply integral_congr_ae
  filter_upwards with m
  change (∫ r : Ioi (0 : ℝ), (∫ σ, G (velocityPair m r σ) ∂(volume : Measure V).toSphere)
      ∂Measure.volumeIoiPow 2) = _
  rw [integral_radial (fun r => ∫ σ, G (velocityPair m r σ) ∂(volume : Measure V).toSphere)]
  apply integral_congr_ae
  filter_upwards with r
  rw [integral_toSphere]
  ring

/-- The pushforward description of the fiber measure gives exactly the density
`4π r² M(m,r)` on the positive radii. -/
theorem integral_fiberMeasure {f : Density} (hf : Normalized f) {φ : V × ℝ → ℝ}
    (hφ : Integrable φ (fiberMeasure f)) :
    (∫ x, φ x ∂fiberMeasure f) =
      ∫ m : V, ∫ r in Ioi (0 : ℝ), φ (m, r) * (4 * Real.pi * r ^ 2 * fiberMass f m r) := by
  obtain ⟨hi, he⟩ := fiber_change_of_variables hf hφ.aestronglyMeasurable
  rw [he, integral_polar_pair (hi.mp hφ)]
  apply integral_congr_ae
  filter_upwards with m
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h : 0 < r := hr
  simp_rw [centerRadius_velocityPair m h.le, integral_const_mul]
  unfold fiberMass
  ring

end Polar

section AngularAverage

open Set

private theorem surf_probability : IsProbabilityMeasure surf := by
  have : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  unfold surf
  infer_instance

attribute [local instance] surf_probability

/-- A positive continuous density has nonzero angular mass on every fiber. -/
theorem fiberMass_pos {f : Density} (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (m : V) (r : ℝ) : 0 < fiberMass f m r := by
  let g := fun σ => f (velocityPair m r σ).1 * f (velocityPair m r σ).2
  have hP : Continuous (velocityPair m r) := by unfold velocityPair; fun_prop
  have hg : Continuous g := (hf.comp hP.fst).mul (hf.comp hP.snd)
  have hi : Integrable g surf := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpos : ∀ σ, 0 < g σ := fun σ => mul_pos (hp _) (hp _)
  have hs : Function.support g = univ := by
    ext σ
    simp [Function.mem_support, (hpos σ).ne']
  change 0 < ∫ σ, g σ ∂surf
  rw [integral_pos_iff_support_of_nonneg (fun σ => (hpos σ).le) hi, hs, measure_univ]
  exact one_pos

theorem measurable_fiberAverage {f : Density} {A : V × V → ℝ}
    (hf : Measurable f) (hA : Measurable A) : Measurable (fiberAverage f A) := by
  let P := fun z : (V × ℝ) × Sphere => velocityPair z.1.1 z.1.2 z.2
  have hP : Measurable P := by unfold P velocityPair; fun_prop
  have hF := (hf.comp hP.fst).mul (hf.comp hP.snd)
  exact (((hA.comp hP).mul hF).stronglyMeasurable.integral_prod_right' (ν := surf)).measurable.div
    (hF.stronglyMeasurable.integral_prod_right' (ν := surf)).measurable

theorem fiberAverage_nonneg {f : Density} {A : V × V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hA : ∀ z, 0 ≤ A z) (x : V × ℝ) : 0 ≤ fiberAverage f A x :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (hA _) (mul_nonneg (hf _) (hf _)))
    (integral_nonneg fun _ => mul_nonneg (hf _) (hf _))

/-- Averaging on the sphere and then over the center and radius recovers the
pair integral. Integrability of the average follows from that of the observable
times the product density. -/
theorem integral_fiberAverage {f : Density} {A : V × V → ℝ} (hn : Normalized f)
    (hf : Continuous f) (hp : ∀ v, 0 < f v) (hA : Measurable A)
    (hi : Integrable (fun z : V × V => A z * (f z.1 * f z.2))) :
    Integrable (fiberAverage f A) (fiberMeasure f) ∧
    (∫ x, fiberAverage f A x ∂fiberMeasure f) = ∫ z : V × V, A z * (f z.1 * f z.2) := by
  let F := fun z : V × V => f z.1 * f z.2
  let G := fun z => A z * F z
  let u := fiberAverage f A
  let L := fun z => u (centerRadius z) * F z
  have hu : Measurable u := measurable_fiberAverage hf.measurable hA
  have hL : Measurable L := (hu.comp measurable_centerRadius).mul
    ((hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd))
  have hmean (m : V) (r : Ioi (0 : ℝ)) :
      (∫ σ, L (velocityPair m r σ) ∂(volume : Measure V).toSphere) =
      ∫ σ, G (velocityPair m r σ) ∂(volume : Measure V).toSphere := by
    rw [integral_toSphere, integral_toSphere]
    unfold L
    simp_rw [centerRadius_velocityPair m (le_of_lt r.property), integral_const_mul]
    exact congrArg (4 * Real.pi * ·) (div_mul_cancel₀ _ (fiberMass_pos hf hp m r).ne')
  have hLi : Integrable L := by
    refine (polar_pair_preserving.integrable_comp hL.aestronglyMeasurable).mp ?_
    refine (integrable_prod_iff
      (hL.comp polar_pair_preserving.measurable).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · have hfi := integrable_of_integral_eq_one hn.mass
      have hFi : Integrable F := hfi.mul_prod hfi
      filter_upwards [(polar_pair_preserving.integrable_comp_of_integrable hFi).prod_right_ae]
        with y hy
      change Integrable (fun σ => u (centerRadius (velocityPair y.1 y.2 σ)) *
        F (velocityPair y.1 y.2 σ)) _
      simp_rw [centerRadius_velocityPair y.1 (le_of_lt y.2.property)]
      exact hy.const_mul _
    · have hGi : Integrable G := hi
      refine (polar_pair_preserving.integrable_comp_of_integrable hGi).integral_prod_left.norm.congr ?_
      filter_upwards with y
      change ‖∫ σ, G (velocityPair y.1 y.2 σ) ∂(volume : Measure V).toSphere‖ =
        ∫ σ, ‖L (velocityPair y.1 y.2 σ)‖ ∂(volume : Measure V).toSphere
      rw [← hmean]
      have hF : ∀ z, 0 ≤ F z := fun _ => (mul_pos (hp _) (hp _)).le
      unfold L
      simp_rw [centerRadius_velocityPair y.1 (le_of_lt y.2.property), norm_mul,
        Real.norm_of_nonneg (hF _), integral_const_mul, norm_mul]
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => hF _))]
  obtain ⟨hiff, heq⟩ := fiber_change_of_variables hn hu.aestronglyMeasurable
  refine ⟨hiff.mpr hLi, heq.trans ?_⟩
  rw [integral_polar_eq hLi, integral_polar_eq hi]
  exact integral_congr_ae (ae_of_all _ fun y => hmean y.1 y.2)

end AngularAverage

section Score

open WithLp

private lemma measurable_cross :
    Measurable (fun z : V × V => toLp 2 (crossProduct (ofLp z.1) (ofLp z.2))) := by
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (f := fun z : V × V => crossProduct (ofLp z.1) (ofLp z.2))
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

theorem measurable_pairScoreSq (f : Density) : Measurable (pairScoreSq f) := by
  have hU : Measurable (gradient (fun v => Real.log (f v))) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (fun v => Real.log (f v)))
  have h := (measurable_fst.sub measurable_snd).prodMk
    ((hU.comp measurable_fst).sub (hU.comp measurable_snd))
  exact (measurable_cross.comp h).norm.pow_const (2 : ℕ)

theorem measurable_angularInfo {f : Density} (hf : Measurable f) :
    Measurable (angularInfo f) :=
  measurable_fiberAverage hf (measurable_const.mul (measurable_pairScoreSq f))

theorem angularInfo_nonneg {f : Density} (hf : ∀ v, 0 ≤ f v) (x : V × ℝ) :
    0 ≤ angularInfo f x :=
  fiberAverage_nonneg hf (fun _ => mul_nonneg (by norm_num) (sq_nonneg _)) x

/-- The mean normalized angular information is one quarter of the score
integral, or one half of the Maxwell-molecule Landau dissipation. -/
theorem integral_angularInfo {f : Density} (hn : Normalized f)
    (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (fun z : V × V => pairScoreSq f z * (f z.1 * f z.2))) :
    Integrable (angularInfo f) (fiberMeasure f) ∧
    (∫ x, angularInfo f x ∂fiberMeasure f) =
      1 / 4 * ∫ z : V × V, pairScoreSq f z * (f z.1 * f z.2) := by
  have hm : Measurable (fun z => 1 / 4 * pairScoreSq f z) :=
    measurable_const.mul (measurable_pairScoreSq f)
  have h : Integrable (fun z : V × V => 1 / 4 * pairScoreSq f z * (f z.1 * f z.2)) := by
    simp_rw [mul_assoc]
    exact hi.const_mul _
  obtain ⟨havg, heq⟩ := integral_fiberAverage hn hf hp hm h
  refine ⟨havg, heq.trans ?_⟩
  simp_rw [mul_assoc, integral_const_mul]

end Score

section Dissipation

/-- Static data at one time, with the lower bound on the mean spherical
information supplied by the coercivity estimate. -/
structure FiberControl (f : Density) (u : V × ℝ → ℝ) (H₀ q : ℝ) : Prop where
  normalized : Normalized f
  finiteInfo : Integrable (fun v : V =>
    ‖(2 : ℝ) • gradient (fun w => Real.sqrt (f w)) v + Real.sqrt (f v) • v‖ ^ 2)
  finiteMoment : Integrable (fun v => ‖v‖ ^ q * f v)
  nonneg : ∀ᵐ x ∂fiberMeasure f, 0 ≤ u x
  coercive : Real.exp (-H₀) / Real.sqrt 3 * smoothInfo f ≤ ∫ x, u x ∂fiberMeasure f

/-- Transfer a coercivity bound on the Landau pair integral to the spherical fibers. -/
theorem FiberControl.of_pair_coercivity {f : Density} {H₀ q : ℝ} (hn : Normalized f)
    (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (hI : Integrable (fun v : V =>
      ‖(2 : ℝ) • gradient (fun w => Real.sqrt (f w)) v + Real.sqrt (f v) • v‖ ^ 2))
    (hm : Integrable (fun v => ‖v‖ ^ q * f v))
    (hi : Integrable (fun z : V × V => pairScoreSq f z * (f z.1 * f z.2)))
    (hcoercive : 2 * (Real.exp (-H₀) / Real.sqrt 3) * smoothInfo f ≤
      1 / 2 * ∫ z : V × V, pairScoreSq f z * (f z.1 * f z.2)) :
    FiberControl f (angularInfo f) H₀ q := by
  refine ⟨hn, hI, hm, ae_of_all _ (angularInfo_nonneg (fun v => (hp v).le)), ?_⟩
  rw [(integral_angularInfo hn hf hp hi).2]
  linarith

private lemma smoothInfo_nonneg (f : Density) : 0 ≤ smoothInfo f :=
  integral_nonneg fun _ => sq_nonneg _

theorem FiberControl.rate_nonneg {f : Density} {u : V × ℝ → ℝ} {γ θ H₀ : ℝ}
    (hc : FiberControl f u H₀ ((2 - γ) / θ)) : 0 ≤ fisherRate γ θ f :=
  div_nonneg (Real.rpow_nonneg (smoothInfo_nonneg f) _)
    (Real.rpow_nonneg (moment_pos hc.normalized hc.finiteMoment).le _)

/-- Static dissipation for a normalized three-dimensional density with the
positive raw moment in the denominator and the uniform entropy factor. -/
theorem static_holder {f : Density} {u : V × ℝ → ℝ} {γ θ H₀ : ℝ}
    (hγ : γ ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hH : 0 ≤ H₀)
    (hc : FiberControl f u H₀ ((2 - γ) / θ))
    (hd : Integrable (weightedPower γ θ u) (fiberMeasure f)) :
    holderConstant H₀ γ * fisherRate γ θ f ≤
      ∫ x, weightedPower γ θ u x ∂fiberMeasure f := by
  obtain ⟨hi, hle⟩ := fiber_radius_moment (one_le_moment_order hγ hθ hθ₁)
    hc.normalized hc.finiteMoment
  exact holder_lower_bound hθ hθ₁ hH (smoothInfo_nonneg f) (radius_pos_ae f) hc.nonneg
    hd hi hc.coercive hle

private lemma integrate_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {C : ℝ} {g D : α → ℝ} (hC : 0 < C) (hg : AEStronglyMeasurable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hd : Integrable D μ) (hle : ∀ᵐ x ∂μ, C * g x ≤ D x) :
    Integrable g μ ∧ C * (∫ x, g x ∂μ) ≤ ∫ x, D x ∂μ := by
  have hi : Integrable (fun x => C * g x) μ := hd.mono_nonneg
    (aestronglyMeasurable_const.mul hg) (hg0.mono fun _ h => mul_nonneg hC.le h) hle
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') g).mp hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi hd hle

/-- The linear and quadratic terms in the Landau dissipation control every
intermediate power, including the quadratic endpoint. -/
theorem landau_power_le {γ θ u : ℝ} (hmargin : 0 < 40 - 2 * γ ^ 2)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hu : 0 ≤ u) :
    min (40 - 2 * γ ^ 2) (1 / 2) * u ^ (1 + θ) ≤
      (40 - 2 * γ ^ 2) * u + 1 / 2 * u ^ 2 := by
  have hmin : 0 ≤ min (40 - 2 * γ ^ 2) (1 / 2) := le_min hmargin.le (by norm_num)
  have hpow : u ^ (1 + θ) ≤ u + u ^ 2 := by
    calc
      u ^ (1 + θ) = u ^ (1 - θ) * (u ^ 2) ^ θ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hu,
          ← Real.rpow_add_of_nonneg hu (sub_nonneg.mpr hθ₁) (by positivity)]
        congr 1
        ring
      _ ≤ (1 - θ) * u + θ * u ^ 2 :=
        Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ₁) hθ.le hu (sq_nonneg _)
          (by ring)
      _ ≤ u + u ^ 2 := add_le_add (mul_le_of_le_one_left hu (by linarith))
        (mul_le_of_le_one_left (sq_nonneg _) hθ₁)
  refine (mul_le_mul_of_nonneg_left hpow hmin).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hu)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- The lifted Landau dissipation integrand after removing the regularization. -/
def landauWeight (γ : ℝ) (u : V × ℝ → ℝ) (x : V × ℝ) : ℝ :=
  x.2 ^ (γ - 2) * ((40 - 2 * γ ^ 2) * u x + 1 / 2 * u x ^ 2)

theorem landauKappa_pos {γ : ℝ} (H₀ : ℝ) (hmargin : 0 < 40 - 2 * γ ^ 2) :
    0 < landauKappa H₀ γ :=
  mul_pos (lt_min hmargin (by norm_num)) (holderConstant_pos _ _)

theorem landauKappa_physical {γ : ℝ} (H₀ : ℝ) (hγ₀ : -3 ≤ γ) (hγ₁ : γ ≤ 1) :
    landauKappa H₀ γ = 1 / 2 * holderConstant H₀ γ := by
  have h : 1 / 2 ≤ 40 - 2 * γ ^ 2 := by nlinarith
  rw [landauKappa, min_eq_right h]

private lemma measurable_of_landauWeight {f : Density} {u : V × ℝ → ℝ} {γ : ℝ}
    (hmargin : 0 < 40 - 2 * γ ^ 2) (hu : ∀ᵐ x ∂fiberMeasure f, 0 ≤ u x)
    (hd : Integrable (landauWeight γ u) (fiberMeasure f)) :
    AEMeasurable u (fiberMeasure f) := by
  let A := 40 - 2 * γ ^ 2
  have h := hd.aemeasurable.div (measurable_snd.pow_const (γ - 2)).aemeasurable
  have hm : AEMeasurable (fun x =>
      Real.sqrt (A ^ 2 + 2 * (landauWeight γ u x / x.2 ^ (γ - 2))) - A) (fiberMeasure f) :=
    ((aemeasurable_const.add (aemeasurable_const.mul h)).sqrt).sub aemeasurable_const
  refine hm.congr ?_
  filter_upwards [radius_pos_ae f, hu] with x hx hy
  change Real.sqrt (A ^ 2 + 2 * (x.2 ^ (γ - 2) * (A * u x + 1 / 2 * u x ^ 2) /
    x.2 ^ (γ - 2))) - A = u x
  rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx _).ne',
    show A ^ 2 + 2 * (A * u x + 1 / 2 * u x ^ 2) = (A + u x) ^ 2 by ring,
    Real.sqrt_sq (add_nonneg hmargin.le hy), add_sub_cancel_left]

/-- The Landau bound needs only the integrability of the original dissipation.
The intermediate weighted power is integrable by domination. -/
theorem static_landau {f : Density} {u : V × ℝ → ℝ} {γ θ H₀ : ℝ}
    (hγ : γ ≤ 1) (hmargin : 0 < 40 - 2 * γ ^ 2)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hH : 0 ≤ H₀)
    (hc : FiberControl f u H₀ ((2 - γ) / θ))
    (hd : Integrable (landauWeight γ u) (fiberMeasure f)) :
    landauKappa H₀ γ * fisherRate γ θ f ≤ ∫ x, landauWeight γ u x ∂fiberMeasure f := by
  have hmin : 0 < min (40 - 2 * γ ^ 2) (1 / 2) := lt_min hmargin (by norm_num)
  have hu := measurable_of_landauWeight hmargin hc.nonneg hd
  have hm : AEStronglyMeasurable (weightedPower γ θ u) (fiberMeasure f) :=
    ((measurable_snd.aemeasurable.pow_const (γ - 2)).mul
      (hu.pow_const (1 + θ))).aestronglyMeasurable
  have h0 : ∀ᵐ x ∂fiberMeasure f, 0 ≤ weightedPower γ θ u x :=
    ((radius_pos_ae f).and hc.nonneg).mono fun _ h =>
      mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2 _)
  have hle : ∀ᵐ x ∂fiberMeasure f,
      min (40 - 2 * γ ^ 2) (1 / 2) * weightedPower γ θ u x ≤ landauWeight γ u x := by
    filter_upwards [radius_pos_ae f, hc.nonneg] with x hx hx'
    rw [weightedPower, landauWeight, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (landau_power_le hmargin hθ hθ₁ hx')
      (Real.rpow_nonneg hx.le _)
  obtain ⟨hi, hbound⟩ := integrate_dominated hmin hm h0 hd hle
  rw [landauKappa, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (static_holder hγ hθ hθ₁ hH hc hi) hmin.le).trans hbound

end Dissipation

section Time

open Set

private theorem measurable_root_gradient {T : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {f : T → Density}
    (hf : Continuous (Function.uncurry f)) :
    Measurable (fun z : T × V => gradient (fun v => Real.sqrt (f z.1 v)) z.2) := by
  have hs : Continuous (Function.uncurry (fun (t : T) (v : V) => Real.sqrt (f t v))) :=
    Real.continuous_sqrt.comp hf
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp
    (measurable_fderiv_with_param ℝ hs)

private theorem measurable_smoothInfo {T : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {f : T → Density}
    (hf : Continuous (Function.uncurry f)) :
    Measurable (fun t => smoothInfo (f t)) := by
  have hg := measurable_root_gradient hf
  have hs : Measurable (fun z : T × V => Real.sqrt (f z.1 z.2)) :=
    (Real.continuous_sqrt.comp hf).measurable
  have hi : Measurable (fun z : T × V =>
      ‖(2 : ℝ) • gradient (fun v => Real.sqrt (f z.1 v)) z.2 +
        Real.sqrt (f z.1 z.2) • z.2‖ ^ 2) :=
    (((measurable_const (a := (2 : ℝ))).smul hg).add
      (hs.smul measurable_snd)).norm.pow_const (2 : ℕ)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Joint continuity on a time strip suffices for measurability of the rate.
The velocity derivative is measurable with time as a parameter. -/
theorem fisherRate_measurableOn {f : Flow} {a b : ℝ} (γ θ : ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    AEStronglyMeasurable (fun t => fisherRate γ θ (f t)) (volume.restrict (Icc a b)) := by
  have hc : Continuous (fun z : Icc a b × V => f z.1 z.2) :=
    hf.comp_continuous (f := fun z : Icc a b × V => (z.1.val, z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hm : Measurable (fun z : Icc a b × V => ‖z.2‖ ^ ((2 - γ) / θ) * f z.1 z.2) :=
    (measurable_snd.norm.pow_const ((2 - γ) / θ)).mul hc.measurable
  have hI : Measurable (fun t : Icc a b => smoothInfo (f t)) :=
    measurable_smoothInfo (f := fun t : Icc a b => f t) hc
  have hM : Measurable (fun t : Icc a b => moment ((2 - γ) / θ) (f t)) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  exact (hI.pow_const (1 + θ)).div (hM.pow_const θ)

theorem boltzmannFactor_pos {c₁ s γ Λ : ℝ} (hc : 0 < c₁) (hs : s < 1)
    (hΛ : γ ^ 2 / 4 < Λ) : 0 < boltzmannFactor c₁ s γ Λ := by
  have hΛ₀ : 0 < Λ := lt_of_le_of_lt (by positivity) hΛ
  have hgap : 0 < 4 * Λ - γ ^ 2 := by linarith
  have hs' := sub_pos.mpr hs
  unfold boltzmannFactor
  positivity

theorem boltzmannKappa_pos {c₁ s γ Λ : ℝ} (H₀ : ℝ) (hc : 0 < c₁) (hs : s < 1)
    (hΛ : γ ^ 2 / 4 < Λ) : 0 < boltzmannKappa H₀ c₁ s γ Λ :=
  mul_pos (boltzmannFactor_pos hc hs hΛ) (holderConstant_pos H₀ γ)

/-- Substitution into the integrated Boltzmann lifting inequality on a compact
time strip. The quotient is integrable as a consequence of the lift. -/
theorem integrated_boltzmann {f : Flow} {u : ℝ → V × ℝ → ℝ}
    {a b c₁ s γ θ Λ H₀ : ℝ} (hc₁ : 0 < c₁) (hs : s < 1) (hΛ : γ ^ 2 / 4 < Λ)
    (hγ : γ ≤ 1) (hθ : 0 < θ) (hθs : θ ≤ s) (hH : 0 ≤ H₀)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hc : ∀ t ∈ Icc a b, FiberControl (f t) (u t) H₀ ((2 - γ) / θ))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      Integrable (weightedPower γ θ (u t)) (fiberMeasure (f t)))
    (hdTime : IntegrableOn (fun t =>
      ∫ x, weightedPower γ θ (u t) x ∂fiberMeasure (f t)) (Icc a b))
    (hLift : smoothInfo (f b) + boltzmannFactor c₁ s γ Λ *
      (∫ t in Icc a b, ∫ x, weightedPower γ θ (u t) x ∂fiberMeasure (f t)) ≤
      smoothInfo (f a)) :
    IntegrableOn (fun t => fisherRate γ θ (f t)) (Icc a b) ∧
    smoothInfo (f b) + boltzmannKappa H₀ c₁ s γ Λ *
      (∫ t in Icc a b, fisherRate γ θ (f t)) ≤ smoothInfo (f a) := by
  have hctrl := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono hc
  obtain ⟨hi, hle⟩ := integrate_dominated (holderConstant_pos H₀ γ)
    (fisherRate_measurableOn γ θ hf) (hctrl.mono fun _ h => h.rate_nonneg)
    hdTime ((hctrl.and hd).mono fun _ h =>
      static_holder hγ hθ (hθs.trans hs.le) hH h.1 h.2)
  refine ⟨hi, le_trans ?_ hLift⟩
  rw [boltzmannKappa, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle (boltzmannFactor_pos hc₁ hs hΛ).le) _

/-- Substitution into the integrated Landau lift with its linear and quadratic
terms. This includes the Coulomb exponent and the quadratic endpoint. -/
theorem integrated_landau {f : Flow} {u : ℝ → V × ℝ → ℝ}
    {a b γ θ H₀ : ℝ} (hγ : γ ≤ 1) (hmargin : 0 < 40 - 2 * γ ^ 2)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hH : 0 ≤ H₀)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hc : ∀ t ∈ Icc a b, FiberControl (f t) (u t) H₀ ((2 - γ) / θ))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      Integrable (landauWeight γ (u t)) (fiberMeasure (f t)))
    (hdTime : IntegrableOn (fun t =>
      ∫ x, landauWeight γ (u t) x ∂fiberMeasure (f t)) (Icc a b))
    (hLift : smoothInfo (f b) +
      (∫ t in Icc a b, ∫ x, landauWeight γ (u t) x ∂fiberMeasure (f t)) ≤ smoothInfo (f a)) :
    IntegrableOn (fun t => fisherRate γ θ (f t)) (Icc a b) ∧
    smoothInfo (f b) + landauKappa H₀ γ * (∫ t in Icc a b, fisherRate γ θ (f t)) ≤
      smoothInfo (f a) := by
  have hctrl := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono hc
  obtain ⟨hi, hle⟩ := integrate_dominated (landauKappa_pos H₀ hmargin)
    (fisherRate_measurableOn γ θ hf) (hctrl.mono fun _ h => h.rate_nonneg)
    hdTime ((hctrl.and hd).mono fun _ h =>
      static_landau hγ hmargin hθ hθ₁ hH h.1 h.2)
  exact ⟨hi, (add_le_add_right hle _).trans hLift⟩

end Time

end Fisher.Holder
