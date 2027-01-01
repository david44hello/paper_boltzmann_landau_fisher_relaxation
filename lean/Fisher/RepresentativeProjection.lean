-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

open scoped Pointwise

/-! A projection of uniform surface measure onto a diameter gives no mass to
Lebesgue-null sets. We first slice Euclidean volume on lines parallel to the
diameter, then use the defining cone formula for surface measure. -/

private lemma line_inverse {r a t m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hsq : m ^ 2 = r ^ 2 + (a + t) ^ 2) :
    (a + t) / m ∈ Ioo (-1 : ℝ) 1 ∧
    r * ((a + t) / m) / Real.sqrt (1 - ((a + t) / m) ^ 2) - a = t := by
  have hp : 0 < m := by nlinarith [sq_pos_of_pos hr, sq_nonneg (a + t)]
  have hid : 1 - ((a + t) / m) ^ 2 = (r / m) ^ 2 := by
    rw [div_pow, div_pow]
    field_simp
    linarith
  have hpos : 0 < 1 - ((a + t) / m) ^ 2 := hid.symm ▸ sq_pos_of_pos (div_pos hr hp)
  constructor
  · constructor <;> nlinarith [sq_nonneg ((a + t) / m - 1), sq_nonneg ((a + t) / m + 1)]
  · rw [hid, Real.sqrt_sq (div_pos hr hp).le]
    field_simp
    ring

private lemma line_null (e z : V) (he : ‖e‖ = 1)
    (hz : z ∉ Submodule.span ℝ ({e} : Set V)) {N : Set ℝ}
    (hN : volume (N ∩ Ioo (-1 : ℝ) 1) = 0) :
    ∀ᵐ t : ℝ, ⟪e, normal (z + t • e)⟫ ∉ N := by
  let a : ℝ := ⟪e, z⟫
  let r := ‖z - a • e‖
  have hr : 0 < r := by
    apply norm_pos_iff.mpr
    intro h
    exact hz (Submodule.mem_span_singleton.mpr ⟨a, (sub_eq_zero.mp h).symm⟩)
  let g : ℝ → ℝ := fun c => r * c / Real.sqrt (1 - c ^ 2) - a
  have hg : DifferentiableOn ℝ g (N ∩ Ioo (-1 : ℝ) 1) := by
    intro x hx
    have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    have hn := (Real.sqrt_pos.mpr hp).ne'
    apply DifferentiableAt.differentiableWithinAt
    unfold g
    fun_prop (disch := positivity)
  have hzero := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg hN
  rw [ae_iff]
  apply measure_mono_null _ hzero
  intro t ht
  have hsq : ‖z + t • e‖ ^ 2 = r ^ 2 + (a + t) ^ 2 := by
    simp only [r, a, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, he, real_inner_smul_right, real_inner_comm z e]
    ring
  have hi : ⟪e, normal (z + t • e)⟫ = (a + t) / ‖z + t • e‖ := by
    simp only [normal, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one, a, div_eq_inv_mul]
  have hc : ⟪e, normal (z + t • e)⟫ ∈ N := not_not.mp ht
  rw [hi] at hc
  have hinv := line_inverse hr (norm_nonneg _) hsq
  exact ⟨_, ⟨hc, hinv.1⟩, hinv.2⟩

private lemma normal_projection_null (e : V) (he : ‖e‖ = 1)
    {N : Set ℝ} (hm : MeasurableSet N) (hN : volume (N ∩ Ioo (-1 : ℝ) 1) = 0) :
    ∀ᵐ z : V, ⟪e, normal z⟫ ∉ N := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hspan : Submodule.span ℝ ({e} : Set V) ≠ ⊤ := by
    intro h
    have he' := finrank_span_singleton (K := ℝ) he0
    rw [h, finrank_top] at he'
    norm_num [V] at he'
  have hne : ∀ᵐ z : V, z ∉ Submodule.span ℝ ({e} : Set V) := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume _ hspan
  have hline : ∀ᵐ z : V, ∀ᵐ t : ℝ, ⟪e, normal (z + t • e)⟫ ∉ N :=
    hne.mono fun z hz => line_null e z he hz hN
  have hmeas : Measurable (fun p : V × ℝ => ⟪e, normal (p.1 + p.2 • e)⟫) := by
    unfold normal
    fun_prop
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm
    (p := fun z t => ⟪e, normal (z + t • e)⟫ ∉ N) (hmeas hm.compl)).mp hline).exists
  have h := (measurePreserving_add_right (volume : Measure V) (-(t • e))).quasiMeasurePreserving.ae ht
  simpa only [neg_add_cancel_right, add_assoc, neg_add_cancel, add_zero] using h

/-- In particular both poles and every exceptional null set of cosines are negligible. -/
theorem projection_quasiMeasurePreserving (e : V) (he : ‖e‖ = 1) :
    QuasiMeasurePreserving (fun σ : Sphere => ⟪e, (σ : V)⟫) surf
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hp : Measurable (fun σ : Sphere => ⟪e, (σ : V)⟫) := by fun_prop
  refine ⟨hp.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hm hN => ?_⟩
  rw [Measure.restrict_apply hm] at hN
  have hz := normal_projection_null e he hm hN
  rw [ae_iff] at hz
  rw [Measure.map_apply hp hm, surf, smul_apply, Measure.toSphere_apply' _ (hp hm)]
  suffices h : volume (Ioo (0 : ℝ) 1 •
      (Subtype.val '' ((fun σ : Sphere => ⟪e, (σ : V)⟫) ⁻¹' N))) = 0 by
    rw [h, mul_zero, smul_zero]
  apply measure_mono_null _ hz
  rintro _ ⟨r, hr, _, ⟨σ, hσ, rfl⟩, rfl⟩
  have hn : normal (r • (σ : V)) = (σ : V) := by
    rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, sphere_unit, mul_one,
      inv_smul_smul₀ hr.1.ne']
  exact not_not.mpr (by rw [hn]; exact hσ)

/-- The corresponding result for two independent directions. -/
theorem cosine_quasiMeasurePreserving :
    QuasiMeasurePreserving cosine pairMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hm : Measurable cosine := by unfold cosine; fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hz => ?_⟩
  rw [Measure.map_apply hm hN, pairMeasure, Measure.prod_apply (hm hN)]
  have h (e : Sphere) : surf (Prod.mk e ⁻¹' (cosine ⁻¹' N)) = 0 :=
    (projection_quasiMeasurePreserving e (sphere_unit e)).preimage_null hz
  simp only [h, lintegral_zero]

end Fisher.Representative
