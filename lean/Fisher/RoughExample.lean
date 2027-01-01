-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApprox

/-!
# A rough initial density for Theorem 6.2(b)

Retain the Maxwellian on the two quadrants where the first two coordinates
have the same strict sign and double it there. Reflection exchanges these
quadrants with the discarded ones up to null sets. Thus every radial moment
is unchanged, while central symmetry preserves the zero mean.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Fisher.RoughExample

open Sobolev Sobolev.Gaussian InitApprox

/-- A density with Gaussian tails and a jump across the coordinate planes. -/
def datum (v : V) : ℝ := if 0 < v 0 * v 1 then 2 * gauss v else 0

private lemma continuous_product : Continuous (fun v : V => v 0 * v 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous

lemma measurable_datum : Measurable datum :=
  Measurable.ite (measurableSet_lt measurable_const continuous_product.measurable)
    (measurable_const.mul continuous_gauss.measurable) measurable_const

lemma datum_nonneg (v : V) : 0 ≤ datum v := by
  unfold datum
  split
  · exact mul_nonneg (by norm_num) (gauss_pos v).le
  · exact le_rfl

lemma datum_le (v : V) : datum v ≤ 2 * gauss v := by
  unfold datum
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (gauss_pos v).le

lemma datum_neg (v : V) : datum (-v) = datum v := by simp [datum, gauss]

private lemma coord_ne_ae (i : Fin 3) : ∀ᵐ v : V, v i ≠ 0 := by
  let p : V →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
  have h : LinearMap.ker p ≠ ⊤ := by
    intro he
    have hm : EuclideanSpace.single i 1 ∈ LinearMap.ker p := by rw [he]; trivial
    have : (EuclideanSpace.single i (1 : ℝ) : V) i = 0 := LinearMap.mem_ker.mp hm
    simp at this
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker p) h

private def reflect : V ≃ₗᵢ[ℝ] V :=
  (ℝ ∙ (EuclideanSpace.single 0 1 : V))ᗮ.reflection

private lemma reflect_product (v : V) : reflect v 0 * reflect v 1 = -(v 0 * v 1) := by
  simp [reflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.single, two_smul]

private lemma reflect_sum : ∀ᵐ v : V, datum v + datum (reflect v) = 2 * gauss v := by
  filter_upwards [coord_ne_ae 0, coord_ne_ae 1] with v h₀ h₁
  have he : gauss (reflect v) = gauss v := by simp [gauss]
  rw [datum, datum, reflect_product, he]
  rcases lt_or_gt_of_ne (mul_ne_zero h₀ h₁) with hn | hp
  · rw [ite_eq_right hn.not_gt, ite_eq_left (neg_pos.mpr hn), zero_add]
  · rw [ite_eq_left hp, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hp.le)), add_zero]

/-- Any weight integrable against the Maxwellian is integrable against the datum. -/
theorem weighted {w : Density} (hw : Integrable (fun v => w v * gauss v)) :
    Integrable (fun v => w v * datum v) := by
  have hm : MeasurableSet {v : V | 0 < v 0 * v 1} :=
    measurableSet_lt measurable_const continuous_product.measurable
  refine ((hw.const_mul 2).indicator hm).congr (.of_forall fun v => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq, datum]
  split <;> ring

/-- The distribution of the speed agrees with that of the Maxwellian. -/
theorem integral_radial (w : ℝ → ℝ) (hw : Integrable (fun v : V => w ‖v‖ * gauss v)) :
    (∫ v : V, w ‖v‖ * datum v) = ∫ v : V, w ‖v‖ * gauss v := by
  let F : Density := fun v => w ‖v‖ * datum v
  have hi : Integrable F := weighted hw
  have hr : Integrable (fun v => F (reflect v)) :=
    reflect.measurePreserving.integrable_comp_of_integrable hi
  have he : (∫ v, F v + F (reflect v)) = ∫ v : V, 2 * (w ‖v‖ * gauss v) := by
    apply integral_congr_ae
    filter_upwards [reflect_sum] with v hv
    simp only [F, LinearIsometryEquiv.norm_map, ← mul_add, hv, mul_left_comm]
  rw [integral_add hi hr, reflect.measurePreserving.integral_comp
    reflect.toHomeomorph.measurableEmbedding F, integral_const_mul] at he
  change (∫ v, F v) = _
  linarith

lemma datum_mean : (∫ v : V, datum v • v) = 0 := by
  have h := integral_neg_eq_self (fun v : V => datum v • v) volume
  simp only [datum_neg, smul_neg, integral_neg] at h
  have ht : (2 : ℝ) • (∫ v : V, datum v • v) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem datum_normalized : Normalized datum := by
  have hi := finiteData_of_quadratic measurable_datum.aestronglyMeasurable
    (weighted quadratic_weight.integrable)
  unfold FiniteData at hi
  refine ⟨.of_forall datum_nonneg, ?_, hi.snd.fst, datum_mean, ?_⟩
  · simpa using (integral_radial (fun _ => 1) (by simpa using gauss_int)).trans
      (by simpa using gauss_mass)
  · exact (integral_radial (fun r => r ^ 2)
      (energy_int_of_normalized gauss_normalized)).trans gauss_normalized.energy

theorem datum_moments (q : ℝ) : Integrable (fun v => bracket v ^ q * datum v) :=
  weighted (polynomial_weight q).integrable

theorem datum_weightMoment (q : ℝ) : weightMoment q datum = weightMoment q gauss :=
  integral_radial (fun r => Real.sqrt (1 + r ^ 2) ^ q) (polynomial_weight q).integrable

theorem datum_log_integrable : Integrable (fun v => datum v * Real.log (1 + datum v)) := by
  obtain ⟨C, hC⟩ := (polynomial_weight 0).bounded
  simp only [Real.rpow_zero, one_mul] at hC
  refine (int_of_normalized datum_normalized).mul_bdd
    (measurable_const.add measurable_datum).log.aestronglyMeasurable (c := 2 * C) ?_
  filter_upwards with v
  have hv := datum_nonneg v
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + datum v))]
  have hg := (le_abs_self (gauss v)).trans (hC v)
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + datum v), datum_le v]

lemma datum_entropy_density (v : V) :
    datum v * Real.log (datum v / gauss v) = datum v * Real.log 2 := by
  unfold datum
  split
  · rw [mul_div_cancel_right₀ _ (gauss_pos v).ne']
  · simp

theorem datum_entropy_integrable :
    Integrable (fun v => datum v * Real.log (datum v / gauss v)) := by
  simp_rw [datum_entropy_density]
  exact (int_of_normalized datum_normalized).mul_const _

theorem datum_entropy : entropy datum = Real.log 2 := by
  unfold entropy
  simp_rw [datum_entropy_density]
  rw [integral_mul_const, datum_normalized.mass, one_mul]

theorem datum_zero_set : 0 < volume {v : V | datum v = 0} := by
  have ho : IsOpen {v : V | v 0 * v 1 < 0} := isOpen_lt continuous_product continuous_const
  have hn : Set.Nonempty {v : V | v 0 * v 1 < 0} := by
    refine ⟨!₂[1, -1, 0], ?_⟩
    norm_num
  refine (ho.measure_pos volume hn).trans_le (measure_mono fun v hv => ?_)
  exact ite_eq_right (not_lt.mpr (le_of_lt hv))

theorem datum_ne_gauss : ¬ (datum =ᵐ[volume] gauss) := by
  intro h
  have hn : ∀ᵐ v : V, datum v ≠ 0 := h.mono fun v hv => hv ▸ (gauss_pos v).ne'
  rw [ae_iff] at hn
  simp only [ne_eq, not_not] at hn
  exact datum_zero_set.ne' hn

/-- A single non-Maxwellian initial density for every admissible moment order. -/
theorem exists_rough_datum :
    ∃ g : Density, Normalized g ∧ Integrable (fun v => g v * Real.log (1 + g v)) ∧
      (∀ q : ℝ, Integrable (fun v => bracket v ^ q * g v)) ∧ ¬ (g =ᵐ[volume] gauss) :=
  ⟨datum, datum_normalized, datum_log_integrable, datum_moments, datum_ne_gauss⟩

/-! ## The jump precludes finite initial Fisher information

On each open quadrant a putative weak derivative must agree with the
classical one. These values determine the derivative almost everywhere.
Testing across the interface gives an incompatible sign.
-/

private lemma local_inner {G : V → V} (hg : LocallyIntegrable G volume) (w : V) :
    LocallyIntegrable (fun v => ⟪G v, w⟫) volume :=
  locallyIntegrable_iff.mpr fun _ hk => (hg.integrableOn_isCompact hk).inner_const w

private lemma weak_zero_on {u : Density} {G : V → V} {U : Set V}
    (hg : WeakGrad u G) (ho : IsOpen U) (hu : ∀ v ∈ U, u v = 0) (w : V) :
    ∀ᵐ v, v ∈ U → ⟪G v, w⟫ = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((local_inner hg.2.1 w).locallyIntegrableOn U)
  intro φ hd hc ht
  have hz (v : V) : u v * fderiv ℝ φ v w = 0 := by
    by_cases hv : v ∈ tsupport φ
    · rw [hu v (ht hv), zero_mul]
    · rw [fderiv_of_notMem_tsupport ℝ hv]
      simp
  simp only [smul_eq_mul, mul_comm (φ _) _, hg.2.2 w φ hd hc, hz, integral_zero, neg_zero]

private lemma weak_scaled_root (c : ℝ) :
    WeakGrad (c • root gauss) (c • maxwellGrad) := by
  refine ⟨weak_maxwell.1.smul c, weak_maxwell.2.1.smul c, fun w φ hd hc => ?_⟩
  simp only [Pi.smul_apply, real_inner_smul_left, smul_eq_mul, mul_assoc, integral_const_mul,
    weak_maxwell.2.2 w φ hd hc, mul_neg]

private lemma root_direction {G : V → V} (hg : WeakGrad (root datum) G) (w : V) :
    ∀ᵐ v, ⟪G v, w⟫ = -(1/2) * root datum v * ⟪v, w⟫ := by
  have hp (v : V) (hv : 0 < v 0 * v 1) : root datum v = Real.sqrt 2 * root gauss v := by
    rw [root, datum, ite_eq_left hv, Real.sqrt_mul (by norm_num)]
    rfl
  have hn (v : V) (hv : v 0 * v 1 < 0) : root datum v = 0 := by
    rw [root, datum, ite_eq_right hv.not_gt, Real.sqrt_zero]
  have hp' := weak_zero_on (weak_sub hg (weak_scaled_root (Real.sqrt 2)))
    (isOpen_lt continuous_const continuous_product)
    (fun v hv => sub_eq_zero.mpr (hp v hv)) w
  have hn' := weak_zero_on hg (isOpen_lt continuous_product continuous_const) hn w
  filter_upwards [hp', hn', coord_ne_ae 0, coord_ne_ae 1] with v ha hb h₀ h₁
  rcases lt_or_gt_of_ne (mul_ne_zero h₀ h₁) with hv | hv
  · rw [hb hv, hn v hv, mul_zero, zero_mul]
  · specialize ha hv
    rw [Pi.sub_apply, inner_sub_left, sub_eq_zero] at ha
    rw [ha, hp v hv]
    simp only [Pi.smul_apply, maxwellGrad, drift, real_inner_smul_left]
    ring

private def axis : V := EuclideanSpace.single 0 1

private def probe (R : ℝ) (v : V) : ℝ := Real.smoothTransition (R - ‖v‖ ^ 2) * v 1

private lemma smooth_probe (R : ℝ) : ContDiff ℝ ∞ (probe R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

private lemma compact_probe (R : ℝ) : HasCompactSupport (probe R) := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : V) (Real.sqrt R))
    Metric.isClosed_closedBall ?_
  intro v hv
  have h : Real.sqrt R < ‖v‖ := by simpa [Metric.mem_closedBall] using hv
  rw [probe, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (Real.sqrt_le_iff.mp h.le).2), zero_mul]

private lemma probe_deriv (R : ℝ) (v : V) :
    fderiv ℝ (probe R) v axis =
      -2 * deriv Real.smoothTransition (R - ‖v‖ ^ 2) * (v 0 * v 1) := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd : HasFDerivAt (fun x : V => Real.smoothTransition (R - ‖x‖ ^ 2))
      (deriv Real.smoothTransition (R - ‖v‖ ^ 2) • (-(2 • innerSL ℝ v) : V →L[ℝ] ℝ)) v :=
    (h _).hasDerivAt.comp_hasFDerivAt v ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_sub R)
  change fderiv ℝ ((fun x : V => Real.smoothTransition (R - ‖x‖ ^ 2)) * ⇑L) v axis = _
  rw [(hd.mul L.hasFDerivAt).fderiv]
  simp [axis, L, EuclideanSpace.inner_single_right]
  ring

private lemma probe_pairing_pos {G : V → V} (hg : WeakGrad (root datum) G) :
    ∃ R : ℝ, 0 < -(∫ v, ⟪G v, axis⟫ * probe R v) := by
  let z : V := !₂[1, 1, 0]
  let R := ‖z‖ ^ 2 + 2
  let F : Density := fun v => (1 / 2) * root datum v * (v 0 * v 1) *
    Real.smoothTransition (R - ‖v‖ ^ 2)
  have he : (fun v => -(⟪G v, axis⟫ * probe R v)) =ᵐ[volume] F := by
    filter_upwards [root_direction hg axis] with v hv
    rw [hv]
    simp only [F, probe, axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    ring
  have hi : Integrable (fun v => ⟪G v, axis⟫ * probe R v) :=
    (local_inner hg.2.1 axis).integrable_smul_right_of_hasCompactSupport
      (smooth_probe R).continuous (compact_probe R)
  have hn : 0 ≤ F := by
    intro v
    change 0 ≤ F v
    by_cases hv : 0 < v 0 * v 1
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hv.le)
        (Real.smoothTransition.nonneg _)
    · simp [F, root, datum, hv]
  refine ⟨R, ?_⟩
  rw [← integral_neg, integral_congr_ae he, integral_pos_iff_support_of_nonneg hn
    (hi.neg.congr he)]
  have ho : IsOpen ({v : V | 0 < v 0 * v 1} ∩ {v : V | ‖v‖ ^ 2 < R - 1}) :=
    (isOpen_lt continuous_const continuous_product).inter (isOpen_lt (by fun_prop) continuous_const)
  have hz : 0 < z 0 * z 1 := by norm_num [z]
  have hz' : ‖z‖ ^ 2 < R - 1 := by unfold R; linarith
  refine (ho.measure_pos volume ⟨z, hz, hz'⟩).trans_le (measure_mono fun v hv => ?_)
  have hp : 0 < v 0 * v 1 := hv.1
  have hl : ‖v‖ ^ 2 < R - 1 := hv.2
  apply ne_of_gt
  dsimp only [F]
  rw [root, datum, ite_eq_left hp, Real.smoothTransition.one_of_one_le (by linarith)]
  have := gauss_pos v
  positivity

/-- The square root has no locally integrable weak gradient. -/
theorem datum_no_weak_gradient (G : V → V) : ¬ WeakGrad (fun v => Real.sqrt (datum v)) G := by
  intro hg
  obtain ⟨R, hR⟩ := probe_pairing_pos hg
  rw [hg.2.2 axis (probe R) (smooth_probe R) (compact_probe R), neg_neg] at hR
  apply hR.not_ge
  apply integral_nonpos
  intro v
  change Real.sqrt (datum v) * fderiv ℝ (probe R) v axis ≤ 0
  rw [probe_deriv]
  by_cases hv : 0 < v 0 * v 1
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        Real.smoothTransition.monotone.deriv_nonneg) hv.le)
  · simp [datum, hv]

/-- Finite initial Fisher information fails for the normalized datum. -/
theorem datum_no_rootGrad : ¬ ∃ G, RootGrad datum G :=
  fun ⟨G, hG⟩ => datum_no_weak_gradient G hG.1

end Fisher.RoughExample
