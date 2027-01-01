-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevBasic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

namespace Gaussian

open Real

/-- The first component interpolates between the two independent velocities. -/
def mix (t : ℝ) (p : V × V) : V := cos t • p.1 + sin t • p.2

/-- An orthogonal involution, with second component the negative derivative
of the first with respect to the angle. -/
def reflectPair (t : ℝ) : (V × V) →ₗ[ℝ] (V × V) where
  toFun p := (mix t p, sin t • p.1 - cos t • p.2)
  map_add' p q := by
    apply Prod.ext <;> simp only [mix, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' a p := by
    apply Prod.ext <;> simp only [mix, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

lemma reflect_fst (t : ℝ) (p : V × V) : (reflectPair t p).1 = mix t p := rfl

lemma reflect_snd (t : ℝ) (p : V × V) :
    (reflectPair t p).2 = sin t • p.1 - cos t • p.2 := rfl

lemma reflect_twice (t : ℝ) (p : V × V) :
    reflectPair t (reflectPair t p) = p := by
  apply Prod.ext
  · simp only [reflect_fst, mix, reflect_snd]
    calc
      _ = (sin t ^ 2 + cos t ^ 2) • p.1 := by module
      _ = _ := by rw [sin_sq_add_cos_sq, one_smul]
  · simp only [reflect_fst, mix, reflect_snd]
    calc
      _ = (sin t ^ 2 + cos t ^ 2) • p.2 := by module
      _ = _ := by rw [sin_sq_add_cos_sq, one_smul]

lemma reflect_preserves (t : ℝ) : MeasurePreserving (reflectPair t) volume volume := by
  have he : (reflectPair t).comp (reflectPair t) = LinearMap.id := by
    exact LinearMap.ext (reflect_twice t)
  have hs := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at hs
  have hn : LinearMap.det (reflectPair t) ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hd : |LinearMap.det (reflectPair t)| = 1 := by
    nlinarith [sq_abs (LinearMap.det (reflectPair t)), abs_nonneg (LinearMap.det (reflectPair t))]
  refine ⟨(reflectPair t).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.volume_eq_prod, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hn, abs_inv, hd]
  simp

def pairDensity (p : V × V) : ℝ := gauss p.1 * gauss p.2

lemma reflect_density (t : ℝ) (p : V × V) :
    pairDensity (reflectPair t p) = pairDensity p := by
  have hs : ‖(reflectPair t p).1‖ ^ 2 + ‖(reflectPair t p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [reflect_fst, mix, reflect_snd, norm_add_sq_real, norm_sub_sq_real,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    linear_combination (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * sin_sq_add_cos_sq t
  unfold pairDensity gauss
  rw [mul_mul_mul_comm, ← exp_add]
  conv_rhs => rw [mul_mul_mul_comm, ← exp_add]
  rw [show -(‖(reflectPair t p).1‖ ^ 2) / 2 + -(‖(reflectPair t p).2‖ ^ 2) / 2 =
    -(‖p.1‖ ^ 2) / 2 + -(‖p.2‖ ^ 2) / 2 by linarith]

lemma continuous_gauss : Continuous gauss := by unfold gauss; fun_prop

lemma continuous_pair : Continuous pairDensity := (continuous_gauss.comp continuous_fst).mul
  (continuous_gauss.comp continuous_snd)

lemma continuous_mix (t : ℝ) : Continuous (mix t) := by unfold mix; fun_prop

lemma integral_reflect (t : ℝ) {F : V × V → ℝ} (h : Continuous F) :
    (∫ p, F (reflectPair t p) * pairDensity p) = ∫ p, F p * pairDensity p := by
  have ht := reflect_preserves t
  calc
    _ = ∫ p, F (reflectPair t p) * pairDensity (reflectPair t p) := by
      simp_rw [reflect_density]
    _ = ∫ p, F p * pairDensity p ∂(volume.map (reflectPair t)) :=
      (integral_map ht.measurable.aemeasurable (h.mul continuous_pair).aestronglyMeasurable).symm
    _ = _ := by rw [ht.map_eq]

lemma gauss_int : Integrable gauss := .of_integral_ne_zero (by rw [gauss_mass]; norm_num)

lemma gauss_first_int : Integrable (fun v => ‖v‖ * gauss v) := by
  have hi : Integrable (fun v => root gauss v * ‖drift (root gauss) v‖) :=
    memLp_one_iff_integrable.mp (root_gauss_norm.1.mul maxwell_drift_mem.norm)
  apply hi.congr
  filter_upwards with v
  rw [drift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ root gauss v from
    Real.sqrt_nonneg _), ← mul_assoc, ← sq, show root gauss v ^ 2 = gauss v from
      Real.sq_sqrt (gauss_pos v).le, mul_comm]

lemma pair_int : Integrable pairDensity := gauss_int.mul_prod gauss_int

lemma pair_first_int : Integrable (fun p : V × V => (‖p.1‖ + ‖p.2‖) * pairDensity p) := by
  refine ((gauss_first_int.mul_prod gauss_int).add (gauss_int.mul_prod gauss_first_int)).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply, pairDensity]
  ring

lemma gauss_deriv (v w : V) : fderiv ℝ gauss v w = -(⟪w,v⟫ * gauss v) := by
  have hd := smooth_root_gauss.differentiable (by simp) v
  have he : gauss = root gauss * root gauss :=
    funext fun v => (Real.mul_self_sqrt (gauss_pos v).le).symm
  conv_lhs => rw [he, fderiv_mul hd hd]
  change root gauss v * fderiv ℝ (root gauss) v w +
    root gauss v * fderiv ℝ (root gauss) v w = _
  rw [deriv_root_gauss, real_inner_comm v w]
  change root gauss v * ⟪(-(1/2) : ℝ) • (root gauss v • v), w⟫ + _ = _
  simp only [maxwellGrad, Pi.smul_apply, drift, real_inner_smul_left]
  have hs : root gauss v ^ 2 = gauss v := Real.sq_sqrt (gauss_pos v).le
  linear_combination -⟪v,w⟫ * hs

lemma weak_gauss : WeakGrad gauss (fun v => -(gauss v • v)) := by
  refine weak_of_classical ?_ (continuous_gauss.smul continuous_id).neg ?_
  · have he : gauss = root gauss * root gauss :=
      funext fun v => (Real.mul_self_sqrt (gauss_pos v).le).symm
    rw [he]
    exact (smooth_root_gauss.mul smooth_root_gauss).differentiable (by simp)
  · intro v w
    rw [gauss_deriv, inner_neg_left, real_inner_smul_left, real_inner_comm v w, mul_comm]

variable {ψ : Density} {t : ℝ}

lemma stein_mix (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : 0 < sin t) (x w : V) :
    (∫ y, ψ (mix t (x,y)) * ⟪w,y⟫ * gauss y) =
      sin t * ∫ y, ⟪gradient ψ (mix t (x,y)), w⟫ * gauss y := by
  let φ : Density := fun y => ψ (mix t (x,y))
  have hs : ContDiff ℝ ∞ φ := by
    apply hd.comp (f := fun y : V => cos t • x + sin t • y)
    fun_prop
  have hk : HasCompactSupport φ :=
    (hc.comp_homeomorph (Homeomorph.addLeft (cos t • x))).comp_smul ht.ne'
  have der (y : V) : fderiv ℝ φ y w = sin t * ⟪gradient ψ (mix t (x,y)), w⟫ := by
    have h := (hd.differentiable (by simp) (mix t (x,y))).hasFDerivAt.comp y
      (((hasFDerivAt_id y).const_smul (sin t)).const_add (cos t • x))
    rw [show fderiv ℝ φ y = _ from h.fderiv, inner_gradient_left]
    simp
  have ibp := weak_gauss.2.2 w φ hs hk
  simp only [inner_neg_left, real_inner_smul_left, neg_mul, integral_neg, neg_inj, der] at ibp
  rw [← integral_const_mul]
  simpa only [φ, real_inner_comm w, mul_comm, mul_left_comm, mul_assoc] using ibp

lemma mix_deriv (p : V × V) (t : ℝ) :
    HasDerivAt (fun s => mix s p) (-(reflectPair t p).2) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const p.1).add
    ((Real.hasDerivAt_sin t).smul_const p.2)
  rw [reflect_snd, show -(sin t • p.1 - cos t • p.2) =
    (-sin t) • p.1 + cos t • p.2 by module]
  exact h

lemma grad_cont (hd : ContDiff ℝ ∞ ψ) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hd.continuous_fderiv (by simp))

lemma grad_bound (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖gradient ψ x‖ ≤ D := by
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  exact ⟨D, (norm_nonneg _).trans (hD 0), fun x => by simpa [gradient] using hD x⟩

lemma pair_pos (p : V × V) : 0 < pairDensity p := mul_pos (gauss_pos _) (gauss_pos _)

lemma reflected_norm (t : ℝ) (p : V × V) : ‖(reflectPair t p).2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
  rw [reflect_snd]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

/-- Correlation of a test function at two standard Gaussian velocities
with correlation coefficient cos t. -/
def correlation (ψ : Density) (t : ℝ) : ℝ :=
  ∫ p : V × V, ψ p.1 * ψ (mix t p) * pairDensity p

def slope (ψ : Density) (t : ℝ) (p : V × V) : ℝ :=
  ψ p.1 * ⟪gradient ψ (mix t p), (reflectPair t p).2⟫ * pairDensity p

lemma continuous_slope (hd : ContDiff ℝ ∞ ψ) (t : ℝ) : Continuous (slope ψ t) :=
  ((hd.continuous.comp continuous_fst).mul
    (((grad_cont hd).comp (continuous_mix t)).inner (𝕜 := ℝ)
      (reflectPair t).continuous_of_finiteDimensional.snd)).mul continuous_pair

lemma correlation_deriv (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    HasDerivAt (correlation ψ) (-(∫ p, slope ψ t p)) t := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨D, hD, hd'⟩ := grad_bound hd hc
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let F := fun s (p : V × V) => ψ p.1 * ψ (mix s p) * pairDensity p
  have i : Integrable (F t) := by
    refine pair_int.bdd_mul (c := B * B)
      ((hd.continuous.comp continuous_fst).mul
        (hd.continuous.comp (continuous_mix t))).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [norm_mul]
    exact mul_le_mul (hB _) (hB _) (norm_nonneg _) hb
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun s p => -slope ψ s p) (x₀ := t) univ_mem
    (.of_forall fun s => ?_) i (continuous_slope hd t).neg.aestronglyMeasurable ?_
      (pair_first_int.const_mul (B * D)) ?_).2
  · exact (((hd.continuous.comp continuous_fst).mul
      (hd.continuous.comp (continuous_mix s))).mul continuous_pair).aestronglyMeasurable
  · filter_upwards with p
    intro s _
    simp only [slope, norm_neg, norm_mul, Real.norm_of_nonneg (pair_pos p).le]
    rw [← mul_assoc, mul_assoc B D]
    refine mul_le_mul_of_nonneg_right ?_ (pair_pos p).le
    exact mul_le_mul (hB _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hd' _) (reflected_norm s p) (norm_nonneg _) hD)) (norm_nonneg _) hb
  · filter_upwards with p
    intro s _
    have hv := (hd.differentiable (by simp) (mix s p)).hasFDerivAt.comp_hasDerivAt s
      (mix_deriv p s)
    have hp := (hv.const_mul (ψ p.1)).mul_const (pairDensity p)
    rw [map_neg, mul_neg, neg_mul, ← inner_gradient_left] at hp
    exact hp

def crossTerm (ψ : Density) (t : ℝ) (p : V × V) : ℝ :=
  ⟪gradient ψ (mix t p), gradient ψ p.1⟫ * pairDensity p

lemma cross_int (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    Integrable (crossTerm ψ t) := by
  obtain ⟨D, hD, h⟩ := grad_bound hd hc
  refine pair_int.bdd_mul (c := D * D)
    (((grad_cont hd).comp (continuous_mix t)).inner (𝕜 := ℝ)
      ((grad_cont hd).comp continuous_fst)).aestronglyMeasurable ?_
  filter_upwards with p
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (h _) (h _) (norm_nonneg _) hD)

lemma slope_eq_cross (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : 0 < sin t) :
    (∫ p, slope ψ t p) = sin t * ∫ p, crossTerm ψ t p := by
  let F := fun p : V × V => ψ p.1 * ⟪gradient ψ (mix t p), (reflectPair t p).2⟫
  let H := fun p : V × V => ψ (mix t p) * ⟪gradient ψ p.1, p.2⟫ * pairDensity p
  have hf : Continuous F := (hd.continuous.comp continuous_fst).mul
    (((grad_cont hd).comp (continuous_mix t)).inner (𝕜 := ℝ)
      (reflectPair t).continuous_of_finiteDimensional.snd)
  have he : (∫ p, slope ψ t p) = ∫ p, H p := by
    refine (integral_reflect t hf).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with p
    have hmix : mix t (reflectPair t p) = p.1 := congrArg Prod.fst (reflect_twice t p)
    simp only [F, H, hmix, reflect_twice, reflect_fst]
  have hi : Integrable H := by
    obtain ⟨D, hD, h⟩ := grad_bound hd hc
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
    have k : Continuous H := ((hd.continuous.comp (continuous_mix t)).mul
      (((grad_cont hd).comp continuous_fst).inner (𝕜 := ℝ) continuous_snd)).mul continuous_pair
    apply (pair_first_int.const_mul (B * D)).mono' k.aestronglyMeasurable
    filter_upwards with p
    simp only [H, norm_mul, Real.norm_of_nonneg (pair_pos p).le]
    rw [← mul_assoc, mul_assoc B D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul (h _) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) hD))
      (norm_nonneg _) ((norm_nonneg _).trans (hB 0))) (pair_pos p).le
  rw [he, Measure.volume_eq_prod, integral_prod H hi, integral_prod _ (cross_int hd hc t),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [H, crossTerm, pairDensity]
  have eq (a b c : ℝ) : a * (b * c) = b * (a * c) := by ring
  simp_rw [eq _ (gauss x), integral_const_mul]
  rw [stein_mix hd hc ht x (gradient ψ x)]
  ring

lemma energy_pair (ψ : Density) :
    (∫ p : V × V, ‖gradient ψ p.1‖ ^ 2 * pairDensity p) =
      ∫ x, ‖gradient ψ x‖ ^ 2 * gauss x := by
  simp only [pairDensity, ← mul_assoc]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => ‖gradient ψ x‖ ^ 2 * gauss x)
    gauss, gauss_mass, mul_one]

lemma cross_le (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    (∫ p, crossTerm ψ t p) ≤ ∫ x, ‖gradient ψ x‖ ^ 2 * gauss x := by
  obtain ⟨D, hD, h⟩ := grad_bound hd hc
  have i (f : V × V → V) (hf : Continuous f) :
      Integrable (fun p => ‖gradient ψ (f p)‖ ^ 2 * pairDensity p) := by
    refine pair_int.bdd_mul (c := D ^ 2)
      (((grad_cont hd).comp hf).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with p
    change ‖‖gradient ψ (f p)‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hD).mpr (h _)
  have h1 := i Prod.fst continuous_fst
  have h2 := i (mix t) (continuous_mix t)
  have s : Integrable (fun p : V × V =>
      ‖gradient ψ p.1‖ ^ 2 * pairDensity p + ‖gradient ψ (mix t p)‖ ^ 2 * pairDensity p) :=
    h1.add h2
  refine (integral_mono (cross_int hd hc t) (s.div_const 2) ?_).trans_eq ?_
  · intro p
    have hn := sq_nonneg ‖gradient ψ (mix t p) - gradient ψ p.1‖
    rw [norm_sub_sq_real] at hn
    unfold crossTerm
    linarith [mul_nonneg hn (pair_pos p).le]
  · have he : (∫ p, ‖gradient ψ (mix t p)‖ ^ 2 * pairDensity p) =
        ∫ p : V × V, ‖gradient ψ p.1‖ ^ 2 * pairDensity p :=
      integral_reflect t (F := fun p => ‖gradient ψ p.1‖ ^ 2)
        (((grad_cont hd).comp continuous_fst).norm.pow 2)
    rw [integral_div, integral_add h1 h2, he, energy_pair]
    ring

lemma correlation_zero (ψ : Density) :
    correlation ψ 0 = ∫ v, ψ v ^ 2 * gauss v := by
  simp only [correlation, mix, cos_zero, sin_zero, one_smul, zero_smul, add_zero,
    pairDensity, ← mul_assoc, ← sq]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun v => ψ v ^ 2 * gauss v) gauss,
    gauss_mass, mul_one]

lemma correlation_right (ψ : Density) :
    correlation ψ (π/2) = (∫ v, ψ v * gauss v) ^ 2 := by
  simp only [correlation, mix, cos_pi_div_two, sin_pi_div_two, one_smul, zero_smul,
    zero_add, pairDensity]
  simp_rw [mul_mul_mul_comm (ψ _) (ψ _) (gauss _) (gauss _)]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun v => ψ v * gauss v)
    (fun v => ψ v * gauss v), sq]

/-- Gaussian Poincaré on smooth tests via interpolation between a velocity
and an independent copy, followed by Gaussian integration by parts. -/
theorem poincare :
  ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ v, ψ v ^ 2 * gauss v) - (∫ v, ψ v * gauss v) ^ 2 ≤
      ∫ v, ‖gradient ψ v‖ ^ 2 * gauss v := by
  intro ψ hd hc
  let E := ∫ v, ‖gradient ψ v‖ ^ 2 * gauss v
  let f := fun t => correlation ψ t - cos t * E
  let f' := fun t => -(∫ p, slope ψ t p) - (-sin t) * E
  have h (t : ℝ) : HasDerivAt f (f' t) t :=
    (correlation_deriv hd hc t).sub ((hasDerivAt_cos t).mul_const E)
  have mon : MonotoneOn f (Set.Icc 0 (π/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
      (fun t _ => (h t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self pi_pos))
    unfold f'
    rw [slope_eq_cross hd hc hs]
    have he : (∫ p, crossTerm ψ t p) ≤ E := cross_le hd hc t
    linarith [mul_le_mul_of_nonneg_left he hs.le]
  have he := mon (Set.left_mem_Icc.mpr pi_div_two_pos.le)
    (Set.right_mem_Icc.mpr pi_div_two_pos.le) pi_div_two_pos.le
  simp only [f, correlation_zero, correlation_right, cos_zero, cos_pi_div_two, one_mul,
    zero_mul, sub_zero, E] at he
  linarith

end Gaussian

end Fisher.Sobolev
