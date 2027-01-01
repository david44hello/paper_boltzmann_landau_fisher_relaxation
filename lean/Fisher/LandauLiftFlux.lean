-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftKernel
public import Fisher.LandauLiftStatic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- The three bounds used to differentiate the translated flux. -/
structure JetBound (f : Density) (C : ℝ) : Prop where
  value : ∀ v, ‖f v‖ ≤ C * decay 10 v
  slope : ∀ v, ‖fderiv ℝ f v‖ ≤ C * decay 10 v
  curvature : ∀ v, ‖fderiv ℝ (gradient f) v‖ ≤ C * decay 10 v

theorem JetBound.grad {f : Density} {C : ℝ} (h : JetBound f C) (v : V) :
    ‖gradient f v‖ ≤ C * decay 10 v := by
  simpa only [gradient, LinearIsometryEquiv.norm_map] using h.slope v

/-- Relative gradient evaluated at fixed difference z. -/
def relative (f : Density) (z v : V) : V :=
  f (v-z) • gradient f v - f v • gradient f (v-z)

def current (γ : ℝ) (f : Density) (v z : V) : V :=
  matrix γ z (relative f z v)

def jacobian (γ : ℝ) (f : Density) (v z : V) : V →L[ℝ] V :=
  (matrix γ z).comp (fderiv ℝ (relative f z) v)

theorem relative_smooth {f : Density} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (relative f)) := by
  have hg := smooth_gradient hf
  have hs : ContDiff ℝ ∞ (fun p : V × V => p.2 - p.1) := contDiff_snd.sub contDiff_fst
  exact ((hf.comp hs).smul (hg.comp contDiff_snd)).sub ((hf.comp contDiff_snd).smul (hg.comp hs))

theorem current_measurable (γ : ℝ) {f : Density} (hf : ContDiff ℝ ∞ f) (v : V) :
    Measurable (current γ f v) := by
  have hc : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
  exact hc.measurable.comp ((matrix_measurable γ).prodMk
    ((relative_smooth hf).continuous.comp (continuous_id.prodMk continuous_const)).measurable)

theorem jacobian_measurable (γ : ℝ) {f : Density} (hf : ContDiff ℝ ∞ f) (v : V) :
    Measurable (jacobian γ f v) := by
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ (relative f z) v) :=
    (relative_smooth hf).fderiv contDiff_const (by simp)
  have hc : Continuous (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) => p.1.comp p.2) := by fun_prop
  exact hc.measurable.comp ((matrix_measurable γ).prodMk hd.continuous.measurable)

theorem relative_fderiv {f : Density} (hf : ContDiff ℝ ∞ f) (z v : V) :
    fderiv ℝ (relative f z) v =
      (f (v-z) • fderiv ℝ (gradient f) v +
        (fderiv ℝ f (v-z)).smulRight (gradient f v)) -
      (f v • fderiv ℝ (gradient f) (v-z) +
        (fderiv ℝ f v).smulRight (gradient f (v-z))) := by
  have hd := hf.differentiable (by simp)
  have hg := (smooth_gradient hf).differentiable (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) v).sub_const z
  exact ((((hd (v-z)).hasFDerivAt.comp v hs).smul (hg v).hasFDerivAt).sub
    ((hd v).hasFDerivAt.smul ((hg (v-z)).hasFDerivAt.comp v hs))).fderiv

variable {f : Density} {C γ : ℝ}

private theorem bound_product (h : JetBound f C) (v w : V) :
    ‖f v • fderiv ℝ (gradient f) w + (fderiv ℝ f v).smulRight (gradient f w)‖ ≤
      2 * (C * decay 10 v * (C * decay 10 w)) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, two_mul]
  exact add_le_add (mul_le_mul (h.value v) (h.curvature w) (norm_nonneg _)
    ((norm_nonneg _).trans (h.value v))) (mul_le_mul (h.slope v) (h.grad w) (norm_nonneg _)
    ((norm_nonneg _).trans (h.slope v)))

private theorem combine_bounds (γ C k : ℝ) (hk : 0 ≤ k) (v z : V) :
    ‖z‖ ^ (γ + 2) *
      (k * (C * decay 10 (v-z) * (C * decay 10 v)) +
       k * (C * decay 10 v * (C * decay 10 (v-z)))) ≤
      2 * k * C ^ 2 * decay (7/2) v * majorant γ z := by
  have hh : 0 ≤ 2 * k * C ^ 2 * ‖z‖ ^ (γ + 2) := by positivity
  unfold majorant
  linarith only [mul_le_mul_of_nonneg_left (decay_pair v z) hh]

theorem current_bound (h : JetBound f C) (γ : ℝ) (v z : V) :
    ‖current γ f v z‖ ≤ 2 * C ^ 2 * decay (7/2) v * majorant γ z := by
  refine ((matrix γ z).le_opNorm _).trans ?_
  have he := combine_bounds γ C 1 zero_le_one v z
  rw [one_mul, one_mul, mul_one] at he
  refine le_trans (mul_le_mul (matrix_norm _ _) ?_ (norm_nonneg _) (by positivity)) he
  unfold relative
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul (h.value _) (h.grad _) (norm_nonneg _)
    ((norm_nonneg _).trans (h.value _))) (mul_le_mul (h.value _) (h.grad _) (norm_nonneg _)
    ((norm_nonneg _).trans (h.value _)))

theorem jacobian_bound (hf : ContDiff ℝ ∞ f) (h : JetBound f C) (γ : ℝ) (v z : V) :
    ‖jacobian γ f v z‖ ≤ 4 * C ^ 2 * decay (7/2) v * majorant γ z := by
  unfold jacobian
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have he := combine_bounds γ C 2 (by norm_num) v z
  norm_num only [show (2:ℝ) * 2 = 4 by norm_num] at he
  refine le_trans (mul_le_mul (matrix_norm _ _) ?_ (norm_nonneg _) (by positivity)) he
  rw [relative_fderiv hf]
  exact (norm_sub_le _ _).trans (add_le_add (bound_product h _ _) (bound_product h _ _))

theorem integral_current (γ : ℝ) (f : Density) (v : V) :
    (∫ z, current γ f v z) = ∫ w, flux γ f v w := by
  rw [← integral_sub_left_eq_self (flux γ f v) volume v]
  apply integral_congr_ae
  filter_upwards with z
  rw [current, matrix_apply, flux, sub_sub_cancel]
  rfl

def averaged (γ : ℝ) (f : Density) (v : V) : V := ∫ w, flux γ f v w

def collision (γ : ℝ) (f : Density) : Density := divV (averaged γ f)

theorem current_integrable (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (h : JetBound f C) (v : V) : Integrable (current γ f v) :=
  ((majorant_integrable hlo hhi).const_mul (2 * C ^ 2 * decay (7/2) v)).mono'
    (current_measurable γ hf v).aestronglyMeasurable (ae_of_all _ (current_bound h γ v))

theorem jacobian_integrable (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (h : JetBound f C) (v : V) : Integrable (jacobian γ f v) :=
  ((majorant_integrable hlo hhi).const_mul (4 * C ^ 2 * decay (7/2) v)).mono'
    (jacobian_measurable γ hf v).aestronglyMeasurable (ae_of_all _ (jacobian_bound hf h γ v))

/-- At fixed relative velocity, differentiation is a simultaneous translation
of the two arguments. In particular no derivative of the kernel appears. -/
theorem averaged_hasFDerivAt (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (h : JetBound f C) (v : V) :
    HasFDerivAt (averaged γ f) (∫ z, jacobian γ f v z) v := by
  have he : averaged γ f = fun u => ∫ z, current γ f u z :=
    funext fun u => (integral_current γ f u).symm
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := current γ f) (F' := jacobian γ f) (μ := volume)
    (s := univ) (bound := fun z => 4 * C ^ 2 * majorant γ z)
    univ_mem (Eventually.of_forall fun x => (current_measurable γ hf x).aestronglyMeasurable)
    (current_integrable hlo hhi hf h v) (jacobian_measurable γ hf v).aestronglyMeasurable
    (ae_of_all _ fun z u _ => ?_) ((majorant_integrable hlo hhi).const_mul _)
    (ae_of_all _ fun z u _ => ?_)
  · exact (jacobian_bound hf h γ u z).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (decay_le (by norm_num) u)) (majorant_nonneg _ _))
  · have hd : ContDiff ℝ ∞ (relative f z) :=
      (relative_smooth hf).comp (f := fun y : V => (z,y)) (by fun_prop)
    exact (matrix γ z).hasFDerivAt.comp u (hd.differentiable (by simp) u).hasFDerivAt

theorem averaged_derivative_bound (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (h : JetBound f C) (v : V) :
    ‖fderiv ℝ (averaged γ f) v‖ ≤ 4 * C ^ 2 * decay (7/2) v * ∫ z, majorant γ z := by
  rw [(averaged_hasFDerivAt hlo hhi hf h v).fderiv, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((majorant_integrable hlo hhi).const_mul _)
    (ae_of_all _ (jacobian_bound hf h γ v))

def collisionConstant (γ C : ℝ) : ℝ := 12 * C ^ 2 * ∫ z, majorant γ z

theorem collision_bound (hlo : -3 ≤ γ) (hhi : γ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (h : JetBound f C) (v : V) :
    |collision γ f v| ≤ collisionConstant γ C * decay (7/2) v := by
  let L := fderiv ℝ (averaged γ f) v
  have hx (i : Fin 3) : |⟪L (east i), east i⟫| ≤ ‖L‖ := by
    have he : ‖east i‖ = 1 := by simp [east]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    simpa only [he, mul_one] using L.le_opNorm (east i)
  change |∑ i, ⟪L (east i), east i⟫| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (hx i).trans (averaged_derivative_bound hlo hhi hf h v))).trans_eq ?_)
  simp [collisionConstant]
  ring

end Fisher.LandauLift
