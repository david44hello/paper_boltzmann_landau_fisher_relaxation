-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailWeak
public import Fisher.LandauTailEnergy
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- Smooth scalar multiplier of the denominator-free tangential projection. -/
structure Multiplier (ρ : ℝ → ℝ) (L : ℝ) : Prop where
  diff : Differentiable ℝ ρ
  bound : ∀ t, 0 ≤ t → |ρ t| ≤ L

theorem Multiplier.nonneg {ρ : ℝ → ℝ} {L : ℝ} (h : Multiplier ρ L) : 0 ≤ L :=
  (abs_nonneg _).trans (h.bound 0 le_rfl)

def rad (ρ : ℝ → ℝ) (w v : V) := ρ (‖v-w‖^2)

theorem rad_diff {ρ : ℝ → ℝ} {L : ℝ} (hρ : Multiplier ρ L) (w : V) :
    Differentiable ℝ (rad ρ w) := hρ.diff.comp ((shift_diff w).norm_sq ℝ)

theorem rad_deriv {ρ : ℝ → ℝ} {L : ℝ} (hρ : Multiplier ρ L) (ψ : Density) (w v : V) :
    fderiv ℝ (rad ρ w) v (direction ψ w v) = 0 := by
  have h := (hρ.diff _).hasDerivAt.comp_hasFDerivAt v
    ((shift_diff w v).hasFDerivAt.norm_sq)
  unfold rad
  erw [h.fderiv]
  simp [shift_deriv, innerSL_apply_apply]
  exact Or.inr (by rw [← inner_sub_left, direction_normal])

def driftField (ψ : Density) (ρ : ℝ → ℝ) (g : Density) (w v : V) :=
  rad ρ w v • ((g v * g w) • direction ψ w v)

/-- The term in which the derivative falls on the first density. -/
def transportTerm (ψ : Density) (ρ : ℝ → ℝ) (g : Density) (u : V × V) :=
  rad ρ u.2 u.1 * (⟪gradient g u.1, direction ψ u.2 u.1⟫ * g u.2)

/-- The derivative of the tangential field after integration by parts. -/
def divergenceTerm (ψ : Density) (ρ : ℝ → ℝ) (g : Density) (u : V × V) :=
  rad ρ u.2 u.1 * (divV (direction ψ u.2) u.1 * (g u.1 * g u.2))

variable {ψ g : Density} {ρ : ℝ → ℝ} {B L R : ℝ}

theorem drift_diff (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g) (w : V) :
    Differentiable ℝ (driftField ψ ρ g w) :=
  (rad_diff hρ w).smul ((hg.diff.mul_const (g w)).smul (direction_diff h w))

theorem drift_div (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g) (v w : V) :
    divV (driftField ψ ρ g w) v =
      divergenceTerm ψ ρ g (v,w) + transportTerm ψ ρ g (v,w) := by
  have h₁ := (hg.diff.mul_const (g w)).smul (direction_diff h w)
  unfold driftField
  erw [div_smul (h₁ v) (rad_diff hρ w v),
    div_smul (direction_diff h w v) (hg.diff.mul_const (g w) v)]
  have hp : fderiv ℝ (fun x => g x * g w) v (direction ψ w v) =
      ⟪gradient g v,direction ψ w v⟫ * g w := by
    rw [inner_gradient_left, ((hg.diff v).hasFDerivAt.mul_const (g w)).fderiv]
    exact mul_comm _ _
  have ha (a : V → ℝ) (b : V → V) : (a • b) v = a v • b v := rfl
  simp only [ha, map_smul, smul_eq_mul, rad_deriv hρ, hp, divergenceTerm, transportTerm]
  ring

theorem static_bound (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g)
    (hR : Localized ψ R) (v w : V) :
    ‖divergenceTerm ψ ρ g (v,w)‖ ≤ L * (24*B) * sumEnergy R g (v,w) := by
  have hv := (hg.positive v).le
  have hw := (hg.positive w).le
  have hb := h.nonneg
  have hl := hρ.nonneg
  have hv' := outside_nonneg R v
  have hw' := outside_nonneg R w
  have hs := mul_le_mul (hρ.bound _ (sq_nonneg ‖v-w‖)) (localized_div h hR v w)
    (abs_nonneg _) hl
  simp only [divergenceTerm, rad, sumEnergy, Real.norm_eq_abs, abs_mul, abs_of_nonneg hv, abs_of_nonneg hw]
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hv hw)]

theorem direction_growth (h : Test ψ B) (v w : V) :
    ‖direction ψ w v‖ ≤ 40*B * (s v^2 * s w^2) := by
  have hx := s_pos v
  have hy := s_pos w
  have hb := h.nonneg
  have hd := distance_prod v w
  have hr : ‖v-w‖ ≤ 5*(s v*s w) := by
    nlinarith [one_le_mul_of_one_le_of_one_le (one_le_s v) (one_le_s w),
      sq_nonneg (‖v-w‖ - 1)]
  have h₁ := mul_le_mul hd hr (norm_nonneg _) (by positivity)
  refine (direction_bound h v w).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₁ hb]

theorem norm_transportTerm (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g) (v w : V) :
    ‖transportTerm ψ ρ g (v,w)‖ ≤ L * (40*B) * tensor (envelope g) 2 2 (v,w) := by
  have hb := h.nonneg
  have hl := hρ.nonneg
  have hv := (hg.positive v).le
  have hw := (hg.positive w).le
  have hv' : ‖gradient g v‖ ≤ envelope g v := le_add_of_nonneg_left hv
  have hw' : g w ≤ envelope g w := le_add_of_nonneg_right (norm_nonneg _)
  have h₁ := (abs_real_inner_le_norm (gradient g v) (direction ψ w v)).trans
    (mul_le_mul hv' (direction_growth h v w) (norm_nonneg _) (hg.nonneg v))
  have h₂ := mul_le_mul (hρ.bound _ (sq_nonneg ‖v-w‖))
    (mul_le_mul h₁ hw' hw ((abs_nonneg _).trans h₁))
    (mul_nonneg (abs_nonneg _) hw) hl
  simp only [transportTerm, rad, tensor, W, Real.rpow_two, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  linarith only [h₂]

theorem transportTerm_integrable (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g) :
    Integrable (transportTerm ψ ρ g) pairs := by
  refine ((tensor_integrable hg.int 2 2).const_mul (L*(40*B))).mono'
    ?_ (ae_of_all _ fun u => norm_transportTerm h hρ hg u.1 u.2)
  have hr : Continuous (fun u : V × V => rad ρ u.2 u.1) :=
    hρ.diff.continuous.comp (by fun_prop)
  have hd : Continuous (fun u : V × V => direction ψ u.2 u.1) := by
    have hc := h.grad.continuous
    unfold direction
    fun_prop
  exact (hr.measurable.mul ((((gradient_measurable g).comp measurable_fst).inner hd.measurable).mul
    (hg.diff.continuous.measurable.comp measurable_snd))).aestronglyMeasurable

theorem drift_integrable (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g) (w : V) :
    Integrable (fun v => ‖v‖ * ‖driftField ψ ρ g w v‖) := by
  let C := L * (40*B) * s w^2 * g w
  refine ((hg.int 3).const_mul C).mono'
    (continuous_norm.mul (drift_diff h hρ hg w).continuous.norm).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro v
  have hb := h.nonneg
  have hl := hρ.nonneg
  have hv := (hg.positive v).le
  have hw := (hg.positive w).le
  have hx := s_pos v
  have ha : g v * g w ≤ envelope g v * g w := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (norm_nonneg _)) hw
  have hd := mul_le_mul (hρ.bound _ (sq_nonneg ‖v-w‖))
    (mul_le_mul ha (direction_growth h v w) (norm_nonneg _) (mul_nonneg (hg.nonneg v) hw))
    (mul_nonneg (mul_nonneg hv hw) (norm_nonneg _)) hl
  have hh := mul_le_mul (norm_le_s v) hd
    (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hv hw) (norm_nonneg _))) hx.le
  unfold driftField rad W C
  rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hv hw), Real.norm_eq_abs,
    show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  linarith only [hh]

theorem transportTerm_inner (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g)
    (hR : Localized ψ R) (w : V) (hw : Integrable (fun v => transportTerm ψ ρ g (v,w)))
    (hw' : Integrable (fun v => L*(24*B) * sumEnergy R g (v,w))) :
    ‖∫ v, transportTerm ψ ρ g (v,w)‖ ≤ ∫ v, L*(24*B) * sumEnergy R g (v,w) := by
  have hmeas : Measurable (fun v => divergenceTerm ψ ρ g (v,w)) := by
    change Measurable (fun v => rad ρ w v * (divV (direction ψ w) v * (g v * g w)))
    exact (rad_diff hρ w).continuous.measurable.mul ((div_measurable (direction ψ w)).mul
      (hg.diff.continuous.measurable.mul (show Measurable (fun _ : V => g w) from measurable_const)))
  have hs : Integrable (fun v => divergenceTerm ψ ρ g (v,w)) :=
    hw'.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v => static_bound h hρ hg hR v w)
  have hdiv : divV (driftField ψ ρ g w) =
      fun v => divergenceTerm ψ ρ g (v,w) + transportTerm ψ ρ g (v,w) := funext fun v => drift_div h hρ hg v w
  have hz := div_integral_zero (drift_diff h hρ hg w)
    (by rw [hdiv]; exact hs.add hw) (drift_integrable h hρ hg w)
  rw [hdiv, integral_add hs hw, add_comm] at hz
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hs.norm hw' fun v => static_bound h hρ hg hR v w)

/-- Integration by parts for each fixed partner. No derivative of the
radial factor survives in the resulting estimate. -/
theorem transportTerm_bound (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g)
    (hn : Normalized g) (hR : Localized ψ R) :
    |∫ u, transportTerm ψ ρ g u ∂pairs| ≤ L * (24*B) * (2 * tail R g) := by
  let F := transportTerm ψ ρ g
  let G := fun u => L*(24*B) * sumEnergy R g u
  have hi : Integrable F pairs := transportTerm_integrable h hρ hg
  have hm := sumEnergy_integral hn R
  have hj : Integrable G pairs := hm.1.const_mul _
  have he : L * (24*B) * (2 * tail R g) = ∫ u, G u ∂pairs := by
    unfold G
    rw [integral_const_mul, hm.2]
  rw [he, integral_prod_symm _ hi, integral_prod_symm _ hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hi.integral_prod_right.norm hj.integral_prod_right ?_)
  filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with w hw hw'
  exact transportTerm_inner h hρ hg hR w hw hw'

def weightedTerm (ψ : Density) (ρ : ℝ → ℝ) (g : Density) (u : V × V) :=
  -(1/2:ℝ) * (transportTerm ψ ρ g u + transportTerm ψ ρ g u.swap)

theorem weighted_eq (ψ : Density) (ρ : ℝ → ℝ) (g : Density) (v w : V) :
    weightedTerm ψ ρ g (v,w) =
      -(1/2:ℝ) * (ρ (‖v-w‖^2) * ‖v-w‖^2) *
        ⟪gradient ψ v - gradient ψ w,
          project (v-w) (g w • gradient g v - g v • gradient g w)⟫ := by
  simp only [weightedTerm, transportTerm, rad, Prod.swap_prod_mk]
  rw [norm_sub_rev w v, direction_swap ψ v w, inner_neg_right,
    mul_assoc (-(1/2:ℝ)), mul_assoc (ρ _), ← direction_inner,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

theorem weighted_bound (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g)
    (hn : Normalized g) (hR : Localized ψ R) :
    Integrable (weightedTerm ψ ρ g) pairs ∧
    |∫ u, weightedTerm ψ ρ g u ∂pairs| ≤ 48*L*B * tail R g := by
  have hi := transportTerm_integrable h hρ hg
  refine ⟨(hi.add hi.swap).const_mul _, ?_⟩
  unfold weightedTerm
  rw [integral_const_mul, integral_add hi (show Integrable
    (fun u : V × V => transportTerm ψ ρ g u.swap) pairs from hi.swap), integral_prod_swap]
  have he (x : ℝ) : -(1/2:ℝ)*(x+x) = -x := by ring
  rw [he, abs_neg]
  linarith only [transportTerm_bound h hρ hg hn hR]

theorem maxwell_bound (h : Test ψ B) (hg : Rapid g) (hn : Normalized g) (hR : Localized ψ R) :
    |collision ψ 0 g| ≤ 48 * B * tail R g := by
  have he : weakTerm ψ 0 g = weightedTerm ψ (fun _ => 1) g := by
    funext u
    obtain ⟨v,w⟩ := u
    rw [weighted_eq]
    simp only [weakTerm, flux, real_inner_smul_right, zero_add, Real.rpow_two]
    ring
  have hρ : Multiplier (fun _ => 1) 1 := ⟨differentiable_const _, fun _ _ => by norm_num⟩
  unfold collision
  rw [he]
  simpa only [mul_one] using (weighted_bound h hρ hg hn hR).2

end Fisher.LandauTail
