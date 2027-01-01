-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentDecay
public import Fisher.LandauMomentGauss
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

theorem flux_measurable {g : Density} (hg : Rapid g) (γ : ℝ) :
    Measurable (fun u : V × V => flux γ g u.1 u.2) := by
  have hm : Measurable (fun v : V => g v) := hg.diff.continuous.measurable
  have hgrad := gradient_measurable g
  unfold flux project normal tanProj
  fun_prop

theorem norm_flux {g : Density} (hg : Rapid g) (γ : ℝ) (v w : V) :
    ‖flux γ g v w‖ ≤ ‖v-w‖^(γ+2) * (envelope g v * envelope g w) := by
  have hv := (hg.positive v).le
  have hw := (hg.positive w).le
  unfold flux
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_project_le _ _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hv, Real.norm_of_nonneg hw]
  unfold envelope
  linarith only [mul_nonneg hv hw, mul_nonneg (norm_nonneg (gradient g v))
    (norm_nonneg (gradient g w))]

theorem flux_integrable {g : Density} (hg : Rapid g) {γ : ℝ} (hγ : -3 ≤ γ)
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun u : V × V => s u.1^p * ‖flux γ g u.1 u.2‖) pairs := by
  refine (hg.major_integrable (show -3 < γ+2 by linarith) p).mono' ?_ (ae_of_all _ ?_)
  · exact ((show Measurable (fun u : V × V => s u.1 ^ p) by unfold s; fun_prop).mul
      (flux_measurable hg γ).norm).aestronglyMeasurable
  rintro ⟨v,w⟩
  have hx := s_pos v
  have hy := s_pos w
  have hv := hg.nonneg v
  have hw := hg.nonneg w
  have ha := mul_le_mul_of_nonneg_left (norm_flux hg γ v w) (Real.rpow_nonneg hx.le p)
  have hb := mul_le_mul_of_nonneg_left (Real.one_le_rpow (one_le_s w) hp)
    (show 0 ≤ ‖v-w‖^(γ+2) * s v^p * (envelope g v * envelope g w) by positivity)
  simp only [major, tensor, W]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [ha, hb]

theorem norm_le_s (v : V) : ‖v‖ ≤ s v := by unfold s; nlinarith [sq_nonneg (‖v‖-1)]

theorem test_diff (k : ℝ) : Differentiable ℝ (test k) := by
  intro v
  exact (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1:ℝ)).rpow_const
    (p := k) (Or.inl (s_pos v).ne')).differentiableAt

theorem test_gradient_bound {k : ℝ} (hk : 1 < k) (v : V) :
    ‖gradient (test k) v‖ ≤ 2*k*s v^k := by
  have hx := s_pos v
  have hk' : 0 < k := by linarith
  rw [test_gradient, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*k*s v^(k-1))]
  refine (mul_le_mul_of_nonneg_left (norm_le_s v) (by positivity)).trans_eq ?_
  rw [mul_assoc, pow_step hx]

def pairing (k γ : ℝ) (g : Density) (u : V × V) :=
  ⟪gradient (test k) u.1, flux γ g u.1 u.2⟫

theorem pairing_integrable {g : Density} (hg : Rapid g) {γ k : ℝ} (hγ : -3 ≤ γ) (hk : 1 < k) :
    Integrable (pairing k γ g) pairs := by
  refine ((flux_integrable hg hγ (show 0 ≤ k by linarith)).const_mul (2*k)).mono'
    ?_ (ae_of_all _ ?_)
  · exact (((gradient_measurable (test k)).comp measurable_fst).inner
      (flux_measurable hg γ)).aestronglyMeasurable
  intro u
  unfold pairing
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (test_gradient_bound hk _) (norm_nonneg _))

theorem flux_swap (γ : ℝ) (g : Density) (v w : V) :
    flux γ g w v = -flux γ g v w := by
  unfold flux project normal tanProj
  rw [norm_sub_rev w v, ← neg_sub v w, ← neg_sub (g w • gradient g v) (g v • gradient g w)]
  simp only [smul_neg, inner_neg_left, inner_neg_right, neg_neg]
  module

theorem weighted_current {g : Density} (hg : Rapid g) {γ k : ℝ} (hγ : -3 ≤ γ) (hk : 1 < k)
    (hd : Differentiable ℝ (current γ g)) :
    Integrable (fun v => ‖v‖ * ‖test k v • current γ g v‖) := by
  have h := (flux_integrable hg hγ (show 0 ≤ k+1 by linarith)).integral_prod_left
  refine h.mono' ?_ (ae_of_all _ ?_)
  · exact (continuous_norm.mul (((test_diff k).continuous.smul hd.continuous).norm)
      ).aestronglyMeasurable
  intro v
  have hx := s_pos v
  unfold test current
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (by positivity :
    0 ≤ s v ^ k), integral_const_mul, Real.rpow_add_one hx.ne']
  rw [← mul_assoc, mul_comm ‖v‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_s v) (by positivity))
    (norm_integral_le_integral_norm _) (norm_nonneg _) (by positivity)

/-- The first weak form retains only first derivatives of the test and density. -/
def weak (k γ : ℝ) (g : Density) (u : V × V) :=
  -(1/2:ℝ) * ⟪gradient (test k) u.1 - gradient (test k) u.2, flux γ g u.1 u.2⟫

theorem weak_eq (k γ : ℝ) (g : Density) :
    weak k γ g = fun u => -(1/2:ℝ) * (pairing k γ g u + (pairing k γ g ∘ Prod.swap) u) := by
  funext u
  simp only [weak, pairing, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, inner_sub_left]
  rw [flux_swap γ g u.1 u.2, inner_neg_right, sub_eq_add_neg]

theorem weak_integral {g : Density} (hg : Rapid g) {γ k : ℝ} (hγ : -3 ≤ γ) (hk : 1 < k) :
    Integrable (weak k γ g) pairs ∧
    (∫ u, weak k γ g u ∂pairs) = -(∫ u, pairing k γ g u ∂pairs) := by
  have h := pairing_integrable hg hγ hk
  rw [weak_eq]
  refine ⟨(h.add h.swap).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add h h.swap]
  have he : (∫ u, (pairing k γ g ∘ Prod.swap) u ∂pairs) = ∫ u, pairing k γ g u ∂pairs :=
    integral_prod_swap _
  rw [he]
  ring

theorem current_pairing {g : Density} {γ : ℝ}
    (hi : ∀ v, Integrable (flux γ g v)) (k : ℝ) (v : V) :
    fderiv ℝ (test k) v (current γ g v) = ∫ w, pairing k γ g (v,w) := by
  unfold current
  rw [← (fderiv ℝ (test k) v).integral_comp_comm (hi v)]
  simp only [pairing, inner_gradient_left]

theorem weak_form {g : Density} (hg : Rapid g) {γ k : ℝ} (hγ : -3 ≤ γ) (hk : 1 < k)
    (hd : Differentiable ℝ (current γ g)) (hi : ∀ v, Integrable (flux γ g v))
    (hdiv : Integrable (W (divV (current γ g)) k)) :
    (∫ v, W (divV (current γ g)) k v) = ∫ u, weak k γ g u ∂pairs := by
  have hp := pairing_integrable hg hγ hk
  have he : divV (fun x => test k x • current γ g x) =
      fun v => W (divV (current γ g)) k v + ∫ w, pairing k γ g (v,w) := by
    funext v
    rw [div_smul (hd v) (test_diff k v), current_pairing hi]
    rfl
  have hz := div_integral_zero ((test_diff k).smul hd)
    (show Integrable (divV (fun x => test k x • current γ g x)) by
      rw [he]; exact hdiv.add hp.integral_prod_left)
    (weighted_current hg hγ hk hd)
  change (∫ v, divV (fun x => test k x • current γ g x) v) = 0 at hz
  rw [he, integral_add hdiv hp.integral_prod_left] at hz
  rw [(weak_integral hg hγ hk).2, integral_prod _ hp]
  exact eq_neg_of_add_eq_zero_left hz

/-- Weak Landau identity derived from the pointwise equation. -/
theorem weak_derivative {T t k γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : ∀ n ≤ 1, DecayOnStrips T f n) (hd' : DecayOnStrips T (timeD T f) 0)
    (ht : t ∈ Ioo 0 T) (hγ : -3 ≤ γ) (hk : 1 < k) :
    HasDerivAt (fun r => weightMoment (2*k) (f r)) (∫ u, weak k γ (f t) u ∂pairs) t := by
  obtain ⟨hi,h⟩ := moment_derivative hc (hd 0 (by norm_num)) hd' ht k
  have ha (v : V) := (pde_interior hc ht v).2
  rw [← weak_form (rapid_strips hc hd ht) hγ hk (fun v => (ha v).2.1)
    (fun v => (ha v).1) hi]
  exact h

end Fisher.LandauMoment
