-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailTest
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

def tested (ψ g : Density) := ∫ v, ψ v * g v

def oneSide (ψ : Density) (γ : ℝ) (g : Density) (u : V × V) :=
  ⟪gradient ψ u.1, flux γ g u.1 u.2⟫

def weakTerm (ψ : Density) (γ : ℝ) (g : Density) (u : V × V) :=
  -(1/2:ℝ) * ⟪gradient ψ u.1 - gradient ψ u.2, flux γ g u.1 u.2⟫

/-- Weak Landau collision pairing with a scalar velocity test. -/
def collision (ψ : Density) (γ : ℝ) (g : Density) :=
  ∫ u, weakTerm ψ γ g u ∂pairs

theorem test_dominate {ψ : Density} {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C * s v) (g : Density) (v : V) :
    ‖ψ v * g v‖ ≤ C * ‖W g 1 v‖ := by
  have hx := s_pos v
  rw [norm_mul, W, Real.rpow_one, norm_mul, Real.norm_of_nonneg hx.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem test_integrable {ψ g : Density} {B : ℝ} (h : Test ψ B) (hi : FiniteWeights g) :
    Integrable (fun v => ψ v * g v) := by
  obtain ⟨C,_,hC,_⟩ := h.growth
  have h₀ : Integrable g := by simpa only [W_zero] using hi 0
  exact ((hi 1).norm.const_mul C).mono'
    (h.diff.continuous.aestronglyMeasurable.mul h₀.aestronglyMeasurable)
    (ae_of_all _ (test_dominate hC _))

theorem test_derivative {ψ : Density} {B T γ : ℝ} {f : Flow} (h : Test ψ B)
    (hc : Classical .landau γ T f) (hd : LiftRegularity T f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Integrable (fun v => ψ v * divV (current γ (f t)) v) ∧
    HasDerivAt (fun r => tested ψ (f r)) (tested ψ (divV (current γ (f t)))) t := by
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  obtain ⟨b,hb,hb'⟩ := exists_between ht.2
  obtain ⟨g,hg,hbnd⟩ := strip_bound (hd.2 0 (by norm_num)) ha (ha'.trans hb).le hb'.le 1
  obtain ⟨C,hC,hψ,_⟩ := h.growth
  rw [← timeD_eq_div hc ht]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => ψ v * f r v) (F' := fun r v => ψ v * timeD T f r v)
    (Icc_mem_nhds ha' hb) ?_ (test_integrable h (finiteWeights_of_strips hc
      (hd.1 0 (by norm_num)) ht)) ?_ (ae_of_all _ ?_) (hg.const_mul C) (ae_of_all _ ?_)
  · filter_upwards [Ioc_mem_nhds ht.1 ht.2] with r hr
    exact (h.diff.continuous.mul (hc.smooth r hr).continuous).aestronglyMeasurable
  · rw [timeD_eq_div hc ht]
    exact (h.diff.continuous.measurable.mul (div_measurable _)).aestronglyMeasurable
  · intro v r hr
    exact (test_dominate hψ _ _).trans (mul_le_mul_of_nonneg_left (hbnd v r hr) hC)
  · intro v r hr
    exact (pde_interior hc (show r ∈ Ioo 0 T from
      ⟨ha.trans_le hr.1,hr.2.trans_lt hb'⟩) v).1.const_mul _

theorem oneSide_integrable {ψ g : Density} {B γ : ℝ} (h : Test ψ B)
    (hg : Rapid g) (hγ : -3 ≤ γ) : Integrable (oneSide ψ γ g) pairs := by
  obtain ⟨C,_,_,hC⟩ := h.growth
  refine ((flux_integrable hg hγ (p := 1) zero_le_one).const_mul C).mono' ?_ (ae_of_all _ ?_)
  · exact (((gradient_measurable ψ).comp measurable_fst).inner
      (flux_measurable hg γ)).aestronglyMeasurable
  intro u
  rw [Real.rpow_one, ← mul_assoc, oneSide, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem weak_integral {ψ g : Density} {B γ : ℝ} (h : Test ψ B)
    (hg : Rapid g) (hγ : -3 ≤ γ) :
    Integrable (weakTerm ψ γ g) pairs ∧ collision ψ γ g = -(∫ u, oneSide ψ γ g u ∂pairs) := by
  have hp := oneSide_integrable h hg hγ
  have he : weakTerm ψ γ g = fun u =>
      -(1/2:ℝ) * (oneSide ψ γ g u + (oneSide ψ γ g ∘ Prod.swap) u) := by
    funext u
    simp only [weakTerm, oneSide, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, inner_sub_left]
    rw [flux_swap γ g u.1 u.2, inner_neg_right, sub_eq_add_neg]
  unfold collision
  rw [he]
  refine ⟨(hp.add hp.swap).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hp hp.swap]
  have hs : (∫ u, (oneSide ψ γ g ∘ Prod.swap) u ∂pairs) = ∫ u, oneSide ψ γ g u ∂pairs :=
    integral_prod_swap _
  rw [hs]
  ring

theorem current_integrable {ψ g : Density} {B γ : ℝ} (h : Test ψ B) (hg : Rapid g)
    (hγ : -3 ≤ γ) (hd : Differentiable ℝ (current γ g)) :
    Integrable (fun v => ‖v‖ * ‖ψ v • current γ g v‖) := by
  obtain ⟨C,hC,hψ,_⟩ := h.growth
  refine ((weighted_current hg hγ (show (1:ℝ) < 2 by norm_num) hd).const_mul C).mono'
    (continuous_norm.mul ((h.diff.continuous.smul hd.continuous).norm)).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro v
  have hx := s_pos v
  rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_smul, test, Real.rpow_two,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hh := (hψ v).trans (mul_le_mul_of_nonneg_left (by nlinarith [one_le_s v] :
    s v ≤ s v^2) hC)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (norm_nonneg v)
    (norm_nonneg (current γ g v)))]

/-- The weak collision pairing is the time derivative for every test of
bounded Hessian, with no compact support condition. -/
theorem weak_derivative {ψ : Density} {B T γ : ℝ} {f : Flow} (h : Test ψ B)
    (hc : Classical .landau γ T f) (hd : LiftRegularity T f) (hγ : -3 ≤ γ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => tested ψ (f r)) (collision ψ γ (f t)) t := by
  obtain ⟨hi,htest⟩ := test_derivative h hc hd ht
  have hg := rapid_strips hc (fun n hn => hd.1 n (by omega)) ht
  have hp := oneSide_integrable h hg hγ
  have ha (v : V) := (pde_interior hc ht v).2
  have hA : Differentiable ℝ (current γ (f t)) := fun v => (ha v).2.1
  have he : divV (fun v => ψ v • current γ (f t) v) =
      fun v => ψ v * divV (current γ (f t)) v + ∫ w, oneSide ψ γ (f t) (v,w) := by
    funext v
    rw [div_smul (hA v) (h.diff v)]
    congr 1
    unfold current
    rw [← (fderiv ℝ ψ v).integral_comp_comm (ha v).1]
    simp only [oneSide, inner_gradient_left]
  have hz := div_integral_zero (h.diff.smul hA)
    (show Integrable (divV (fun v => ψ v • current γ (f t) v)) by
      rw [he]; exact hi.add hp.integral_prod_left)
    (current_integrable h hg hγ hA)
  change (∫ v, divV (fun x => ψ x • current γ (f t) x) v) = 0 at hz
  rw [he, integral_add hi hp.integral_prod_left] at hz
  have hid : tested ψ (divV (current γ (f t))) = collision ψ γ (f t) := by
    rw [(weak_integral h hg hγ).2, integral_prod _ hp]
    exact eq_neg_of_add_eq_zero_left hz
  rwa [hid] at htest

end Fisher.LandauTail
