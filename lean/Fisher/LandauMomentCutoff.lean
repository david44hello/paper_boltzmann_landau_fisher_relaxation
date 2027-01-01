-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentTangent
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauMoment

/-- Smooth approximation to the exterior region. In the regular case
only the diagonal is removed. The unit sphere belongs to the exterior. -/
def argument (γ : ℝ) (n : ℕ) (t : ℝ) :=
  if γ < -2 then ((n:ℝ)+2)*(t-1)+1 else ((n:ℝ)+2)*t-1

def exterior (γ : ℝ) (n : ℕ) (t : ℝ) := Real.smoothTransition (argument γ n t)

def radial (γ : ℝ) (n : ℕ) (t : ℝ) := exterior γ n t * t^(γ/2)

theorem argument_diff (γ : ℝ) (n : ℕ) : Differentiable ℝ (argument γ n) := by
  unfold argument
  split <;> fun_prop

theorem radial_diff (γ : ℝ) (n : ℕ) : Differentiable ℝ (radial γ n) := by
  intro t
  by_cases ht : t = 0
  · subst t
    have ha : argument γ n 0 < 0 := by unfold argument; split <;> linarith
    have he : radial γ n =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      filter_upwards [(argument_diff γ n).continuous.continuousAt.eventually (gt_mem_nhds ha)]
        with x hx
      exact (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hx.le) _)
    exact (differentiableAt_const _).congr_of_eventuallyEq he
  exact ((step_diff.comp (argument_diff γ n)) t).mul
    (differentiableAt_id.rpow_const (Or.inl ht))

def energyCut (n : ℕ) (w v : V) :=
  Real.smoothTransition ((n:ℝ) - (‖v‖^2 + ‖w‖^2))

def distanceCut (γ : ℝ) (n : ℕ) (w v : V) := radial γ n (‖v-w‖^2)

theorem energyCut_diff (n : ℕ) (w v : V) :
    HasFDerivAt (energyCut n w)
      (deriv Real.smoothTransition ((n:ℝ) - (‖v‖^2 + ‖w‖^2)) • (-(2 • innerSL ℝ v) : V →L[ℝ] ℝ)) v :=
  (step_diff _).hasDerivAt.comp_hasFDerivAt v
    (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.add_const (‖w‖^2)).const_sub (n:ℝ))

theorem energyCut_deriv (n : ℕ) (w v u : V) :
    fderiv ℝ (energyCut n w) v u =
      -2 * deriv Real.smoothTransition ((n:ℝ) - (‖v‖^2 + ‖w‖^2)) * ⟪v,u⟫ := by
  rw [(energyCut_diff n w v).fderiv]
  simp [innerSL_apply_apply]
  ring

theorem distanceCut_diff (γ : ℝ) (n : ℕ) (w : V) : Differentiable ℝ (distanceCut γ n w) :=
  (radial_diff γ n).comp ((shift_diff w).norm_sq ℝ)

/-- The cutoff gradient is normal to the Landau field. -/
theorem distanceCut_deriv (k γ : ℝ) (n : ℕ) (w v : V) :
    fderiv ℝ (distanceCut γ n w) v (field k w v) = 0 := by
  have h := (radial_diff γ n _).hasDerivAt.comp_hasFDerivAt v
    ((shift_diff w v).hasFDerivAt.norm_sq)
  unfold distanceCut
  erw [h.fderiv]
  simp [shift_deriv, innerSL_apply_apply]
  exact Or.inr (by rw [← inner_sub_left, field_normal])

def localized (k γ : ℝ) (n : ℕ) (g : Density) (w v : V) :=
  energyCut n w v • (distanceCut γ n w v • ((g v * g w) • field k w v))

def trace (k γ : ℝ) (n : ℕ) (g : Density) (u : V × V) :=
  divV (localized k γ n g u.2) u.1

theorem localized_diff {g : Density} (hg : Differentiable ℝ g)
    (k γ : ℝ) (n : ℕ) (w : V) : Differentiable ℝ (localized k γ n g w) :=
  (show Differentiable ℝ (energyCut n w) from
    fun v => (energyCut_diff n w v).differentiableAt).smul
      ((distanceCut_diff γ n w).smul ((hg.mul_const (g w)).smul (field_diff k w)))

theorem trace_formula {g : Density} (hg : Differentiable ℝ g) (k γ : ℝ) (n : ℕ) (v w : V) :
    trace k γ n g (v,w) =
      energyCut n w v * distanceCut γ n w v *
        ((g v * g w) * divV (field k w) v + ⟪gradient g v, field k w v⟫ * g w) -
      2 * deriv Real.smoothTransition ((n:ℝ) - (‖v‖^2 + ‖w‖^2)) *
        (distanceCut γ n w v * (g v * g w)) * ⟪v,field k w v⟫ := by
  have h := (hg.mul_const (g w)).smul (field_diff k w)
  have hd := distanceCut_diff γ n w
  change divV (localized k γ n g w) v = _
  unfold localized
  erw [div_smul ((hd.smul h) v) (energyCut_diff n w v).differentiableAt,
    div_smul (h v) (hd v), div_smul (field_diff k w v) (hg.mul_const (g w) v)]
  have hp : fderiv ℝ (fun x => g x * g w) v (field k w v) =
      ⟪gradient g v,field k w v⟫ * g w := by
    rw [inner_gradient_left, ((hg v).hasFDerivAt.mul_const (g w)).fderiv]
    exact mul_comm _ _
  have ha (a : V → ℝ) (b : V → V) : (a • b) v = a v • b v := rfl
  simp only [ha, energyCut_deriv, map_smul, smul_eq_mul,
    distanceCut_deriv, hp]
  ring

theorem trace_continuous {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (k γ : ℝ) (n : ℕ) :
    Continuous (trace k γ n g) := by
  have hgc : Continuous (fun v : V => g v) := hg.continuous
  have hgg : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hg.continuous_fderiv (by simp))
  have hc : Continuous (fun u : V × V => energyCut n u.2 u.1) := by
    unfold energyCut
    exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hr : Continuous (fun u : V × V => distanceCut γ n u.2 u.1) := by
    unfold distanceCut
    exact (radial_diff γ n).continuous.comp (by fun_prop)
  have hd := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  have hA : Continuous (fun u : V × V => amplitude k u.2 u.1) :=
    continuous_const.mul (((test_diff (k-1)).continuous.comp continuous_fst).sub
      ((test_diff (k-1)).continuous.comp continuous_snd))
  have hb : Continuous (fun u : V × V => field k u.2 u.1) := by
    unfold field
    apply hA.smul
    unfold tangent
    fun_prop
  have hD : Continuous (fun u : V × V => divV (field k u.2) u.1) := by
    have ht : Continuous (fun u : V × V => s u.1^(k-2)) :=
      (test_diff (k-2)).continuous.comp continuous_fst
    simp only [field_div, areaSq]
    fun_prop
  rw [show trace k γ n g = fun u : V × V => trace k γ n g (u.1,u.2) from rfl]
  simp only [trace_formula (hg.differentiable (by simp))]
  fun_prop

theorem trace_integrable {g : Density} (hg : ContDiff ℝ ∞ g) (k γ : ℝ) (n : ℕ) :
    Integrable (trace k γ n g) pairs := by
  change Integrable (trace k γ n g) (volume : Measure (V × V))
  refine (trace_continuous hg k γ n).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' ((isCompact_closedBall (0:V) (Real.sqrt n)).prod
      (isCompact_closedBall (0:V) (Real.sqrt n)))
        (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall) ?_)
  rintro ⟨v,w⟩ h
  have hh : (n:ℝ) - (‖v‖^2 + ‖w‖^2) < 0 := by
    by_contra! hh
    apply h
    simp only [mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖]),
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖])⟩
  rw [trace_formula (hg.differentiable (by simp))]
  simp [energyCut, Real.smoothTransition.zero_of_nonpos hh.le, step_deriv_zero (Or.inl hh)]

theorem trace_integral {g : Density} (hg : ContDiff ℝ ∞ g) (k γ : ℝ) (n : ℕ) :
    ∫ u, trace k γ n g u ∂pairs = 0 := by
  have hi := trace_integrable hg k γ n
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae] with w hw
  change Integrable (divV (localized k γ n g w)) at hw
  change ∫ v, divV (localized k γ n g w) v = 0
  refine div_integral_compact (A := localized k γ n g w)
    (localized_diff (hg.differentiable (by simp)) k γ n w)
    hw (Real.sqrt_nonneg n) ?_
  intro v hv
  have h : (n:ℝ) - (‖v‖^2 + ‖w‖^2) ≤ 0 := by
    nlinarith [(Real.sqrt_le_iff.mp hv).2, sq_nonneg ‖w‖]
  simp [localized, energyCut, Real.smoothTransition.zero_of_nonpos h]

def fraction (γ : ℝ) (n : ℕ) (u : V × V) :=
  energyCut n u.2 u.1 * exterior γ n (‖u.1-u.2‖^2)

theorem fraction_bounds (γ : ℝ) (n : ℕ) (u : V × V) :
    0 ≤ fraction γ n u ∧ fraction γ n u ≤ 1 := by
  unfold fraction energyCut exterior
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem trace_sum {g : Density} (hg : Differentiable ℝ g) (k γ : ℝ) (n : ℕ) (v w : V) :
    trace k γ n g (v,w) + trace k γ n g (w,v) =
      2 * fraction γ n (v,w) * (pair g (production k γ) (v,w) - weak k γ g (v,w)) := by
  have ha : ⟪w,field k v w⟫ = -⟪v,field k w v⟫ := by
    have h := field_normal k v w
    rw [inner_sub_left, sub_eq_zero] at h
    rw [field_swap k v w, inner_neg_right, h]
  have h₁ := transport_sum k γ g v w
  have h₂ := source_sum k γ g v w
  simp only [transport, source, norm_sub_rev w v] at h₁ h₂
  rw [trace_formula hg, trace_formula hg, ha]
  have he : energyCut n v w = energyCut n w v := by unfold energyCut; rw [add_comm]
  rw [he, add_comm (‖w‖^2) (‖v‖^2)]
  simp only [fraction, distanceCut, radial, norm_sub_rev w v, ← norm_pow_half]
  linear_combination (energyCut n w v * exterior γ n (‖v-w‖^2)) * h₁ +
    (energyCut n w v * exterior γ n (‖v-w‖^2)) * h₂

end Fisher.LandauMoment
