-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

theorem background_eq (v : V) : background v = (bracket v ^ 12)⁻¹ := by
  rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, bracket, Real.sq_sqrt (by positivity)]
  rfl

theorem bracket_pos (v : V) : 0 < bracket v := by unfold bracket; positivity

/-- Local comparability for the polynomial decay weight. -/
theorem background_local {v w : V} (hw : w ∈ Metric.closedBall v 1) :
    background w ≤ 3 ^ 6 * background v := by
  have hv : ‖v‖ ≤ 1 + ‖w‖ := by
    have h' : ‖v - w‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact hw
    linarith [norm_sub_norm_le v w]
  have h : 1 + ‖v‖ ^ 2 ≤ 3 * (1 + ‖w‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2, sq_nonneg (‖w‖ - 1)]
  have hs := pow_le_pow_left₀ (by positivity) h 6
  rw [mul_pow] at hs
  unfold background
  field_simp
  rwa [mul_comm _ ((1 + ‖w‖ ^ 2) ^ 6)] at hs

private theorem power_derivative (v : V) (k : ℕ) (hk : 0 < k) :
    HasFDerivAt (fun w : V => ((1 + ‖w‖ ^ 2) ^ k)⁻¹)
      (((-2 * k : ℝ) * ((1 + ‖v‖ ^ 2) ^ (k + 1))⁻¹) • innerSL ℝ v) v := by
  have h : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hd := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).pow k)
  have hi := (hasDerivAt_inv (show (1 + ‖v‖ ^ 2) ^ k ≠ 0 by positivity)).comp_hasFDerivAt v hd
  apply hi.congr_fderiv
  rw [nsmul_eq_mul, two_smul, ← two_smul ℝ, smul_smul, smul_smul, pow_succ]
  congr 1
  rw [show (1 + ‖v‖ ^ 2) ^ (k - 1) = (1 + ‖v‖ ^ 2) ^ k / (1 + ‖v‖ ^ 2) from
    by rw [eq_div_iff h.ne', ← pow_succ, Nat.sub_add_cancel hk]]
  field_simp
  ring

theorem background_fderiv (v : V) : fderiv ℝ background v =
    ((-12 : ℝ) * ((1 + ‖v‖ ^ 2) ^ 7)⁻¹) • innerSL ℝ v := by
  unfold background
  rw [(power_derivative v 6 (by decide)).fderiv]
  norm_num

theorem background_deriv_bound (v : V) : ‖fderiv ℝ background v‖ ≤ 12 * background v := by
  rw [background_fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < ((1 + ‖v‖ ^ 2) ^ 7)⁻¹), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  unfold background
  field_simp
  nlinarith [sq_nonneg (‖v‖ - 1)]

theorem background_hessian_bound (v : V) :
    ‖fderiv ℝ (fderiv ℝ background) v‖ ≤ 180 * background v := by
  let q := 1 + ‖v‖ ^ 2
  have hq : 0 < q := by unfold q; positivity
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
  have hd := ((power_derivative v 7 (by decide)).const_smul (-12 : ℝ)).smul B.hasFDerivAt
  have he : fderiv ℝ background = fun w : V =>
      ((-12 : ℝ) * ((1 + ‖w‖ ^ 2) ^ 7)⁻¹) • B w := funext background_fderiv
  rw [he]
  rw [show fderiv ℝ (fun w : V => ((-12 : ℝ) * ((1 + ‖w‖ ^ 2) ^ 7)⁻¹) • B w) v =
    ((-12 : ℝ) * (q ^ 7)⁻¹) • B +
      ((-12 : ℝ) • (((-2 * (7 : ℕ) : ℝ) * (q ^ (7+1))⁻¹) • B v)).smulRight (B v)
      from hd.fderiv]
  refine (norm_add_le (((-12 : ℝ) * (q ^ 7)⁻¹) • B) _).trans ?_
  have hb (a : ℝ) : ‖a • B‖ ≤ ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖a • B w‖ ≤ ‖a‖ * ‖w‖
    rw [norm_smul, show ‖B w‖ = ‖w‖ from innerSL_apply_norm ℝ w]
  refine (add_le_add_left (hb _) _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
    show ‖B v‖ = ‖v‖ from innerSL_apply_norm ℝ v]
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 12),
    abs_of_pos (by norm_num : (0:ℝ) < 2), Nat.cast_ofNat, abs_of_pos (by norm_num : (0:ℝ) < 7),
    abs_inv, abs_pow, abs_of_pos hq]
  change _ ≤ 180 * (q ^ 6)⁻¹
  rw [show (7 : ℕ) + 1 = 8 by decide]
  field_simp
  unfold q
  nlinarith [sq_nonneg (‖v‖ ^ 2)]

theorem strip_decay {T a c : ℝ} {f : Flow} {k : ℕ} (h : DecayOnStrips T f k)
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a c, ∀ v,
      ‖iteratedFDeriv ℝ k (f t) v‖ ≤ C * background v := by
  obtain ⟨C, hC⟩ := h a c ha hac hc 12
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, fun t ht v => ?_⟩
  rw [background_eq, ← div_eq_mul_inv, le_div_iff₀' (pow_pos (bracket_pos v) _)]
  exact (hC t ht v).trans (le_max_right _ _)

theorem smooth_fderiv {g : Density} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fderiv ℝ g) :=
  h.fderiv_right (by simp)

theorem regularize_hessian {g : Density} (hg : ContDiff ℝ ∞ g) (n : ℕ) (v : V) :
    fderiv ℝ (fderiv ℝ (regularize n g)) v =
      fderiv ℝ (fderiv ℝ g) v + ε n • fderiv ℝ (fderiv ℝ background) v := by
  rw [funext (regularize_fderiv (hg.differentiable (by simp)) n)]
  exact (((smooth_fderiv hg).differentiable (by simp) v).hasFDerivAt.add
    (((smooth_fderiv background_smooth).differentiable (by simp) v).hasFDerivAt.const_smul (ε n))).fderiv

/-- Uniform bounds used in the first variation and the spatial integrations by parts. -/
structure SpatialBounds (g : Density) (C : ℝ) : Prop where
  value : ∀ v, ‖g v‖ ≤ C * background v
  first : ∀ v, ‖fderiv ℝ g v‖ ≤ C * background v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ C * background v

theorem spatial_bounds {T a c : ℝ} {f : Flow}
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t)) (hreg : LiftRegularity T f)
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a c, ∀ n, SpatialBounds (regularize n (f t)) C := by
  obtain ⟨C₀, h₀, hf₀⟩ := strip_decay (hreg.1 0 (by decide)) ha hac hc
  obtain ⟨C₁, h₁, hf₁⟩ := strip_decay (hreg.1 1 (by decide)) ha hac hc
  obtain ⟨C₂, h₂, hf₂⟩ := strip_decay (hreg.1 2 (by decide)) ha hac hc
  simp only [norm_iteratedFDeriv_zero] at hf₀
  simp only [norm_iteratedFDeriv_one] at hf₁
  have h₂' (t) (ht : t ∈ Icc a c) (v : V) :
      ‖fderiv ℝ (fderiv ℝ (f t)) v‖ ≤ C₂ * background v := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hf₂ t ht v
  refine ⟨C₀ + C₁ + C₂ + 180, by positivity, fun t ht n => ?_⟩
  have hs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
      ‖x + ε n • y‖ ≤ ‖x‖ + ‖y‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (ε_pos n).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (ε_le n)
  constructor
  · intro v
    refine (hs (f t v) (background v)).trans ?_
    rw [Real.norm_of_nonneg (background_pos v).le]
    nlinarith [hf₀ t ht v, background_pos v, mul_pos h₁ (background_pos v),
      mul_pos h₂ (background_pos v)]
  · intro v
    rw [regularize_fderiv ((hf t ht).differentiable (by simp))]
    refine (hs _ _).trans ?_
    nlinarith [hf₁ t ht v, background_deriv_bound v, background_pos v,
      mul_pos h₀ (background_pos v), mul_pos h₂ (background_pos v)]
  · intro v
    rw [regularize_hessian (hf t ht)]
    refine (hs (fderiv ℝ (fderiv ℝ (f t)) v) _).trans ?_
    nlinarith [h₂' t ht v, background_hessian_bound v, mul_pos h₀ (background_pos v),
      mul_pos h₁ (background_pos v)]

/-- A local gradient estimate from positivity. The test displacement is
minus the gradient divided by twice the derivative bound. -/
theorem gradient_estimate {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    {v : V} {M : ℝ} (hM : 0 < M) (hd : ‖fderiv ℝ g v‖ ≤ M)
    (hdd : ∀ w ∈ Metric.closedBall v 1, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M) :
    ‖fderiv ℝ g v‖ ^ 2 ≤ 4 * M * g v := by
  let d := (2 * M)⁻¹
  let y := v - d • gradient g v
  have hd' : 0 < d := by unfold d; positivity
  have hy : y - v = -(d • gradient g v) := by unfold y; abel
  have hn : ‖gradient g v‖ = ‖fderiv ℝ g v‖ := LinearIsometryEquiv.norm_map _ _
  have hr : ‖y - v‖ = d * ‖fderiv ℝ g v‖ := by
    rw [hy, norm_neg, norm_smul, Real.norm_of_nonneg hd'.le, hn]
  have hsmall : ‖y - v‖ ≤ 1 := by
    rw [hr]
    unfold d
    field_simp
    linarith
  have hs := convex_closedBall v ‖y - v‖
  have hv := Metric.mem_closedBall_self (x := v) (norm_nonneg (y - v))
  have hy' : y ∈ Metric.closedBall v ‖y - v‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have hB (w) (hw : w ∈ Metric.closedBall v ‖y - v‖) :
      ‖fderiv ℝ g w - fderiv ℝ g v‖ ≤ M * ‖y - v‖ := by
    have hw' := Metric.closedBall_subset_closedBall hsmall hw
    refine ((convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (smooth_fderiv hg).differentiable (by simp) z) hdd
      (Metric.mem_closedBall_self zero_le_one) hw').trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact mul_le_mul_of_nonneg_left hw hM.le
  have h := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg.differentiable (by simp) z) hB hv hy'
  rw [Real.norm_eq_abs, hr, hy, map_neg, map_smul, smul_eq_mul, ← inner_gradient_left,
    real_inner_self_eq_norm_sq, hn] at h
  have hu := le_of_abs_le h
  unfold d at hu
  field_simp at hu
  nlinarith only [hu, mul_pos hM (hp y)]

theorem east_norm (i : Fin 3) : ‖east i‖ = 1 := by simp [east]

theorem score_formula {g : Density} (hg : Differentiable ℝ g) (hp : ∀ v, 0 < g v) (v : V) :
    ‖gradient (logD g) v‖ ^ 2 * g v = ‖fderiv ℝ g v‖ ^ 2 / g v := by
  have hv := hp v
  unfold gradient logD
  rw [LinearIsometryEquiv.norm_map, ((hg v).hasFDerivAt.log hv.ne').fderiv,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem SpatialBounds.lap {g : Density} {C : ℝ} (h : SpatialBounds g C) (v : V) :
    |euclideanLap g v| ≤ 3 * (C * background v) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : Fin 3) :
      |fderiv ℝ (fderiv ℝ g) v (east i) (east i)| ≤ C * background v := by
    have h₁ := (fderiv ℝ (fderiv ℝ g) v (east i)).le_opNorm (east i)
    have h₂ := (fderiv ℝ (fderiv ℝ g) v).le_opNorm (east i)
    rw [Real.norm_eq_abs, east_norm, mul_one] at h₁
    rw [east_norm, mul_one] at h₂
    exact h₁.trans (h₂.trans (h.second v))
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans (by simp)

theorem SpatialBounds.score {g : Density} {C : ℝ} (h : SpatialBounds g C) (hC : 0 < C)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) : ScoreBounds g (2922 * C) := by
  have he (v) : ‖fderiv ℝ g v‖ ^ 2 / g v ≤ 2916 * C * background v := by
    have hv := background_pos v
    have h₁ : ‖fderiv ℝ g v‖ ≤ 729 * C * background v :=
      (h.first v).trans (by nlinarith [mul_pos hC hv])
    have h₂ (w) (hw : w ∈ Metric.closedBall v 1) :
        ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ 729 * C * background v := by
      refine (h.second w).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left (background_local hw) hC.le]
    rw [div_le_iff₀ (hp v)]
    linarith only [gradient_estimate hg hp (by positivity) h₁ h₂]
  constructor
  · intro v
    rw [score_formula (hg.differentiable (by simp)) hp]
    nlinarith [he v, mul_pos hC (background_pos v)]
  · intro v
    have hv := hp v
    unfold firstVariation
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hv.le).trans ?_
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hv,
      abs_of_nonneg (by positivity : 0 ≤ ‖fderiv ℝ g v‖ ^ 2 / g v ^ 2), add_mul,
      div_mul_cancel₀ _ hv.ne', show ‖fderiv ℝ g v‖ ^ 2 / g v ^ 2 * g v =
        ‖fderiv ℝ g v‖ ^ 2 / g v by field_simp]
    linarith only [h.lap v, he v]

end Fisher.BoltzLift
