-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceScore
public import Fisher.CovariancePair
public import Fisher.CovarianceWeak
public import Fisher.CovarianceDensity
public import Fisher.CovarianceTranslation
public import Fisher.CovarianceRoot
public import Fisher.CovarianceEntropy
public import Fisher.CovarianceIntegrability
public import Fisher.CovarianceFrame

@[expose] public section
noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Covariance

/- To integrate a signed correction to a possibly infinite energy, add the
absolute value of the correction to both sides and cancel its finite mass. -/
private theorem integrate_correction {α : Type} [MeasurableSpace α] {ν : Measure α}
    {f g c : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hc : Integrable c ν) (hn : 0 ≤ ∫ x, c x ∂ν) (he : ∀ x, f x + c x = g x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂ν) + ENNReal.ofReal (∫ x, c x ∂ν) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  have hpos (x) : 0 ≤ c x + |c x| := neg_le_iff_add_nonneg'.mp (neg_le_abs _)
  have hi : Integrable (fun x => c x + |c x|) ν := hc.add hc.abs
  rw [← ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := ∫ x, |c x| ∂ν)),
    add_assoc, ← ENNReal.ofReal_add hn (integral_nonneg fun _ => abs_nonneg _),
    ← integral_add hc hc.abs, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hpos),
    ofReal_integral_eq_lintegral_ofReal hc.abs (Eventually.of_forall fun _ => abs_nonneg _),
    ← lintegral_add_right' _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← lintegral_add_right' _ hc.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_add (hf x) (hpos x), ← ENNReal.ofReal_add (hg x) (abs_nonneg _),
    ← add_assoc, he]

variable {μ : Measure V} [IsProbabilityMeasure μ] {θ : Fin 3 → ℝ} {U : V → V}

/-- The correction is finite even when neither diagonal integral is finite. -/
theorem dissipation_add_six (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) :
    dissipation μ U + ENNReal.ofReal 6 =
      ∫⁻ p, ENNReal.ofReal (diagonal U p) ∂μ.prod μ := by
  obtain ⟨hc, hv⟩ := cross_integral h s h₄
  have hc' : (∫ p, 2 * crossTerm U p ∂μ.prod μ) = 12 := by
    rw [integral_const_mul, hv]
    norm_num
  have hd (p : V × V) : 0 ≤ diagonal U p := sq_nonneg _
  have he := integrate_correction (ν := μ.prod μ)
    (f := fun p => ‖cross (p.1 - p.2) (U p.1 - U p.2)‖ ^ 2)
    (g := fun p => diagonal U p + diagonal U p.swap) (fun _ => sq_nonneg _)
    (fun p => add_nonneg (hd p) (hd p.swap)) (hc.const_mul 2)
    (by rw [hc']; norm_num) (pair_expansion U)
  simp only [hc', ENNReal.ofReal_add (hd _) (hd _)] at he
  rw [lintegral_add_left' (diagonal_measurable s),
    lintegral_prod_swap (fun p => ENNReal.ofReal (diagonal U p))] at he
  have hhalf : ENNReal.ofReal 6 = ENNReal.ofReal 12 / 2 := by
    rw [show (6 : ℝ) = 12 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [dissipation, hhalf, ← ENNReal.add_div, he, ENNReal.add_div, ENNReal.add_halves]

/-- Exact covariance decomposition, as an equality of extended nonnegative
reals including the case of infinite angular energy. -/
theorem dissipation_split (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) :
    dissipation μ U = angular μ U + ENNReal.ofReal (3 * defect θ) +
      ENNReal.ofReal (∫ v, weight θ (residual θ U v) ∂μ) := by
  have hn : 0 ≤ 3 * defect θ := mul_nonneg (by norm_num) (defect_nonneg h s)
  have hw : 0 ≤ ∫ v, weight θ (residual θ U v) ∂μ :=
    integral_nonneg fun _ => weight_nonneg h s _
  rw [← ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := 6)), dissipation_add_six h s h₄,
    diagonal_integral h s, weight_split h s, ENNReal.ofReal_add (add_nonneg hn hw) (by norm_num),
    ENNReal.ofReal_add hn hw, add_assoc, add_assoc, add_assoc]

/-- Any upper bound on the principal variances yields a coercivity estimate.
For the sharp directional factor use the largest principal variance. -/
theorem coercivity (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) {m : ℝ} (hm : ∀ i, θ i ≤ m) :
    ENNReal.ofReal ((3 - m) * relative μ U) ≤ dissipation μ U := by
  rw [dissipation_split h s h₄, add_assoc]
  refine (ENNReal.ofReal_le_ofReal (remainder_bound h s hm)).trans ?_
  exact ENNReal.ofReal_add_le.trans (le_add_self)

/-- Coercivity with the explicit constant once the spectral gap bound
from the Gaussian entropy estimate is supplied. -/
theorem entropy_coercivity (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) {m H : ℝ} (hm : ∀ i, θ i ≤ m)
    (gap : 2 / Real.sqrt 3 * Real.exp (-H) ≤ 3 - m) :
    ENNReal.ofReal (2 / Real.sqrt 3 * Real.exp (-H) * relative μ U) ≤ dissipation μ U := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (coercivity h s h₄ hm)
  exact mul_le_mul_of_nonneg_right gap (integral_nonneg fun _ => sq_nonneg _)

theorem dissipation_eq_top_iff (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) :
    dissipation μ U = ∞ ↔ angular μ U = ∞ := by
  simp only [dissipation_split h s h₄, ENNReal.add_eq_top, ENNReal.ofReal_ne_top, or_false]

variable {f : Density} {g : V → V}

theorem law_fourth (hf : Normalized f) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    Integrable (fun v : V => ‖v‖ ^ 4) (velocityLaw f) := by
  rw [integrable_law hf]
  simpa only [mul_comm] using h₄

/-- The product law gives precisely the density-weighted double integral. -/
theorem dissipation_density (hf : Normalized f) (U : V → V) :
    dissipation (velocityLaw f) U =
      (∫⁻ p : V × V, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        ENNReal.ofReal (‖cross (p.1 - p.2) (U p.1 - U p.2)‖ ^ 2)
          ∂(volume.prod volume)) / 2 := by
  have hm := (density_integrable hf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hp : AEMeasurable (fun p : V × V => ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2))
      (volume.prod volume) := hm.comp_fst.mul hm.comp_snd
  rw [dissipation, velocityLaw, prod_withDensity₀ hm hm,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hp (Eventually.of_forall fun p =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  rfl

private theorem principal_relative_info_eq (hf : Normalized f) (hg : RootGrad f g) (hp : Principal f) :
    relativeInfo f g = fisherInfo g - 3 := by
  have hz := root_gradient_zero hf hg
  rw [← relative_root hf hz, relative_eq (law_axes hf hp) (density_score hf hg),
    integral_law hf, integral_congr_ae (root_score_identity hf hz), integral_const_mul, fisherInfo]

/-- Exact Fisher and Maxwell–Landau decompositions of a normalized density
in principal axes. The only derivative is the weak gradient of the square root. -/
theorem principal_decomposition (hf : Normalized f) (hg : RootGrad f g)
    (hp : Principal f) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    let θ := variances f
    let μ := velocityLaw f
    let U := rootScore f g
    let W := residual θ U
    (∀ i, 0 < θ i) ∧
    (∀ i j, (∫ v, W v i * v j ∂μ) = 0) ∧
    relativeInfo f g = defect θ + (∫ v, ‖W v‖ ^ 2 ∂μ) ∧
    dissipation μ U = angular μ U + ENNReal.ofReal (3 * defect θ) +
      ENNReal.ofReal (∫ v, weight θ (W v) ∂μ) := by
  let _ := law_probability hf
  have h := law_axes hf hp
  have s := density_score hf hg
  exact ⟨variance_pos h s, residual_orthogonal h s,
    (relative_root hf (root_gradient_zero hf hg)).symm.trans (fisher_split h s),
    dissipation_split h s (law_fourth hf h₄)⟩

theorem principal_coercivity (hf : Normalized f) (hg : RootGrad f g)
    (hp : Principal f) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v))
    {m : ℝ} (hm : ∀ i, variances f i ≤ m) :
    ENNReal.ofReal ((3 - m) * relativeInfo f g) ≤
      dissipation (velocityLaw f) (rootScore f g) := by
  let _ := law_probability hf
  rw [← relative_root hf (root_gradient_zero hf hg)]
  exact coercivity (law_axes hf hp) (density_score hf hg) (law_fourth hf h₄) hm

theorem relative_info_eq (hf : Normalized f) (hg : RootGrad f g) :
    relativeInfo f g = fisherInfo g - 3 := by
  let R := principalFrame f
  have he := principal_relative_info_eq (frame_normalized R hf)
    (frame_root_gradient R hf hg) (principal_coordinates hf)
  rw [frame_relative, fisherInfo, ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
    at he
  simpa only [fieldInFrame, R.symm_apply_apply, R.norm_map, fisherInfo] using he

/-- Exact Fisher splitting in the original coordinates, without a fourth moment hypothesis. -/
theorem fisher_covariance (hf : Normalized f) (hg : RootGrad f g) :
    relativeInfo f g = defect (eigenvalues f) +
      ∫ v, ‖adjustedScore f g v‖ ^ 2 ∂velocityLaw f := by
  let R := principalFrame f
  have hf' := frame_normalized R hf
  have hg' := frame_root_gradient R hf hg
  have he := fisher_split (principal_axes hf) (density_score hf' hg')
  rw [relative_root hf' (root_gradient_zero hf' hg'), frame_relative,
    ← (frame_law R f).integral_comp R.toHomeomorph.measurableEmbedding] at he
  simpa only [R, residual_in_frame, LinearIsometryEquiv.norm_map] using he

/-- Exact Maxwell–Landau decomposition for a normalized density in any frame.
The angular term and the dissipation may both be infinite. -/
theorem covariance_decomposition (hf : Normalized f) (hg : RootGrad f g)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    let μ := velocityLaw f
    let U := rootScore f g
    let W := adjustedScore f g
    dissipation μ U = angular μ U + ENNReal.ofReal (3 * defect (eigenvalues f)) +
      ENNReal.ofReal (∫ v, ⟪(3 : ℝ) • W v - covarianceOperator μ (W v), W v⟫ ∂μ) := by
  let R := principalFrame f
  have hf' := frame_normalized R hf
  have hg' := frame_root_gradient R hf hg
  let _ := law_probability hf'
  have he := dissipation_split (principal_axes hf) (density_score hf' hg')
    (law_fourth hf' (frame_fourth R h₄))
  rw [frame_dissipation R hf, frame_angular,
    ← (frame_law R f).integral_comp R.toHomeomorph.measurableEmbedding] at he
  simpa only [R, residual_in_frame, weight_in_frame] using he

theorem covariance_determinant_bound (hf : Normalized f) (hg : RootGrad f g) :
    Real.exp (-2 * entropy f) ≤ eigenvalues f 0 * eigenvalues f 1 * eigenvalues f 2 := by
  have he := entropy_determinant (frame_normalized (principalFrame f) hf)
    (frame_root_gradient _ hf hg) (principal_coordinates hf)
  rwa [frame_entropy, principal_variances hf, Fin.prod_univ_three] at he

/-- Finiteness is equivalent to integrability of the angular energy, even
without the stronger weighted Fisher integrability condition. -/
theorem dissipation_finite_iff (hf : Normalized f) (hg : RootGrad f g)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    dissipation (velocityLaw f) (rootScore f g) ≠ ∞ ↔
      Integrable (fun v => ‖cross v (rootScore f g v)‖ ^ 2) (velocityLaw f) := by
  simp only [covariance_decomposition hf hg h₄, ne_eq, ENNReal.add_eq_top,
    ENNReal.ofReal_ne_top, or_false]
  exact angular_finite_iff (density_score hf hg)

theorem dissipation_finite (hf : Normalized f) (hg : RootGrad f g)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v))
    (hw : Integrable (fun v => ‖v‖ ^ 2 * ‖g v‖ ^ 2)) :
    dissipation (velocityLaw f) (rootScore f g) ≠ ∞ := by
  have hs := density_score hf hg
  rw [dissipation_finite_iff hf hg h₄, ← angular_finite_iff hs]
  apply angular_finite hs
  rw [integrable_law hf]
  refine (hw.const_mul 4).congr ?_
  filter_upwards [root_score_identity hf (root_gradient_zero hf hg)] with v hv
  calc
    _ = ‖v‖ ^ 2 * (4 * ‖g v‖ ^ 2) := by ring
    _ = _ := by rw [← hv]; ring

theorem directional_factor_pos (hf : Normalized f) (hg : RootGrad f g) :
    0 < 3 - eigenvalues f 2 := by
  linarith [eigenvalues_sum hf, eigenvalues_pos hf hg 0, eigenvalues_pos hf hg 1]

/-- Coercivity without an additive constant. Index two is the largest eigenvalue. -/
theorem covariance_coercivity (hf : Normalized f) (hg : RootGrad f g)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    ENNReal.ofReal ((3 - eigenvalues f 2) * relativeInfo f g) ≤
      dissipation (velocityLaw f) (rootScore f g) := by
  let R := principalFrame f
  have hm (i : Fin 3) : variances (inFrame R f) i ≤ eigenvalues f 2 := by
    rw [principal_variances hf]
    exact eigenvalues_monotone f (Fin.le_last i)
  have he := principal_coercivity (frame_normalized R hf) (frame_root_gradient R hf hg)
    (principal_coordinates hf) (frame_fourth R h₄) hm
  rwa [frame_relative, frame_dissipation R hf] at he

/-- The remaining scalar input compares the largest ordered eigenvalue with
the entropy factor. The determinant bound uses the same ordered eigenvalues. -/
theorem covariance_entropy_coercivity (hf : Normalized f) (hg : RootGrad f g)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v))
    (gap : 2 / Real.sqrt 3 * Real.exp (-entropy f) ≤ 3 - eigenvalues f 2) :
    ENNReal.ofReal (2 / Real.sqrt 3 * Real.exp (-entropy f) * relativeInfo f g) ≤
      dissipation (velocityLaw f) (rootScore f g) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (covariance_coercivity hf hg h₄)
  exact mul_le_mul_of_nonneg_right gap (integral_nonneg fun _ => sq_nonneg _)

end Fisher.Covariance
