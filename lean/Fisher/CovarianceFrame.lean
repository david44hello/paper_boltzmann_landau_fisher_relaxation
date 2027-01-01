-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovariancePair
public import Fisher.CovarianceRoot

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Covariance

variable {f : Density} {g : V → V}

/-- Coordinates in an orthonormal frame, applied to a scalar field. -/
def inFrame (R : V ≃ₗᵢ[ℝ] V) (f : Density) : Density := fun x => f (R.symm x)

/-- A vector field expressed in the same frame as its argument. -/
def fieldInFrame (R : V ≃ₗᵢ[ℝ] V) (g : V → V) : V → V := fun x => R (g (R.symm x))

private theorem frame_embedding (R : V ≃ₗᵢ[ℝ] V) : MeasurableEmbedding R :=
  R.toHomeomorph.measurableEmbedding

theorem frame_law (R : V ≃ₗᵢ[ℝ] V) (f : Density) :
    MeasurePreserving R (velocityLaw f) (velocityLaw (inFrame R f)) := by
  refine ⟨R.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply R.continuous.measurable hs, velocityLaw, velocityLaw,
    withDensity_apply _ (R.continuous.measurable hs), withDensity_apply _ hs,
    ← R.measurePreserving.setLIntegral_comp_preimage_emb (frame_embedding R)
      (fun x => ENNReal.ofReal (inFrame R f x)) s]
  simp only [inFrame, R.symm_apply_apply]

theorem frame_normalized (R : V ≃ₗᵢ[ℝ] V) (hf : Normalized f) : Normalized (inFrame R f) := by
  have hmean (x : V) : inFrame R f x • x = R (f (R.symm x) • R.symm x) := by
    rw [map_smul, R.apply_symm_apply, inFrame]
  refine ⟨R.symm.measurePreserving.quasiMeasurePreserving.ae hf.nonneg, ?_, ?_, ?_, ?_⟩
  · exact (R.symm.measurePreserving.integral_comp (frame_embedding _) f).trans hf.mass
  · simp only [hmean]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (R.symm.measurePreserving.integrable_comp_of_integrable hf.meanInt)
  · rw [← R.measurePreserving.integral_comp (frame_embedding _)]
    simp only [hmean, R.symm_apply_apply]
    exact (R.toContinuousLinearEquiv.integral_comp_comm (fun x => f x • x)).trans
      (by rw [hf.mean, map_zero])
  · rw [← R.measurePreserving.integral_comp (frame_embedding _)]
    simpa only [R.norm_map, inFrame, R.symm_apply_apply] using hf.energy

theorem frame_root_gradient (R : V ≃ₗᵢ[ℝ] V) (hf : Normalized f) (hg : RootGrad f g) :
    RootGrad (inFrame R f) (fieldInFrame R g) := by
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h₂ : MemLp (fieldInFrame R g) 2 volume :=
    L.comp_memLp' (hg.2.comp_measurePreserving R.symm.measurePreserving)
  refine ⟨⟨(sqrt_square_integrable (frame_normalized R hf)).locallyIntegrable (by norm_num),
    h₂.locallyIntegrable (by norm_num), ?_⟩, h₂⟩
  intro w φ hφ hs
  have hd (v : V) : fderiv ℝ (φ ∘ L) v (R.symm w) = fderiv ℝ φ (R v) w := by
    rw [fderiv_comp v (hφ.differentiable (by simp) _) (L.differentiableAt),
      L.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ (R v) (R (R.symm w)) = _
    rw [R.apply_symm_apply]
  have he := hg.1.2.2 (R.symm w) (φ ∘ L) (hφ.comp L.contDiff)
    (hs.comp_homeomorph R.toHomeomorph)
  simp only [hd, Function.comp_apply] at he
  rw [← R.measurePreserving.integral_comp (frame_embedding _),
    ← R.measurePreserving.integral_comp (frame_embedding _) (fun v =>
      Real.sqrt (inFrame R f v) * fderiv ℝ φ v w)]
  simp only [fieldInFrame, inFrame, R.symm_apply_apply, R.inner_map_eq_flip]
  exact he

theorem frame_fourth (R : V ≃ₗᵢ[ℝ] V) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) :
    Integrable (fun v => ‖v‖ ^ 4 * inFrame R f v) := by
  simpa only [Function.comp_def, R.symm.norm_map, inFrame] using
    R.symm.measurePreserving.integrable_comp_of_integrable h₄

theorem frame_entropy (R : V ≃ₗᵢ[ℝ] V) (f : Density) : entropy (inFrame R f) = entropy f := by
  unfold entropy
  rw [← R.measurePreserving.integral_comp (frame_embedding _)]
  simp only [inFrame, R.symm_apply_apply, gauss, R.norm_map]

theorem frame_relative (R : V ≃ₗᵢ[ℝ] V) (f : Density) (g : V → V) :
    relativeInfo (inFrame R f) (fieldInFrame R g) = relativeInfo f g := by
  unfold relativeInfo
  rw [← R.measurePreserving.integral_comp (frame_embedding _)]
  simp only [fieldInFrame, inFrame, R.symm_apply_apply, ← map_smul, ← map_add, R.norm_map]

theorem frame_score (R : V ≃ₗᵢ[ℝ] V) (f : Density) (g : V → V) (x : V) :
    rootScore (inFrame R f) (fieldInFrame R g) (R x) = R (rootScore f g x) := by
  simp only [rootScore, inFrame, fieldInFrame, R.symm_apply_apply, map_smul]

theorem frame_angular (R : V ≃ₗᵢ[ℝ] V) (f : Density) (g : V → V) :
    angular (velocityLaw (inFrame R f)) (rootScore (inFrame R f) (fieldInFrame R g)) =
      angular (velocityLaw f) (rootScore f g) := by
  rw [angular, angular, ← (frame_law R f).lintegral_comp_emb (frame_embedding _)]
  simp only [frame_score, cross_norm_sq, R.norm_map, R.inner_map_map]

theorem frame_dissipation (R : V ≃ₗᵢ[ℝ] V) (hf : Normalized f) (g : V → V) :
    dissipation (velocityLaw (inFrame R f)) (rootScore (inFrame R f) (fieldInFrame R g)) =
      dissipation (velocityLaw f) (rootScore f g) := by
  let _ := law_probability hf
  have hp := (frame_law R f).prod (frame_law R f)
  rw [dissipation, dissipation, ← hp.lintegral_comp_emb
    ((frame_embedding R).prodMap (frame_embedding R))]
  congr 1
  refine lintegral_congr fun ⟨x, y⟩ => ?_
  simp only [Prod.map_apply, frame_score, ← map_sub, cross_norm_sq, R.norm_map, R.inner_map_map]

theorem velocity_dimension : Module.finrank ℝ V = 3 := by simp [V]

theorem covariance_symmetric (f : Density) :
    (covarianceOperator (velocityLaw f)).toLinearMap.IsSymmetric :=
  isPositive_covarianceOperator.isSymmetric

/-- Principal variances in increasing order, obtained from the spectral theorem. -/
def eigenvalues (f : Density) (i : Fin 3) : ℝ :=
  (covariance_symmetric f).eigenvalues velocity_dimension (Fin.rev i)

/-- Orthonormal principal directions ordered by increasing variance. -/
def principalBasis (f : Density) : OrthonormalBasis (Fin 3) ℝ V :=
  ((covariance_symmetric f).eigenvectorBasis velocity_dimension).reindex Fin.revPerm

def principalFrame (f : Density) : V ≃ₗᵢ[ℝ] V := (principalBasis f).repr

theorem eigenvalues_monotone (f : Density) : Monotone (eigenvalues f) :=
  ((covariance_symmetric f).eigenvalues_antitone velocity_dimension).comp Fin.rev_anti

theorem principal_direction (f : Density) (i : Fin 3) :
    covarianceOperator (velocityLaw f) (principalBasis f i) =
      eigenvalues f i • principalBasis f i := by
  simp only [principalBasis, OrthonormalBasis.reindex_apply]
  exact (covariance_symmetric f).apply_eigenvectorBasis velocity_dimension (Fin.rev i)

theorem principal_moment (hf : Normalized f) (i j : Fin 3) :
    (∫ x : V, x i * x j ∂velocityLaw (inFrame (principalFrame f) f)) =
      if i = j then eigenvalues f i else 0 := by
  rw [← (frame_law (principalFrame f) f).integral_comp (frame_embedding _)]
  have hm : MemLp id 2 (velocityLaw f) := law_second hf
  simp only [principalFrame, OrthonormalBasis.repr_apply_apply]
  rw [← covarianceOperator_inner hm, principal_direction, real_inner_smul_left]
  split
  · subst j
    rw [OrthonormalBasis.inner_eq_one, mul_one]
  · rename_i hij
    rw [OrthonormalBasis.inner_eq_zero _ hij, mul_zero]

theorem principal_coordinates (hf : Normalized f) :
    Principal (inFrame (principalFrame f) f) := by
  intro i j hij
  simpa [hij] using principal_moment hf i j

theorem principal_variances (hf : Normalized f) :
    variances (inFrame (principalFrame f) f) = eigenvalues f := by
  funext i
  simpa [variances, sq] using principal_moment hf i i

theorem principal_axes (hf : Normalized f) :
    Axes (velocityLaw (inFrame (principalFrame f) f)) (eigenvalues f) := by
  rw [← principal_variances hf]
  exact law_axes (frame_normalized _ hf) (principal_coordinates hf)

theorem eigenvalues_pos (hf : Normalized f) (hg : RootGrad f g) (i : Fin 3) :
    0 < eigenvalues f i :=
  variance_pos (principal_axes hf)
    (density_score (frame_normalized _ hf) (frame_root_gradient _ hf hg)) i

theorem eigenvalues_sum (hf : Normalized f) :
    eigenvalues f 0 + eigenvalues f 1 + eigenvalues f 2 = 3 := by
  simpa only [Fin.sum_univ_three] using (principal_axes hf).trace_eq

theorem covariance_det (f : Density) :
    (covarianceOperator (velocityLaw f)).toLinearMap.det =
      eigenvalues f 0 * eigenvalues f 1 * eigenvalues f 2 := by
  rw [(covariance_symmetric f).det_eq_prod_eigenvalues velocity_dimension]
  simp only [Fin.prod_univ_three, RCLike.ofReal_real_eq_id, id_eq]
  change eigenvalues f 2 * eigenvalues f 1 * eigenvalues f 0 = _
  ring

theorem covariance_diagonal (f : Density) (x : V) (i : Fin 3) :
    principalFrame f (covarianceOperator (velocityLaw f) x) i =
      eigenvalues f i * principalFrame f x i := by
  simp only [principalFrame, OrthonormalBasis.repr_apply_apply]
  have he := covariance_symmetric f (principalBasis f i) x
  change ⟪covarianceOperator (velocityLaw f) (principalBasis f i), x⟫ =
    ⟪principalBasis f i, covarianceOperator (velocityLaw f) x⟫ at he
  rw [← he, principal_direction, real_inner_smul_left]

theorem covariance_positive (hf : Normalized f) (hg : RootGrad f g) {x : V} (hx : x ≠ 0) :
    0 < ⟪covarianceOperator (velocityLaw f) x, x⟫ := by
  have hne : ∃ i, principalFrame f x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (principalFrame f).injective
    rw [map_zero]
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hne
  rw [← (principalFrame f).inner_map_map, PiLp.inner_apply]
  simp only [Real.inner_apply, covariance_diagonal, mul_assoc, ← sq]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (eigenvalues_pos hf hg j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (eigenvalues_pos hf hg i) (sq_pos_of_ne_zero hi)⟩

/-- Action of the inverse covariance, given in spectral coordinates. -/
def precision (f : Density) (x : V) : V :=
  (principalFrame f).symm (WithLp.toLp 2 fun i =>
    (eigenvalues f i)⁻¹ * principalFrame f x i)

theorem precision_coordinate (f : Density) (x : V) (i : Fin 3) :
    principalFrame f (precision f x) i = (eigenvalues f i)⁻¹ * principalFrame f x i := by
  rw [precision, LinearIsometryEquiv.apply_symm_apply]

theorem covariance_precision (hf : Normalized f) (hg : RootGrad f g) (x : V) :
    covarianceOperator (velocityLaw f) (precision f x) = x := by
  apply (principalFrame f).injective
  ext i
  rw [covariance_diagonal, precision_coordinate, mul_inv_cancel_left₀ (eigenvalues_pos hf hg i).ne']

theorem precision_covariance (hf : Normalized f) (hg : RootGrad f g) (x : V) :
    precision f (covarianceOperator (velocityLaw f) x) = x := by
  apply (principalFrame f).injective
  ext i
  rw [precision_coordinate, covariance_diagonal, inv_mul_cancel_left₀ (eigenvalues_pos hf hg i).ne']

/-- The inverse covariance as a linear operator. -/
def precisionMap (f : Density) : V →ₗ[ℝ] V where
  toFun := precision f
  map_add' x y := by
    apply (principalFrame f).injective
    ext i
    simp only [map_add, PiLp.add_apply, precision_coordinate, mul_add]
  map_smul' c x := by
    apply (principalFrame f).injective
    ext i
    simp only [map_smul, PiLp.smul_apply, precision_coordinate, smul_eq_mul, RingHom.id_apply]
    ring

theorem defect_trace (f : Density) :
    defect (eigenvalues f) = LinearMap.trace ℝ V (precisionMap f) - 3 := by
  rw [defect, LinearMap.trace_eq_sum_inner _ (principalBasis f)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← OrthonormalBasis.repr_apply_apply]
  change _ = principalFrame f (precision f (principalBasis f i)) i
  rw [precision_coordinate, principalFrame, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.inner_eq_one, mul_one]

/-- Score relative to the centered Gaussian with the same covariance. -/
def adjustedScore (f : Density) (g : V → V) (x : V) : V := rootScore f g x + precision f x

theorem adjusted_square (hf : Normalized f) (hg : RootGrad f g) :
    MemLp (adjustedScore f g) 2 (velocityLaw f) :=
  (density_score hf hg).square.add
    ((precisionMap f).toContinuousLinearMap.comp_memLp' (law_second hf))

theorem adjusted_centered (hf : Normalized f) (hg : RootGrad f g) :
    (∫ v, adjustedScore f g v ∂velocityLaw f) = 0 := by
  let _ := law_probability hf
  have hs := density_score hf hg
  have hi := hs.square.integrable (by norm_num)
  have hv := (law_second hf).integrable (by norm_num)
  have hv₀ : (∫ v, v ∂velocityLaw f) = 0 := by
    rw [velocityLaw, integral_withDensity_eq_integral_toReal_smul₀
      (density_integrable hf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← hf.mean]
    apply integral_congr_ae
    filter_upwards [hf.nonneg] with x hx
    rw [ENNReal.toReal_ofReal hx]
  have hU : (∫ v, rootScore f g v ∂velocityLaw f) = 0 := by
    ext i
    let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (L.integral_comp_comm hi).symm.trans (hs.centered i)
  let P := (precisionMap f).toContinuousLinearMap
  change (∫ v, rootScore f g v + P v ∂velocityLaw f) = 0
  rw [integral_add, hU, P.integral_comp_comm hv, hv₀, map_zero, zero_add]
  · exact hi
  · exact P.integrable_comp hv

theorem residual_in_frame (f : Density) (g : V → V) (x : V) :
    residual (eigenvalues f)
      (rootScore (inFrame (principalFrame f) f) (fieldInFrame (principalFrame f) g))
      (principalFrame f x) = principalFrame f (adjustedScore f g x) := by
  rw [adjustedScore, map_add]
  ext i
  simp only [residual, WithLp.ofLp_toLp, frame_score, PiLp.add_apply, precision_coordinate]

theorem weight_in_frame (f : Density) (u : V) :
    weight (eigenvalues f) (principalFrame f u) =
      ⟪(3 : ℝ) • u - covarianceOperator (velocityLaw f) u, u⟫ := by
  rw [← (principalFrame f).inner_map_map, map_sub, map_smul, PiLp.inner_apply, weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, covariance_diagonal]
  ring

theorem adjusted_weight_integrable (hf : Normalized f) (hg : RootGrad f g) :
    Integrable (fun v => ⟪(3 : ℝ) • adjustedScore f g v -
        covarianceOperator (velocityLaw f) (adjustedScore f g v), adjustedScore f g v⟫)
      (velocityLaw f) := by
  let R := principalFrame f
  have hu := R.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (adjusted_square hf hg)
  have hi (i : Fin 3) : MemLp (fun v => R (adjustedScore f g v) i) 2 (velocityLaw f) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' hu
  simpa only [R, weight_in_frame] using
    weight_integrable (F := fun v => R (adjustedScore f g v)) (eigenvalues f) hi

/-- Orthogonality of the adjusted score to every velocity component in
arbitrary directions. -/
theorem adjusted_orthogonal (hf : Normalized f) (hg : RootGrad f g) (x y : V) :
    (∫ v, ⟪adjustedScore f g v, x⟫ * ⟪y, v⟫ ∂velocityLaw f) = 0 := by
  let _ := law_probability hf
  have hv : MemLp id 2 (velocityLaw f) := law_second hf
  have hy : MemLp (fun v => ⟪y, v⟫) 2 (velocityLaw f) := hv.const_inner y
  have hx := (density_score hf hg).square.inner_const (𝕜 := ℝ) x
  let L : V →L[ℝ] ℝ := innerSL ℝ y
  have he := (weak_score_of_gradient hf (density_gradient hf hg)).extend x L.contDiff
    (hy.integrable (by norm_num)) (by simp [L.fderiv]) (hx.integrable_mul hy)
  simp only [L.fderiv, integral_const, probReal_univ, one_smul] at he
  have he' : (∫ v, ⟪rootScore f g v, x⟫ * ⟪y, v⟫ ∂velocityLaw f) = -⟪y, x⟫ := he
  have hs (v : V) : ⟪precision f v, x⟫ = ⟪precision f x, v⟫ := by
    have h := covariance_symmetric f (precision f v) (precision f x)
    simp only [ContinuousLinearMap.coe_coe, covariance_precision hf hg] at h
    rw [← h, real_inner_comm]
  simp only [adjustedScore, inner_add_left, hs, add_mul]
  rw [integral_add, he', ← covarianceOperator_inner hv, covariance_precision hf hg,
    real_inner_comm x y, neg_add_cancel]
  · exact hx.integrable_mul hy
  · exact (hv.const_inner (𝕜 := ℝ) (precision f x)).integrable_mul hy

end Fisher.Covariance
