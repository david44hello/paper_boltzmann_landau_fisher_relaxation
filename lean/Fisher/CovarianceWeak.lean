-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Covariance

/-- Distributional score identity, tested only on smooth functions with compact support. -/
def WeakScore (μ : Measure V) (U : V → V) : Prop :=
  ∀ (w : V) (φ : Density), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ v, ⟪U v, w⟫ * φ v ∂μ) = -(∫ v, (fderiv ℝ φ v) w ∂μ)

variable {μ : Measure V} {U : V → V}

private theorem scaled_integrable {b g : Density} (hb : Continuous b)
    (hc : HasCompactSupport b) (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun x => b (t • x) * g x) μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hb
  have ht : Continuous (fun x : V => b (t • x)) :=
    hb.comp (show Continuous (fun x : V => t • x) by fun_prop)
  exact hg.bdd_mul ht.aestronglyMeasurable (Eventually.of_forall fun x => hC (t • x))

private theorem scaled_limit {b g : Density} (hb : Continuous b)
    (hc : HasCompactSupport b) (hg : Integrable g μ) :
    Tendsto (fun t : ℝ => ∫ x, b (t • x) * g x ∂μ) (𝓝[>] 0)
      (𝓝 (b 0 * ∫ x, g x ∂μ)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hb
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖g x‖)
    (Eventually.of_forall fun t => (scaled_integrable hb hc hg t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
    (hg.norm.const_mul C) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h0.smul (tendsto_const_nhds (x := x)))
    exact (hb.continuousAt.tendsto.comp ht).mul tendsto_const_nhds

private theorem scaled_derivative {b φ : Density} (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x w : V) :
    fderiv ℝ (fun y => b (t • y) * φ y) x w =
      b (t • x) * fderiv ℝ φ x w + t * (fderiv ℝ b (t • x) w * φ x) := by
  let L : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V
  have hL : HasFDerivAt (fun y => b (t • y)) ((fderiv ℝ b (t • x)).comp L) x :=
    ((hb.differentiable (by simp) (t • x)).hasFDerivAt).comp x L.hasFDerivAt
  change fderiv ℝ ((fun y => b (t • y)) * φ) x w = _
  rw [(hL.mul (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
  change b (t • x) * fderiv ℝ φ x w + φ x * fderiv ℝ b (t • x) (t • w) = _
  rw [map_smul, smul_eq_mul]
  ring

/-- Radial cutoffs extend the weak identity to smooth tests for which the
test, its directional derivative and its product with the score are integrable. -/
theorem WeakScore.extend (h : WeakScore μ U) (w : V) {φ : Density} (hφ : ContDiff ℝ ∞ φ)
    (hi : Integrable φ μ) (hd : Integrable (fun x => fderiv ℝ φ x w) μ)
    (hu : Integrable (fun x => ⟪U x, w⟫ * φ x) μ) :
    (∫ x, ⟪U x, w⟫ * φ x ∂μ) = -(∫ x, fderiv ℝ φ x w ∂μ) := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hb0 : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
  let d : Density := fun x => fderiv ℝ b x w
  have hdc : Continuous d := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport d := b.hasCompactSupport.fderiv_apply ℝ w
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := scaled_limit b.continuous b.hasCompactSupport hu
  have hr := ((scaled_limit b.continuous b.hasCompactSupport hd).add
    (ht.mul (scaled_limit hdc hds hi))).neg
  simp only [hb0, one_mul, zero_mul, add_zero] at hl hr
  refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs : HasCompactSupport (fun x => b (t • x) * φ x) :=
    (b.hasCompactSupport.comp_smul (show t ≠ 0 from ne_of_gt ht)).mul_right
  have hbt : ContDiff ℝ ∞ (fun x : V => b (t • x)) :=
    hb.comp (show ContDiff ℝ ∞ (fun x : V => t • x) by fun_prop)
  have he := h w (fun x => b (t • x) * φ x) (hbt.mul hφ) hs
  simp only [scaled_derivative hb hφ] at he
  rw [integral_add (scaled_integrable b.continuous b.hasCompactSupport hd t)
    ((scaled_integrable hdc hds hi t).const_mul t), integral_const_mul] at he
  refine Eq.trans ?_ he
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The score moments follow from the distributional identity and second moments. -/
theorem WeakScore.score [IsProbabilityMeasure μ] (h : WeakScore μ U)
    (hu : MemLp U 2 μ) (hv : MemLp (fun v : V => v) 2 μ) : Score μ U := by
  have ui (i : Fin 3) : MemLp (fun x => U x i) 2 μ :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' hu
  have vi (i : Fin 3) : MemLp (fun x : V => x i) 2 μ :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' hv
  refine ⟨hu, fun i => ?_, fun i j => ?_⟩
  · have he := h.extend (EuclideanSpace.single i 1) (φ := fun _ => 1)
      contDiff_const (integrable_const _) (by simp) (by
        simpa [EuclideanSpace.inner_single_right] using (ui i).integrable (by norm_num))
    simpa [EuclideanSpace.inner_single_right] using he
  · let L : V →L[ℝ] ℝ := EuclideanSpace.proj j
    have he := h.extend (EuclideanSpace.single i 1) L.contDiff
      ((vi j).integrable (by norm_num)) (by simp [ContinuousLinearMap.fderiv]) (by
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
        exact (ui i).integrable_mul (vi j))
    simp only [L.fderiv] at he
    by_cases hij : i = j
    · subst j
      simpa [EuclideanSpace.inner_single_right, L, EuclideanSpace.single, PiLp.single_apply] using he
    · simpa [EuclideanSpace.inner_single_right, L, EuclideanSpace.single, PiLp.single_apply,
        hij, Ne.symm hij] using he

end Fisher.Covariance
