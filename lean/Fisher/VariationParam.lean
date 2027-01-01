-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def partialD (u : E × V → ℝ) (y : E) (z : Sphere) : E →L[ℝ] ℝ :=
  (fderiv ℝ u (y, (z : V))).comp (ContinuousLinearMap.inl ℝ E V)

omit [FiniteDimensional ℝ E] in
private theorem partialD_spec {u : E × V → ℝ} {y : E} {z : Sphere}
    (hu : ContDiffAt ℝ 1 u (y, (z : V))) :
    HasFDerivAt (fun t => u (t, (z : V))) (partialD u y z) y :=
  ((hu.differentiableAt (by simp)).hasFDerivAt).comp y (hasFDerivAt_prodMk_left y (z : V))

/-- A compact family of scalar integrands can be differentiated against an
arbitrary integrable weight, even when the weight is discontinuous. -/
private theorem parameter_integral {k : Sphere → ℝ} (hk : Integrable k surf)
    {u : E × V → ℝ} {a : E}
    (hu : ∀ᶠ y in 𝓝 a, ∀ z : Sphere, ContDiffAt ℝ 1 u (y, (z : V))) :
    ContDiffAt ℝ 1 (fun t => ∫ z : Sphere, u (t, (z : V)) * k z ∂surf) a ∧
    HasFDerivAt (fun t => ∫ z : Sphere, u (t, (z : V)) * k z ∂surf)
      (∫ z, k z • partialD u a z ∂surf) a ∧
    Integrable (fun z => k z • partialD u a z) surf := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let s := Metric.ball a r
  have ha : a ∈ s := Metric.mem_ball_self hr
  have hs : IsOpen s := Metric.isOpen_ball
  have hc (p : E × Sphere) (hp : p.1 ∈ Metric.closedBall a r) :
      ContinuousAt (fun q : E × Sphere => partialD u q.1 q.2) p := by
    have hv : Continuous (fun q : E × Sphere => (q.1, (q.2 : V))) := by fun_prop
    have hf : ContinuousAt (fun q : E × Sphere => fderiv ℝ u (q.1, (q.2 : V))) p :=
      ContinuousAt.comp (f := fun q : E × Sphere => (q.1, (q.2 : V)))
        ((h hp p.2).continuousAt_fderiv (by simp)) hv.continuousAt
    exact hf.clm_comp continuousAt_const
  have hK := (isCompact_closedBall a r).prod (isCompact_univ (X := Sphere))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : E × Sphere => partialD u q.1 q.2)
    (fun p hp => (hc p hp.1).continuousWithinAt)
  have hI (y : E) (hy : y ∈ s) :
      Integrable (fun z : Sphere => u (y, (z : V)) * k z) surf :=
    int_mul hk (continuous_iff_continuousAt.mpr fun z =>
      (h (Metric.ball_subset_closedBall hy) z).continuousAt.comp
        (f := fun v : Sphere => (y, (v : V)))
        (continuous_const.prodMk continuous_subtypeVal).continuousAt)
  have hJ (y : E) (hy : y ∈ s) :
      Integrable (fun z => k z • partialD u y z) surf :=
    int_smul hk (continuous_iff_continuousAt.mpr fun z =>
      (hc (y,z) (Metric.ball_subset_closedBall hy)).comp
        (continuous_const.prodMk continuous_id).continuousAt)
  have hb (z : Sphere) (y : E) (hy : y ∈ s) :
      ‖k z • partialD u y z‖ ≤ ‖k z‖ * C := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hC (y,z) ⟨Metric.ball_subset_closedBall hy, mem_univ _⟩) (norm_nonneg _)
  have hd (y : E) (hy : y ∈ s) :
      HasFDerivAt (fun t => ∫ z : Sphere, u (t, (z : V)) * k z ∂surf)
        (∫ z, k z • partialD u y z ∂surf) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun t (z : Sphere) => u (t, (z : V)) * k z)
      (F' := fun t z => k z • partialD u t z) (hs.mem_nhds hy)
      (eventually_of_mem (hs.mem_nhds hy) fun t ht => (hI t ht).aestronglyMeasurable)
      (hI y hy) (hJ y hy).aestronglyMeasurable (ae_of_all _ hb)
      (hk.norm.mul_const C) (ae_of_all _ fun z t ht => ?_)
    exact (partialD_spec (h (Metric.ball_subset_closedBall ht) z)).mul_const (k z)
  refine ⟨contDiffAt_one_iff.mpr ⟨_, s, hs.mem_nhds ha, ?_, hd⟩, hd a ha, hJ a ha⟩
  refine continuousOn_of_dominated (F := fun t z => k z • partialD u t z)
    (fun y hy => (hJ y hy).aestronglyMeasurable)
    (fun y hy => ae_of_all _ fun z => hb z y hy)
    (hk.norm.mul_const C) (ae_of_all _ fun z y hy => ?_)
  exact ((continuousAt_const (y := k z)).smul ((hc (y,z) (Metric.ball_subset_closedBall hy)).comp
    (f := fun t => (t, z)) (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt

theorem integral_smooth {k : Sphere → ℝ} (hk : Integrable k surf)
    {u : E × V → ℝ} {a : E}
    (hu : ∀ᶠ y in 𝓝 a, ∀ z : Sphere, ContDiffAt ℝ 1 u (y, (z : V))) :
    ContDiffAt ℝ 1 (fun t => ∫ z : Sphere, u (t, (z : V)) * k z ∂surf) a :=
  (parameter_integral hk hu).1

end

theorem integral_deriv {k : Sphere → ℝ} (hk : Integrable k surf)
    {u : ℝ × V → ℝ} {a : ℝ}
    (hu : ∀ᶠ y in 𝓝 a, ∀ z : Sphere, ContDiffAt ℝ 1 u (y, (z : V)))
    {D : Sphere → ℝ} (hd : ∀ z : Sphere, HasDerivAt (fun t => u (t, (z : V))) (D z) a) :
    HasDerivAt (fun t => ∫ z : Sphere, u (t, (z : V)) * k z ∂surf)
      (∫ z, D z * k z ∂surf) a := by
  obtain ⟨_, h, hi⟩ := parameter_integral hk hu
  convert h.hasDerivAt using 1
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards with z
  exact ((hd z).mul_const (k z)).unique
    ((partialD_spec (hu.self_of_nhds z)).mul_const (k z)).hasDerivAt

end Fisher.Variation
