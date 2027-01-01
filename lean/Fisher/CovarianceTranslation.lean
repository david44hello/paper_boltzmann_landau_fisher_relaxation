-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace Pointwise
namespace Fisher.Covariance

variable {u φ : Density} {g : V → V}

/-- Pairing of a translated function with a fixed test function. -/
def pairing (u φ : Density) (w : V) (t : ℝ) : ℝ :=
  ∫ x : V, u (x + t • w) * φ x

theorem pairing_shift (u φ : Density) (w : V) (t : ℝ) :
    pairing u φ w t = ∫ x : V, u x * φ (x - t • w) := by
  rw [← integral_add_right_eq_self (fun x : V => u x * φ (x - t • w)) (t • w)]
  simp only [pairing, add_sub_cancel_right]

private theorem shift_test_int (hu : LocallyIntegrable u volume)
    (hc : Continuous φ) (hs : HasCompactSupport φ) (a : V) :
    Integrable (fun x => u x * φ (x - a)) := by
  have hi : Continuous (fun x : V => φ (x - a)) := hc.comp (continuous_id.sub continuous_const)
  exact hu.integrable_smul_right_of_hasCompactSupport hi (hs.comp_homeomorph (Homeomorph.subRight a))

private theorem shift_point_deriv (hφ : ContDiff ℝ ∞ φ) (x w : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x - s • w)) (-fderiv ℝ φ (x - t • w) w) t := by
  have h : HasDerivAt (fun s : ℝ => x - s • w) (-w) t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_sub x
  simpa only [Function.comp_def, map_neg] using
    ((hφ.differentiable (by simp) (x - t • w)).hasFDerivAt.comp_hasDerivAt t h)

/-- Differentiate a translated pairing by differentiating the compact test.
The dominating function is supported in the compact set swept out by the
test support over a bounded interval of translations. -/
theorem pairing_deriv_test (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (w : V) (t : ℝ) :
    HasDerivAt (pairing u φ w) (-(∫ x, u x * fderiv ℝ φ (x - t • w) w)) t := by
  let d : Density := fun x => fderiv ℝ φ x w
  have hd : Continuous d := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport d := hs.fderiv_apply ℝ w
  obtain ⟨C, hC⟩ := hds.exists_bound_of_continuous hd
  let I := Icc (t - 1) (t + 1)
  let K := tsupport φ + (fun r : ℝ => r • w) '' I
  have hK : IsCompact K :=
    (show IsCompact (tsupport φ) from hs).add (isCompact_Icc.image (by fun_prop))
  have hi : Integrable (K.indicator fun x => ‖u x‖ * C) := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact (hu.integrableOn_isCompact hK).norm.mul_const _
  have hneg : Integrable (fun x => u x * -d (x - t • w)) := by
    simp only [mul_neg]
    exact (shift_test_int hu hd hds (t • w)).neg
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure V)) (x₀ := t) (s := I)
    (F := fun r x => u x * φ (x - r • w)) (F' := fun r x => u x * -d (x - r • w))
    (bound := K.indicator fun x => ‖u x‖ * C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (shift_test_int hu hφ.continuous hs (r • w)).aestronglyMeasurable)
    (shift_test_int hu hφ.continuous hs (t • w)) hneg.aestronglyMeasurable
    (show ∀ᵐ x, ∀ r ∈ I, ‖u x * -d (x - r • w)‖ ≤ K.indicator (fun y => ‖u y‖ * C) x by
      refine Eventually.of_forall fun x r hr => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      · have hout : x - r • w ∉ tsupport φ := fun hm =>
          hx ⟨x - r • w, hm, r • w, ⟨r, hr, rfl⟩, sub_add_cancel _ _⟩
        simp [indicator_of_notMem hx, d, fderiv_of_notMem_tsupport ℝ hout])
    hi (Eventually.of_forall fun x r _ => (shift_point_deriv hφ x w r).const_mul (u x))
  have heq : pairing u φ w = fun r => ∫ x, u x * φ (x - r • w) := funext (pairing_shift u φ w)
  rw [heq]
  simpa only [d, mul_neg, integral_neg] using he.2

private theorem pairing_deriv_smooth (hg : WeakGrad u g)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (w : V) (t : ℝ) :
    HasDerivAt (pairing u φ w) (pairing (fun x => ⟪g x, w⟫) φ w t) t := by
  have ht : ContDiff ℝ ∞ (fun x : V => φ (x - t • w)) :=
    hφ.comp (show ContDiff ℝ ∞ (fun x : V => x - t • w) by fun_prop)
  have he := hg.2.2 w _ ht (hs.comp_homeomorph (Homeomorph.subRight (t • w)))
  simp only [fderiv_comp_sub] at he
  rw [pairing_shift, he]
  exact pairing_deriv_test hg.1 hφ hs w t

private abbrev H := Lp ℝ 2 (volume : Measure V)

private theorem pairing_inner (hu : MemLp u 2 volume) {ψ : H} (hψ : ψ =ᵐ[volume] φ)
    (w : V) (t : ℝ) :
    pairing u φ w t =
      ⟪Lp.compMeasurePreserving _ (measurePreserving_add_right volume (t • w)) (hu.toLp u), ψ⟫ := by
  rw [L2.inner_def, Lp.toLp_compMeasurePreserving]
  apply integral_congr_ae
  filter_upwards [(hu.comp_measurePreserving
    (measurePreserving_add_right volume (t • w))).coeFn_toLp, hψ] with x hx hψx
  rw [hx, hψx, Real.inner_apply]
  rfl

private theorem pairing_uniform (hu : MemLp u 2 volume) (hφ : MemLp φ 2 volume)
    {ψ : ℕ → H} {a : ℕ → Density} (ha : ∀ n, ψ n =ᵐ[volume] a n)
    (hψ : Tendsto ψ atTop (𝓝 (hφ.toLp φ))) (w : V) :
    TendstoUniformly (fun n => pairing u (a n) w) (pairing u φ w) atTop := by
  have ht : Tendsto (fun n => ‖hu.toLp u‖ * ‖hφ.toLp φ - ψ n‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖hu.toLp u‖)).mul
      (((tendsto_const_nhds (x := hφ.toLp φ)).sub hψ).norm)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_eq_norm, pairing_inner hu hφ.coeFn_toLp, pairing_inner hu (ha n), ← inner_sub_right]
  exact lt_of_le_of_lt (norm_inner_le_norm _ _) (by rw [Lp.norm_compMeasurePreserving]; exact hn)

/-- Translation against any square integrable test is differentiable in
each direction when the function has a square integrable weak gradient.
Smooth approximation is uniform in the translation parameter by Cauchy–Schwarz. -/
theorem pairing_deriv_weak (hg : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg₂ : MemLp g 2 volume) (hφ : MemLp φ 2 volume) (w : V) (t : ℝ) :
    HasDerivAt (pairing u φ w) (pairing (fun x => ⟪g x, w⟫) φ w t) t := by
  have hd : Dense {b : H | ∃ a : Density, b =ᵐ[volume] a ∧
      HasCompactSupport a ∧ ContDiff ℝ ∞ a} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  obtain ⟨ψ, hψ, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hφ.toLp φ))
  change ∀ n, ∃ a : Density, ψ n =ᵐ[volume] a ∧ HasCompactSupport a ∧ ContDiff ℝ ∞ a at hψ
  choose a ha hs hc using hψ
  exact hasDerivAt_of_tendstoUniformly
    (pairing_uniform (hg₂.inner_const (𝕜 := ℝ) w) hφ ha ht w)
    (Eventually.of_forall fun n => pairing_deriv_smooth hg (hc n) (hs n) w)
    (pairing_uniform hu hφ ha ht w).tendsto_at t

end Fisher.Covariance
