-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauBasic
public import Fisher.RoughInfoCompact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment
open Set

/-- Local square integrability is sufficient at the Coulomb singularity. -/
lemma local_square {a : ℝ} (ha : -3 < a+a) :
    MemLp ((Metric.ball (0:V) 1).indicator (fun z : V => ‖z‖^a)) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    ((show Measurable (fun z : V => ‖z‖^a) by fun_prop).indicator
      measurableSet_ball).aestronglyMeasurable).mpr
  refine (local_kernel_integrable ha).congr (.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ Metric.ball (0:V) 1
  · rw [indicator_of_mem hz, indicator_of_mem hz, ← Real.rpow_mul_natCast (norm_nonneg _)]
    ring_nf
  · simp [indicator_of_notMem hz]

/-- A singular convolution against an L¹ ∩ L² density is integrable
against any L¹ factor for radial exponents from −1 to zero. -/
lemma singular_tensor {a : ℝ} (ha : -3 < a+a) (ha' : a ≤ 0)
    {D g : Density} (hD : Integrable D) (hg : Integrable g) (h2 : MemLp g 2 volume) :
    Integrable (fun p : V × V => ‖p.1-p.2‖^a * (D p.1 * g p.2)) pairs := by
  let k := (Metric.ball (0:V) 1).indicator (fun z : V => ‖z‖^a)
  have hk : Integrable (fun z => k z ^ 2) := (local_square ha).integrable_sq
  have hi : Integrable (fun p : V × V => ‖D p.1‖ * k (p.2 - p.1) ^ 2) pairs :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hD.norm.mul_prod hk)
  refine ((hD.norm.mul_prod (hg.norm.add h2.integrable_sq)).add hi).mono' ?_
    (.of_forall fun p => ?_)
  · exact (show Measurable (fun p : V × V => ‖p.1 - p.2‖^a) by fun_prop).aestronglyMeasurable.mul
      (hD.mul_prod hg).aestronglyMeasurable
  rcases p with ⟨v,w⟩
  change ‖‖v-w‖^a * (D v * g w)‖ ≤ ‖D v‖ * (‖g w‖ + g w ^ 2) + ‖D v‖ * k (w-v)^2
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
    mul_left_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hr : ‖v-w‖ < 1
  · have hx : w-v ∈ Metric.ball (0:V) 1 := by
      rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    unfold k
    rw [indicator_of_mem hx, norm_sub_rev w v, Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖v-w‖^a - |g w|), sq_abs (g w), abs_nonneg (g w)]
  · refine (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hr) ha')).trans ?_
    linarith [sq_nonneg (g w), sq_nonneg (k (w-v))]

variable {γ : ℝ} {f : Density} {G : V → V}

/-- For very soft potentials no decay beyond finite Fisher information
and normalization is needed, even for the limiting density. -/
theorem integrable_production (hγ : γ ∈ Icc (-3:ℝ) (-2)) (hf : Normalized f)
    (hg : RootGrad f G) :
    Integrable (fun p : V × V => 2 * ‖p.1-p.2‖^(γ+2) *
      ‖project (p.1-p.2) (pairGrad (root f) G p)‖ ^ 2) pairs := by
  have hu := (root_norm hf.nonneg hf.mass).1
  have h2 := (RoughInfo.l2_bound hf hg le_rfl).1.ae_eq (root_sq hf.nonneg).symm
  have hi := singular_tensor (by linarith [hγ.1] : -3 < (γ+2)+(γ+2)) (by linarith [hγ.2])
    hg.2.norm.integrable_sq hu.integrable_sq h2
  refine ((hi.add hi.swap).const_mul 4).mono' ?_ (.of_forall fun p => ?_)
  · have hproj := projected_measurable hu hg.2
    have hm : Measurable (fun p : V × V => 2 * ‖p.1 - p.2‖^(γ+2)) := by fun_prop
    exact hm.aestronglyMeasurable.mul (by
      simp_rw [sq]
      exact hproj.norm.mul hproj.norm)
  rcases p with ⟨v,w⟩
  change ‖2 * ‖v-w‖^(γ+2) * ‖project (v-w) (pairGrad (root f) G (v,w))‖ ^ 2‖ ≤
    4 * (‖v-w‖^(γ+2) * (‖G v‖^2 * root f w ^ 2) + ‖w-v‖^(γ+2) * (‖G w‖^2 * root f v ^ 2))
  rw [Real.norm_of_nonneg (by positivity), norm_sub_rev w v]
  have h := (norm_project_le (v-w) (pairGrad (root f) G (v,w))).trans
    (norm_sub_le (root f w • G v) (root f v • G w))
  rw [norm_smul, norm_smul] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hp := sq_nonneg (‖root f w‖ * ‖G v‖ - ‖root f v‖ * ‖G w‖)
  have hq := h'.trans (show (‖root f w‖ * ‖G v‖ + ‖root f v‖ * ‖G w‖) ^ 2 ≤
      2 * ((‖root f w‖ * ‖G v‖) ^ 2 + (‖root f v‖ * ‖G w‖) ^ 2) by linarith)
  simp only [mul_pow, Real.norm_eq_abs, sq_abs] at hq
  linarith only [mul_le_mul_of_nonneg_left hq
    (Real.rpow_nonneg (norm_nonneg (v-w)) (γ+2))]

theorem production_ne_top (hγ : γ ∈ Icc (-3:ℝ) (-2)) (hf : Normalized f)
    (hg : RootGrad f G) : production γ f G ≠ ⊤ := by
  unfold production
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_production hγ hf hg)
    (.of_forall fun p => by dsimp; positivity)]
  exact ENNReal.ofReal_ne_top

/-- A genuine finite relative Fisher integral controls the ordinary
gradient of the root by subtraction of the normalized drift. -/
theorem smooth_gradient_mem (hf : Normalized f)
    (hi : Integrable (fun v => ‖(2:ℝ) • gradient (root f) v + root f v • v‖ ^ 2)) :
    MemLp (gradient (root f)) 2 volume := by
  have hd := (drift_norm hf.nonneg hf.mass hf.energy).1
  have hm : MemLp (oscillator (root f) (gradient (root f))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (((gradient_measurable (root f)).aestronglyMeasurable.const_smul (2:ℝ)).add
        hd.aestronglyMeasurable)).mpr hi
  have h := (hm.sub hd).const_smul ((2:ℝ)⁻¹)
  rwa [oscillator, add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h

theorem score_integrable (hγ : γ ∈ Icc (-3:ℝ) (-2)) (hf : Normalized f)
    (hd : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (fun v => ‖(2:ℝ) • gradient (root f) v + root f v • v‖ ^ 2)) :
    Integrable (pair f (dissKernel γ f)) pairs := by
  have hg := smooth_rootGrad hd hp (smooth_gradient_mem hf hi)
  exact (integrable_production hγ hf hg).congr
    (.of_forall (smooth_integrand γ (hd.differentiable (by simp)) hp))

end Fisher.WeakLandau
