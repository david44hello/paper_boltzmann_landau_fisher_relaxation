-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RoughInfoLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

open scoped Convolution
open ContinuousLinearMap

variable {f : Density} {G : V → V}

/-- An L¹ bound on the actual weak gradient of the density. -/
theorem density_gradient_bound (hf : Normalized f) (hg : RootGrad f G) :
    lpNorm (densityGrad f G) 1 volume ≤ Real.sqrt (3 + relativeInfo f G) := by
  obtain ⟨hu, hm⟩ := root_norm hf.nonneg hf.mass
  refine (holder_smul hu (hg.2.const_smul (2 : ℝ))).trans ?_
  rw [hm, one_mul, lpNorm_const_smul]
  norm_num
  apply Real.le_sqrt_of_sq_le
  nlinarith [gradient_energy hf hg]

private lemma segment_bound (hd : ContDiff ℝ ∞ f) (x z : V) :
    ‖f (x - z) - f x‖ ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖gradient f (x - t • z)‖ * ‖z‖ := by
  let g : ℝ → ℝ := fun t => f (x - t • z)
  have h (t : ℝ) : HasDerivAt g (⟪gradient f (x - t • z), -z⟫) t := by
    have k := (hd.differentiable (by simp) (x - t • z)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const z).const_sub x)
    rw [inner_gradient_left]
    simpa only [one_smul] using! k
  have hg : Differentiable ℝ g := fun t => (h t).differentiableAt
  have hb : Continuous (fun t : ℝ => ‖gradient f (x - t • z)‖ * ‖z‖) :=
    ((Gaussian.grad_cont hd).comp (continuous_const.sub
      (continuous_id.smul continuous_const))).norm.mul continuous_const
  have e := norm_sub_le_integral_of_norm_deriv_le_of_le (f := g) zero_le_one
    hg.continuous.continuousOn hg.differentiableOn (by
      filter_upwards with t
      intro _
      rw [(h t).deriv]
      simpa only [norm_neg] using norm_inner_le_norm (𝕜 := ℝ) (gradient f (x - t • z)) (-z))
    (hb.intervalIntegrable 0 1)
  simpa only [g, one_smul, zero_smul, sub_zero, intervalIntegral.integral_of_le zero_le_one] using e

lemma smooth_translation_bound (hd : ContDiff ℝ ∞ f) (hf : Integrable f)
    (hg : Integrable (gradient f)) (z : V) :
    (∫ x, ‖f (x - z) - f x‖) ≤ (∫ x, ‖gradient f x‖) * ‖z‖ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsFiniteMeasure μ := by
    unfold μ
    exact isFiniteMeasure_restrict.mpr (by simp)
  let B := fun p : V × ℝ => ‖gradient f (p.1 - p.2 • z)‖ * ‖z‖
  have hc : Continuous B :=
    ((Gaussian.grad_cont hd).comp (continuous_fst.sub
      (continuous_snd.smul continuous_const))).norm.mul continuous_const
  have eq (t : ℝ) : (∫ x, B (x,t)) = (∫ x, ‖gradient f x‖) * ‖z‖ := by
    dsimp only [B]
    rw [integral_mul_const, integral_sub_right_eq_self (fun x => ‖gradient f x‖)]
  have hi : Integrable B (volume.prod μ) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨.of_forall fun t =>
      (hg.norm.comp_sub_right (t • z)).mul_const _, ?_⟩
    have hnon (x : V) (t : ℝ) : ‖B (x,t)‖ = B (x,t) :=
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simp_rw [hnon, eq]
    exact integrable_const _
  have hdiff : Integrable (fun x => f (x-z) - f x) := (hf.comp_sub_right z).sub hf
  refine (integral_mono hdiff.norm hi.integral_prod_left
    (fun x => segment_bound hd x z)).trans_eq ?_
  rw [← integral_prod B hi, integral_prod_symm B hi]
  simp_rw [eq]
  simp [μ, Measure.real]

lemma mollify_l1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : V → E} (hu : Integrable u) (k : ℕ) :
    Integrable (mollify u k) ∧ (∫ x, ‖mollify u k x‖) ≤ ∫ x, ‖u x‖ := by
  have i : Integrable (mollify u k) :=
    (bump k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hu
  have j : Integrable (mollify (fun x => ‖u x‖) k) :=
    (bump k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hu.norm
  refine ⟨i, (integral_mono i.norm j ?_).trans_eq ?_⟩
  · intro x
    change ‖mollify u k x‖ ≤ mollify (fun y => ‖u y‖) k x
    unfold mollify
    rw [convolution_def, convolution_def]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with t
    simp only [lsmul_apply, norm_smul, Real.norm_of_nonneg ((bump k).nonneg_normed t),
      smul_eq_mul]
  · unfold mollify
    rw [integral_convolution _ (bump k).integrable_normed hu.norm, (bump k).integral_normed,
      lsmul_apply, one_smul]

theorem translation_bound (hf : Normalized f) (hg : RootGrad f G) (z : V) :
    (∫ x, ‖f (x - z) - f x‖) ≤ Real.sqrt (3 + relativeInfo f G) * ‖z‖ := by
  have i := integrable_normalized hf
  obtain ⟨hw, j⟩ := square_gradient hf.nonneg hf.mass hg
  let u := fun n x => mollify f n (x-z) - mollify f n x
  have m (n : ℕ) : Integrable (u n) :=
    ((mollify_l1 i n).1.comp_sub_right z).sub (mollify_l1 i n).1
  have b := density_gradient_bound hf hg
  rw [lpNorm_one_eq_integral_norm j.aestronglyMeasurable] at b
  have h (n : ℕ) : (∫ x, ‖u n x‖) ≤ Real.sqrt (3 + relativeInfo f G) * ‖z‖ := by
    have hl := mollify_l1 j n
    rw [← gradient_mollify hw n] at hl
    exact (smooth_translation_bound (smooth_mollify i.locallyIntegrable n)
      (mollify_l1 i n).1 hl.1 z).trans
        (mul_le_mul_of_nonneg_right (hl.2.trans b) (norm_nonneg _))
  have ht := ae_mollify i.locallyIntegrable
  have ha : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (f (x-z) - f x)) := by
    have hz := (measurePreserving_sub_right volume z).quasiMeasurePreserving.tendsto_ae
    filter_upwards [ht, hz.eventually ht] with x hx hz
    exact hz.sub hx
  have hd : Integrable (fun x => f (x-z) - f x) := (i.comp_sub_right z).sub i
  rw [← lpNorm_one_eq_integral_norm hd.aestronglyMeasurable,
    ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_lpNorm (memLp_one_iff_integrable.mpr hd)]
  refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun n => (m n).aestronglyMeasurable)
    hd.aestronglyMeasurable ha
  filter_upwards with n
  rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr (m n)),
    lpNorm_one_eq_integral_norm (m n).aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal (h n)

private lemma mollify_error_integrable (hf : Integrable f) (k : ℕ) :
    Integrable (fun p : V × V => (bump k).normed volume p.2 *
      (f (p.1 - p.2) - f p.1)) := by
  have i : Integrable (fun p : V × V => (bump k).normed volume p.2 * f (p.1-p.2)) :=
    (bump k).integrable_normed.convolution_integrand (lsmul ℝ ℝ) hf
  have j : Integrable (fun p : V × V => (bump k).normed volume p.2 * f p.1) :=
    ((bump k).integrable_normed.mul_prod hf).swap
  simpa only [mul_sub, Pi.sub_def] using i.sub j

theorem mollify_error (hf : Normalized f) (hg : RootGrad f G) (k : ℕ) :
    (∫ x, ‖mollify f k x - f x‖) ≤
      Real.sqrt (3 + relativeInfo f G) * (bump k).rOut := by
  let ρ := (bump k).normed volume
  let C := Real.sqrt (3 + relativeInfo f G) * (bump k).rOut
  let B := fun p : V × V => ‖ρ p.2 * (f (p.1-p.2) - f p.1)‖
  have i := integrable_normalized hf
  have hi : Integrable B ((volume : Measure V).prod volume) :=
    (mollify_error_integrable i k).norm
  have hm : Integrable (fun x => mollify f k x - f x) := (mollify_l1 i k).1.sub i
  have hj : Integrable ρ := (bump k).integrable_normed
  have hn : ∫ t, ρ t = 1 := (bump k).integral_normed
  have h₁ (x : V) : ‖mollify f k x - f x‖ ≤ ∫ t, B (x,t) := by
    have h : Integrable (fun t => ρ t * f (x-t)) :=
      (bump k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        (bump k).continuous_normed i.locallyIntegrable x
    have he : mollify f k x - f x = ∫ t, ρ t * (f (x-t) - f x) := by
      simp_rw [mul_sub]
      rw [integral_sub h (hj.mul_const _), integral_mul_const, hn, one_mul]
      rfl
    rw [he]
    exact norm_integral_le_integral_norm _
  have h₂ (z : V) : (∫ x, B (x,z)) ≤ ρ z * C := by
    dsimp only [B]
    simp_rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ρ z from (bump k).nonneg_normed _),
      integral_const_mul]
    by_cases hz : ρ z = 0
    · simp [hz]
    have hz' : z ∈ Function.support ((bump k).normed volume) := hz
    rw [(bump k).support_normed_eq, Metric.mem_ball, dist_zero_right] at hz'
    exact mul_le_mul_of_nonneg_left ((translation_bound hf hg z).trans
      (mul_le_mul_of_nonneg_left hz'.le (Real.sqrt_nonneg _))) ((bump k).nonneg_normed _)
  refine (integral_mono hm.norm hi.integral_prod_left h₁).trans ?_
  rw [← integral_prod B hi, integral_prod_symm B hi]
  refine (integral_mono hi.integral_prod_right (hj.mul_const C) h₂).trans_eq ?_
  rw [integral_mul_const, hn, one_mul]

lemma tail_bound (hf : Normalized f) {r : ℝ} (hr : 0 < r) :
    (∫ v in (Metric.ball (0 : V) r⁻¹)ᶜ, ‖f v‖) ≤ 3 * r ^ 2 := by
  have hi : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    .of_integral_ne_zero (by rw [hf.energy]; norm_num)
  have hj := hi.mul_const (r ^ 2)
  refine (integral_mono_ae (integrable_normalized hf).norm.integrableOn
    hj.integrableOn ?_).trans ((setIntegral_le_integral hj ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hf.nonneg]
      with v hv h
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hv
    have h1 : 1 ≤ ‖v‖ * r := by
      simpa [hr.ne'] using mul_le_mul_of_nonneg_right hv hr.le
    have h2 := (sq_le_sq₀ zero_le_one (mul_nonneg (norm_nonneg _) hr.le)).mpr h1
    rw [mul_pow, one_pow] at h2
    rw [Real.norm_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_right h2 h]
  · exact hf.nonneg.mono fun v h => mul_nonneg (mul_nonneg (sq_nonneg _) h) (sq_nonneg _)
  · rw [integral_mul_const, hf.energy]

lemma density_comparison {g : Density} {H : V → V}
    (hf : Normalized f) (hg : Normalized g) (hF : RootGrad f G) (hG : RootGrad g H)
    {C : ℝ} (h1 : relativeInfo f G ≤ C) (h2 : relativeInfo g H ≤ C) (k : ℕ) :
    lpNorm (f - g) 1 volume ≤ 2 * Real.sqrt (3 + C) * (bump k).rOut +
      6 * (bump k).rOut ^ 2 + ∫ x in Metric.ball (0 : V) (bump k).rOut⁻¹,
        ‖mollify f k x - mollify g k x‖ := by
  let r := (bump k).rOut
  let S := Metric.ball (0 : V) r⁻¹
  have hr : 0 < r := (bump k).rOut_pos
  have i := integrable_normalized hf
  have j := integrable_normalized hg
  have i' := (mollify_l1 i k).1
  have j' := (mollify_l1 j k).1
  let a : Density := fun x => ‖mollify f k x - f x‖
  let b : Density := fun x => ‖mollify g k x - g x‖
  let d : Density := fun x => ‖mollify f k x - mollify g k x‖
  have ha : Integrable a := (i'.sub i).norm
  have hb : Integrable b := (j'.sub j).norm
  have hd : Integrable d := (i'.sub j').norm
  have ht : Integrable (fun x => a x + b x) := ha.add hb
  have hball : (∫ x in S, ‖(f-g) x‖) ≤ (∫ x, a x) + (∫ x, b x) + ∫ x in S, d x := by
    have le (x : V) : ‖(f-g) x‖ ≤ a x + b x + d x := by
      simp only [Pi.sub_apply, a, b, d]
      rw [norm_sub_rev (mollify f k x)]
      linarith [norm_sub_le_norm_sub_add_norm_sub (f x) (mollify f k x) (g x),
        norm_sub_le_norm_sub_add_norm_sub (mollify f k x) (mollify g k x) (g x)]
    have hs := integral_mono ((i.sub j).norm.integrableOn (s := S))
      (show Integrable (fun x => a x + b x + d x) (volume.restrict S) from
        ht.integrableOn.add hd.integrableOn) le
    rw [integral_add ht.integrableOn hd.integrableOn] at hs
    rw [← integral_add ha hb]
    exact hs.trans (add_le_add (setIntegral_le_integral ht
      (.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))) le_rfl)
  have htail : (∫ x in Sᶜ, ‖(f-g) x‖) ≤ 3 * r ^ 2 + 3 * r ^ 2 := by
    have hi : IntegrableOn (fun x => ‖f x‖ + ‖g x‖) Sᶜ :=
      i.norm.integrableOn.add j.norm.integrableOn
    refine (integral_mono (i.sub j).norm.integrableOn hi (fun x => norm_sub_le _ _)).trans ?_
    rw [integral_add i.norm.integrableOn j.norm.integrableOn]
    exact add_le_add (tail_bound hf hr) (tail_bound hg hr)
  have ha' : (∫ x, a x) ≤ Real.sqrt (3 + C) * r :=
    (mollify_error hf hF k).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (add_le_add le_rfl h1)) hr.le)
  have hb' : (∫ x, b x) ≤ Real.sqrt (3 + C) * r :=
    (mollify_error hg hG k).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (add_le_add le_rfl h2)) hr.le)
  rw [lpNorm_one_eq_integral_norm (i.sub j).aestronglyMeasurable,
    ← integral_add_compl (s := S) measurableSet_ball (i.sub j).norm]
  change _ ≤ 2 * Real.sqrt (3 + C) * r + 6 * r ^ 2 + ∫ x in S, d x
  linarith

lemma pairing_bound (hf : Normalized f) {φ : Density} (hφ : Continuous φ)
    {M : ℝ} (hm : ∀ v, ‖φ v‖ ≤ M) : ‖pairing f φ‖ ≤ M := by
  have i := integrable_normalized hf
  have j := i.bdd_mul hφ.aestronglyMeasurable (.of_forall hm)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae j.norm (i.const_mul M)
    ?_).trans_eq ?_)
  · filter_upwards [hf.nonneg] with v h
    rw [norm_mul, Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (hm v) h
  · rw [integral_const_mul, hf.mass, mul_one]

lemma mollify_pairing (f : Density) (k : ℕ) (x : V) :
    mollify f k x = pairing f (fun y => (bump k).normed volume (x-y)) :=
  convolution_eq_swap _

variable {F H : ℕ → Density}

/-- Smooth tests suffice for global L¹ comparison in a bounded Fisher sublevel. -/
theorem strong_of_tests {A B : ℕ → V → V} {C : ℝ}
    (hf : ∀ n, Normalized (F n)) (hg : ∀ n, Normalized (H n))
    (ha : ∀ n, RootGrad (F n) (A n)) (hb : ∀ n, RootGrad (H n) (B n))
    (h1 : ∀ n, relativeInfo (F n) (A n) ≤ C) (h2 : ∀ n, relativeInfo (H n) (B n) ≤ C)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (F n) φ - pairing (H n) φ) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (F n - H n) 1 volume) atTop (𝓝 0) := by
  have hs (k : ℕ) : Tendsto
      (fun n => ∫ x in Metric.ball (0 : V) (bump k).rOut⁻¹,
        ‖mollify (F n) k x - mollify (H n) k x‖) atTop (𝓝 0) := by
    let S := Metric.ball (0 : V) (bump k).rOut⁻¹
    let μ := (volume : Measure V).restrict S
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    let ρ := (bump k).normed volume
    have hd : ContDiff ℝ ∞ ρ := (bump k).contDiff_normed
    have hc : HasCompactSupport ρ := (bump k).hasCompactSupport_normed
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hd.continuous
    let D := fun n x => ‖mollify (F n) k x - mollify (H n) k x‖
    have hh : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ _x : V, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M + M) ?_
        (integrable_const _) ?_ ?_
      · intro n
        exact ((smooth_mollify (integrable_normalized (hf n)).locallyIntegrable k).continuous.sub
          (smooth_mollify (integrable_normalized (hg n)).locallyIntegrable k).continuous).norm
          |>.aestronglyMeasurable
      · intro n
        filter_upwards with x
        simp only [D, norm_norm, mollify_pairing]
        have hcont : Continuous (fun y => ρ (x-y)) := hd.continuous.comp
          (continuous_const.sub continuous_id)
        exact (norm_sub_le _ _).trans (add_le_add
          (pairing_bound (hf n) hcont (fun y => hM _))
          (pairing_bound (hg n) hcont (fun y => hM _)))
      · filter_upwards with x
        have h := ht (fun y => ρ (x-y)) (hd.comp (contDiff_const.sub contDiff_id))
          (hc.comp_homeomorph (Homeomorph.subLeft x))
        simp only [D, mollify_pairing]
        simpa only [norm_zero] using h.norm
    rw [integral_zero] at hh
    exact hh
  have hr : Tendsto (fun k => (bump k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall := (hr.const_mul (2 * Real.sqrt (3 + C))).add ((hr.pow 2).const_mul 6)
  norm_num only [mul_zero, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at hsmall
  apply tendsto_order.mpr
  refine ⟨fun _ h => .of_forall fun _ => h.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(hs k).eventually (gt_mem_nhds (sub_pos.mpr hk))] with n hn
  exact (density_comparison (hf n) (hg n) (ha n) (hb n) (h1 n) (h2 n) k).trans_lt
    (by linarith)

end Fisher.RoughInfo
