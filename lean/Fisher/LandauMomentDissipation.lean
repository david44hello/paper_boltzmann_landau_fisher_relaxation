-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentFisher
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

theorem norm_project_le (z u : V) : ‖project z u‖ ≤ ‖u‖ := by
  by_cases hz : z = 0
  · simp [hz, project, tanProj, normal]
  have hn : ‖normal z‖ = 1 := by
    unfold normal
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold project tanProj
  rw [norm_sub_sq_real, norm_smul, hn, Real.norm_eq_abs, mul_one, sq_abs, real_inner_smul_right]
  nlinarith [sq_nonneg ⟪u, normal z⟫]

theorem score_bound (g : Density) (v w : V) :
    ‖score g v w‖^2 ≤ 2 * (‖gradient (logD g) v‖^2 + ‖gradient (logD g) w‖^2) := by
  let a := gradient (logD g) v
  let b := gradient (logD g) w
  have h := (norm_project_le (v-w) (a-b)).trans (norm_sub_le a b)
  change ‖project (v-w) (a-b)‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2)
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem diss_measurable (g : Density) (γ : ℝ) :
    Measurable (fun u : V × V => dissKernel γ g u.1 u.2) := by
  have hs := score_measurable g
  unfold dissKernel
  fun_prop

/-- Integrability of the singularity includes the Coulomb case. -/
theorem local_kernel_integrable {a : ℝ} (ha : -3 < a) :
    Integrable ((Metric.ball (0:V) 1).indicator (fun z : V => ‖z‖^a)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  apply integrableOn_ball_of_norm_le_rpow (α := -a) (C := 1)
    (by norm_num [V]) (by norm_num [V]; linarith)
  · exact ae_of_all _ fun z => by
      rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · exact (show Measurable (fun z : V => ‖z‖^a) by fun_prop).aestronglyMeasurable

/-- A convolution estimate with an integrable first factor and a bounded,
integrable second factor. -/
theorem singular_prod_integrable {a : ℝ} (ha : -3 < a) (ha' : a ≤ 0)
    {F g : Density} (hF : Integrable F) (hg : Integrable g)
    (hp : ∀ v, 0 ≤ F v) (hq : ∀ v, 0 ≤ g v) {B : ℝ} (hb : ∀ v, g v ≤ B) :
    Integrable (fun u : V × V => ‖u.1-u.2‖^a * (F u.1 * g u.2)) pairs := by
  let H := (Metric.ball (0:V) 1).indicator (fun z : V => ‖z‖^a)
  have hi : Integrable H := local_kernel_integrable ha
  have hj : Integrable (fun u : V × V => F u.1 * H (u.2-u.1)) pairs :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hF.mul_prod hi)
  refine ((hF.mul_prod hg).add (hj.const_mul B)).mono' ?_ (ae_of_all _ ?_)
  · exact (show Measurable (fun u : V × V => ‖u.1-u.2‖^a) by fun_prop).aestronglyMeasurable.mul
      (hF.mul_prod hg).aestronglyMeasurable
  rintro ⟨v,w⟩
  have hv := hp v
  have hw := hq w
  change ‖‖v-w‖^a * (F v * g w)‖ ≤ F v * g w + B * (F v * H (w-v))
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hr : ‖v-w‖ < 1
  · have hwv : w-v ∈ Metric.ball (0:V) 1 := by
      rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    unfold H
    rw [indicator_of_mem hwv, norm_sub_rev w v]
    linarith only [mul_nonneg hv hw, mul_le_mul_of_nonneg_left (hb w)
      (show 0 ≤ ‖v-w‖^a * F v by positivity)]
  · have hwv : w-v ∉ Metric.ball (0:V) 1 := by
      rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    unfold H
    rw [indicator_of_notMem hwv, mul_zero, mul_zero, add_zero]
    exact mul_le_of_le_one_left (mul_nonneg hv hw)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hr) ha')

theorem dissipation_nonneg {g : Density} (hg : ∀ v, 0 ≤ g v) (γ : ℝ) :
    0 ≤ dissipation γ g :=
  integral_nonneg fun u => mul_nonneg (by unfold dissKernel; positivity)
    (mul_nonneg (hg u.1) (hg u.2))

theorem diss_dominate {g : Density} (hg : ∀ v, 0 ≤ g v) (γ : ℝ) (v w : V) :
    ‖pair g (dissKernel γ g) (v,w)‖ ≤
      ‖v-w‖^(γ+2) * (fisherDensity g v * g w) +
      ‖w-v‖^(γ+2) * (fisherDensity g w * g v) := by
  have hv := hg v
  have hw := hg w
  simp only [pair, dissKernel, fisherDensity]
  rw [norm_sub_rev w v, Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (score_bound g v w)
    (show 0 ≤ ‖v-w‖^(γ+2) * (g v * g w) by positivity)]

theorem reciprocal_integrable (C : ℝ) : Integrable (fun v => C / (s v)^2) := by
  have hint : Integrable (fun v : V => s v ^ (-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  refine (hint.const_mul C).congr (ae_of_all _ fun v => ?_)
  dsimp only
  rw [show -(4:ℝ)/2 = -2 by norm_num, Real.rpow_neg (s_pos v).le, Real.rpow_two, div_eq_mul_inv]

theorem diss_strip_bound {T a b γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (hd : ∀ n ≤ 2, DecayOnStrips T f n)
    (hγ : γ ∈ Ico (-3:ℝ) (-2)) :
    ∃ H : V × V → ℝ, Integrable H pairs ∧ ∀ t ∈ Icc a b, ∀ u,
      ‖pair (f t) (dissKernel γ (f t)) u‖ ≤ H u := by
  obtain ⟨K,hK,hF⟩ := fisher_decay hc ha hab hb (hd 1 (by norm_num)) (hd 2 le_rfl)
  obtain ⟨B,hB,hf⟩ := derivative_decay ha hab hb (hd 0 (by norm_num))
  have h := singular_prod_integrable (by linarith [hγ.1] : -3 < γ+2) (by linarith [hγ.2])
    (reciprocal_integrable K) (reciprocal_integrable B)
    (fun v => by positivity) (fun v => by positivity)
    (B := B) (fun v => div_le_self hB.le (one_le_pow₀ (one_le_s v)))
  refine ⟨_, h.add h.swap, fun t ht u => ?_⟩
  have hp := fun v => (hc.positive t ⟨ha.trans_le ht.1,ht.2.trans hb⟩ v).le
  have hm (v : V) : f t v ≤ B / s v^2 := by
    have hh := hf t ht v
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hp v)] at hh
    rw [le_div_iff₀ (pow_pos (s_pos v) _), mul_comm]
    exact hh
  have ht' (v w : V) : ‖v-w‖^(γ+2) * (fisherDensity (f t) v * f t w) ≤
      ‖v-w‖^(γ+2) * ((K / s v^2) * (B / s w^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hF t ht v) (hm w) (hp w)
      (by positivity)) (by positivity)
  exact (diss_dominate hp γ u.1 u.2).trans (add_le_add (ht' _ _) (ht' _ _))

theorem diss_integrable {T t γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (ht : t ∈ Ioo 0 T) (hd : ∀ n ≤ 2, DecayOnStrips T f n)
    (hγ : γ ∈ Ico (-3:ℝ) (-2)) :
    Integrable (pair (f t) (dissKernel γ (f t))) pairs := by
  obtain ⟨H,hH,h⟩ := diss_strip_bound hc ht.1 le_rfl ht.2.le hd hγ
  have hm := (hc.smooth t ⟨ht.1,ht.2.le⟩).continuous.measurable
  refine hH.mono' ?_ (ae_of_all _ (h t ⟨le_rfl,le_rfl⟩))
  exact ((diss_measurable (f t) γ).mul
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).aestronglyMeasurable

end Fisher.LandauMoment
