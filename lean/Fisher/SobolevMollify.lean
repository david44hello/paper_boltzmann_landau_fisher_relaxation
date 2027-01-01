-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevBasic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

/-- Strong L² convergence with the representatives and membership proofs retained. -/
structure Converges₂ {E : Type*} [NormedAddCommGroup E] (F : ℕ → V → E) (u : V → E) :
    Prop where
  each : ∀ n, MemLp (F n) 2 volume
  mem : MemLp u 2 volume
  limit : Tendsto (fun n => (each n).toLp (F n)) atTop (𝓝 (mem.toLp u))

section Convergence
variable {E : Type*} [NormedAddCommGroup E] {F : ℕ → V → E} {u : V → E}

lemma Converges₂.norm (h : Converges₂ F u) :
    Tendsto (fun n => lpNorm (F n) 2 volume) atTop (𝓝 (lpNorm u 2 volume)) := by
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using h.limit.norm

lemma Converges₂.measure (h : Converges₂ F u) : TendstoInMeasure volume F atTop u :=
  (tendstoInMeasure_of_tendsto_Lp h.limit).congr (fun n => (h.each n).coeFn_toLp)
    h.mem.coeFn_toLp

variable [InnerProductSpace ℝ E]

lemma inner_toLp {a b : V → E} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    ⟪ha.toLp a, hb.toLp b⟫ = ∫ v, ⟪a v, b v⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with v h k
  simp only [h, k]

lemma Converges₂.inner (h : Converges₂ F u) {z : V → E} (hz : MemLp z 2 volume) :
    Tendsto (fun n => ∫ v, ⟪F n v, z v⟫) atTop (𝓝 (∫ v, ⟪u v, z v⟫)) := by
  simpa only [inner_toLp] using h.limit.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hz.toLp z))

lemma Converges₂.mul {φ : ℕ → Density} {a b : Density}
    (h : Converges₂ φ a) (hb : MemLp b 2 volume) :
    Tendsto (fun n => ∫ v, φ n v * b v) atTop (𝓝 (∫ v, a v * b v)) := by
  simpa only [Real.inner_apply, mul_comm] using h.inner hb

end Convergence

open scoped Convolution
open ContinuousLinearMap

section StrongConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : V → E} {F : ℕ → V → E}

omit [CompleteSpace E] in
/-- Almost everywhere convergence and contraction of L² norms imply strong
convergence by Fatou's lemma applied to the sums and the parallelogram law. -/
lemma converges₂_of_contraction (hm : ∀ n, MemLp (F n) 2 volume) (hu : MemLp u 2 volume)
    (ha : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (u v)))
    (hb : ∀ n, lpNorm (F n) 2 volume ≤ lpNorm u 2 volume) : Converges₂ F u := by
  let x := hu.toLp u
  let y := fun n => (hm n).toLp (F n)
  have hn (n : ℕ) : ‖y n‖ ≤ ‖x‖ := by
    simpa only [y, x, Lp.norm_toLp, toReal_eLpNorm] using hb n
  have nn (n : ℕ) : lpNorm (F n + u) 2 volume = ‖y n + x‖ :=
    (Lp.norm_toLp _ ((hm n).add hu)).symm
  have nx : lpNorm (u + u) 2 volume = 2 * ‖x‖ := by
    have he : lpNorm (u + u) 2 volume = ‖x + x‖ := (Lp.norm_toLp _ (hu.add hu)).symm
    rw [he, ← two_smul ℝ x, norm_smul]
    norm_num
  have hs : Tendsto (fun n => eLpNorm (F n + u) 2 volume) atTop
      (𝓝 (eLpNorm (u + u) 2 volume)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · apply Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n => ((hm n).add hu).aestronglyMeasurable) _ (hu.add hu).aestronglyMeasurable
      filter_upwards [ha] with v hv
      exact hv.add tendsto_const_nhds
    · apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards with n
      rw [← ofReal_lpNorm ((hm n).add hu), ← ofReal_lpNorm (hu.add hu)]
      apply ENNReal.ofReal_le_ofReal
      rw [nn, nx, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hn n) le_rfl)
  have ht : Tendsto (fun n => ‖y n + x‖) atTop (𝓝 (2 * ‖x‖)) := by
    have h := (ENNReal.tendsto_toReal (hu.add hu).eLpNorm_ne_top).comp hs
    simpa only [Function.comp_def, toReal_eLpNorm, nn, nx] using h
  have hl : Tendsto (fun n => ‖y n - x‖ ^ 2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => 4 * ‖x‖ ^ 2 - ‖y n + x‖ ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := 4 * ‖x‖ ^ 2)).sub (ht.pow 2)
      rw [show 4 * ‖x‖ ^ 2 - (2 * ‖x‖) ^ 2 = 0 by ring] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => sq_nonneg _) (fun n => ?_)
    linarith [parallelogram_law_with_norm ℝ (y n) x,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hn n)]
  refine ⟨hm, hu, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

/-- A normalized smooth bump of outer radius 1/(n+1). -/
def bump (n : ℕ) : ContDiffBump (0 : V) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

def mollify (u : V → E) (n : ℕ) : V → E :=
  (bump n).normed volume ⋆[lsmul ℝ ℝ, volume] u

omit [CompleteSpace E] in
lemma smooth_mollify (hu : LocallyIntegrable u volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollify u n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed hu

lemma ae_mollify (hu : LocallyIntegrable u volume) :
    ∀ᵐ v, Tendsto (fun n => mollify u n v) atTop (𝓝 (u v)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) _ _ hu
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards with n
    simp only [bump]
    linarith

lemma mollify_sq_le (hu : MemLp u 2 volume) (n : ℕ) (v : V) :
    ‖mollify u n v‖ ^ 2 ≤ mollify (fun x => ‖u x‖ ^ 2) n v := by
  let ρ := (bump n).normed volume
  let a := mollify u n v
  have hq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have i : Integrable (fun t => ρ t • u (v-t)) :=
    (bump n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (bump n).continuous_normed (hu.locallyIntegrable (by norm_num)) v
  have j : Integrable (fun t => ρ t * ‖u (v-t)‖ ^ 2) :=
    (bump n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (bump n).continuous_normed hq.locallyIntegrable v
  have k : Integrable ρ := (bump n).integrable_normed
  have h := integral_mono ((i.const_inner (𝕜 := ℝ) a).const_mul 2)
    ((k.mul_const (‖a‖ ^ 2)).add j) (by
      intro t
      change 2 * ⟪a, ρ t • u (v-t)⟫ ≤ ρ t * ‖a‖ ^ 2 + ρ t * ‖u (v-t)‖ ^ 2
      rw [real_inner_smul_right]
      have s := sq_nonneg ‖a - u (v-t)‖
      rw [norm_sub_sq_real] at s
      linarith [mul_nonneg (show 0 ≤ ρ t from (bump n).nonneg_normed t) s])
  rw [integral_const_mul, integral_inner i, integral_add' (k.mul_const _) j,
    integral_mul_const, show ∫ t, ρ t = 1 from (bump n).integral_normed] at h
  change 2 * ⟪a, a⟫ ≤ 1 * ‖a‖ ^ 2 + mollify (fun x => ‖u x‖ ^ 2) n v at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖a‖ ^ 2 ≤ _
  linarith

lemma mollify_contract (hu : MemLp u 2 volume) (n : ℕ) :
    MemLp (mollify u n) 2 volume ∧ lpNorm (mollify u n) 2 volume ≤ lpNorm u 2 volume := by
  have hq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hj : Integrable (mollify (fun x => ‖u x‖ ^ 2) n) :=
    (bump n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hq
  have hs := (smooth_mollify (hu.locallyIntegrable (by norm_num)) n).continuous
  have hi : Integrable (fun x => ‖mollify u n x‖ ^ 2) := by
    apply hj.mono' (hs.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖mollify u n x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact mollify_sq_le hu n x
  have hm := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr hi
  refine ⟨hm, le_of_sq_le_sq ?_ lpNorm_nonneg⟩
  rw [norm_two_sq hm, norm_two_sq hu]
  refine (integral_mono hi hj (mollify_sq_le hu n)).trans_eq ?_
  unfold mollify
  rw [integral_convolution _ (bump n).integrable_normed hq, (bump n).integral_normed,
    lsmul_apply, one_smul]

lemma converges₂_mollify (hu : MemLp u 2 volume) : Converges₂ (mollify u) u :=
  converges₂_of_contraction (fun n => (mollify_contract hu n).1) hu
    (ae_mollify (hu.locallyIntegrable (by norm_num))) (fun n => (mollify_contract hu n).2)

end StrongConvergence

/-- A weak derivative commutes with smoothing by a compactly supported kernel. -/
lemma gradient_mollify {u : Density} {A : V → V} (hw : WeakGrad u A) (n : ℕ) :
    gradient (mollify u n) = mollify A n := by
  let ρ := (bump n).normed volume
  have hd : ContDiff ℝ ∞ ρ := (bump n).contDiff_normed
  have hc : HasCompactSupport ρ := (bump n).hasCompactSupport_normed
  funext x
  apply ext_inner_left ℝ
  intro w
  let φ : Density := fun t => ρ (x-t)
  have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have d (t : V) : fderiv ℝ φ t w = -fderiv ℝ ρ (x-t) w := by
    have h := ((hd.differentiable (by simp) (x-t)).hasFDerivAt).comp t
      ((hasFDerivAt_id t).const_sub x)
    rw [show fderiv ℝ φ t = _ from h.fderiv]
    simp
  have hgrad := hw.2.2 w φ hφ hφc
  simp_rw [d, mul_neg, integral_neg, neg_neg] at hgrad
  have i : Integrable (fun t => ρ (x-t) • A t) :=
    (hc.convolutionExists_left (lsmul ℝ ℝ) hd.continuous hw.2.1 x).integrable_swap
  change ⟪w, gradient (ρ ⋆[lsmul ℝ ℝ, volume] u) x⟫ =
    ⟪w, (ρ ⋆[lsmul ℝ ℝ, volume] A) x⟫
  rw [real_inner_comm _ w, inner_gradient_left, ← convolution_flip (f := ρ) (g := u),
    (hc.hasFDerivAt_convolution_right _ hw.1 (hd.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hw.1 (hc.fderiv ℝ) (hd.continuous_fderiv (by simp)),
    convolution_def, convolution_eq_swap]
  change (∫ t, fderiv ℝ ρ (x-t) w * u t) = ⟪w, ∫ t, ρ (x-t) • A t⟫
  rw [← integral_inner i]
  simpa only [φ, real_inner_smul_right, real_inner_comm w, mul_comm] using hgrad.symm

end Fisher.Sobolev
