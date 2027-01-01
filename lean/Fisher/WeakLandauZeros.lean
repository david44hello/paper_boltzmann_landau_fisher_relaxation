-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauBasic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment

/-!
# The score at zeros

Testing the bounded primitives arctan(c u) / c detects only the zero
level of u as c tends to infinity. This identifies the score even when
the density vanishes on a set of positive measure.
-/

private lemma dominated_two {B : ℕ → V → V} {Z Y : V → V}
    (hz : MemLp Z 2 volume) (hm : ∀ n, AEStronglyMeasurable (B n) volume)
    (hb : ∀ n v, ‖B n v‖ ≤ ‖Z v‖) (hy : ∀ v, ‖Y v‖ ≤ ‖Z v‖)
    (ht : ∀ᵐ v, Tendsto (fun n => B n v) atTop (𝓝 (Y v))) :
    Converges₂ B Y := by
  have hB (n : ℕ) := hz.of_le (hm n) (.of_forall (hb n))
  have hY := hz.of_le (aestronglyMeasurable_of_tendsto_ae atTop hm ht) (.of_forall hy)
  have he : Tendsto (fun n => ∫ v, ‖(B n - Y) v‖ ^ 2) atTop
      (𝓝 (∫ _ : V, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => 4 * ‖Z v‖ ^ 2)
      (fun n => ((hB n).sub hY).norm.integrable_sq.aestronglyMeasurable)
      (hz.norm.integrable_sq.const_mul _) (fun n => .of_forall fun v => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply]
      have h := (norm_sub_le (B n v) (Y v)).trans (add_le_add (hb n v) (hy v))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · filter_upwards [ht] with v hv
      simpa using ((hv.sub_const (Y v)).norm.pow 2)
  refine ⟨hB,hY,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have e (n : ℕ) : ‖(hB n).toLp (B n) - hY.toLp Y‖ ^ 2 =
      ∫ v, ‖(B n - Y) v‖ ^ 2 := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm, norm_two_sq ((hB n).sub hY)]
  simp_rw [← e, integral_zero] at he
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

private def slope (c x : ℝ) : ℝ := 1 / (1 + (c*x)^2)

private lemma slope_bound (c x : ℝ) (w : V) : ‖slope c x • w‖ ≤ ‖w‖ := by
  have hp : 0 ≤ slope c x := by unfold slope; positivity
  rw [norm_smul, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _)))

private lemma slope_continuous (c : ℝ) : Continuous (slope c) :=
  continuous_const.div (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
    (fun x => by dsimp; positivity)

private lemma slope_limit (x : ℝ) :
    Tendsto (fun n : ℕ => slope n x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · simp [hx, slope]
  have h : Tendsto (fun n : ℕ => (n : ℝ)^2 * x^2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (sq_pos_of_ne_zero hx)
  simp only [slope, one_div, mul_pow, ite_eq_right hx]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left zero_le_one) h)

private lemma arctan_pairing {u b : Density} (hd : ContDiff ℝ ∞ u)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (w : V) (c : ℝ) :
    ‖c * ∫ v, ⟪gradient u v, slope c (u v) • b v • w⟫‖ ≤
      (Real.pi / 2) * ∫ v, ‖fderiv ℝ b v w‖ := by
  let f : Density := fun v => Real.arctan (c * u v)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul hd).arctan
  have hw : WeakGrad f (gradient f) :=
    weak_of_classical (hf.differentiable (by simp))
      ((InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv (by simp)))
      (fun v z => (inner_gradient_left ..).symm)
  have he (v : V) : c * ⟪gradient u v, slope c (u v) • b v • w⟫ =
      ⟪gradient f v, w⟫ * b v := by
    have h := (((hd.differentiable (by simp) v).hasFDerivAt.const_mul c).arctan).fderiv
    rw [real_inner_smul_right, real_inner_smul_right, inner_gradient_left, inner_gradient_left,
      show fderiv ℝ f v = _ from h]
    change c * (slope c (u v) * (b v * (fderiv ℝ u v w))) =
      slope c (u v) * (c * fderiv ℝ u v w) * b v
    ring
  rw [← integral_const_mul]
  simp_rw [he]
  rw [hw.2.2 w b hb hc, norm_neg, ← integral_const_mul]
  have hm : Continuous (fun v => fderiv ℝ b v w) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := hm.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w) (μ := volume)
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall fun v => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) (norm_nonneg _)

private lemma weak_arctan_pairing {u b : Density} {G : V → V}
    (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) (hw : WeakGrad u G)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (w : V) (c : ℝ) :
    ‖c * ∫ v, ⟪G v, slope c (u v) • b v • w⟫‖ ≤
      (Real.pi / 2) * ∫ v, ‖fderiv ℝ b v w‖ := by
  obtain ⟨φ, hd, _, h, k, _⟩ := smooth_approximation u G hw hu hg
  obtain ⟨j, hj, ht⟩ := h.measure.exists_seq_tendsto_ae
  let Z := fun v => b v • w
  have hz : MemLp Z 2 volume :=
    (hb.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have ht' : Converges₂ (fun i v => slope c (φ (j i) v) • Z v)
      (fun v => slope c (u v) • Z v) := by
    refine dominated_two hz (fun i =>
      (((slope_continuous c).comp (hd (j i)).continuous).aestronglyMeasurable.smul
        hz.aestronglyMeasurable)) (fun i v => slope_bound _ _ _) (fun v => slope_bound _ _ _) ?_
    filter_upwards [ht] with v hv
    exact ((slope_continuous c).continuousAt.tendsto.comp hv).smul tendsto_const_nhds
  have l := ((k.limit.comp hj.tendsto_atTop).inner (𝕜 := ℝ) ht'.limit).const_mul c
  simp only [Function.comp_apply, inner_toLp] at l
  exact le_of_tendsto l.norm (.of_forall fun i => arctan_pairing (hd (j i)) hb hc w c)

private def atZero (u : Density) (v : V) : ℝ := if u v = 0 then 1 else 0

private lemma zero_projection {u : Density} {G : V → V}
    (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    Converges₂ (fun (n : ℕ) v => slope n (u v) • G v) (atZero u • G) := by
  refine dominated_two hg (fun n =>
    ((slope_continuous n).comp_aestronglyMeasurable hu.aestronglyMeasurable).smul
      hg.aestronglyMeasurable) (fun i v => slope_bound _ _ _) (fun v => ?_) ?_
  · by_cases h : u v = 0 <;> simp [atZero, h]
  · exact .of_forall fun v => (slope_limit (u v)).smul tendsto_const_nhds

/-- The weak gradient of a real H¹ function vanishes almost everywhere
on its zero level. -/
theorem gradient_zero {u : Density} {G : V → V}
    (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) (hw : WeakGrad u G) :
    ∀ᵐ v, u v = 0 → G v = 0 := by
  have h := (zero_projection hu hg).mem.locallyIntegrable (by norm_num)
  suffices hs : ∀ᵐ v, (atZero u • G) v = 0 by
    filter_upwards [hs] with v hv hv'
    change atZero u v • G v = 0 at hv
    simpa [atZero, hv'] using hv
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero h
  intro b hb hc
  apply ext_inner_left ℝ
  intro w
  let Z := fun v => b v • w
  have hz : MemLp Z 2 volume :=
    (hb.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have l := (zero_projection hu hz).inner hg
  have e : Tendsto (fun n : ℕ => ‖∫ v, ⟪slope n (u v) • Z v, G v⟫‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat
        ((Real.pi / 2) * ∫ v, ‖fderiv ℝ b v w‖)) (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have eq (v : V) : ⟪slope n (u v) • Z v, G v⟫ = ⟪G v, slope n (u v) • Z v⟫ :=
      real_inner_comm ..
    rw [le_div_iff₀ hn', mul_comm]
    simp_rw [eq]
    have he := weak_arctan_pairing hu hg hw hb hc w n
    rwa [norm_mul, Real.norm_of_nonneg hn'.le] at he
  have hz' := norm_eq_zero.mp (tendsto_nhds_unique l.norm e)
  rw [inner_zero_right, ← integral_inner (h.integrable_smul_left_of_hasCompactSupport hb.continuous hc),
    ← hz']
  apply integral_congr_ae
  exact .of_forall fun v => by
    change ⟪w, b v • atZero u v • G v⟫ = ⟪atZero u v • b v • w, G v⟫
    simp only [real_inner_smul_right, real_inner_smul_left]
    ring

/-- The logarithmic gradient reconstructed from the square root. At a
zero of the root, real division by zero gives the value zero. -/
def weakScore (f : Density) (G : V → V) (v : V) : V := (2 / root f v) • G v

/-- Extended entropy production in terms of a one-particle score. -/
def scoreProduction (γ : ℝ) (f : Density) (B : V → V) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((1/2 : ℝ) * ‖p.1-p.2‖^(γ+2) *
    ‖project (p.1-p.2) (B p.1 - B p.2)‖^2 * (f p.1 * f p.2)) ∂pairs

variable {f : Density} {G : V → V}

lemma scaled_score (hf : Normalized f) (hg : RootGrad f G) :
    ∀ᵐ v, root f v • weakScore f G v = (2 : ℝ) • G v := by
  filter_upwards [gradient_zero (root_norm hf.nonneg hf.mass).1 hg.2 hg.1] with v hv
  unfold weakScore
  by_cases h : root f v = 0
  · simp [hv h]
  rw [← mul_smul, mul_div_cancel₀ _ h]

/-- Equality of the root and score formulas, with no positivity or
integrability condition on the score. -/
theorem production_eq_score (γ : ℝ) (hf : Normalized f) (hg : RootGrad f G) :
    production γ f G = scoreProduction γ f (weakScore f G) := by
  apply lintegral_congr_ae
  have he := (scaled_score hf hg).and (root_sq hf.nonneg)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hv hw
  have hs : (root f p.1 * root f p.2) • (weakScore f G p.1 - weakScore f G p.2) =
      (2 : ℝ) • pairGrad (root f) G p := by
    rw [smul_sub, mul_smul, mul_smul, hw.1, smul_comm (root f p.1) (root f p.2), hv.1]
    unfold pairGrad
    module
  have h := congrArg (fun x => ‖project (p.1 - p.2) x‖ ^ 2) hs
  simp only [project_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [hv.2, hw.2] at h
  apply congrArg ENNReal.ofReal
  linarith only [congrArg (fun x => ‖p.1-p.2‖^(γ+2) * x) h]

/-- Even if the real score integral is undefined, the smooth extended
integral agrees with the root formula. -/
theorem production_eq_smooth_score (γ : ℝ) (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    production γ f (gradient (root f)) = scoreProduction γ f (gradient (logD f)) := by
  apply lintegral_congr
  intro p
  exact congrArg ENNReal.ofReal (smooth_integrand γ hd hp p)

end Fisher.WeakLandau
