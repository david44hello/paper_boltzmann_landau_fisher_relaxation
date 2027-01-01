-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RoughInfoCompact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

variable {f g : Density} {F : ℕ → Density}

def momentum (f : Density) : V → V := fun v => f v • v

lemma energy_int (hf : Normalized f) : Integrable (energy f) :=
  .of_integral_ne_zero (by change (∫ v, ‖v‖ ^ 2 * f v) ≠ 0; rw [hf.energy]; norm_num)

lemma l1_tendsto {E : Type*} [NormedAddCommGroup E] {x : ℕ → V → E} {y : V → E}
    (hx : ∀ n, Integrable (x n)) (hy : Integrable y)
    (h : Tendsto (fun n => lpNorm (x n - y) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (x n - y) 1 volume) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  exact ht.congr fun n => ofReal_lpNorm (memLp_one_iff_integrable.mpr ((hx n).sub hy))

lemma l1_ae_subsequence (hn : ∀ n, Normalized (F n)) (hi : Integrable f)
    (h : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ v, Tendsto (fun n => F (k n) v) atTop (𝓝 (f v)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (l1_tendsto (fun n => integrable_normalized (hn n)) hi h)).exists_seq_tendsto_ae

/-- A bound on a nonnegative integral passes through pointwise convergence,
including integrability of the limit. -/
lemma l1_fatou {u : ℕ → Density} {g : Density} {M : ℝ} {μ : Measure V}
    (h : ∀ᵐ v ∂μ, Tendsto (fun n => u n v) atTop (𝓝 (g v)))
    (hg : AEStronglyMeasurable g μ) (hp : ∀ᵐ v ∂μ, 0 ≤ g v)
    (hu : ∀ n, Integrable (u n) μ) (hn : ∀ n, ∀ᵐ v ∂μ, 0 ≤ u n v)
    (hb : ∀ n, (∫ v, u n v ∂μ) ≤ M) :
    Integrable g μ ∧ (∫ v, g v ∂μ) ≤ M := by
  have he : eLpNorm g 1 μ ≤ ENNReal.ofReal M := by
    refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun n => (hu n).aestronglyMeasurable) hg h
    filter_upwards with n
    rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr (hu n)),
      lpNorm_one_eq_integral_norm (hu n).aestronglyMeasurable,
      integral_congr_ae ((hn n).mono fun _ hx => Real.norm_of_nonneg hx)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hm : MemLp g 1 μ := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)
  have hM := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  rw [← ofReal_lpNorm hm, lpNorm_one_eq_integral_norm hg,
    integral_congr_ae (hp.mono fun _ hx => Real.norm_of_nonneg hx),
    ENNReal.ofReal_le_ofReal_iff hM] at he
  exact ⟨memLp_one_iff_integrable.mp hm, he⟩

lemma limit_moments (hn : ∀ n, Normalized (F n)) (hi : Integrable f)
    (h : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    (∀ᵐ v, 0 ≤ f v) ∧ (∫ v, f v) = 1 ∧ Integrable (energy f) ∧
      (∫ v, energy f v) ≤ 3 := by
  obtain ⟨k, _, ht⟩ := l1_ae_subsequence hn hi h
  have hp : ∀ᵐ v, 0 ≤ f v := by
    filter_upwards [ht, ae_all_iff.mpr (fun n => (hn n).nonneg)] with v hv hx
    exact ge_of_tendsto hv (.of_forall fun n => hx (k n))
  have hv := l1_tendsto (fun n => integrable_normalized (hn n)) hi h
  refine ⟨hp, tendsto_nhds_unique
    (tendsto_integral_of_L1' f (.of_forall fun n => integrable_normalized (hn n)) hv)
    (tendsto_const_nhds.congr fun n => (hn n).mass.symm), ?_⟩
  exact l1_fatou (u := fun n => energy (F (k n)))
    (ht.mono fun v hx => hx.const_mul (‖v‖ ^ 2))
    ((continuous_id.norm.pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (hp.mono fun _ h' => mul_nonneg (sq_nonneg _) h')
    (fun n => energy_int (hn (k n)))
    (fun n => (hn (k n)).nonneg.mono fun _ hx => mul_nonneg (sq_nonneg _) hx)
    (fun n => (hn (k n)).energy.le)

/-- The Fisher bound survives even if energy escapes at infinity. The
loss in energy is subtracted from the available information budget.
When energy is preserved, the correction to the L³ estimate vanishes. -/
theorem of_integrable_limit {A : ℕ → V → V} {b : ℕ → ℝ} {Φ : ℝ}
    (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n)) (hi : Integrable f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    ∃ G : V → V, RootGrad f G ∧
      Integrable (fun v => ‖(2 : ℝ) • G v + Real.sqrt (f v) • v‖ ^ 2) ∧
      relativeInfo f G ≤ Φ ∧ relativeInfo f G + (3 - ∫ v, energy f v) ≤ Φ ∧
      MemLp f 3 volume ∧ lpNorm f 3 volume ≤ (1/4 : ℝ) * sobolevConstant ^ 2 *
        (3 + relativeInfo f G + (3 - ∫ v, energy f v)) := by
  obtain ⟨hp, hm, hj, he⟩ := limit_moments hn hi hl
  obtain ⟨hu, eu⟩ := root_norm hp hm
  have hr := roots_converge hn hp hm hl
  obtain ⟨G, _, _, _, hG, hb⟩ := gradient_compactness hn hg hu (fun _ hx => hr.mul hx) h ht
  have eq : (fun v => ‖drift (root f) v‖ ^ 2) =ᵐ[volume] energy f := by
    filter_upwards [root_sq hp] with v hv
    simp only [drift, energy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv, mul_comm]
  have hd : MemLp (drift (root f)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hu.aestronglyMeasurable.smul aestronglyMeasurable_id)).mpr (hj.congr eq.symm)
  have ho : MemLp (oscillator (root f) G) 2 volume := (hG.2.const_smul _).add hd
  have id := oscillator_identity (u := root f) hG.1 hu hG.2 hd
  rw [norm_two_sq hd, integral_congr_ae eq, eu,
      show lpNorm (oscillator (root f) G) 2 volume ^ 2 = relativeInfo f G from norm_two_sq ho] at id
  obtain ⟨mi, l3⟩ := l3_from_gradient hp hm hG
  refine ⟨G, hG, (memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).mp ho,
    by linarith, by linarith, mi, l3.trans_eq ?_⟩
  rw [id]
  ring

lemma limit_tail (hn : ∀ n, Normalized (F n)) (hi : Integrable f)
    (h : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    {S : Set V} {ε : ℝ} (hb : ∀ n, (∫ v in S, energy (F n) v) ≤ ε) :
    (∫ v in S, energy f v) ≤ ε := by
  obtain ⟨k, _, ht⟩ := l1_ae_subsequence hn hi h
  obtain ⟨hp, _, i, _⟩ := limit_moments hn hi h
  exact (l1_fatou (μ := volume.restrict S) (u := fun n => energy (F (k n)))
    (g := energy f) (ae_restrict_of_ae (ht.mono fun v hx => hx.const_mul (‖v‖ ^ 2)))
    i.aestronglyMeasurable.restrict
    (ae_restrict_of_ae (hp.mono fun _ hv => mul_nonneg (sq_nonneg _) hv))
    (fun n => (energy_int (hn (k n))).integrableOn)
    (fun n => ae_restrict_of_ae ((hn (k n)).nonneg.mono fun _ hx =>
      mul_nonneg (sq_nonneg _) hx)) (fun n => hb (k n))).2

lemma energy_distance (hf : Normalized f) (hi : Integrable g) (hg : ∀ᵐ v, 0 ≤ g v)
    (hj : Integrable (energy g)) {R ε : ℝ} (hR : 0 < R)
    (h₁ : (∫ v in (Metric.ball (0 : V) R)ᶜ, energy f v) ≤ ε)
    (h₂ : (∫ v in (Metric.ball (0 : V) R)ᶜ, energy g v) ≤ ε) :
    lpNorm (energy f - energy g) 1 volume ≤ R ^ 2 * lpNorm (f-g) 1 volume + 2 * ε := by
  let S := Metric.ball (0 : V) R
  have i := (energy_int hf).sub hj
  have j := (integrable_normalized hf).sub hi
  rw [lpNorm_one_eq_integral_norm i.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm j.aestronglyMeasurable,
    ← integral_add_compl (s := S) measurableSet_ball i.norm]
  refine add_le_add ?_ ?_
  · have m := j.norm.const_mul (R ^ 2)
    rw [← integral_const_mul]
    refine (integral_mono_ae i.norm.integrableOn m.integrableOn ?_).trans
      (setIntegral_le_integral m (.of_forall fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with x hx
    have hl : ‖x‖ < R := by simpa [S] using hx
    simp only [Pi.sub_apply, energy, ← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hl.le)
      (norm_nonneg _)
  · have m : Integrable (fun x => energy f x + energy g x) := (energy_int hf).add hj
    refine (integral_mono_ae i.norm.integrableOn m.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hf.nonneg, ae_restrict_of_ae hg] with x hx hy
      have hfx : 0 ≤ energy f x := mul_nonneg (sq_nonneg _) hx
      have hgx : 0 ≤ energy g x := mul_nonneg (sq_nonneg _) hy
      exact (norm_sub_le _ _).trans_eq (by rw [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx])
    · rw [integral_add (energy_int hf).integrableOn hj.integrableOn, two_mul]
      exact add_le_add h₁ h₂

lemma momentum_control (hi : Integrable f) (hj : Integrable (energy f)) :
    Integrable (momentum f) ∧ lpNorm (momentum f) 1 volume ≤
      lpNorm f 1 volume + lpNorm (energy f) 1 volume := by
  have h : Integrable (fun v => ‖f v‖ + ‖energy f v‖) := hi.norm.add hj.norm
  have hb (v : V) : ‖momentum f v‖ ≤ ‖f v‖ + ‖energy f v‖ := by
    rw [momentum, norm_smul, energy, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (norm_nonneg (f v)) (sq_nonneg (‖v‖ - 1)),
      mul_nonneg (norm_nonneg (f v)) (norm_nonneg v)]
  have hm : Integrable (momentum f) :=
    h.mono' (hi.aestronglyMeasurable.smul aestronglyMeasurable_id) (.of_forall hb)
  refine ⟨hm, ?_⟩
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hj.aestronglyMeasurable, ← integral_add hi.norm hj.norm]
  exact integral_mono hm.norm h hb

theorem normalized_of_weighted (hn : ∀ n, Normalized (F n)) (hi : Integrable f)
    (h : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (he : Tendsto (fun n => lpNorm (energy (F n) - energy f) 1 volume) atTop (𝓝 0)) :
    Normalized f := by
  obtain ⟨hp, hm, hj, _⟩ := limit_moments hn hi h
  have hq := (momentum_control hi hj).1
  have ht : Tendsto (fun n => lpNorm (momentum (F n) - momentum f) 1 volume)
      atTop (𝓝 0) := by
    have h0 := h.add he
    rw [zero_add] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => lpNorm_nonneg) (fun n => ?_)
    have eq : momentum (F n) - momentum f = momentum (F n - f) :=
      funext fun v => (sub_smul (F n v) (f v) v).symm
    have eq' : energy (F n) - energy f = energy (F n - f) :=
      funext fun v => (mul_sub (‖v‖ ^ 2) (F n v) (f v)).symm
    rw [eq, eq']
    exact (momentum_control ((integrable_normalized (hn n)).sub hi)
      (eq' ▸ (energy_int (hn n)).sub hj)).2
  have hmi : ∀ n, Integrable (momentum (F n)) := fun n => (hn n).meanInt
  have hei := fun n => energy_int (hn n)
  refine ⟨hp, hm, hq, ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_integral_of_L1' (momentum f) (.of_forall hmi)
      (l1_tendsto hmi hq ht)) (tendsto_const_nhds.congr fun n => (hn n).mean.symm)
  · exact tendsto_nhds_unique (tendsto_integral_of_L1' (energy f) (.of_forall hei)
      (l1_tendsto hei hj he)) (tendsto_const_nhds.congr fun n => (hn n).energy.symm)

/-- Uniform tail control of kinetic energy, including the second-moment endpoint. -/
def TightEnergy {T : Type*} (F : ℕ → T → Density) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n t,
    (∫ v in (Metric.ball (0 : V) R)ᶜ, energy (F n t) v) ≤ ε

theorem tight_of_moment {T : Type*} {U : ℕ → T → Density} {q M : ℝ} (hq : 2 < q)
    (hn : ∀ n t, Normalized (U n t))
    (hi : ∀ n t, Integrable (fun v => bracket v ^ q * U n t v))
    (hm : ∀ n t, weightMoment q (U n t) ≤ M) : TightEnergy U := by
  intro ε hε
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).mul_const M
  rw [zero_mul] at ht
  obtain ⟨R, hR, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (ge_mem_nhds hε))).exists
  refine ⟨R, hR, fun n t => ?_⟩
  let c := R ^ (-(q-2))
  have hc : 0 ≤ c := by unfold c; positivity
  have j := (hi n t).const_mul c
  refine (integral_mono_ae (energy_int (hn n t)).integrableOn j.integrableOn ?_).trans
    ((setIntegral_le_integral j ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae (hn n t).nonneg] with v hv hn'
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hv
    have hbr : ‖v‖ ≤ bracket v :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hpos := hR.trans_le (hv.trans hbr)
    have h1 : ‖v‖ ^ 2 ≤ c * bracket v ^ q := by
      rw [show c = (R ^ (q-2))⁻¹ from Real.rpow_neg hR.le _, le_inv_mul_iff₀ (by positivity)]
      calc
        _ ≤ bracket v ^ (q-2) * bracket v ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          exact mul_le_mul (Real.rpow_le_rpow hR.le (hv.trans hbr) (sub_pos.mpr hq).le)
            ((sq_le_sq₀ (norm_nonneg _) hpos.le).mpr hbr) (sq_nonneg _) (by positivity)
        _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]
    exact (mul_le_mul_of_nonneg_right h1 hn').trans_eq (mul_assoc _ _ _)
  · exact (hn n t).nonneg.mono fun v h' => mul_nonneg hc
      (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) h')
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hm n t) hc).trans hb

/-- Uniform L¹ convergence plus energy tightness preserves normalization and
upgrades convergence to the second-moment weight, uniformly over the index set. -/
theorem weighted_upgrade {T : Type*} {U : ℕ → T → Density} {u : T → LOne}
    (hn : ∀ n t, Normalized (U n t)) (he : TightEnergy U)
    (hl : TendstoUniformly (fun n t => asL1 (U n t) (integrable_normalized (hn n t))) u atTop) :
    (∀ t, Normalized (u t : Density)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
        lpNorm (energy (U n t) - energy (u t)) 1 volume < ε := by
  have ht (t : T) : Tendsto (fun n => lpNorm (U n t - (u t : Density)) 1 volume)
      atTop (𝓝 0) :=
    asL1_limit (fun n => integrable_normalized (hn n t)) (hl.tendsto_at t)
  have hε (ε : ℝ) (h : 0 < ε) : ∀ᶠ n in atTop, ∀ t,
      lpNorm (energy (U n t) - energy (u t)) 1 volume < ε := by
    obtain ⟨R, hR, hb⟩ := he (ε/4) (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.mp hl (ε / 2 / R ^ 2) (by positivity)]
      with n hs
    intro t
    have hi := L1.integrable_coeFn (u t)
    have hnt := fun n => hn n t
    obtain ⟨hp, _, hj, _⟩ := limit_moments hnt hi (ht t)
    have htail := limit_tail hnt hi (ht t) (fun n => hb n t)
    refine (energy_distance (hn n t) hi hp hj hR (hb n t) htail).trans_lt ?_
    have h0 : lpNorm (U n t - (u t : Density)) 1 volume < ε / 2 / R ^ 2 := by
      rw [← asL1_dist (integrable_normalized (hn n t)) hi, asL1, asL1, Lp.toLp_coeFn, dist_comm]
      exact hs t
    linarith [(lt_div_iff₀ (by positivity : 0 < R ^ 2)).mp h0]
  refine ⟨fun t => normalized_of_weighted (fun n => hn n t) (L1.integrable_coeFn _)
    (ht t) ?_, hε⟩
  exact tendsto_order.mpr ⟨fun _ ha => .of_forall fun _ => ha.trans_le lpNorm_nonneg,
    fun ε h => (hε ε h).mono fun _ hh => hh t⟩

end Fisher.RoughInfo
