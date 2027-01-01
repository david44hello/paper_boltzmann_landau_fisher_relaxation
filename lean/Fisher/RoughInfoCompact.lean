-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RoughInfoSpatial

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

def asL1 (f : Density) (hf : Integrable f) : LOne :=
  (memLp_one_iff_integrable.mpr hf).toLp f

variable {f g : Density} {F : ℕ → Density} {A : ℕ → V → V} {C : ℝ}

lemma asL1_dist (hf : Integrable f) (hg : Integrable g) :
    dist (asL1 f hf) (asL1 g hg) = lpNorm (f-g) 1 volume := by
  rw [dist_eq_norm]
  exact Lp.norm_toLp _ ((memLp_one_iff_integrable.mpr hf).sub (memLp_one_iff_integrable.mpr hg))

lemma asL1_limit {u : LOne} (hi : ∀ n, Integrable (F n))
    (h : Tendsto (fun n => asL1 (F n) (hi n)) atTop (𝓝 u)) :
    Tendsto (fun n => lpNorm (F n - (u : Density)) 1 volume) atTop (𝓝 0) := by
  have he : asL1 u (L1.integrable_coeFn u) = u := Lp.toLp_coeFn _ _
  refine (tendsto_iff_dist_tendsto_zero.mp h).congr (fun n => ?_)
  exact (congrArg (dist (asL1 (F n) (hi n))) he.symm).trans (asL1_dist _ _)

lemma pairing_continuous (hF : ∀ n, Integrable (F n)) (hf : Integrable f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    {φ : Density} (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (F n) φ) atTop (𝓝 (pairing f φ)) := by
  have hm := hd.memLp_top_of_hasCompactSupport hc volume
  have i (g : Density) (hi : Integrable g) : Integrable (fun v => φ v * g v) :=
    memLp_one_iff_integrable.mp (hm.mul (memLp_one_iff_integrable.mpr hi))
  have h := hl.const_mul (lpNorm φ ∞ volume)
  rw [mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => ?_)
  unfold pairing
  rw [← integral_sub (i _ (hF n)) (i _ hf)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have j : Integrable (φ • (F n - f)) := i _ ((hF n).sub hf)
  have b := holder_smul hm (memLp_one_iff_integrable.mpr ((hF n).sub hf)) (r := 1)
  rw [lpNorm_one_eq_integral_norm j.aestronglyMeasurable] at b
  exact b

lemma cauchy_of_pairings (hf : ∀ n, Normalized (F n)) (ha : ∀ n, RootGrad (F n) (A n))
    (hc : ∀ n, relativeInfo (F n) (A n) ≤ C)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ a : ℝ, Tendsto (fun n => pairing (F n) φ) atTop (𝓝 a)) :
    CauchySeq (fun n => asL1 (F n) (integrable_normalized (hf n))) := by
  rw [Metric.cauchySeq_iff']
  by_contra! h
  obtain ⟨ε, he, hs⟩ := h
  choose j hj hε using hs
  have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hl := strong_of_tests (F := F ∘ j) (H := F) (A := A ∘ j) (B := A)
    (fun n => hf (j n)) hf (fun n => ha (j n)) ha (fun n => hc (j n)) hc
    (fun φ hd hk => by
      obtain ⟨a, h⟩ := ht φ hd hk
      simpa only [sub_self, Function.comp_apply] using (h.comp tj).sub h)
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact hn.not_ge (by simpa only [asL1_dist, Function.comp_apply] using! hε n)

/-- On normalized densities of bounded information, distributional convergence
to a locally integrable density determines the strong L¹ limit. -/
theorem l1_of_distribution (hf : ∀ n, Normalized (F n)) (ha : ∀ n, RootGrad (F n) (A n))
    (hc : ∀ n, relativeInfo (F n) (A n) ≤ C) (hi : LocallyIntegrable f volume)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (F n) φ) atTop (𝓝 (pairing f φ))) :
    Integrable f ∧ Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchy_of_pairings hf ha hc
    (fun φ hd hk => ⟨_, ht φ hd hk⟩))
  have i := L1.integrable_coeFn u
  have hF := fun n => integrable_normalized (hf n)
  have hl := asL1_limit hF hu
  have he : (u : Density) =ᵐ[volume] f :=
    ae_eq_of_integral_contDiff_smul_eq i.locallyIntegrable hi (fun φ hd hk =>
      tendsto_nhds_unique (pairing_continuous hF i hl hd.continuous hk) (ht φ hd hk))
  refine ⟨i.congr he, hl.congr fun n => ?_⟩
  exact norm_ae_eq (EventuallyEq.rfl.sub he) _

/-- Passage of information and the exact Sobolev coefficient in the L³ estimate
from distributional convergence of the densities. -/
theorem of_distribution {b : ℕ → ℝ} {Φ : ℝ}
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ RootGrad (F n) (A n))
    (hf : Normalized f)
    (hl : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (F n) φ) atTop (𝓝 (pairing f φ)))
    (hb : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0) ∧
      ∃ G : V → V, Estimate f G Φ ∧
        relativeInfo f G ≤ liminf (fun n => relativeInfo (F n) (A n)) atTop := by
  have hC : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ Φ + 1 := by
    filter_upwards [hb, ht.eventually (ge_mem_nhds (lt_add_one Φ))] with n i j
    exact i.trans j
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hn.and hC)
  have h (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hs : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).mp (l1_of_distribution
      (F := fun n => F (n+N)) (A := fun n => A (n+N))
      (fun n => (h n).1.1) (fun n => (h n).1.2) (fun n => (h n).2)
      (integrable_normalized hf).locallyIntegrable
      (fun φ hd hk => (hl φ hd hk).comp (tendsto_add_atTop_nat N))).2
  obtain ⟨G, e, hall⟩ := of_l1_liminf hn hf hs ⟨_, hC⟩
  exact ⟨hs, G, { e with info_le := hall b Φ hb ht }, e.info_le⟩

lemma l2_bound {G : V → V} (hf : Normalized f) (hg : RootGrad f G)
    (h : relativeInfo f G ≤ C) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤
      Real.sqrt (1 + ((1/4 : ℝ) * sobolevConstant ^ 2 * (3 + C)) ^ 3) := by
  obtain ⟨h3, h3'⟩ := l3_estimate hf hg
  have t : lpNorm f 3 volume ≤ (1/4 : ℝ) * sobolevConstant ^ 2 * (3 + C) :=
    h3'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity))
  have i := integrable_normalized hf
  have j : Integrable (fun x => ‖f x‖ ^ 3) :=
    MemLp.integrable_norm_pow (p := 3) (by simpa using h3) (by norm_num)
  have k : Integrable (fun x => f x + ‖f x‖ ^ 3) := i.add j
  have b : ∀ᵐ x, ‖f x‖ ^ 2 ≤ f x + ‖f x‖ ^ 3 := by
    filter_upwards [hf.nonneg] with x hx
    rw [Real.norm_of_nonneg hx]
    nlinarith [mul_nonneg hx (sq_nonneg (f x - 1))]
  have q : Integrable (fun x => ‖f x‖ ^ 2) := by
    refine k.mono' (by
      simp_rw [sq]
      exact i.aestronglyMeasurable.norm.mul i.aestronglyMeasurable.norm) ?_
    filter_upwards [b] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hm := (memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mpr q
  refine ⟨hm, Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_two_sq hm]
  refine (integral_mono_ae q k b).trans ?_
  have eq : lpNorm f 3 volume ^ 3 = ∫ v, ‖f v‖ ^ 3 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) i.aestronglyMeasurable]
    norm_num
    simpa using Real.rpow_inv_natCast_pow
      (x := ∫ v, ‖f v‖ ^ 3) (integral_nonneg fun _ => by positivity) (n := 3) (by norm_num)
  rw [integral_add i j, hf.mass, ← eq]
  exact add_le_add le_rfl (pow_le_pow_left₀ lpNorm_nonneg t 3)

/-- Uniform information gives spatial relative compactness in L¹.
The limiting density need not retain the full second moment at this step. -/
theorem spatial_subsequence (hf : ∀ n, Normalized (F n)) (ha : ∀ n, RootGrad (F n) (A n))
    (hc : ∀ n, relativeInfo (F n) (A n) ≤ C) :
    ∃ (u : LOne) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun n => asL1 (F (k n)) (integrable_normalized (hf (k n)))) atTop (𝓝 u) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have b (n : ℕ) := l2_bound (hf n) (ha n) (hc n)
  let x := fun n => (b n).1.toLp (F n)
  have hb : ∀ᶠ n in atTop, ‖x n‖ ≤
      Real.sqrt (1 + ((1/4 : ℝ) * sobolevConstant ^ 2 * (3 + C)) ^ 3) :=
    .of_forall fun n => (Lp.norm_toLp _ (b n).1).trans_le (b n).2
  obtain ⟨v, k, hk, hw⟩ := weak_subsequence hb
  have hs := cauchy_of_pairings (F := F ∘ k) (A := A ∘ k) (fun n => hf (k n))
    (fun n => ha (k n)) (fun n => hc (k n)) (by
      intro φ hd hp
      have hφ : MemLp φ 2 volume := hd.continuous.memLp_of_hasCompactSupport hp
      refine ⟨⟪v, hφ.toLp φ⟫, ?_⟩
      simpa only [x, inner_toLp, Real.inner_apply, pairing, Function.comp_apply, mul_comm] using
        hw (hφ.toLp φ))
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hs
  exact ⟨u, k, hk, hu⟩

/-- A common compact set in L¹ for all normalized densities satisfying a fixed
Fisher bound. Its closure is taken in the unweighted norm. -/
theorem compact_range (C : ℝ) :
    ∃ K : Set LOne, IsCompact K ∧ ∀ (f : Density) (G : V → V) (hf : Normalized f),
      RootGrad f G → relativeInfo f G ≤ C → asL1 f (integrable_normalized hf) ∈ K := by
  let S : Set LOne := {u | ∃ (f : Density) (G : V → V) (hf : Normalized f),
      RootGrad f G ∧ relativeInfo f G ≤ C ∧ asL1 f (integrable_normalized hf) = u}
  refine ⟨closure S, isCompact_iff_isSeqCompact.mpr ?_,
    fun f G hf hg h => subset_closure (show asL1 f _ ∈ S from ⟨f, G, hf, hg, h, rfl⟩)⟩
  intro u hu
  have h (n : ℕ) : ∃ (f : Density) (G : V → V) (hf : Normalized f),
      RootGrad f G ∧ relativeInfo f G ≤ C ∧
      dist (asL1 f (integrable_normalized hf)) (u n) < (bump n).rOut := by
    obtain ⟨y, ⟨f, G, hf, hg, hc, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.mp (hu n) _ (bump n).rOut_pos
    exact ⟨f, G, hf, hg, hc, (dist_comm _ _).trans_lt hy⟩
  choose F A hf ha hc hd using h
  obtain ⟨v, k, hk, hv⟩ := spatial_subsequence hf ha hc
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v, isClosed_closure.mem_of_tendsto hv (.of_forall fun n =>
    subset_closure (show asL1 (F (k n)) _ ∈ S from
      ⟨_, _, hf (k n), ha (k n), hc (k n), rfl⟩)), k, hk, ?_⟩
  exact hv.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.comp hk.tendsto_atTop) (fun _ => dist_nonneg) (fun n => (hd (k n)).le))

end Fisher.RoughInfo
