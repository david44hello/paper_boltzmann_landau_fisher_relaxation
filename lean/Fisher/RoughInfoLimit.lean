-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Sobolev

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

variable {f g : Density} {G : V → V}

lemma integrable_normalized (hf : Normalized f) : Integrable f :=
  .of_integral_ne_zero (by rw [hf.mass]; norm_num)

/-- Conversion between the absolute and relative Fisher informations,
including for densities with zeros and a weak square-root gradient. -/
theorem gradient_energy (hf : Normalized f) (hg : RootGrad f G) :
    4 * lpNorm G 2 volume ^ 2 = 3 + relativeInfo f G := by
  obtain ⟨hu, h⟩ := root_norm hf.nonneg hf.mass
  obtain ⟨hd, d⟩ := drift_norm hf.nonneg hf.mass hf.energy
  have he := oscillator_identity (u := root f) hg.1 hu hg.2 hd
  rw [(oscillator_norm hf hg).2, d, h, Real.sq_sqrt (by norm_num)] at he
  linarith

lemma l3_from_gradient (hp : ∀ᵐ v, 0 ≤ f v) (hm : ∫ v, f v = 1) (hg : RootGrad f G) :
    MemLp f 3 volume ∧ lpNorm f 3 volume ≤ sobolevConstant ^ 2 * lpNorm G 2 volume ^ 2 := by
  obtain ⟨hu, h⟩ := embedding (root f) G hg.1 (root_norm hp hm).1 hg.2
  let _ := six_six_three
  have hs : root f • root f =ᵐ[volume] f := by
    filter_upwards [root_sq hp] with x hx
    change root f x * root f x = _
    rw [← sq, hx]
  refine ⟨(hu.smul hu).ae_eq hs, ?_⟩
  rw [← norm_ae_eq hs 3]
  refine (holder_smul hu hu).trans ?_
  rw [← sq]
  exact ((sq_le_sq₀ lpNorm_nonneg
    (mul_nonneg sobolevConstant_pos.le lpNorm_nonneg)).mpr h).trans_eq (by ring)

/-- The exact Sobolev coefficient for the density is one quarter of the
square of the homogeneous embedding constant for its square root. -/
theorem l3_estimate (hf : Normalized f) (hg : RootGrad f G) :
    MemLp f 3 volume ∧ lpNorm f 3 volume ≤
      (1/4 : ℝ) * sobolevConstant ^ 2 * (3 + relativeInfo f G) := by
  obtain ⟨hi, h⟩ := l3_from_gradient hf.nonneg hf.mass hg
  refine ⟨hi, h.trans_eq ?_⟩
  rw [← gradient_energy hf hg]
  ring

lemma root_dist_sq (hf : Normalized f) (hg : ∀ᵐ v, 0 ≤ g v) (hm : ∫ v, g v = 1) :
    lpNorm (root f - root g) 2 volume ^ 2 ≤ lpNorm (f - g) 1 volume := by
  have h := (root_norm hf.nonneg hf.mass).1.sub (root_norm hg hm).1
  have j : Integrable g := .of_integral_ne_zero (by rw [hm]; norm_num)
  have i := (integrable_normalized hf).sub j
  rw [norm_two_sq_real h, lpNorm_one_eq_integral_norm i.aestronglyMeasurable]
  refine integral_mono_ae h.integrable_sq i.norm ?_
  filter_upwards [root_sq hf.nonneg, root_sq hg] with v ha hb
  change (root f v - root g v)^2 ≤ ‖f v - g v‖
  rw [Real.norm_eq_abs, ← ha, ← hb, sq_sub_sq, abs_mul, ← sq_abs, sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have a : 0 ≤ root f v := Real.sqrt_nonneg _
  have b : 0 ≤ root g v := Real.sqrt_nonneg _
  rw [abs_of_nonneg (add_nonneg a b)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma roots_converge {F : ℕ → Density} (hn : ∀ n, Normalized (F n))
    (hf : ∀ᵐ v, 0 ≤ f v) (hm : ∫ v, f v = 1)
    (h : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Converges₂ (fun n => root (F n)) (root f) := by
  have hu := (root_norm hf hm).1
  have hv (n : ℕ) := (root_norm (hn n).nonneg (hn n).mass).1
  refine ⟨hv, hu, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
  exact Real.le_sqrt_of_sq_le (root_dist_sq (hn n) hf hm)

open InnerProductSpace in
/-- Weak subsequence compactness in a separable real Hilbert space.
Only an eventual bound is required. -/
theorem weak_subsequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {x : ℕ → E} {R : ℝ}
    (hb : ∀ᶠ n in atTop, ‖x n‖ ≤ R) :
    ∃ (y : E) (k : ℕ → ℕ), StrictMono k ∧
      ∀ z : E, Tendsto (fun n => ⟪x (k n), z⟫) atTop (𝓝 ⟪y,z⟫) := by
  let a : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (toDual ℝ E (x n))
  have hs := WeakDual.isSeqCompact_closedBall ℝ E 0 R
  have ha : ∀ᶠ n in atTop, a n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    filter_upwards [hb] with n hn
    change toDual ℝ E (x n) ∈ Metric.closedBall 0 R
    simpa [Metric.mem_closedBall] using hn
  obtain ⟨y, _, k, hk, t⟩ := hs.subseq_of_frequently_in ha.frequently
  refine ⟨(toDual ℝ E).symm (WeakDual.toStrongDual y), k, hk, fun z => ?_⟩
  rw [toDual_symm_apply]
  have he : Continuous (fun L : WeakDual ℝ E => L z) := by fun_prop
  exact (he.tendsto y).comp t

/-- Weak L² convergence of vector fields, expressed on representatives. -/
def WeakLimit (A : ℕ → V → V) (G : V → V) : Prop :=
  ∀ B : V → V, MemLp B 2 volume →
    Tendsto (fun n => ∫ v, ⟪A n v, B v⟫) atTop (𝓝 (∫ v, ⟪G v, B v⟫))

variable {F : ℕ → Density} {A : ℕ → V → V} {Φ : ℝ} {b : ℕ → ℝ}

lemma gradient_subsequence (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n))
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    ∃ (G : V → V) (k : ℕ → ℕ), StrictMono k ∧ MemLp G 2 volume ∧ WeakLimit (A ∘ k) G := by
  let x := fun n => (hg n).2.toLp (A n)
  have hb : ∀ᶠ n in atTop, ‖x n‖ ≤ Real.sqrt (3 + Φ + 1) := by
    filter_upwards [h, ht.eventually (gt_mem_nhds (lt_add_one Φ))] with n hn' hb'
    apply Real.le_sqrt_of_sq_le
    rw [show ‖x n‖ = lpNorm (A n) 2 volume from Lp.norm_toLp _ _]
    linarith [gradient_energy (hn n) (hg n), sq_nonneg (lpNorm (A n) 2 volume)]
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨y, k, hk, hy⟩ := weak_subsequence hb
  refine ⟨y, k, hk, Lp.memLp y, ?_⟩
  intro B hB
  have hh := hy (hB.toLp B)
  have he : ⟪y, hB.toLp B⟫ = ∫ v, ⟪y v, B v⟫ := by
    simpa only [Lp.toLp_coeFn] using inner_toLp (Lp.memLp y) hB
  simpa only [x, he, inner_toLp, Function.comp_apply] using hh

lemma weak_gradient_limit (hn : ∀ n, RootGrad (F n) (A n))
    (hu : MemLp (root f) 2 volume) (hG : MemLp G 2 volume)
    (hr : ∀ u : Density, MemLp u 2 volume →
      Tendsto (fun n => ∫ v, root (F n) v * u v) atTop (𝓝 (∫ v, root f v * u v)))
    (hw : WeakLimit A G) : RootGrad f G := by
  refine ⟨⟨hu.locallyIntegrable (by norm_num),
    hG.locallyIntegrable (by norm_num), fun w φ hφ hc => ?_⟩, hG⟩
  have hm : MemLp (fun v => φ v • w) 2 volume :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hd : Continuous (fun v => fderiv ℝ φ v w) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hl := hw _ hm
  simp only [real_inner_smul_right, mul_comm (φ _) _] at hl
  have ht := (hr _ (hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ w))).neg
  exact tendsto_nhds_unique hl (ht.congr fun n => ((hn n).1.2.2 w φ hφ hc).symm)

lemma weak_energy_le (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n))
    (hG : MemLp G 2 volume) (hw : WeakLimit A G)
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    4 * lpNorm G 2 volume ^ 2 ≤ 3 + Φ := by
  have he (n : ℕ) :
      2 * (∫ v, ⟪A n v, G v⟫) ≤ lpNorm (A n) 2 volume ^ 2 + lpNorm G 2 volume ^ 2 := by
    rw [← inner_toLp (hg n).2 hG, ← toReal_eLpNorm, ← toReal_eLpNorm,
      ← Lp.norm_toLp _ (hg n).2, ← Lp.norm_toLp _ hG]
    have h0 := sq_nonneg ‖(hg n).2.toLp (A n) - hG.toLp G‖
    rw [norm_sub_sq_real] at h0
    linarith
  have l := (hw G hG).const_mul 8
  have r := (ht.const_add 3).add_const (4 * lpNorm G 2 volume ^ 2)
  have bound := le_of_tendsto_of_tendsto l r (by
    filter_upwards [h] with n hn'
    linarith [he n, gradient_energy (hn n) (hg n)])
  simp only [real_inner_self_eq_norm_sq, ← norm_two_sq hG] at bound
  linarith

theorem gradient_compactness (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n))
    (hf : MemLp (root f) 2 volume)
    (hr : ∀ u : Density, MemLp u 2 volume →
      Tendsto (fun n => ∫ v, root (F n) v * u v) atTop (𝓝 (∫ v, root f v * u v)))
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    ∃ (G : V → V) (k : ℕ → ℕ), StrictMono k ∧ WeakLimit (A ∘ k) G ∧ RootGrad f G ∧
      4 * lpNorm G 2 volume ^ 2 ≤ 3 + Φ := by
  obtain ⟨G, k, hk, hm, hw⟩ := gradient_subsequence hn hg h ht
  have t := hk.tendsto_atTop
  have hG := weak_gradient_limit (F := F ∘ k) (fun i => hg (k i)) hf hm
    (fun u hu => (hr u hu).comp t) hw
  have hb := weak_energy_le (F := F ∘ k) (fun i => hn (k i)) (fun i => hg (k i)) hm hw
    (t.eventually h) (ht.comp t)
  exact ⟨G, k, hk, hw, hG, hb⟩

theorem of_weak_roots (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n))
    (hf : Normalized f)
    (hr : ∀ u : Density, MemLp u 2 volume →
      Tendsto (fun n => ∫ v, root (F n) v * u v) atTop (𝓝 (∫ v, root f v * u v)))
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    ∃ (G : V → V) (k : ℕ → ℕ), StrictMono k ∧ WeakLimit (A ∘ k) G ∧ Estimate f G Φ := by
  obtain ⟨G, k, hk, hw, hG, hb⟩ := gradient_compactness hn hg (root_norm hf.nonneg hf.mass).1
    hr h ht
  have ho := (oscillator_norm hf hG).1
  obtain ⟨hl, he⟩ := l3_estimate hf hG
  exact ⟨G, k, hk, hw, hG, (memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).mp ho,
    by linarith [gradient_energy hf hG], hl, he⟩

/-- Passage at a fixed time, with eventual upper bounds converging to Φ. -/
theorem of_l1 (hn : ∀ n, Normalized (F n)) (hg : ∀ n, RootGrad (F n) (A n))
    (hf : Normalized f) (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) (ht : Tendsto b atTop (𝓝 Φ)) :
    ∃ (G : V → V) (k : ℕ → ℕ), StrictMono k ∧ WeakLimit (A ∘ k) G ∧ Estimate f G Φ :=
  of_weak_roots hn hg hf (fun _ hu => (roots_converge hn hf.nonneg hf.mass hl).mul hu) h ht

/-- A single gradient carries every limiting estimate, so one may pass to the
limit before optimizing over a family of decay bounds. -/
theorem of_l1_liminf (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ RootGrad (F n) (A n))
    (hf : Normalized f) (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ C) :
    ∃ G : V → V, Estimate f G (liminf (fun n => relativeInfo (F n) (A n)) atTop) ∧
      ∀ (b : ℕ → ℝ) (Φ : ℝ), (∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ b n) →
        Tendsto b atTop (𝓝 Φ) → relativeInfo f G ≤ Φ := by
  let I := fun n => relativeInfo (F n) (A n)
  have hi : IsBoundedUnder (· ≥ ·) atTop I :=
    ⟨0, eventually_map.mpr (.of_forall fun n =>
      show 0 ≤ relativeInfo (F n) (A n) from integral_nonneg fun _ => sq_nonneg _)⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop I := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, hC⟩
  obtain ⟨j, hj, tj⟩ := exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tj.eventually hn)
  let k := fun n => j (n + N)
  have hk (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have tk : Tendsto k atTop atTop := tj.comp (tendsto_add_atTop_nat N)
  have hk' : Tendsto (I ∘ k) atTop (𝓝 (liminf I atTop)) :=
    hj.comp (tendsto_add_atTop_nat N)
  obtain ⟨G, _, _, _, est⟩ := of_l1 (F := F ∘ k) (A := A ∘ k) (fun n => (hk n).1)
    (fun n => (hk n).2) hf (hl.comp tk) (.of_forall fun _ => le_rfl) hk'
  exact ⟨G, est, fun b Φ he ht =>
    est.info_le.trans (le_of_tendsto_of_tendsto hk' (ht.comp tk) (tk.eventually he))⟩

/-- Positive-time passage on an arbitrary set of times. The approximation
threshold and the converging envelope may depend on the time. -/
theorem time_indexed {T : Set ℝ} {F : ℕ → Flow} {f : Flow} {A : ℕ → ℝ → V → V}
    {b : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hn : ∀ t ∈ T, ∀ᶠ n in atTop, Normalized (F n t) ∧ RootGrad (F n t) (A n t))
    (hf : ∀ t ∈ T, Normalized (f t))
    (hl : ∀ t ∈ T, Tendsto (fun n => lpNorm (F n t - f t) 1 volume) atTop (𝓝 0))
    (hb : ∀ t ∈ T, ∀ᶠ n in atTop, relativeInfo (F n t) (A n t) ≤ b n t)
    (ht : ∀ t ∈ T, Tendsto (fun n => b n t) atTop (𝓝 (Φ t))) :
    ∃ G : ℝ → V → V, ∀ t ∈ T, Estimate (f t) (G t) (Φ t) ∧
      ∀ (c : ℕ → ℝ) (L : ℝ), (∀ᶠ n in atTop, relativeInfo (F n t) (A n t) ≤ c n) →
        Tendsto c atTop (𝓝 L) → relativeInfo (f t) (G t) ≤ L := by
  have aux (t : ℝ) (h : t ∈ T) := of_l1_liminf (F := fun n => F n t) (A := fun n => A n t)
    (hn t h) (hf t h) (hl t h) ⟨Φ t + 1, by
      filter_upwards [hb t h, (ht t h).eventually (ge_mem_nhds (lt_add_one (Φ t)))] with n i j
      exact i.trans j⟩
  choose! G hg using aux
  refine ⟨G, fun t h => ?_⟩
  obtain ⟨est, hall⟩ := hg t h
  exact ⟨{ est with info_le := hall (fun n => b n t) (Φ t) (hb t h) (ht t h) }, hall⟩

end Fisher.RoughInfo
