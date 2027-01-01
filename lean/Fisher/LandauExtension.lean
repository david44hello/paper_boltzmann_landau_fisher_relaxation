-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauRough

@[expose] public section

/-!
# Global weak extensions of finite Landau solutions

For Proposition 6.1(d), a continuation at the last smooth time allows a
global moment estimate to be applied on the original closed interval.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauExtension

open RoughInfo

/-- The integrated velocity-test equation on an interval, including
square integrability of the collision pairing up to both endpoints. -/
def TestIdentity (γ : ℝ) (f : Flow) (ψ : Density) (a b : ℝ) : Prop :=
  IntegrableOn (fun t => landauCollision γ ψ (f t)) (Ioc a b) ∧
  IntegrableOn (fun t => landauCollision γ ψ (f t) ^ 2) (Ioc a b) ∧
  pairing (f b) ψ - pairing (f a) ψ = ∫ t in Ioc a b, landauCollision γ ψ (f t)

/-- Normalized weak Landau solutions on the nonnegative half-line. The
same square-root gradient is used in the entropy inequality at every
horizon. The initial density itself need not have finite information. -/
structure GlobalWeak (γ H : ℝ) (f : Flow) : Prop where
  normalized : ∀ t ≥ 0, Normalized (f t)
  representative : ∃ g : Flow, Measurable (Function.uncurry g) ∧
    ∀ t ≥ 0, g t =ᵐ[volume] f t
  finite : ∀ t ≥ 0, Integrable (fun v => f t v * Real.log (f t v / gauss v))
  initial : entropy (f 0) ≤ H
  dissipation : ∃ G : ℝ → V → V, (∀ t > 0, RootGrad (f t) (G t)) ∧
    ∀ T > 0, ENNReal.ofReal (entropy (f T)) +
      (∫⁻ t in Ioc 0 T, WeakLandau.production γ (f t) (G t)) ≤
        ENNReal.ofReal (entropy (f 0))
  equation : ∀ T > 0, ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    TestIdentity γ f ψ 0 T

variable {γ H T s : ℝ} {f u : Flow} {ψ : Density}

theorem GlobalWeak.entropy_le (h : GlobalWeak γ H f) (t : ℝ) (ht : 0 ≤ t) :
    entropy (f t) ≤ entropy (f 0) := by
  rcases ht.eq_or_lt with rfl | hp
  · exact le_rfl
  obtain ⟨_, _, hD⟩ := h.dissipation
  have h₀ := relative_entropy_nonneg (h.normalized 0 le_rfl) (h.finite 0 le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff h₀).mp (le_self_add.trans (hD t hp))

/-- Continuity at zero and across every positive time follows from the
integrated equation. -/
theorem GlobalWeak.test_continuous (h : GlobalWeak γ H f)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContinuousOn (fun t => pairing (f t) ψ) (Ici 0) := by
  intro t ht
  obtain ⟨b, hb⟩ := exists_gt t
  have hi : IntegrableOn (fun r => landauCollision γ ψ (f r)) (Icc 0 b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (h.equation b (lt_of_le_of_lt ht hb) ψ hd hc).1
  have hcont : ContinuousOn (fun r => pairing (f r) ψ) (Icc 0 b) := by
    refine ((intervalIntegral.continuousOn_primitive hi).add
      (continuousOn_const (c := pairing (f 0) ψ))).congr ?_
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hp
    · simp
    exact sub_eq_iff_eq_add.mp (h.equation r hp ψ hd hc).2.2
  apply (hcont t ⟨ht, hb.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with r hr hrb using ⟨hr, hrb.le⟩

/-- The entropy bound extends continuity to every bounded measurable test. -/
theorem GlobalWeak.weak (h : GlobalWeak γ H f) (hψ : MemLp ψ ⊤ volume) :
    ContinuousOn (fun t => pairing (f t) ψ) (Ici 0) :=
  WeakTime.continuousOn_of_tests (H := H)
    (fun t ht => ⟨h.normalized t ht, h.finite t ht, (h.entropy_le t ht).trans h.initial⟩)
    (fun _ hd hc => h.test_continuous hd hc) hψ

/- Weak continuity gives strong mass convergence along sequences of
bounded information. This closes simultaneous sublevels of information
and entropy production even when the gradient has no time regularity. -/
private theorem closed_sublevel (h : GlobalWeak γ H f) (C : ℝ) (b : ℝ≥0∞) :
    IsClosed {t : Ioi (0:ℝ) | ∃ B, RootGrad (f t) B ∧ relativeInfo (f t) B ≤ C ∧
      WeakLandau.production γ (f t) B ≤ b} := by
  apply IsSeqClosed.isClosed
  intro r t hr ht
  change ∀ n, ∃ B, RootGrad (f (r n)) B ∧ relativeInfo (f (r n)) B ≤ C ∧
    WeakLandau.production γ (f (r n)) B ≤ b at hr
  choose B hB using hr
  have hn : ∀ᶠ n in atTop, Normalized (f (r n)) ∧ RootGrad (f (r n)) (B n) :=
    .of_forall fun n => ⟨h.normalized _ (le_of_lt (r n).property), (hB n).1⟩
  have hb : ∀ᶠ n in atTop, relativeInfo (f (r n)) (B n) ≤ C :=
    .of_forall fun n => (hB n).2.1
  have hf := h.normalized _ (le_of_lt t.property)
  have htest (ψ : Density) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      Tendsto (fun n => pairing (f (r n)) ψ) atTop (𝓝 (pairing (f t) ψ)) := by
    have hv : Continuous (fun x : Ioi (0:ℝ) => pairing (f x) ψ) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((h.test_continuous hd hc).mono Ioi_subset_Ici_self)
    exact (hv.tendsto t).comp ht
  obtain ⟨hl, G, hg, _⟩ := of_distribution (F := fun n => f (r n)) (A := B)
    (b := fun _ => C) hn hf htest hb tendsto_const_nhds
  have hp := WeakLandau.production_liminf (F := fun n => f (r n)) (A := B) γ
    hn hb hf hg.rootGrad hl
  exact ⟨G, hg.rootGrad, hg.info_le, hp.trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun n => (hB n).2.2).frequently)⟩

/-- Entropy production is Borel measurable on positive times for any
choice of square-root gradients. -/
theorem GlobalWeak.production_measurable {G : ℝ → V → V} (h : GlobalWeak γ H f)
    (hG : ∀ t > 0, RootGrad (f t) (G t)) :
    Measurable (fun t : Ioi (0:ℝ) => WeakLandau.production γ (f t) (G t)) := by
  apply measurable_of_Iic
  intro b
  have he : (fun t : Ioi (0:ℝ) => WeakLandau.production γ (f t) (G t)) ⁻¹' Iic b =
      ⋃ n : ℕ, {t : Ioi (0:ℝ) | ∃ B, RootGrad (f t) B ∧ relativeInfo (f t) B ≤ n ∧
        WeakLandau.production γ (f t) B ≤ b} := by
    ext t
    rw [mem_preimage, mem_Iic, mem_iUnion]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_ge (relativeInfo (f t) (G t))
      exact ⟨n, G t, hG _ t.property, hn, ht⟩
    · rintro ⟨_, B, hB, _, hb⟩
      exact (WeakLandau.production_congr γ (hG _ t.property) hB).trans_le hb
  rw [he]
  exact MeasurableSet.iUnion fun n => (closed_sublevel h n b).measurableSet

/-- In particular the production is finite almost everywhere, and its
real time integral satisfies the entropy inequality. -/
theorem GlobalWeak.entropy_bound {G : ℝ → V → V} (h : GlobalWeak γ H f)
    (hG : ∀ t > 0, RootGrad (f t) (G t)) (hT : 0 < T) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), WeakLandau.production γ (f t) (G t) < ⊤) ∧
    IntegrableOn (fun t => (WeakLandau.production γ (f t) (G t)).toReal) (Ioc 0 T) ∧
    entropy (f T) + (∫ t in Ioc 0 T, (WeakLandau.production γ (f t) (G t)).toReal) ≤
      entropy (f 0) := by
  obtain ⟨A, hA, hD⟩ := h.dissipation
  let D := fun t => WeakLandau.production γ (f t) (G t)
  have he : EqOn (fun t => WeakLandau.production γ (f t) (A t)) D (Ioc 0 T) :=
    fun t ht => WeakLandau.production_congr γ (hA t ht.1) (hG t ht.1)
  have hd := hD T hT
  rw [setLIntegral_congr_fun measurableSet_Ioc he] at hd
  have hm : AEMeasurable D (volume.restrict (Ioc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype (μ := volume) (f := D)
      measurableSet_Ioi (h.production_measurable hG)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hi : (∫⁻ t in Ioc 0 T, D t) ≠ ⊤ :=
    (lt_of_le_of_lt (le_trans le_add_self hd) ENNReal.ofReal_lt_top).ne
  have hf := ae_lt_top' hm hi
  refine ⟨hf, integrable_toReal_of_lintegral_ne_top hm hi, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hi,
    ENNReal.toReal_ofReal (relative_entropy_nonneg (h.normalized T hT.le) (h.finite T hT.le)),
    ENNReal.toReal_ofReal (relative_entropy_nonneg (h.normalized 0 le_rfl) (h.finite 0 le_rfl)),
    ← integral_toReal hm hf] at hr
  exact hr

theorem TestIdentity.join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : TestIdentity γ f ψ a b) (hr : TestIdentity γ f ψ b c) :
    TestIdentity γ f ψ a c := by
  obtain ⟨li, ls, leq⟩ := hl
  obtain ⟨ri, rs, req⟩ := hr
  unfold TestIdentity
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  refine ⟨li.union ri, ls.union rs, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc li ri,
    ← leq, ← req]
  ring

private theorem smooth_root (h : SmoothLandau γ T H f) (ht : s ∈ Ioc 0 T) :
    RootGrad (f s) (gradient (rootD (f s))) :=
  classical_root (h.classical.smooth s ht) (h.classical.positive s ht) (h.strip.root s ht)

/- On the smooth piece the flux pairing can be replaced pointwise by
the density-only pairing. No uniform bound at the initial time is needed. -/
private theorem smooth_test (hγ : γ ∈ Icc (-3:ℝ) 0) (h : SmoothLandau γ T H f)
    (h₀ : LandauTail.EnergyTrace T f) (hu : EqOn u f (Icc 0 T))
    (hs : s ∈ Ioc 0 T) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    TestIdentity γ u ψ 0 s := by
  have hT := hs.1.trans_le hs.2
  have hp := landau_pairing_estimate hγ hT h h₀
  have hK : 0 ≤ 578 * LandauTail.embeddingConstant :=
    mul_nonneg (by norm_num) LandauTail.embeddingConstant_nonneg
  have hi₂ := (pairing_clock hT hK h hp hd hc).1
  have hi : IntegrableOn (landauPairing γ f ψ) (Ioc 0 T) :=
    ((memLp_two_iff_integrable_sq (hp.measurable ψ hd hc)).mpr hi₂).integrable (by norm_num)
  have hsub : Ioc (0:ℝ) s ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl hs.2
  have he : EqOn (landauPairing γ f ψ) (fun t => landauCollision γ ψ (u t)) (Ioc 0 s) := by
    intro t ht
    have ht' := hsub ht
    dsimp only
    rw [hu ⟨ht'.1.le, ht'.2⟩]
    exact LandauPass.collision_eq_rough (LandauTail.h4_test hd hc) hγ
      (LandauPass.rapid_at h.classical (fun i _ => (h.decay i).1) ht')
      (LandauPass.rough_integrable hd hc hγ (h.strip.normalized t ht') (smooth_root h ht'))
  refine ⟨(hi.mono_set hsub).congr_fun he measurableSet_Ioc,
    (hi₂.mono_set hsub).congr_fun (fun t ht => congrArg (· ^ 2) (he ht)) measurableSet_Ioc, ?_⟩
  rw [hu ⟨hs.1.le, hs.2⟩, hu ⟨le_rfl, hT.le⟩, ← setIntegral_congr_fun measurableSet_Ioc he]
  exact hp.evolution ψ hd hc 0 s le_rfl hs.1.le hs.2

/- The time integral of the weak production agrees with the classical
one on the first interval, including its last time. -/
private theorem smooth_entropy {G : ℝ → V → V} (hγ : -3 ≤ γ) (h : SmoothLandau γ T H f)
    (hu : EqOn u f (Icc 0 T)) (hG : EqOn G (fun t => gradient (rootD (f t))) (Ioc 0 T))
    (hs : s ∈ Ioc 0 T) :
    ENNReal.ofReal (entropy (u s)) +
      (∫⁻ t in Ioc 0 s, WeakLandau.production γ (u t) (G t)) ≤
        ENNReal.ofReal (entropy (u 0)) := by
  have hsub : Ioc (0:ℝ) s ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl hs.2
  have he : EqOn (fun t => WeakLandau.production γ (u t) (G t))
      (fun t => ENNReal.ofReal (landauD γ f t)) (Ioc 0 s) := by
    intro t ht
    have ht' := hsub ht
    dsimp only
    rw [hu ⟨ht'.1.le, ht'.2⟩, hG ht']
    exact WeakLandau.production_eq_dissipation γ
      ((h.classical.smooth t ht').differentiable (by simp)) (h.classical.positive t ht')
      (WeakLandau.strip_integrable h.classical (fun i _ => (h.decay i).1) ht' hγ)
  have hn : ∀ t ∈ Ioc 0 s, 0 ≤ landauD γ f t := fun t ht => h.entropy.nonneg t (hsub ht)
  have hpos := relative_entropy_nonneg (h.strip.normalized s hs)
    (h.entropy_test s ⟨hs.1.le, hs.2⟩).finite
  rw [hu ⟨hs.1.le, hs.2⟩, hu ⟨le_rfl, hs.1.le.trans hs.2⟩,
    setLIntegral_congr_fun measurableSet_Ioc he,
    ← ofReal_integral_eq_lintegral_ofReal (h.entropy.dissipation s hs)
      (ae_restrict_of_forall_mem measurableSet_Ioc hn),
    ← ENNReal.ofReal_add hpos (setIntegral_nonneg measurableSet_Ioc hn)]
  exact ENNReal.ofReal_le_ofReal (h.entropy.bound s hs)

/- Translation is a measurable embedding. The change of variables for
the nonnegative integral therefore needs no choice of time representative
for the production. -/
private theorem shift (T s : ℝ) :
    MeasurePreserving (fun t => t - T) (volume.restrict (Ioc T s))
      (volume.restrict (Ioc 0 (s - T))) := by
  have e : (fun t => t - T) ⁻¹' Ioc 0 (s - T) = Ioc T s := by
    ext t
    simp only [mem_preimage, mem_Ioc, sub_pos, sub_le_sub_iff_right]
  rw [← e]
  exact (measurePreserving_sub_right volume T).restrict_preimage measurableSet_Ioc

variable {v : ℝ → LOne} {A : ℝ → V → V} {φ : ℝ → ℝ} {g : Density}

private theorem tail_test
    (hw : WeakEvolution g v A (landauCollision γ) (WeakLandau.production γ) φ)
    (hT : u T = g) (hu : ∀ t > T, u t = (v (t - T) : Density)) (hs : T < s)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : TestIdentity γ u ψ T s := by
  obtain ⟨hi, hi₂, he⟩ := hw.equation (s - T) (sub_pos.mpr hs) ψ hd hc
  let R := fun t => landauCollision γ ψ (v t)
  have hR : EqOn (fun t => R (t - T)) (fun t => landauCollision γ ψ (u t)) (Ioc T s) :=
    fun t ht => congrArg (landauCollision γ ψ) (hu t ht.1).symm
  have hm := shift T s
  have h₁ : IntegrableOn (fun t => R (t - T)) (Ioc T s) :=
    hm.integrable_comp_of_integrable (g := R) hi
  have h₂ : IntegrableOn (fun t => R (t - T) ^ 2) (Ioc T s) :=
    hm.integrable_comp_of_integrable (g := fun t => R t ^ 2) hi₂
  refine ⟨h₁.congr_fun hR measurableSet_Ioc,
    h₂.congr_fun (fun t ht => congrArg (· ^ 2) (hR ht)) measurableSet_Ioc, ?_⟩
  rw [hu s hs, hT, ← setIntegral_congr_fun measurableSet_Ioc hR,
    hm.integral_comp (measurableEmbedding_subRight T) R]
  exact he

private theorem tail_entropy {G : ℝ → V → V}
    (hw : WeakEvolution g v A (landauCollision γ) (WeakLandau.production γ) φ)
    (hT : u T = g) (hu : ∀ t > T, u t = (v (t - T) : Density))
    (hG : ∀ t > T, G t = A (t - T)) (hs : T < s) :
    ENNReal.ofReal (entropy (u s)) +
      (∫⁻ t in Ioc T s, WeakLandau.production γ (u t) (G t)) ≤
        ENNReal.ofReal (entropy (u T)) := by
  let D := fun t => WeakLandau.production γ (v t) (A t)
  have he : EqOn (fun t => WeakLandau.production γ (u t) (G t))
      (fun t => D (t - T)) (Ioc T s) := by
    intro t ht
    simp only [D, hu t ht.1, hG t ht.1]
  rw [hu s hs, hT, setLIntegral_congr_fun measurableSet_Ioc he,
    (shift T s).lintegral_comp_emb (measurableEmbedding_subRight T) D]
  exact hw.entropy_bound (s - T) (sub_pos.mpr hs)

/-- Append any weak evolution from the terminal density. Both the
original entropy budget and the entire closed smooth interval are preserved. -/
theorem append (hγ : γ ∈ Icc (-3:ℝ) 0) (hT : 0 < T) (h : SmoothLandau γ T H f)
    (h₀ : LandauTail.EnergyTrace T f)
    (hw : WeakEvolution (f T) v A (landauCollision γ) (WeakLandau.production γ) φ) :
    ∃ u, GlobalWeak γ H u ∧ EqOn u f (Icc 0 T) := by
  let u : Flow := fun t => if t ≤ T then f t else (v (t - T) : Density)
  have hl : EqOn u f (Icc 0 T) := fun _ ht => if_pos ht.2
  have hr : ∀ t > T, u t = (v (t - T) : Density) := fun _ ht => if_neg ht.not_ge
  have he : u T = f T := hl ⟨hT.le, le_rfl⟩
  refine ⟨u, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hl⟩
  · intro t ht
    rcases le_or_gt t T with htT | htT
    · rw [hl ⟨ht, htT⟩]
      exact h.normalized t ⟨ht, htT⟩
    rw [hr t htT, ← WeakTime.patch_pos (f T) v (sub_pos.mpr htT)]
    exact hw.normalized _ (sub_nonneg.mpr htT.le)
  · obtain ⟨w, hm, hv⟩ := hw.representative
    refine ⟨fun t x => if t ≤ T then f t x else w (t - T) x, ?_, ?_⟩
    · have hs : Measurable (fun p : ℝ × V => (p.1 - T, p.2)) := by fun_prop
      exact Measurable.ite (p := fun p : ℝ × V => p.1 ≤ T)
        (measurableSet_le measurable_fst measurable_const) h.measurable (hm.comp hs)
    intro t ht
    rcases le_or_gt t T with htT | htT
    · rw [hl ⟨ht, htT⟩]
      exact .of_forall fun _ => if_pos htT
    rw [hr t htT]
    filter_upwards [hv (t - T) (sub_pos.mpr htT)] with x hx
    exact (if_neg htT.not_ge).trans hx
  · intro t ht
    rcases le_or_gt t T with htT | htT
    · rw [hl ⟨ht, htT⟩]
      exact (h.entropy_test t ⟨ht, htT⟩).finite
    rw [hr t htT]
    exact hw.finite _ (sub_pos.mpr htT)
  · rw [hl ⟨le_rfl, hT.le⟩]
    exact h.entropy.initial
  · let G : ℝ → V → V := fun t => if t ≤ T then gradient (rootD (f t)) else A (t - T)
    have hgl : EqOn G (fun t => gradient (rootD (f t))) (Ioc 0 T) :=
      fun _ ht => if_pos ht.2
    have hgr : ∀ t > T, G t = A (t - T) := fun _ ht => if_neg ht.not_ge
    refine ⟨G, ?_, ?_⟩
    · intro t ht
      rcases le_or_gt t T with htT | htT
      · rw [hl ⟨ht.le, htT⟩, hgl ⟨ht, htT⟩]
        exact smooth_root h ⟨ht, htT⟩
      rw [hr t htT, hgr t htT]
      exact (hw.estimate _ (sub_pos.mpr htT)).rootGrad
    intro s hs
    rcases le_or_gt s T with hsT | hsT
    · exact smooth_entropy hγ.1 h hl hgl ⟨hs, hsT⟩
    have h₁ := smooth_entropy hγ.1 h hl hgl (s := T) ⟨hT, le_rfl⟩
    have h₂ := tail_entropy hw he hr hgr hsT
    rw [← Ioc_union_Ioc_eq_Ioc hT.le hsT.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      ← add_assoc, add_right_comm]
    exact (add_le_add h₂ le_rfl).trans h₁
  · intro s hs ψ hd hc
    rcases le_or_gt s T with hsT | hsT
    · exact smooth_test hγ h h₀ hl ⟨hs, hsT⟩ hd hc
    exact TestIdentity.join hT.le hsT.le (smooth_test hγ h h₀ hl ⟨hT, le_rfl⟩ hd hc)
      (tail_test hw he hr hsT hd hc)

/-- Finite-to-global extension for Proposition 6.1(d). All moments
needed to restart the evolution come from the last positive time. -/
theorem extension (hs : SphereFacts) (hc : LandauTheory) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hT : 0 < T) (h : SmoothLandau γ T H f) (h₀ : LandauTail.EnergyTrace T f) :
    ∃ u, GlobalWeak γ H u ∧ EqOn u f (Icc 0 T) := by
  have hd := h.entropy_test T ⟨hT.le, le_rfl⟩
  have hm : FiniteMoment (initialOrder γ 1) (f T) :=
    h.strip.toFiniteFlow.weight ⟨hT, le_rfl⟩
      (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))
  obtain ⟨_, _, hr⟩ := landau_rough hs hc hγ (entropy (f T))
  obtain ⟨_, _, _, hw⟩ := hr (f T) hd.normalized hd.finite le_rfl hm
  exact append hγ hT h h₀ hw.solution

end Fisher.LandauExtension
