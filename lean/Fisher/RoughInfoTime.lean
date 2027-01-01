-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RoughInfoCompact
public import Fisher.LandauTailSobolev

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

/-- The Fourier H⁴ norm used in the time estimates for both equations. -/
def testH4 (φ : Density) : ℝ := LandauTail.h4 φ

variable {T : Type*} [MetricSpace T] {F : ℕ → T → Density} {A : ℕ → T → V → V}
  {C : ℝ}

/-- A uniform one-half Hölder estimate for the time increments, expressed
by duality on smooth compactly supported velocity tests. -/
def TimeControl (F : ℕ → T → Density) (K : ℝ) : Prop :=
  ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ n s t, ‖pairing (F n s) φ - pairing (F n t) φ‖ ≤
      K * testH4 φ * Real.sqrt (dist s t)

def paths (F : ℕ → T → Density) (hn : ∀ n t, Normalized (F n t)) (n : ℕ) (t : T) : LOne :=
  asL1 (F n t) (integrable_normalized (hn n t))

/-- Testwise time control upgrades to L¹ equicontinuity on an interval
where there is a uniform bound on relative information. -/
theorem equicontinuous_l1 (hn : ∀ n t, Normalized (F n t))
    (ha : ∀ n t, RootGrad (F n t) (A n t))
    (hb : ∀ n t, relativeInfo (F n t) (A n t) ≤ C)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ D : ℝ, ∀ n s t, ‖pairing (F n s) φ - pairing (F n t) φ‖ ≤ D * Real.sqrt (dist s t)) :
    Equicontinuous (paths F hn) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε he
  by_contra! h
  have aux (j : ℕ) := h (bump j).rOut (bump j).rOut_pos
  choose y hy n hbad using aux
  have hy' : Tendsto (fun j => dist x (y j)) atTop (𝓝 0) := by
    have hr : Tendsto (fun j => (bump j).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => dist_nonneg) (fun j => (dist_comm _ _).trans_le (hy j).le)
  have hlim := strong_of_tests (F := fun j => F (n j) x) (H := fun j => F (n j) (y j))
    (A := fun j => A (n j) x) (B := fun j => A (n j) (y j))
    (fun j => hn _ _) (fun j => hn _ _) (fun j => ha _ _) (fun j => ha _ _)
    (fun j => hb _ _) (fun j => hb _ _) (by
      intro φ hd hc
      obtain ⟨D, hD⟩ := ht φ hd hc
      have h0 := hy'.sqrt.const_mul D
      rw [Real.sqrt_zero, mul_zero] at h0
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ => norm_nonneg _) (fun j => hD _ _ _)))
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  exact hj.not_ge (by simpa only [paths, asL1_dist] using hbad j)

/-- Strong compactness in continuous L¹-valued paths on a compact metric
time set. This applies in particular to any closed positive-time interval. -/
theorem compact_paths [CompactSpace T] (hn : ∀ n t, Normalized (F n t))
    (ha : ∀ n t, RootGrad (F n t) (A n t))
    (hb : ∀ n t, relativeInfo (F n t) (A n t) ≤ C)
    (ht : ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ D : ℝ, ∀ n s t, ‖pairing (F n s) φ - pairing (F n t) φ‖ ≤ D * Real.sqrt (dist s t)) :
    ∃ (k : ℕ → ℕ) (u : T → LOne), StrictMono k ∧ Continuous u ∧
      TendstoUniformly (fun j => paths F hn (k j)) u atTop := by
  have he := equicontinuous_l1 hn ha hb ht
  let P : ℕ → BoundedContinuousFunction T LOne := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨paths F hn n, he.continuous n⟩
  obtain ⟨S, hs, hmem⟩ := compact_range C
  have hk : IsCompact (closure (Set.range P)) := by
    apply BoundedContinuousFunction.arzela_ascoli S hs
    · rintro _ t ⟨n, rfl⟩
      exact hmem _ _ (hn n t) (ha n t) (hb n t)
    · intro t
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, H⟩ := Metric.equicontinuousAt_iff.mp (he t) ε hε
      refine ⟨δ, hδ, fun s h => ?_⟩
      rintro ⟨_, n, rfl⟩
      exact H s h n
  obtain ⟨u, _, k, hk', h⟩ := hk.isSeqCompact
    (show ∀ n, P n ∈ closure (Set.range P) from fun n => subset_closure (Set.mem_range_self n))
  refine ⟨k, u, hk', u.continuous, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn'
  intro t
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hn'

end Fisher.RoughInfo
