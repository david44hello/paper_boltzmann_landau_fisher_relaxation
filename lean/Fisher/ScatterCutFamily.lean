-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterCutPhysical

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p c δ : ℝ} {g : ℝ → Kernel}

/-- Heat mixtures increase as the time cutoff decreases, with uniform
convergence on every closed interval separated from the forward pole. -/
structure CutoffFamily (p : ℝ) (g : ℝ → Kernel) : Prop where
  continuous : ∀ δ : ℝ, 0 < δ → ContinuousOn (g δ) (Icc (-1) 1)
  antitone : ∀ c ∈ Icc (-1:ℝ) 1, AntitoneOn (fun δ => g δ c) (Ioi 0)
  uniform : ∀ η ∈ Ioo (0:ℝ) 2,
    TendstoUniformlyOn g (powerKernel (s p)) (𝓝[>] 0) (Icc (-1) (1-η))
  pole : Tendsto (fun δ => g δ 1) (𝓝[>] 0) atTop

theorem CutoffFamily.le_power (hg : CutoffFamily p g) (hδ : 0 < δ)
    (hc : c ∈ Ico (-1:ℝ) 1) : g δ c ≤ powerKernel (s p) c := by
  have he : (1-c)/2 ∈ Ioo (0:ℝ) 2 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have ht := (hg.uniform _ he).tendsto_at (x := c) ⟨hc.1, by linarith [hc.2]⟩
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  exact hg.antitone c (Ico_subset_Icc_self hc) hu.1 hδ hu.2.le

/-- A fixed neighborhood of the pole works for all sufficiently small time cutoffs. -/
theorem CutoffFamily.near_pole (hg : CutoffFamily p g) (M : ℝ) :
    ∃ a ∈ Ioo (-1:ℝ) 1, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ c ∈ Icc a 1, M ≤ g δ c := by
  obtain ⟨t, ht, hM⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (hg.pole.eventually (eventually_gt_atTop M))).exists
  have hc := hg.continuous t ht 1 (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by simp)
  have huv := hc.eventually (lt_mem_nhds hM)
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhdsWithin_iff.mp huv
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt (by norm_num : (-1:ℝ) < 1)
    (by linarith : 1-r < 1))
  obtain ⟨ha0, har⟩ := max_lt_iff.mp ha
  refine ⟨a, ⟨ha0, ha'⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < t from ht)] with u hu c h
  have hc' : c ∈ Icc (-1:ℝ) 1 := ⟨ha0.le.trans h.1, h.2⟩
  have hball : c ∈ Metric.ball (1:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h.1, h.2]
  exact (le_of_lt (hh ⟨hball, hc'⟩)).trans (hg.antitone c hc' hu.1 ht hu.2.le)

theorem CutoffFamily.away (hg : CutoffFamily p g) (hp : 1 < p) {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ c ∈ Icc (-1:ℝ) (1-η),
      48/49 * powerKernel (s p) c ≤ g δ c := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg.uniform η hη) (1/49) (by norm_num)]
    with u hu c hc
  have hd := hu c hc
  rw [Real.dist_eq, abs_lt] at hd
  have hw := powerKernel_ge_one hp (c := c) ⟨hc.1, by linarith [hc.2, hη.1]⟩
  linarith [hd.2]

theorem CutoffFamily.eventually_lower (hg : CutoffFamily p g) (hp : 1 < p) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ c ∈ Icc (-1:ℝ) 1, 48/49 ≤ g δ c := by
  obtain ⟨a, ha, ht⟩ := hg.near_pole (48/49)
  have he := hg.away hp (η := 1-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [sub_sub_cancel] at he
  filter_upwards [he, ht] with u hu hv c hc
  rcases le_total c a with h | h
  · have hw := powerKernel_ge_one hp (c := c) ⟨hc.1, h.trans_lt ha.2⟩
    linarith [hu c ⟨hc.1, h⟩]
  · exact hv c ⟨h, hc.2⟩

theorem cutoff_one (p : ℝ) (g : ℝ → Kernel) (δ : ℝ) :
    cutoff p g δ 1 = 49/48 * cUpper p * g δ 1 := by simp [cutoff]

theorem cutoff_of_lt_one (p : ℝ) (g : ℝ → Kernel) (δ : ℝ) (hc : c < 1) :
    cutoff p g δ c = min (physicalKernel p c) (49/48 * cUpper p * g δ c) :=
  ite_eq_right hc.ne

theorem continuousOn_cutoff (hp : 1 < p) (hg : CutoffFamily p g) (hδ : 0 < δ) :
    ContinuousOn (cutoff p g δ) (Icc (-1) 1) := by
  let cap := fun c => 49/48 * cUpper p * g δ c
  have hcap : ContinuousOn cap (Icc (-1) 1) :=
    continuousOn_const.mul (hg.continuous δ hδ)
  intro c hc
  rcases hc.2.eq_or_lt with rfl | h
  · obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, hc⟩ hcap
    have hb := (tendsto_physicalKernel_one hp).eventually (eventually_ge_atTop (cap z))
    apply (hcap 1 hc).congr_of_eventuallyEq_of_mem _ hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp hb)] with y hy hlim
    rcases hy.2.eq_or_lt with rfl | hy'
    · exact cutoff_one p g δ
    · rw [cutoff_of_lt_one p g δ hy']
      exact min_eq_right ((hmax hy).trans (hlim hy'))
  · have hcos : Ico (-1:ℝ) 1 ∈ 𝓝[Icc (-1:ℝ) 1] c := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu hu'
      exact ⟨hu.1, hu'⟩
    have hphys := (continuousOn_physicalKernel hp.le c ⟨hc.1, h⟩).mono_of_mem_nhdsWithin hcos
    have hmin : ContinuousWithinAt (fun u => min (physicalKernel p u) (cap u)) (Icc (-1) 1) c :=
      hphys.tendsto.min (hcap c hc).tendsto
    apply hmin.congr_of_eventuallyEq_of_mem _ hc
    filter_upwards [hcos] with u hu
    exact cutoff_of_lt_one p g δ hu.2

theorem cutoff_antitone (hp : 1 < p) (hg : CutoffFamily p g) (hc : c ∈ Icc (-1:ℝ) 1) :
    AntitoneOn (fun δ => cutoff p g δ c) (Ioi 0) := by
  intro u hu v hv huv
  have hcap : 49/48 * cUpper p * g v c ≤ 49/48 * cUpper p * g u c :=
    mul_le_mul_of_nonneg_left (hg.antitone c hc hu hv huv)
      (mul_nonneg (by norm_num) (cUpper_pos hp).le)
  unfold cutoff
  split
  · exact hcap
  · exact min_le_min_left _ hcap

theorem cutoff_comparison (hp : 1 < p) (hg : CutoffFamily p g) (hδ : 0 < δ)
    (hc : c ∈ Icc (-1:ℝ) 1) (hgc : 0 ≤ g δ c) :
    cLower p * g δ c ≤ cutoff p g δ c ∧ cutoff p g δ c ≤ 49/48 * cUpper p * g δ c := by
  have hm : cLower p * g δ c ≤ 49/48 * cUpper p * g δ c :=
    mul_le_mul_of_nonneg_right ((cLower_le_cUpper hp).trans
      (le_mul_of_one_le_left (cUpper_pos hp).le (by norm_num))) hgc
  rcases hc.2.eq_or_lt with rfl | h
  · rw [cutoff_one]
    exact ⟨hm, le_rfl⟩
  · rw [cutoff_of_lt_one p g δ h]
    have hc' : c ∈ Ico (-1:ℝ) 1 := ⟨hc.1, h⟩
    exact ⟨le_min ((mul_le_mul_of_nonneg_left (hg.le_power hδ hc') (cLower_pos hp).le).trans
      (physical_comparison hp hc').1) hm, min_le_right _ _⟩

theorem cutoff_eq_physical (hp : 1 < p) (hc : c ∈ Ico (-1:ℝ) 1)
    (h : 48/49 * powerKernel (s p) c ≤ g δ c) :
    cutoff p g δ c = physicalKernel p c := by
  rw [cutoff_of_lt_one p g δ hc.2]
  apply min_eq_left
  apply (physical_comparison hp hc).2.trans
  have h' := mul_le_mul_of_nonneg_left h (cUpper_pos hp).le
  linarith

end Fisher.Scatter
