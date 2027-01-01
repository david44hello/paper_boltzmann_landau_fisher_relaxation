-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterCutFamily

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p L : ℝ} {g : ℝ → Kernel} {Lδ : ℝ → ℝ} {δ : ℕ → ℝ} {k : ℕ}

theorem cutoffEdge_mem (hk : 1 ≤ k) : cutoffEdge k ∈ Ico (0:ℝ) 1 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold cutoffEdge
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hk' |>.trans (by norm_num)),
    sub_lt_self _ (by positivity)⟩

theorem monotoneOn_cutoffEdge : MonotoneOn cutoffEdge (Ici 1) := by
  intro j hj k _ hjk
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j from hj)
  unfold cutoffEdge
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjk)) _

theorem tendsto_cutoffEdge : Tendsto cutoffEdge atTop (𝓝 1) := by
  unfold cutoffEdge
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem eventually_cutoffTime (hp : 1 < p) (hg : CutoffFamily p g) (hL : 0 < L)
    (hlim : Tendsto Lδ (𝓝[>] 0) (𝓝 L)) (hk : 1 ≤ k) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), CutoffTime p g Lδ L k u := by
  have hη : 1 / (k:ℝ) ∈ Ioo (0:ℝ) 2 := by
    have h := cutoffEdge_mem hk
    unfold cutoffEdge at h
    constructor <;> linarith [h.1, h.2]
  have hrate := hlim.eventually (lt_mem_nhds (by linarith : 99/100 * L < L))
  filter_upwards [self_mem_nhdsWithin, hrate, hg.eventually_lower hp, hg.away hp hη]
    with u hu hr hl ha
  exact ⟨hu, le_of_lt hr, hl, ha⟩

/-- Extract a single strictly decreasing sequence meeting every prescribed
accuracy requirement, including the independent bound on the scalar limit. -/
theorem exists_strict_times (hp : 1 < p) (hg : CutoffFamily p g) (hL : 0 < L)
    (hlim : Tendsto Lδ (𝓝[>] 0) (𝓝 L)) :
    ∃ u : ℕ → ℝ, StrictAnti u ∧ Tendsto u atTop (𝓝[>] 0) ∧
      ∀ k, CutoffTime p g Lδ L (max k 2) (u k) := by
  obtain ⟨d, hd, _, ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have h : ∀ k : ℕ, ∀ᶠ n in atTop, CutoffTime p g Lδ L (max k 2) (d n) := fun k =>
    ht.eventually (eventually_cutoffTime hp hg hL hlim (by omega))
  obtain ⟨φ, hφ, hgood⟩ := extraction_forall_of_eventually h
  exact ⟨d ∘ φ, hd.comp_strictMono hφ, ht.comp hφ.tendsto_atTop, hgood⟩

theorem exists_cutoffSchedule (hp : 1 < p) (hg : CutoffFamily p g) (hL : 0 < L)
    (hlim : Tendsto Lδ (𝓝[>] 0) (𝓝 L)) :
    ∃ δ : ℕ → ℝ, CutoffSchedule p g Lδ L δ := by
  obtain ⟨u, hu, hlim', hchosen⟩ := exists_strict_times hp hg hL hlim
  refine ⟨fun k => u (max k 2), rfl, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hu.antitone (max_le_max hij le_rfl)
  · intro i hi j hj hij
    simp only [max_eq_left (show 2 ≤ i from hi), max_eq_left (show 2 ≤ j from hj)]
    exact hu hij
  · exact hlim'.congr' (eventually_atTop.2 ⟨2, fun k hk => by simp [max_eq_left hk]⟩)
  · intro k
    simpa using hchosen (max k 2)

private theorem forward_subset (hk : 1 ≤ k) :
    Icc (cutoffEdge k) 1 ⊆ Icc (-1:ℝ) 1 :=
  Icc_subset_Icc_left (le_trans (by norm_num) (cutoffEdge_mem hk).1)

theorem le_rho {b : ℕ → Kernel} {m : ℝ} (hk : 1 ≤ k)
    (h : ∀ c ∈ Icc (cutoffEdge k) 1, m ≤ b k c) : m ≤ rho b k := by
  apply le_csInf ((nonempty_Icc.mpr (cutoffEdge_mem hk).2.le).image _)
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

theorem rho_le {b : ℕ → Kernel} (hk : 1 ≤ k) (hb : ContinuousOn (b k) (Icc (-1) 1))
    {c : ℝ} (hc : c ∈ Icc (cutoffEdge k) 1) : rho b k ≤ b k c := by
  have hco := isCompact_Icc.image_of_continuousOn (hb.mono (forward_subset hk))
  exact csInf_le hco.bddBelow (mem_image_of_mem _ hc)

theorem monotoneOn_rho {b : ℕ → Kernel} (hb : ∀ k, ContinuousOn (b k) (Icc (-1) 1))
    (hm : ∀ c ∈ Icc (-1:ℝ) 1, Monotone fun k => b k c) :
    MonotoneOn (rho b) (Ici 1) := by
  intro i hi j hj hij
  apply le_rho hj
  intro c hc
  have hc' : c ∈ Icc (cutoffEdge i) 1 := ⟨(monotoneOn_cutoffEdge hi hj hij).trans hc.1, hc.2⟩
  exact (rho_le hi (hb i) hc').trans (hm c (forward_subset hj hc) hij)

/-- Uniform divergence on the shrinking intervals needs no monotonicity in
the cosine variable. -/
theorem tendsto_rho_atTop {b : ℕ → Kernel} (hp : 1 < p) (hg : CutoffFamily p g)
    (ht : Tendsto δ atTop (𝓝[>] 0))
    (hl : ∀ k, ∀ c ∈ Icc (-1:ℝ) 1, cLower p * g (δ k) c ≤ b k c) :
    Tendsto (rho b) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨a, ha, hnear⟩ := hg.near_pole (M / cLower p)
  filter_upwards [eventually_ge_atTop 1, ht.eventually hnear,
    tendsto_cutoffEdge.eventually (lt_mem_nhds ha.2)] with k hk hne he
  apply le_rho hk
  intro c hc
  have h := hne c ⟨le_trans (le_of_lt he) hc.1, hc.2⟩
  apply le_trans _ (hl k c (forward_subset hk hc))
  rw [mul_comm]
  exact (div_le_iff₀ (cLower_pos hp)).mp h

theorem CutoffSchedule.properties (hd : CutoffSchedule p g Lδ L δ) (hp : 1 < p)
    (hg : CutoffFamily p g) :
    CutoffProperties p g δ (fun k => cutoff p g (δ k)) := by
  let b : ℕ → Kernel := fun k => cutoff p g (δ k)
  have hc : ∀ k, ContinuousOn (b k) (Icc (-1) 1) := fun k =>
    continuousOn_cutoff hp hg (hd.chosen k).pos
  have hm : ∀ c ∈ Icc (-1:ℝ) 1, Monotone fun k => b k c := by
    intro c h i j hij
    exact cutoff_antitone hp hg h (hd.chosen j).pos (hd.chosen i).pos (hd.antitone hij)
  have hcomp : ∀ k, ∀ c ∈ Icc (-1:ℝ) 1,
      cLower p * g (δ k) c ≤ b k c ∧ b k c ≤ 49/48 * cUpper p * g (δ k) c := by
    intro k c h
    exact cutoff_comparison hp hg (hd.chosen k).pos h
      ((by norm_num : (0:ℝ) ≤ 48/49).trans ((hd.chosen k).lower c h))
  refine ⟨by rw [hd.first], hc, ?_, hm, ?_, hcomp, monotoneOn_rho hc hm,
    tendsto_rho_atTop hp hg hd.tendsto (fun k c h => (hcomp k c h).1)⟩
  · refine ⟨cLower p * (48/49), mul_pos (cLower_pos hp) (by norm_num), ?_⟩
    intro k
    obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) (hc k)
    refine ⟨b k z, fun c h => ⟨?_, hmax h⟩⟩
    exact (mul_le_mul_of_nonneg_left ((hd.chosen k).lower c h) (cLower_pos hp).le).trans
      (hcomp k c h).1
  · intro k hk c h
    have hle : cutoffEdge k ≤ cutoffEdge (max k 2) :=
      monotoneOn_cutoffEdge hk (le_trans hk (le_max_left _ _)) (le_max_left _ _)
    exact cutoff_eq_physical hp ⟨h.1, h.2.trans_lt (cutoffEdge_mem hk).2⟩
      ((hd.chosen k).away c ⟨h.1, h.2.trans hle⟩)

/-- The analytic cutoff construction for the physical kernel. The time
selection simultaneously preserves at least 99/100 of the limiting scalar. -/
theorem exists_cutoffs (hp : 1 < p) (hg : CutoffFamily p g) (hL : 0 < L)
    (hlim : Tendsto Lδ (𝓝[>] 0) (𝓝 L)) :
    ∃ δ : ℕ → ℝ, CutoffSchedule p g Lδ L δ ∧
      CutoffProperties p g δ (fun k => cutoff p g (δ k)) := by
  obtain ⟨δ, hd⟩ := exists_cutoffSchedule hp hg hL hlim
  exact ⟨δ, hd, hd.properties hp hg⟩

end Fisher.Scatter
