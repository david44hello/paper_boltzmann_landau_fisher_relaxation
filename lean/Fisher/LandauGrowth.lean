-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SmoothSolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {T γ H t q C : ℝ} {f : Flow}

/-- The order-two endpoint uses only conservation of energy. In the very
soft case the differential estimate starts at order four. -/
structure AdmissibleOrder (γ q : ℝ) : Prop where
  lower : 2 ≤ q
  soft : γ < 0 → 2 < q
  verySoft : γ < -2 → 4 ≤ q

theorem order_of_initial {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : initialOrder γ s ≤ q) :
    AdmissibleOrder γ q := by
  have h := (le_max_right _ _).trans hq
  exact ⟨(le_max_left _ _).trans hq,
    fun hg => lt_of_lt_of_le ((lt_div_iff₀ hs).mpr (by linarith)) h,
    fun hg => le_trans ((le_div_iff₀ hs).mpr (by linarith)) h⟩

/-- For fixed exponents the constant precedes every data, entropy, and
time quantifier. The inequality uses exactly the three regimes of 6.1. -/
def LandauPropagation (γ q C : ℝ) : Prop :=
  ∀ {T H : ℝ} {f : Flow}, SmoothSolution .landau γ T H f (landauD γ f) →
    MomentAtZero f T q → MomentGrowth f T γ 16 H C q

theorem landau_hard_growth (hγ : γ ∈ Icc (0:ℝ) 1) (hq : 2 < q) :
    ∃ C > 0, LandauPropagation γ q C := by
  obtain ⟨C,c,hC,hc,hd⟩ := LandauMoment.hard (show 1 < q/2 by linarith) hγ
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro T H f h h0 t ht
  rw [Propagated,ite_eq_left hγ.1]
  apply hard_barrier ht.1 hc hC.le (by norm_num : (0:ℝ)<16)
    ((h.weight_continuous h0).mono (Icc_subset_Icc_right ht.2))
    (weight_nonneg (h.start (ht.1.le.trans ht.2)) q)
  exact fun r hr => hd h.classical h.decay.lift h.interior r ⟨hr.1,hr.2.trans_le ht.2⟩

theorem landau_moderate_growth (hγ : γ ∈ Ico (-2:ℝ) 0) (hq : 2 < q) :
    ∃ C > 0, LandauPropagation γ q C := by
  obtain ⟨C,hC,hd⟩ := LandauMoment.moderate (show 1 < q/2 by linarith) hγ
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  refine ⟨C,hC,?_⟩
  intro T H f h h0 t ht
  rw [Propagated,ite_eq_right (not_le.mpr hγ.2),ite_eq_left hγ.1,mul_comm C]
  apply moderate_barrier ht.1 ((h.weight_continuous h0).mono (Icc_subset_Icc_right ht.2))
  exact fun r hr => hd h.classical h.decay.lift h.interior r ⟨hr.1,hr.2.trans_le ht.2⟩

theorem landau_soft_growth (hγ : γ ∈ Ico (-3:ℝ) (-2)) (hq : 4 ≤ q) :
    ∃ C > 0, LandauPropagation γ q C := by
  obtain ⟨C,hC,hd⟩ := LandauMoment.verySoft (show 2 ≤ q/2 by linarith) hγ
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  refine ⟨C,hC,?_⟩
  intro T H f h h0 t ht
  have hT := ht.1.le.trans ht.2
  rw [Propagated,ite_eq_right (by linarith [hγ.2] : ¬0 ≤ γ),
    ite_eq_right (not_le.mpr hγ.2),mul_comm C]
  apply entropy_gronwall ht.1 (h.ceiling hT) (by positivity) _ (landauD γ f)
    ((h.weight_continuous h0).mono (Icc_subset_Icc_right ht.2)) (weight_nonneg (h.start hT) q)
    _ ((LandauMoment.dissipation_continuousOn h.classical h.decay hγ).mono
      (Ioc_subset_Ioc_right ht.2))
    (fun u hu => h.entropy.nonneg _ ⟨hu.1,hu.2.trans ht.2⟩)
    (h.entropy.dissipation t ht) (h.entropy_budget ht)
  exact fun r hr => hd h.classical h.decay.lift h.interior r ⟨hr.1,hr.2.trans_le ht.2⟩

/-- Proposition 6.1(a)–(c) for Landau, with the endpoint q=2 added. -/
theorem landau_propagation (hγ : γ ∈ Icc (-3:ℝ) 1) (hq : AdmissibleOrder γ q) :
    ∃ C ≥ 0, LandauPropagation γ q C := by
  rcases le_or_gt 0 γ with h|h
  · rcases hq.lower.eq_or_lt with he|hu
    · subst q
      refine ⟨0,le_rfl,?_⟩
      intro T H f hf _ t ht
      exact growth_two hf.strip.toFiniteFlow (hf.start (ht.1.le.trans ht.2)) h t ht
    obtain ⟨C,hC,hp⟩ := landau_hard_growth ⟨h,hγ.2⟩ hu
    exact ⟨C,hC.le,hp⟩
  rcases le_or_gt (-2) γ with he|he
  · obtain ⟨C,hC,hp⟩ := landau_moderate_growth ⟨he,h⟩ (hq.soft h)
    exact ⟨C,hC.le,hp⟩
  obtain ⟨C,hC,hp⟩ := landau_soft_growth ⟨hγ.1,he⟩ (hq.verySoft he)
  exact ⟨C,hC.le,hp⟩

end Fisher
