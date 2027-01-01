-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.LandauGrowth
public import Fisher.GronwallMeas

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open LandauMoment
variable {Q : Collision} {T γ H q k C B u : ℝ} {f : Flow} {D : ℝ → ℝ}

/-- Mean value bound on a compact positive-time strip. -/
theorem absolutely_continuous_of_bounded {m d : ℝ → ℝ} {a b A : ℝ}
    (hab : a < b) (hc : ContinuousOn m (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt m (d x) x)
    (hb : ∀ x ∈ Ioo a b, |d x| ≤ A) : AbsolutelyContinuousOnInterval m a b := by
  have ha : 0 ≤ A := (abs_nonneg _).trans (hb _ (show (a+b)/2 ∈ Ioo a b from
    ⟨by linarith,by linarith⟩))
  have bound (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      dist (m y) (m x) ≤ A * dist y x := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope m d hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) (fun w hw => hd w
        ⟨hx.1.trans_lt hw.1,hw.2.trans_le hy.2⟩)
    have h := hb z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩
    rw [he,abs_div] at h
    rw [Real.dist_eq,Real.dist_eq]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))).mp h
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨A,ha⟩)
  rw [uIcc_of_le hab.le]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · rw [dist_comm,dist_comm x y]
    exact bound x y hx hy h
  · simp
  · exact bound y x hy hx h

theorem SmoothSolution.regular_moment (h : SmoothSolution Q γ T H f D)
    (hm : MomentAtZero f T (2*k))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => weightMoment (2*k) (f r))
      (weightMoment (2*k) (timeD T f t)) t)
    (hu : u ∈ Ioc 0 T) :
    ∀ a ∈ Ioo 0 u, AbsolutelyContinuousOnInterval (fun r => weightMoment (2*k) (f r)) a u := by
  intro a ha
  obtain ⟨g,hg,hb⟩ := strip_bound (h.decay 0).2.1 ha.1 ha.2.le hu.2 k
  refine absolutely_continuous_of_bounded (d := fun r => weightMoment (2*k) (timeD T f r))
    (A := ∫ v, g v) ha.2
    ((h.weight_continuous hm).mono (Icc_subset_Icc ha.1.le hu.2))
    (fun r hr => hd r ⟨ha.1.trans hr.1,hr.2.trans_le hu.2⟩) ?_
  intro r hr
  rw [← integral_W,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hg (ae_of_all _ fun v => hb v r ⟨hr.1.le,hr.2.le⟩)

theorem SmoothSolution.very_soft_growth (h : SmoothSolution Q γ T H f D)
    (hm : MomentAtZero f T (2*k)) (hC : 0 ≤ C) (hB : 0 < B) (hγ : γ < -2)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => weightMoment (2*k) (f r))
      (weightMoment (2*k) (timeD T f t)) t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ D t * weightMoment (2*k) (f t) + B*C) :
    MomentGrowth f T γ B H C (2*k) := by
  intro t ht
  rw [Propagated,ite_eq_right (by linarith : ¬0 ≤ γ),ite_eq_right (not_le.mpr hγ),mul_comm C]
  exact entropy_growth ht.1 (mul_nonneg hB.le hC) _ D
    ((h.weight_continuous hm).mono (Icc_subset_Icc_right ht.2))
    (weight_nonneg (h.start (ht.1.le.trans ht.2)) _)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hb)
    (h.regular_moment hm hd ht)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      h.entropy.nonneg _ ⟨hr.1,hr.2.trans ht.2⟩)
    (h.entropy.dissipation t ht) (h.entropy_budget ht)

end Fisher
