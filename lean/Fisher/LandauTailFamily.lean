-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailFixed
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- The radius-indexed supremum on the common time interval, extended
by zero for measurability on the full real line. -/
def supremum (T : ℝ) (F : ℕ → Flow) (R t : ℝ) :=
  ⨆ i, (Icc 0 T).indicator (fun r => tail R (F i r)) t

def dyadic (T : ℝ) (F : ℕ → Flow) (n : ℕ) := supremum T F (2^n)

variable {T : ℝ} {F : ℕ → Flow}

theorem supremum_eq (F : ℕ → Flow) (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    supremum T F R t = ⨆ i, tail R (F i t) := by
  simp only [supremum, indicator_of_mem ht]

theorem tail_le_supremum (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t))
    (i : ℕ) (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tail R (F i t) ≤ supremum T F R t := by
  rw [supremum_eq F R ht]
  refine le_ciSup (f := fun j => tail R (F j t)) ?_ i
  exact ⟨3, forall_mem_range.mpr fun j => (tail_bounds (hn j t ht) R).2⟩

theorem supremum_bounds (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t))
    (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : supremum T F R t ∈ Icc 0 3 := by
  refine ⟨(tail_bounds (hn 0 t ht) R).1.trans (tail_le_supremum hn 0 R ht), ?_⟩
  rw [supremum_eq F R ht]
  exact ciSup_le (fun i => (tail_bounds (hn i t ht) R).2)

theorem measurable_cut_time {u : ℝ → ℝ} (h : ContinuousOn u (Ioc 0 T)) :
    Measurable ((Icc 0 T).indicator u) := by
  classical
  have hm := h.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Ioc
  have he : (Icc 0 T).indicator u = fun t =>
      if t = 0 then (Icc 0 T).indicator u 0 else
        (Ioc 0 T).piecewise u (fun _ => 0) t := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    have hiff : t ∈ Icc 0 T ↔ t ∈ Ioc 0 T :=
      and_congr_left' ⟨fun h' => lt_of_le_of_ne h' (Ne.symm ht), le_of_lt⟩
    simp only [ite_eq_right ht, indicator, piecewise, hiff]
  rw [he]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hm

theorem measurable_supremum (hc : ∀ i, Classical .landau 0 T (F i))
    (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t))
    (R : ℝ) : Measurable (supremum T F R) :=
  Measurable.iSup fun i => measurable_cut_time (continuous_tail (hc i) (hn i) R)

theorem integrable_supremum (hc : ∀ i, Classical .landau 0 T (F i))
    (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t))
    (R : ℝ) : IntegrableOn (supremum T F R) (Icc 0 T) := by
  refine (integrableOn_const (C := (3:ℝ)) measure_Icc_lt_top.ne).mono'
    (measurable_supremum hc hn R).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := supremum_bounds hn R ht
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- The supremum can be taken after integrating each solution separately. -/
theorem family_recursion {R : ℝ} (hR : 0 < R)
    (hc : ∀ i, Classical .landau 0 T (F i))
    (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t))
    (hs : ∀ i, SchwartzStrips T (F i)) (h₀ : ∀ i, EnergyTrace T (F i))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    supremum T F (2*R) t ≤ supremum T F R 0 +
      (48*profileBound) * ∫ u in Ioc 0 t, supremum T F R u := by
  rw [supremum_eq F _ ht]
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun _ hu => ⟨hu.1.le,hu.2.trans ht.2⟩
  refine ciSup_le (fun i => (fixed_recursion hR (hc i) (hn i) (hs i) (h₀ i) t ht).trans ?_)
  refine add_le_add (tail_le_supremum hn i R ⟨le_rfl,ht.1.trans ht.2⟩)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) profileBound_pos.le))
  refine integral_mono_ae ((tail_in_time (hc i) (hn i) R).mono_set hsub)
    ((integrable_supremum hc hn R).mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact tail_le_supremum hn i R (hsub hu)

end Fisher.LandauTail
