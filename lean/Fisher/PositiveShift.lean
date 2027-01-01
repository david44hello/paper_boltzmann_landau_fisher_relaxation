-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma liminf_const_mul_le {a : ℕ → ℝ≥0∞} (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    c * liminf a atTop ≤ liminf (fun n => c * a n) atTop := by
  rw [ENNReal.liminf_const_mul_of_ne_top hc]

theorem scaled_negligible {a : ℕ → ℝ≥0∞} {b : ℕ → ℝ} {u v : ℝ≥0∞} {w : ℝ}
    (hle : u ≤ liminf a atTop) (hb : Tendsto b atTop (𝓝 w)) (hw : 0 ≤ w)
    (he : v ≤ ENNReal.ofReal w * u) :
    v ≤ liminf (fun n => ENNReal.ofReal (b n) * a n) atTop := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at he
    subst he
    exact zero_le
  · refine he.trans ?_
    refine (mul_le_mul_right hle (ENNReal.ofReal w)).trans ?_
    suffices h : ∀ r : ℝ, 0 < r → r < w →
        ENNReal.ofReal r * liminf a atTop ≤ liminf (fun n => ENNReal.ofReal (b n) * a n) atTop by
      have hw_sup : ENNReal.ofReal w ≤ ⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), ENNReal.ofReal r := by
        refine le_of_forall_lt fun x hx => ?_
        rcases eq_bot_or_bot_lt x with rfl | hx0
        · obtain ⟨r, hr0, hrw⟩ := exists_between hw_pos
          have h1 : ENNReal.ofReal r ≤ ⨆ (_ : r < w), ENNReal.ofReal r :=
            le_iSup (fun (_ : r < w) => ENNReal.ofReal r) hrw
          have h2 : (⨆ (_ : r < w), ENNReal.ofReal r) ≤
              ⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), ENNReal.ofReal r :=
            le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => ⨆ (_ : r < w), ENNReal.ofReal r) r hr0
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr0) (h1.trans h2)
        · have hxt : x ≠ ⊤ := ne_top_of_lt hx
          have hxw : x.toReal < w := by
            rw [← ENNReal.ofReal_toReal hxt] at hx
            exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mp hx
          have hx0' : 0 < x.toReal := ENNReal.toReal_pos (ne_of_gt hx0) hxt
          obtain ⟨r, hxr, hrw⟩ := exists_between hxw
          have hr0 : 0 < r := hx0'.trans hxr
          have hlt : x < ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_toReal hxt]
            exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hxr
          have h1 : ENNReal.ofReal r ≤ ⨆ (_ : r < w), ENNReal.ofReal r :=
            le_iSup (fun (_ : r < w) => ENNReal.ofReal r) hrw
          have h2 : (⨆ (_ : r < w), ENNReal.ofReal r) ≤
              ⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), ENNReal.ofReal r :=
            le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => ⨆ (_ : r < w), ENNReal.ofReal r) r hr0
          exact lt_of_lt_of_le hlt (h1.trans h2)
      have hsup : ENNReal.ofReal w * liminf a atTop ≤
          ⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), ENNReal.ofReal r * liminf a atTop := by
        calc ENNReal.ofReal w * liminf a atTop
            ≤ (⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), ENNReal.ofReal r) * liminf a atTop :=
              mul_le_mul_left hw_sup _
          _ = ⨆ (r : ℝ) (_ : 0 < r) (_ : r < w), (ENNReal.ofReal r * liminf a atTop) := by
              simp_rw [ENNReal.iSup_mul]
      exact hsup.trans (iSup₂_le fun r hr0 => iSup_le fun hrw => h r hr0 hrw)
    intro r _hr0 hrw
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal r * a n ≤ ENNReal.ofReal (b n) * a n := by
      filter_upwards [hb.eventually (eventually_gt_nhds hrw)] with n hbn
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbn.le) _
    exact (liminf_const_mul_le (ENNReal.ofReal r) ENNReal.ofReal_ne_top).trans (liminf_le_liminf hev)

end Fisher
