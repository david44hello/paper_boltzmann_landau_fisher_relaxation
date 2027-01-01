-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma tendsto_ofReal_atTop :
    Tendsto ENNReal.ofReal atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro a
  rw [eventually_atTop]
  refine ⟨(a : ℝ) + 1, fun r hr => ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.coe_nonneg |>.2 (by linarith)

private lemma tendsto_prod_log_pos_pos {x y : ℝ} {u v : ℕ → ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => ENNReal.ofReal ((u n - v n) * Real.log (u n / v n))) atTop
      (𝓝 (ENNReal.ofReal ((x - y) * Real.log (x / y)))) := by
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply Tendsto.mul (hx.sub hy)
  apply (Real.continuousAt_log (div_ne_zero hx0.ne' hy0.ne')).tendsto.comp
  exact hx.div hy hy0.ne'

private lemma tendsto_prod_log_zero_pos {y : ℝ} {u v : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hy0 : 0 < y)
    (hx : Tendsto u atTop (𝓝 0)) (hy : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => (u n - v n) * Real.log (u n / v n)) atTop atTop := by
  have hlog : Tendsto (fun n => Real.log (u n / v n)) atTop atBot := by
    have hlog_u : Tendsto (fun n => Real.log (u n)) atTop atBot := by
      have hu_gt : Tendsto u atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall hu⟩
      exact Real.tendsto_log_nhdsGT_zero.comp hu_gt
    have hlog_v : Tendsto (fun n => Real.log (v n)) atTop (𝓝 (Real.log y)) :=
      (Real.continuousAt_log hy0.ne').tendsto.comp hy
    have hsub_log : Tendsto (fun n => Real.log (u n) - Real.log (v n)) atTop atBot := by
      simpa [sub_eq_add_neg] using hlog_u.atBot_add hlog_v.neg
    have heq : (fun n => Real.log (u n / v n)) = (fun n => Real.log (u n) - Real.log (v n)) := by
      ext n
      exact Real.log_div (hu n).ne' (hv n).ne'
    rw [heq]
    exact hsub_log
  have hsub : Tendsto (fun n => u n - v n) atTop (𝓝 (-y)) := by
    have := hx.sub hy
    rwa [zero_sub] at this
  exact Filter.Tendsto.neg_mul_atBot (neg_lt_zero.mpr hy0) hsub hlog

private lemma tendsto_prod_log_pos_zero {x : ℝ} {u v : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hx0 : 0 < x)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => (u n - v n) * Real.log (u n / v n)) atTop atTop := by
  have hsym : (fun n => (u n - v n) * Real.log (u n / v n)) =
      (fun n => (v n - u n) * Real.log (v n / u n)) := by
    ext n
    rw [Real.log_div (hu n).ne' (hv n).ne', Real.log_div (hv n).ne' (hu n).ne']
    ring
  rw [hsym]
  exact tendsto_prod_log_zero_pos hv hu hx0 hy hx

theorem production_lower {x y : ℝ} {u v : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y)) :
    extendedProduction x y ≤
      liminf (fun n => ENNReal.ofReal ((u n - v n)*Real.log (u n / v n))) atTop := by
  have hx_nonneg : 0 ≤ x := ge_of_tendsto hx (Eventually.of_forall fun n => (hu n).le)
  have hy_nonneg : 0 ≤ y := ge_of_tendsto hy (Eventually.of_forall fun n => (hv n).le)
  rcases hx_nonneg.eq_or_lt with rfl | hx_pos <;> rcases hy_nonneg.eq_or_lt with rfl | hy_pos
  · simp [extendedProduction]
  · have h_cond : (0 = (0 : ℝ) ∧ y ≠ 0) ∨ ((0 : ℝ) ≠ 0 ∧ y = 0) := Or.inl ⟨rfl, hy_pos.ne'⟩
    rw [extendedProduction, if_pos h_cond]
    have hlim : Tendsto (fun n => ENNReal.ofReal ((u n - v n) * Real.log (u n / v n))) atTop (𝓝 ⊤) :=
      tendsto_ofReal_atTop.comp (tendsto_prod_log_zero_pos hu hv hy_pos hx hy)
    rw [hlim.liminf_eq]
  · have h_cond : (x = 0 ∧ (0 : ℝ) ≠ 0) ∨ (x ≠ 0 ∧ (0 : ℝ) = 0) := Or.inr ⟨hx_pos.ne', rfl⟩
    rw [extendedProduction, if_pos h_cond]
    have hlim : Tendsto (fun n => ENNReal.ofReal ((u n - v n) * Real.log (u n / v n))) atTop (𝓝 ⊤) :=
      tendsto_ofReal_atTop.comp (tendsto_prod_log_pos_zero hu hv hx_pos hx hy)
    rw [hlim.liminf_eq]
  · have h_cond : ¬ ((x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0)) := by
      push_neg
      exact ⟨fun h => absurd h hx_pos.ne', fun _ => hy_pos.ne'⟩
    rw [extendedProduction, if_neg h_cond]
    have hlim := tendsto_prod_log_pos_pos hx_pos hy_pos hx hy
    rw [hlim.liminf_eq]

end Fisher
