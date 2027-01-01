-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma tendsto_term (a : ℕ → ℝ) (h : a 0 = 1) (n : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (-t * (n * (n + 1 : ℝ))) * a n) atTop
      (𝓝 (if n = 0 then 1 else 0)) := by
  by_cases hn : n = 0
  · subst hn
    simp [h]
  · simp only [hn, ↓reduceIte]
    have hc : 0 < (n : ℝ) * (n + 1 : ℝ) := by positivity
    have h1 : Tendsto (fun t : ℝ => t * ((n : ℝ) * (n + 1 : ℝ))) atTop atTop :=
      Tendsto.atTop_mul_const hc tendsto_id
    have h2 : Tendsto (fun t : ℝ => -(t * ((n : ℝ) * (n + 1 : ℝ)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h2' : Tendsto (fun t : ℝ => -t * ((n : ℝ) * (n + 1 : ℝ))) atTop atBot := by
      simpa only [neg_mul] using h2
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t * ((n : ℝ) * (n + 1 : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2'
    simpa using h3.mul_const (a n)

private lemma bound_term (a : ℕ → ℝ) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    ‖Real.exp (-t * (n * (n + 1 : ℝ))) * a n‖ ≤ ‖Real.exp (-(n : ℝ) * (n + 1)) * a n‖ := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : -t * ((n : ℝ) * (n + 1 : ℝ)) ≤ -(n : ℝ) * (n + 1 : ℝ) := by
    have hnn : 0 ≤ (n : ℝ) * (n + 1 : ℝ) := by positivity
    have hmul : 1 * ((n : ℝ) * (n + 1 : ℝ)) ≤ t * ((n : ℝ) * (n + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_right ht hnn
    linarith
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (norm_nonneg _)

theorem series_at_infty (a : ℕ → ℝ) (h : a 0 = 1)
    (hs : Summable (fun n : ℕ => Real.exp (-(n:ℝ)*(n+1)) * a n)) :
    Tendsto (fun t : ℝ => ∑' n : ℕ, Real.exp (-t*(n*(n+1:ℝ))) * a n) atTop (𝓝 1) := by
  have hsum : (∑' n : ℕ, (if n = 0 then (1 : ℝ) else 0)) = 1 := tsum_ite_eq 0 1
  have htend :
      Tendsto (fun t : ℝ => ∑' n : ℕ, Real.exp (-t * (n * (n + 1 : ℝ))) * a n) atTop
        (𝓝 (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm (tendsto_term a h) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht n
    exact bound_term a t ht n
  rwa [hsum] at htend

end Fisher
