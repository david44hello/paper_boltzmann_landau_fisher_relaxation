-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

/-- Quantitative diagonal choice for the Maxwell endpoint. -/
theorem diagonal_choice (A B C q : ℕ → ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hq : ∀ n, 0 < q n) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, 0 < j n) ∧
      Tendsto (fun n => -(1 / (j n:ℝ))) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 / (j n:ℝ) < min (min (s/2) (1/2)) (min (1 / q n) (Real.sqrt L)) ∧
        1 / (j n:ℝ) * (1+q n) * (A n + B n*C n*n) ≤ 1 / ((n:ℝ)+1) := by
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hcast)
  have hex : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, 0 < k ∧
      1 / (k : ℝ) < min (min (s/2) (1/2)) (min (1 / q n) (Real.sqrt L)) ∧
      1 / (k : ℝ) * (1+q n) * (A n + B n*C n*n) ≤ 1 / ((n:ℝ)+1) := by
    intro n
    have hsmall : 0 < min (min (s/2) (1/2)) (min (1 / q n) (Real.sqrt L)) :=
      lt_min (lt_min (by positivity) (by norm_num))
        (lt_min (one_div_pos.mpr (hq n)) (Real.sqrt_pos.mpr hL))
    have hright : 0 < 1 / ((n : ℝ) + 1) := by
      positivity
    have hprod : Tendsto
        (fun k : ℕ => 1 / (k : ℝ) * (1+q n) * (A n + B n*C n*n))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((ht.mul_const (1 + q n)).mul_const (A n + B n*C n*n))
    apply eventually_atTop.1
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_order.1 ht).2 _ hsmall,
      (tendsto_order.1 hprod).2 _ hright] with k hk hk₁ hk₂
    exact ⟨hk, hk₁, le_of_lt hk₂⟩
  choose N hN using hex
  let j : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (N 0)
      (fun n prev => max (N (n + 1)) (prev + 1))
  have hNj : ∀ n, N n ≤ j n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left (N (n + 1)) (j n + 1)
  have hj : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (j n))
      (le_max_right (N (n + 1)) (j n + 1))
  refine ⟨j, hj, fun n => (hN n (j n) (hNj n)).1, ?_,
    fun n => (hN n (j n) (hNj n)).2⟩
  simpa only [Function.comp_def, neg_zero] using (ht.comp hj.tendsto_atTop).neg

end Fisher
