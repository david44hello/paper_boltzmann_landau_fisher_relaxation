-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailInitial
public import Fisher.LandauTailDual
@[expose] public section

/-!
# Maxwell energy tails and weak Landau time estimates

The radius in `dyadic T F n` is 2^n. The supremum runs over all solutions
in the family and is extended by zero outside the time interval. For the
initial limit, `dyadic_initial` uses convergence in energy-weighted L¹.
The time-zero trace needed in the recursion follows from
`trace_of_energy_L1` or from weak continuity against compact smooth tests.

For all soft potentials through Maxwell, `time_test` and `collision_L2`
control each collision pairing. The dual estimate `hNeg4_increment`
uses the Fourier H⁴ test norm and a common dissipation budget.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Fisher.LandauTail

/-- Inputs to the scalar dyadic energy recursion. The supremum is over
solutions, with the dyadic index independent of the solution index. -/
theorem dyadic_recursion :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {F : ℕ → Flow}, 0 < T →
      (∀ i, Classical .landau 0 T (F i)) →
      (∀ i t, t ∈ Icc 0 T → Normalized (F i t)) →
      (∀ i, SchwartzStrips T (F i)) → (∀ i, EnergyTrace T (F i)) →
      (∀ n, Measurable (dyadic T F n)) ∧
      (∀ n t, t ∈ Icc 0 T → dyadic T F n t ∈ Icc 0 3) ∧
      (∀ n t, t ∈ Icc 0 T → dyadic T F (n+1) t ≤ dyadic T F n 0 +
        C * ∫ u in Ioc 0 t, dyadic T F n u) := by
  refine ⟨48*profileBound, mul_pos (by norm_num) profileBound_pos, ?_⟩
  intro T F _ hc hn hs h₀
  refine ⟨fun n => measurable_supremum hc hn (2^n),
    fun n _ ht => supremum_bounds hn (2^n) ht, ?_⟩
  intro n t ht
  unfold dyadic
  rw [pow_succ']
  exact family_recursion (by positivity) hc hn hs h₀ t ht

end Fisher.LandauTail
