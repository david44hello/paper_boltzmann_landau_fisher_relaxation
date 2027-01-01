-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RateLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo
variable {g : Density} {U : ℕ → Density} {F : ℕ → Flow} {q γ s H T a B C t : ℝ}

/-- The uniform entropy budget for the compactness argument is fixed
before choosing the sequence. -/
theorem uniform_initial (hn : Normalized g)
    (hi : Integrable (fun v => g v * Real.log (g v / gauss v))) (hh : entropy g ≤ H) :
    ∃ U : ℕ → Density, InitApprox.Approximation g U ∧ ∀ n, entropy (U n) ≤ H+1 := by
  obtain ⟨V,h⟩ := InitApprox.initial_approximation hn hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.entropy_limit.eventually (ge_mem_nhds (hh.trans_lt (lt_add_one H))))
  let k : ℕ → ℕ := fun n => n+N
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have he {f : Density} {W : ℕ → Density} (w : InitApprox.Recovery f W) :
      InitApprox.Recovery f (W ∘ k) :=
    ⟨w.base,fun n => w.integrable (k n),w.integral.comp hk,w.distance.comp hk⟩
  exact ⟨V ∘ k,⟨hn,fun n => h.prepared (k n),h.pointwise.mono (fun v hv => hv.comp hk),
    he h.entropy_recovery,fun hw hi => he (h.weighted hw hi),
    fun hw hn hi n => h.moment_bound hw hn hi (k n)⟩,fun n => hN _ (Nat.le_add_left _ _)⟩

theorem converge_moment_rate {K r : ℝ}
    (ha : InitApprox.Approximation g (fun n => F n 0)) (hi : FiniteMoment q g)
    (h : ∀ᶠ n in atTop, smoothInfo (F n t) ≤ K * (1 + weightMoment q (F n 0)) * r) :
    Rate F t (K * (1 + weightMoment q g) * r) :=
  ⟨_,h,((((ha.polynomial q hi).2.2).const_add 1).const_mul K).mul_const r⟩

theorem uniform_moment (ha : InitApprox.Approximation g (fun n => F n 0))
    (hi : FiniteMoment q g) (hB : 0 < B) (hC : 0 ≤ C)
    (hm : ∀ n, MomentGrowth (F n) T γ B H C q) :
    ∃ M, ∀ n, ∀ t ∈ Ioc 0 T, weightMoment q (F n t) ≤ M := by
  let D := weightMoment q g + InitApprox.weightError (fun v => bracket v ^ q)
  have hd (n : ℕ) : weightMoment q (F n 0) ≤ D :=
    ha.moment_bound (InitApprox.polynomial_weight q)
      (fun v => Real.rpow_nonneg (InitApprox.bracket_pos v).le _) hi n
  refine ⟨Propagated γ B H C D T,fun n t ht => (hm n t ht).trans ?_⟩
  unfold Propagated
  have h := hd n
  have h' := ht.2
  split_ifs <;> gcongr

theorem uniform_tight (ha : InitApprox.Approximation g (fun n => F n 0))
    (hi : FiniteMoment q g) (hq : 2 < q) (hB : 0 < B) (hC : 0 ≤ C)
    (hs : ∀ n, FiniteFlow (F n) T) (hm : ∀ n, MomentGrowth (F n) T γ B H C q)
    (hp : 0 < a) : TightEnergy (fun n (t : Icc a T) => F n t) := by
  obtain ⟨M,hM⟩ := uniform_moment ha hi hB hC hm
  have ht (t : Icc a T) : (t:ℝ) ∈ Ioc 0 T := ⟨hp.trans_le t.property.1,t.property.2⟩
  exact tight_of_moment hq (fun n t => (hs n).normalized _ (ht t))
    (fun n t => (hs n).weight (ht t) (by linarith))
    (fun n t => hM n t (ht t))

end Fisher
