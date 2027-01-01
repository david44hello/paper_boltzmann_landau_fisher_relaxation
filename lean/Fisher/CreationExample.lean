-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.RoughExample
public import Fisher.WeakEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

namespace RoughExample
open RoughInfo

/-- This datum has a positive-measure vacuum, no finite square-root
gradient, and every polynomial moment. -/
theorem rough_all : 0 < volume {v : V | datum v = 0} ∧
    ¬ (∃ G, RootGrad datum G) ∧ ∀ q : ℝ, RoughData datum q (Real.log 2) :=
  ⟨datum_zero_set,datum_no_rootGrad,
    fun q => ⟨datum_normalized,datum_moments q,datum_log_integrable,datum_entropy.le⟩⟩

/-- Instantaneous regularization at the Coulomb endpoint. -/
theorem coulomb (hs : SphereFacts) (hc : LandauTheory) :
    ∃ (K : ℝ) (F : ℕ → Flow) (u : ℝ → LOne) (G : ℝ → V → V),
      0 < K ∧ LandauSolution (-3) (Real.log 2) K datum F u G ∧
      (∀ t > 0, RootGrad (u t) (G t) ∧ MemLp (u t : Density) 3 volume) ∧
      ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * relativeInfo (u t) (G t)) atTop (𝓝 0) := by
  have hγ : (-3:ℝ) ∈ Icc (-3:ℝ) 0 := by norm_num
  obtain ⟨K,hK,h⟩ := landau_creation_weak hs hc hγ (Real.log 2)
  obtain ⟨F,u,G,hw⟩ := h datum (rough_all.2.2 _)
  exact ⟨K,F,u,G,hK,hw,fun t ht => ⟨(hw.solution.estimate t ht).rootGrad,
    (hw.solution.estimate t ht).l3_mem⟩,
    landau_rough_all_orders hs hγ hw (fun q _ => datum_moments q)⟩

/-- The same discontinuous datum for the physical Boltzmann kernels,
including the Maxwell case p = 4. -/
theorem physical (hs : SphereAnalysis) (hc : BoltzmannTheory)
    {p : ℝ} (hp : 1 < p) (hp' : p ≤ 4) :
    let s := Scatter.s p
    let b := collisionKernel p
    ∃ (K : ℝ) (F : ℕ → Flow) (u : ℝ → LOne) (G : ℝ → V → V),
      0 < K ∧ BoltzmannSolution b (1-4*s) s (Scatter.cLower p) (best b)
        (Real.log 2) K datum F u G ∧
      (∀ t > 0, RootGrad (u t) (G t) ∧ MemLp (u t : Density) 3 volume) ∧
      ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * relativeInfo (u t) (G t)) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := physical_creation_weak hs hc hp hp' (Real.log 2)
  obtain ⟨F,u,G,hw⟩ := h datum (rough_all.2.2 _)
  have hγ : 1-4*Scatter.s p ≤ 0 := by
    unfold Scatter.s
    have hpos : 0 < p := by linarith
    field_simp
    linarith
  exact ⟨K,F,u,G,hK,hw,fun t ht => ⟨(hw.solution.estimate t ht).rootGrad,
    (hw.solution.estimate t ht).l3_mem⟩,
    boltzmann_rough_all_orders hs (physical_range hs hp) hγ hw (fun q _ => datum_moments q)⟩

end RoughExample

end Fisher
