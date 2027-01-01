-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannSoft
public import Fisher.VaryingExponential

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Representative Holder Povzner
variable {b : Kernel} {γ s H T q A L C : ℝ} {g : Density}
    {F : ℕ → Flow} {p η : ℕ → ℝ} {k : ℕ → ℕ} {u : ℝ → LOne}
    {G : ℝ → V → V} {φ : ℝ → ℝ}

namespace BoltzmannSequence
variable (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L)
include h

theorem coefficient_limit :
    Tendsto (fun n => boltzmannKappa H A s (p n) L) atTop
      (𝓝 (boltzmannKappa H A s γ L)) := by
  have hc : Continuous (fun d => boltzmannKappa H A s d L) := by
    unfold boltzmannKappa boltzmannFactor holderConstant
    fun_prop (disch := norm_num)
  exact (hc.tendsto _).comp h.limit

theorem section_limit :
    ∀ᵐ e ∂eventMeasure, Tendsto
      (fun n => crossSection (p n) (perturb b (η n)) e) atTop (𝓝 (crossSection γ b e)) := by
  apply cross_tendsto h.limit
  intro x _
  simp_rw [symm_perturb]
  simpa only [zero_mul,add_zero] using
    (h.vanishing.mul_const (symm (sinePower (3/4)) x)).const_add (symm b x)

include r

theorem entropy_liminf (hl : FisherLimit F k u G φ) (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      boltzProduction γ b (u t) ≤ liminf (fun n => ENNReal.ofReal
        (boltzmannD (p (k n)) (perturb b (η (k n))) (F (k n)) t)) atTop := by
  have hs n := (h.classical (k n)).solution T hT
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_all_iff.mpr (fun n => (hs n).production),ae_restrict_mem measurableSet_Ioo]
    with t hi ht
  exact boltz_diss_liminf (F := fun n => F (k n) t) (p := p ∘ k)
    r.allowed.2.2.1 (fun n => h.angular r (k n))
    (fun n => (hs n).classical.positive _ ⟨ht.1,ht.2.le⟩) hi (hl.pointwise _ ht.1)
    (h.section_limit.mono fun _ hh => hh.comp hl.index.tendsto_atTop)

omit h in
theorem stretched (hg : SphereAnalysis) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (H : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ {g F p η k u G φ E}, BoltzmannSequence b γ s A L H g F p η →
      FisherLimit F k u G φ → 1 ≤ E →
      (∀ n, Decay.ExpEnvelope (F n) β a E) →
      ∀ t ≥ 1, relativeInfo (u t) (G t) ≤ C * E * Real.exp (-c * t ^ (β/(β+2-γ))) := by
  obtain ⟨C,hC,c,hc,hd⟩ := varying_stretched r.exponent r.subunit.le r.allowed.2.1
    (r.coefficient H) hβ ha
  exact ⟨C,hC,c,hc,fun h hl hE he => hd hl h.limit h.coefficient_limit
    (fun n => (h.kinetic n).2.le.trans zero_le_one) (h.coefficient r) hE he
    (fun n T ht => ((h.classical n).solution T ht).strip.toFiniteFlow)
    (fun n T ht => h.decay r hg n ht)⟩

end BoltzmannSequence

end Fisher
