-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailTime
public import Fisher.LandauTailSobolev
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- Dual H⁴ test norm. The zero is included explicitly, and the estimates
below establish boundedness on the entire test ball. -/
def dualSize (A : Density → ℝ) := sSup (insert (0:ℝ) {x | ∃ ψ : Density,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ h4 ψ ≤ 1 ∧ x = |A ψ|})

def hNeg4 (g : Density) := dualSize (fun ψ => tested ψ g)

theorem dual_bounds {A : Density → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ : Density, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → h4 ψ ≤ 1 → |A ψ| ≤ C) :
    dualSize A ∈ Icc 0 C := by
  let S := insert (0:ℝ) {x | ∃ ψ : Density,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ h4 ψ ≤ 1 ∧ x = |A ψ|}
  have hz : 0 ∈ S := mem_insert _ _
  have hu : C ∈ upperBounds S := by
    rintro x (rfl | ⟨ψ,hψ,hc,hn,rfl⟩)
    · exact hC
    · exact h ψ hψ hc hn
  exact ⟨le_csSup ⟨C,hu⟩ hz, csSup_le ⟨0,hz⟩ hu⟩

theorem compact_integrable {ψ g : Density} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : Normalized g) : Integrable (fun v => ψ v * g v) := by
  obtain ⟨C,hC,hp,_⟩ := (h4_test hψ hc).growth
  have hi : Integrable (W g 1) := by
    by_contra h
    have he := integral_W_one hn
    rw [integral_undef h] at he
    norm_num at he
  exact (hi.norm.const_mul C).mono'
    (hψ.continuous.aestronglyMeasurable.mul (mass_integrable hn).aestronglyMeasurable)
    (ae_of_all _ (test_dominate hp _))

variable {γ T H : ℝ} {f : Flow}

theorem collision_dual (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    dualSize (fun ψ => collision ψ γ (f t)) ∈ Icc 0
      (578*embeddingConstant * (Real.sqrt (dissipation γ (f t)) + 1)) := by
  have hC := embeddingConstant_nonneg
  apply dual_bounds (by positivity)
  intro ψ hψ hcp hunit
  refine (time_test (h4_test hψ hcp) hγ hc hs hn ht).2.trans ?_
  gcongr
  exact mul_le_of_le_one_right hC hunit

/-- Half-Hölder equicontinuity in the dual test norm, with constants
depending only on the common time horizon and dissipation budget. -/
theorem hNeg4_increment (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (h₀ : EnergyTrace T f)
    (hi : IntegrableOn (fun t => dissipation γ (f t)) (Ioc 0 T))
    (hH : (∫ t in Ioc 0 T, dissipation γ (f t)) ≤ H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    hNeg4 (f b - f a) ∈ Icc 0
      (578*embeddingConstant * Real.sqrt (2*(H+T)) * Real.sqrt (b-a)) := by
  have hC := embeddingConstant_nonneg
  apply dual_bounds (by positivity)
  intro ψ hψ hcp hunit
  have hm := (time_increment (h4_test hψ hcp) hψ hγ hc hs hn h₀ hi hH ha hab hb).2
  change |tested ψ (f b - f a)| ≤ _
  have he : tested ψ (f b - f a) = tested ψ (f b) - tested ψ (f a) := by
    simp only [tested, Pi.sub_apply, mul_sub]
    exact integral_sub (compact_integrable hψ hcp (hn b ⟨ha.trans hab,hb⟩))
      (compact_integrable hψ hcp (hn a ⟨ha,hab.trans hb⟩))
  rw [he]
  refine hm.trans ?_
  gcongr
  exact mul_le_of_le_one_right hC hunit

end Fisher.LandauTail
