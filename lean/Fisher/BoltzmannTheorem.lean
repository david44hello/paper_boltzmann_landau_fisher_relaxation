-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.PositiveTime
public import Fisher.BoltzLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder HolderLift
variable {b : Kernel} {T H γ s A L θ a c p : ℝ} {f : Flow}

theorem zone_formula : BoltzLift.SphericalZoneFormula := by
  intro ξ
  exact ⟨Variation.cosine_cont.measurable.comp (measurable_const.prodMk measurable_id),
    Variation.cosine_law ξ⟩

/-- Theorem 4.4(a), including the lower endpoint and equality of the margin. -/
theorem boltzmann_lifting : BoltzmannLifting := by
  intro γ L T b f hγ h₁ hb hB hm hc hf hd a c ha hac hcT
  exact BoltzLift.boltzmann_lift hγ h₁ hb hB hm hc hf hd ha hac hcT zone_formula

theorem boltzmann_lift_real (hγ : -3 ≤ γ) (h₁ : γ ≤ 1) (hb : AngularKernel b)
    (hB : 0 < B₂ b) (hm : γ^2/4 ≤ L) (hc : Certified b L)
    (hf : Classical (.boltzmann b) γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T) :
    Integrable (fun z : ℝ × V × ℝ => raw γ (boltzmannDefect b γ) (f z.1) z.2)
      ((volume.restrict (Icc a c)).prod polarVolume) ∧
    scoreInfo (f c) + 4 * Real.pi *
      (∫ t in Icc a c, ∫ m : V, ∫ r in Ioi (0 : ℝ),
        raw γ (boltzmannDefect b γ) (f t) (m, r)) ≤ scoreInfo (f a) := by
  obtain ⟨hcont,hf',hp⟩ := hf.strip ha hcT
  have h := boltzmann_lifting γ L T b f hγ h₁ hb hB hm hc hf hd a c ha hac hcT
  apply boltzmann_raw_of_lintegral hac hcont hf' hp hb hm hc
  rw [scoreInfo_eq_fisherInfo ((hf' c ⟨hac,le_rfl⟩).differentiable (by simp)) (hp c ⟨hac,le_rfl⟩),
    scoreInfo_eq_fisherInfo ((hf' a ⟨le_rfl,hac⟩).differentiable (by simp)) (hp a ⟨le_rfl,hac⟩)]
  exact h

/-- Theorem 4.4(b). The classical solution has unit mass. The bound
uses the strict margin and kernel comparison, with no entropy ceiling. -/
theorem boltzmann_lift_power (h : SphereAnalysis)
    (hγ : -3 ≤ γ) (h₁ : γ ≤ 1) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hs : 0 < s) (hs1 : s < 1) (hA : 0 < A)
    (hlo : ScaledBelow A (symm (sinePower s)) (symm b))
    (hL : γ^2/4 < L) (hcert : Certified b L)
    (hf : Classical (.boltzmann b) γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T) (hθ : 0 < θ) (hθs : θ ≤ s) :
    IntegratedLift f a c γ θ (liftedFactor A s θ γ L) ∧
    IntegratedLift f a c γ θ (boltzmannFactor A s γ L) :=
  lifted_strong h hb hs hs1 hA hlo hL hcert hf ha hac hcT hθ hθs
    (boltzmann_lifting γ L T b f hγ h₁ hb hB hL.le hcert hf hd a c ha hac hcT)

theorem boltzmann_lift_physical (h : SphereAnalysis) (hp : 1 < p)
    (hf : Classical (.boltzmann (collisionKernel p)) (1-4*Scatter.s p) T f)
    (hd : LiftRegularity T f) (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T)
    (hθ : 0 < θ) (hθs : θ ≤ Scatter.s p) :
    IntegratedLift f a c (1-4*Scatter.s p) θ
      (boltzmannFactor (Scatter.cLower p) (Scatter.s p) (1-4*Scatter.s p)
        (best (collisionKernel p))) := by
  have hr := physical_range h hp
  obtain ⟨hγ,h₁,hb,hB⟩ := hr.allowed
  exact (boltzmann_lift_power h hγ.le h₁ hb hB hr.exponent hr.subunit hr.scale
    hr.lower hr.margin hr.cert hf hd ha hac hcT hθ hθs).2

/-- Theorem 5.2(a) on positive time, without an initial datum. -/
theorem boltzmann_ode (hg : SphereAnalysis) (hr : BoltzmannRange b γ s A L)
    (hf : PositiveTime (.boltzmann b) γ T H f) (hθ : 0 < θ) (hθs : θ ≤ s) :
    0 < boltzmannKappa H A s γ L ∧ ClosedDecay f T γ (boltzmannKappa H A s γ L) θ :=
  ⟨hr.coefficient H,positive_boltzmann hr hg boltzmann_lifting hf hθ hθs⟩

theorem boltzmann_creation (hg : SphereAnalysis) (hr : BoltzmannRange b γ s A L) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothBoltzmann b γ T H f →
      MomentAtZero f T (initialOrder γ s) → ∀ t ∈ Ioc 0 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment (initialOrder γ s) (f 0)) * creationRate γ s t :=
  hr.creation hg boltzmann_lifting H

end Fisher
