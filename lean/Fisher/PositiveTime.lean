-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannRates

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder HolderLift

variable {f : Flow} {Q : Collision} {γ T H s θ A L κ t : ℝ} {b : Kernel}

theorem PositiveTime.root (h : PositiveTime Q γ T H f) (ht : t ∈ Ioc 0 T) :
    RootGrad (f t) (gradient (rootD (f t))) :=
  classical_root (h.classical.smooth t ht) (h.classical.positive t ht)
    (h.decay.lift.slice h.classical ht).2.1

theorem PositiveTime.ceiling (h : PositiveTime Q γ T H f) (ht : t ∈ Ioc 0 T) : 0 ≤ H :=
  (relative_entropy_nonneg (h.normalized t ht)
    (Covariance.entropy_integrable (h.normalized t ht) (h.root ht))).trans (h.entropy t ht)

theorem PositiveTime.identity (h : PositiveTime Q γ T H f) (ht : t ∈ Ioc 0 T) :
    smoothInfo (f t) = fisherInfo (gradient (rootD (f t))) - 3 :=
  Covariance.relative_info_eq (h.normalized t ht) (h.root ht)

theorem PositiveTime.control (h : PositiveTime Q γ T H f)
    (hg : γ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ht : t ∈ Ioc 0 T) :
    FiberControl (f t) (angularInfo (f t)) H ((2-γ)/θ) := by
  obtain ⟨hi,hm,hw⟩ := h.decay.lift.slice h.classical ht
  have h4 : Integrable (fun v => ‖v‖^4 * f t v) := by simpa using hi 4 (by norm_num)
  have hn := h.normalized t ht
  have hf := h.classical.smooth t ht
  have hp := h.classical.positive t ht
  have hj := pair_integrable hn hf hp hm h4 (by simpa using hw 2 (by norm_num))
  exact fiber_control hn hf hp hm h4
    (hi _ (zero_le_one.trans (order_ge_one hg hθ hθ1))) hj (h.entropy t ht)

/-- Theorem 5.2(a) given the raw Boltzmann lift and classical sphere inputs. -/
theorem positive_boltzmann (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (hl : BoltzmannLifting) (h : PositiveTime (.boltzmann b) γ T H f)
    (hθ : 0 < θ) (hθs : θ ≤ s) :
    ClosedDecay f T γ (boltzmannKappa H A s γ L) θ := by
  intro a c ha hac hcT
  obtain ⟨hγ,hg',hb,hB⟩ := r.allowed
  have hraw := hl γ L T b f hγ.le hg' hb hB r.margin.le r.cert h.classical
    h.decay.lift a c ha hac hcT
  have H' := (lifted_strong hg hb r.exponent r.subunit r.scale r.lower r.margin r.cert
    h.classical ha hac hcT hθ hθs hraw).2
  have h₁ : a ∈ Ioc 0 T := ⟨ha,hac.trans hcT⟩
  have h₂ : c ∈ Ioc 0 T := ⟨ha.trans_le hac,hcT⟩
  apply integrated_boltzmann (u := fun t => angularInfo (f t)) r.scale r.subunit r.margin
    hg' hθ hθs (h.ceiling h₁) (h.classical.strip ha hcT).1
    (fun _ ht => h.control hg' hθ (hθs.trans r.subunit.le) ⟨ha.trans_le ht.1,ht.2.trans hcT⟩)
    H'.space H'.time
  rw [h.identity h₂,h.identity h₁]
  linarith only [H'.bound]

/-- Theorem 5.2(b) given the raw Landau lift and classical sphere identities. -/
theorem positive_landau (hγ : γ ∈ Icc (-3:ℝ) 1) (hg : SphereFacts) (hl : LandauLifting)
    (h : PositiveTime .landau γ T H f) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ClosedDecay f T γ (landauKappa H γ) θ := by
  intro a c ha hac hcT
  obtain ⟨hcont,hf,hp⟩ := h.classical.strip ha hcT
  have hraw := hl γ T f hγ.1 hγ.2 h.classical h.decay a c ha hac hcT
  have hmargin : 0 < 40 - 2*γ^2 := by nlinarith [hγ.1,hγ.2]
  obtain ⟨hspace,htime,hint⟩ :=
    landau_of_lintegral hcont hf hp hmargin.le (gammaTwo_bound (fun _ hf _ => hg.calculus hf)) hraw
  have h₁ : a ∈ Ioc 0 T := ⟨ha,hac.trans hcT⟩
  have h₂ : c ∈ Ioc 0 T := ⟨ha.trans_le hac,hcT⟩
  apply integrated_landau (u := fun t => angularInfo (f t)) hγ.2 hmargin hθ hθ1
    (h.ceiling h₁) hcont
    (fun _ ht => h.control hγ.2 hθ hθ1 ⟨ha.trans_le ht.1,ht.2.trans hcT⟩) hspace htime
  rw [h.identity h₂,h.identity h₁]
  linarith only [hint]

end Fisher
