-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.Static
public import Fisher.HolderLift
public import Fisher.FlowBounds
public import Fisher.AngularResults

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder HolderLift

def LandauLifting : Prop :=
  ∀ (γ T : ℝ) (f : Flow), -3 ≤ γ → γ ≤ 1 →
    Classical .landau γ T f → SchwartzStrips T f →
    ∀ a c : ℝ, 0 < a → a ≤ c → c ≤ T → RawLift γ (landauDefect γ) f a c

structure StripData (f : Flow) (T H : ℝ) : Prop extends FiniteFlow f T where
  root : ∀ t ∈ Ioc 0 T, MemLp (gradient (rootD (f t))) 2 volume
  pair : ∀ t ∈ Ioc 0 T, PairIntegrable (f t)
  ent : ∀ t ∈ Ioc 0 T, entropy (f t) ≤ H

variable {Q : Collision} {T H γ s θ κ L A : ℝ} {b : Kernel} {f : Flow}

theorem StripData.control (hd : StripData f T H) (hc : Classical Q γ T f)
    (hg : γ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    FiberControl (f t) (angularInfo (f t)) H ((2-γ)/θ) := by
  have h4 : Integrable (fun v => ‖v‖ ^ 4 * f t v) := by
    simpa using hd.finite t ht (4:ℝ) (by norm_num)
  exact fiber_control (hd.normalized t ht) (hc.smooth t ht) (hc.positive t ht) (hd.root t ht)
    h4 (hd.finite _ ht _ (order_ge_one hg hθ hθ1)) (hd.pair t ht) (hd.ent t ht)

theorem StripData.identity (hd : StripData f T H) (hc : Classical Q γ T f)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    smoothInfo (f t) = fisherInfo (gradient (rootD (f t))) - 3 :=
  Covariance.relative_info_eq (hd.normalized t ht)
    (classical_root (hc.smooth t ht) (hc.positive t ht) (hd.root t ht))

theorem Classical.strip (hc : Classical Q γ T f) {a c : ℝ} (ha : 0 < a) (hcT : c ≤ T) :
    ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ) ∧
    (∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t)) ∧ (∀ t ∈ Icc a c, ∀ v, 0 < f t v) := by
  have sub : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hcT⟩
  exact ⟨hc.continuous.mono (prod_mono sub (Subset.refl _)),
    fun t ht => hc.smooth t (sub ht), fun t ht => hc.positive t (sub ht)⟩

/-- Theorem 5.2(a), with the raw lift and spherical inputs displayed. -/
theorem universal_boltzmann (hγ : -3 < γ) (hg : γ ≤ 1) (hH : 0 ≤ H)
    (hs : 0 < s) (hs1 : s < 1) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hA : 0 < A) (hlo : ScaledBelow A (symm (sinePower s)) (symm b))
    (hL : γ^2/4 < L) (hcert : Certified b L)
    (hc : Classical (.boltzmann b) γ T f) (hr : SchwartzStrips T f)
    (hd : StripData f T H) (hlift : BoltzmannLifting)
    (hsub : Subordination s) (hheat : ∀ g, PositiveSphere g → EvenSphere g → HeatTheory g)
    (hθ : 0 < θ) (hθs : θ ≤ s) :
    FisherDecay f T γ (boltzmannKappa H A s γ L) θ := by
  intro a c ha hac hcT
  obtain ⟨hcont,hf,hp⟩ := hc.strip ha hcT
  have hraw := hlift γ L T b f hγ.le hg hb hB hL.le hcert hc hr.lift a c ha hac.le hcT
  have hK (g : Density) (hgf : PositiveSphere g) (he : EvenSphere g) (q : ℝ) (hq : 0 < q)
      (hqs : q ≤ s) :
      A * (1/(54400*(1-s))) * sMass g ^ (-q) * sFisher g ^ (1+q) ≤ jumpK b g := by
    have hfin := (sine_kernel hs hs1).pairAdmissible g hgf he
    have hlin := angular_general hA hgf he hfin (hb.pairAdmissible g hgf he) hlo
    have hl := (angular_strong hs hs1 hq hqs hgf (hheat g hgf he) hfin
      hsub.exactKernel (weight_finite hs hs1)).2
    simp only [uniformConstant] at hl
    rw [mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hA.le).trans hlin
  obtain ⟨hspace,htime,hint⟩ :=
    boltzmann_of_lintegral hac.le hcont hf hp hb hA hs1 hθ hθs hL hcert hK hraw
  apply integrated_boltzmann (u := fun t => angularInfo (f t)) hA hs1 hL hg hθ hθs hH hcont
    (fun _ ht => hd.control hc hg hθ (hθs.trans hs1.le) ⟨ha.trans_le ht.1,ht.2.trans hcT⟩)
    hspace htime
  rw [hd.identity hc ⟨ha.trans hac,hcT⟩, hd.identity hc ⟨ha,hac.le.trans hcT⟩]
  linarith only [hint]

/-- Theorem 5.2(b), including the Coulomb parameter. -/
theorem universal_landau (hγ : -3 ≤ γ) (hg : γ ≤ 1) (hH : 0 ≤ H)
    (hc : Classical .landau γ T f) (hr : SchwartzStrips T f)
    (hd : StripData f T H) (hlift : LandauLifting)
    (hrd : ∀ g : Density, PositiveSphere g → EvenSphere g → RoundCalculus g)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    FisherDecay f T γ (landauKappa H γ) θ := by
  intro a c ha hac hcT
  obtain ⟨hcont,hf,hp⟩ := hc.strip ha hcT
  have hraw := hlift γ T f hγ hg hc hr a c ha hac.le hcT
  have hmargin : 0 < 40 - 2*γ^2 := by
    nlinarith [mul_nonneg (show 0 ≤ γ+3 by linarith) (show 0 ≤ 3-γ by linarith)]
  obtain ⟨hspace,htime,hint⟩ :=
    landau_of_lintegral hcont hf hp hmargin.le (gammaTwo_bound hrd) hraw
  apply integrated_landau (u := fun t => angularInfo (f t)) hg hmargin hθ hθ1 hH hcont
    (fun _ ht => hd.control hc hg hθ hθ1 ⟨ha.trans_le ht.1,ht.2.trans hcT⟩) hspace htime
  rw [hd.identity hc ⟨ha.trans hac,hcT⟩, hd.identity hc ⟨ha,hac.le.trans hcT⟩]
  linarith only [hint]

end Fisher
