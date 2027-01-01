-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannTheorem
public import Fisher.BoltzmannEntropyLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder HolderLift

variable {b k : Kernel} {s t A a L U γ T H θ δ : ℝ} {f : Flow}

def mixedKernel (b k : Kernel) (δ : ℝ) : Kernel := fun x => b x + δ*k x

theorem mix_pairCost {g : Pair → ℝ}
    (hi : Integrable (pairCost g b) pairMeasure)
    (hj : Integrable (pairCost g k) pairMeasure) (δ : ℝ) :
    (∫ z, pairCost g (mixedKernel b k δ) z ∂pairMeasure) =
      (∫ z, pairCost g b z ∂pairMeasure) + δ * ∫ z, pairCost g k z ∂pairMeasure := by
  rw [← integral_const_mul,← integral_add hi (hj.const_mul δ)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [mixedKernel,pairCost]
  ring

theorem mix_angular (hb : AngularKernel b) (hk : AngularKernel k) (hd : 0 ≤ δ) :
    AngularKernel (mixedKernel b k δ) ∧ B₂ (mixedKernel b k δ) = B₂ b + δ * B₂ k := by
  have he : (fun c => (1-c^2)*mixedKernel b k δ c) =
      fun c => (1-c^2)*b c + δ*((1-c^2)*k c) := by
    ext c
    simp only [mixedKernel]
    ring
  have hi := hb.2.2.add (hk.2.2.const_mul δ)
  refine ⟨⟨hb.1.add (measurable_const.mul hk.1),
    fun c hc => add_nonneg (hb.2.1 _ hc) (mul_nonneg hd (hk.2.1 _ hc)),by rw [he]; exact hi⟩,?_⟩
  unfold B₂
  rw [he,integral_add hb.2.2 (hk.2.2.const_mul δ), integral_const_mul]
  ring

theorem mix_jumps {g : Density} (hb : AngularKernel b) (hk : AngularKernel k)
    (hg : PositiveSphere g) (he : EvenSphere g) (δ : ℝ) :
    jumpK (mixedKernel b k δ) g = jumpK b g + δ*jumpK k g ∧
    jumpH (mixedKernel b k δ) g = jumpH b g + δ*jumpH k g :=
  let h := hb.pairAdmissible g hg he
  let h' := hk.pairAdmissible g hg he
  ⟨mix_pairCost h.curvature h'.curvature δ,mix_pairCost h.hellinger h'.hellinger δ⟩

theorem mix_certificate (hb : AngularKernel b) (hk : AngularKernel k) (hd : 0 ≤ δ)
    (hL : Certified b L) (hU : Certified k U) : Certified (mixedKernel b k δ) (min L U) := by
  intro g hg he
  obtain ⟨h₁,h₂⟩ := mix_jumps hb hk hg he δ
  refine ⟨(mix_angular hb hk hd).1.pairAdmissible g hg he,?_⟩
  rw [h₁,h₂,mul_add,mul_left_comm (min L U) δ]
  exact add_le_add ((hL.weaken hb.2.1 (min_le_left L U) _ hg he).2)
    (mul_le_mul_of_nonneg_left (hU.weaken hk.2.1 (min_le_right L U) _ hg he).2 hd)

theorem mix_defect (hb : AngularKernel b) (hk : AngularKernel k) (hd : 0 ≤ δ)
    (hU : Certified k U) (hγ : γ^2/4 ≤ U) {g : Density} (hg : PositiveSphere g) (he : EvenSphere g) :
    boltzmannDefect b γ g ≤ boltzmannDefect (mixedKernel b k δ) γ g := by
  obtain ⟨h₁,h₂⟩ := mix_jumps hb hk hg he δ
  have h := (hU.weaken hk.2.1 hγ _ hg he).2
  unfold boltzmannDefect
  rw [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left h hd]

/-- The added kernel can be discarded before using the strict certificate.
This keeps the original coefficient, including when U is smaller than L. -/
theorem perturb_raw (r : BoltzmannRange b γ s A L) (hk : AngularKernel k)
    (hB : 0 < B₂ k) (hd : 0 ≤ δ) (hU : Certified k U) (hγ : γ^2/4 < U)
    (hc : Classical (.boltzmann (mixedKernel b k δ)) γ T f) (hs : LiftRegularity T f)
    (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T) :
    RawLift γ (boltzmannDefect b γ) f a t := by
  obtain ⟨h₀,h₁,hb,hB'⟩ := r.allowed
  obtain ⟨hm,he⟩ := mix_angular hb hk hd
  have hm' : 0 < B₂ (mixedKernel b k δ) := he.symm ▸ add_pos_of_pos_of_nonneg hB' (mul_nonneg hd hB.le)
  have hraw := boltzmann_lifting _ _ _ _ _ h₀.le h₁ hm hm' (lt_min r.margin hγ).le
    (mix_certificate hb hk hd r.cert hU) hc hs _ _ ha hat ht
  unfold RawLift at *
  apply le_trans _ hraw
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  apply lintegral_mono
  intro m
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  apply ENNReal.ofReal_le_ofReal
  have hu' : u ∈ Ioc 0 T := ⟨ha.trans_le hu.1,hu.2.trans ht⟩
  have hpos := fiber_positive (hc.smooth u hu') (hc.positive u hu') (m,v)
  have hv' : 0 < v := hv
  unfold raw
  dsimp only
  gcongr
  exact mix_defect hb hk hd hU hγ.le hpos (fiber_even _ _)

theorem perturb_decay (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (hk : AngularKernel k) (hB : 0 < B₂ k) (hd : 0 ≤ δ)
    (hU : Certified k U) (hγ : γ^2/4 < U)
    (h : PositiveTime (.boltzmann (mixedKernel b k δ)) γ T H f)
    (hθ : 0 < θ) (hθs : θ ≤ s) :
    FisherDecay f T γ (boltzmannKappa H A s γ L) θ := by
  intro u v hu huv hvT
  have hraw := perturb_raw r hk hB hd hU hγ h.classical h.decay.lift hu huv.le hvT
  obtain ⟨_,h₁,hb,_⟩ := r.allowed
  obtain ⟨hcont,hf,hp⟩ := h.classical.strip hu hvT
  have hK (g : Density) (hf' : PositiveSphere g) (he : EvenSphere g) (q : ℝ) (hq : 0 < q)
      (hqs : q ≤ s) : A * (1/(54400*(1-s))) * sMass g ^ (-q) * sFisher g ^ (1+q) ≤ jumpK b g := by
    have H' := angular_theorem hg.geometry hg.evolution r.exponent r.subunit hq hqs hf' he
    have hh := H'.general b hb A r.scale r.lower
    rw [mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left H'.uniform r.scale.le).trans hh.1
  obtain ⟨hspace,htime,hint⟩ := boltzmann_of_lintegral huv.le hcont hf hp hb r.scale
    r.subunit hθ hθs r.margin r.cert hK hraw
  have hu' : u ∈ Ioc 0 T := ⟨hu,huv.le.trans hvT⟩
  have hv' : v ∈ Ioc 0 T := ⟨hu.trans huv,hvT⟩
  apply integrated_boltzmann (u := fun t => angularInfo (f t)) r.scale r.subunit r.margin
    h₁ hθ hθs (h.ceiling hu') hcont
    (fun _ ht => h.control h₁ hθ (hθs.trans r.subunit.le) ⟨hu.trans_le ht.1,ht.2.trans hvT⟩)
    hspace htime
  rw [h.identity hv',h.identity hu']
  linarith only [hint]

theorem perturb_three_quarters (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (hd : 0 ≤ δ) (h : PositiveTime (.boltzmann (mixedKernel b (sinePower (3/4)) δ)) γ T H f)
    (hθ : 0 < θ) (hθs : θ ≤ s) :
    FisherDecay f T γ (boltzmannKappa H A s γ L) θ := by
  have hs : (0:ℝ) < 3/4 := by norm_num
  have hs1 : (3:ℝ)/4 < 1 := by norm_num
  have hB : 0 < B₂ (sinePower (3/4)) := by rw [sine_moment hs hs1]; norm_num
  obtain ⟨hU,hl,h₃⟩ := (hg.sine hs hs1).spectral hs hs1
  have hγ : γ^2/4 < lambdaZero (3/4) := by
    nlinarith [r.allowed.1,r.allowed.2.1]
  exact perturb_decay r hg (sine_kernel hs hs1) hB hd hU hγ h hθ hθs

end Fisher
