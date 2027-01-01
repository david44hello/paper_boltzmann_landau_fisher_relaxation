-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Bochner
public import Fisher.EvenGap
public import Fisher.RoundGreen
public import Fisher.RoundTrace
public import Fisher.RoundChain
public import Fisher.Subordinate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Variation

/-- Both classical differential identities follow from the ambient
derivatives and the finite polynomial approximation on the sphere. -/
theorem sphere_facts : SphereFacts := ⟨Bochner.identity,EvenGap.evenGap⟩

variable {f g : Density} {x : V}

theorem lap_congr (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x := by
  have hd : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    unfold gradient
    rw [hy.fderiv_eq]
  simp only [lap,Hess,hd.eq_of_nhds,hd.fderiv_eq]

theorem log_lap (hf : PositiveSphere f) : LogLap f := by
  intro y
  have he : f =ᶠ[𝓝 (y:V)] fun v => Real.exp (logD f v) := by
    filter_upwards [(hf.1 y).continuousAt.eventually (lt_mem_nhds (hf.2 y))] with v hv
    exact (Real.exp_log hv).symm
  rw [lap_congr he,lap_chain_exp _ _ (log_smooth hf y),logD,Real.exp_log (hf.2 y),mul_comm]

theorem lap_root (hf : PositiveSphere f) (y : Sphere) :
    lap (rootD f) y = Real.sqrt (f y) * (1/2 * lap (logD f) y + (1/2)^2 * qGrad (logD f) y) := by
  have he : rootD f =ᶠ[𝓝 (y:V)] fun v => Real.exp (1/2 * logD f v) := by
    filter_upwards [(hf.1 y).continuousAt.eventually (lt_mem_nhds (hf.2 y))] with v hv
    rw [rootD,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hv,mul_comm]
    rfl
  have hs := log_smooth hf y
  obtain ⟨hl,hq⟩ := lap_scale _ (1/2) _ hs
  rw [lap_congr he,lap_chain_exp _ _ (contDiffAt_const.mul hs),hl,hq,
    ← he.eq_of_nhds]
  rfl

theorem root_chain_integral (hf : PositiveSphere f) :
    squareLap (rootD f) = lap2 f/4 + mixed f/4 + quartic f/16 := by
  have hs := log_smooth hf
  have hc := (Smooth.one hf.1).cont
  have hq := (round_smooth hs).2.1.one.cont
  have ha := int_sphere ((hs.laplacian.pow 2).mul hc)
  have hb := int_sphere ((hs.laplacian.mul hq).mul hc)
  have hd := int_sphere ((hq.pow 2).mul hc)
  rw [squareLap,lap2,mixed,quartic,weighted,weighted,weighted,← integral_div,
    ← integral_div,← integral_div,← integral_add,← integral_add]
  · apply integral_congr_ae
    filter_upwards with y
    rw [lap_root hf,mul_pow,Real.sq_sqrt (hf.2 y).le]
    ring
  all_goals
    first
    | exact ha.div_const _
    | exact hb.div_const _
    | exact hd.div_const _
    | exact (ha.div_const 4).add (hb.div_const 4)

theorem trace_integral (hf : PositiveSphere f) :
    hessianTerm f = traceFreeTerm f + lap2 f/2 := by
  have hs := log_smooth hf
  have hc := (Smooth.one hf.1).cont
  rw [hessianTerm, traceFreeTerm, lap2, weighted, weighted, weighted, ← integral_div,
    ← integral_add]
  case hf => exact int_sphere ((round_smooth hs).2.2.2.one.cont.mul hc)
  case hg => exact (int_sphere ((hs.laplacian.pow 2).mul hc)).div_const _
  apply integral_congr_ae
  filter_upwards with y
  rw [trace_norm]
  ring

theorem SphereFacts.weighted_bochner (h : SphereFacts) (hf : PositiveSphere f) :
    WeightedBochner f := by
  have hs := log_smooth hf
  have hc := (Smooth.one hf.1).cont
  have hd := round_smooth hs
  rw [WeightedBochner, gammaTwo, paired, weighted, weighted, ← integral_const_mul,
    ← integral_add]
  case hf => exact int_sphere ((hd.2.2.1.one.cont.add hd.2.1.one.cont).mul hc)
  case hg => exact int_sphere ((hs.one.tan.inner hd.1.one.tan).mul hc)
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc,h.bochner _ hs y,add_mul]

theorem SphereFacts.calculus (h : SphereFacts) (hf : PositiveSphere f) :
    RoundCalculus f := by
  refine ⟨h.weighted_bochner hf,lap_ibp hf (log_lap hf),grad_ibp hf (log_lap hf),
    root_chain_integral hf,round_split hf,trace_integral hf,root_info hf,?_⟩
  intro he
  apply h.evenGap (rootD f) (fun y => (hf.1 y).sqrt (hf.2 y).ne')
  exact fun y => congrArg Real.sqrt (he y)

theorem SphereFacts.heat (h : SphereFacts) (e : HeatExistence)
    (f : Density) (hf : PositiveSphere f) (he : EvenSphere f) : HeatTheory f := by
  obtain ⟨F,hF⟩ := e f hf he
  have hS : SphericalHeat f heatKernel F :=
    ⟨hF.initial,hF.action,hF.normalized,hF.smooth,hF.even,hF.cont,
      fun t ht => heat_fisher_derivative ht hF.smooth
        (h.weighted_bochner (hF.smooth t ht)) (hF.diff t ht) (hF.weak t ht)⟩
  exact ⟨F,hS,hS.variation hf,fun t ht => h.calculus (hF.smooth t ht)⟩

/-- Theorem 4.1, all three conclusions from the classical sphere identities
and heat equation. -/
theorem angular_theorem (h : SphereFacts) (e : HeatExistence) {s θ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f) : Superlinear s θ f :=
  spherical_dissipation hs hs1 hθ hθs hf he (h.heat e f hf he)
    (subordination hs hs1) (fun _ hd => cutoff_angular hs hs1 hd)

end Fisher
