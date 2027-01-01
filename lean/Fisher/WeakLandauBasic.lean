-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentIdentity
public import Fisher.RoughInfoLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment

variable {f : Density} {G H : V → V}

lemma projected_measurable {u : Density} (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    AEStronglyMeasurable (fun p => project (p.1 - p.2) (pairGrad u G p)) pairs := by
  have hgrad : AEStronglyMeasurable (pairGrad u G) pairs :=
    (hu.aestronglyMeasurable.comp_snd.smul hg.aestronglyMeasurable.comp_fst).sub
      (hu.aestronglyMeasurable.comp_fst.smul hg.aestronglyMeasurable.comp_snd)
  have hz : Measurable (fun p : V × V => normal (p.1 - p.2)) := by
    unfold normal
    fun_prop
  have hi : AEStronglyMeasurable
      (fun p => ⟪pairGrad u G p, normal (p.1 - p.2)⟫) pairs :=
    hgrad.inner hz.aestronglyMeasurable
  exact hgrad.sub (hi.smul hz.aestronglyMeasurable)

lemma root_gradient_log {v : V} (hd : DifferentiableAt ℝ f v) (hv : 0 < f v) :
    gradient (root f) v = (root f v / 2) • gradient (logD f) v := by
  rw [log_grad hd hv, ← mul_smul]
  unfold root gradient
  rw [(hd.hasFDerivAt.sqrt hv.ne').fderiv, map_smul]
  have hs := Real.sqrt_pos.mpr hv
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt hv.le]

theorem smooth_integrand (γ : ℝ) (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (p : V × V) :
    2 * ‖p.1 - p.2‖ ^ (γ+2) *
      ‖project (p.1 - p.2) (pairGrad (root f) (gradient (root f)) p)‖ ^ 2 =
    pair f (dissKernel γ f) p := by
  have e : pairGrad (root f) (gradient (root f)) p =
      (root f p.1 * root f p.2 / 2) • (gradient (logD f) p.1 - gradient (logD f) p.2) := by
    unfold pairGrad
    rw [root_gradient_log (hd _) (hp _), root_gradient_log (hd _) (hp _)]
    module
  rw [e, project_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow]
  have h (v : V) : root f v ^ 2 = f v := Real.sq_sqrt (hp v).le
  rw [h, h]
  unfold pair dissKernel score
  ring

/-- For a smooth positive density this agrees with the score formula.
Integrability is explicit since the real integral defaults to zero otherwise. -/
theorem production_eq_dissipation (γ : ℝ) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hi : Integrable (pair f (dissKernel γ f)) pairs) :
    production γ f (gradient (root f)) = ENNReal.ofReal (dissipation γ f) := by
  unfold production dissipation
  simp_rw [smooth_integrand γ hd hp]
  exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p => by
    change 0 ≤ pair f (dissKernel γ f) p
    rw [← smooth_integrand γ hd hp]
    positivity)).symm

/-- The choice of representative of a weak square-root gradient is immaterial. -/
theorem rootGrad_unique (hg : RootGrad f G) (hh : RootGrad f H) :
    G =ᵐ[volume] H := by
  apply ae_eq_of_integral_contDiff_smul_eq hg.1.2.1 hh.1.2.1
  intro φ hd hc
  apply ext_inner_left ℝ
  intro w
  have h {A : V → V} (ha : RootGrad f A) :
      ⟪w, ∫ v, φ v • A v⟫ = -(∫ v, Real.sqrt (f v) * fderiv ℝ φ v w) := by
    rw [← integral_inner
      (ha.1.2.1.integrable_smul_left_of_hasCompactSupport hd.continuous hc),
      ← ha.1.2.2 w φ hd hc]
    apply integral_congr_ae
    exact .of_forall fun v => by
      change ⟪w, φ v • A v⟫ = _
      rw [real_inner_smul_right, real_inner_comm, mul_comm]
  exact (h hg).trans (h hh).symm

theorem production_congr (γ : ℝ) (hg : RootGrad f G) (hh : RootGrad f H) :
    production γ f G = production γ f H := by
  apply lintegral_congr_ae
  have he := rootGrad_unique hg hh
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hv hw
  simp only [pairGrad, hv, hw]

lemma smooth_rootGrad (hd : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hm : MemLp (gradient (root f)) 2 volume) :
    RootGrad f (gradient (root f)) := by
  have hr : ContDiff ℝ ∞ (root f) := hd.sqrt fun x => (hp x).ne'
  refine ⟨weak_of_classical (hr.differentiable (by simp)) ?_
    (fun v w => (inner_gradient_left ..).symm), hm⟩
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (hr.continuous_fderiv (by simp))

end Fisher.WeakLandau
