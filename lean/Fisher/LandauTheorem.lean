-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.PositiveTime
public import Fisher.LandauLift
public import Fisher.BoltzLiftChain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open BoltzLift HolderLift

/-- The unweighted spherical Green identity in the convention used for the
regularized local collision operator. -/
theorem landau_green : LandauLift.SphereGreen := by
  intro u v hu hv
  have h := Variation.green (g := v) (u := u) (fun _ => hv.contDiffAt)
    (fun _ => (hu.of_le (by simp)).contDiffAt)
  unfold Variation.Green at h
  simp_rw [mul_comm (u _)]
  rw [h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

theorem landau_time_measurable {γ T t : ℝ} {f : Flow}
    (h : Classical .landau γ T f) (ht : t ∈ Ioc 0 T) : Measurable (timeD T f t) := by
  have he : timeD T f t = divV (LandauMoment.current γ (f t)) := by
    funext v
    obtain ⟨d,hd,hq⟩ := h.pde t ht v
    rw [timeD,hd.derivWithin (uniqueDiffOn_Ioc 0 T t ht)]
    exact hq.2.2.symm
  rw [he]
  exact LandauMoment.div_measurable _

/-- Use the common tail of order twelve for both collision operators. -/
theorem landau_calculus : LandauLift.FisherCalculus (LandauLift.tail 6) ε := by
  intro γ T f _ _ h hs a c ha hac hc
  have sub : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hc⟩
  have hf (t) (ht : t ∈ Icc a c) := h.smooth t (sub ht)
  have hp (t) (ht : t ∈ Icc a c) := h.positive t (sub ht)
  obtain ⟨C,hC,hsp⟩ := spatial_bounds hf hs.lift ha hac hc
  have hscore (t) (ht : t ∈ Icc a c) (n : ℕ) : ScoreBounds (regularize n (f t)) (2922*C) :=
    (hsp t ht n).score hC (regularize_smooth (hf t ht) n) (regularize_pos (hp t ht) n)
  refine ⟨⟨2922*C,by positivity,fun n t ht => (hscore t ht n).variation⟩,
    fun t ht => scoreInfo_limit (hf t ht) (hp t ht) (hscore t ht),?_⟩
  intro n
  obtain ⟨D, _, hD⟩ := strip_decay (hs 0).2.1 ha hac hc
  simp only [norm_iteratedFDeriv_zero] at hD
  have hpath : PathBounds a c (ε n) C (regularize n ∘ f) (timeD T f)
      (fun v => D * background v) := by
    refine ⟨fun t ht => ⟨regularize_smooth (hf t ht) n,
      fun v => le_add_of_nonneg_left (hp t ht v).le, hsp t ht n, ε_pos n, hC⟩,
      ?_, fun t ht => landau_time_measurable h (sub ht), hD, background_integrable.const_mul D⟩
    intro t ht v
    obtain ⟨d,hd,_⟩ := h.pde t (sub ht) v
    unfold timeD
    rw [hd.derivWithin (uniqueDiffOn_Ioc 0 T t (sub ht))]
    exact (hd.mono sub).add_const _
  have hv : TimeVariation T f a c n :=
    ⟨hpath.absolutelyContinuous hac,hpath.derivative_ae hac⟩
  exact ⟨hv.integrable hac,hv.integral hac⟩

theorem landau_lift (hg : SphereFacts) : LandauLifting :=
  LandauLift.landau_lifting (p := 6) (by decide) (fun n => ⟨ε_pos n,ε_le n⟩) ε_lim
    landau_green (fun _ hf _ => hg.calculus hf) landau_calculus

open Holder

/-- Theorem 5.2(b) with strictly positive times only. -/
theorem landau_ode {γ θ T H : ℝ} {f : Flow} (hγ : γ ∈ Icc (-3:ℝ) 1)
    (hg : SphereFacts) (h : PositiveTime .landau γ T H f) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < landauKappa H γ ∧ ClosedDecay f T γ (landauKappa H γ) θ :=
  ⟨landau_coefficient hγ H, positive_landau hγ hg (landau_lift hg) h hθ hθ1⟩

end Fisher
