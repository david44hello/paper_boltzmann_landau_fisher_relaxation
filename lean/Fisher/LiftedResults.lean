-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SphericalResults
public import Fisher.RawMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder HolderLift
variable {γ s θ L A T H a c p : ℝ} {b : Kernel} {f : Flow}

theorem boltzmann_factor_le (hA : 0 < A) (hs : s < 1) (hθ : θ ≤ s) (hL : γ^2/4 < L) :
    boltzmannFactor A s γ L ≤ liftedFactor A s θ γ L := by
  have hp : 0 < L := lt_of_le_of_lt (by positivity) hL
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (constant_le hθ hs) hA.le)
    (div_nonneg (by linarith) (by positivity))

theorem lifted_strong (h : SphereAnalysis)
    (hb : AngularKernel b) (hs : 0 < s) (hs1 : s < 1)
    (hA : 0 < A) (hlo : ScaledBelow A (symm (sinePower s)) (symm b))
    (hL : γ^2/4 < L) (hcert : Certified b L)
    (hc : Classical (.boltzmann b) γ T f) (ha : 0 < a) (hac : a ≤ c) (hcT : c ≤ T)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hr : RawLift γ (boltzmannDefect b γ) f a c) :
    IntegratedLift f a c γ θ (liftedFactor A s θ γ L) ∧
    IntegratedLift f a c γ θ (boltzmannFactor A s γ L) := by
  obtain ⟨hcont,hf,hp⟩ := hc.strip ha hcT
  have he (t : ℝ) (ht : t ∈ Icc a c) :=
    scoreInfo_eq_fisherInfo ((hf t ht).differentiable (by simp)) (hp t ht)
  have hL' : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hstrong : 0 < strongConstant s θ := by
    unfold strongConstant
    have := sub_pos.mpr hs1
    positivity
  have huni : 0 < uniformConstant s := by
    unfold uniformConstant
    have := sub_pos.mpr hs1
    positivity
  let A' := A * strongConstant s θ / uniformConstant s
  have hA' := div_pos (mul_pos hA hstrong) huni
  have hfactor : boltzmannFactor A' s γ L = liftedFactor A s θ γ L := by
    change A' * uniformConstant s * _ = _
    rw [show A' * uniformConstant s = _ from div_mul_cancel₀ _ huni.ne']
    rfl
  have he₁ := he a (left_mem_Icc.mpr hac)
  have he₂ := he c (right_mem_Icc.mpr hac)
  unfold RawLift at hr
  rw [← he₁,← he₂] at hr
  obtain ⟨hi,hraw⟩ := boltzmann_raw_of_lintegral hac hcont hf hp hb hL.le hcert hr
  have hbound (g : Density) (hg : PositiveSphere g) (hev : EvenSphere g) :
      boltzmannFactor A' s γ L * (sMass g * (sFisher g / sMass g) ^ (1+θ)) ≤
        boltzmannDefect b γ g := by
    apply boltzmann_sphere hL hcert hg hev
    have H := angular_theorem h.geometry h.evolution hs hs1 hθ hθs hg hev
    change A' * uniformConstant s * _ * _ ≤ _
    rw [show A' * uniformConstant s = _ from div_mul_cancel₀ _ huni.ne',mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left H.strong hA.le).trans (H.general b hb A hA hlo).1
  have hstrong' := boltzmannFactor_pos (c₁ := A') hA' hs1 hL
  obtain ⟨hspace,htime,hle⟩ :=
    integrated_lift (D := boltzmannDefect b γ) (P := fun u : ℝ => u ^ (1 + θ)) (γ := γ)
      hcont (fun t ht => (hf t ht).differentiable (by simp)) hp hstrong'
      (measurable_id.pow_const _) (fun _ hu => Real.rpow_nonneg hu _)
      (fun t ht x _ => hbound _ (fiber_positive (hf t ht) (hp t ht) x) (fiber_even (f t) x)) hi
  rw [he₁,he₂] at hraw
  rw [hfactor] at hle hstrong'
  have H : IntegratedLift f a c γ θ (liftedFactor A s θ γ L) :=
    ⟨hspace, htime, (add_le_add_right hle _).trans hraw⟩
  refine ⟨H,hspace,htime,le_trans ?_ H.bound⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right (boltzmann_factor_le hA hs1 hθs hL)
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  apply integral_nonneg_of_ae
  filter_upwards [radius_pos_ae (f t)] with x hx
  unfold weightedPower
  exact mul_nonneg (Real.rpow_nonneg hx.le _)
    (Real.rpow_nonneg (angularInfo_nonneg (fun v => (hp t ht v).le) x) _)

/-- The physical kernels have a strictly positive margin at the actual
supremal constant, throughout the range p > 1. -/
theorem physical_margin_best (h : SphereAnalysis) (hp : 1 < p) :
    (1-4*Scatter.s p)^2 / 4 < best (collisionKernel p) ∧
    Certified (collisionKernel p) (best (collisionKernel p)) := by
  refine ⟨?_,(general_best (kernel_angular hp) (kernel_second_positive hp)
    (h.bounded (kernel_angular hp))).2⟩
  rcases le_or_gt p (4/3) with hpr|hpr
  · obtain ⟨h₁,h₂,h₃,_⟩ := h.physical_soft_bounds hp hpr
    exact h₃.trans_le (h₂.trans h₁)
  · obtain ⟨h₁,h₂,_⟩ := h.physical_other_bounds hpr
    exact h₂.trans_le h₁

end Fisher
