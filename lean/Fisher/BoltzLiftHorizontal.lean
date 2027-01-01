-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def transportDeriv (k : Kernel) (γ : ℝ) (j : Mode) (d : Chart) (F : State → ℝ)
    (z : Chart) : ℝ :=
  lifted k γ (directional j F) z + ((γ + 1) * d.2) * lifted k γ F z

theorem transport_continuous {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ContDiff ℝ ∞ F)
    (γ : ℝ) (j : Mode) (d : Chart) :
    Continuous (transportDeriv k γ j d F) :=
  (continuous_lifted hi (directional_continuous hf j) γ).add
    (continuous_const.mul (continuous_lifted hi hf.continuous γ))

theorem lift_line_deriv {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ContDiff ℝ ∞ F)
    (γ : ℝ) (j : Mode) (d z : Chart)
    (hv : ∀ p, ((d.1, Real.exp z.2 * d.2), (0 : V), (0 : V)) =
      vector j (state (expPoint z) p)) :
    HasLineDerivAt ℝ (lifted k γ F) (transportDeriv k γ j d F z) z d := by
  have h₁ : HasDerivAt (fun t : ℝ => Real.exp ((γ + 1) * (z + t • d).2))
      (Real.exp ((γ + 1) * z.2) * ((γ + 1) * d.2)) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const d.2).const_add z.2).const_mul (γ + 1)).exp
  have hd := h₁.mul (log_mean_derivative hi hf j z d hv)
  simp only [zero_smul, add_zero] at hd
  unfold HasLineDerivAt
  convert hd using 1
  · rfl
  · unfold transportDeriv lifted
    ring

def testDiff (φ : Chart → ℝ) (d z : Chart) := fderiv ℝ φ z d

theorem testDiff_continuous {φ : Chart → ℝ} (hf : ContDiff ℝ ∞ φ) (d : Chart) :
    Continuous (testDiff φ d) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem testDiff_compact {φ : Chart → ℝ} (hc : HasCompactSupport φ) (d : Chart) :
    HasCompactSupport (testDiff φ d) :=
  hc.fderiv_apply (𝕜 := ℝ) d

theorem horizontal_ibp {k : Kernel} {F : State → ℝ} {φ : Chart → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ContDiff ℝ ∞ F)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (γ : ℝ) (j : Mode) (d : Chart)
    (hv : ∀ z : Chart, ∀ p, ((d.1, Real.exp z.2 * d.2), (0 : V), (0 : V)) =
      vector j (state (expPoint z) p)) :
    Integrable (fun z => φ z * transportDeriv k γ j d F z) ∧
    (∫ z, φ z * transportDeriv k γ j d F z) =
      -∫ x, testDiff φ d (logPoint x) * average k γ F x ∂polarVolume := by
  have hu := continuous_lifted hi hf.continuous γ
  have hm := transport_continuous hi hf γ j d
  have ih : Integrable (fun z => φ z * transportDeriv k γ j d F z) :=
    (hp.continuous.mul hm).integrable_of_hasCompactSupport hc.mul_right
  have ig : Integrable (fun z => φ z * lifted k γ F z) :=
    (hp.continuous.mul hu).integrable_of_hasCompactSupport hc.mul_right
  have idg : Integrable (fun z => testDiff φ d z * lifted k γ F z) :=
    ((testDiff_continuous hp d).mul hu).integrable_of_hasCompactSupport
      (testDiff_compact hc d).mul_right
  refine ⟨ih, ?_⟩
  rw [(transfer_lift hi hf.continuous (testDiff_continuous hp d) (testDiff_compact hc d) γ).2]
  let : (volume : Measure Chart).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := φ) (g := lifted k γ F) (f' := testDiff φ d) (g' := transportDeriv k γ j d F)
    (v := d) (B := ContinuousLinearMap.mul ℝ ℝ) idg ih ig
    (fun z _ => (hp.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt d)
    (fun z _ => lift_line_deriv hi hf γ j d z (hv z))

end Fisher.BoltzLift
