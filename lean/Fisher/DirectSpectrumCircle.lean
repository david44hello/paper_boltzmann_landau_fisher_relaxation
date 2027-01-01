-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.DirectSpectrumRotation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.DirectSpectrum

open Variation

private def axis (i : Fin 3) : Sphere := ⟨east i, by simp [east]⟩

private lemma axis_cosine {i j : Fin 3} (h : i ≠ j) :
    cosine (axis i, axis j) = 0 := by
  simp [cosine, axis, east, EuclideanSpace.inner_single_left, h]

/-- Square of the tangential derivative in the direction of the second point
when the two points are orthogonal. -/
def slopeSq (u : Density) (p : Pair) : ℝ := ⟪tangential u p.1, (p.2 : V)⟫ ^ 2

lemma slopeSq_cont {u : Density} (hu : COne u) : Continuous (slopeSq u) :=
  ((hu.tan.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd)).pow 2

private lemma frame_sum (A : V ≃ₗᵢ[ℝ] V) (v : V) :
    (∑ i, ⟪v, A (east i)⟫ ^ 2) = ‖v‖ ^ 2 := by
  obtain ⟨w,rfl⟩ := A.surjective v
  simp_rw [A.inner_map_map, A.norm_map]
  have hs : (∑ i, ⟪w, east i⟫ * ⟪w, east i⟫) = ⟪w,w⟫ := by
    simpa only [EuclideanSpace.basisFun_apply, east, real_inner_comm w] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner w w
  simp_rw [sq (⟪w, east _⟫), hs, real_inner_self_eq_norm_sq]

private lemma slope_sum (u : Density) (R : Orth) :
    slopeSq u (turnPair R (axis 0, axis 1)) + slopeSq u (turnPair R (axis 0, axis 2)) =
      ‖tangential u (turn R (axis 0))‖ ^ 2 := by
  have h := frame_sum (isom R) (tangential u (turn R (axis 0)))
  have hz : ⟪tangential u (turn R (axis 0)), isom R (east 0)⟫ = 0 :=
    tangent_orthogonal _ _
  rw [Fin.sum_univ_three, hz, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact h

/-- The two orthogonal tangent directions have equal mean square, and their
sum gives exactly the spherical Dirichlet energy. -/
theorem average_slope {u : Density} (hu : COne u) (p : Pair) (hp : cosine p = 0) :
    (∫ R, slopeSq u (turnPair R p) ∂frames) =
      (∫ x : Sphere, qGrad u x ∂surf) / 2 := by
  have hi (q : Pair) : Integrable (fun R => slopeSq u (turnPair R q)) frames :=
    integrable_frames ((slopeSq_cont hu).comp (turnPair_continuous continuous_id continuous_const))
  have hs := integral_add (hi (axis 0, axis 1)) (hi (axis 0, axis 2))
  have he := average_point (g := fun x => ‖tangential u x‖ ^ 2) (hu.tan.norm.pow 2) (axis 0)
  simp_rw [slope_sum] at hs
  rw [average_eq _ (axis 0, axis 1) p ((axis_cosine (by decide : (0 : Fin 3) ≠ 1)).trans hp.symm),
    average_eq _ (axis 0, axis 2) p ((axis_cosine (by decide : (0 : Fin 3) ≠ 2)).trans hp.symm)]
    at hs
  change _ = (∫ x, ‖tangential u x‖ ^ 2 ∂surf) / 2
  rw [← he, hs]
  ring

def circleV (t : ℝ) : V := Real.cos t • east 0 + Real.sin t • east 1

lemma circle_inner (s t : ℝ) : ⟪circleV s, circleV t⟫ = Real.cos (t - s) := by
  have h01 : ⟪east 0, east 1⟫ = 0 := axis_cosine (by decide : (0 : Fin 3) ≠ 1)
  have h10 : ⟪east 1, east 0⟫ = 0 := axis_cosine (by decide : (1 : Fin 3) ≠ 0)
  have h (i : Fin 3) : ⟪east i, east i⟫ = 1 := by
    simp [east]
  simp only [circleV, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h01, h10, h, Real.cos_sub]
  ring

/-- Unit-speed parametrization of the equator. -/
def equator (t : ℝ) : Sphere := ⟨circleV t, by
  have h := circle_inner t t
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (circleV t)]⟩

lemma equator_cont : Continuous equator := by
  unfold equator
  apply Continuous.subtype_mk
  unfold circleV
  fun_prop

lemma equator_cosine (t θ : ℝ) :
    cosine (equator t, equator (t + θ)) = Real.cos θ := by
  change ⟪circleV t, circleV (t + θ)⟫ = _
  rw [circle_inner, add_sub_cancel_left]

private lemma circle_deriv (t : ℝ) :
    HasDerivAt circleV (equator (t + Real.pi / 2) : V) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (east 0)).add
    ((Real.hasDerivAt_sin t).smul_const (east 1))
  simpa only [equator, circleV, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using! h

/-- Restriction to a framed great circle. -/
def along (u : Density) (R : Orth) (t : ℝ) := u (turn R (equator t))

theorem along_contDiff {u : Density} (hu : COne u) (R : Orth) : ContDiff ℝ 1 (along u R) := by
  have hc : ContDiff ℝ 1 circleV := by unfold circleV; fun_prop
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (hu (turn R (equator t))).comp t ((isom R).contDiff.comp hc).contDiffAt

theorem along_periodic {u : Density} (he : EvenSphere u) (R : Orth) :
    Function.Periodic (along u R) Real.pi := by
  intro t
  have h : circleV (t + Real.pi) = -circleV t := by
    simp only [circleV, Real.sin_add_pi, Real.cos_add_pi, neg_smul, neg_add]
  change u (isom R (circleV (t + Real.pi))) = u (isom R (circleV t))
  rw [h, map_neg]
  exact he (turn R (equator t))

theorem along_deriv_sq {u : Density} (hu : COne u) (R : Orth) (t : ℝ) :
    deriv (along u R) t ^ 2 =
      slopeSq u (turnPair R (equator t, equator (t + Real.pi / 2))) := by
  let L : V →L[ℝ] V := isom R
  let x := turn R (equator t)
  let y := turn R (equator (t + Real.pi / 2))
  have hd : HasDerivAt (fun s => L (circleV s)) (y : V) t :=
    L.hasFDerivAt.comp_hasDerivAt t (circle_deriv t)
  have h : HasDerivAt (along u R) (fderiv ℝ u x y) t :=
    (hu.diff x).hasFDerivAt.comp_hasDerivAt t hd
  have hz : ⟪(x : V), (y : V)⟫ = 0 := by
    change cosine (turnPair R (equator t, equator (t + Real.pi / 2))) = _
    rw [turnPair_cosine, equator_cosine, Real.cos_pi_div_two]
  change _ = ⟪tangential u x, (y : V)⟫ ^ 2
  rw [h.deriv, ← inner_gradient_left, tangential, inner_sub_left,
    real_inner_smul_left, hz, mul_zero, sub_zero]

end Fisher.DirectSpectrum
