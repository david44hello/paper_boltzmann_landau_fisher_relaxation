-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Povzner
public import Fisher.BoltzLiftCollision

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

/-- Supremum of the operator norm of the second derivative. -/
def hessianSup (ψ : Density) : ℝ := ⨆ v, ‖iteratedFDeriv ℝ 2 ψ v‖

theorem hessianSup_nonneg (ψ : Density) : 0 ≤ hessianSup ψ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem hessian_le {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : V) :
    ‖fderiv ℝ (fderiv ℝ ψ) v‖ ≤ hessianSup ψ := by
  obtain ⟨C, _, hC⟩ := hc.exists_bound_iteratedFDeriv hs 2
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact le_ciSup (show BddAbove (range fun w => ‖iteratedFDeriv ℝ 2 ψ w‖) from
    ⟨C, forall_mem_range.mpr (hC 2 le_rfl)⟩) v

theorem gradient_lipschitz {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v w : V) : ‖fderiv ℝ ψ w - fderiv ℝ ψ v‖ ≤ hessianSup ψ * ‖w - v‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (BoltzLift.smooth_fderiv hs).differentiable (by simp) y)
    (fun y _ => hessian_le hs hc y) (mem_univ v) (mem_univ w)

/-- The test restricted to a collision sphere, extended to all relative directions. -/
def profile (ψ : Density) (z : V × V) (u : V) :=
  ψ (mid z.1 z.2 + (‖z.1 - z.2‖/2) • u) + ψ (mid z.1 z.2 - (‖z.1 - z.2‖/2) • u)

theorem profile_even (ψ : Density) (z : V × V) (σ : Sphere) :
    profile ψ z (-σ : Sphere) = profile ψ z σ := by
  change profile ψ z (-(σ : V)) = _
  simp only [profile, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem profile_pre (ψ : Density) (z : V × V) :
    profile ψ z (axis z.1 z.2) = testSum ψ z := by
  have he : (‖z.1-z.2‖ / 2) • (axis z.1 z.2 : V) = (1/2:ℝ) • (z.1-z.2) := by
    rw [show ‖z.1-z.2‖ / 2 = 1/2 * ‖z.1-z.2‖ by ring, mul_smul, axis_relative]
  rw [profile, he, testSum]
  unfold mid
  congr 2 <;> module

theorem change_eq (ψ : Density) (z : V × V) (σ : Sphere) :
    change ψ (z,σ) = profile ψ z σ - profile ψ z (axis z.1 z.2) := by
  rw [profile_pre]
  simp only [change, testSum, pre, after, post, profile, mid,
    show ((-σ : Sphere) : V) = -(σ : V) by rfl, smul_neg, sub_eq_add_neg]

theorem profile_deriv {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (z : V × V) (u : V) :
    let r := ‖z.1-z.2‖ / 2
    let m := mid z.1 z.2
    HasFDerivAt (profile ψ z)
      (r • (fderiv ℝ ψ (m + r • u) - fderiv ℝ ψ (m - r • u))) u := by
  intro r m
  have h := (hasFDerivAt_id (𝕜 := ℝ) u).const_smul r
  have hd := hs.differentiable (by simp)
  apply (((hd _).hasFDerivAt.comp u (h.const_add m)).add
    ((hd _).hasFDerivAt.comp u (h.const_sub m))).congr_fderiv
  ext v
  change fderiv ℝ ψ (m+r • u) (r • v) + fderiv ℝ ψ (m-r • u) (-(r • v)) =
    r * (fderiv ℝ ψ (m+r • u) v - fderiv ℝ ψ (m-r • u) v)
  rw [map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

def scale (ψ : Density) (z : V × V) := hessianSup ψ * ‖z.1-z.2‖ ^ 2

theorem scale_nonneg (ψ : Density) (z : V × V) : 0 ≤ scale ψ z :=
  mul_nonneg (hessianSup_nonneg _) (sq_nonneg _)

theorem profile_lipschitz {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) (u v : V) :
    ‖fderiv ℝ (profile ψ z) v - fderiv ℝ (profile ψ z) u‖ ≤ scale ψ z * ‖v-u‖ := by
  let m := mid z.1 z.2
  let r := ‖z.1-z.2‖ / 2
  let D := fderiv ℝ ψ
  have hr : 0 ≤ r := by unfold r; positivity
  rw [(profile_deriv hs z v).fderiv, (profile_deriv hs z u).fderiv, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hr]
  change r * ‖(D (m+r • v) - D (m-r • v)) - (D (m+r • u) - D (m-r • u))‖ ≤ _
  rw [sub_sub_sub_comm]
  have h₁ := gradient_lipschitz hs hc (m+r • u) (m+r • v)
  have h₂ := gradient_lipschitz hs hc (m-r • u) (m-r • v)
  rw [show m+r • v-(m+r • u) = r • (v-u) by module, norm_smul, Real.norm_of_nonneg hr] at h₁
  rw [show m-r • v-(m-r • u) = -(r • (v-u)) by module, norm_neg, norm_smul,
    Real.norm_of_nonneg hr] at h₂
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) hr).trans ?_
  dsimp [r, scale]
  nlinarith only [mul_nonneg (mul_nonneg (hessianSup_nonneg ψ) (sq_nonneg ‖z.1-z.2‖)) (norm_nonneg (v-u))]

theorem profile_bound {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) {u : V} (hu : ‖u‖ ≤ 1) :
    ‖fderiv ℝ (profile ψ z) u‖ ≤ scale ψ z := by
  have h := profile_lipschitz hs hc z 0 u
  have he : fderiv ℝ (profile ψ z) 0 = 0 := by
    rw [(profile_deriv hs z 0).fderiv]
    simp
  rw [he, sub_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (scale_nonneg _ _) hu)

theorem profile_taylor {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) (ξ σ : Sphere) :
    |profile ψ z σ - profile ψ z ξ - fderiv ℝ (profile ψ z) ξ ((σ : V) - ξ)| ≤
      scale ψ z * ‖(σ : V) - ξ‖ ^ 2 := by
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  apply (convex_closedBall (ξ : V) ‖(σ : V) - ξ‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => (profile_deriv hs z u).differentiableAt) _
    (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  exact (profile_lipschitz hs hc z ξ u).trans (mul_le_mul_of_nonneg_left hu (scale_nonneg _ _))

theorem profile_square {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) (ξ σ : Sphere) :
    (profile ψ z σ - profile ψ z ξ) ^ 2 ≤ 2 * (scale ψ z) ^ 2 * (1 - cosine (ξ,σ) ^ 2) := by
  have aux (τ : Sphere) (hτ : 0 ≤ cosine (ξ,τ)) :
      (profile ψ z τ - profile ψ z ξ) ^ 2 ≤ 2 * (scale ψ z) ^ 2 * (1 - cosine (ξ,τ) ^ 2) := by
    have hl := (convex_closedBall (0:V) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (profile_deriv hs z u).differentiableAt)
      (fun u hu => profile_bound hs hc z (by simpa using hu : ‖u‖ ≤ 1))
      (show (ξ:V) ∈ Metric.closedBall (0:V) 1 by simp)
      (show (τ:V) ∈ Metric.closedBall (0:V) 1 by simp)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at hsq
    linarith only [hsq, mul_le_mul_of_nonneg_left (BoltzLift.chord_geometry ξ τ hτ).2.1
      (sq_nonneg (scale ψ z))]
  by_cases ha : 0 ≤ cosine (ξ,σ)
  · exact aux σ ha
  have he : cosine (ξ,-σ) = -cosine (ξ,σ) := inner_neg_right _ _
  have h := aux (-σ) (by rw [he]; linarith)
  rwa [profile_even, he, neg_sq] at h

/-- The azimuthal half turn cancels the linear transverse displacement. -/
theorem profile_cancel {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) (ξ σ : Sphere) :
    |profile ψ z σ - profile ψ z ξ +
      (profile ψ z (BoltzLift.turn ξ σ) - profile ψ z ξ)| ≤
      6 * scale ψ z * (1 - cosine (ξ,σ) ^ 2) := by
  let D := fderiv ℝ (profile ψ z) (ξ:V)
  have aux (τ : Sphere) (hτ : 0 ≤ cosine (ξ,τ)) :
      |profile ψ z τ - profile ψ z ξ +
        (profile ψ z (BoltzLift.turn ξ τ) - profile ψ z ξ)| ≤
        6 * scale ψ z * (1 - cosine (ξ,τ) ^ 2) := by
    have h₁ := profile_taylor hs hc z ξ τ
    have h₂ := profile_taylor hs hc z ξ (BoltzLift.turn ξ τ)
    have h₃ := (BoltzLift.chord_geometry ξ τ hτ)
    have h₄ := (BoltzLift.chord_geometry ξ (BoltzLift.turn ξ τ)
      (by rwa [BoltzLift.cosine_turn])).1
    rw [BoltzLift.cosine_turn] at h₄
    rw [h₄] at h₂
    rw [h₃.1] at h₁
    have hlin : D ((τ : V) - ξ) + D ((BoltzLift.turn ξ τ : V) - ξ) =
        (2 * cosine (ξ, τ) - 2) * D ξ := by
      rw [BoltzLift.turn_val, map_sub, map_sub, map_sub, map_smul, smul_eq_mul]
      ring
    have hd := (D.le_opNorm (ξ : V)).trans
      (mul_le_mul_of_nonneg_right (profile_bound hs hc z (sphere_unit ξ).le) (norm_nonneg _))
    rw [sphere_unit, mul_one, Real.norm_eq_abs] at hd
    have hlin' : |(2 * cosine (ξ, τ) - 2) * D ξ| ≤ 2 * (1 - cosine (ξ, τ)) * scale ψ z := by
      have hu := (cosine_mem (ξ, τ)).2
      rw [abs_mul, abs_of_nonpos (by linarith : 2 * cosine (ξ, τ) - 2 ≤ 0),
        show -(2 * cosine (ξ, τ) - 2) = 2 * (1 - cosine (ξ, τ)) by ring]
      exact mul_le_mul_of_nonneg_left hd (by linarith)
    have hsq := mul_le_mul_of_nonneg_left (h₃.1.symm.le.trans h₃.2.1) (scale_nonneg ψ z)
    dsimp only [D] at hlin hlin'
    apply abs_le.mpr
    constructor <;> linarith only [hlin, hsq, (abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp hlin').1, (abs_le.mp hlin').2]
  by_cases ha : 0 ≤ cosine (ξ,σ)
  · exact aux σ ha
  have he : cosine (ξ,-σ) = -cosine (ξ,σ) := inner_neg_right _ _
  have h := aux (-σ) (by rw [he]; linarith)
  rwa [BoltzLift.turn_neg, profile_even, profile_even, he, neg_sq] at h

end Fisher.BoltzTest
