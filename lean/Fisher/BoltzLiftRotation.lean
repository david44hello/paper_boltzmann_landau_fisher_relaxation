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

private theorem linear_exp_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

private theorem linear_exp_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (v : E) : NormedSpace.exp ((0 : ℝ) • A) v = v := by
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

def rotor (i : Fin 3) (t : ℝ) := NormedSpace.exp (t • axis i)

theorem rotor_derivative (i : Fin 3) (t : ℝ) (v : V) :
    HasDerivAt (fun s => rotor i s v) (axis i (rotor i t v)) t := by
  have h := (linear_exp_deriv (axis i) t).clm_apply (hasDerivAt_const t v)
  simpa [rotor] using h

theorem rotor_zero (i : Fin 3) (v : V) : rotor i 0 v = v := by
  exact linear_exp_zero _ _

theorem rotor_norm (i : Fin 3) (t : ℝ) (v : V) : ‖rotor i t v‖ = ‖v‖ := by
  have hz (w : V) : ⟪w, axis i w⟫ = 0 := by
    rw [axis_cyclic, crossV, cross_self]
    simp
  have hd (s : ℝ) : HasDerivAt (fun r => ‖rotor i r v‖ ^ 2) 0 s := by
    simpa only [hz, mul_zero] using (rotor_derivative i s v).norm_sq
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [rotor_zero] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def rotate (i : Fin 3) (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  (show V →ₗᵢ[ℝ] V from ⟨(rotor i t).toLinearMap, rotor_norm i t⟩).toLinearIsometryEquiv rfl

theorem mean_invariant {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F)
    (x : Chart) (U : V ≃ₗᵢ[ℝ] V) :
    (∫ p, F (x, U p.1, U p.2) * k (cosine p) ∂pairMeasure) = mean k F x := by
  let T := Prod.map (onSphere U) (onSphere U)
  have ht : MeasurePreserving T pairMeasure pairMeasure :=
    (surf_invariant U).prod (surf_invariant U)
  have he (p : Pair) : cosine (T p) = cosine p := U.inner_map_map _ _
  let H := fun p => F (state x p) * k (cosine p)
  have iH : Integrable H pairMeasure := pair_integrable hi
    (hf.comp (state_continuous.comp (continuous_const.prodMk continuous_id)))
  have hm : AEStronglyMeasurable H (pairMeasure.map T) := by
    rw [ht.map_eq]
    exact iH.aestronglyMeasurable
  calc
    _ = ∫ p, H (T p) ∂pairMeasure := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [H]
      rw [he]
      rfl
    _ = _ := by rw [← integral_map ht.measurable.aemeasurable hm, ht.map_eq]; rfl

/-- An invariant measure annihilates the generators of simultaneous rotations.
The exponential of the cross product acts orthogonally. -/
theorem spin_mean_zero {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ContDiff ℝ ∞ F)
    (x : Chart) (i : Fin 3) : mean k (directional (.spin i) F) x = 0 := by
  let Y : ℝ → Pair → State := fun t p => (x, rotor i t p.1, rotor i t p.2)
  let Z : ℝ → Pair → State := fun t p =>
    (0, axis i (rotor i t p.1), axis i (rotor i t p.2))
  have hr : Continuous (rotor i) :=
    (show Differentiable ℝ (rotor i) from fun t =>
      (linear_exp_deriv (axis i) t).differentiableAt).continuous
  have hy : Continuous (Function.uncurry Y) := by unfold Function.uncurry Y; fun_prop
  have hz : Continuous (Function.uncurry Z) := by unfold Function.uncurry Z; fun_prop
  have hd (t p) : HasDerivAt (fun s => Y s p) (Z t p) t :=
    (hasDerivAt_const t x).prodMk
      ((rotor_derivative i t p.1).prodMk (rotor_derivative i t p.2))
  have hm := moving_average hi hf hy hz hd (.spin i) x
    (by simp [Y, state, rotor_zero]) (by intro p; simp only [Z, state, vector, rotor_zero]; rfl)
  have he : (fun t => ∫ p, F (Y t p) * k (cosine p) ∂pairMeasure) = fun _ => mean k F x :=
    funext fun t => mean_invariant hi hf.continuous x (rotate i t)
  rw [he] at hm
  exact hm.unique (hasDerivAt_const _ _)

end Fisher.BoltzLift
