-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereConvergence
public import Fisher.WeakSphereRotation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

namespace Approximation

/-- The three rotation derivatives give the squared norm of the
tangential gradient by Lagrange's identity. -/
lemma tangent_norm (g : Sphere → V) (x : Sphere) (ht : ⟪g x, (x : V)⟫ = 0) :
    ‖g x‖^2 =
      (component (axis 0) (axis 1) g x)^2 +
      (component (axis 0) (axis 2) g x)^2 +
      (component (axis 1) (axis 2) g x)^2 := by
  calc
    _ = ⟪g x,g x⟫ * ⟪(x : V),(x : V)⟫ - ⟪g x,(x : V)⟫^2 := by
      rw [ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sphere_unit]
      ring
    _ = _ := by
      simp only [component_eq, axis_inner]
      rw [inner_sum, inner_sum, inner_sum]
      ring

variable {u : Sphere → ℝ} {g : Sphere → V}

private lemma residual_component (h : Sobolev u g) (n : ℕ) (a b : V) (x : Sphere) :
    (component a b (tangential (avg n u) - g) x)^2 =
      residual n (component a b g) x := by
  rw [residual, ← component_avg h]
  simp only [component, Pi.sub_apply, inner_sub_left]

lemma error_eq (h : Sobolev u g) (n : ℕ) :
    errorSq u g (avg n u) =ᵐ[surf] residual n u +
      (residual n (component (axis 0) (axis 1) g) +
       residual n (component (axis 0) (axis 2) g) +
       residual n (component (axis 1) (axis 2) g)) := by
  filter_upwards [h.tangent] with x hx
  have ht : ⟪(tangential (avg n u) - g) x,(x : V)⟫ = 0 := by
    simp only [Pi.sub_apply, inner_sub_left, hx, tangent_orthogonal, sub_zero]
  have hnorm := tangent_norm _ _ ht
  simp only [residual_component h, Pi.sub_apply] at hnorm
  simp only [errorSq, dist_eq_norm, Real.norm_eq_abs, sq_abs, Pi.add_apply, hnorm]
  rfl

theorem error_tendsto (h : Sobolev u g) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (errorSq u g (avg n u) x) ∂surf)
      atTop (𝓝 0) := by
  let a := component (axis 0) (axis 1) g
  let b := component (axis 0) (axis 2) g
  let c := component (axis 1) (axis 2) g
  have ha : MemLp a 2 surf := component_mem h.grad _ _
  have hb : MemLp b 2 surf := component_mem h.grad _ _
  have hc : MemLp c 2 surf := component_mem h.grad _ _
  have he (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (errorSq u g (avg n u) x) ∂surf) =
        ENNReal.ofReal ((∫ x, residual n u x ∂surf) + ((∫ x, residual n a x ∂surf) +
          (∫ x, residual n b x ∂surf) + (∫ x, residual n c x ∂surf))) := by
    have hu := residual_int n h.value
    have hab := (residual_int n ha).add (residual_int n hb)
    have habc := hab.add (residual_int n hc)
    have hi := (hu.add habc).congr (error_eq h n).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)), integral_congr_ae (error_eq h n)]
    change ENNReal.ofReal (∫ x, (residual n u + (residual n a + residual n b +
      residual n c)) x ∂surf) = _
    rw [integral_add' hu habc, integral_add' hab (residual_int n hc),
      integral_add' (residual_int n ha) (residual_int n hb)]
  simp_rw [he]
  simpa using ENNReal.tendsto_ofReal ((residual_tendsto h.value).add
    (((residual_tendsto ha).add (residual_tendsto hb)).add (residual_tendsto hc)))

end Approximation

/-- Smooth even Sobolev density for the normalized round surface
measure, obtained by the polynomial averages. -/
theorem evenSobolevDensity : EvenSobolevDensity := by
  intro u g h he ε hε
  obtain ⟨n,hn⟩ := ((Approximation.error_tendsto h).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨Approximation.avg n u, Approximation.avg_smooth (h.value.integrable (by norm_num)) n,
    Approximation.avg_even he n, hn⟩

end Fisher.WeakSphere
