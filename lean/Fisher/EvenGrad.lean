-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Angular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

private lemma tangent_path (x : Sphere) (w : V)
    (hw : ⟪(x : V), w⟫ = 0) :
    ∃ γ : ℝ → V, γ 0 = (x : V) ∧ HasDerivAt γ w 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.sphere (0 : V) 1 := by
  let q : ℝ → V := fun t => (x : V) + t • w
  have hq0 : q 0 = (x : V) := by simp [q]
  have hunit : ‖q 0‖ = 1 := by rw [hq0, sphere_unit]
  have hpos : 0 < ‖q 0‖ := by rw [hunit]; exact zero_lt_one
  have hq : HasDerivAt q w 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (x : V)).add
      ((hasDerivAt_id' (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) w))
    simp at h
    exact h
  have hw' : ⟪w, (x : V)⟫ = 0 := by
    rw [real_inner_comm, hw]
  have hxx : ⟪(x : V), (x : V)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow]
  have hsq : HasDerivAt (fun t => ‖q t‖ ^ 2) 0 0 := by
    have hformula : (fun t => ‖q t‖ ^ 2) =
        (fun t : ℝ => 1 + t * (t * ⟪w, w⟫)) := by
      funext t
      change ‖(x : V) + t • w‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hw, hw', hxx, mul_zero, zero_add, add_zero]
    rw [hformula]
    have ht := hasDerivAt_id' (0 : ℝ)
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (ht.mul (ht.mul (hasDerivAt_const (0 : ℝ) ⟪w, w⟫)))
    simp at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [Pi.add_apply, Pi.mul_apply, real_inner_self_eq_norm_sq]
  have hn : HasDerivAt (fun t => ‖q t‖) 0 0 := by
    have hs := hsq.sqrt (pow_ne_zero 2 hpos.ne')
    have hsqrt : (fun t => Real.sqrt (‖q t‖ ^ 2)) =
        (fun t => ‖q t‖) := by
      funext t
      exact Real.sqrt_sq (norm_nonneg _)
    rw [← hsqrt]
    simp only [zero_div, zero_mul, mul_zero] at hs
    exact hs
  have hi : HasDerivAt (fun t => ‖q t‖⁻¹) 0 0 := by
    have h := hn.inv hpos.ne'
    simp [hunit] at h
    exact h
  refine ⟨fun t => ‖q t‖⁻¹ • q t, ?_, ?_, ?_⟩
  · simp only [hq0, sphere_unit, inv_one, one_smul]
  · have h := hi.smul hq
    simp [hunit] at h
    exact h
  · have htend : Tendsto (fun t => ‖q t‖) (𝓝 (0 : ℝ)) (𝓝 ‖q 0‖) :=
      hn.continuousAt
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖q t‖ :=
      htend (Ioi_mem_nhds hpos)
    filter_upwards [hnear] with t ht
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']

private lemma logGrad_path_deriv {f : Density} (hf : PositiveSphere f)
    (x : Sphere) {γ : ℝ → V} {w : V}
    (hγ : HasDerivAt γ w 0) (h0 : γ 0 = (x : V))
    (hw : ⟪(x : V), w⟫ = 0) :
    HasDerivAt (fun t => Real.log (f (γ t))) ⟪logGrad f x, w⟫ 0 := by
  let g : Density := fun v => Real.log (f v)
  have hdf : DifferentiableAt ℝ f (x : V) :=
    (hf.1 x).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g (x : V) :=
    hdf.log (hf.2 x).ne'
  have hproj : ⟪logGrad f x, w⟫ = (fderiv ℝ g (x : V)) w := by
    change ⟪gradient g (x : V) -
      ⟪gradient g (x : V), (x : V)⟫ • (x : V), w⟫ = _
    rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero,
      inner_gradient_left]
  rw [hproj]
  have hd : HasFDerivAt g (fderiv ℝ g (x : V)) (γ 0) := by
    rw [h0]
    exact hdg.hasFDerivAt
  exact hd.comp_hasDerivAt (0 : ℝ) hγ

theorem sphere_score_odd {f : Density} (hf : PositiveSphere f)
    (he : EvenSphere f) (x : Sphere) :
    logGrad f (-x) = -logGrad f x := by
  let w := logGrad f (-x) + logGrad f x
  have hx : ⟪(x : V), logGrad f x⟫ = 0 := by
    rw [real_inner_comm]
    exact tangent_orthogonal (fun v => Real.log (f v)) x
  have hy : ⟪(x : V), logGrad f (-x)⟫ = 0 := by
    have h : ⟪logGrad f (-x), -(x : V)⟫ = 0 :=
      tangent_orthogonal (fun v => Real.log (f v)) (-x)
    rw [inner_neg_right, neg_eq_zero] at h
    rw [real_inner_comm]
    exact h
  have hw : ⟪(x : V), w⟫ = 0 := by
    dsimp only [w]
    rw [inner_add_right, hy, hx, add_zero]
  obtain ⟨γ, h0, hγ, hmem⟩ := tangent_path x w hw
  have hneg : ⟪((-x : Sphere) : V), -w⟫ = 0 := by
    change ⟪-(x : V), -w⟫ = 0
    rw [inner_neg_left, inner_neg_right, hw, neg_zero, neg_zero]
  have h0neg : -γ 0 = ((-x : Sphere) : V) := by
    rw [h0]
    rfl
  have d₁ := logGrad_path_deriv hf x hγ h0 hw
  have d₂ := logGrad_path_deriv hf (-x)
    (γ := fun t => -γ t) (w := -w) hγ.neg h0neg hneg
  have heq : (fun t => Real.log (f (-(γ t)))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => Real.log (f (γ t))) := by
    filter_upwards [hmem] with t ht
    exact congrArg Real.log (he ⟨γ t, ht⟩)
  have hpair : ⟪logGrad f (-x), -w⟫ = ⟪logGrad f x, w⟫ :=
    d₂.unique (d₁.congr_of_eventuallyEq heq)
  rw [inner_neg_right] at hpair
  have hself : ⟪w, w⟫ = 0 := by
    change ⟪logGrad f (-x) + logGrad f x, w⟫ = 0
    rw [inner_add_left, ← hpair, add_neg_cancel]
  have hz : w = 0 := inner_self_eq_zero.mp hself
  exact eq_neg_of_add_eq_zero_left hz

end Fisher
