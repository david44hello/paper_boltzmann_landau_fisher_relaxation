-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationZonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

variable {f F : Density} {h : Kernel}

/-- Exact defect in the supporting hyperplane inequality for spherical Fisher information. -/
theorem fisher_defect (hf : PositiveSphere f) (hF : PositiveSphere F) :
    (∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * F x ∂surf) =
      sFisher F - ∫ x : Sphere, ‖logGrad F x - logGrad f x‖^2 * F x ∂surf := by
  have h₁ := Smooth.one hF.1
  have hG := green (log_smooth hf) h₁
  have hl : Integrable (fun x : Sphere => lap (logD f) x * F x) surf :=
    int_sphere ((log_smooth hf).laplacian.mul h₁.cont)
  have hq : Integrable (fun x : Sphere => ‖logGrad f x‖^2 * F x) surf :=
    int_sphere (((positiveSphere_gradient hf).norm.pow 2).mul h₁.cont)
  have hp : Integrable (fun x : Sphere => ⟪logGrad f x, tangential F x⟫) surf :=
    int_sphere ((positiveSphere_gradient hf).inner h₁.tan)
  have hd : Integrable (fun x : Sphere => ‖logGrad F x - logGrad f x‖^2 * F x) surf :=
    int_sphere ((((positiveSphere_gradient hF).sub
      (positiveSphere_gradient hf)).norm.pow 2).mul h₁.cont)
  calc
    _ = -2 * (∫ x : Sphere, lap (logD f) x * F x ∂surf) -
        (∫ x : Sphere, ‖logGrad f x‖^2 * F x ∂surf) := by
      rw [← integral_const_mul, ← integral_sub (hl.const_mul (-2)) hq]
      apply integral_congr_ae
      filter_upwards with x
      rw [sub_mul, mul_assoc]
      rfl
    _ = _ := by
      rw [show (∫ x : Sphere, lap (logD f) x * F x ∂surf) =
          -(∫ x : Sphere, ⟪logGrad f x, tangential F x⟫ ∂surf) from hG,
        neg_mul_neg, ← integral_const_mul, ← integral_sub (hp.const_mul 2) hq,
        sFisher, ← integral_sub (sphere_integrable hF).1 hd]
      apply integral_congr_ae
      filter_upwards with x
      rw [score_mul hF, real_inner_smul_right, norm_sub_sq_real, real_inner_comm]
      ring

/-- Convexity in the form used to compare a density with its heat evolution. -/
theorem fisher_convex (hf : PositiveSphere f) (hF : PositiveSphere F) :
    (∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * (F x - f x) ∂surf) ≤
      sFisher F - sFisher f := by
  have hc : Continuous (fun x : Sphere => -2 * lap (logD f) x - qGrad (logD f) x) :=
    (continuous_const.mul (log_smooth hf).laplacian).sub ((positiveSphere_gradient hf).norm.pow 2)
  simp_rw [mul_sub]
  rw [integral_sub, fisher_defect hf hF, fisher_defect hf hf]
  case hf => exact int_sphere (hc.mul (Smooth.one hF.1).cont)
  case hg => exact int_sphere (hc.mul (Smooth.one hf.1).cont)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, integral_zero, sub_zero]
  exact sub_le_sub (sub_le_self _ (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (hF.2 x).le)) le_rfl

/-- Lemma 3.3(a), pairing the first variation with the jump operator. -/
theorem jump_variation (hf : PositiveSphere f) (hi : IntegrableKernel h) :
    -(∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * jump h f x ∂surf) =
      2 * jumpK h f := by
  have hJ := jumpD_one hi hf.1
  simp_rw [← jumpD_eq]
  exact variation_of_gradient hf hi hJ.cont (jumpD_eq h f)
    (green (log_smooth hf) hJ) (gradient_jump hi hf.1)

/-- First variation along a Markov step, in particular a single heat step. -/
theorem Markov.variation (hm : Markov h) (hf : PositiveSphere f)
    (he : ∀ x : Sphere, F x = ∫ z : Sphere, f z * h (cosine (x,z)) ∂surf) :
    -(∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * (F x - f x) ∂surf) =
      2 * jumpK h f := by
  rw [← jump_variation hf hm.integrable]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (_ * ·) (hm.jump_eq hf.1 he x)

/-- The loss of Fisher information in one step is bounded by the jump cost. -/
theorem Markov.fisher_drop (hm : Markov h) (hf : PositiveSphere f) (hF : PositiveSphere F)
    (he : ∀ x : Sphere, F x = ∫ z : Sphere, f z * h (cosine (x,z)) ∂surf) :
    sFisher f - sFisher F ≤ 2 * jumpK h f := by
  linarith only [hm.variation hf he, fisher_convex hf hF]

/-- The integral of a zonal function is independent of the pole. -/
theorem integral_zonal (h : Kernel) (x y : Sphere) :
    (∫ z : Sphere, h (cosine (x,z)) ∂surf) =
      ∫ z : Sphere, h (cosine (y,z)) ∂surf := by
  let R := (ℝ ∙ ((y : V) - (x : V)))ᗮ.reflection
  have he : R y = x := Submodule.reflection_sub (by simp)
  rw [← integral_act R]
  simp only [cosine, coe_act, ← he, LinearIsometryEquiv.inner_map_map]

/-- Conservation of one positive mass suffices to recover the transition
normalization. Positivity of the output also forces the sections to be integrable. -/
theorem Markov.of_mass (hf : PositiveSphere f) (hF : PositiveSphere F)
    (hm : Measurable h) (hn : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ h c)
    (he : ∀ x : Sphere, F x = ∫ z : Sphere, f z * h (cosine (x,z)) ∂surf)
    (hmass : sMass F = sMass f) : Markov h := by
  let k := fun p : Pair => f p.2 * h (cosine p)
  have km : Measurable k := (((Smooth.one hf.1).cont.comp continuous_snd).measurable).mul
    (hm.comp cosine_cont.measurable)
  have kn (p : Pair) : 0 ≤ k p := mul_nonneg (hf.2 p.2).le (hn _ (cosine_mem p))
  have ki : Integrable k (surf.prod surf) := by
    refine (integrable_prod_iff km.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
    · by_contra hbad
      exact (hF.2 x).ne' ((he x).trans (integral_undef hbad))
    · refine (int_sphere (Smooth.one hF.1).cont).congr (ae_of_all _ fun x => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (kn _)]
      exact he x
  refine ⟨hm, hn, fun x => ?_⟩
  have hprod : sMass F = sMass f * (∫ z : Sphere, h (cosine (x,z)) ∂surf) := by
    calc
      _ = ∫ p, k p ∂surf.prod surf := by
        rw [integral_prod _ ki]
        exact integral_congr_ae (ae_of_all _ he)
      _ = _ := by
        rw [integral_prod_symm _ ki, sMass, ← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with y
        rw [integral_zonal h x y, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        simp only [k, cosine, real_inner_comm (y : V) (z : V)]
  exact mul_left_cancel₀ (sMass_positive hf).ne'
    (hprod.symm.trans (hmass.trans (mul_one _).symm))

end Fisher.Variation
