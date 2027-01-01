-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

open scoped Pointwise InnerProductSpace

/-- Action of a linear isometry on directions. -/
def onSphere (A : V ≃ₗᵢ[ℝ] V) (x : Sphere) : Sphere :=
  ⟨A x, by simp⟩

lemma onSphere_continuous (A : V ≃ₗᵢ[ℝ] V) : Continuous (onSphere A) :=
  (A.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Invariance of the given normalization follows directly from the
cone definition of surface area and preservation of volume. -/
lemma surf_map (A : V ≃ₗᵢ[ℝ] V) : Measure.map (onSphere A) surf = surf := by
  have hcone (s : Set Sphere) :
      Ioo (0:ℝ) 1 • (Subtype.val '' (onSphere A ⁻¹' s)) =
        A ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, A x, ⟨onSphere A x, hx, rfl⟩, (map_smul A r (x : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
      refine ⟨r, hr, A.symm x, ⟨onSphere A.symm x, ?_, rfl⟩, ?_⟩
      · change onSphere A (onSphere A.symm x) ∈ s
        have h : onSphere A (onSphere A.symm x) = x := Subtype.ext (A.apply_symm_apply x)
        rwa [h]
      · apply A.injective
        rw [map_smul, A.apply_symm_apply]
        exact he
  have hv (s : Set V) : volume (A ⁻¹' s) = volume s := by
    calc
      _ = (volume.map A.toMeasurableEquiv) s := (A.toMeasurableEquiv.map_apply s).symm
      _ = _ := congrArg (fun μ : Measure V => μ s) A.measurePreserving.map_eq
  have hm := (onSphere_continuous A).measurable
  ext s hs
  rw [Measure.map_apply hm hs, surf, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs, hcone, hv]

lemma sphere_integral_invariant (A : V ≃ₗᵢ[ℝ] V) {g : Sphere → ℝ} (hg : Continuous g) :
    (∫ x, g (onSphere A x) ∂surf) = ∫ x, g x ∂surf := by
  rw [← integral_map (onSphere_continuous A).measurable.aemeasurable
    hg.aestronglyMeasurable, surf_map]

def coord (v : V) (x : Sphere) : ℝ := ⟪v,(x : V)⟫

@[fun_prop] lemma coord_continuous (v : V) : Continuous (coord v) := by
  unfold coord
  fun_prop

lemma coord_rotate (A : V ≃ₗᵢ[ℝ] V) (v : V) (x : Sphere) :
    coord v (onSphere A x) = coord (A.symm v) x := by
  exact (A.symm.inner_map_eq_flip v (x : V)).symm

lemma transverse_moment_zero {a b : V} (hab : ⟪a,b⟫ = 0) (k : ℕ) :
    (∫ x, coord a x ^ k * coord b x ∂surf) = 0 := by
  let A := (ℝ ∙ a).reflection
  have ha : A.symm a = a :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hb : A.symm b = -b :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hab)
  have hi := sphere_integral_invariant A (g := fun x => coord a x ^ k * coord b x) (by fun_prop)
  have hn (x : Sphere) : coord (-b) x = -coord b x := inner_neg_left _ _
  simp_rw [coord_rotate, ha, hb, hn, mul_neg, integral_neg] at hi
  linarith

/-- Differentiating the vanishing transverse moment under a rotation
relates two successive moments of the same parity. -/
lemma transverse_moment {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) (k : ℕ) :
    ((k:ℝ)+1) * (∫ x, coord a x ^ k * coord b x ^ 2 ∂surf) =
      ∫ x, coord a x ^ (k+2) ∂surf := by
  let F := fun (t : ℝ) (x : Sphere) =>
    (coord a x + t * coord b x)^(k+1) * (coord b x - t * coord a x)
  let D := fun (t : ℝ) (x : Sphere) =>
    ((k:ℝ)+1)*(coord a x + t * coord b x)^k * coord b x * (coord b x - t * coord a x) -
      (coord a x + t * coord b x)^(k+1) * coord a x
  have hz (t : ℝ) : (∫ x, F t x ∂surf) = 0 := by
    have h : ⟪a+t • b,b-t • a⟫ = 0 := by
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha, hb, hab, real_inner_comm a b]
      ring
    simpa [F, coord, inner_add_left, inner_sub_left, real_inner_smul_left] using
      transverse_moment_zero h (k+1)
  have hd (x : Sphere) (t : ℝ) : HasDerivAt (F · x) (D t x) t := by
    have h₁ := (((hasDerivAt_id' t).mul_const (coord b x)).const_add (coord a x)).pow (k+1)
    have h₂ := ((hasDerivAt_id' t).mul_const (coord a x)).const_sub (coord b x)
    convert h₁.mul h₂ using 1
    simp [D, sub_eq_add_neg]
  have hF (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hD : Continuous (fun p : ℝ × Sphere => D p.1 p.2) := by unfold D; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_univ (X := Sphere))).exists_bound_of_continuousOn hD.continuousOn
  have h₀ : Integrable (F 0) surf :=
    (hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd0 : Continuous (D 0) := by unfold D; fun_prop
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := surf) (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) h₀ hd0.aestronglyMeasurable
    (ae_of_all _ fun x t ht => hC (t,x) ⟨ht, mem_univ _⟩) (integrable_const C)
    (ae_of_all _ fun x t _ => hd x t)
  have hi := hint.2
  simp_rw [hz] at hi
  have hzero := hi.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have he : D 0 = fun x => ((k:ℝ)+1) * (coord a x ^ k * coord b x ^ 2) -
      coord a x ^ (k+2) := by
    ext x
    unfold D
    ring
  have h₁ : Integrable (fun x => coord a x ^ k * coord b x ^ 2) surf :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun x => coord a x ^ (k+2)) surf :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [he, integral_sub (h₁.const_mul _) h₂, integral_const_mul, sub_eq_zero] at hzero
  exact hzero

lemma height_recurrence (k : ℕ) :
    ((k:ℝ)+3) * (∫ x, coord axis x ^ (k+2) ∂surf) =
    ((k:ℝ)+1) * (∫ x, coord axis x ^ k ∂surf) := by
  let u : V := EuclideanSpace.single 0 1
  let v : V := EuclideanSpace.single 1 1
  have hu := transverse_moment (a := axis) (b := u) axis_norm (by simp [u])
    (by simp [axis, u, EuclideanSpace.inner_single_left]) k
  have hv := transverse_moment (a := axis) (b := v) axis_norm (by simp [v])
    (by simp [axis, v, EuclideanSpace.inner_single_left]) k
  have hs (x : Sphere) : coord u x ^ 2 + coord v x ^ 2 + coord axis x ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : V)
    rw [sphere_unit, Fin.sum_univ_three] at h
    simp [coord, axis, u, v, EuclideanSpace.inner_single_left]
    linarith
  have he (x : Sphere) : coord axis x ^ k =
      coord axis x ^ k * coord u x ^ 2 + coord axis x ^ k * coord v x ^ 2 +
        coord axis x ^ (k+2) := by
    linear_combination -(coord axis x ^ k) * hs x
  have hi (w : V) : Integrable (fun x => coord axis x ^ k * coord w x ^ 2) surf :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => coord axis x ^ (k+2)) surf :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have huv : Integrable (fun x => coord axis x ^ k * coord u x ^ 2 +
      coord axis x ^ k * coord v x ^ 2) surf := (hi u).add (hi v)
  rw [show (fun x => coord axis x ^ k) = _ from funext he,
    integral_add huv hj, integral_add (hi u) (hi v)]
  linarith

theorem height_moments (k : ℕ) :
    (∫ x, coord axis x ^ k ∂surf) = (∫ t in (-1:ℝ)..1, t ^ k) / 2 := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have he := transverse_moment_zero (a := 0) (b := axis) (by simp) 0
    simpa [integral_id] using he
  | more k ih _ =>
    have ht := height_recurrence k
    rw [ih, integral_pow] at ht
    rw [integral_pow, show k+2+1 = k+1+2 by omega, pow_add (-1:ℝ) (k+1) 2]
    push_cast at ht ⊢
    have hn : (0:ℝ) < k+1 := by positivity
    have hp : (0:ℝ) < k+2+1 := by positivity
    simp only [one_pow] at ht ⊢
    field_simp at ht ⊢
    linarith

end Fisher.Sharp
