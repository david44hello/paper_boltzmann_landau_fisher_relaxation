-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

namespace Approximation
open scoped Pointwise InnerProductSpace

/-! Normalized polynomial kernels on the round sphere. -/

def action (e : V ≃ₗᵢ[ℝ] V) : Sphere ≃ₜ Sphere where
  toFun x := ⟨e x, by simp⟩
  invFun x := ⟨e.symm x, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma invariant (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (action e) surf surf := by
  refine ⟨(action e).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (action e).continuous.measurable hs]
  unfold surf
  rw [smul_apply, smul_apply, Measure.toSphere_apply' _
    ((action e).continuous.measurable hs), Measure.toSphere_apply' _ hs]
  have h : Ioo (0 : ℝ) 1 • ((↑) '' (action e ⁻¹' s) : Set V) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set V)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨x,hx,rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨action e x, hx, rfl⟩, (map_smul e r (x : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨x,hx,rfl⟩, he⟩
      refine ⟨r, hr, _, ⟨(action e).symm x, ?_, rfl⟩, ?_⟩
      · simpa using hx
      · apply e.injective
        rw [map_smul]
        change r • e (e.symm x) = e v
        rw [e.apply_symm_apply]
        exact he
  rw [h, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

lemma integral_action (e : V ≃ₗᵢ[ℝ] V) (f : Sphere → ℝ) :
    (∫ x, f (action e x) ∂surf) = ∫ x, f x ∂surf :=
  (invariant e).integral_comp (action e).measurableEmbedding f

lemma full_support : Measure.IsOpenPosMeasure surf :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

lemma int_mul {a f : Sphere → ℝ} (ha : Continuous a) (hf : Integrable f surf) :
    Integrable (fun x => a x * f x) surf :=
  hf.mul_of_top_right (ha.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma int_cont {a : Sphere → ℝ} (ha : Continuous a) : Integrable a surf :=
  ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def peak (x y : V) : ℝ := 1 + ⟪x,y⟫

lemma peak_self (x : Sphere) : peak x x = 2 := by
  rw [peak, real_inner_self_eq_norm_sq, sphere_unit]
  norm_num

lemma peak_lt {x y : Sphere} (h : y ≠ x) : peak x y < peak x x := by
  have hp : 0 < ‖(x : V) - y‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e.symm)))
  rw [norm_sub_sq_real, sphere_unit, sphere_unit] at hp
  rw [peak_self, peak]
  linarith

lemma peak_nonneg (x y : Sphere) : 0 ≤ peak x y := by
  change 0 ≤ 1 + cosine (x,y)
  linarith only [(cosine_mem (x,y)).1]

def pole : Sphere := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

def mass (n : ℕ) : ℝ := ∫ y : Sphere, peak pole y ^ n ∂surf

lemma mass_eq (n : ℕ) (x : Sphere) : mass n = ∫ y : Sphere, peak x y ^ n ∂surf := by
  let e : V ≃ₗᵢ[ℝ] V := (ℝ ∙ ((pole : V) - x))ᗮ.reflection
  have he : e pole = x := Submodule.reflection_sub (by simp)
  rw [← integral_action e (fun y : Sphere => peak x y ^ n)]
  unfold mass
  congr 1
  funext y
  change peak pole y ^ n = peak x (e y) ^ n
  rw [← he, peak, peak, e.inner_map_map]

lemma mass_pos (n : ℕ) : 0 < mass n := by
  have := full_support
  have hc : Continuous (fun y : Sphere => peak pole y ^ n) := by unfold peak; fun_prop
  exact integral_pos_of_integrable_nonneg_ne_zero (x := pole) hc (int_cont hc)
    (fun y => pow_nonneg (peak_nonneg _ _) _) (by simp [peak_self])

def kernel (n : ℕ) (x y : V) : ℝ := (mass n)⁻¹ * peak x y ^ n

def avg (n : ℕ) (f : Sphere → ℝ) (x : V) : ℝ :=
  ∫ y : Sphere, kernel n x y * f y ∂surf

lemma kernel_symm (n : ℕ) (x y : V) : kernel n x y = kernel n y x := by
  simp only [kernel, peak, real_inner_comm x y]

lemma kernel_nonneg (n : ℕ) (x y : Sphere) : 0 ≤ kernel n x y :=
  mul_nonneg (inv_nonneg.mpr (mass_pos _).le) (pow_nonneg (peak_nonneg _ _) _)

lemma kernel_int (n : ℕ) (x : Sphere) : (∫ y : Sphere, kernel n x y ∂surf) = 1 := by
  unfold kernel
  rw [integral_const_mul, ← mass_eq, inv_mul_cancel₀ (mass_pos n).ne']

lemma kernel_cont (n : ℕ) (x : V) : Continuous (fun y : Sphere => kernel n x y) := by
  unfold kernel peak
  fun_prop

lemma avg_even {u : Sphere → ℝ} (hu : ∀ᵐ x ∂surf, u (-x) = u x) (n : ℕ) :
    EvenSphere (avg n u) := by
  intro x
  let e := LinearIsometryEquiv.neg ℝ (E := V)
  unfold avg
  rw [← integral_action e (fun y : Sphere => kernel n (-(x : V)) y * u y)]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  change kernel n (-(x : V)) (-(y : V)) * u (-y) = kernel n x y * u y
  simp [kernel, peak, hy]

lemma avg_tendsto_continuous {f : Sphere → ℝ} (hf : Continuous f) (x : Sphere) :
    Tendsto (fun n => avg n f x) atTop (𝓝 (f x)) := by
  have := full_support
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := surf) (x₀ := x) (c := fun y : Sphere => peak x y) isCompact_univ
    (by unfold peak; fun_prop) (fun y _ hy => peak_lt hy) (fun _ _ => peak_nonneg _ _)
    (by simp [peak_self]) (by simp) hf.continuousOn
  simpa only [setIntegral_univ, smul_eq_mul, avg, kernel, mul_assoc, integral_const_mul,
    mass_eq _ x] using h

end Approximation
end Fisher.WeakSphere
