-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian
open scoped BoundedContinuousFunction

variable {f g : Density}

lemma FiniteData.add (hf : FiniteData f) (hg : FiniteData g) : FiniteData (f + g) := by
  simp only [FiniteData, Pi.add_apply, add_smul]
  exact Integrable.add hf hg

lemma data_add (hf : FiniteData f) (hg : FiniteData g) :
    data (f + g) = data f + data g := by
  simp only [data, Pi.add_apply, add_smul]
  exact integral_add hf hg

lemma FiniteData.smul (hf : FiniteData f) (c : ℝ) : FiniteData (c • f) := by
  simp only [FiniteData, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact Integrable.smul c hf

lemma data_smul (c : ℝ) (f : Density) : data (c • f) = c • data f := by
  simp only [data, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

/-- Smooth compact perturbations in the uniform norm. -/
def tests : Submodule ℝ (V →ᵇ ℝ) where
  carrier := {u | ContDiff ℝ ∞ (u : Density) ∧ HasCompactSupport (u : Density)}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun {_ _} hu hv => ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' := fun c _ hu => ⟨contDiff_const.smul hu.1,
    HasCompactSupport.smul_left (f := fun _ => c) hu.2⟩

lemma bounded_data (u : V →ᵇ ℝ) : FiniteData ((u : Density) * gauss) := by
  simp only [FiniteData, Pi.mul_apply, mul_smul]
  exact Integrable.bdd_smul gauss_data_int ‖u‖ u.continuous.aestronglyMeasurable
    (.of_forall u.norm_coe_le_norm)

/-- Moments of a compactly supported change of Maxwellian ratio. -/
def testData : tests →ₗ[ℝ] Data where
  toFun u := data ((u.val : Density) * gauss)
  map_add' u v := by
    change data (((u.val : Density) + v.val) * gauss) = _
    rw [add_mul, data_add (bounded_data _) (bounded_data _)]
  map_smul' c u := by
    change data ((c • (u.val : Density)) * gauss) = c • _
    rw [smul_mul_assoc, data_smul]

lemma invariants_separate (L : Data →ₗ[ℝ] ℝ) (h : ∀ v, L (invariants v) = 0) :
    L = 0 := by
  have m : L (1, 0, 0) = 0 := by simpa [invariants] using h 0
  have p (v : V) : L (0, v, 0) = 0 := by
    have e : invariants v - invariants (-v) = (2 : ℝ) • ((0, v, 0) : Data) := by
      ext <;> simp [invariants, two_smul]
    have a := congrArg L e
    rw [map_sub, map_smul, h, h, smul_eq_mul] at a
    linarith
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v := b 0
  have hv : ‖v‖ = 1 := b.norm_eq_one 0
  have e : L (0, 0, 1) = 0 := by
    rw [show ((0, 0, 1) : Data) = invariants v - (1, 0, 0) - (0, v, 0) by
      ext <;> simp [invariants, hv]]
    rw [map_sub, map_sub, h, m, p, sub_zero, sub_zero]
  apply LinearMap.ext
  rintro ⟨a, x, c⟩
  change L (a, x, c) = 0
  rw [show ((a, x, c) : Data) = a • ((1, 0, 0) : Data) + (0, x, 0) +
      c • ((0, 0, 1) : Data) by ext <;> simp]
  simp only [map_add, map_smul, m, p, e, smul_zero, add_zero]

/-- The five constraints can be assigned independently by test functions.
A functional annihilating all their moments vanishes on the invariants. -/
theorem testData_range : LinearMap.range testData = ⊤ := by
  by_contra h
  obtain ⟨L, hn, hl⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr h) inferInstance
  have hz (u : tests) : L (testData u) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hl]
    exact ⟨testData u, ⟨u, rfl⟩, rfl⟩
  let l := L.toContinuousLinearMap
  let F := fun v => l (gauss v • invariants v)
  have hc : Continuous F := l.continuous.comp (continuous_gauss.smul continuous_invariants)
  have ha : ∀ᵐ v, F v = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
    intro g hd hk
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hd.continuous
    let u : tests := ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hd.continuous C hC, hd, hk⟩
    have hi := bounded_data u.val
    unfold FiniteData at hi
    have he := (l.integral_comp_comm hi).trans (hz u)
    change (∫ v, l ((g v * gauss v) • invariants v)) = 0 at he
    simpa only [F, mul_smul, map_smul] using he
  have he : F = fun _ => 0 := Measure.eq_of_ae_eq ha hc continuous_const
  apply hn
  apply invariants_separate
  intro v
  have hv : l (gauss v • invariants v) = 0 := congrFun he v
  rw [map_smul, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (gauss_pos v).ne'

/-- A continuous linear choice of corrections in the uniform norm. -/
theorem exists_correction :
    ∃ R : Data →L[ℝ] tests, ∀ y : Data, testData (R y) = y := by
  obtain ⟨R, hR⟩ := testData.exists_rightInverse_of_surjective testData_range
  have h : Continuous R := by
    exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Data) (F' := tests) R
  refine ⟨⟨R, h⟩, ?_⟩
  intro y
  exact DFunLike.congr_fun hR y

end Fisher.InitApprox
