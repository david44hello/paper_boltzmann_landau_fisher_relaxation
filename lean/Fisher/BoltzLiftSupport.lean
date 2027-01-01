-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftDecay
public import Fisher.BoltzLiftTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- A regularized slice with a common lower weight and derivative bounds. -/
structure Slice (g : Density) (δ C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  lower : ∀ v, δ * background v ≤ g v
  decay : SpatialBounds g C
  positive : 0 < δ
  bound_pos : 0 < C

def coord (g : Density) (i : Fin 3) (v : V) := fderiv ℝ g v (east i)

def score (g : Density) (i : Fin 3) (v : V) := (g v)⁻¹ * coord g i v

theorem coord_sq (g : Density) (v : V) :
    ‖fderiv ℝ g v‖ ^ 2 = ∑ i, coord g i v ^ 2 := by
  have h : ‖gradient g v‖ = ‖fderiv ℝ g v‖ := LinearIsometryEquiv.norm_map _ _
  rw [← h, EuclideanSpace.real_norm_sq_eq]
  simp [coord, ← inner_gradient_left, east, EuclideanSpace.inner_single_right]

theorem coord_bound (g : Density) (i : Fin 3) (v : V) :
    ‖coord g i v‖ ≤ ‖fderiv ℝ g v‖ := by
  simpa [coord, east_norm] using (fderiv ℝ g v).le_opNorm (east i)

theorem coord_measurable (g : Density) (i : Fin 3) : Measurable (coord g i) := by
  have h := measurable_fderiv ℝ g
  unfold coord
  fun_prop

namespace Slice

variable {g h : Density} {δ C : ℝ}

theorem pos (hg : Slice g δ C) (v : V) : 0 < g v :=
  (mul_pos hg.positive (background_pos _)).trans_le (hg.lower v)

theorem ratio (hg : Slice g δ C) (v : V) : C * background v / g v ≤ C / δ := by
  rw [div_le_div_iff₀ (hg.pos v) hg.positive]
  nlinarith only [mul_le_mul_of_nonneg_left (hg.lower v) hg.bound_pos.le]

theorem integrable (hg : Slice g δ C) : Integrable g :=
  (background_integrable.const_mul C).mono' hg.smooth.continuous.aestronglyMeasurable
    (.of_forall hg.decay.value)

theorem coord_integrable (hg : Slice g δ C) (i : Fin 3) : Integrable (coord g i) :=
  (background_integrable.const_mul C).mono' (coord_measurable g i).aestronglyMeasurable
    (.of_forall fun v => (coord_bound g i v).trans (hg.decay.first v))

theorem score_measurable (hg : Slice g δ C) (i : Fin 3) : Measurable (score g i) :=
  hg.smooth.continuous.measurable.inv.mul (coord_measurable g i)

theorem score_bound (hg : Slice g δ C) (i : Fin 3) (v : V) : ‖score g i v‖ ≤ C / δ := by
  rw [score, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hg.pos v).le), inv_mul_eq_div]
  exact le_trans (div_le_div_of_nonneg_right
    ((coord_bound g i v).trans (hg.decay.first v)) (hg.pos v).le) (hg.ratio v)

theorem score_deriv (hg : Slice g δ C) (i : Fin 3) (v : V) :
    DifferentiableAt ℝ (score g i) v ∧
    coord (score g i) i v = fderiv ℝ (fderiv ℝ g) v (east i) (east i) / g v -
      (score g i v) ^ 2 := by
  have hv := hg.pos v
  have h₁ := (hasDerivAt_inv hv.ne').comp_hasFDerivAt v
    ((hg.smooth.differentiable (by simp)) v).hasFDerivAt
  have h₂ := (((smooth_fderiv hg.smooth).differentiable (by simp)) v).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (east i) v)
  have h₃ := h₁.mul h₂
  refine ⟨h₃.differentiableAt, ?_⟩
  unfold coord
  refine (DFunLike.congr_fun h₃.fderiv (east i)).trans ?_
  simp [coord, score, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

theorem score_deriv_bound (hg : Slice g δ C) (i : Fin 3) (v : V) :
    ‖coord (score g i) i v‖ ≤ C / δ + (C / δ) ^ 2 := by
  rw [(hg.score_deriv i v).2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h₁ := (fderiv ℝ (fderiv ℝ g) v (east i)).le_opNorm (east i)
    have h₂ := (fderiv ℝ (fderiv ℝ g) v).le_opNorm (east i)
    rw [east_norm, mul_one] at h₁ h₂
    rw [norm_div, Real.norm_of_nonneg (hg.pos v).le]
    exact (div_le_div_of_nonneg_right (h₁.trans (h₂.trans (hg.decay.second v)))
      (hg.pos v).le).trans (hg.ratio v)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg.score_bound i v) 2

theorem variation_eq (hg : Slice g δ C) (v : V) :
    -firstVariation g v = ∑ i, (2 * coord (score g i) i v + score g i v ^ 2) := by
  unfold firstVariation euclideanLap
  rw [coord_sq]
  simp_rw [(hg.score_deriv _ v).2]
  simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    score, mul_pow, ← Finset.sum_div, inv_pow]
  ring

theorem square_integrable (hg : Slice g δ C) (hh : Slice h δ C) (i : Fin 3) :
    Integrable (fun v => score g i v ^ 2 * h v) := by
  refine hh.integrable.bdd_mul (c := (C / δ) ^ 2) ((hg.score_measurable i).pow_const (2 : ℕ)).aestronglyMeasurable
    (.of_forall fun v => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hg.score_bound i v) 2

theorem mixed_integrable (hg : Slice g δ C) (hh : Slice h δ C) (i : Fin 3) :
    Integrable (fun v => score g i v * coord h i v) :=
  (hh.coord_integrable i).bdd_mul (hg.score_measurable i).aestronglyMeasurable
    (.of_forall (hg.score_bound i))

theorem diff_integrable (hg : Slice g δ C) (hh : Slice h δ C) (i : Fin 3) :
    Integrable (fun v => coord (score g i) i v * h v) :=
  hh.integrable.bdd_mul (coord_measurable _ _).aestronglyMeasurable
    (.of_forall (hg.score_deriv_bound i))

theorem ibp (hg : Slice g δ C) (hh : Slice h δ C) (i : Fin 3) :
    (∫ v, score g i v * coord h i v) = -∫ v, coord (score g i) i v * h v :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hg.diff_integrable hh i) (hg.mixed_integrable hh i)
    (hh.integrable.bdd_mul (hg.score_measurable i).aestronglyMeasurable
      (.of_forall (hg.score_bound i)))
    (fun v _ => (hg.score_deriv i v).1) (fun v _ => hh.smooth.differentiable (by simp) v)

def dualTerm (g h : Density) (i : Fin 3) (v : V) : ℝ :=
  -2 * (score g i v * coord h i v) + score g i v ^ 2 * h v

theorem dual_integrable (hg : Slice g δ C) (hh : Slice h δ C) (i : Fin 3) :
    Integrable (dualTerm g h i) :=
  ((hg.mixed_integrable hh i).const_mul _).add (hg.square_integrable hh i)

theorem pairing_eq (hg : Slice g δ C) (hh : Slice h δ C) :
    pairing g h = ∑ i, ∫ v, dualTerm g h i v := by
  let A := fun i v => 2 * (coord (score g i) i v * h v) + score g i v ^ 2 * h v
  have hA (i) : Integrable (A i) :=
    ((hg.diff_integrable hh i).const_mul _).add (hg.square_integrable hh i)
  calc
    _ = ∫ v, ∑ i, A i v := by
      apply integral_congr_ae
      filter_upwards with v
      rw [hg.variation_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by unfold A; ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hA i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold A dualTerm
      rw [integral_add ((hg.diff_integrable hh i).const_mul _) (hg.square_integrable hh i),
        integral_add ((hg.mixed_integrable hh i).const_mul _) (hg.square_integrable hh i),
        integral_const_mul, integral_const_mul, hg.ibp hh]
      ring

theorem pairing_self (hg : Slice g δ C) : pairing g g = -scoreInfo g := by
  rw [hg.pairing_eq hg, ← integral_finsetSum _ (fun i _ => hg.dual_integrable hg i),
    scoreInfo, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  rw [score_formula (hg.smooth.differentiable (by simp)) hg.pos, coord_sq, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold dualTerm score
  have hv := hg.pos v
  field_simp
  ring

/-- The Fisher supporting inequality. Equality holds at the base density. -/
theorem support (hg : Slice g δ C) (hh : Slice h δ C) :
    -scoreInfo h ≤ pairing g h := by
  rw [← hh.pairing_self, hh.pairing_eq hh, hg.pairing_eq hh]
  refine Finset.sum_le_sum fun i _ => integral_mono (hh.dual_integrable hh i)
    (hg.dual_integrable hh i) fun v => ?_
  have hv := hh.pos v
  have hs : coord h i v = score h i v * h v := by
    unfold score
    field_simp
  unfold dualTerm
  rw [hs]
  nlinarith only [mul_nonneg (sq_nonneg (score g i v - score h i v)) hv.le]

theorem variation_bound (hg : Slice g δ C) (v : V) :
    ‖-firstVariation g v‖ ≤ 2922 * C / δ := by
  rw [norm_neg, Real.norm_eq_abs, le_div_iff₀ hg.positive]
  apply le_of_mul_le_mul_right _ (background_pos v)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hg.lower v) (abs_nonneg _)).trans
    ((hg.decay.score hg.bound_pos hg.smooth hg.pos).variation v)

theorem test_integrable (hg : Slice g δ C) {u : Density} (hu : Integrable u) :
    Integrable (fun v => -firstVariation g v * u v) :=
  hu.bdd_mul (firstVariation_measurable hg.smooth.continuous).neg.aestronglyMeasurable
    (.of_forall hg.variation_bound)

end Slice

end Fisher.BoltzLift
