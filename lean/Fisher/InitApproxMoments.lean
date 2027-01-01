-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

/-- The five collision invariants in mass, momentum, energy order. -/
abbrev Data := ℝ × V × ℝ

def invariants (v : V) : Data := (1, v, ‖v‖ ^ 2)

def data (f : Density) : Data := ∫ v, f v • invariants v

def target : Data := (1, 0, 3)

def FiniteData (f : Density) : Prop := Integrable (fun v => f v • invariants v)

lemma continuous_invariants : Continuous invariants := by unfold invariants; fun_prop

lemma norm_invariants (v : V) : ‖invariants v‖ ≤ 1 + ‖v‖ ^ 2 := by
  simp only [invariants, Prod.norm_def, norm_one, Real.norm_of_nonneg (sq_nonneg _),
    max_le_iff]
  constructor
  · simp
  · constructor <;> nlinarith

lemma finiteData_of_quadratic {f : Density} (hf : AEStronglyMeasurable f volume)
    (hi : Integrable (fun v : V => (1 + ‖v‖ ^ 2) * f v)) : FiniteData f := by
  refine hi.norm.mono' (hf.smul continuous_invariants.aestronglyMeasurable)
    (.of_forall fun v => ?_)
  rw [norm_smul, norm_mul, mul_comm _ ‖f v‖, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (norm_invariants v) (norm_nonneg _)

variable {f : Density}

lemma int_of_normalized (hf : Normalized f) : Integrable f :=
  .of_integral_ne_zero (by rw [hf.mass]; norm_num)

lemma energy_int_of_normalized (hf : Normalized f) : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
  .of_integral_ne_zero (by rw [hf.energy]; norm_num)

lemma quadratic_int_of_normalized (hf : Normalized f) :
    Integrable (fun v => (1 + ‖v‖ ^ 2) * f v) := by
  simp_rw [add_mul, one_mul]
  exact (int_of_normalized hf).add (energy_int_of_normalized hf)

lemma finiteData_of_normalized (hf : Normalized f) : FiniteData f :=
  finiteData_of_quadratic (int_of_normalized hf).aestronglyMeasurable (quadratic_int_of_normalized hf)

lemma data_eq (hi : FiniteData f) :
    data f = (∫ v, f v, ∫ v, f v • v, ∫ v, ‖v‖ ^ 2 * f v) := by
  unfold FiniteData at hi
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [data, fst_integral hi]
    simp [invariants]
  · rw [data, snd_integral hi, fst_integral hi.snd]
    rfl
  · rw [data, snd_integral hi, snd_integral hi.snd]
    simp [invariants, mul_comm]

lemma data_of_normalized (hf : Normalized f) : data f = target := by
  rw [data_eq (finiteData_of_normalized hf), hf.mass, hf.mean, hf.energy]
  rfl

lemma normalized_of_data (hn : ∀ᵐ v, 0 ≤ f v) (hi : FiniteData f) (hd : data f = target) :
    Normalized f := by
  rw [data_eq hi, target, Prod.mk.injEq, Prod.mk.injEq] at hd
  unfold FiniteData at hi
  exact ⟨hn, hd.1, hi.snd.fst, hd.2.1, hd.2.2⟩

lemma gauss_data_int : FiniteData gauss :=
  finiteData_of_quadratic continuous_gauss.aestronglyMeasurable quadratic_weight.integrable

lemma gauss_mean : (∫ v : V, gauss v • v) = 0 := by
  have h := integral_neg_eq_self (fun v : V => gauss v • v) volume
  have he (v : V) : gauss (-v) = gauss v := by simp [gauss]
  simp only [he, smul_neg, integral_neg] at h
  have hh : (2 : ℝ) • (∫ v : V, gauss v • v) = 0 := by
    rw [two_smul, ← neg_add_cancel (∫ v : V, gauss v • v)]
    exact congrArg (fun x => x + ∫ v : V, gauss v • v) h.symm
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

lemma gauss_direction_int (w : V) (hw : ‖w‖ = 1) :
    Integrable (fun v => ⟪w, v⟫ ^ 2 * gauss v) := by
  apply quadratic_weight.integrable.mono' ((continuous_const.inner (𝕜 := ℝ)
    continuous_id).pow 2 |>.mul continuous_gauss |>.aestronglyMeasurable)
  filter_upwards with v
  change ‖⟪w, v⟫ ^ 2 * gauss v‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gauss_pos _).le)]
  have h := norm_inner_le_norm (𝕜 := ℝ) w v
  rw [hw, one_mul, Real.norm_eq_abs] at h
  apply mul_le_mul_of_nonneg_right _ (gauss_pos v).le
  nlinarith [sq_abs ⟪w, v⟫, abs_nonneg ⟪w, v⟫]

lemma gauss_direction (w : V) (hw : ‖w‖ = 1) :
    (∫ v, ⟪w, v⟫ ^ 2 * gauss v) = 1 := by
  let L := innerSL ℝ w
  have d (v : V) : fderiv ℝ L v w = 1 := by
    rw [L.hasFDerivAt.fderiv]
    change ⟪w, w⟫ = _
    rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have i : Integrable (fun v => fderiv ℝ gauss v w * L v) := by
    refine (gauss_direction_int w hw).neg.congr (.of_forall fun v => ?_)
    change -(⟪w, v⟫ ^ 2 * gauss v) = fderiv ℝ gauss v w * L v
    rw [gauss_deriv]
    change -(⟪w, v⟫ ^ 2 * gauss v) = -(⟪w, v⟫ * gauss v) * ⟪w, v⟫
    ring
  have j : Integrable (fun v => gauss v * fderiv ℝ L v w) := by
    simp only [d, mul_one]
    exact gauss_int
  have k : Integrable (fun v => gauss v * L v) := by
    have h := gauss_data_int
    unfold FiniteData at h
    exact (L.integrable_comp h.snd.fst).congr (.of_forall fun v => by
      change L (gauss v • v) = _
      rw [map_smul, smul_eq_mul])
  have hd : Differentiable ℝ gauss := by
    unfold gauss
    exact (contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const (2 : ℝ)).exp :
      ContDiff ℝ ∞ _).differentiable (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i j k
    (fun v _ => hd v) (fun v _ => L.differentiable v)
  rw [show (fun v => gauss v * fderiv ℝ L v w) = gauss by ext; simp only [d, mul_one],
    gauss_mass, ← integral_neg] at h
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards with v
  rw [gauss_deriv]
  change ⟪w, v⟫ ^ 2 * gauss v = -(-(⟪w, v⟫ * gauss v) * ⟪w, v⟫)
  ring

lemma gauss_energy : (∫ v : V, ‖v‖ ^ 2 * gauss v) = 3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [← b.sum_sq_inner_right, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => gauss_direction_int (b i) (b.norm_eq_one i))]
  simp [gauss_direction _ (b.norm_eq_one _)]

theorem gauss_normalized : Normalized gauss := by
  have h := gauss_data_int
  unfold FiniteData at h
  exact ⟨gauss_nonneg, gauss_mass, h.snd.fst, gauss_mean, gauss_energy⟩

end Fisher.InitApprox
