-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Fisher.Covariance

/-- A centered velocity law in principal axes, with total energy three. -/
structure Axes (μ : Measure V) (θ : Fin 3 → ℝ) : Prop where
  second : MemLp (fun v : V => v) 2 μ
  centered : ∀ i, (∫ v : V, v i ∂μ) = 0
  covariance : ∀ i j, (∫ v : V, v i * v j ∂μ) = if i = j then θ i else 0
  trace_eq : ∑ i, θ i = 3

/-- A square integrable score with the integration by parts identities for
constant and linear test functions. -/
structure Score (μ : Measure V) (U : V → V) : Prop where
  square : MemLp U 2 μ
  centered : ∀ i, (∫ v, U v i ∂μ) = 0
  mixed : ∀ i j, (∫ v, U v i * v j ∂μ) = if i = j then -1 else 0

/-- Score relative to the Gaussian with variances θ. -/
def residual (θ : Fin 3 → ℝ) (U : V → V) (v : V) : V :=
  WithLp.toLp 2 fun i => U v i + (θ i)⁻¹ * v i

/-- Information relative to the standard Gaussian, in score variables. -/
def relative (μ : Measure V) (U : V → V) : ℝ := ∫ v, ‖U v + v‖ ^ 2 ∂μ

/-- Excess of the trace of the inverse covariance over the dimension. -/
def defect (θ : Fin 3 → ℝ) : ℝ := (∑ i, (θ i)⁻¹) - 3

/-- Quadratic form of three times the identity minus the covariance. -/
def weight (θ : Fin 3 → ℝ) (u : V) : ℝ := ∑ i, (3 - θ i) * u i ^ 2

variable {μ : Measure V} {θ : Fin 3 → ℝ} {U : V → V}

theorem Axes.coord (h : Axes μ θ) (i : Fin 3) : MemLp (fun v : V => v i) 2 μ :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' h.second

theorem Score.coord (s : Score μ U) (i : Fin 3) : MemLp (fun v => U v i) 2 μ :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp_memLp' s.square

theorem Axes.variance (h : Axes μ θ) (i : Fin 3) : (∫ v : V, v i ^ 2 ∂μ) = θ i := by
  simpa [sq] using h.covariance i i

/-- A direction of zero variance would contradict the linear score identity. -/
theorem variance_pos (h : Axes μ θ) (s : Score μ U) (i : Fin 3) : 0 < θ i := by
  have hn : 0 ≤ θ i := h.variance i ▸ integral_nonneg (fun v => sq_nonneg (v i))
  refine lt_of_le_of_ne hn fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg (f := fun v : V => v i ^ 2) (fun v => sq_nonneg (v i))
    (h.coord i).integrable_sq).mp ((h.variance i).trans hz.symm)
  have hzero : (∫ v, U v i * v i ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he] with v hv
    change v i ^ 2 = 0 at hv
    simp [sq_eq_zero_iff.mp hv]
  simpa [hzero] using s.mixed i i

theorem residual_orthogonal (h : Axes μ θ) (s : Score μ U) (i j : Fin 3) :
    (∫ v, residual θ U v i * v j ∂μ) = 0 := by
  change (∫ v, (U v i + (θ i)⁻¹ * v i) * v j ∂μ) = 0
  simp only [add_mul, mul_assoc]
  rw [integral_add, integral_const_mul, s.mixed, h.covariance]
  · split
    · rw [inv_mul_cancel₀ (variance_pos h s i).ne']
      norm_num
    · ring
  · exact (s.coord i).integrable_mul (h.coord j)
  · exact ((h.coord i).integrable_mul (h.coord j)).const_mul _

theorem residual_square (h : Axes μ θ) (s : Score μ U) (i : Fin 3) :
    MemLp (fun v => residual θ U v i) 2 μ :=
  (s.coord i).add ((h.coord i).const_mul _)

private theorem shift_sq (h : Axes μ θ) (s : Score μ U) (i : Fin 3) (c : ℝ) :
    (∫ v, (U v i + c * v i) ^ 2 ∂μ) =
      (∫ v, U v i ^ 2 ∂μ) - 2 * c + c ^ 2 * θ i := by
  have he : ∀ v, (U v i + c * v i) ^ 2 =
      U v i ^ 2 + (2 * c) * (U v i * v i) + c ^ 2 * v i ^ 2 := by
    intro v
    ring
  have ha := (s.coord i).integrable_sq
  have hb := ((s.coord i).integrable_mul (h.coord i)).const_mul (2 * c)
  simp only [he]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, s.mixed, h.variance]
  · simp
    ring
  · exact ha
  · exact hb
  · exact ha.add hb
  · exact (h.coord i).integrable_sq.const_mul _

theorem score_sq_split (h : Axes μ θ) (s : Score μ U) (i : Fin 3) :
    (∫ v, U v i ^ 2 ∂μ) = (θ i)⁻¹ + ∫ v, residual θ U v i ^ 2 ∂μ := by
  change _ = _ + ∫ v, (U v i + (θ i)⁻¹ * v i) ^ 2 ∂μ
  rw [shift_sq h s]
  have hi := (variance_pos h s i).ne'
  field_simp
  ring

theorem integral_sq_coords {F : V → V}
    (hf : ∀ i, MemLp (fun v => F v i) 2 μ) :
    (∫ v, ‖F v‖ ^ 2 ∂μ) = ∑ i, ∫ v, F v i ^ 2 ∂μ := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ fun i _ => (hf i).integrable_sq

theorem relative_eq (h : Axes μ θ) (s : Score μ U) :
    relative μ U = (∫ v, ‖U v‖ ^ 2 ∂μ) - 3 := by
  unfold relative
  rw [integral_sq_coords (F := fun v => U v + v) (fun i => (s.coord i).add (h.coord i)),
    integral_sq_coords s.coord]
  have hs (i : Fin 3) : (∫ v, (U v + v) i ^ 2 ∂μ) =
      (∫ v, U v i ^ 2 ∂μ) - 2 + θ i := by
    simpa using shift_sq h s i 1
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.trace_eq]
  norm_num
  ring

/-- Orthogonal splitting of Fisher information in principal axes. -/
theorem fisher_split (h : Axes μ θ) (s : Score μ U) :
    relative μ U = defect θ + ∫ v, ‖residual θ U v‖ ^ 2 ∂μ := by
  rw [relative_eq h s, integral_sq_coords s.coord, integral_sq_coords (residual_square h s)]
  simp only [score_sq_split h s, Finset.sum_add_distrib, defect]
  ring

theorem weight_integrable {F : V → V} (θ : Fin 3 → ℝ)
    (hf : ∀ i, MemLp (fun v => F v i) 2 μ) :
    Integrable (fun v => weight θ (F v)) μ :=
  integrable_finsetSum _ fun i _ => (hf i).integrable_sq.const_mul _

theorem integral_weight {F : V → V} (θ : Fin 3 → ℝ)
    (hf : ∀ i, MemLp (fun v => F v i) 2 μ) :
    (∫ v, weight θ (F v) ∂μ) = ∑ i, (3 - θ i) * ∫ v, F v i ^ 2 ∂μ := by
  unfold weight
  rw [integral_finsetSum _ (fun i _ => (hf i).integrable_sq.const_mul _)]
  simp only [integral_const_mul]

theorem weight_split (h : Axes μ θ) (s : Score μ U) :
    (∫ v, weight θ (U v) ∂μ) =
      3 * defect θ + (∫ v, weight θ (residual θ U v) ∂μ) + 6 := by
  rw [integral_weight θ s.coord, integral_weight θ (residual_square h s)]
  have hi (i : Fin 3) : (3 - θ i) * (θ i)⁻¹ = 3 * (θ i)⁻¹ - 1 := by
    rw [sub_mul, mul_inv_cancel₀ (variance_pos h s i).ne']
  simp only [score_sq_split h s, mul_add, hi, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, defect]
  norm_num
  ring

theorem Axes.le_three (h : Axes μ θ) (s : Score μ U) (i : Fin 3) : θ i ≤ 3 := by
  rw [← h.trace_eq]
  exact Finset.single_le_sum (f := θ) (fun j _ => (variance_pos h s j).le)
    (Finset.mem_univ i)

theorem weight_nonneg (h : Axes μ θ) (s : Score μ U) (u : V) : 0 ≤ weight θ u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h.le_three s i)) (sq_nonneg _)

theorem defect_nonneg (h : Axes μ θ) (s : Score μ U) : 0 ≤ defect θ := by
  have hn : 0 ≤ ∑ i, (θ i - 2 + (θ i)⁻¹) := by
    apply Finset.sum_nonneg
    intro i _
    have hp := variance_pos h s i
    rw [← mul_nonneg_iff_of_pos_right hp]
    rw [add_mul, inv_mul_cancel₀ hp.ne']
    nlinarith [sq_nonneg (θ i - 1)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h.trace_eq] at hn
  norm_num at hn
  unfold defect
  linarith

/-- Comparison of the two finite parts of the decompositions. -/
theorem remainder_bound (h : Axes μ θ) (s : Score μ U) {m : ℝ} (hm : ∀ i, θ i ≤ m) :
    (3 - m) * relative μ U ≤ 3 * defect θ + ∫ v, weight θ (residual θ U v) ∂μ := by
  rw [fisher_split h s, mul_add, integral_sq_coords (residual_square h s),
    integral_weight θ (residual_square h s), Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (defect_nonneg h s)) ?_
  · exact sub_le_self _ ((variance_pos h s 0).le.trans (hm 0))
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hm i) _)
        (integral_nonneg fun _ => sq_nonneg _)

end Fisher.Covariance
