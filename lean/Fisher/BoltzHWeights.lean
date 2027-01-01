-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHCutoff

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {g : Density} {C : ℝ}

/-- A fixed logarithmic weight for the first variation. The dependence
on the size of the background is a separate additive constant. -/
def logWeight (C : ℝ) (v : V) := 1 + C + 6 * Real.log (s v)

def majorant (C : ℝ) (n : ℕ) (v : V) := logWeight C v - Real.log (ε n)

lemma weighted_tail (C : ℝ) : Integrable (fun v => logWeight C v * tail v) := by
  have h : Integrable (fun v : V => s v ^ (-(7/2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  have hi : Integrable (fun v => Real.log (s v) * tail v) := by
    refine (h.const_mul 4).mono' ?_ (.of_forall fun v => ?_)
    · have hs := continuous_s.measurable
      unfold tail
      fun_prop
    have hp := s_pos v
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (one_le_s v)) (tail_pos v).le)]
    refine (mul_le_mul_of_nonneg_right
      (Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/4)) (tail_pos v).le).trans ?_
    rw [show -(7/2 : ℝ) / 2 = 1/4 - 2 by norm_num, Real.rpow_sub hp, Real.rpow_two]
    change s v ^ (1/4 : ℝ) / _ * (s v ^ 2)⁻¹ ≤ _
    exact le_of_eq (by ring)
  simp only [logWeight, add_mul, one_mul, mul_assoc]
  exact ((tail_integrable.add (tail_integrable.const_mul C)).add (hi.const_mul 6))

lemma majorant_integrable {A : Density} (ha : Integrable A)
    (hw : Integrable (fun v => logWeight C v * A v)) (n : ℕ) :
    Integrable (fun v => majorant C n v * A v) := by
  simp only [majorant, sub_mul]
  exact hw.sub (ha.const_mul _)

lemma background_le_sq (v : V) : background v ≤ tail v ^ 2 := by
  change (s v ^ 6)⁻¹ ≤ ((s v ^ 2)⁻¹) ^ 2
  rw [inv_pow, ← pow_mul]
  exact inv_anti₀ (pow_pos (s_pos v) _) (pow_le_pow_right₀ (one_le_s v) (by decide))

lemma tail_le_one (v : V) : tail v ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_s v))

lemma background_le_tail (v : V) : background v ≤ tail v :=
  (background_le_sq v).trans (by
    rw [sq]
    exact mul_le_of_le_one_left (tail_pos v).le (tail_le_one v))

lemma log_test_bound (hp : ∀ v, 0 < g v) (hC : 0 < C) (n : ℕ)
    (h : SpatialBounds (regularize n g) C) (v : V) :
    ‖test (regularize n g) v‖ ≤ majorant C n v := by
  have hg := regularize_pos hp n v
  have hu : regularize n g v ≤ C :=
    (le_abs_self _).trans ((h.value v).trans (mul_le_of_le_one_right hC.le
      ((background_le_tail v).trans (tail_le_one v))))
  have hl := Real.log_le_log (mul_pos (ε_pos n) (background_pos v))
    (show ε n * background v ≤ regularize n g v from le_add_of_nonneg_left (hp v).le)
  rw [Real.log_mul (ε_pos n).ne' (background_pos v).ne',
    show background v = (s v ^ 6)⁻¹ from rfl, Real.log_inv, Real.log_pow] at hl
  norm_num at hl
  rw [test, norm_neg, Real.norm_eq_abs, majorant, logWeight]
  refine abs_le.mpr ⟨by linarith, ?_⟩
  linarith [Real.log_le_sub_one_of_pos hg, Real.log_nonneg (one_le_s v),
    Real.log_nonpos (ε_pos n).le (ε_le n)]

lemma test_measurable (hg : Continuous g) : Measurable (test g) :=
  (measurable_const.add hg.measurable.log).neg

lemma test_tail (hf : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) (hC : 0 < C) (n : ℕ)
    (h : SpatialBounds (regularize n g) C) :
    Integrable (fun v => ‖test (regularize n g) v‖ * tail v) := by
  refine (majorant_integrable tail_integrable (weighted_tail C) n).mono'
    (((test_measurable (regularize_smooth hf n).continuous).norm.mul
      (show Measurable tail by unfold tail; fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (tail_pos _).le)]
  exact mul_le_mul_of_nonneg_right (log_test_bound hp hC n h v) (tail_pos v).le

lemma weighted_envelope (b : Kernel) (K C : ℝ) :
    Integrable (fun v => logWeight C v * collisionEnvelope b K v) := by
  convert ((weighted_tail C).const_mul (3 * B₂ b * (4 ^ 7 * K ^ 2))).mul_const
    (∫ z, relativeWeight z) using 1
  funext v
  dsimp only [collisionEnvelope]
  ring

/-- The integrated mixed collision error, uniform over the time strip. -/
def mixedError (A : Density) (C : ℝ) (n : ℕ) :=
  ε n * 3 * (∫ v, majorant C n v * A v)

theorem mixedError_lim {A : Density} (ha : Integrable A)
    (hw : Integrable (fun v => logWeight C v * A v)) :
    Tendsto (mixedError A C) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => ε n * Real.log (ε n)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ε_lim
  have h := ((ε_lim.mul_const 3).mul_const (∫ v, logWeight C v * A v)).sub
    ((hl.mul_const 3).mul_const (∫ v, A v))
  simp only [zero_mul, sub_zero] at h
  refine h.congr' (.of_forall fun n => ?_)
  simp only [mixedError, majorant, sub_mul]
  rw [integral_sub hw (ha.const_mul _), integral_const_mul]
  ring

end Fisher.BoltzH
