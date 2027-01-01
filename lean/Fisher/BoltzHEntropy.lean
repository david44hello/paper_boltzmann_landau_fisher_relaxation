-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHWeights

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {g : Density} {C : ℝ}

def absoluteEntropy (g : Density) := ∫ v, g v * Real.log (g v)

private lemma mul_log_estimate {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1)
    (hC : 0 < C) (h : x ≤ C * r ^ 2) :
    |x * Real.log x| ≤ (1 + C + C ^ 2) * r := by
  have hxr : x ≤ C * r := h.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left hr.le hr') hC.le)
  have hxc := hxr.trans (mul_le_of_le_one_right hC.le hr')
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hx)) hx.le
    rw [Real.log_div hr.ne' hx.ne', mul_sub x (r / x), mul_div_cancel₀ _ hx.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hr)) hx.le
    rw [Real.log_inv, mul_sub, ← div_eq_mul_inv] at h₂
    have h₃ : x / r ≤ C * r := (div_le_iff₀ hr).mpr (by linarith)
    linarith only [h₁, h₂, h₃, hx, mul_nonneg (sq_nonneg C) hr.le]
  · have h₁ := (Real.log_le_sub_one_of_pos hx).trans (by linarith : x - 1 ≤ C)
    linarith only [mul_le_mul_of_nonneg_left h₁ hx.le, mul_le_mul_of_nonneg_right hxr hC.le,
      hr, mul_pos hC hr]

lemma entropy_bound (hp : ∀ v, 0 < g v) (hC : 0 < C)
    (h : SpatialBounds g C) (v : V) :
    ‖g v * Real.log (g v)‖ ≤ (1 + C + C ^ 2) * tail v := by
  rw [Real.norm_eq_abs]
  apply mul_log_estimate (hp v) (tail_pos v) (tail_le_one v) hC
  exact (le_abs_self _).trans ((h.value v).trans
    (mul_le_mul_of_nonneg_left (background_le_sq v) hC.le))

lemma entropy_integrable (hg : Continuous g) (hp : ∀ v, 0 < g v) (hC : 0 < C)
    (h : SpatialBounds g C) : Integrable (fun v => g v * Real.log (g v)) :=
  (tail_integrable.const_mul _).mono' (Real.continuous_mul_log.comp hg).aestronglyMeasurable
    (.of_forall (entropy_bound hp hC h))

theorem entropy_lim (hf : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) (hC : 0 < C)
    (h : ∀ n, SpatialBounds (regularize n g) C) :
    Tendsto (fun n => absoluteEntropy (regularize n g)) atTop (𝓝 (absoluteEntropy g)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (entropy_integrable (regularize_smooth hf n).continuous (regularize_pos hp n)
      hC (h n)).aestronglyMeasurable) (tail_integrable.const_mul (1 + C + C ^ 2))
    (fun n => .of_forall (entropy_bound (regularize_pos hp n) hC (h n))) ?_
  exact ae_of_all _ fun v => (Real.continuous_mul_log.tendsto (g v)).comp (regularize_lim g v)

/-- Normalization fixes the contribution from the reference Maxwellian. -/
theorem relative_entropy (hn : Normalized g) (hp : ∀ v, 0 < g v)
    (hi : Integrable (fun v => g v * Real.log (g v))) :
    Integrable (fun v => g v * Real.log (g v / gauss v)) ∧
    entropy g = absoluteEntropy g - Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) + 3 / 2 := by
  let a := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have ha : 0 < a := by unfold a; positivity
  have he : (fun v => g v * Real.log (g v / gauss v)) =
      fun v => g v * Real.log (g v) - Real.log a * g v + (‖v‖ ^ 2 * g v) / 2 := by
    funext v
    change g v * Real.log (g v / (a * Real.exp _)) = _
    rw [Real.log_div (hp v).ne' (mul_pos ha (Real.exp_pos _)).ne',
      Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hm := (integrable_density hn).const_mul (Real.log a)
  have hu : Integrable (fun v => ‖v‖ ^ 2 * g v) :=
    .of_integral_ne_zero (by rw [hn.energy]; norm_num)
  rw [entropy, he]
  refine ⟨(hi.sub hm).add (hu.div_const _), ?_⟩
  have hsub : Integrable (fun v => g v * Real.log (g v) - Real.log a * g v) := hi.sub hm
  rw [integral_add hsub (hu.div_const 2), integral_sub hi hm, integral_const_mul,
    integral_div, hn.mass, hn.energy, mul_one]
  rfl

end Fisher.BoltzH
