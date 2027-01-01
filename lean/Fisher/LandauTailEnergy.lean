-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailTest
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

def outside (R : ℝ) (v : V) : ℝ := if R < ‖v‖ then ‖v‖^2 else 0

/-- Energy in the strict exterior of a velocity ball. -/
def tail (R : ℝ) (g : Density) := ∫ v, outside R v * g v

theorem tail_eq_integral (R : ℝ) (g : Density) :
    tail R g = ∫ v in {v : V | R < ‖v‖}, ‖v‖^2 * g v := by
  rw [← integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [indicator, mem_ofPred_eq, outside]
  split <;> simp

theorem outside_nonneg (R : ℝ) (v : V) : 0 ≤ outside R v := by
  unfold outside
  split <;> positivity

theorem outside_le (R : ℝ) (v : V) : outside R v ≤ ‖v‖^2 := by
  unfold outside
  split
  · exact le_rfl
  · positivity

theorem outside_zero (v : V) : outside 0 v = ‖v‖^2 := by
  by_cases h : v = 0
  · simp [h, outside]
  simp [outside, norm_pos_iff.mpr h]

theorem outside_measurable (R : ℝ) : Measurable (outside R) := by
  unfold outside
  exact Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
    (by fun_prop) measurable_const

theorem mass_integrable {g : Density} (hn : Normalized g) : Integrable g := by
  by_contra h
  have := hn.mass
  rw [integral_undef h] at this
  norm_num at this

theorem energy_integrable {g : Density} (hn : Normalized g) :
    Integrable (fun v => ‖v‖^2 * g v) := by
  by_contra h
  have := hn.energy
  rw [integral_undef h] at this
  norm_num at this

theorem tail_integrable {g : Density} (hn : Normalized g) (R : ℝ) :
    Integrable (fun v => outside R v * g v) := by
  refine (energy_integrable hn).mono'
    ((outside_measurable R).aestronglyMeasurable.mul
      (mass_integrable hn).aestronglyMeasurable) ?_
  filter_upwards [hn.nonneg] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (outside_nonneg R v) hv)]
  exact mul_le_mul_of_nonneg_right (outside_le R v) hv

theorem tail_bounds {g : Density} (hn : Normalized g) (R : ℝ) : tail R g ∈ Icc 0 3 := by
  constructor
  · exact integral_nonneg_of_ae (hn.nonneg.mono fun v hv => mul_nonneg (outside_nonneg R v) hv)
  · exact (integral_mono_ae (tail_integrable hn R) (energy_integrable hn)
      (hn.nonneg.mono fun v hv => mul_le_mul_of_nonneg_right (outside_le R v) hv)).trans_eq hn.energy

theorem tail_zero {g : Density} (hn : Normalized g) : tail 0 g = 3 := by
  simp only [tail, outside_zero, hn.energy]

def sumEnergy (R : ℝ) (g : Density) (u : V × V) :=
  (outside R u.1 * g u.1) * g u.2 + g u.1 * (outside R u.2 * g u.2)

theorem sumEnergy_integral {g : Density} (hn : Normalized g) (R : ℝ) :
    Integrable (sumEnergy R g) pairs ∧ ∫ u, sumEnergy R g u ∂pairs = 2 * tail R g := by
  have h₁ := (tail_integrable hn R).mul_prod (mass_integrable hn)
  have h₂ := (mass_integrable hn).mul_prod (tail_integrable hn R)
  refine ⟨h₁.add h₂, ?_⟩
  unfold sumEnergy
  rw [integral_add h₁ h₂, integral_prod_mul (fun v => outside R v * g v) g,
    integral_prod_mul g (fun v => outside R v * g v), hn.mass]
  unfold tail
  ring

/-- Below the indicated radius the first and second derivatives vanish.
Radius zero also allows unrestricted tests. -/
def Localized (ψ : Density) (R : ℝ) : Prop :=
  R = 0 ∨ ∀ v, ‖v‖ ≤ R → gradient ψ v = 0 ∧ fderiv ℝ (gradient ψ) v = 0

theorem relative_energy (R : ℝ) (v w : V) (h : R < ‖v‖ ∨ R < ‖w‖) :
    ‖v-w‖^2 ≤ 4 * (outside R v + outside R w) := by
  have ht := norm_sub_le v w
  have hn := norm_nonneg (v-w)
  rcases le_total ‖w‖ ‖v‖ with hw|hv
  · have hv' : R < ‖v‖ := by grind
    rw [outside, ite_eq_left hv']
    nlinarith [outside_nonneg R w]
  · have hw' : R < ‖w‖ := by grind
    rw [show outside R w = ‖w‖^2 by simp [outside, hw']]
    nlinarith [outside_nonneg R v]

theorem localized_div {ψ : Density} {B R : ℝ} (h : Test ψ B) (hR : Localized ψ R) (v w : V) :
    |divV (direction ψ w) v| ≤ 24*B*(outside R v + outside R w) := by
  have hb := h.nonneg
  by_cases hp : R < ‖v‖ ∨ R < ‖w‖
  · refine (direction_div_bound h v w).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (relative_energy R v w hp) hb]
  push Not at hp
  rcases hR with hz|hz
  · subst R
    have hv := norm_le_zero_iff.mp hp.1
    have hw := norm_le_zero_iff.mp hp.2
    subst v w
    simpa [outside] using direction_div_bound h (0:V) 0
  · obtain ⟨hv,hd⟩ := hz v hp.1
    rw [direction_div h]
    simp [divV, hd, hv, (hz w hp.2).1, outside, not_lt.mpr hp.1, not_lt.mpr hp.2]

end Fisher.LandauTail
