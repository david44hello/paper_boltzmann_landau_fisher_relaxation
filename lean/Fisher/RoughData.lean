-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauRough

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {g : Density} {γ q H : ℝ}

theorem RoughData.relative (h : RoughData g q H) :
    Integrable (fun v => g v * Real.log (g v / gauss v)) := by
  have hi := Covariance.density_integrable h.normalized
  have hg : Integrable gauss := .of_integral_ne_zero (by rw [Sobolev.gauss_mass]; norm_num)
  have h₂ : Integrable (fun x => ‖x‖ ^ 2 * g x) :=
    Integrable.of_integral_ne_zero (by rw [h.normalized.energy]; norm_num)
  have hw : Integrable (fun x => g x * Real.log (gauss x)) := by
    convert ((hi.mul_const (Real.log ((2*Real.pi)^(-(3:ℝ)/2)))).sub (h₂.div_const 2)) using 1
    ext v
    simp only [Pi.sub_apply,gauss,Real.log_mul (by positivity : (2*Real.pi)^(-(3:ℝ)/2) ≠ 0)
      (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine integrable_of_le_of_le ?_ ?_ ?_ (hi.sub hg) (h.log.sub hw)
  · exact (hi.aemeasurable.mul (hi.aemeasurable.div hg.aemeasurable).log).aestronglyMeasurable
  · filter_upwards [h.normalized.nonneg] with v hv
    change g v - gauss v ≤ g v * Real.log (g v / gauss v)
    linarith [WeakTime.gap_nonneg hv (Sobolev.gauss_pos v)]
  · filter_upwards [h.normalized.nonneg] with v hv
    change g v * Real.log (g v / gauss v) ≤
      g v * Real.log (1 + g v) - g v * Real.log (gauss v)
    rcases hv.eq_or_lt with he|hp
    · simp [← he]
    rw [Real.log_div hp.ne' (Sobolev.gauss_pos v).ne', mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.log_le_log hp
      (le_add_of_nonneg_left zero_le_one)) hp.le) le_rfl

theorem landau_creation_weak (hs : SphereFacts) (hc : LandauTheory)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (H : ℝ) :
    ∃ K > 0, ∀ g : Density, RoughData g (initialOrder γ 1) H →
      ∃ F u G, LandauSolution γ H K g F u G := by
  obtain ⟨K,hK,h⟩ := landau_rough hs hc hγ H
  exact ⟨K,hK,fun g hd => h g hd.normalized hd.relative hd.entropy_le hd.finite⟩

end Fisher
