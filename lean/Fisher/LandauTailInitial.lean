-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailFamily
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

theorem tail_vanish {g : Density} (hn : Normalized g) :
    Tendsto (fun n : ℕ => tail (2^n) g) atTop (𝓝 0) := by
  let a := fun (n : ℕ) (v : V) => outside (2^n) v * g v
  have hm (n : ℕ) : AEStronglyMeasurable (a n) volume :=
    (tail_integrable hn _).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ v, ‖a n v‖ ≤ ‖v‖^2 * g v := by
    filter_upwards [hn.nonneg] with v hv
    unfold a
    rw [Real.norm_of_nonneg (mul_nonneg (outside_nonneg _ v) hv)]
    exact mul_le_mul_of_nonneg_right (outside_le _ v) hv
  have hl (v : V) : Tendsto (fun n => a n v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop ‖v‖)] with n hn'
    simp [a, outside, not_lt.mpr hn']
  simpa only [integral_zero, tail, a] using
    (tendsto_integral_of_dominated_convergence (f := fun _ : V => (0:ℝ)) _
      hm (energy_integrable hn) hb (ae_of_all _ hl))

theorem tail_compare {g g₀ : Density} (hn : Normalized g) (hn₀ : Normalized g₀) (R : ℝ) :
    tail R g ≤ tail R g₀ + ∫ v, ‖v‖^2 * |g v - g₀ v| := by
  have hi : Integrable (fun v => ‖v‖^2 * |g v - g₀ v|) :=
    ((energy_integrable hn).sub (energy_integrable hn₀)).abs.congr
      (ae_of_all _ fun v => by
        simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)])
  unfold tail
  rw [← integral_add (tail_integrable hn₀ R) hi]
  apply integral_mono (tail_integrable hn R) ((tail_integrable hn₀ R).add hi)
  intro v
  have h := (mul_le_mul_of_nonneg_left (le_abs_self (g v - g₀ v)) (outside_nonneg R v)).trans
    (mul_le_mul_of_nonneg_right (outside_le R v) (abs_nonneg _))
  simp only [Pi.add_apply]
  linarith only [h]

/-- The initial hypothesis in the scalar recursion follows from convergence
of the initial densities in the energy-weighted L¹ seminorm. -/
theorem dyadic_initial {T : ℝ} (hT : 0 ≤ T) {F : ℕ → Flow} {g₀ : Density}
    (hn : ∀ i t, t ∈ Icc 0 T → Normalized (F i t)) (hn₀ : Normalized g₀)
    (hlim : Tendsto (fun i => ∫ v, ‖v‖^2 * |F i 0 v - g₀ v|) atTop (𝓝 0)) :
    Tendsto (fun n => dyadic T F n 0) atTop (𝓝 0) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact Eventually.of_forall fun n => hb.trans_le (supremum_bounds hn (2^n) ht).1
  have hb' : 0 < b/4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hb'))
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range N, tail (2^n) (F i 0) < b/4 :=
    (eventually_all_finset _).2 fun i _ => (tail_vanish (hn i 0 ht)).eventually (gt_mem_nhds hb')
  filter_upwards [hfin, (tail_vanish hn₀).eventually (gt_mem_nhds hb')] with n hsmall htail
  unfold dyadic
  rw [supremum_eq F _ ht]
  refine lt_of_le_of_lt (b := b/2) (ciSup_le fun i => ?_) (by linarith)
  rcases lt_or_ge i N with h|h
  · linarith only [hb,hsmall i (Finset.mem_range.mpr h)]
  · have hh : (∫ v, ‖v‖^2 * |F i 0 v - g₀ v|) < b/4 := hN i h
    linarith only [hh, htail, tail_compare (hn i 0 ht) hn₀ (2^n)]

end Fisher.LandauTail
