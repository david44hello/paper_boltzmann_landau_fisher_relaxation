-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailCutoff
public import Fisher.LandauTailWeak
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

variable {T γ : ℝ} {f : Flow} {P : Density}

theorem energy_test_integrable {g : Density} (hn : Normalized g) (hm : Measurable P)
    (hP : ∀ v, P v ∈ Icc 0 (‖v‖^2)) :
    Integrable (fun v => P v * g v) := by
  refine (energy_integrable hn).mono'
    (hm.aestronglyMeasurable.mul (mass_integrable hn).aestronglyMeasurable) ?_
  filter_upwards [hn.nonneg] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (hP v).1 hv)]
  exact mul_le_mul_of_nonneg_right (hP v).2 hv

theorem cutoff_range {R : ℝ} (hR : 0 < R) (v : V) : cutoffTest R v ∈ Icc 0 (‖v‖^2) :=
  ⟨(outside_nonneg _ v).trans (cutoff_sandwich hR v).1,
    (cutoff_sandwich hR v).2.trans (outside_le R v)⟩

theorem tested_sandwich {R : ℝ} (hR : 0 < R) {g : Density} (hn : Normalized g) :
    tail (2*R) g ≤ tested (cutoffTest R) g ∧ tested (cutoffTest R) g ≤ tail R g := by
  have hi := energy_test_integrable hn (cutoff_smooth R).continuous.measurable (cutoff_range hR)
  exact ⟨integral_mono_ae (tail_integrable hn _) hi (hn.nonneg.mono fun v hv =>
      mul_le_mul_of_nonneg_right (cutoff_sandwich hR v).1 hv),
    integral_mono_ae hi (tail_integrable hn R) (hn.nonneg.mono fun v hv =>
      mul_le_mul_of_nonneg_right (cutoff_sandwich hR v).2 hv)⟩

theorem time_value (hc : Classical .landau γ T f) {a : ℝ} (ha : 0 < a) (v : V) :
    ContinuousOn (fun t => f t v) (Icc a T) :=
  hc.continuous.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    (fun _ ht => ⟨⟨ha.trans_le ht.1, ht.2⟩,mem_univ _⟩)

/-- Truncating the energy on a bounded velocity set gives continuity
at positive times, even if the test jumps on a sphere. -/
theorem energy_test_strip (hc : Classical .landau γ T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (hm : Measurable P)
    (hP : ∀ v, P v ∈ Icc 0 (‖v‖^2)) (A : ℝ) (ha : ∀ v, A < ‖v‖ → P v = ‖v‖^2)
    {a : ℝ} (ha₀ : 0 < a) :
    ContinuousOn (fun t => tested P (f t)) (Icc a T) := by
  let S := Metric.closedBall (0:V) A
  have hcS : IsCompact S := isCompact_closedBall _ _
  have hd : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ S) :=
    hc.continuous.mono (prod_mono
      (show Icc a T ⊆ Ioc 0 T from fun _ ht => ⟨ha₀.trans_le ht.1,ht.2⟩) (subset_univ S))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hcS).bddAbove_image hd.norm
  let F := fun (t : ℝ) (v : V) => ‖v‖^2 * f t v - P v * f t v
  have hi (t : ℝ) (ht : t ∈ Icc a T) : Integrable (F t) :=
    (energy_integrable (hn t ⟨ha₀.le.trans ht.1,ht.2⟩)).sub
      (energy_test_integrable (hn t ⟨ha₀.le.trans ht.1,ht.2⟩) hm hP)
  have hb : Integrable (S.indicator (fun _ => A^2*C)) (volume : Measure V) := by
    rw [integrable_indicator_iff hcS.measurableSet]
    exact integrableOn_const hcS.measure_lt_top.ne
  have hcont : ContinuousOn (fun t => ∫ v, F t v) (Icc a T) := by
    refine continuousOn_of_dominated (fun t ht => (hi t ht).aestronglyMeasurable)
      (fun t ht => ae_of_all _ ?_) hb (ae_of_all _ ?_)
    · intro v
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv]
        have hbnd : ‖f t v‖ ≤ C := hC (mem_image_of_mem _ (show (t,v) ∈ Icc a T ×ˢ S
          from ⟨ht,hv⟩))
        have hv' : ‖v‖ ≤ A := by simpa [S, Metric.mem_closedBall] using hv
        have h₁ := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hv')).mpr hv'
        unfold F
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hP v).2)]
        exact mul_le_mul (by linarith [(hP v).1]) hbnd (norm_nonneg _) (sq_nonneg _)
      · have hv' : A < ‖v‖ := by simpa [S, Metric.mem_closedBall] using hv
        simp [F, indicator_of_notMem hv, ha v hv']
    · intro v
      exact (continuousOn_const.mul (time_value hc ha₀ v)).sub
        (continuousOn_const.mul (time_value hc ha₀ v))
  refine (continuousOn_const (c := (3:ℝ)) |>.sub hcont).congr ?_
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ha₀.le.trans ht.1,ht.2⟩
  dsimp only [F, tested, Pi.sub_apply]
  rw [integral_sub (energy_integrable (hn t ht')) (energy_test_integrable (hn t ht') hm hP),
    (hn t ht').energy]
  ring

theorem energy_test_continuous (hc : Classical .landau γ T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (hm : Measurable P)
    (hP : ∀ v, P v ∈ Icc 0 (‖v‖^2)) (A : ℝ) (ha : ∀ v, A < ‖v‖ → P v = ‖v‖^2) :
    ContinuousOn (fun t => tested P (f t)) (Ioc 0 T) := by
  intro t ht
  obtain ⟨a,ha₀,hat⟩ := exists_between ht.1
  refine (energy_test_strip hc hn hm hP A ha ha₀ t ⟨hat.le,ht.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat)]
    with r hr hr'
  exact ⟨hr'.le,hr.2⟩

theorem continuous_tail (hc : Classical .landau γ T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (R : ℝ) : ContinuousOn (fun t => tail R (f t)) (Ioc 0 T) :=
  energy_test_continuous hc hn (outside_measurable R)
    (fun v => ⟨outside_nonneg R v, outside_le R v⟩) R
    (fun _ h => ite_eq_left h)

theorem continuous_cutoff_pos (hc : Classical .landau γ T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    {R : ℝ} (hR : 0 < R) : ContinuousOn (fun t => tested (cutoffTest R) (f t)) (Ioc 0 T) :=
  energy_test_continuous hc hn (cutoff_smooth R).continuous.measurable
    (cutoff_range hR) (2*R) (fun _ h => cutoff_full hR h)

/-- Initial trace against smooth compact tests dominated by the energy.
The value at zero is not prescribed by the equation on positive times. -/
def EnergyTrace (T : ℝ) (f : Flow) : Prop :=
  ∀ φ : Density, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ v, φ v ∈ Icc 0 (‖v‖^2)) →
    ContinuousWithinAt (fun t => tested φ (f t)) (Icc 0 T) 0

theorem trace_of_energy_L1 (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (hT : 0 ≤ T)
    (h₀ : Tendsto (fun t => ∫ v, ‖v‖^2 * |f t v - f 0 v|) (𝓝[Icc 0 T] 0) (𝓝 0)) :
    EnergyTrace T f := by
  intro φ hs _ hφ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₁ := hn t ht
  have h₂ := hn 0 ⟨le_rfl,hT⟩
  unfold tested
  rw [← integral_sub (energy_test_integrable h₁ hs.continuous.measurable hφ)
    (energy_test_integrable h₂ hs.continuous.measurable hφ)]
  have hi : Integrable (fun v => ‖v‖^2 * |f t v - f 0 v|) := by
    have h := ((energy_integrable h₁).sub (energy_integrable h₂)).abs
    exact h.congr (ae_of_all _ fun v => by
      simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)])
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((energy_test_integrable h₁ hs.continuous.measurable hφ).sub
      (energy_test_integrable h₂ hs.continuous.measurable hφ)).norm hi ?_)
  intro v
  simp only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hφ v).1]
  exact mul_le_mul_of_nonneg_right (hφ v).2 (abs_nonneg _)

theorem continuous_cutoff (hc : Classical .landau γ T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (h₀ : EnergyTrace T f)
    {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun t => tested (cutoffTest R) (f t)) (Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | he
  · subst t
    let φ := fun v : V => ‖v‖^2 - cutoffTest R v
    have hs : ContDiff ℝ ∞ φ := (contDiff_id.norm_sq ℝ).sub (cutoff_smooth R)
    have hφ : HasCompactSupport φ := by
      refine HasCompactSupport.intro' (isCompact_closedBall (0:V) (2*R))
        Metric.isClosed_closedBall ?_
      intro v hv
      have hv' : 2*R < ‖v‖ := by simpa [Metric.mem_closedBall] using hv
      exact sub_eq_zero.mpr (cutoff_full hR hv').symm
    have hb (v : V) : φ v ∈ Icc 0 (‖v‖^2) :=
      ⟨sub_nonneg.mpr (cutoff_range hR v).2, sub_le_self _ (cutoff_range hR v).1⟩
    have eq (r : ℝ) (hr : r ∈ Icc 0 T) : tested (cutoffTest R) (f r) = 3 - tested φ (f r) := by
      unfold tested φ
      simp only [sub_mul]
      rw [integral_sub (energy_integrable (hn r hr))
        (energy_test_integrable (hn r hr) (cutoff_smooth R).continuous.measurable (cutoff_range hR)),
        (hn r hr).energy]
      ring
    exact (continuousWithinAt_const.sub (h₀ φ hs hφ hb)).congr eq (eq 0 ht)
  · refine (continuous_cutoff_pos hc hn hR t ⟨he,ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)]
      with r hr hr'
    exact ⟨hr',hr.2⟩

end Fisher.LandauTail
