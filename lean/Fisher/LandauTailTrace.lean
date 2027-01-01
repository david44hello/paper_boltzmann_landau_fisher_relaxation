-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailContinuity
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

variable {ψ : Density} {T γ B : ℝ} {f : Flow}

/-- The trace extends from compact energy tests to smooth functions
dominated by the energy, by approximation from below. -/
theorem trace_lower {P : Density} (hP : ContDiff ℝ ∞ P) (hp : ∀ v, P v ∈ Icc 0 (‖v‖^2))
    (h₀ : EnergyTrace T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (hT : 0 ≤ T)
    {b : ℝ} (hb : b < tested P (f 0)) :
    ∀ᶠ t in 𝓝[Icc 0 T] 0, b < tested P (f t) := by
  let Q := fun n : ℕ => fun v => cutoff n v * P v
  have hs (n : ℕ) : ContDiff ℝ ∞ (Q n) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.norm_sq ℝ))).mul hP
  have hq (n : ℕ) (v : V) : Q n v ∈ Icc 0 (P v) :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hp v).1,
      mul_le_of_le_one_left (hp v).1 (Real.smoothTransition.le_one _)⟩
  have hr (n : ℕ) (v : V) : Q n v ∈ Icc 0 (‖v‖^2) :=
    ⟨(hq n v).1, (hq n v).2.trans (hp v).2⟩
  have hc (n : ℕ) : HasCompactSupport (Q n) := by
    refine HasCompactSupport.intro' (isCompact_closedBall (0:V) (Real.sqrt n))
      Metric.isClosed_closedBall ?_
    intro v hv
    have h : Real.sqrt n < ‖v‖ := by simpa [Metric.mem_closedBall] using hv
    have h' := (Real.sqrt_le_iff.mp h.le).2
    simp [Q, cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h')]
  have hz := hn 0 ⟨le_rfl,hT⟩
  have hlim : Tendsto (fun n => tested (Q n) (f 0)) atTop (𝓝 (tested P (f 0))) := by
    unfold tested
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (energy_test_integrable hz (hs n).continuous.measurable (hr n)).aestronglyMeasurable)
      (energy_integrable hz) ?_ ?_
    · intro n
      filter_upwards [hz.nonneg] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (hr n v).1 hv)]
      exact mul_le_mul_of_nonneg_right (hr n v).2 hv
    · refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (‖v‖^2+1))] with n h
      have h' : 1 ≤ (n:ℝ) - ‖v‖^2 := by linarith
      simp [Q, cutoff, Real.smoothTransition.one_of_one_le h']
  obtain ⟨n,hn'⟩ := (hlim.eventually (lt_mem_nhds hb)).exists
  filter_upwards [self_mem_nhdsWithin,(h₀ (Q n) (hs n) (hc n) (hr n)).eventually
    (lt_mem_nhds hn')] with t ht hbt
  refine hbt.trans_le ?_
  exact integral_mono_ae (energy_test_integrable (hn t ht) (hs n).continuous.measurable (hr n))
    (energy_test_integrable (hn t ht) hP.continuous.measurable hp)
    ((hn t ht).nonneg.mono fun v hv => mul_le_mul_of_nonneg_right (hq n v).2 hv)

theorem trace_energy {P : Density} (hP : ContDiff ℝ ∞ P) (hp : ∀ v, P v ∈ Icc 0 (‖v‖^2))
    (h₀ : EnergyTrace T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (hT : 0 ≤ T) :
    ContinuousWithinAt (fun t => tested P (f t)) (Icc 0 T) 0 := by
  refine tendsto_order.mpr ⟨fun _ hb => trace_lower hP hp h₀ hn hT hb, ?_⟩
  intro b hb
  let Q : Density := fun v => ‖v‖^2 - P v
  have hs : ContDiff ℝ ∞ Q := (contDiff_id.norm_sq ℝ).sub hP
  have hq (v : V) : Q v ∈ Icc 0 (‖v‖^2) :=
    ⟨sub_nonneg.mpr (hp v).2, sub_le_self _ (hp v).1⟩
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : tested Q (f t) = 3 - tested P (f t) := by
    simp only [tested, Q, sub_mul]
    rw [integral_sub (energy_integrable (hn t ht))
      (energy_test_integrable (hn t ht) hP.continuous.measurable hp), (hn t ht).energy]
  have hb' : 3 - b < tested Q (f 0) := by rw [he 0 ⟨le_rfl,hT⟩]; linarith
  filter_upwards [self_mem_nhdsWithin, trace_lower hs hq h₀ hn hT hb'] with t ht hh
  rw [he t ht] at hh
  linarith

def remainder (ψ : Density) (v : V) := ψ v - ψ 0 - ⟪gradient ψ 0, v⟫

theorem remainder_le (h : Test ψ B) (v : V) : |remainder ψ v| ≤ B * ‖v‖^2 := by
  have hb (w : V) (hw : w ∈ Metric.closedBall (0:V) ‖v‖) :
      ‖fderiv ℝ ψ w - fderiv ℝ ψ 0‖ ≤ B * ‖v‖ := by
    have hx := h.grad_sub w 0
    rw [sub_zero] at hx
    have he := (InnerProductSpace.toDual ℝ V).symm.norm_map (fderiv ℝ ψ w - fderiv ℝ ψ 0)
    rw [map_sub] at he
    rw [← he]
    exact hx.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall] using hw) h.nonneg)
  have hi := (convex_closedBall (0:V) ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => h.diff x) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (show v ∈ Metric.closedBall (0:V) ‖v‖ by simp [Metric.mem_closedBall])
  rw [sub_zero, ← inner_gradient_left, Real.norm_eq_abs, mul_assoc, ← sq] at hi
  exact hi

theorem continuous_energy_test {P : Density} (hP : ContDiff ℝ ∞ P)
    (hp : ∀ v, P v ∈ Icc 0 (‖v‖^2)) (hc : Classical .landau γ T f)
    (hs : SchwartzStrips T f) (h₀ : EnergyTrace T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) :
    ContinuousOn (fun t => tested P (f t)) (Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he|he
  · subst t
    exact trace_energy hP hp h₀ hn ht.2
  obtain ⟨a,ha,hat⟩ := exists_between he
  obtain ⟨G,hG,hb⟩ := strip_bound (hs 0).1 ha (hat.le.trans ht.2) le_rfl 1
  have hcont : ContinuousOn (fun r => tested P (f r)) (Icc a T) := by
    refine continuousOn_of_dominated (F := fun r v => P v * f r v)
      (fun r hr => (energy_test_integrable (hn r ⟨ha.le.trans hr.1,hr.2⟩)
        hP.continuous.measurable hp).aestronglyMeasurable)
      (fun r hr => ae_of_all _ ?_) hG (ae_of_all _ fun v =>
        continuousOn_const.mul (time_value hc ha v))
    intro v
    have hv := hb v r hr
    have hx := s_pos v
    rw [W, Real.rpow_one, norm_mul, Real.norm_of_nonneg hx.le] at hv
    rw [norm_mul, Real.norm_of_nonneg (hp v).1]
    exact (mul_le_mul_of_nonneg_right ((hp v).2.trans
      (by unfold s; linarith : ‖v‖^2 ≤ s v)) (norm_nonneg _)).trans hv
  refine (hcont t ⟨hat.le,ht.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat)]
    with r hr hr'
  exact ⟨hr'.le,hr.2⟩

theorem centered_integral {g P : Density} (hn : Normalized g)
    (hm : Measurable P) (hp : ∀ v, P v ∈ Icc 0 (‖v‖^2)) (K : ℝ)
    (he : ∀ v, ψ v = 2*K*P v - K*‖v‖^2 + ψ 0 + ⟪gradient ψ 0,v⟫) :
    tested ψ g = 2*K * tested P g - K*3 + ψ 0 := by
  have h₁ := (energy_test_integrable hn hm hp).const_mul (2*K)
  have h₂ := (energy_integrable hn).const_mul K
  have h₃ := (mass_integrable hn).const_mul (ψ 0)
  have h₄ : Integrable (fun v => ⟪gradient ψ 0, g v • v⟫) := hn.meanInt.const_inner _
  have hid : (fun v => ψ v * g v) = fun v =>
      2*K*(P v*g v) - K*(‖v‖^2*g v) + ψ 0 * g v + ⟪gradient ψ 0,g v • v⟫ := by
    funext v
    rw [he v, real_inner_smul_right]
    ring
  unfold tested
  rw [hid]
  have ha : Integrable (fun v => 2*K*(P v*g v) - K*(‖v‖^2*g v)) := h₁.sub h₂
  have hb : Integrable (fun v => 2*K*(P v*g v) - K*(‖v‖^2*g v) + ψ 0*g v) := ha.add h₃
  rw [integral_add hb h₄, integral_add ha h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, hn.mass, hn.energy, integral_inner hn.meanInt,
    hn.mean, inner_zero_right]
  ring

/-- Centering the test at zero removes its affine part, whose integral is
fixed by normalization. Thus the same energy trace suffices for time tests. -/
theorem continuous_tested (h : Test ψ B) (hψ : ContDiff ℝ ∞ ψ)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (h₀ : EnergyTrace T f) (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) :
    ContinuousOn (fun t => tested ψ (f t)) (Icc 0 T) := by
  let K := B+1
  have hk : 0 < K := add_pos_of_nonneg_of_pos h.nonneg one_pos
  let P := fun v => (remainder ψ v + K * ‖v‖^2) / (2*K)
  have hr : ContDiff ℝ ∞ (remainder ψ) :=
    (hψ.sub contDiff_const).sub (contDiff_const.inner ℝ contDiff_id)
  have hm : ContDiff ℝ ∞ P :=
    (hr.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))).div_const _
  have hp (v : V) : P v ∈ Icc 0 (‖v‖^2) := by
    have hh := abs_le.mp (remainder_le h v)
    unfold P
    constructor
    · apply div_nonneg _ (by positivity)
      unfold K
      linarith [sq_nonneg ‖v‖]
    · rw [div_le_iff₀ (by positivity)]
      unfold K
      linarith [sq_nonneg ‖v‖]
  have he (v : V) : ψ v = 2*K*P v - K*‖v‖^2 + ψ 0 + ⟪gradient ψ 0,v⟫ := by
    unfold P remainder
    rw [mul_div_cancel₀ _ (by positivity : 2*K ≠ 0)]
    ring
  have hu := continuous_energy_test hm hp hc hs h₀ hn
  refine (((continuousOn_const (c := 2*K)).mul hu).sub (continuousOn_const (c := K*3))
    |>.add (continuousOn_const (c := ψ 0))).congr ?_
  exact fun t ht => centered_integral (hn t ht) hm.continuous.measurable hp K he

end Fisher.LandauTail
