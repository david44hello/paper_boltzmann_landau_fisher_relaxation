-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerDomination

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

variable {μ : V → V → ℝ → Measure Sphere} {k γ T : ℝ} {b : Kernel} {f : Flow}

/-- The weak Boltzmann moment identity in the range γ ≥ -2, written after
polar disintegration. Here the cutoff radius in the far rate is zero. -/
structure WeakMoment (μ : V → V → ℝ → Measure Sphere) (k γ T : ℝ) (b : Kernel)
    (f : Flow) : Prop where
  angles : AngularData μ k b
  moment : ∀ t ∈ Ioo 0 T, FiniteMoment (topPower k γ) (f t)
  collisions : ∀ t ∈ Ioo 0 T, Integrable (pairRate (far μ k γ b) (f t))
  derivative : ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun r => weightMoment (2*k) (f r)) (farRate μ k γ b (f t)) t

/-- Hard potentials, including Maxwell molecules. The two positive constants
are independent of the solution, the angular kernel and the time interval. -/
theorem hard (hk : 1 < k) (hg : 0 ≤ γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {μ : V → V → ℝ → Measure Sphere},
      AngularKernel b → 0 < B₂ b → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      WeakMoment μ k γ T b f →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ B₂ b * (C - c * weightMoment (2*k) (f t)) := by
  refine ⟨farConstant k γ, drag k γ, farConstant_pos hk, drag_pos hk, ?_⟩
  intro b T f μ hb hB hf hw t ht
  refine ⟨_, hw.derivative t ht, (far_absorbed hk (by linarith : -4 < γ) hb hB hw.angles
    (hf t ht) (hw.moment t ht) (hw.collisions t ht)).trans ?_⟩
  have h := moment_mono (hf t ht) (show k ≤ topPower k γ by unfold topPower; linarith)
    (hw.moment t ht)
  rw [show 2 * topPower k γ = 2*k + γ by unfold topPower; ring] at h
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (drag_pos hk).le) _) hB.le

/-- Moderately soft potentials, including the endpoint γ = -2. -/
theorem moderate (hk : 1 < k) (hg : -2 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {μ : V → V → ℝ → Measure Sphere},
      AngularKernel b → 0 < B₂ b → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      WeakMoment μ k γ T b f →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ B₂ b * C := by
  refine ⟨farConstant k γ, farConstant_pos hk, ?_⟩
  intro b T f μ hb hB hf hw t ht
  refine ⟨_, hw.derivative t ht, (far_absorbed hk (by linarith : -4 < γ) hb hB hw.angles
    (hf t ht) (hw.moment t ht) (hw.collisions t ht)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg (drag_pos hk).le (moment_nonneg (hf t ht) _))) hB.le

def verySoftConstant (k γ : ℝ) :=
  farConstant k γ + absorbCoeff (nearCoeff k / 2) (drag k γ) (k-2) (topPower k γ)

lemma verySoftConstant_pos (hk : 2 ≤ k) : 0 < verySoftConstant k γ :=
  add_pos (farConstant_pos (by linarith))
    (absorbCoeff_pos (div_pos (nearCoeff_pos hk) (by norm_num)) (drag_pos (by linarith)))

theorem verySoft_rate {u : Density} (hk : 2 ≤ k) (hg : -4 < γ) (hs : γ < -2)
    (hb : AngularKernel b) (hB : 0 < B₂ b) (hμ : AngularData μ k b)
    (hf : ∀ v, 0 < u v) (hm : Measurable u) (hn : Normalized u) (ht : FiniteMoment k u)
    (hD : Integrable (entropyIntegrand γ b u) eventMeasure)
    (hfar : Integrable (pairRate (far μ k γ b) u)) :
    farRate μ k γ b u + nearRate k γ b u ≤
      dissipation γ b u * weightMoment (2*k) u + B₂ b * verySoftConstant k γ := by
  have hk' : 1 < k := by linarith
  have hp := finite_lower hn (show topPower k γ ≤ k by unfold topPower; linarith) ht
  have h₁ := far_absorbed hk' hg hb hB hμ hn hp hfar
  have h₂ := (near_moment hk hg hb hB (isotropic hb) (reversible k γ b) hf hm hn ht hD).2
  have h₃ := absorb_moment (div_pos (nearCoeff_pos hk) (by norm_num : (0:ℝ) < 2))
    (drag_pos (γ := γ) hk') (show k-2 < topPower k γ by unfold topPower; linarith) hn hp
  rw [show 2*k + γ = 2 * topPower k γ by unfold topPower; ring] at h₁
  unfold verySoftConstant
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ hB.le]

/-- Weak Boltzmann identity split at the invariant relative speed cutoff.
Only the near part uses the pre/post symmetrized form of the identity. -/
structure WeakVerySoft (μ : V → V → ℝ → Measure Sphere) (k γ T : ℝ) (b : Kernel)
    (f : Flow) : Prop where
  angles : AngularData μ k b
  moment : ∀ t ∈ Ioo 0 T, FiniteMoment k (f t)
  collisions : ∀ t ∈ Ioo 0 T, Integrable (pairRate (far μ k γ b) (f t))
  entropy : ∀ t ∈ Ioo 0 T, Integrable (entropyIntegrand γ b (f t)) eventMeasure
  derivative : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => weightMoment (2*k) (f r))
    (farRate μ k γ b (f t) + nearRate k γ b (f t)) t

/-- The very soft derivative estimate. The rate D may be taken to be the
Boltzmann dissipation itself or an upper bound supplied by the entropy law. -/
theorem verySoft (hk : 2 ≤ k) (hg : -4 < γ) (hs : γ < -2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {μ : V → V → ℝ → Measure Sphere} {D : ℝ → ℝ},
      AngularKernel b → 0 < B₂ b → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      (∀ t ∈ Ioo 0 T, ∀ v, 0 < f t v) → (∀ t ∈ Ioo 0 T, Measurable (f t)) →
      WeakVerySoft μ k γ T b f → (∀ t ∈ Ioo 0 T, dissipation γ b (f t) ≤ D t) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ D t * weightMoment (2*k) (f t) + B₂ b * C := by
  refine ⟨verySoftConstant k γ, verySoftConstant_pos hk, ?_⟩
  intro b T f μ D hb hB hn hf hm hw hD t ht
  refine ⟨_, hw.derivative t ht, (verySoft_rate hk hg hs hb hB hw.angles
    (hf t ht) (hm t ht) (hn t ht) (hw.moment t ht) (hw.entropy t ht)
    (hw.collisions t ht)).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hD t ht) (moment_nonneg (hn t ht) _)) _

lemma moment_integrals (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : PolarFamily μ k) (hc : Classical (.boltzmann b) γ T f) (hd : DecayOnStrips T f 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    (∀ p, FiniteMoment p (f t)) ∧ Integrable (pairRate (far μ k γ b) (f t)) := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hm := (hc.smooth t ht').continuous.measurable
  exact ⟨finite_of_decay hd ht' hm, far_integrable hk hb hB hμ
    (hc.positive t ht') hm (finite_of_decay hd ht' hm _)⟩

/-- Construct the weak moment data from the ordinary strip estimates and
the averaged derivative identity. -/
theorem WeakMoment.of_decay (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : PolarFamily μ k) (hc : Classical (.boltzmann b) γ T f)
    (hd : DecayOnStrips T f 0)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => weightMoment (2*k) (f r))
      (farRate μ k γ b (f t)) t) : WeakMoment μ k γ T b f := by
  have hi := moment_integrals hk hb hB hμ hc hd
  exact ⟨hμ.data hk hb, fun t ht => (hi t ht).1 _, fun t ht => (hi t ht).2, hw⟩

/-- Corresponding construction in the very soft range. The entropy input
is finiteness of the physical dissipation at the times under consideration. -/
theorem WeakVerySoft.of_decay (hk : 2 ≤ k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : PolarFamily μ k)
    (hc : Classical (.boltzmann b) γ T f) (hd : DecayOnStrips T f 0)
    (hD : ∀ t ∈ Ioo 0 T, Integrable (entropyIntegrand γ b (f t)) eventMeasure)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => weightMoment (2*k) (f r))
      (farRate μ k γ b (f t) + nearRate k γ b (f t)) t) : WeakVerySoft μ k γ T b f := by
  have hk' : 1 < k := by linarith
  have hi := moment_integrals hk' hb hB hμ hc hd
  exact ⟨hμ.data hk' hb, fun t ht => (hi t ht).1 _,
    fun t ht => (hi t ht).2, hD, hw⟩

lemma spatial_timeD (hd : SchwartzStrips T f) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Continuous (timeD T f t) := by
  have h := (hd 0).2.2.2.comp_continuous (f := fun v : V => (t,v))
    (by fun_prop) (fun v => ⟨ht, mem_univ v⟩)
  exact (continuousMultilinearCurryFin0 ℝ V ℝ).continuous.comp h

lemma timeD_derivative (hc : Classical (.boltzmann b) γ T f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (v : V) :
    HasDerivAt (fun r => f r v) (timeD T f t v) t := by
  obtain ⟨d,hd,_⟩ := hc.pde t ⟨ht.1,ht.2.le⟩ v
  have h := Ioc_mem_nhds ht.1 ht.2
  have h' := hd.hasDerivAt h
  rw [timeD, derivWithin_of_mem_nhds h, h'.deriv]
  exact h'

/-- Differentiation under the velocity integral from the classical
time derivative and Schwartz bounds on positive-time strips. -/
theorem moment_derivative (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (k : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => weightMoment (2*k) (f r))
      (weightMoment (2*k) (timeD T f t)) t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have ha : t/2 ∈ Ioc 0 T := ⟨by linarith [ht.1], by linarith [ht.1,ht.2]⟩
  obtain ⟨g,hg,hbound⟩ := strip_majorant (hd 0).2.1 ha k
  have hs := Ioo_mem_nhds (show t/2 < t by linarith [ht.1]) ht.2
  have hp : Continuous (fun v => s v ^ k) :=
    continuous_s.rpow_const (fun _ => Or.inl (s_pos _).ne')
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => s v ^ k * f r v) (F' := fun r v => s v ^ k * timeD T f r v)
    (μ := volume) (bound := g) hs
    ((eventually_mem_set.mpr hs).mono fun r hr => (hp.mul (hc.smooth r
      ⟨ha.1.trans hr.1,hr.2.le⟩).continuous).aestronglyMeasurable)
    (finite_of_decay (hd 0).1 ht' (hc.smooth t ht').continuous.measurable k)
    (hp.mul (spatial_timeD hd ht')).aestronglyMeasurable
    (ae_of_all _ (fun v r hr => hbound v r ⟨hr.1.le, hr.2.le⟩)) hg
    (ae_of_all _ (fun v r hr => (timeD_derivative hc
      (show r ∈ Ioo 0 T from ⟨ha.1.trans hr.1,hr.2⟩) v).const_mul _))
  simpa only [integral_s_pow] using h.2

/-- The spatial weak test identity for the Boltzmann operator. The
azimuthal integral is taken first. For γ below -2 the ball of small
relative velocities is written in its pre/post symmetrized form. -/
def TestIdentity (k γ T : ℝ) (b : Kernel) (f : Flow) : Prop :=
  ∀ t ∈ Ioo 0 T, weightMoment (2*k) (timeD T f t) =
    farRate circle k γ b (f t) + if -2 ≤ γ then 0 else nearRate k γ b (f t)

theorem WeakMoment.of_test (hk : 1 < k) (hg : -2 ≤ γ) (hb : AngularKernel b)
    (hB : 0 < B₂ b) (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hw : TestIdentity k γ T b f) : WeakMoment circle k γ T b f := by
  refine WeakMoment.of_decay hk hb hB (circle_polar k) hc (hd 0).1 ?_
  intro t ht
  have h := moment_derivative hc hd k ht
  rwa [hw t ht, ite_eq_left hg, add_zero] at h

theorem WeakVerySoft.of_test (hk : 2 ≤ k) (hg : γ < -2) (hb : AngularKernel b)
    (hB : 0 < B₂ b) (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hD : ∀ t ∈ Ioo 0 T, Integrable (entropyIntegrand γ b (f t)) eventMeasure)
    (hw : TestIdentity k γ T b f) : WeakVerySoft circle k γ T b f := by
  refine WeakVerySoft.of_decay hk hb hB (circle_polar k) hc (hd 0).1 hD ?_
  intro t ht
  have h := moment_derivative hc hd k ht
  rwa [hw t ht, ite_eq_right (not_le.mpr hg)] at h

/-- The weak test with bounded angular kernels, with the limit taken only
after testing. -/
def CutoffTest (k γ T : ℝ) (b : Kernel) (f : Flow) : Prop :=
  ∀ t ∈ Ioo 0 T, Tendsto (fun n : ℕ =>
    farRate circle k γ (boundedSymm b n) (f t) + nearRate k γ (boundedSymm b n) (f t))
      atTop (𝓝 (weightMoment (2*k) (timeD T f t)))

lemma near_zero {u : Density} (hg : -2 ≤ γ) :
    nearRate k γ b u = 0 := by
  have h : nearIntegrand k γ b u = 0 := by
    funext e
    simp only [nearIntegrand, nearSection, cutoff, ite_eq_left hg,
      ite_eq_right (not_lt.mpr (norm_nonneg _)), zero_mul, Pi.zero_apply]
  rw [nearRate, h]
  simp

theorem test_at_of_cutoffs (hk : 1 < k) (hg : -4 < γ)
    (hs : γ < -2 → 2 ≤ k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hc : Classical (.boltzmann b) γ T f) (hd : DecayOnStrips T f 0)
    (hw : CutoffTest k γ T b f) {t : ℝ} (ht : t ∈ Ioo 0 T) (hn : Normalized (f t))
    (hD : γ < -2 → Integrable (entropyIntegrand γ b (f t)) eventMeasure) :
    weightMoment (2*k) (timeD T f t) =
      farRate circle k γ b (f t) + if -2 ≤ γ then 0 else nearRate k γ b (f t) := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have hm := (hc.smooth t ht').continuous.measurable
  have hp := hc.positive t ht'
  have hi := finite_of_decay hd ht' hm
  refine tendsto_nhds_unique (hw t ht) ((far_limit hk hb hp hm (hi _)).add ?_)
  split
  next h => simp only [near_zero h]; exact tendsto_const_nhds
  next h =>
    have h' := lt_of_not_ge h
    have hj := (near_moment (hs h') hg hb hB (isotropic hb) (reversible k γ b)
      hp hm hn (hi k) (hD h')).1
    exact near_limit hb hm hj

theorem CutoffTest.of_weak_limit (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hb : AngularKernel b) (hc : Classical (.boltzmann b) γ T f) (hd : DecayOnStrips T f 0)
    (hw : ∀ t ∈ Ioo 0 T, Tendsto (fun j =>
      ∫ e, tested k γ (boundedSymm b j) (f t) e ∂eventMeasure)
      atTop (𝓝 (weightMoment (2*k) (timeD T f t)))) : CutoffTest k γ T b f := by
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have hp := hc.positive t ht'
  have hf := (hc.smooth t ht').continuous.measurable
  have hi := collision_weight_integrable hk hg hg' hd ht' hf hp
  exact (hw t ht).congr' (Eventually.of_forall fun j =>
    weak_cutoff_rate hb (tested_integrable hk hb hp hf hi j)
      (farTest_integrable hk hb hp hf hi j))

theorem CutoffTest.of_classical (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f) :
    CutoffTest k γ T b f := by
  have hm := dominated_rates hk hg hg' hb hB hc hd
  exact CutoffTest.of_weak_limit hk hg hg' hb hc (hd 0).1
    (fun _ ht => weighted_velocity_limit hk hg hg' hb hc (hd 0).1 hm ht)

/-- The weak test follows from the cutoff definition of the equation.
The entropy integrability hypothesis is used only below γ = -2. -/
theorem TestIdentity.of_classical (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hs : γ < -2 → 2 ≤ k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ t ∈ Ioo 0 T, Normalized (f t))
    (hD : γ < -2 → ∀ t ∈ Ioo 0 T, Integrable (entropyIntegrand γ b (f t)) eventMeasure) :
    TestIdentity k γ T b f := by
  have hw := CutoffTest.of_classical hk hg hg' hb hB hc hd
  exact fun t ht => test_at_of_cutoffs hk (by linarith) hs hb hB hc (hd 0).1 hw ht
    (hn t ht) (fun h => hD h t ht)

lemma classical_moment (hk : 1 < k) (hg : -2 ≤ γ)
    (ha : (Collision.boltzmann b).allowed γ)
    (hc : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ t ∈ Ioo 0 T, Normalized (f t)) : WeakMoment circle k γ T b f := by
  obtain ⟨h₁,h₂,hb,hB⟩ := ha
  have hw := TestIdentity.of_classical hk h₁ h₂ (by intro h; linarith) hb hB hc hd hn
    (by intro h; linarith)
  exact WeakMoment.of_test hk hg hb hB hc hd hw

/-- Hard potentials and Maxwell molecules. The moment has a strictly
negative linear drift above a threshold depending only on k and γ. -/
theorem hard_classical (hk : 1 < k) (hg : 0 ≤ γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow}, (Collision.boltzmann b).allowed γ →
      Classical (.boltzmann b) γ T f → SchwartzStrips T f →
      (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ B₂ b * (C - c * weightMoment (2*k) (f t)) := by
  obtain ⟨C,c,hC,hc,h⟩ := hard hk hg
  refine ⟨C,c,hC,hc,?_⟩
  intro b T f ha hf hd hn
  exact h ha.2.2.1 ha.2.2.2 hn (classical_moment hk (by linarith) ha hf hd hn)

/-- The linear-in-time moment estimate for moderately soft potentials
at the level of the derivative. -/
theorem moderate_classical (hk : 1 < k) (hg : -2 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow}, (Collision.boltzmann b).allowed γ →
      Classical (.boltzmann b) γ T f → SchwartzStrips T f →
      (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ B₂ b * C := by
  obtain ⟨C,hC,h⟩ := moderate hk hg
  refine ⟨C,hC,?_⟩
  intro b T f ha hf hd hn
  exact h ha.2.2.1 ha.2.2.2 hn (classical_moment hk hg ha hf hd hn)

/-- Very soft potentials. The entropy production is assumed finite at
each interior time. The coefficient of the entropy production is exactly
the propagated moment, with no additional constant. -/
theorem verySoft_classical (hk : 2 ≤ k) (hg : -3 < γ) (hs : γ < -2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {D : ℝ → ℝ}, (Collision.boltzmann b).allowed γ →
      Classical (.boltzmann b) γ T f → SchwartzStrips T f →
      (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      (∀ t ∈ Ioo 0 T, Integrable (entropyIntegrand γ b (f t)) eventMeasure) →
      (∀ t ∈ Ioo 0 T, dissipation γ b (f t) ≤ D t) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ D t * weightMoment (2*k) (f t) + B₂ b * C := by
  obtain ⟨C,hC,h⟩ := verySoft hk (by linarith : -4 < γ) hs
  refine ⟨C,hC,?_⟩
  intro b T f D ha hc hd hn hi hD
  obtain ⟨_,h₂,hb,hB⟩ := ha
  have hw := TestIdentity.of_classical (by linarith : 1 < k) hg h₂
    (fun _ => hk) hb hB hc hd hn (fun _ => hi)
  exact h hb hB hn (fun t ht => hc.positive t ⟨ht.1,ht.2.le⟩)
    (fun t ht => (hc.smooth t ⟨ht.1,ht.2.le⟩).continuous.measurable)
    (WeakVerySoft.of_test hk hs hb hB hc hd hi hw) hD

/-- Very soft estimate at an arbitrary interior time. Only the density
at the time of differentiation needs finite entropy production. -/
theorem verySoft_classical_at (hk : 2 ≤ k) (hg : -3 < γ) (hs : γ < -2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {D : ℝ → ℝ}, (Collision.boltzmann b).allowed γ →
      Classical (.boltzmann b) γ T f → SchwartzStrips T f →
      ∀ t ∈ Ioo 0 T, Normalized (f t) →
      Integrable (entropyIntegrand γ b (f t)) eventMeasure →
      dissipation γ b (f t) ≤ D t →
      ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ D t * weightMoment (2*k) (f t) + B₂ b * C := by
  refine ⟨verySoftConstant k γ, verySoftConstant_pos hk, ?_⟩
  intro b T f D ha hc hd t ht hn hi hD
  obtain ⟨_,h₂,hb,hB⟩ := ha
  have hk' : 1 < k := by linarith
  have hw := CutoffTest.of_classical hk' hg h₂ hb hB hc hd
  have he := test_at_of_cutoffs hk' (by linarith) (fun _ => hk) hb hB hc (hd 0).1 hw ht hn
    (fun _ => hi)
  rw [ite_eq_right (not_le.mpr hs)] at he
  have h := moment_derivative hc hd k ht
  rw [he] at h
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  obtain ⟨hm,hf⟩ := moment_integrals hk' hb hB (circle_polar k) hc (hd 0).1 t ht
  refine ⟨_, h, (verySoft_rate hk (by linarith) hs hb hB ((circle_polar k).data hk' hb)
    (hc.positive t ht') (hc.smooth t ht').continuous.measurable hn (hm k) hi hf).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right hD (moment_nonneg hn _)) _

/-- Uniform coercivity and growth constants on the full moderately soft
interval, including its Maxwell endpoint. -/
def uniformDrag (k : ℝ) := α k / 256

def uniformGrowth (k : ℝ) :=
  comparableCoeff k * (2 * expansion k) + 8 * (α k / 64) * (8 / ratio k)

def uniformConstant (k : ℝ) :=
  2 * uniformGrowth k * (1 + (2 * uniformGrowth k / uniformDrag k)) ^ k

lemma uniformDrag_pos (hk : 1 < k) : 0 < uniformDrag k := div_pos (α_pos hk) (by norm_num)

lemma uniformGrowth_pos (hk : 1 < k) : 0 < uniformGrowth k := by
  have := comparableCoeff_pos hk
  have := expansion_pos hk
  have := α_pos hk
  have := ratio_pos hk
  unfold uniformGrowth
  positivity

lemma uniformConstant_pos (hk : 1 < k) : 0 < uniformConstant k := by
  have := uniformGrowth_pos hk
  have := uniformDrag_pos hk
  unfold uniformConstant
  positivity

lemma drag_interval (hk : 1 < k) (hg : -2 ≤ γ) (hs : γ ≤ 0) :
    uniformDrag k ≤ drag k γ ∧ drag k γ ≤ α k / 64 := by
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num) (show γ/2 ≤ 0 by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
    (show -1 ≤ γ/2 by linarith)
  rw [Real.rpow_neg_one] at h₂
  have h₃ := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ 4 by norm_num)
    (show γ/2 ≤ 0 by linarith)
  have ha := α_pos hk
  rw [drag, uniformDrag, min_eq_right (h₃.trans h₁)]
  constructor <;> nlinarith

lemma moderate_gap (k : ℝ) (hg : -2 ≤ γ) :
    topPower k γ - lowerPower k γ = 1 := by
  rw [topPower, lowerPower, max_eq_right (show 0 ≤ 1+γ/2 by linarith)]
  ring

lemma growth_uniform (hk : 1 < k) (hg : -2 ≤ γ) (hs : γ ≤ 0) :
    farCoeff k γ ≤ uniformGrowth k := by
  have he : 1 ≤ expansion k := le_add_of_nonneg_right (inv_nonneg.mpr (ratio_pos hk).le)
  have h : radialCoeff k γ ≤ 2 * expansion k := by
    rw [radialCoeff, ite_eq_left hg]
    exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  have hd := (drag_interval hk hg hs).2
  have := ratio_pos hk
  rw [farCoeff, growth, moderate_gap k hg, Real.rpow_one, uniformGrowth]
  exact add_le_add (mul_le_mul_of_nonneg_left h (comparableCoeff_pos hk).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))

lemma constant_uniform (hk : 1 < k) (hg : -2 ≤ γ) (hs : γ ≤ 0) :
    farConstant k γ ≤ uniformConstant k := by
  have hp : max (lowerPower k γ) 0 ≤ k := by
    rw [lowerPower, max_eq_right (show 0 ≤ 1+γ/2 by linarith)]
    exact max_le (by linarith) (by linarith)
  have hd := (drag_interval hk hg hs).1
  have hC := growth_uniform hk hg hs
  have h₁ := farCoeff_pos (γ := γ) hk
  have h₂ := uniformDrag_pos hk
  have h₃ := uniformGrowth_pos hk
  have h₄ := drag_pos (γ := γ) hk
  rw [farConstant, absorbCoeff, moderate_gap k hg, inv_one, Real.rpow_one, uniformConstant]
  have hq : 2 * farCoeff k γ / drag k γ ≤ 2 * uniformGrowth k / uniformDrag k := by gcongr
  refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
  exact (Real.rpow_le_rpow (by positivity) (add_le_add_right hq 1) (le_max_right _ _)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) hp)

/-- A coercive moment inequality uniform up to the Maxwell endpoint.
The constants depend on the real order q alone. -/
theorem moderate_uniform {q : ℝ} (hq : 2 < q) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {γ : ℝ} {b : Kernel} {T : ℝ} {f : Flow}, -2 ≤ γ → γ ≤ 0 →
      (Collision.boltzmann b).allowed γ → Classical (.boltzmann b) γ T f →
      SchwartzStrips T f → (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt (fun r => weightMoment q (f r)) d t ∧
        d ≤ B₂ b * C - c * B₂ b * weightMoment (q+γ) (f t) := by
  have hk : 1 < q/2 := by linarith
  refine ⟨uniformConstant (q/2), uniformDrag (q/2), uniformConstant_pos hk,
    uniformDrag_pos hk, ?_⟩
  intro γ b T f hg hs ha hc hd hn t ht
  have hw := classical_moment hk hg ha hc hd hn
  have h := hw.derivative t ht
  have he := far_absorbed hk (by linarith : -4 < γ) ha.2.2.1 ha.2.2.2 hw.angles
    (hn t ht) (hw.moment t ht) (hw.collisions t ht)
  rw [show 2*(q/2) = q by ring] at h he
  refine ⟨_, h, he.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (drag_interval hk hg hs).1
    (moment_nonneg (hn t ht) (q+γ))
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub (constant_uniform hk hg hs) h₁)
    ha.2.2.2.le
  linarith only [h₂]


/-- The entropy inequality can supply finiteness only almost everywhere.
This formulation uses the same constant at all such times. -/
theorem verySoft_classical_ae (hk : 2 ≤ k) (hg : -3 < γ) (hs : γ < -2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {b : Kernel} {T : ℝ} {f : Flow} {D : ℝ → ℝ}, (Collision.boltzmann b).allowed γ →
      Classical (.boltzmann b) γ T f → SchwartzStrips T f →
      (∀ t ∈ Ioo 0 T, Normalized (f t)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (entropyIntegrand γ b (f t)) eventMeasure) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), dissipation γ b (f t) ≤ D t) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ d, HasDerivAt (fun r => weightMoment (2*k) (f r)) d t ∧
        d ≤ D t * weightMoment (2*k) (f t) + B₂ b * C := by
  obtain ⟨C,hC,h⟩ := verySoft_classical_at hk hg hs
  refine ⟨C,hC,?_⟩
  intro b T f D ha hc hd hn hi hD
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hi, hD] with t ht hit hDt
  exact h ha hc hd t ht (hn t ht) hit hDt

end Fisher.Povzner
