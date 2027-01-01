-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

variable {k γ T : ℝ} {f : Flow} {b : Kernel}

def shortKernel (γ : ℝ) : Density :=
  (Metric.ball (0:V) 1).indicator (fun z => ‖z‖ ^ γ)

lemma short_integrable (hg : -3 < γ) : Integrable (shortKernel γ) := by
  unfold shortKernel
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -γ)
    (by norm_num [V]) (by norm_num [V]; linarith) ?_
    (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg, one_mul]

lemma bounded_weight {t : ℝ} (hd : DecayOnStrips T f 0)
    (ht : t ∈ Ioc 0 T) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, s v ^ k * f t v ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_ge k
  obtain ⟨C,hC⟩ := hd t t ht.1 le_rfl ht.2 (2*n)
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  have h := hC t ⟨le_rfl,le_rfl⟩ v
  rw [norm_iteratedFDeriv_zero, pow_mul, bracket, Real.sq_sqrt (by positivity)] at h
  have h' := Real.rpow_le_rpow_of_exponent_le (one_le_s v) hn
  rw [Real.rpow_natCast] at h'
  exact (mul_le_mul_of_nonneg_left (le_abs_self (f t v))
    (Real.rpow_pos_of_pos (s_pos v) k).le).trans
    ((mul_le_mul_of_nonneg_right h' (abs_nonneg _)).trans (h.trans (le_max_left _ _)))

def collisionWeight (k γ : ℝ) (u : Density) (p : V × V) :=
  ‖p.1-p.2‖ ^ γ * (s p.1+s p.2)^k * pairDensity u p

lemma weight_nonneg {u : Density} (hu : ∀ v, 0 < u v) (p : V × V) :
    0 ≤ collisionWeight k γ u p := by
  have := s_pos p.1
  have := s_pos p.2
  unfold collisionWeight pairDensity
  exact mul_nonneg (by positivity) (mul_pos (hu _) (hu _)).le

lemma collision_weight_bound {u : Density} {C : ℝ} (hk : 1 < k) (hg : γ ≤ 1)
    (hu : ∀ v, 0 < u v) (hC : 0 ≤ C) (h : ∀ v, s v ^ k * u v ≤ C) (v w : V) :
    collisionWeight k γ u (v,w) ≤
      (2:ℝ)^k * C * (s v ^ k * u v * shortKernel γ (w-v)) +
      (2:ℝ)^k * 4 * (s v ^ (k+1) * u v * (s w ^ (k+1) * u w)) := by
  have hv := s_pos v
  have hw := s_pos w
  have hv' := hu v
  have hw' := hu w
  have hs : s v + s w ≤ 2 * (s v * s w) := by nlinarith [one_le_s v, one_le_s w]
  have he := Real.rpow_le_rpow (add_pos hv hw).le hs (by linarith : 0 ≤ k)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hv.le hw.le] at he
  simp only [collisionWeight, pairDensity]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (norm_nonneg (v-w)) γ)) (mul_pos hv' hw').le).trans ?_
  rcases lt_or_ge ‖v-w‖ 1 with h₁ | h₁
  · have h₂ : w-v ∈ Metric.ball (0:V) 1 := by rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    rw [shortKernel, Set.indicator_of_mem h₂, norm_sub_rev w v]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (h w)
      (show 0 ≤ (2:ℝ)^k * (s v ^ k * u v * ‖v-w‖ ^ γ) by positivity)
    linarith only [h₃]
  · have h₂ : ‖v-w‖ ^ γ ≤ 4 * (s v * s w) := by
      refine (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : γ ≤ 2)).trans ?_
      rw [Real.rpow_two]
      linarith [dist_sq_upper v w]
    have h₃ : 0 ≤ shortKernel γ (w-v) := Set.indicator_nonneg
      (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
    apply le_add_of_nonneg_of_le (by positivity)
    rw [Real.rpow_add_one hv.ne', Real.rpow_add_one hw.ne']
    linarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (2:ℝ)^k * (s v^k * s w^k) * (u v*u w) by positivity)]

lemma weight_integrable {u : Density} (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hm : Measurable u) (hp : ∀ v, 0 < u v) (hi : FiniteMoment k u)
    (hj : FiniteMoment (k+1) u) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, s v ^ k * u v ≤ C) :
    Integrable (collisionWeight k γ u) := by
  unfold FiniteMoment at hi hj
  have h₁ := (measurePreserving_prod_sub (volume : Measure V) volume).integrable_comp_of_integrable
    (hi.mul_prod (short_integrable hg))
  have h₂ := hj.mul_prod hj
  refine Integrable.mono' ((h₁.const_mul ((2:ℝ)^k * C)).add (h₂.const_mul ((2:ℝ)^k * 4))) ?_ ?_
  · have hfm : Measurable (fun v => u v) := hm
    unfold collisionWeight pairDensity s
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) ((hfm.comp measurable_fst).mul (hfm.comp measurable_snd))
  · filter_upwards with p
    rw [Real.norm_of_nonneg (weight_nonneg hp _)]
    exact collision_weight_bound hk hg' hp hC h _ _


theorem collision_weight_integrable {t : ℝ} (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hd : DecayOnStrips T f 0) (ht : t ∈ Ioc 0 T)
    (hm : Measurable (f t)) (hp : ∀ v, 0 < f t v) :
    Integrable (collisionWeight k γ (f t)) := by
  obtain ⟨C,hC,h⟩ := bounded_weight hd ht k
  have hi := finite_of_decay hd ht hm k
  have hj := finite_of_decay hd ht hm (k+1)
  exact weight_integrable hk hg hg' hm hp hi hj hC h

def eventWeight (k γ : ℝ) (b : Kernel) (u : Density) (e : Event) :=
  crossSection γ b e * (s e.1.1+s e.1.2)^k * pairDensity u (pre e)

lemma cross_measurable (hb : AngularKernel b) (γ : ℝ) : Measurable (crossSection γ b) := by
  have h := hb.1
  unfold Kernel at b
  unfold crossSection angle normal symm
  fun_prop

lemma event_weight_integrable {u : Density} (hb : AngularKernel b)
    (hu : ∀ v, 0 < u v) (hm : Measurable u) (hi : Integrable (collisionWeight k γ u)) (j : ℕ) :
    Integrable (eventWeight k γ (boundedSymm b j) u) eventMeasure := by
  refine Integrable.mono' ((hi.comp_fst surf).const_mul (j:ℝ)) ?_ ?_
  · have h := cross_measurable (truncated hb j).1 γ
    unfold Density at u
    unfold eventWeight pre pairDensity s
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with e
    have hh : eventWeight k γ (boundedSymm b j) u e =
        boundedSymm b j (angle e.1.1 e.1.2 e.2) * collisionWeight k γ u e.1 := by
      simp only [eventWeight, crossSection, pre, collisionWeight, symm_bounded]
      ring
    have h₁ : 0 ≤ boundedSymm b j (angle e.1.1 e.1.2 e.2) :=
      le_min (symm_nonneg hb _ _ _) (Nat.cast_nonneg _)
    rw [hh, Real.norm_of_nonneg (mul_nonneg h₁ (weight_nonneg hu _))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (weight_nonneg hu _)

lemma event_weight_reverse (k γ : ℝ) (b : Kernel) (u : Density) (e : Event) :
    eventWeight k γ b u (reverseEvent e) =
      crossSection γ b e * (s e.1.1+s e.1.2)^k * pairDensity u (after e) := by
  rw [eventWeight, reverse_section]
  simp only [reverseEvent, after, pre, post_sum]

lemma changePower_abs (hk : 1 < k) (v w : V) (ω : Sphere) :
    |changePower k v w ω| ≤ 2 * (s v + s w)^k := by
  have ht := post_sum v w ω
  have hk' : 0 ≤ k := by linarith
  have aux : ∀ x y : V, s x + s y = s v+s w →
      0 ≤ s x^k + s y^k ∧ s x^k + s y^k ≤ 2*(s v+s w)^k := by
    intro x y he
    have hx := s_pos x
    have hy := s_pos y
    exact ⟨by positivity, by
      rw [two_mul]
      exact add_le_add (Real.rpow_le_rpow hx.le (by linarith) hk')
        (Real.rpow_le_rpow hy.le (by linarith) hk')⟩
  have h₁ := aux v w rfl
  have h₂ := aux _ _ ht
  rw [changePower, abs_le]
  constructor <;> linarith

theorem tested_integrable {u : Density} (hk : 1 < k) (hb : AngularKernel b)
    (hu : ∀ v, 0 < u v) (hm : Measurable u) (hi : Integrable (collisionWeight k γ u)) (j : ℕ) :
    Integrable (tested k γ (boundedSymm b j) u) eventMeasure := by
  have hj := event_weight_integrable hb hu hm hi j
  have hb' := (truncated hb j).1
  refine Integrable.mono' (hj.add (reverse_preserving.integrable_comp_of_integrable hj)) ?_ ?_
  · have h := cross_measurable hb' γ
    unfold Density at u
    change AEStronglyMeasurable (fun e => tested k γ (boundedSymm b j) u e) _
    simp_rw [tested_eq]
    unfold pre after pairDensity s post
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with e
    have hp : ∀ p, 0 < pairDensity u p := fun _ => mul_pos (hu _) (hu _)
    have hc := cross_nonneg hb' γ e
    have hv := s_pos e.1.1
    have hw := s_pos e.1.2
    have h₁ : |pairDensity u (after e) - pairDensity u (pre e)| ≤
        pairDensity u (pre e) + pairDensity u (after e) := by
      rw [abs_le]
      constructor <;> linarith [hp (pre e),hp (after e)]
    have h₂ := Real.rpow_le_rpow hv.le (le_add_of_nonneg_right hw.le) (by linarith : 0 ≤ k)
    rw [tested_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      Pi.add_apply, Function.comp_apply, event_weight_reverse, eventWeight]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h₂ hc) h₁ (abs_nonneg _)
      (by positivity)) ?_
    exact le_of_eq (by ring)


theorem farTest_integrable {u : Density} (hk : 1 < k) (hb : AngularKernel b)
    (hu : ∀ v, 0 < u v) (hm : Measurable u) (hi : Integrable (collisionWeight k γ u)) (j : ℕ) :
    Integrable (farTest k γ (boundedSymm b j) u) eventMeasure := by
  have hj := event_weight_integrable hb hu hm hi j
  have hb' := (truncated hb j).1
  refine Integrable.mono' (hj.const_mul 2) ?_ ?_
  · have h := cross_measurable hb' γ
    have h₀ := nearSection_measurable hb' k γ
    unfold Density at u
    unfold farTest pre pairDensity changePower s post
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with e
    have hp : 0 ≤ pairDensity u (pre e) := mul_nonneg (hu _).le (hu _).le
    have hc := cross_nonneg hb' γ e
    have hv := s_pos e.1.1
    have hw := s_pos e.1.2
    rw [farTest, eventWeight, nearSection]
    split
    · rw [sub_self, zero_mul, norm_zero]; positivity
    · rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hc]
      linarith only [mul_le_mul_of_nonneg_left (changePower_abs hk e.1.1 e.1.2 e.2)
        (mul_nonneg hc hp)]


def velocityRate (γ : ℝ) (b : Kernel) (u : Density) (v : V) :=
  ∫ p, boltzIntegrand γ b u v p ∂(volume.prod surf)

lemma regroup_test (k γ : ℝ) (b : Kernel) (u : Density)
    (hi : Integrable (tested k γ b u) eventMeasure) :
    Integrable (fun v => bracket v ^ (2*k) * velocityRate γ b u v) ∧
    (∫ e, tested k γ b u e ∂eventMeasure) = weightMoment (2*k) (velocityRate γ b u) := by
  have ha := measurePreserving_prodAssoc (volume : Measure V) (volume : Measure V) surf
  have h := ha.symm MeasurableEquiv.prodAssoc
  have hj := h.integrable_comp_of_integrable hi
  have hg : (fun v => bracket v ^ (2*k) * velocityRate γ b u v) =
      (fun v => ∫ p, (tested k γ b u ∘ MeasurableEquiv.prodAssoc.symm) (v,p)
        ∂(volume.prod surf)) := by
    funext v
    rw [velocityRate, ← integral_const_mul]
    rfl
  refine ⟨by rw [hg]; exact hj.integral_prod_left, ?_⟩
  rw [weightMoment, hg, ← integral_prod _ hj]
  exact (h.integral_comp' _).symm

theorem velocity_limit (hc : Classical (.boltzmann b) γ T f) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (v : V) :
    Tendsto (fun n => velocityRate γ (boundedSymm b n) (f t) v)
      atTop (𝓝 (timeD T f t v)) := by
  obtain ⟨d,hd,hq⟩ := hc.pde t ⟨ht.1,ht.2.le⟩ v
  have h := Ioc_mem_nhds ht.1 ht.2
  rw [timeD, derivWithin_of_mem_nhds h, (hd.hasDerivAt h).deriv]
  exact (show BoltzmannAt γ b (f t) v d from hq).2

/-- A bound sufficient to pass from pointwise cutoff convergence to the
spatial weak test. -/
def DominatedRates (k γ T : ℝ) (b : Kernel) (f : Flow) : Prop :=
  ∀ t ∈ Ioo 0 T, ∃ g : Density, Integrable g ∧ ∀ j : ℕ,
    ∀ᵐ v, ‖bracket v ^ (2*k) * velocityRate γ (boundedSymm b j) (f t) v‖ ≤ g v

theorem weighted_velocity_limit (hk : 1 < k) (hg : -3 < γ) (hg' : γ ≤ 1)
    (hb : AngularKernel b) (hc : Classical (.boltzmann b) γ T f) (hd : DecayOnStrips T f 0)
    (hm : DominatedRates k γ T b f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun j => ∫ e, tested k γ (boundedSymm b j) (f t) e ∂eventMeasure)
      atTop (𝓝 (weightMoment (2*k) (timeD T f t))) := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have hp := hc.positive t ht'
  have hf := (hc.smooth t ht').continuous.measurable
  have hi := collision_weight_integrable hk hg hg' hd ht' hf hp
  have hj := fun j => regroup_test _ _ _ _ (tested_integrable hk hb hp hf hi j)
  simp_rw [fun j => (hj j).2]
  obtain ⟨g,hg,h⟩ := hm t ht
  exact tendsto_integral_of_dominated_convergence g
    (fun j => (hj j).1.aestronglyMeasurable) hg h
    (ae_of_all _ (fun v => (velocity_limit hc ht v).const_mul _))

end Fisher.Povzner
