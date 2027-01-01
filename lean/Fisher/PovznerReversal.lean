-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open MeasureTheory.Measure

/-- Velocities from a midpoint and relative velocity. -/
def emit (m z : V) := (m + (1/2:ℝ) • z, m - (1/2:ℝ) • z)

lemma emit_preserving :
    MeasurePreserving (fun p : V × V => emit p.1 p.2) volume volume := by
  let ν : Measure V := volume
  have h₁ : MeasurePreserving (fun p : V × V => (p.1, p.2 - (1/2:ℝ) • p.1))
      (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.id ν).skew_product (g := fun z m => m - (1/2:ℝ) • z)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ (fun _ => (measurePreserving_sub_right ν _).map_eq))
  have h := (measurePreserving_add_prod ν ν).comp (h₁.comp measurePreserving_swap)
  convert h using 1
  funext p
  apply Prod.ext
  · change p.1 + (1/2:ℝ) • p.2 = p.2 + (p.1 - (1/2:ℝ) • p.2)
    module
  · rfl

abbrev Radius := Ioi (0:ℝ)

abbrev radial : Measure Radius :=
  Measure.volumeIoiPow (Module.finrank ℝ V - 1)

abbrev directions : Measure Sphere := (volume : Measure V).toSphere

lemma relative_preserving :
    MeasurePreserving (fun p : Radius × Sphere => (p.1:ℝ) • (p.2:V))
      (radial.prod directions) volume := by
  have h₁ := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have h₂ : MeasurePreserving (Subtype.val : ({0}ᶜ : Set V) → V)
      ((volume : Measure V).comap (↑)) volume := by
    refine ⟨measurable_subtypeVal, ?_⟩
    rw [map_comap_subtypeVal (by measurability), restrict_compl_singleton]
  have h := h₂.comp ((h₁.symm (homeomorphUnitSphereProd V).toMeasurableEquiv).comp
    measurePreserving_swap)
  convert h using 1
  funext p
  exact (homeomorphUnitSphereProd_symm_apply_coe V (Prod.swap p)).symm

abbrev Parameters := V × ((Radius × Sphere) × Sphere)

abbrev parameterMeasure : Measure Parameters :=
  (volume : Measure V).prod ((radial.prod directions).prod surf)

def eventOf (p : Parameters) : Event :=
  (emit p.1 ((p.2.1.1:ℝ) • (p.2.1.2:V)), p.2.2)

def exchange (p : Parameters) : Parameters := (p.1, (p.2.1.1, p.2.2), p.2.1.2)

theorem eventOf_preserving : MeasurePreserving eventOf parameterMeasure eventMeasure := by
  let _ : SFinite (radial.prod directions) := prod.instSFinite
  have h₁ := (MeasurePreserving.id (volume : Measure V)).prod relative_preserving
  have h₂ := (emit_preserving.comp h₁).prod (MeasurePreserving.id surf)
  exact h₂.comp ((measurePreserving_prodAssoc (volume : Measure V)
    (radial.prod directions) surf).symm MeasurableEquiv.prodAssoc)

theorem exchange_preserving : MeasurePreserving exchange parameterMeasure parameterMeasure := by
  let _ : SFinite (radial.prod directions) := prod.instSFinite
  have he : surf.prod directions = directions.prod surf := by
    unfold surf directions
    rw [prod_smul_left, prod_smul_right]
  have hs : MeasurePreserving Prod.swap (directions.prod surf) (directions.prod surf) :=
    he ▸ (measurePreserving_swap (μ := directions) (ν := surf))
  have ha := measurePreserving_prodAssoc radial directions surf
  have ht := (ha.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id radial).prod hs).comp ha)
  exact (MeasurePreserving.id (volume : Measure V)).prod ht

def reverseEvent (e : Event) : Event :=
  (after e, incoming (e.1.1-e.1.2) e.2)

lemma measurable_reverseEvent : Measurable reverseEvent := by
  unfold reverseEvent after incoming post normal
  apply Measurable.prodMk
  · fun_prop
  · apply Measurable.subtype_mk
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    all_goals fun_prop

lemma radius_norm (r : ℝ) (hr : 0 < r) (σ : Sphere) : ‖r • (σ:V)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_unit, mul_one]

lemma radius_normal (r : ℝ) (hr : 0 < r) (σ : Sphere) : normal (r • (σ:V)) = σ := by
  rw [normal, radius_norm r hr, inv_smul_smul₀ hr.ne']

lemma radius_incoming (r : ℝ) (hr : 0 < r) (σ ω : Sphere) :
    incoming (r • (σ:V)) ω = σ := by
  apply Subtype.ext
  simp only [incoming, radius_norm r hr, ite_eq_right hr.ne', radius_normal r hr]

lemma eventOf_reverse (p : Parameters) :
    reverseEvent (eventOf p) = eventOf (exchange p) := by
  obtain ⟨m,⟨r,σ⟩,ω⟩ := p
  have hr : 0 < (r:ℝ) := r.property
  have h₁ : (emit m ((r:ℝ) • (σ:V))).1 + (emit m ((r:ℝ) • (σ:V))).2 = (2:ℝ) • m := by
    simp only [emit]
    module
  have h₂ : (emit m ((r:ℝ) • (σ:V))).1 - (emit m ((r:ℝ) • (σ:V))).2 = (r:ℝ) • (σ:V) := by
    simp only [emit]
    module
  simp only [eventOf, reverseEvent, after, post, exchange, h₁, h₂, radius_incoming _ hr,
    radius_norm _ hr, show ((-ω : Sphere):V) = -(ω:V) from rfl]
  apply Prod.ext
  · apply Prod.ext <;> simp only [emit] <;> module
  · rfl

theorem reverse_preserving : MeasurePreserving reverseEvent eventMeasure eventMeasure := by
  refine ⟨measurable_reverseEvent, ?_⟩
  have h := (eventOf_preserving.comp exchange_preserving).map_eq
  rw [show eventOf ∘ exchange = reverseEvent ∘ eventOf from
    funext (fun p => (eventOf_reverse p).symm),
    ← Measure.map_map measurable_reverseEvent eventOf_preserving.measurable,
    eventOf_preserving.map_eq] at h
  exact h

lemma post_difference (v w : V) (ω : Sphere) :
    post v w ω - post v w (-ω) = ‖v-w‖ • (ω:V) := by
  simp only [post, show ((-ω:Sphere):V) = -(ω:V) from rfl]
  module

lemma after_reverse (e : Event) : after (reverseEvent e) = pre e := by
  obtain ⟨⟨v,w⟩,ω⟩ := e
  have hd : ‖v-w‖ • (incoming (v-w) ω:V) = v-w := by
    by_cases hz : ‖v-w‖ = 0
    · rw [hz, zero_smul, norm_eq_zero.mp hz]
    · simp only [incoming, ite_eq_right hz, normal, smul_inv_smul₀ hz]
  have hn : ‖‖v-w‖ • (ω:V)‖ = ‖v-w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sphere_unit, mul_one]
  apply Prod.ext
  · change post (post v w ω) (post v w (-ω)) (incoming (v-w) ω) = v
    rw [post, (post_conserves v w ω).1, post_difference, hn]
    rw [show ‖v-w‖ / 2 = 1/2 * ‖v-w‖ by ring, mul_smul, hd]
    module
  · change post (post v w ω) (post v w (-ω)) (-(incoming (v-w) ω)) = w
    rw [post, (post_conserves v w ω).1, post_difference, hn,
      show ((-incoming (v-w) ω:Sphere):V) = -(incoming (v-w) ω:V) from rfl, smul_neg,
      show ‖v-w‖ / 2 = 1/2 * ‖v-w‖ by ring, mul_smul, hd]
    module

lemma reverse_section (γ : ℝ) (b : Kernel) (e : Event) :
    crossSection γ b (reverseEvent e) = crossSection γ b e := by
  obtain ⟨⟨v,w⟩,ω⟩ := e
  have hn : ‖‖v-w‖ • (ω:V)‖ = ‖v-w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sphere_unit, mul_one]
  have ha : ⟪normal (‖v-w‖ • (ω:V)),(incoming (v-w) ω : V)⟫ = ⟪normal (v-w),(ω:V)⟫ := by
    by_cases hz : ‖v-w‖ = 0
    · simp [normal, hz]
    rw [radius_normal _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
    simp only [incoming, ite_eq_right hz, real_inner_comm (ω:V)]
  simp only [reverseEvent, after, crossSection, angle, post_difference, hn, ha]

lemma section_reverse (k γ : ℝ) (b : Kernel) (e : Event) :
    nearSection k γ b (reverseEvent e) = nearSection k γ b e := by
  have hr : ‖(reverseEvent e).1.1 - (reverseEvent e).1.2‖ = ‖e.1.1 - e.1.2‖ := by
    change ‖post e.1.1 e.1.2 e.2 - post e.1.1 e.1.2 (-e.2)‖ = _
    rw [post_difference, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      sphere_unit, mul_one]
  rw [nearSection, nearSection, hr, reverse_section]

/-- Detailed balance of the collision measure on the restricted region. -/
theorem reversible (k γ : ℝ) (b : Kernel) : Reversible k γ b := by
  intro g hi
  let test := fun e => nearSection k γ b e * g (pre e) (after e)
  have h : (fun e => nearSection k γ b e * g (after e) (pre e)) =
      test ∘ reverseEvent := by
    funext e
    simp only [test, Function.comp_apply, section_reverse, after_reverse]
    rfl
  rw [h]
  refine ⟨reverse_preserving.integrable_comp_of_integrable hi, ?_⟩
  have hm : AEStronglyMeasurable test (eventMeasure.map reverseEvent) := by
    rw [reverse_preserving.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map reverse_preserving.measurable.aemeasurable hm
  rw [reverse_preserving.map_eq] at he
  exact he.symm

end Fisher.Povzner
