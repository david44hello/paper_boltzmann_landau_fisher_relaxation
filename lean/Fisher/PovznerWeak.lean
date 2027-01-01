-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- The actual weak test of a cutoff collision integrand, prior to taking
a limit or making a change of variables. -/
def tested (k γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  bracket e.1.1 ^ (2*k) * boltzIntegrand γ b f e.1.1 (e.1.2,e.2)

def pairSwap (e : Event) : Event := (e.1.swap,e.2)

lemma pairSwap_preserving : MeasurePreserving pairSwap eventMeasure eventMeasure := by
  rw [eventMeasure, Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.prod (MeasurePreserving.id surf)

lemma swap_after (e : Event) : after (pairSwap e) = after e := by
  simp only [after, pairSwap, Prod.swap, post, add_comm e.1.2 e.1.1,
    norm_sub_rev e.1.2 e.1.1]

lemma swap_section (γ : ℝ) (b : Kernel) (e : Event) :
    crossSection γ b (pairSwap e) = crossSection γ b e := by
  obtain ⟨⟨v,w⟩,ω⟩ := e
  have hh : angle w v ω = -angle v w ω := by
    rw [angle, angle, normal, normal, norm_sub_rev, ← neg_sub v w, smul_neg, inner_neg_left]
  simp only [crossSection, pairSwap, Prod.swap, hh, symm, neg_neg,
    add_comm (b (-angle v w ω)), norm_sub_rev w v]

lemma tested_eq (k γ : ℝ) (b : Kernel) (j : ℕ) (f : Density) (e : Event) :
    tested k γ (boundedSymm b j) f e =
      s e.1.1 ^ k * crossSection γ (boundedSymm b j) e *
        (pairDensity f (after e) - pairDensity f (pre e)) := by
  simp only [tested, boltzIntegrand, jump, pre, after, pairDensity, ← s_pow,
    crossSection, symm_bounded]
  ring

def farTest (k γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  (crossSection γ b e - nearSection k γ b e) *
    (pairDensity f (pre e) * changePower k e.1.1 e.1.2 e.2)

def bothTests (k γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  tested k γ b f e + tested k γ b f (pairSwap e)

lemma bothTests_eq (k γ : ℝ) (b : Kernel) (j : ℕ) (f : Density) (e : Event) :
    bothTests k γ (boundedSymm b j) f e = (s e.1.1 ^ k + s e.1.2 ^ k) *
      crossSection γ (boundedSymm b j) e * (pairDensity f (after e) - pairDensity f (pre e)) := by
  rw [bothTests, tested_eq, tested_eq, swap_after, swap_section]
  simp only [pairSwap, Prod.swap, pre, pairDensity]
  ring

lemma reverse_change (k : ℝ) (e : Event) :
    changePower k (reverseEvent e).1.1 (reverseEvent e).1.2 (reverseEvent e).2 =
      -changePower k e.1.1 e.1.2 e.2 := by
  change s (after (reverseEvent e)).1 ^ k + s (after (reverseEvent e)).2 ^ k -
    (s (after e).1 ^ k + s (after e).2 ^ k) = _
  rw [after_reverse]
  simp only [after, pre, changePower]
  ring

lemma weak_symmetrization (k γ : ℝ) (b : Kernel) (j : ℕ) (f : Density) (e : Event) :
    bothTests k γ (boundedSymm b j) f e + bothTests k γ (boundedSymm b j) f (reverseEvent e) =
      nearIntegrand k γ (boundedSymm b j) f e +
        (farTest k γ (boundedSymm b j) f e + farTest k γ (boundedSymm b j) f (reverseEvent e)) := by
  rw [bothTests_eq, bothTests_eq, farTest, farTest, reverse_section, section_reverse,
    after_reverse, reverse_change, nearIntegrand]
  have h : pre (reverseEvent e) = after e := rfl
  rw [h]
  change _ + (s (after e).1 ^ k + s (after e).2 ^ k) * _ * _ = _
  simp only [after, pre, changePower]
  ring

lemma map_integral {H : Event → Event} (hH : MeasurePreserving H eventMeasure eventMeasure)
    {g : Event → ℝ} (hg : Integrable g eventMeasure) :
    (∫ e, g (H e) ∂eventMeasure) = ∫ e, g e ∂eventMeasure := by
  have h := integral_map hH.measurable.aemeasurable
    (show AEStronglyMeasurable g (eventMeasure.map H) by
      rw [hH.map_eq]; exact hg.aestronglyMeasurable)
  rw [hH.map_eq] at h
  exact h.symm

lemma farTest_integral {b : Kernel} {k γ : ℝ} {u : Density} {j : ℕ} (hb : AngularKernel b)
    (hi : Integrable (farTest k γ (boundedSymm b j) u) eventMeasure) :
    (∫ e, farTest k γ (boundedSymm b j) u e ∂eventMeasure) =
      2 * farRate circle k γ (boundedSymm b j) u := by
  rw [eventMeasure, integral_prod _ hi, farRate, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨v,w⟩ := p
  by_cases h : ‖v-w‖ < cutoff k γ
  · simp only [farTest, nearSection, h, ite_true, sub_self, zero_mul, integral_zero, pairRate,
      far, ite_eq_right (not_le.mpr h)]
  simp only [farTest, nearSection, ite_eq_right h, sub_zero, crossSection, pre, pairDensity,
    symm_bounded, pairRate, far, ite_eq_left (not_lt.mp h)]
  rw [← cutoff_surface hb j k v w]
  have he : (fun ω => ‖v-w‖ ^ γ * boundedSymm b j (angle v w ω) *
        (u v * u w * changePower k v w ω)) =
      fun ω => (‖v-w‖ ^ γ * (u v * u w)) *
        (boundedSymm b j (angle v w ω) * changePower k v w ω) := by funext; ring
  rw [he, integral_const_mul]
  ring

theorem weak_cutoff_rate {b : Kernel} {k γ : ℝ} {u : Density} {j : ℕ}
    (hb : AngularKernel b)
    (ht : Integrable (tested k γ (boundedSymm b j) u) eventMeasure)
    (hf : Integrable (farTest k γ (boundedSymm b j) u) eventMeasure) :
    (∫ e, tested k γ (boundedSymm b j) u e ∂eventMeasure) =
      farRate circle k γ (boundedSymm b j) u + nearRate k γ (boundedSymm b j) u := by
  have ht' : Integrable (fun e => tested k γ (boundedSymm b j) u (pairSwap e)) eventMeasure :=
    pairSwap_preserving.integrable_comp_of_integrable ht
  have hp : Integrable (bothTests k γ (boundedSymm b j) u) eventMeasure := ht.add ht'
  have hp' : Integrable (fun e => bothTests k γ (boundedSymm b j) u (reverseEvent e))
      eventMeasure := reverse_preserving.integrable_comp_of_integrable hp
  have hf' : Integrable (fun e => farTest k γ (boundedSymm b j) u (reverseEvent e))
      eventMeasure := reverse_preserving.integrable_comp_of_integrable hf
  have he : nearIntegrand k γ (boundedSymm b j) u =
      (bothTests k γ (boundedSymm b j) u + (fun e => bothTests k γ (boundedSymm b j) u (reverseEvent e))) -
        (farTest k γ (boundedSymm b j) u + (fun e => farTest k γ (boundedSymm b j) u (reverseEvent e))) := by
    funext e
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [weak_symmetrization k γ b j u e]
  have h : (∫ e, bothTests k γ (boundedSymm b j) u e ∂eventMeasure) =
      2 * ∫ e, tested k γ (boundedSymm b j) u e ∂eventMeasure := by
    unfold bothTests
    rw [integral_add ht ht', map_integral pairSwap_preserving ht]
    ring
  rw [nearRate, he, integral_sub' (hp.add hp') (hf.add hf'),
    integral_add' hp hp', integral_add' hf hf', map_integral reverse_preserving hp,
    map_integral reverse_preserving hf, h, farTest_integral hb hf]
  ring

end Fisher.Povzner
