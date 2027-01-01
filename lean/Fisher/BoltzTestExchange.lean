-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

def massIn (γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  crossSection γ b e * pairDensity f (pre e)

def massOut (γ : ℝ) (b : Kernel) (f : Density) (e : Event) :=
  crossSection γ b e * pairDensity f (after e)

def weakEvent (γ : ℝ) (b : Kernel) (ψ f : Density) (e : Event) :=
  change ψ e * massIn γ b f e / 2

def testedEvent (γ : ℝ) (b : Kernel) (ψ f : Density) (e : Event) :=
  ψ e.1.1 * boltzIntegrand γ b f e.1.1 (e.1.2,e.2)

theorem mass_reverse (γ : ℝ) (b : Kernel) (f : Density) (e : Event) :
    massIn γ b f (reverseEvent e) = massOut γ b f e ∧
    massOut γ b f (reverseEvent e) = massIn γ b f e := by
  rw [massIn, massOut, massOut, massIn, reverse_section, after_reverse]
  exact ⟨rfl,rfl⟩

theorem change_reverse (ψ : Density) (e : Event) :
    change ψ (reverseEvent e) = -change ψ e := by
  rw [change, after_reverse, change, neg_sub]
  rfl

theorem mass_integrable {b : Kernel} {f : Density} {γ : ℝ} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f)) (n : ℕ) :
    Integrable (massIn γ (boundedSymm b n) f) eventMeasure := by
  let k := boundedSymm b n
  have hx := cross_measurable (Povzner.truncated hb n).1 γ
  have hf : Measurable (fun e : Event => pairDensity f (pre e)) :=
    (hm.comp measurable_fst.fst).mul (hm.comp measurable_fst.snd)
  refine (event_weight_integrable hb hp hm hi n).mono'
    (hx.mul hf).aestronglyMeasurable (.of_forall fun e => ?_)
  have hx' := cross_nonneg (Povzner.truncated hb n).1 γ e
  have hp' : 0 ≤ pairDensity f (pre e) := (mul_pos (hp _) (hp _)).le
  unfold massIn eventWeight
  rw [Real.norm_of_nonneg (mul_nonneg hx' hp')]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx'
    (Real.one_le_rpow ((one_le_s _).trans (le_add_of_nonneg_right (s_pos _).le))
      (by norm_num))) hp'

theorem tested_formula (γ : ℝ) (b : Kernel) (ψ f : Density) (n : ℕ) (e : Event) :
    testedEvent γ (boundedSymm b n) ψ f e = ψ e.1.1 *
      (massOut γ (boundedSymm b n) f e - massIn γ (boundedSymm b n) f e) := by
  simp only [testedEvent, massOut, massIn, boltzIntegrand, crossSection, symm_bounded,
    jump, pairDensity, pre, after]
  ring

theorem integrable_weak {b : Kernel} {ψ f : Density} {γ : ℝ} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f))
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) (n : ℕ) :
    Integrable (testedEvent γ (boundedSymm b n) ψ f) eventMeasure ∧
    Integrable (weakEvent γ (boundedSymm b n) ψ f) eventMeasure := by
  let k := boundedSymm b n
  have hin := mass_integrable hb hp hm hi n
  have hout : Integrable (massOut γ k f) eventMeasure :=
    (reverse_preserving.integrable_comp_of_integrable hin).congr
      (.of_forall fun e => (mass_reverse γ k f e).1)
  obtain ⟨M,hM⟩ := hs.bounded_above_of_compact_support hc
  constructor
  · simp_rw [funext (tested_formula γ b ψ f n)]
    exact (hout.sub hin).bdd_mul (hs.measurable.comp measurable_fst.fst).aestronglyMeasurable
      (.of_forall fun e => hM e.1.1)
  · have hB (e : Event) : ‖change ψ e‖ ≤ (M+M)+(M+M) :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hM _) (hM _)))
        ((norm_add_le _ _).trans (add_le_add (hM _) (hM _))))
    exact (hin.bdd_mul (measurable_change hs).aestronglyMeasurable (.of_forall hB)).div_const 2

/-- Pre/post exchange for a compactly supported velocity test. Both
particle directions are included before reversing the event. -/
theorem weak_exchange {b : Kernel} {ψ f : Density} {γ : ℝ} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (hm : Measurable f) (hi : Integrable (collisionWeight 2 γ f))
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) (n : ℕ) :
    (∫ e, testedEvent γ (boundedSymm b n) ψ f e ∂eventMeasure) =
      ∫ e, weakEvent γ (boundedSymm b n) ψ f e ∂eventMeasure := by
  let k := boundedSymm b n
  let T := testedEvent γ k ψ f
  let W := weakEvent γ k ψ f
  obtain ⟨ht, hw⟩ := integrable_weak hb hp hm hi hs hc n
  have hts : Integrable (fun e => T (pairSwap e)) eventMeasure :=
    pairSwap_preserving.integrable_comp_of_integrable ht
  let S := fun e => T e + T (pairSwap e)
  have hS : Integrable S eventMeasure := ht.add hts
  have hsr : Integrable (fun e => S (reverseEvent e)) eventMeasure :=
    reverse_preserving.integrable_comp_of_integrable hS
  have hwr : Integrable (fun e => W (reverseEvent e)) eventMeasure :=
    reverse_preserving.integrable_comp_of_integrable hw
  have he (e : Event) : S e =
      testSum ψ (pre e) * (massOut γ k f e - massIn γ k f e) := by
    dsimp only [S, T, k]
    rw [tested_formula, tested_formula]
    simp only [massIn, massOut, swap_after, swap_section]
    simp only [testSum, pairDensity, pre, pairSwap,
      Prod.fst_swap, Prod.snd_swap]
    ring
  have hpoint (e) : S e + S (reverseEvent e) = 2 * (W e + W (reverseEvent e)) := by
    rw [he, he]
    dsimp only [W, weakEvent]
    rw [change_reverse, (mass_reverse γ k f e).1, (mass_reverse γ k f e).2,
      show pre (reverseEvent e) = after e by rfl, change]
    ring
  have heq : (∫ e, S e + S (reverseEvent e) ∂eventMeasure) =
      ∫ e, 2 * (W e + W (reverseEvent e)) ∂eventMeasure :=
    integral_congr_ae (.of_forall hpoint)
  rw [integral_add hS hsr, map_integral reverse_preserving hS, integral_const_mul,
    integral_add hw hwr, map_integral reverse_preserving hw] at heq
  have hh : (∫ e, S e ∂eventMeasure) = (∫ e, T e ∂eventMeasure) + ∫ e, T e ∂eventMeasure := by
    unfold S
    rw [integral_add ht hts, map_integral pairSwap_preserving ht]
  change (∫ e, T e ∂eventMeasure) = ∫ e, W e ∂eventMeasure
  linarith only [hh, heq]

theorem regroup {b : Kernel} {ψ f : Density} {γ : ℝ}
    (hi : Integrable (testedEvent γ b ψ f) eventMeasure) :
    (∫ e, testedEvent γ b ψ f e ∂eventMeasure) =
      ∫ v, ψ v * velocityRate γ b f v := by
  have h := (measurePreserving_prodAssoc (volume : Measure V) (volume : Measure V) surf).symm
    MeasurableEquiv.prodAssoc
  have hj := h.integrable_comp_of_integrable hi
  refine (h.integral_comp' (testedEvent γ b ψ f)).symm.trans ((integral_prod _ hj).trans ?_)
  apply integral_congr_ae
  filter_upwards with v
  rw [velocityRate, ← integral_const_mul]
  rfl

theorem event_average {b : Kernel} {ψ : Density} (hb : AngularKernel b)
    (hs : Continuous ψ) (n : ℕ) (γ : ℝ) (f : Density) (z : V × V) :
    (∫ σ, weakEvent γ (boundedSymm b n) ψ f (z,σ) ∂surf) =
      ‖z.1-z.2‖ ^ γ * A (boundedSymm b n) ψ z * f z.1 * f z.2 := by
  rw [cutoff_A hb hs n]
  let K := ‖z.1-z.2‖ ^ γ * f z.1 * f z.2 / 2
  calc
    _ = K * ∫ σ, change ψ (z,σ) * boundedSymm b n (angle z.1 z.2 σ) ∂surf := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with σ
      simp only [weakEvent, massIn, crossSection, symm_bounded, pairDensity, pre, K]
      ring
    _ = _ := by unfold K; ring

end Fisher.BoltzTest
