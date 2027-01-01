-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.PovznerFinite
public import Fisher.BoltzLiftCollision
public import Fisher.BoltzLiftSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ C : ℝ} {b : Kernel} {g : Density}

/-- Negative first variation of the absolute entropy. -/
def test (g : Density) (v : V) : ℝ := -(1 + Real.log (g v))

def testedLog (γ : ℝ) (b : Kernel) (g : Density) (e : Event) : ℝ :=
  test g e.1.1 * boltzIntegrand γ b g e.1.1 (e.1.2, e.2)

def pairedLog (γ : ℝ) (b : Kernel) (g : Density) (e : Event) : ℝ :=
  testedLog γ b g e + testedLog γ b g (pairSwap e)

lemma pair_pos (hp : ∀ v, 0 < g v) (p : V × V) : 0 < pairDensity g p :=
  mul_pos (hp _) (hp _)

lemma production_nonneg (hb : AngularKernel b) (hp : ∀ v, 0 < g v)
    (γ : ℝ) (e : Event) : 0 ≤ entropyIntegrand γ b g e :=
  mul_nonneg (cross_nonneg hb _ _) (entropy_nonneg (pair_pos hp _) (pair_pos hp _))

lemma test_eq (γ : ℝ) (b : Kernel) (k : ℕ) (g : Density) (e : Event) :
    testedLog γ (boundedSymm b k) g e = (1 + Real.log (g e.1.1)) *
      crossSection γ (boundedSymm b k) e * (pairDensity g (pre e) - pairDensity g (after e)) := by
  simp only [testedLog, test, boltzIntegrand, jump, pre, after, pairDensity,
    crossSection, symm_bounded]
  ring

lemma paired_eq (hp : ∀ v, 0 < g v) (γ : ℝ) (b : Kernel) (k : ℕ) (e : Event) :
    pairedLog γ (boundedSymm b k) g e = (2 + Real.log (pairDensity g (pre e))) *
      crossSection γ (boundedSymm b k) e * (pairDensity g (pre e) - pairDensity g (after e)) := by
  rw [pairedLog, test_eq, test_eq, swap_section, swap_after]
  simp only [pairSwap, Prod.swap, pre, pairDensity, Real.log_mul (hp _).ne' (hp _).ne']
  ring

/-- Pair exchange and collision reversal cancel the additive constant
in the first variation and give the logarithm of the pair density ratio. -/
theorem symmetrize (hp : ∀ v, 0 < g v) (γ : ℝ) (b : Kernel) (k : ℕ) (e : Event) :
    entropyIntegrand γ (boundedSymm b k) g e =
      pairedLog γ (boundedSymm b k) g e + pairedLog γ (boundedSymm b k) g (reverseEvent e) := by
  rw [paired_eq hp, paired_eq hp, reverse_section, after_reverse,
    show pre (reverseEvent e) = after e from rfl, entropyIntegrand,
    Real.log_div (pair_pos hp _).ne' (pair_pos hp _).ne']
  ring

theorem cutoff_identity (hp : ∀ v, 0 < g v) {k : ℕ}
    (hi : Integrable (testedLog γ (boundedSymm b k) g) eventMeasure) :
    Integrable (entropyIntegrand γ (boundedSymm b k) g) eventMeasure ∧
    (∫ e, entropyIntegrand γ (boundedSymm b k) g e ∂eventMeasure) =
      4 * ∫ v, test g v * cutoffQ b γ k g v := by
  let J := testedLog γ (boundedSymm b k) g
  let P := pairedLog γ (boundedSymm b k) g
  have hs : Integrable (fun e => J (pairSwap e)) eventMeasure :=
    pairSwap_preserving.integrable_comp_of_integrable hi
  have hP : Integrable P eventMeasure := hi.add hs
  have hr : Integrable (fun e => P (reverseEvent e)) eventMeasure :=
    reverse_preserving.integrable_comp_of_integrable hP
  have he : entropyIntegrand γ (boundedSymm b k) g = fun e => P e + P (reverseEvent e) :=
    funext (symmetrize hp γ b k)
  have ha := (measurePreserving_prodAssoc (volume : Measure V)
    (volume : Measure V) surf).symm MeasurableEquiv.prodAssoc
  have hj := ha.integrable_comp_of_integrable hi
  have hv : (fun v => test g v * cutoffQ b γ k g v) =
      fun v => ∫ p, (J ∘ MeasurableEquiv.prodAssoc.symm) (v,p) ∂collisionMeasure := by
    funext v
    rw [cutoffQ, ← integral_const_mul]
    rfl
  rw [he]
  refine ⟨hP.add hr, ?_⟩
  have hpair : (∫ e, P e ∂eventMeasure) = 2 * ∫ e, J e ∂eventMeasure := by
    change (∫ e, J e + J (pairSwap e) ∂eventMeasure) = _
    rw [integral_add hi hs, map_integral pairSwap_preserving hi]
    ring
  have hvel : (∫ v, test g v * cutoffQ b γ k g v) = ∫ e, J e ∂eventMeasure := by
    rw [hv, ← integral_prod _ hj]
    exact ha.integral_comp' J
  rw [integral_add hP hr, map_integral reverse_preserving hP, hpair, hvel]
  ring

/-- The logarithmic test only costs an integrable weight in the first velocity.
The relative velocity factor is integrable even at the origin. -/
theorem tested_integrable (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (hg : ContDiff ℝ ∞ g) (hsp : SpatialBounds g C)
    (ht : Integrable (fun v => ‖test g v‖ * tail v)) (k : ℕ) :
    Integrable (testedLog γ (boundedSymm b k) g) eventMeasure := by
  have hm : Measurable (testedLog γ (boundedSymm b k) g) := by
    have h := hg.continuous.measurable
    have hb' := cross_measurable (Povzner.truncated hb k).1 γ
    rw [funext (test_eq γ b k g)]
    unfold pairDensity pre after post
    unfold Density at g
    fun_prop
  let K := 6 * k * (4 ^ 7 * C ^ 2)
  have hs := measurePreserving_prod_sub (volume : Measure V) (volume : Measure V)
  have hi : Integrable (fun p : V × V => K * (‖test g p.1‖ * tail p.1) *
      relativeWeight (p.1 - p.2)) (volume.prod volume) := by
    have h := hs.integrable_comp_of_integrable
      ((ht.const_mul K).mul_prod relativeWeight_integrable.comp_neg)
    simpa only [Function.comp_def, neg_sub] using h
  have hn : ∀ᵐ p : V × V ∂volume.prod volume, p.1 ≠ p.2 := by
    have h : ∀ᵐ p : V × V ∂volume.prod volume, p.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne 0)
    filter_upwards [hs.quasiMeasurePreserving.ae h] with p hp
    exact (sub_ne_zero.mp hp).symm
  rw [eventMeasure, Measure.volume_eq_prod]
  refine (hi.comp_fst surf).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with e he
  rw [testedLog, norm_mul]
  refine (mul_le_mul_of_nonneg_left (cutoff_absolute hb hγ hγ' hg hsp k _ _ he e.2)
    (norm_nonneg _)).trans (le_of_eq ?_)
  dsimp only [K]
  ring

end Fisher.BoltzH
