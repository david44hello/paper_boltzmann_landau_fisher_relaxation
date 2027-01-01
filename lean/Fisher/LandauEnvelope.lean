-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauRates
public import Fisher.EntropyPass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {γ β a H : ℝ} {g : Density} {F : ℕ → Flow}

theorem Automatic.lt_two (h : Automatic γ β) : β < 2 := by
  rcases h.2.2.2 with he|⟨he,hb⟩
  · exact he.2
  rw [abs_of_neg (by linarith : γ+1 < 0)] at hb
  exact hb.trans ((div_lt_iff₀ (by linarith : 0 < -(γ+1))).mpr (by linarith))

theorem global_exponential (hc : CDHBounds) (hp : Automatic γ β) (ha : 0 < a) (H : ℝ) :
    ∃ C > 0, ∀ (f : Flow) (E : ℝ), 0 ≤ E → GlobalLandau γ H f →
      FiniteExponential β a (f 0) → expMoment β a (f 0) ≤ E →
      Decay.ExpEnvelope f β a ((1+C)*(1+E)) := by
  have haux : ∃ C > 0, ∀ (f : Flow) (E : ℝ), 0 ≤ E → GlobalLandau γ H f →
      FiniteExponential β a (f 0) → expMoment β a (f 0) ≤ E →
      ∀ t > 0, FiniteExponential β a (f t) ∧
        expMoment β a (f t) ≤ (1+C)*(1+E)*(1+t) := by
    rcases hp.2.2.2 with ⟨hg,hb⟩|⟨hg,hb⟩
    · obtain ⟨C,hC,h⟩ := hc.moderate γ β a hg hp.2.1 hp.2.2.1 ha (Or.inl hb)
      refine ⟨C,hC,?_⟩
      intro f E hE hf hi he t ht
      obtain ⟨hint,hM⟩ := h f H hf hi t ht
      refine ⟨hint,hM.trans ?_⟩
      split_ifs <;> nlinarith only [he,hC,ht,hE,mul_nonneg hC.le hE,
        mul_nonneg hE ht.le,mul_nonneg hC.le ht.le,mul_nonneg (mul_nonneg hC.le hE) ht.le]
    · obtain ⟨C,hC,h⟩ := hc.verySoft γ β a H hp.1 hg hp.2.2.1 hb ha
      refine ⟨C,hC,?_⟩
      intro f E hE hf hi he t ht
      obtain ⟨hint,hM⟩ := h f hf hi t ht
      refine ⟨hint,hM.trans ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_left he hC.le,hC,ht,hE,
        mul_nonneg hE ht.le,mul_nonneg (mul_nonneg hC.le hE) ht.le]
  obtain ⟨C,hC,h⟩ := haux
  refine ⟨C,hC,?_⟩
  intro f E hE hf hi he
  have H' := h f E hE hf hi he
  refine ⟨?_,fun t ht => (hf.solution t ht).normalized t ⟨ht.le,le_rfl⟩,
    fun t ht => (H' t ht).1,fun t ht => (H' t ht).2⟩
  exact (hf.solution 1 zero_lt_one).measurable.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)

/-- The same sequence that recovers all finite polynomial moments also
admits a single bound for the half-parameter exponential moment at every time. -/
theorem automatic_envelope (hc : CDHBounds) (hp : Automatic γ β) (ha : 0 < a)
    (h : InitApprox.Approximation g (fun n => F n 0)) (hi : FiniteExponential β a g)
    (hf : ∀ n, GlobalLandau γ H (F n)) :
    ∃ E ≥ 1, ∀ n, Decay.ExpEnvelope (F n) β (a/2) E := by
  obtain ⟨C,hC,hprop⟩ := global_exponential hc hp (half_pos ha) H
  obtain ⟨hint,hbound⟩ := h.half_envelope hp.lt_two ha hi
  let M := InitApprox.envelopeConstant β a * expMoment β a g
  have he : 0 ≤ expMoment β a g := by
    apply integral_nonneg_of_ae
    filter_upwards [h.normalized.nonneg] with v hv
    exact mul_nonneg (Real.exp_pos _).le hv
  have hM : 0 ≤ M := mul_nonneg (InitApprox.envelopeConstant_pos hp.lt_two a).le he
  exact ⟨(1+C)*(1+M),one_le_mul_of_one_le_of_one_le (by linarith) (by linarith),
    fun n => hprop _ M hM (hf n) (hint n) (hbound n)⟩

end Fisher
