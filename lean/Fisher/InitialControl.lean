-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.UniformInitial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open LandauMoment

variable {f : Flow} {T q : ℝ}

namespace InitialControl

theorem domination (h : InitialControl f) (hq : 0 ≤ q) :
    ∃ A : Density, Integrable A ∧ ∀ᶠ t in 𝓝[≥] (0:ℝ),
      ∀ v, ‖bracket v ^ q * f t v‖ ≤ A v := by
  obtain ⟨C,hC⟩ := h.bounded (q+4) (by linarith)
  refine ⟨_,reciprocal_integrable C,?_⟩
  filter_upwards [hC,h.positive] with t ht hp
  intro v
  have hv := InitApprox.bracket_pos v
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (hp v).le),
    le_div_iff₀ (pow_pos (s_pos v) _)]
  have hc := ht v
  rw [Real.rpow_add hv, show (4:ℝ) = 2*2 by norm_num,bracket_pow,Real.rpow_two] at hc
  exact (mul_right_comm _ _ _).trans_le hc

theorem moment (h : InitialControl f) (hq : 0 ≤ q) : MomentAtZero f T q := by
  obtain ⟨A,hA,hb⟩ := h.domination hq
  have ht : ContinuousWithinAt (fun t => weightMoment q (f t)) (Ici 0) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence A _ _ hA
    · filter_upwards [h.initial] with v hv using hv.const_mul _
    · filter_upwards [h.continuous] with t ht
      exact ((InitApprox.polynomial_weight q).cont.mul ht).aestronglyMeasurable
    · exact hb.mono fun t ht => Eventually.of_forall ht
  exact ht.mono Icc_subset_Ici_self

theorem trace (h : InitialControl f) (ψ : Density) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ContinuousWithinAt (fun t => ∫ v, ψ v * f t v) (Ici 0) 0 := by
  obtain ⟨A,hA,hb⟩ := h.domination le_rfl
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hA.const_mul C) ?_
  · exact h.continuous.mono fun t ht => (hd.continuous.mul ht).aestronglyMeasurable
  · filter_upwards [hb] with t ht
    apply Eventually.of_forall
    intro v
    have hv := ht v
    rw [Real.rpow_zero,one_mul] at hv
    rw [norm_mul]
    exact mul_le_mul (hC v) hv (norm_nonneg _) ((norm_nonneg _).trans (hC v))
  · filter_upwards [h.initial] with v hv using hv.const_mul _

private lemma entropy_dom {v : V} {x C : ℝ} (hx : 0 < x) (hC : x ≤ C) :
    ‖x * Real.log (x / gauss v)‖ ≤ gauss v +
      (|Real.log C| + |Real.log ((2*Real.pi)^(-(3:ℝ)/2))| + 1) * (bracket v ^ (2:ℝ) * x) := by
  have hg := Sobolev.gauss_pos v
  have hp := InitApprox.bracket_pos v
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have hl := mul_le_mul_of_nonneg_left
      (Real.self_sub_one_le_mul_log (div_nonneg hx.le hg.le)) hg.le
    rw [mul_sub,mul_div_cancel₀ _ hg.ne',mul_one,← mul_assoc, mul_div_cancel₀ _ hg.ne'] at hl
    have hn : 0 ≤ (|Real.log C| + |Real.log ((2*Real.pi)^(-(3:ℝ)/2))| + 1) *
        (bracket v ^ (2:ℝ) * x) := by positivity
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_left hg.le)
    rw [Real.log_div hx.ne' hg.ne',Real.rpow_two,bracket, Real.sq_sqrt (by positivity),
      mul_comm x, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hx.le
    rw [gauss, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have hl := (Real.log_le_log hx hC).trans (le_abs_self _)
    have ha := neg_le_abs (Real.log ((2*Real.pi)^(-(3:ℝ)/2)))
    nlinarith only [hl,ha,sq_nonneg ‖v‖,mul_nonneg (sq_nonneg ‖v‖)
      (add_nonneg (abs_nonneg (Real.log C)) (abs_nonneg (Real.log ((2*Real.pi)^(-(3:ℝ)/2)))))]

theorem entropy (h : InitialControl f) :
    ContinuousWithinAt (fun t => Fisher.entropy (f t)) (Ici 0) 0 := by
  obtain ⟨A,hA,hb⟩ := h.domination (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨C,hC⟩ := h.bounded 0 le_rfl
  have hg : Integrable gauss := .of_integral_ne_zero (by rw [Sobolev.gauss_mass]; norm_num)
  let K := |Real.log C| + |Real.log ((2*Real.pi)^(-(3:ℝ)/2))| + 1
  have hK : 0 ≤ K := by unfold K; positivity
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hg.add (hA.const_mul K)) ?_
  · exact h.continuous.mono fun _ ht => (InitApprox.continuous_entropyDensity ht).aestronglyMeasurable
  · filter_upwards [hb,hC,h.positive] with t ht hu hp
    refine Eventually.of_forall fun v => (entropy_dom (v := v) (hp v)
      (show f t v ≤ C by simpa using hu v)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ht v)) hK)
  · filter_upwards [h.initial] with v hv using ((InitApprox.continuous_entropy_at v).tendsto _).comp hv

end InitialControl

end Fisher
