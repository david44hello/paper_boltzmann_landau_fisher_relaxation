-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannRates
public import Fisher.MomentShift
public import Fisher.TailCompact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {f : Flow} {T q t d a γ C c s H : ℝ} {b : Kernel}

/-- Monotonicity allows the diagonal sequence to be chosen using only
the top moment. There is no need to take a supremum of growth constants. -/
theorem FiniteFlow.weight_mono (hf : FiniteFlow f T) (ht : t ∈ Ioc 0 T)
    {p : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    weightMoment p (f t) ≤ weightMoment q (f t) := by
  apply integral_mono_ae (hf.weight ht hp) (hf.weight ht (hp.trans hpq))
  filter_upwards [(hf.normalized t ht).nonneg] with v hv
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one _) hpq) hv

theorem FiniteFlow.gap (hf : FiniteFlow f T) (ht : t ∈ Ioc 0 T)
    (hd : 0 ≤ d) (hq : 1 ≤ q-d) :
    weightMoment q (f t) - weightMoment (q-d) (f t) ≤ d * weightMoment (q+1) (f t) := by
  unfold weightMoment
  rw [← integral_sub (hf.weight ht (by linarith : 1 ≤ q)) (hf.weight ht hq),← integral_const_mul]
  apply integral_mono_ae ((hf.weight ht (by linarith : 1 ≤ q)).sub (hf.weight ht hq))
    ((hf.weight ht (by linarith : 1 ≤ q+1)).const_mul d)
  filter_upwards [(hf.normalized t ht).nonneg] with v hv
  simpa only [Pi.sub_apply,sub_mul,mul_assoc] using mul_le_mul_of_nonneg_right
    (exponent_gap (q := q) (bracket_ge_one v) hd) hv

theorem FiniteFlow.raise (hf : FiniteFlow f T) (ht : t ∈ Ioc 0 T)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hq : 1 ≤ q) :
    moment (q+a) (f t) ≤ weightMoment q (f t) + a * weightMoment (q+1) (f t) := by
  apply (hf.raw_le_weight ht (by linarith : 1 ≤ q+a) le_rfl).trans
  unfold weightMoment
  rw [← integral_const_mul,← integral_add]
  case hf => exact hf.weight ht hq
  case hg => exact (hf.weight ht (by linarith : 1 ≤ q+1)).const_mul a
  apply integral_mono_ae (hf.weight ht (by linarith : 1 ≤ q+a))
    ((hf.weight ht hq).add ((hf.weight ht (by linarith : 1 ≤ q+1)).const_mul a))
  filter_upwards [(hf.normalized t ht).nonneg] with v hv
  simpa only [Pi.add_apply,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right
    (exponent_raise (q := q) (bracket_ge_one v) ha ha') hv

/-- Uniform damping as the kinetic exponent approaches zero from below.
The order q is arbitrary, and the error is controlled by one higher moment. -/
theorem maxwell_barrier (hq : 2 < q) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {b : Kernel} {d T H ε : ℝ} {f : Flow}, 0 ≤ d → d ≤ 1 →
      (Collision.boltzmann b).allowed (-d) → SmoothBoltzmann b (-d) T H f →
      MomentAtZero f T q → 0 ≤ ε →
      (∀ t ∈ Ioc 0 T, d * weightMoment (q+1) (f t) ≤ ε) →
      ∀ t ∈ Ioc 0 T, weightMoment q (f t) ≤ weightMoment q (f 0) + C/c + ε := by
  obtain ⟨A,B,hA,hB,h⟩ := Povzner.moderate_uniform hq
  refine ⟨A,B,hA,hB,?_⟩
  intro b d T H ε f hd hd' ha hf h0 he hM t ht
  have h₂ : 0 < B₂ b := ha.2.2.2
  have hde := h (by linarith : -2 ≤ -d) (neg_nonpos.mpr hd) ha hf.classical hf.decay hf.interior
  have hm := weight_nonneg (hf.start (ht.1.le.trans ht.2)) q
  have hg : 0 ≤ A + B*ε := by positivity
  rw [add_assoc,show A/B + ε = (A + B*ε)/B by field_simp]
  apply hard_barrier ht.1 hB hg h₂ ((hf.weight_continuous h0).mono
    (Icc_subset_Icc_right ht.2)) hm
  intro r hr
  have hr' : r ∈ Ioc 0 T := ⟨hr.1,hr.2.le.trans ht.2⟩
  obtain ⟨y,hy,hy'⟩ := hde r ⟨hr.1,hr.2.trans_le ht.2⟩
  have hgap := (hf.strip.toFiniteFlow.gap hr' hd (by linarith : 1 ≤ q-d)).trans (hM r hr')
  rw [sub_eq_add_neg q d] at hgap
  refine ⟨y,hy,?_⟩
  linarith only [hy',mul_le_mul_of_nonneg_left hgap (mul_pos hB h₂).le]

theorem maxwell_upper {ε : ℝ} (h : FiniteFlow f T) (ht : t ∈ Ioc 0 T)
    (hq : 2 < q) (hd : 0 ≤ d) (hs : d*(1+q) ≤ 1)
    (hm : weightMoment q (f t) ≤ weightMoment q (f 0) + C + ε)
    (hM : d*(1+q) * weightMoment (q+1) (f t) ≤ ε) :
    moment ((2-(-d))/(2/q)) (f t) ≤ weightMoment q (f 0) + C + 2*ε := by
  have hq' : 0 < q := by linarith
  have hα : 0 ≤ q/2*d := by positivity
  have he : q/2*d ≤ d*(1+q) := by nlinarith
  have hr := h.raise ht hα (he.trans hs) (by linarith : 1 ≤ q)
  rw [show (2-(-d))/(2/q) = q + q/2*d by field_simp; ring]
  have hu := mul_le_mul_of_nonneg_right he (weight_nonneg (h.normalized _ ht) (q+1))
  linarith only [hr, hm, hM, hu]

end Fisher
