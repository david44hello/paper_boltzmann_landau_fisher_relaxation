-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Universal
public import Fisher.WeightedRoot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Covariance

variable {T H γ t : ℝ} {f : Flow} {Q : Collision}

theorem DecayOnStrips.slice {k : ℕ} (h : DecayOnStrips T f k)
    (ht : t ∈ Ioc 0 T) (n : ℕ) :
    ∃ C : ℝ, ∀ v, (1 + ‖v‖)^n * ‖iteratedFDeriv ℝ k (f t) v‖ ≤ C := by
  obtain ⟨C,hC⟩ := h t t ht.1 le_rfl ht.2 n
  refine ⟨2^n * C, fun v => ?_⟩
  have hv : 1 + ‖v‖ ≤ 2 * bracket v := by
    have h₁ : 1 ≤ bracket v := by
      unfold bracket
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖v‖])
    have h₂ : ‖v‖ ≤ bracket v := by
      unfold bracket
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
    linarith
  calc
    _ ≤ (2 * bracket v)^n * ‖iteratedFDeriv ℝ k (f t) v‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC t ⟨le_rfl,le_rfl⟩ v) (by positivity)

theorem LiftRegularity.slice (h : LiftRegularity T f) (hc : Classical Q γ T f)
    (ht : t ∈ Ioc 0 T) :
    (∀ q : ℝ, 0 ≤ q → Integrable (fun v => ‖v‖ ^ q * f t v)) ∧
    MemLp (gradient (rootD (f t))) 2 volume ∧
    ∀ q : ℝ, 0 ≤ q → Integrable (fun v => ‖v‖^q * ‖gradient (rootD (f t)) v‖^2) := by
  constructor
  · intro q hq
    apply (Fisher.weight_integrable _ (hc.smooth t ht).continuous.measurable _ q hq).2
    intro n
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (h.1 0 (by decide)).slice ht n
  apply weighted_root (hc.smooth t ht) (hc.positive t ht)
  intro n
  obtain ⟨C,hC⟩ := (h.1 1 (by decide)).slice ht n
  obtain ⟨D,hD⟩ := (h.1 2 (by decide)).slice ht n
  refine ⟨C+D, fun x => ?_⟩
  rw [mul_add]
  apply add_le_add
  · simpa only [gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one] using hC x
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hD x

theorem pair_integrable {g : Density} (hn : Normalized g) (hf : ContDiff ℝ ∞ g)
    (hp : ∀ v, 0 < g v) (hm : MemLp (gradient (rootD g)) 2 volume)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * g v))
    (hw : Integrable (fun v => ‖v‖ ^ 2 * ‖gradient (rootD g) v‖ ^ 2)) :
    PairIntegrable g := by
  have hd := dissipation_finite hn (classical_root hf hp hm) h₄ hw
  rw [dissipation_density hn, score_eq (hf.differentiable (by simp)) hp] at hd
  have hm' := hf.continuous.measurable
  have hi := (Holder.measurable_pairScoreSq g).mul
    ((hm'.comp measurable_fst).mul (hm'.comp measurable_snd))
  refine (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (mul_nonneg (hp z.1).le (hp z.2).le))).mp ?_
  intro he
  apply hd
  rw [show (∫⁻ p : V × V, ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2) *
        ENNReal.ofReal (‖cross (p.1 - p.2) (gradient (logD g) p.1 - gradient (logD g) p.2)‖ ^ 2)
          ∂(volume.prod volume)) = ⊤ from ?_, ENNReal.top_div_of_ne_top (by norm_num)]
  rw [← he]
  apply lintegral_congr
  intro z
  change _ = ENNReal.ofReal (Holder.pairScoreSq g z * (g z.1 * g z.2))
  rw [mul_comm (Holder.pairScoreSq g z), ENNReal.ofReal_mul (mul_nonneg (hp _).le (hp _).le),
    ENNReal.ofReal_mul (hp _).le]
  rfl

/-- All spatial integrability used for lifting follows from second-order
rapid decay. We work with a measurable representative of the flow. -/
theorem strip_data (hc : Classical Q γ T f) (hr : LiftRegularity T f)
    (hmeas : Measurable (Function.uncurry f)) (hn : ∀ t ∈ Ioc 0 T, Normalized (f t))
    (he : ∀ t ∈ Ioc 0 T, entropy (f t) ≤ H) : StripData f T H := by
  refine ⟨⟨hmeas,hn,fun t ht q hq =>
    (hr.slice hc ht).1 q (zero_le_one.trans hq)⟩, fun t ht => (hr.slice hc ht).2.1, ?_, he⟩
  intro t ht
  obtain ⟨hi,hg,hw⟩ := hr.slice hc ht
  apply pair_integrable (hn t ht) (hc.smooth t ht) (hc.positive t ht) hg
  · simpa using hi 4 (by norm_num)
  · simpa using hw 2 (by norm_num)

end Fisher
