-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauEvolution
public import Fisher.InitialControl

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo InitApprox

variable {γ H q T : ℝ} {f : Flow} {g : Density} {F : ℕ → Flow}

theorem GaussianLandau.control (h : GaussianLandau γ f) (hg : Prepared (f 0)) :
    InitialControl f := by
  have ht : ∀ᶠ t in 𝓝[≥] (0:ℝ), t ∈ Icc (0:ℝ) 1 :=
    Icc_mem_nhdsGE zero_lt_one
  have hd : ∀ᶠ t in 𝓝[≥] (0:ℝ), Continuous (f t) ∧ ∀ v, 0 < f t v := by
    filter_upwards [ht] with t hu
    rcases hu.1.eq_or_lt with rfl|hp
    · exact ⟨hg.smooth.continuous,hg.positive⟩
    have hc := h.classical 1 zero_lt_one
    exact ⟨(hc.smooth t ⟨hp,hu.2⟩).continuous,hc.positive t ⟨hp,hu.2⟩⟩
  refine ⟨h.trace,hd.mono (fun _ => And.left),hd.mono (fun _ => And.right),?_⟩
  intro q hq
  obtain ⟨a,ha,C,hC,hu⟩ := h.upper 1 zero_lt_one
  rcases hq.eq_or_lt with rfl|hqp
  · refine ⟨C,?_⟩
    filter_upwards [ht] with t hti
    intro v
    have hv := bracket_pos v
    rw [Real.rpow_zero,one_mul]
    exact (hu t hti v).trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  refine ⟨(q / (Real.exp 1 * a * 2)) ^ (q / 2) * C,?_⟩
  filter_upwards [ht,hd] with t hti htd
  intro v
  have hp := power_exp hqp ha (by norm_num : (0:ℝ) < 2) (bracket_pos v).le
  refine (mul_le_mul hp (hu t hti v) (htd.2 v).le (by positivity)).trans ?_
  rw [Real.exp_neg]
  field_simp
  exact le_rfl

theorem EntropyLaw.raise {D : ℝ → ℝ} {H' : ℝ} (h : EntropyLaw f T H D)
    (hh : H ≤ H') : EntropyLaw f T H' D :=
  ⟨h.finite,h.initial.trans hh,h.dissipation,h.nonneg,h.bound⟩

theorem LandauTheory.approximate (h : LandauTheory) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hn : Normalized g) (hi : Integrable (fun v => g v * Real.log (g v / gauss v)))
    (hh : Fisher.entropy g ≤ H) : ∃ F : ℕ → Flow,
      Approximation g (fun n => F n 0) ∧ ∀ n, GlobalLandau γ (H+1) (F n) := by
  obtain ⟨U,ha,hu⟩ := uniform_initial hn hi hh
  choose F hF hc using fun n => h.cauchy γ hγ (U n) (ha.prepared n).normalized
    (ha.prepared n).smooth (ha.prepared n).lower (ha.prepared n).upper
  refine ⟨F,by simp_rw [hF]; exact ha,?_⟩
  intro n
  have hz := (hc n).control (by rw [hF]; exact ha.prepared n)
  refine ⟨?_,hz.trace,fun _ _ _ hq _ => hz.moment (by linarith)⟩
  intro T hT
  have hr := h.regularity γ hγ _ (hc n) T hT
  exact ⟨(hc n).classical T hT,hr,(hc n).measurable,fun t ht => (hc n).normalized _ ht.1,
    (h.entropy γ hγ _ (hc n) hz.entropy T hT hr).raise (by rw [hF]; exact hu n)⟩

end Fisher
