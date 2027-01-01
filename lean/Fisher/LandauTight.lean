-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.RateLimit
public import Fisher.LandauTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo LandauTail

variable {γ T H a : ℝ} {g : Density} {F : ℕ → Flow} {f : Flow}

/-- The collision test used for the Landau equation. -/
def landauPairing (γ : ℝ) (f : Flow) (ψ : Density) (t : ℝ) := collision ψ γ (f t)

theorem landau_pairing_estimate (hγ : γ ∈ Icc (-3:ℝ) 0) (hT : 0 < T)
    (h : SmoothLandau γ T H f) (h₀ : EnergyTrace T f) :
    PairingEstimate f T (578 * embeddingConstant) (landauD γ f) (landauPairing γ f) := by
  have ht : T ∈ Ioc 0 T := ⟨hT,le_rfl⟩
  refine ⟨fun _ hd hc => collision_ae_measurable (h4_test hd hc) hγ h.classical h.decay,?_,?_⟩
  · intro ψ hd hc
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hti
    have hb := (time_test (h4_test hd hc) hγ h.classical h.decay h.normalized hti).2
    rwa [← mul_assoc (578:ℝ)] at hb
  · intro ψ hd hc u v hu huv hv
    exact (time_increment (h4_test hd hc) hd hγ h.classical h.decay h.normalized h₀
      (h.entropy.dissipation _ ht) (h.entropy_budget ht) hu huv hv).1

/-- Uniform tightness of the energy at the Maxwell Landau endpoint.
Only convergence in the second moment norm at time zero is used. -/
theorem landau_tight_two (hT : 0 < T) (ha : 0 < a)
    (h : ∀ n, SmoothLandau 0 T H (F n))
    (h₀ : ∀ n, EnergyTrace T (F n))
    (hi : InitApprox.Approximation g (fun n => F n 0)) :
    TightEnergy (fun n (t : Icc a T) => F n t) := by
  have hn := fun n => (h n).normalized
  obtain ⟨C,hC,hr⟩ := dyadic_recursion
  obtain ⟨hm,hbd,hs⟩ := hr hT (fun n => (h n).classical) hn (fun n => (h n).decay) h₀
  have he : Integrable (fun v => ‖v‖^(2:ℝ) * g v) := by
    simp only [Real.rpow_two]
    exact energy_int hi.normalized
  have hlim := (hi.homogeneous (by norm_num : (0:ℝ) ≤ 2) he).2.1
  simp only [Real.rpow_two] at hlim
  have hstart := dyadic_initial hT.le hn hi.normalized hlim
  intro ε hε
  obtain ⟨m,hsmall⟩ := (energy_recursion hC.le hT (dyadic T F) hm hbd hstart hs ε hε).exists
  refine ⟨2^m + 1, by positivity, ?_⟩
  intro n t
  have ht : (t:ℝ) ∈ Icc 0 T := ⟨ha.le.trans t.property.1,t.property.2⟩
  have hn' := hn n _ ht
  have htail : tail (2^m) (F n t) ≤ ε :=
    (tail_le_supremum hn n (2^m) ht).trans (hsmall t ht).le
  rw [tail_eq_integral] at htail
  refine le_trans (setIntegral_mono_set (energy_int hn').integrableOn ?_ ?_) htail
  · filter_upwards [ae_restrict_of_ae hn'.nonneg] with v hv
    exact mul_nonneg (sq_nonneg _) hv
  · filter_upwards with v hv
    simp only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] at hv
    exact (lt_add_one _).trans_le hv

end Fisher
