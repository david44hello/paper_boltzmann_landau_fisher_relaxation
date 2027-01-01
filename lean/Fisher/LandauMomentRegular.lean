-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.LandauMomentControl
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

theorem weight_bound {g : Density} {a C : ℝ} {m : ℕ} (v : V)
    (hm : 2*(a+2) ≤ (m:ℝ)) (hc : bracket v ^ m * ‖g v‖ ≤ C) :
    ‖W g a v‖ ≤ s v ^ (-(4:ℝ)/2) * C := by
  have hx := s_pos v
  have hb : 1 ≤ bracket v := by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h₁ : s v^(a+2) * ‖g v‖ ≤ C := by
    rw [← bracket_pow]
    refine le_trans ?_ hc
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb hm) (norm_nonneg _)
  unfold W
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [← mul_assoc, ← Real.rpow_add hx, show -(4:ℝ)/2 + (a+2) = a by ring]

theorem weights_of_decay {g : Density} (hg : Continuous g)
    (hd : ∀ m : ℕ, ∃ C, ∀ v, bracket v ^ m * ‖g v‖ ≤ C) : FiniteWeights g := by
  intro a
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(a+2))
  obtain ⟨C,hC⟩ := hd m
  have hint : Integrable (fun v : V => s v ^ (-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  refine (hint.mul_const C).mono' ?_ (ae_of_all _ ?_)
  · exact (show Measurable (fun v : V => s v ^ a) by unfold s; fun_prop).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  intro v
  exact weight_bound v hm (hC v)

theorem finiteWeights_of_strips {T γ t : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : DecayOnStrips T f 0) (ht : t ∈ Ioo 0 T) : FiniteWeights (f t) := by
  refine weights_of_decay (hc.smooth t ⟨ht.1,ht.2.le⟩).continuous (fun m => ?_)
  obtain ⟨C,hC⟩ := hd t t ht.1 le_rfl ht.2.le m
  exact ⟨C, fun v => by simpa only [norm_iteratedFDeriv_zero] using hC t ⟨le_rfl, le_rfl⟩ v⟩

theorem regularCost_pos {k : ℝ} (hk : 1 < k) (γ : ℝ) : 0 < regularCost k γ :=
  cost_pos _ (loss_pos hk γ) (mul_pos (by norm_num) (gain_pos hk γ))

end Fisher.LandauMoment
