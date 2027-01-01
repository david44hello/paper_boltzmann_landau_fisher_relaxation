-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauPassKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.LandauPass
open Fisher.LandauTail Fisher.LandauMoment

variable {ψ g : Density} {B γ L : ℝ} {ρ : ℝ → ℝ}

/-- The radial derivative drops out because the velocity field is
tangent to the spheres about the other particle. -/
lemma weighted_integral (h : Test ψ B) (hρ : Multiplier ρ L) (hg : Rapid g)
    (hi : Integrable (divergenceTerm ψ ρ g) pairs) :
    (∫ p, weightedTerm ψ ρ g p ∂pairs) = ∫ p, divergenceTerm ψ ρ g p ∂pairs := by
  have ht := transportTerm_integrable h hρ hg
  have he : (∫ p, transportTerm ψ ρ g p ∂pairs) = -(∫ p, divergenceTerm ψ ρ g p ∂pairs) := by
    rw [integral_prod_symm _ ht, integral_prod_symm _ hi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ht.prod_left_ae, hi.prod_left_ae] with w hw hw'
    have hd : divV (driftField ψ ρ g w) =
        fun v => divergenceTerm ψ ρ g (v,w) + transportTerm ψ ρ g (v,w) :=
      funext fun v => drift_div h hρ hg v w
    have hz := div_integral_zero (drift_diff h hρ hg w)
      (by rw [hd]; exact hw'.add hw) (drift_integrable h hρ hg w)
    rw [hd, integral_add hw' hw, add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz
  unfold weightedTerm
  rw [integral_const_mul, integral_add ht (show Integrable
    (fun p : V × V => transportTerm ψ ρ g p.swap) pairs from ht.swap),
    integral_prod_swap, he]
  ring

/-- A smooth cutoff in squared separation, vanishing near zero for every
exponent, including the most singular ones. -/
def cutoff (n : ℕ) (p : V × V) : ℝ := exterior 0 n (‖p.1 - p.2‖^2)

def multiplier (γ : ℝ) (n : ℕ) (t : ℝ) : ℝ := exterior 0 n t * t^(γ/2)

lemma multiplier_bound (hγ : γ ≤ 0) (n : ℕ) :
    Multiplier (multiplier γ n) (((n:ℝ)+2)⁻¹ ^ (γ/2)) := by
  constructor
  · intro t
    by_cases ht : t = 0
    · subst t
      have ha : argument 0 n 0 < 0 := by norm_num [argument]
      have he : multiplier γ n =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
        filter_upwards [(argument_diff 0 n).continuous.continuousAt.eventually (gt_mem_nhds ha)]
          with x hx
        exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hx.le) _
      exact (differentiableAt_const _).congr_of_eventuallyEq he
    exact ((step_diff.comp (argument_diff 0 n)) t).mul
      (differentiableAt_id.rpow_const (Or.inl ht))
  · intro t ht
    have hs := Real.smoothTransition.nonneg (argument 0 n t)
    unfold multiplier exterior
    rw [abs_of_nonneg (by positivity)]
    rcases le_or_gt (argument 0 n t) 0 with h|h
    · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
      positivity
    have hn : 0 < (n:ℝ) + 2 := by positivity
    have hl : ((n:ℝ)+2)⁻¹ ≤ t := by
      simp only [argument, show ¬(0:ℝ) < -2 by norm_num, ↓reduceIte] at h
      rw [inv_le_iff_one_le_mul₀' hn]
      linarith
    exact (mul_le_of_le_one_left (Real.rpow_nonneg ht _) (Real.smoothTransition.le_one _)).trans
      (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hn) hl (by linarith))

lemma cutoff_weak (ψ g : Density) (γ : ℝ) (n : ℕ) (p : V × V) :
    weightedTerm ψ (multiplier γ n) g p = cutoff n p * weakTerm ψ γ g p := by
  rcases p with ⟨v,w⟩
  rw [weighted_eq]
  by_cases he : v = w
  · subst w
    simp [weakTerm]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  simp only [weakTerm, flux, real_inner_smul_right, cutoff, multiplier, ← norm_pow_half]
  rw [Real.rpow_add hp, Real.rpow_two]
  ring

lemma cutoff_divergence (ψ g : Density) (γ : ℝ) (n : ℕ) (p : V × V) :
    divergenceTerm ψ (multiplier γ n) g p = cutoff n p * integrand ψ γ g p := by
  simp only [divergenceTerm, rad, multiplier, cutoff, integrand, increment, ← norm_pow_half]
  ring

lemma cutoff_measurable (n : ℕ) : Measurable (cutoff n) := by
  have h : Continuous (exterior 0 n) :=
    (step_diff.comp (argument_diff 0 n)).continuous
  exact h.measurable.comp (show Measurable (fun p : V × V => ‖p.1 - p.2‖^2) by fun_prop)

lemma cutoff_dominate (n : ℕ) (p : V × V) (x : ℝ) : ‖cutoff n p * x‖ ≤ ‖x‖ := by
  have hp : 0 ≤ cutoff n p := Real.smoothTransition.nonneg _
  rw [norm_mul, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

lemma integral_cutoff {H : V × V → ℝ} (hi : Integrable H pairs) :
    Tendsto (fun n => ∫ p, cutoff n p * H p ∂pairs) atTop (𝓝 (∫ p, H p ∂pairs)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => ‖H p‖)
    (fun n => (cutoff_measurable n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm (fun n => .of_forall fun p => cutoff_dominate _ _ _) ?_
  have ha : ∀ᵐ p ∂pairs, 0 < ‖p.1 - p.2‖ := by
    rw [show pairs = (volume : Measure (V × V)) from (Measure.volume_eq_prod V V).symm]
    exact PairLimit.ae_relative_speed_pos
  filter_upwards [ha] with p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [exterior_outside (γ := 0) hp (by norm_num)] with n hn
  rw [cutoff, hn, one_mul]

/-- Integration by parts on the whole product space. In particular there
is no unaccounted boundary contribution at the Coulomb diagonal. -/
theorem collision_eq_rough (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hg : Rapid g) (hi : Integrable (integrand ψ γ g) pairs) :
    collision ψ γ g = roughCollision ψ γ g := by
  have hw := (weak_integral h hg hγ.1).1
  refine tendsto_nhds_unique (integral_cutoff hw) ((integral_cutoff hi).congr fun n => ?_)
  have hi' : Integrable (divergenceTerm ψ (multiplier γ n) g) pairs := by
    simp_rw [show divergenceTerm ψ (multiplier γ n) g =
      (fun p => cutoff n p * integrand ψ γ g p) from funext (cutoff_divergence ψ g γ n)]
    exact hi.mono ((cutoff_measurable n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall fun p => cutoff_dominate _ _ _)
  simpa only [cutoff_weak, cutoff_divergence] using
    (weighted_integral h (multiplier_bound hγ.2 n) hg hi').symm

end Fisher.LandauPass
