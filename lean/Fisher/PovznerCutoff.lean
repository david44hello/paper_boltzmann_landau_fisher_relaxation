-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerSphere

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

variable {b : Kernel} {k γ : ℝ} {f : Density}

lemma turn_shift (g : ℝ → ℝ) (hp : Function.Periodic g (2*Real.pi)) (a : ℝ) :
    (∫ θ, g (θ + a) ∂turn) = ∫ θ, g θ ∂turn := by
  have h := hp.intervalIntegral_add_eq a 0
  rw [zero_add] at h
  rw [turn, integral_smul_measure, integral_smul_measure,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_comp_add_right,
    zero_add, add_comm (2*Real.pi), h]

lemma ray_antipode (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) :
    ray v w (-c) θ = -ray v w c (θ+Real.pi) := by
  apply Subtype.ext
  change _ = -(ray v w c (θ+Real.pi):V)
  simp only [ray, dite_eq_left hc, dite_eq_left (show |-c| ≤ 1 by rwa [abs_neg]),
    direction, Frame.point, Real.cos_add_pi, Real.sin_add_pi, neg_sq]
  module

lemma circle_even (v w : V) (k c : ℝ) (hc : |c| ≤ 1) :
    (∫ ω, changePower k v w ω ∂circle v w (-c)) =
      ∫ ω, changePower k v w ω ∂circle v w c := by
  let g := fun θ => changePower k v w (ray v w c θ)
  have hp : Function.Periodic g (2*Real.pi) := by
    intro θ
    have h : ray v w c (θ+2*Real.pi) = ray v w c θ := by
      apply Subtype.ext
      simp only [ray, dite_eq_left hc, direction, Frame.point, Real.cos_add_two_pi,
        Real.sin_add_two_pi]
    exact congrArg (changePower k v w) h
  have he : (fun θ => changePower k v w (ray v w (-c) θ)) = fun θ => g (θ + Real.pi) := by
    funext θ
    have h := ray_antipode v w hc θ
    simp only [h, g, changePower, neg_neg, add_comm (s (post v w (-_)) ^ k)]
  rw [circle, circle, integral_map (ray_measurable v w (-c)).aemeasurable
      (continuous_changePower k v w).aestronglyMeasurable,
    integral_map (ray_measurable v w c).aemeasurable
      (continuous_changePower k v w).aestronglyMeasurable, he]
  exact turn_shift g hp _

lemma symmetric_kernel (hb : AngularKernel b) : AngularKernel (symm b) := by
  have h := hb.1
  unfold Kernel at b
  refine ⟨by unfold symm; fun_prop, ?_, ?_⟩
  · intro c hc
    have hc' : -c ∈ Icc (-1:ℝ) 1 := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hc)
    exact div_nonneg (add_nonneg (hb.2.1 c hc) (hb.2.1 (-c) hc')) (by norm_num)
  · have hh := (reflected_integral hb.2.2).1
    refine ((hb.2.2.integrable.add hh.integrable).div_const 2).congr ?_
    filter_upwards with c
    simp only [Pi.add_apply, symm]
    ring

theorem angular_symm (hk : 1 < k) (hb : AngularKernel b) (v w : V) :
    angular circle k (symm b) v w = angular circle k b v w := by
  let g := fun c => b c * ∫ ω, changePower k v w ω ∂circle v w c
  have hi : IntegrableOn g (Icc (-1:ℝ) 1) := ((circle_polar k).data hk hb v w).2
  obtain ⟨hj,he⟩ := reflected_integral hi
  have h : (∫ c in Icc (-1:ℝ) 1, symm b c * ∫ ω, changePower k v w ω ∂circle v w c) =
      ∫ c in Icc (-1:ℝ) 1, (g c + g (-c))/2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    simp only [symm, g, circle_even v w k c (abs_le.mpr hc)]
    ring
  rw [angular, h, integral_div, integral_add hi hj, he]
  change _ = (∫ c in Icc (-1:ℝ) 1, g c) / 2
  ring

lemma bounded_nonneg (hb : AngularKernel b) (j : ℕ) {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    0 ≤ boundedSymm b j c :=
  le_min ((symmetric_kernel hb).2.1 c hc) (Nat.cast_nonneg _)

lemma truncated (hb : AngularKernel b) (j : ℕ) :
    AngularKernel (boundedSymm b j) ∧ 0 ≤ B₂ (boundedSymm b j) ∧ B₂ (boundedSymm b j) ≤ B₂ b := by
  have hm : Measurable (boundedSymm b j) := (symmetric_kernel hb).1.min measurable_const
  have h : ∀ᵐ c ∂volume.restrict (Icc (-1:ℝ) 1),
      0 ≤ (1-c^2)*boundedSymm b j c ∧ (1-c^2)*boundedSymm b j c ≤ (1-c^2)*symm b c := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    have h₂ : 0 ≤ 1-c^2 := by nlinarith [sq_le_sq' hc.1 hc.2]
    exact ⟨mul_nonneg h₂ (bounded_nonneg hb j hc), mul_le_mul_of_nonneg_left (min_le_left _ _) h₂⟩
  have hi := (symmetric_kernel hb).2.2.integrable
  have hj : IntegrableOn (fun c => (1-c^2)*boundedSymm b j c) (Icc (-1:ℝ) 1) := by
    refine Integrable.mono' hi (((measurable_const.sub (measurable_id.pow_const 2)).mul
      hm).aestronglyMeasurable) ?_
    filter_upwards [h] with c hc
    rw [Real.norm_of_nonneg hc.1]
    exact hc.2
  refine ⟨⟨hm,fun _ hc => bounded_nonneg hb j hc,hj⟩,
    div_nonneg (integral_nonneg_of_ae (h.mono fun _ hc => hc.1)) (by norm_num), ?_⟩
  exact (div_le_div_of_nonneg_right (integral_mono_ae hj hi (h.mono fun _ hc => hc.2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (symm_second_moment hb)

lemma bounded_limit (b : Kernel) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, boundedSymm b n c = symm b c := by
  obtain ⟨N,hN⟩ := exists_nat_ge (symm b c)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact min_eq_left (hN.trans (by exact_mod_cast hn))

theorem angular_limit (hk : 1 < k) (hb : AngularKernel b) (v w : V) :
    Tendsto (fun n => angular circle k (boundedSymm b n) v w) atTop
      (𝓝 (angular circle k b v w)) := by
  rw [← angular_symm hk hb v w]
  unfold angular
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((circle_polar k).data hk (truncated hb n).1 v w).2.integrable.aestronglyMeasurable)
    ((symmetric_kernel hb).2.2.integrable.mul_const (majorant k v w)) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc, angle_dominated hk
      (truncated hb n).1 (circle_polar k) v w] with c hc hh
    have hs : 0 ≤ 1-c^2 := by nlinarith [sq_le_sq' hc.1 hc.2]
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_left _ _) hs) (majorant_pos _ _ _))
  · filter_upwards with c
    exact tendsto_const_nhds.congr' ((bounded_limit b c).mono fun n he => by simp [he])

theorem far_limit (hk : 1 < k) (hb : AngularKernel b) (hf : ∀ v, 0 < f v)
    (hm : Measurable f) (ht : FiniteMoment (majorPower k γ) f) :
    Tendsto (fun n => farRate circle k γ (boundedSymm b n) f) atTop
      (𝓝 (farRate circle k γ b f)) := by
  unfold FiniteMoment at ht
  have hi := (ht.mul_prod ht).const_mul (B₂ b * k^2 * radialCoeff k γ * 2 ^ majorPower k γ)
  unfold farRate
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence _ (fun n => Measurable.aestronglyMeasurable
    ((measurable_far (truncated hb n).1 (circle_polar k) γ).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))) hi ?_ ?_
  · intro n
    filter_upwards with p
    have hp := mul_pos (hf p.1) (hf p.2)
    have hv := s_pos p.1
    have hw := s_pos p.2
    have hr := radialCoeff_pos (γ := γ) hk
    obtain ⟨h₁,h₂,h₃⟩ := truncated hb n
    rw [pairRate, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right
      (far_abs hk h₁ h₂ (circle_polar k) γ p.1 p.2) hp.le).trans ?_
    refine le_trans ?_ (le_of_eq (show (B₂ b * k^2 * radialCoeff k γ * 2 ^ majorPower k γ) *
        (s p.1 ^ majorPower k γ * s p.2 ^ majorPower k γ) * (f p.1 * f p.2) = _ by ring))
    gcongr
  · filter_upwards with p
    unfold pairRate far
    split
    · exact (tendsto_const_nhds.mul (angular_limit hk hb p.1 p.2)).mul_const _
    · exact tendsto_const_nhds

lemma symm_bounded (b : Kernel) (n : ℕ) (c : ℝ) :
    symm (boundedSymm b n) c = boundedSymm b n c := by
  have he : boundedSymm b n (-c) = boundedSymm b n c := by
    simp only [boundedSymm, symm, neg_neg, add_comm (b (-c))]
  rw [symm, he]
  ring

theorem near_limit (hb : AngularKernel b) (hm : Measurable f)
    (hi : Integrable (nearIntegrand k γ b f) eventMeasure) :
    Tendsto (fun n => nearRate k γ (boundedSymm b n) f) atTop (𝓝 (nearRate k γ b f)) := by
  unfold nearRate
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (near_measurable (truncated hb n).1 hm k γ).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with e
    have h : 0 ≤ boundedSymm b n (angle e.1.1 e.1.2 e.2) :=
      le_min (symm_nonneg hb _ _ _) (Nat.cast_nonneg _)
    simp only [nearIntegrand, nearSection, crossSection, symm_bounded]
    split
    · simp only [norm_mul, Real.norm_of_nonneg h,
        Real.norm_of_nonneg (symm_nonneg hb _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)) (by positivity)
    · exact le_rfl
  · filter_upwards with e
    apply tendsto_const_nhds.congr'
    filter_upwards [bounded_limit b (angle e.1.1 e.1.2 e.2)] with n h
    simp only [nearIntegrand, nearSection, crossSection, symm_bounded, h]

end Fisher.Povzner
