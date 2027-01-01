-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerTaylor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open scoped ContDiff

def step (v w : V) (σ : Sphere) := post v w σ - v

lemma step_eq (v w : V) (σ : Sphere) :
    step v w σ = (‖v-w‖/2) • ((σ:V) - (axis v w:V)) := by
  rw [step, post, smul_sub, show ‖v-w‖/2 = 1/2 * ‖v-w‖ by ring, mul_smul, mul_smul,
    axis_relative]
  module

lemma step_sq (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) :
    ‖step v w (ray v w c θ)‖^2 = (1-c)*‖v-w‖^2/2 := by
  have he : ⟪(ray v w c θ:V),(axis v w:V)⟫ = c := by
    rw [real_inner_comm]
    simp only [ray, dite_eq_left hc, direction, inner_add_right, real_inner_smul_right,
      Frame.point_orthogonal, real_inner_self_eq_norm_sq, sphere_unit]
    ring
  rw [step_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, he,
    sphere_unit, sphere_unit]
  ring

lemma step_pair (v w : V) {c : ℝ} (hc : |c| ≤ 1) (θ : ℝ) :
    step v w (ray v w c θ) + step v w (ray v w c (θ+Real.pi)) = (c-1) • (v-w) := by
  rw [step_eq, step_eq]
  simp only [ray, dite_eq_left hc, direction, Frame.point, Real.cos_add_pi, Real.sin_add_pi]
  calc
    _ = (c-1) • (‖v-w‖ • (axis v w:V)) := by module
    _ = _ := by rw [axis_relative]

lemma segment_energy (v w : V) (σ : Sphere) (t : ℝ) :
    s (v+t • step v w σ) + s (w+t • (-step v w σ)) =
      s v + s w - 2*t*(1-t)*‖step v w σ‖^2 := by
  have h₁ : v + step v w σ = post v w σ := by rw [step]; module
  have h₂ : w - step v w σ = post v w (-σ) := by
    have h := (post_conserves v w σ).1
    calc
      _ = v + w - post v w σ := by unfold step; module
      _ = _ := by rw [← h]; module
  have h := post_sum v w σ
  rw [← h₁, ← h₂] at h
  simp only [s, smul_neg, ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at h ⊢
  linarith only [congrArg (fun a => t*a) h]

lemma segment_lower (v w : V) {c : ℝ} (hc : |c| ≤ 1) (hc' : 0 ≤ c)
    (θ t : ℝ) :
    s v + s w ≤ 4 * (s (v+t • step v w (ray v w c θ)) *
      s (w+t • (-step v w (ray v w c θ)))) := by
  have h : ‖step v w (ray v w c θ)‖^2 ≤ s v + s w := by
    rw [step_sq v w hc]
    nlinarith [dist_sq_upper v w, mul_nonneg hc' (sq_nonneg ‖v-w‖)]
  have ha := segment_energy v w (ray v w c θ) t
  have hb := mul_le_mul_of_nonneg_right
    (show 2*t*(1-t) ≤ 1/2 by nlinarith [sq_nonneg (2*t-1)])
    (sq_nonneg ‖step v w (ray v w c θ)‖)
  have he : ∀ x y, s x + s y ≤ 2*(s x*s y) :=
    fun x y => by nlinarith [one_le_s x,one_le_s y]
  linarith only [ha,hb,h,he (v+t • step v w (ray v w c θ))
    (w+t • (-step v w (ray v w c θ)))]

def pairDecay (C : ℝ) (N : ℕ) (v w : V) := C^2 * 4^N / (s v+s w)^N

lemma jet_product {u : Density} {C : ℝ} {N : ℕ} (h : ∀ x, s x ^ N * jet u x ≤ C)
    (v w x y : V) (he : s v + s w ≤ 4 * (s x * s y)) :
    jet u x * jet u y ≤ pairDecay C N v w := by
  have hs := add_pos (s_pos v) (s_pos w)
  have hx := s_pos x
  have hy := s_pos y
  have hC := (mul_nonneg (pow_nonneg hx.le N) (jet_nonneg u x)).trans (h x)
  have hh := mul_le_mul (h x) (h y) (mul_nonneg (pow_nonneg hy.le _) (jet_nonneg _ _)) hC
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he N)
    (mul_nonneg (jet_nonneg u x) (jet_nonneg u y))
  rw [mul_pow, mul_pow] at hm
  apply (le_div_iff₀ (pow_pos hs N)).mpr
  linarith only [hm, mul_le_mul_of_nonneg_left hh (show 0 ≤ (4:ℝ)^N by positivity)]

variable {u : Density} {C : ℝ} {N : ℕ} {c : ℝ}

lemma ray_remainder (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C)
    (v w : V) (hc : |c| ≤ 1) (hc' : 0 ≤ c) (θ : ℝ) :
    |jump u v w (ray v w c θ) - linearChange u v w (step v w (ray v w c θ))| ≤
      4 * pairDecay C N v w * ((1-c^2)*(s v+s w)) := by
  let σ := ray v w c θ
  have hs := add_pos (s_pos v) (s_pos w)
  have hp : 0 ≤ pairDecay C N v w := by unfold pairDecay; positivity
  have h₁ : v + step v w σ = post v w σ := by unfold step; module
  have h₂ : w - step v w σ = post v w (-σ) := by
    calc
      _ = v+w - post v w σ := by unfold step; module
      _ = _ := by rw [← (post_conserves v w σ).1]; module
  have ht := pair_taylor hu v w (step v w σ) hp
    (fun t _ => jet_product h v w _ _ (segment_lower v w hc hc' θ t))
  rw [h₁,h₂] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show σ = ray v w c θ from rfl, step_sq v w hc]
  have h₃ := le_of_abs_le hc
  have h₄ := mul_le_mul_of_nonneg_left (dist_sq_upper v w) (sub_nonneg.mpr h₃)
  have h₅ := mul_le_mul_of_nonneg_right (show 1-c ≤ 1-c^2 by nlinarith) hs.le
  linarith only [h₄,h₅]

theorem jump_cancellation_pos (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C)
    (v w : V) (hc : |c| ≤ 1) (hc' : 0 ≤ c) (θ : ℝ) :
    |jump u v w (ray v w c θ) + jump u v w (ray v w c (θ+Real.pi))| ≤
      12 * pairDecay C N v w * ((1-c^2)*(s v+s w)) := by
  have hs := add_pos (s_pos v) (s_pos w)
  have h₃ := le_of_abs_le hc
  have hp := jet_product h v w v w (by nlinarith [one_le_s v,one_le_s w])
  have hd : 0 ≤ pairDecay C N v w := by unfold pairDecay; positivity
  have hr : ‖v-w‖ ≤ 2*(s v+s w) := by
    nlinarith [dist_sq_upper v w, one_le_s v, one_le_s w, sq_nonneg (‖v-w‖-1)]
  have hm : ‖(c-1) • (v-w)‖ ≤ (1-c^2)*(2*(s v+s w)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₃)]
    exact mul_le_mul (by nlinarith) hr (norm_nonneg _) (by nlinarith)
  have ht := linearChange_abs u v w ((c-1) • (v-w))
  rw [mul_assoc 2 (jet u v)] at ht
  replace ht := ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0:ℝ) ≤ 2)) hm (norm_nonneg _) (by positivity))
  rw [← step_pair v w hc θ, ← linearChange_add, abs_le] at ht
  have h₁ := abs_le.mp (ray_remainder hu h v w hc hc' θ)
  have h₂ := abs_le.mp (ray_remainder hu h v w hc hc' (θ+Real.pi))
  rw [abs_le]
  constructor <;> linarith only [ht,h₁,h₂]

lemma jump_even (u : Density) (v w : V) (σ : Sphere) : jump u v w (-σ) = jump u v w σ := by
  rw [jump, jump, neg_neg, mul_comm (u (post v w (-σ)))]

lemma jump_cancellation (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C)
    (v w : V) (hc : |c| ≤ 1) (θ : ℝ) :
    |jump u v w (ray v w c θ) + jump u v w (ray v w c (θ+Real.pi))| ≤
      12 * pairDecay C N v w * ((1-c^2)*(s v+s w)) := by
  rcases le_total 0 c with h₁ | h₁
  · exact jump_cancellation_pos hu h v w hc h₁ θ
  have hc' : |-c| ≤ 1 := by rwa [abs_neg]
  have hh := jump_cancellation_pos hu h v w hc' (neg_nonneg.mpr h₁) (θ+Real.pi)
  have he (t : ℝ) : jump u v w (ray v w c t) = jump u v w (ray v w (-c) (t+Real.pi)) := by
    have ha := ray_antipode v w hc' t
    rw [neg_neg] at ha
    rw [ha, jump_even]
  rw [he θ, he (θ+Real.pi)]
  rwa [neg_sq] at hh

lemma continuous_jump (hu : Continuous u) (v w : V) : Continuous (jump u v w) :=
  ((hu.comp (continuous_post v w)).mul
    (hu.comp ((continuous_post v w).comp continuous_neg))).sub continuous_const

lemma jump_average (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C)
    (v w : V) (hc : |c| ≤ 1) :
    |∫ σ, jump u v w σ ∂circle v w c| ≤
      6 * pairDecay C N v w * ((1-c^2)*(s v+s w)) := by
  let g := fun θ => jump u v w (ray v w c θ)
  have hp : Function.Periodic g (2*Real.pi) := by
    intro θ
    apply congrArg (jump u v w)
    apply Subtype.ext
    simp only [ray, dite_eq_left hc, direction, Frame.point, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have hj := continuous_jump hu.continuous v w
  have hg : Continuous g := by
    apply hj.comp
    unfold ray
    simp only [dite_eq_left hc]
    apply Continuous.subtype_mk
    unfold direction Frame.point
    fun_prop
  have hi : ∀ a : ℝ, Integrable (fun θ => g (θ+a)) turn := by
    intro a
    have ht : IntegrableOn (fun θ => g (θ+a)) (Icc 0 (2*Real.pi)) :=
      (hg.comp (continuous_id.add (continuous_const (y := a)))).continuousOn.integrableOn_compact
        isCompact_Icc
    exact (ht.mono_set Ioc_subset_Icc_self).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hi₀ : Integrable g turn := by simpa using hi 0
  have ht := norm_integral_le_of_norm_le_const (μ := turn)
    (f := fun θ => g θ + g (θ+Real.pi)) (C := 12 * pairDecay C N v w * ((1-c^2)*(s v+s w)))
    (ae_of_all _ (fun θ => jump_cancellation hu h v w hc θ))
  rw [integral_add hi₀ (hi _), turn_shift g hp, probReal_univ, Real.norm_eq_abs,
    abs_le] at ht
  rw [circle, integral_map (ray_measurable v w c).aemeasurable hj.aestronglyMeasurable]
  change |∫ θ, g θ ∂turn| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ht]

theorem surface_jump {b : Kernel} (hb : AngularKernel b) (j : ℕ)
    (hu : ContDiff ℝ ∞ u) (h : ∀ x, s x ^ N * jet u x ≤ C) (v w : V) :
    |∫ σ, boundedSymm b j (angle v w σ) * jump u v w σ ∂surf| ≤
      B₂ b * (6 * pairDecay C N v w * (s v+s w)) := by
  by_cases hz : ‖v-w‖ = 0
  · have he (σ : Sphere) : jump u v w σ = 0 := by
      have hp (x : Sphere) : post v w x = w := by
        rw [post, hz, zero_div, zero_smul, add_zero, sub_eq_zero.mp (norm_eq_zero.mp hz)]
        module
      rw [jump, hp, hp, sub_eq_zero.mp (norm_eq_zero.mp hz), sub_self]
    simp only [he, mul_zero, integral_zero, abs_zero]
    have hs := add_pos (s_pos v) (s_pos w)
    have hB := (truncated hb j).2.1.trans (truncated hb j).2.2
    unfold pairDecay
    positivity
  have hm : Measurable (fun σ => boundedSymm b j (angle v w σ)) :=
    (truncated hb j).1.1.comp (continuous_coord (normal (v-w))).measurable
  have hj := continuous_jump hu.continuous v w
  have hfm : Measurable (fun σ => boundedSymm b j (angle v w σ) * jump u v w σ) :=
    hm.mul hj.measurable
  have hi := (sphere_integrable hj).bdd_mul (c := j) hm.aestronglyMeasurable (by
    filter_upwards with σ
    have h₁ : 0 ≤ boundedSymm b j (angle v w σ) :=
      le_min (symm_nonneg hb _ _ _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg h₁]
    exact min_le_right _ _)
  let L := 6 * pairDecay C N v w * (s v+s w)
  have hs := add_pos (s_pos v) (s_pos w)
  have hL : 0 ≤ L := by unfold L pairDecay; positivity
  rw [polar_integral v w _ hfm hi, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (truncated hb j).2.2 hL)
  rw [B₂, div_mul_eq_mul_div, ← integral_mul_const]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((truncated hb j).1.2.2.integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  have he : (∫ σ, boundedSymm b j (angle v w σ) * jump u v w σ ∂circle v w c) =
      boundedSymm b j c * ∫ σ, jump u v w σ ∂circle v w c := by
    rw [circle, integral_map (ray_measurable v w c).aemeasurable hfm.aestronglyMeasurable,
      integral_map (ray_measurable v w c).aemeasurable hj.aestronglyMeasurable]
    simp only [ray_angle v w (abs_le.mpr hc) _ hz, integral_const_mul]
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bounded_nonneg hb j hc)]
  exact (mul_le_mul_of_nonneg_left (jump_average hu h v w (abs_le.mpr hc))
    (bounded_nonneg hb j hc)).trans (le_of_eq (by ring))

end Fisher.Povzner
