-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- Absolute estimates used to justify the integrals before applying the
signed moment inequality. -/
def majorant (k : ℝ) (v w : V) :=
  k^2 * (s v+s w)^k * (s v+s w) * ‖v-w‖^2

lemma majorant_pos (k : ℝ) (v w : V) : 0 ≤ majorant k v w := by
  have := s_pos v
  have := s_pos w
  unfold majorant
  positivity

lemma energy_diff_sq (v w : V) :
    (s v - s w)^2 ≤ 2 * (s v+s w) * ‖v-w‖^2 := by
  have he : s v - s w = ⟪v+w,v-w⟫ := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, s, s]
    ring
  have hh : ‖v+w‖^2 ≤ 2*(s v + s w) := by
    have h := sq_nonneg ‖v-w‖
    rw [norm_sub_sq_real] at h
    rw [norm_add_sq_real, s, s]
    linarith
  have h := abs_real_inner_le_norm (v+w) (v-w)
  have hs := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  rw [mul_pow] at hs
  rw [he]
  exact hs.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

lemma power_bound {x y k : ℝ} (hk : 1 < k) (hx : 1 ≤ x) (hy : x ≤ y) :
    x ^ (k-2) ≤ y ^ k :=
  (Real.rpow_le_rpow_of_exponent_le hx (by linarith : k-2 ≤ k)).trans
    (Real.rpow_le_rpow (by linarith) hy (by linarith))

lemma envelope_le_majorant {k : ℝ} (hk : 1 < k) (v w : V) :
    envelope k v w ≤ majorant k v w := by
  have hv := one_le_s v
  have hw := one_le_s w
  have hc : curvature k (s v) (s w) ≤ (s v+s w)^k := by
    unfold curvature
    split
    · exact power_bound hk (by linarith) le_rfl
    · exact power_bound hk (le_min hv hw) ((min_le_left _ _).trans (by linarith))
  have h := areaSq_le_dist v w
  have hp := curvature_pos (s_pos v) (s_pos w) k
  refine (sub_le_self _ (div_nonneg (gap_nonneg hk (s_pos v) (s_pos w))
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg k) hp.le)).trans ?_
  rw [majorant, mul_assoc _ (s v+s w) (‖v-w‖^2)]
  have := s_pos w
  gcongr
  linarith

lemma tangent_average {v w : V} {m : Measure Sphere} {k c : ℝ} (hk : 1 < k)
    [IsProbabilityMeasure m] (u t : V) (hs : s u + s t = s v + s w)
    (he : s u ^ k + s t ^ k = s v ^ k + s w ^ k)
    (hd : (∫ ω, deviation u t c ω ∂m) = 0)
    (hp : ∀ ω, post u t ω = post v w ω) :
    k * (s u ^ (k-1) - s t ^ (k-1)) * (mix (s u) (s t) c - s u) ≤
      ∫ ω, changePower k v w ω ∂m := by
  let A := k * (s u ^ (k-1) - s t ^ (k-1))
  let B := A * (mix (s u) (s t) c - s u)
  have hi : Integrable (deviation u t c) m :=
    ((continuous_s.comp (continuous_post u t)).sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (changePower k v w) m :=
    (continuous_changePower k v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((hi.const_mul A).add (integrable_const B)) hj (by
    intro ω
    simp only [Pi.add_apply, A, B, changePower, deviation, hp]
    have h₁ := tangent (s_pos (post v w ω)) (s_pos u) hk.le
    have h₂ := tangent (s_pos (post v w (-ω))) (s_pos t) hk.le
    rw [show s t - s (post v w (-ω)) = -(s u - s (post v w ω)) by
      linarith [post_sum v w ω]] at h₂
    linarith)
  rw [integral_add' (hi.const_mul A) (integrable_const B), integral_const_mul,
    hd, mul_zero, zero_add, integral_const, probReal_univ, one_smul] at h
  exact h

lemma tangent_majorant {k c : ℝ} (hk : 1 < k) (hc : 0 ≤ c) (hc' : c ≤ 1) (v w : V) :
    -((1-c^2) * majorant k v w) ≤
      k * (s v ^ (k-1) - s w ^ (k-1)) * (mix (s v) (s w) c - s v) := by
  have hv := one_le_s v
  have hw := one_le_s w
  have hs := add_pos (s_pos v) (s_pos w)
  have hk' : 0 < k := by linarith
  have hm : max (s w) (s v) ^ (k-2) ≤ (s v+s w)^k :=
    power_bound hk (le_max_of_le_left hw) (max_le (by linarith) (by linarith))
  have hh := slope_bound (s_pos w) (s_pos v) (sub_pos.mpr hk)
    (A := (s v+s w)^k) (by rwa [show k-1-1 = k-2 by ring])
  rw [sub_add_cancel] at hh
  have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg (s v - s w))
  rw [← abs_mul, mul_assoc, ← sq, sq_abs] at hh'
  have ht := (le_abs_self _).trans (hh'.trans (mul_le_mul_of_nonneg_left
    (energy_diff_sq v w) (by positivity)))
  have h₁ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg hk'.le (sub_nonneg.mpr hc'))
  have h₂ := mul_le_mul_of_nonneg_right (show 1-c ≤ 1-c^2 by nlinarith)
    (majorant_pos k v w)
  unfold mix
  unfold majorant at *
  linarith only [h₁,h₂]


theorem azimuthal_abs {v w : V} {m : Measure Sphere} {k c : ℝ}
    (hk : 1 < k) (hc : |c| ≤ 1) (hm : Azimuth v w c m) :
    |∫ ω, changePower k v w ω ∂m| ≤ (1-c^2) * majorant k v w := by
  let _ := hm.prob
  rw [abs_le]
  constructor
  · rcases le_total 0 c with h | h
    · exact (tangent_majorant hk h (le_of_abs_le hc) v w).trans
        (tangent_average hk v w rfl rfl hm.centered (fun _ => rfl))
    have hp : ∀ ω, post w v ω = post v w ω := by
      intro ω
      rw [post, post, add_comm w v, norm_sub_rev]
    have hd : deviation w v (-c) = deviation v w c := by
      funext ω
      rw [deviation, deviation, hp]
      unfold mix
      ring
    have h' := (tangent_majorant hk (neg_nonneg.mpr h) (by linarith [neg_le_of_abs_le hc]) w v).trans
      (tangent_average (v := v) (w := w) (m := m) hk w v (add_comm _ _) (add_comm _ _)
        (by rw [hd]; exact hm.centered) hp)
    rw [neg_sq, majorant, add_comm (s w), norm_sub_rev] at h'
    exact h'
  · have hh := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
    exact (azimuthal_bound hk hc hm).trans (mul_le_mul_of_nonneg_left
      (envelope_le_majorant hk v w) (by linarith))

/-- The angular averages are jointly measurable in the velocities and cosine.
No angular integrability assumption on the moment test is needed. -/
structure PolarFamily (μ : V → V → ℝ → Measure Sphere) (k : ℝ) : Prop where
  azimuth : ∀ v w, ∀ c ∈ Icc (-1:ℝ) 1, Azimuth v w c (μ v w c)
  measurable : Measurable (fun p : (V × V) × ℝ =>
    ∫ ω, changePower k p.1.1 p.1.2 ω ∂μ p.1.1 p.1.2 p.2)

variable {μ : V → V → ℝ → Measure Sphere} {k γ : ℝ} {b : Kernel}

lemma angle_dominated (hk : 1 < k) (hb : AngularKernel b) (hμ : PolarFamily μ k) (v w : V) :
    ∀ᵐ c ∂volume.restrict (Icc (-1:ℝ) 1),
      ‖b c * ∫ ω, changePower k v w ω ∂μ v w c‖ ≤ (1-c^2)*b c * majorant k v w := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  have hp := hb.2.1 c hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left
    (azimuthal_abs hk (abs_le.mpr hc) (hμ.azimuth v w c hc)) hp).trans (le_of_eq (by ring))

theorem PolarFamily.data (hμ : PolarFamily μ k) (hk : 1 < k) (hb : AngularKernel b) :
    AngularData μ k b := by
  intro v w
  refine ⟨hμ.azimuth v w, (hb.2.2.integrable.mul_const (majorant k v w)).mono' ?_
    (angle_dominated hk hb hμ v w)⟩
  have hm : Measurable (fun c : ℝ => ((v,w), c)) := measurable_const.prodMk measurable_id
  exact (hb.1.mul (hμ.measurable.comp hm)).aestronglyMeasurable

theorem angular_abs (hk : 1 < k) (hb : AngularKernel b) (hμ : PolarFamily μ k) (v w : V) :
    |angular μ k b v w| ≤ B₂ b * majorant k v w := by
  have hi := ((hμ.data hk hb) v w).2.integrable
  have hh := (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hi.norm (hb.2.2.integrable.mul_const _) (angle_dominated hk hb hμ v w))
  rw [integral_mul_const, Real.norm_eq_abs] at hh
  rw [angular, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), B₂, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (by norm_num)

lemma measurable_angular (hb : AngularKernel b) (hμ : PolarFamily μ k) :
    Measurable (fun p : V × V => angular μ k b p.1 p.2) := by
  have hm := (hb.1.comp measurable_snd).mul hμ.measurable
  have hi := hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (-1:ℝ) 1))
  exact hi.measurable.div_const _

lemma measurable_far (hb : AngularKernel b) (hμ : PolarFamily μ k) (γ : ℝ) :
    Measurable (fun p : V × V => far μ k γ b p.1 p.2) := by
  unfold far
  apply Measurable.ite (measurableSet_le measurable_const (by fun_prop))
  · exact Measurable.mul (by fun_prop) (measurable_angular hb hμ)
  · exact measurable_const


def majorPower (k γ : ℝ) := k + 1 + max 0 (1+γ/2)

lemma radial_majorant (hk : 1 < k) (v w : V) (hout : cutoff k γ ≤ ‖v-w‖) :
    ‖v-w‖ ^ γ * ‖v-w‖ ^ 2 ≤ radialCoeff k γ * (s v+s w) ^ (max 0 (1+γ/2)) := by
  have aux : ∀ u t : V, s t ≤ s u → cutoff k γ ≤ ‖u-t‖ →
      ‖u-t‖ ^ γ * ‖u-t‖ ^ 2 ≤ radialCoeff k γ * (s u+s t) ^ (max 0 (1+γ/2)) := by
    intro u t h ho
    have ht := s_pos t
    have hr : ratio k * s t ≤ s u := by nlinarith [ratio_le k]
    exact (radial_upper hk u t hr ho).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (s_pos u).le (by linarith) (le_max_left _ _)) (radialCoeff_pos hk).le)
  rcases le_total (s w) (s v) with h | h
  · exact aux v w h hout
  · rw [norm_sub_rev, add_comm (s v)]
    exact aux w v h (by rwa [norm_sub_rev])

theorem far_abs (hk : 1 < k) (hb : AngularKernel b) (hB : 0 ≤ B₂ b)
    (hμ : PolarFamily μ k) (γ : ℝ) (v w : V) :
    |far μ k γ b v w| ≤
      (B₂ b * k^2 * radialCoeff k γ * 2 ^ majorPower k γ) *
      (s v ^ majorPower k γ * s w ^ majorPower k γ) := by
  have hv := s_pos v
  have hw := s_pos w
  have hs := add_pos hv hw
  have hc := radialCoeff_pos (γ := γ) hk
  have hq : 0 ≤ majorPower k γ := by unfold majorPower; linarith [le_max_left 0 (1+γ/2)]
  unfold far
  split
  next hout =>
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (mul_le_mul_of_nonneg_left (angular_abs hk hb hμ v w)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    have he : s v + s w ≤ 2 * (s v * s w) := by nlinarith [one_le_s v, one_le_s w]
    calc
      _ ≤ B₂ b * k^2 * radialCoeff k γ * (s v+s w)^majorPower k γ := by
        have h := mul_le_mul_of_nonneg_left (radial_majorant hk v w hout)
          (show 0 ≤ B₂ b * k^2 * (s v+s w)^k * (s v+s w) by positivity)
        rw [majorant, majorPower, Real.rpow_add hs, Real.rpow_add_one hs.ne']
        linarith only [h]
      _ ≤ B₂ b * k^2 * radialCoeff k γ * (2 * (s v*s w))^majorPower k γ := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hv.le hw.le]
        ring
  next => rw [abs_zero]; positivity

theorem far_integrable {f : Density} (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : PolarFamily μ k) (hf : ∀ v, 0 < f v) (hm : Measurable f)
    (ht : FiniteMoment (majorPower k γ) f) :
    Integrable (pairRate (far μ k γ b) f) := by
  unfold FiniteMoment at ht
  have hi := (ht.mul_prod ht).const_mul (B₂ b * k^2 * radialCoeff k γ * 2 ^ majorPower k γ)
  refine Integrable.mono' hi (Measurable.aestronglyMeasurable
    ((measurable_far hb hμ γ).mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))) ?_
  filter_upwards with p
  have hp := mul_pos (hf p.1) (hf p.2)
  rw [pairRate, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (far_abs hk hb hB.le hμ γ p.1 p.2) hp.le).trans
    (le_of_eq (by ring))

/-- A common integrable majorant on each compact positive-time strip. -/
theorem strip_majorant {f : Flow} {T a : ℝ} (hd : DecayOnStrips T f 0)
    (ha : a ∈ Ioc 0 T) (p : ℝ) :
    ∃ g : Density, Integrable g ∧ ∀ v t, t ∈ Icc a T → ‖s v ^ p * f t v‖ ≤ g v := by
  obtain ⟨n,hn⟩ := exists_nat_ge (p + 2)
  obtain ⟨C,hC⟩ := hd a T ha.1 ha.2 le_rfl (2*n)
  have hi : Integrable (fun v : V => s v ^ (-(4:ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  refine ⟨_, hi.const_mul C, ?_⟩
  intro v t ht
  have hv := s_pos v
  have h := hC t ht v
  rw [norm_iteratedFDeriv_zero, pow_mul, bracket, Real.sq_sqrt (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_s v) hn) (norm_nonneg (f t v))
  rw [Real.rpow_natCast] at h'
  have h'' := mul_le_mul_of_nonneg_right (h'.trans h)
    (Real.rpow_pos_of_pos hv (-(4:ℝ)/2)).le
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hv _).le]
  refine (le_of_eq ?_).trans h''
  rw [mul_right_comm ((s v) ^ (p+2)), ← Real.rpow_add hv, show p + 2 + -(4:ℝ) / 2 = p by ring]

/-- All real polynomial moments are finite at positive times by the
zeroth order bound in the prescribed strip decay. -/
theorem finite_of_decay {f : Flow} {T t : ℝ} (hd : DecayOnStrips T f 0)
    (ht : t ∈ Ioc 0 T) (hm : Measurable (f t)) (p : ℝ) : FiniteMoment p (f t) := by
  obtain ⟨g,hg,h⟩ := strip_majorant hd ht p
  exact Integrable.mono' hg (((continuous_s.rpow_const (fun _ => Or.inl
    (s_pos _).ne')).measurable.mul hm).aestronglyMeasurable)
    (ae_of_all _ (fun v => h v t ⟨le_rfl, ht.2⟩))

end Fisher.Povzner
