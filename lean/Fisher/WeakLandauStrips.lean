-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauBasic
public import Fisher.LandauMomentContinuity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment
open Set

variable {a b T t γ : ℝ} {f : Flow}

lemma derivative_weight {k : ℕ} (q : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : DecayOnStrips T f k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ v, s v ^ q * ‖iteratedFDeriv ℝ k (f t) v‖ ≤ C := by
  obtain ⟨C,hC⟩ := hd a b ha hab hb (2*q)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht v => ?_⟩
  have h := hC t ht v
  rw [pow_mul, show bracket v ^ 2 = s v from Real.sq_sqrt (s_pos v).le] at h
  exact h.trans (le_max_right _ _)

/-- Decay of the first two derivatives and positivity control the Fisher
density with any prescribed polynomial weight, uniformly on a strip. -/
lemma fisher_weight (q : ℕ) (hc : Classical .landau γ T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : ∀ k ≤ 2, DecayOnStrips T f k) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ v, fisherDensity (f t) v ≤ K / s v ^ q := by
  obtain ⟨A,hA,h₁⟩ := derivative_weight q ha hab hb (hd 1 (by norm_num))
  obtain ⟨B,hB,h₂⟩ := derivative_weight q ha hab hb (hd 2 le_rfl)
  let C := A + 4^q * B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4*C, by positivity, fun t ht v => ?_⟩
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hv := s_pos v
  have hx : ‖fderiv ℝ (f t) v‖ ≤ C / s v ^ q := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h := h₁ t ht v
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have hy (w : V) (hw : ‖w-v‖ ≤ 1) :
      ‖fderiv ℝ (fderiv ℝ (f t)) w‖ ≤ C / s v ^ q := by
    have h : s v ≤ 4 * s w := by
      rw [norm_sub_rev] at hw
      nlinarith [s_le_dist v w, one_le_s w, norm_nonneg (v-w)]
    have h' := pow_le_pow_left₀ hv.le h q
    rw [mul_pow] at h'
    have h₂' := h₂ t ht w
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at h₂'
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right h'
      (norm_nonneg (fderiv ℝ (fderiv ℝ (f t)) w))).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂' (by positivity : 0 ≤ (4 : ℝ)^q)).trans
      (le_add_of_nonneg_left hA.le)
  exact (local_fisher (hc.smooth t ht') (hc.positive t ht') v (by positivity) hx hy).trans_eq
    (by ring)

lemma root_gradient_sq {g : Density} (hd : Differentiable ℝ g) (hp : ∀ v, 0 < g v)
    (v : V) : ‖gradient (root g) v‖ ^ 2 = fisherDensity g v / 4 := by
  rw [root_gradient_log (hd v) (hp v), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    show root g v ^ 2 = g v from Real.sq_sqrt (hp v).le]
  unfold fisherDensity
  ring

theorem root_gradient_mem (hc : Classical .landau γ T f)
    (hd : ∀ k ≤ 2, DecayOnStrips T f k) (ht : t ∈ Ioc 0 T) :
    MemLp (gradient (root (f t))) 2 volume := by
  obtain ⟨K, _, h⟩ := fisher_decay hc ht.1 le_rfl ht.2 (hd 1 (by norm_num)) (hd 2 le_rfl)
  apply (memLp_two_iff_integrable_sq_norm (gradient_measurable _).aestronglyMeasurable).mpr
  have hm := gradient_measurable (root (f t))
  refine ((reciprocal_integrable K).div_const 4).mono'
    (show Measurable (fun v => ‖gradient (root (f t)) v‖ ^ 2) by fun_prop).aestronglyMeasurable
    (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),
    root_gradient_sq ((hc.smooth t ht).differentiable (by simp)) (hc.positive t ht)]
  exact div_le_div_of_nonneg_right (h t ⟨le_rfl, le_rfl⟩ v) (by norm_num)

/-- For nonnegative radial exponent a polynomial weight on each velocity
provides an integrable majorant uniform in time. -/
lemma regular_strip_bound (hc : Classical .landau γ T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : ∀ k ≤ 2, DecayOnStrips T f k) (hγ : -2 ≤ γ) :
    ∃ H : V × V → ℝ, Integrable H pairs ∧ ∀ t ∈ Icc a b, ∀ p,
      ‖pair (f t) (dissKernel γ (f t)) p‖ ≤ H p := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((γ+2)/2)
  obtain ⟨K,hK,hF⟩ := fisher_weight (m+2) hc ha hab hb hd
  obtain ⟨B,hB,hf⟩ := derivative_weight (m+2) ha hab hb (hd 0 (by norm_num))
  let M := (4:ℝ)^m
  have hi := ((reciprocal_integrable K).mul_prod (reciprocal_integrable B)).const_mul M
  refine ⟨_, hi.add hi.swap, fun t ht p => ?_⟩
  have hp := fun v => (hc.positive t ⟨ha.trans_le ht.1, ht.2.trans hb⟩ v).le
  have hs (v : V) : f t v ≤ B / s v ^ (m+2) := by
    have h := hf t ht v
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hp v)] at h
    rw [le_div_iff₀ (pow_pos (s_pos v) _), mul_comm]
    exact h
  have h (v w : V) :
      ‖v-w‖^(γ+2) * (fisherDensity (f t) v * f t w) ≤
      M * ((K / s v^2) * (B / s w^2)) := by
    have hv := s_pos v
    have hw := s_pos w
    have h₁ : ‖v-w‖^(γ+2) ≤ (4 * (s v * s w))^m := by
      have h₀ : 1 ≤ 4 * (s v * s w) :=
        one_le_mul_of_one_le_of_one_le (by norm_num)
          (one_le_mul_of_one_le_of_one_le (one_le_s v) (one_le_s w))
      rw [norm_pow_half, ← Real.rpow_natCast _ m]
      exact (Real.rpow_le_rpow (sq_nonneg _) (distance_prod v w) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le h₀ hm)
    refine (mul_le_mul h₁ (mul_le_mul (hF t ht v) (hs w) (hp w) (by positivity))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hp v)) (hp w)) (by positivity)).trans_eq ?_
    unfold M
    rw [mul_pow, mul_pow, pow_add, pow_add]
    field_simp
  exact (diss_dominate hp γ p.1 p.2).trans (add_le_add (h _ _) (h _ _))

lemma strip_bound (hc : Classical .landau γ T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : ∀ k ≤ 2, DecayOnStrips T f k) (hγ : -3 ≤ γ) :
    ∃ H : V × V → ℝ, Integrable H pairs ∧ ∀ t ∈ Icc a b, ∀ p,
      ‖pair (f t) (dissKernel γ (f t)) p‖ ≤ H p := by
  rcases lt_or_ge γ (-2) with h|h
  · exact diss_strip_bound hc ha hab hb hd ⟨hγ,h⟩
  · exact regular_strip_bound hc ha hab hb hd h

lemma measurable_dissipation_kernel (hc : Classical .landau γ T f)
    (ht : t ∈ Ioc 0 T) : Measurable (pair (f t) (dissKernel γ (f t))) := by
  have hm := (hc.smooth t ht).continuous.measurable
  exact (diss_measurable (f t) γ).mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

theorem strip_integrable (hc : Classical .landau γ T f)
    (hd : ∀ k ≤ 2, DecayOnStrips T f k) (ht : t ∈ Ioc 0 T) (hγ : -3 ≤ γ) :
    Integrable (pair (f t) (dissKernel γ (f t))) pairs := by
  obtain ⟨_, hH, h⟩ := strip_bound hc ht.1 le_rfl ht.2 hd hγ
  exact hH.mono' (measurable_dissipation_kernel hc ht).aestronglyMeasurable
    (.of_forall (h t ⟨le_rfl,le_rfl⟩))

theorem score_continuousOn (hc : Classical .landau γ T f)
    (hs : SchwartzStrips T f) (hγ : -3 ≤ γ) :
    ContinuousOn (fun t => dissipation γ (f t)) (Ioc 0 T) := by
  intro t ht
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨H, hH, h⟩ := strip_bound hc ha (hat.le.trans ht.2) le_rfl
    (fun k _ => (hs k).1) hγ
  refine continuousWithinAt_of_dominated (μ := pairs)
    (F := fun r => pair (f r) (dissKernel γ (f r))) ?_ ?_ hH
    (ae_of_all _ (fun p => continuous_diss_integrand hc hs p t ht))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (measurable_dissipation_kernel hc hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat)]
      with r hr hr'
    exact ae_of_all _ (h r ⟨hr'.le,hr.2⟩)

end Fisher.WeakLandau
