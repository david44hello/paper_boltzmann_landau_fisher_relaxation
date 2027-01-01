-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailTest
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

variable {T a b γ : ℝ} {f : Flow}

/-- Extra decay for the nonsingular regime, where the dissipation integrand
can grow quadratically in relative velocity. -/
theorem cubic_decay (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {n : ℕ} (hd : DecayOnStrips T f n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ v, s v^3 * ‖iteratedFDeriv ℝ n (f t) v‖ ≤ C := by
  obtain ⟨C,hC⟩ := hd a b ha hab hb 6
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht v => ?_⟩
  have h : bracket v ^ 6 = s v^3 := by
    rw [show (6:ℕ) = 2*3 by norm_num, pow_mul]
    unfold bracket s
    rw [Real.sq_sqrt (by positivity)]
  rw [← h]
  exact (hC t ht v).trans (le_max_right _ _)

theorem cubic_fisher (hc : Classical .landau γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ v, fisherDensity (f t) v ≤ K / s v^3 := by
  obtain ⟨A,hA,h₁⟩ := cubic_decay ha hab hb (hd.1 1 (by norm_num))
  obtain ⟨B,hB,h₂⟩ := cubic_decay ha hab hb (hd.1 2 (by norm_num))
  let C := A + 64*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4*C, by positivity, fun t ht v => ?_⟩
  have htc : t ∈ Ioc 0 T := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hx := s_pos v
  have h₁' : ‖fderiv ℝ (f t) v‖ ≤ C / s v^3 := by
    rw [le_div_iff₀ (by positivity)]
    have h := h₁ t ht v
    rw [norm_iteratedFDeriv_one] at h
    unfold C
    linarith
  have h₂' (w : V) (hw : ‖w-v‖ ≤ 1) :
      ‖fderiv ℝ (fderiv ℝ (f t)) w‖ ≤ C / s v^3 := by
    have hy := s_pos w
    have h : s v ≤ 4 * s w := by
      have hw' := s_le_dist v w
      rw [norm_sub_rev] at hw'
      nlinarith [one_le_s w, norm_nonneg (w-v)]
    have hz := pow_le_pow_left₀ hx.le h 3
    have h' := h₂ t ht w
    rw [show (2:ℕ) = 1+1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h'
    rw [le_div_iff₀ (by positivity)]
    unfold C
    linarith only [hA, h', mul_le_mul_of_nonneg_right hz
      (norm_nonneg (fderiv ℝ (fderiv ℝ (f t)) w))]
  refine (local_fisher (hc.smooth t htc) (hc.positive t htc) v (by positivity) h₁' h₂').trans_eq ?_
  ring

theorem regular_kernel (hγ : γ ∈ Icc (-2:ℝ) 0) (v w : V) :
    ‖v-w‖^(γ+2) ≤ 4 * (s v*s w) := by
  rcases le_total ‖v-w‖ 1 with h|h
  · have h₁ := one_le_mul_of_one_le_of_one_le (one_le_s v) (one_le_s w)
    exact (Real.rpow_le_one (norm_nonneg _) h (by linarith [hγ.1])).trans (by linarith)
  · have hh := Real.rpow_le_rpow_of_exponent_le h (show γ+2 ≤ 2 by linarith [hγ.2])
    rw [Real.rpow_two] at hh
    exact hh.trans (distance_prod _ _)

theorem regular_strip (hc : Classical .landau γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (hγ : γ ∈ Icc (-2:ℝ) 0) :
    ∃ H : V × V → ℝ, Integrable H pairs ∧ ∀ t ∈ Icc a b, ∀ u,
      ‖pair (f t) (dissKernel γ (f t)) u‖ ≤ H u := by
  obtain ⟨K,hK,hF⟩ := cubic_fisher hc hd ha hab hb
  obtain ⟨B,hB,hf⟩ := cubic_decay ha hab hb (hd.1 0 (by norm_num))
  have hi := ((reciprocal_integrable K).mul_prod (reciprocal_integrable B)).const_mul 4
  refine ⟨_,hi.add hi.swap,fun t ht u => ?_⟩
  have hp := fun v => (hc.positive t ⟨ha.trans_le ht.1,ht.2.trans hb⟩ v).le
  have hg (v : V) : f t v ≤ B / s v^3 := by
    have hh := hf t ht v
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hp v)] at hh
    rw [le_div_iff₀ (pow_pos (s_pos v) _), mul_comm]
    exact hh
  have hm (v w : V) : ‖v-w‖^(γ+2) * (fisherDensity (f t) v * f t w) ≤
      4 * ((K / s v^2) * (B / s w^2)) := by
    have hx := s_pos v
    have hy := s_pos w
    have hm₀ : 0 ≤ fisherDensity (f t) v := mul_nonneg (sq_nonneg _) (hp v)
    refine (mul_le_mul (regular_kernel hγ v w)
      (mul_le_mul (hF t ht v) (hg w) (hp w) (by positivity))
      (mul_nonneg hm₀ (hp w)) (by positivity)).trans_eq ?_
    field_simp
  exact (diss_dominate hp γ u.1 u.2).trans (add_le_add (hm _ _) (hm _ _))

theorem soft_strip (hc : Classical .landau γ T f) (hd : LiftRegularity T f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (hγ : γ ∈ Icc (-3:ℝ) 0) :
    ∃ H : V × V → ℝ, Integrable H pairs ∧ ∀ t ∈ Icc a b, ∀ u,
      ‖pair (f t) (dissKernel γ (f t)) u‖ ≤ H u := by
  rcases lt_or_ge γ (-2) with h|h
  · exact diss_strip_bound hc ha hab hb (fun n hn => hd.1 n (by omega)) ⟨hγ.1,h⟩
  · exact regular_strip hc hd ha hab hb ⟨h,hγ.2⟩

theorem dissipation_integrable (hc : Classical .landau γ T f) (hd : LiftRegularity T f)
    (hγ : γ ∈ Icc (-3:ℝ) 0) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Integrable (pair (f t) (dissKernel γ (f t))) pairs := by
  obtain ⟨H,hH,h⟩ := soft_strip hc hd ht.1 le_rfl ht.2 hγ
  have hm := (hc.smooth t ht).continuous.measurable
  refine hH.mono' ?_ (ae_of_all _ (h t ⟨le_rfl,le_rfl⟩))
  exact ((diss_measurable (f t) γ).mul
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).aestronglyMeasurable

end Fisher.LandauTail
