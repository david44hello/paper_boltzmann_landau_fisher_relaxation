-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Spectral

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open Fisher.Spectral (legendre psi)
open scoped ContDiff

namespace Fisher.HeatIdentify

/-! ## Identification by compensated Legendre moments

Multiplication by `1 - x` gives finite measures for the heat mixture and
the sine-power kernel. The compensated moments determine all polynomial
tests of these measures, hence the kernels almost everywhere. -/

/-- The normalized Legendre basis in the physical cosine variable. -/
def legendreSeq : Polynomial.Sequence ℝ where
  elems' n := ((shiftedLegendre n).map (algebraMap ℤ ℝ)).comp
    (C (-1 / 2) * (X - C 1))
  degree_eq' n := by
    have hd : (C (-1 / 2 : ℝ) * (X - C 1)).degree = 1 := by
      rw [degree_C_mul_of_isUnit (by norm_num), degree_X_sub_C]
    rw [degree_comp (by rw [hd]; exact zero_lt_one), hd, mul_one,
      degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ),
      degree_shiftedLegendre]

lemma legendreSeq_eval (n : ℕ) (x : ℝ) :
    (legendreSeq n).eval x = legendre n x := by
  simp only [legendreSeq, eval_comp, eval_map_algebraMap, eval_mul, eval_sub, eval_X,
    eval_C, legendre]
  rw [show (-1 / 2 : ℝ) * (x - 1) = (1 - x) / 2 by ring]

lemma legendre_pole (n : ℕ) : legendre n 1 = 1 := by
  simp [legendre, shiftedLegendre, Finset.sum_range_succ']

lemma mem_span_legendre (p : ℝ[X]) : p ∈ Submodule.span ℝ (Set.range legendreSeq) := by
  rw [legendreSeq.span (fun i => isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (legendreSeq.ne_zero i)))]
  exact Submodule.mem_top

private lemma legendre_linear (x : ℝ) : legendre 1 x = x := by
  norm_num [legendre, shiftedLegendre, Finset.sum_range_succ, Nat.choose, map_ofNat]
  ring

private lemma factor_at_pole (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ, p.eval 1 - p.eval x = q.eval x * (1 - x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := 1)
  refine ⟨q, fun x => ?_⟩
  have h := congrArg (fun r : ℝ[X] => r.eval x) hq
  simp only [eval_sub, eval_C, eval_mul, eval_X] at h
  linarith

private lemma compensated_integrable {d : Kernel}
    (hd : IntegrableOn (fun x => (1 - x) * d x) (Icc (-1) 1)) (p : ℝ[X]) :
    IntegrableOn (fun x => (p.eval 1 - p.eval x) * d x) (Icc (-1) 1) := by
  obtain ⟨q, hq⟩ := factor_at_pole p
  simp_rw [hq, mul_assoc]
  exact hd.continuousOn_mul q.continuous.continuousOn isCompact_Icc

private lemma polynomial_tests {d : Kernel}
    (hd : IntegrableOn (fun x => (1 - x) * d x) (Icc (-1) 1))
    (hm : ∀ n, ∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * d x = 0)
    (p : ℝ[X]) :
    ∫ x in Icc (-1 : ℝ) 1, p.eval x * ((1 - x) * d x) = 0 := by
  have hall (r : ℝ[X]) : ∫ x in Icc (-1 : ℝ) 1, (r.eval 1 - r.eval x) * d x = 0 := by
    have hspan := mem_span_legendre r
    induction hspan using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨n, rfl⟩ := hq
      simp only [legendreSeq_eval, legendre_pole]
      exact hm n
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [eval_add, add_sub_add_comm, add_mul]
      rw [integral_add (compensated_integrable hd a) (compensated_integrable hd b), ha, hb,
        add_zero]
    | smul c a _ ha =>
      simp only [eval_smul, smul_eq_mul, ← mul_sub, mul_assoc]
      rw [integral_const_mul, ha, mul_zero]
  refine Eq.trans ?_ (hall (p * (X - 1)))
  apply integral_congr_ae
  filter_upwards with x
  simp only [Polynomial.eval_mul, eval_sub, eval_X, eval_one]
  ring

private lemma ae_zero_of_polynomial_tests {f : Kernel}
    (hf : IntegrableOn f (Icc (-1) 1))
    (hm : ∀ p : ℝ[X], ∫ x in Icc (-1 : ℝ) 1, p.eval x * f x = 0) :
    ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable hf)
  intro g hg _
  simp only [smul_eq_mul]
  let I := ∫ x in Icc (-1 : ℝ) 1, g x * f x
  let M := ∫ x in Icc (-1 : ℝ) 1, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  change I = 0
  by_contra h
  let ε := ‖I‖ / (M + 1)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr h) (by linarith)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g
    hg.continuous.continuousOn ε hε
  have hb : ‖∫ x in Icc (-1 : ℝ) 1, p.eval x * f x - g x * f x‖ ≤ ε * M := by
    unfold M
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((Integrable.norm hf).const_mul ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (p.eval x - g x)]
    exact mul_le_mul_of_nonneg_right (hp x hx).le (norm_nonneg _)
  rw [integral_sub (hf.continuousOn_mul p.continuous.continuousOn isCompact_Icc)
    (hf.continuousOn_mul hg.continuous.continuousOn isCompact_Icc), hm, zero_sub,
    norm_neg] at hb
  have heq : ε * (M + 1) = ‖I‖ := div_mul_cancel₀ _ (by linarith)
  change ‖I‖ ≤ ε * M at hb
  linarith

/-- A signed kernel with a finite first angular moment is determined almost
everywhere by the moments against the differences `1 - Pₙ`. -/
theorem ae_zero_of_legendre_moments {d : Kernel}
    (hd : IntegrableOn (fun x => (1 - x) * d x) (Icc (-1) 1))
    (hm : ∀ n, ∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * d x = 0) :
    ∀ᵐ x ∂volume.restrict (Ico (-1 : ℝ) 1), d x = 0 := by
  have h := ae_zero_of_polynomial_tests hd (polynomial_tests hd hm)
  rw [← restrict_Ico_eq_restrict_Icc] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ico] with x hx hx'
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hx'.2.ne')

/-! ## Normalized spherical heat kernels and Bernstein weights -/

/-- Legendre moments of spherical heat with surface probability normalization.
Degree zero includes the mass condition. -/
def HeatMoments (h : ℝ → Kernel) : Prop :=
  ∀ t, 0 < t → ∀ n : ℕ,
    1 / 2 * (∫ x in Icc (-1 : ℝ) 1, legendre n x * h t x) =
      Real.exp (-t * (n * (n + 1 : ℝ)))

/-- A normalized heat kernel in the cosine variable. -/
structure HeatKernel (h : ℝ → Kernel) : Prop where
  measurable : Measurable (Function.uncurry h)
  nonneg : ∀ t, 0 < t → ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ h t x
  moment : HeatMoments h

/-- Bernstein representation of the sine-power symbol. -/
structure BernsteinWeight (s : ℝ) (w : Kernel) : Prop where
  measurable : Measurable w
  nonneg : ∀ t, 0 < t → 0 ≤ w t
  identity : ∀ z : ℝ, 0 ≤ z →
    (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * z)) * w t) = psi s z

/-- The mixture on the positive time axis. -/
def mixture (h : ℝ → Kernel) (w : Kernel) : Kernel :=
  fun x => ∫ t in Ioi (0 : ℝ), h t x * w t

variable {s : ℝ} {h : ℝ → Kernel} {w : Kernel}

private lemma psi_two_pos (hs : 0 < s) (ht : s < 1) : 0 < psi s 2 := by
  have he := Spectral.psi_product hs ht 1
  norm_num [Finset.prod_range_succ] at he
  rw [he]
  exact div_pos (sub_pos.mpr ((one_lt_div (by linarith)).mpr (by linarith))) hs

/-- The degree-one eigenvalue forces time integrability. -/
theorem BernsteinWeight.integrable_two (hw : BernsteinWeight s w) (hs : 0 < s) (ht : s < 1) :
    IntegrableOn (fun t => (1 - Real.exp (-t * 2)) * w t) (Ioi (0 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [hw.identity 2 (by norm_num)]
  exact (psi_two_pos hs ht).ne'

private lemma legendre_zero (x : ℝ) : legendre 0 x = 1 := by
  simp [legendre, shiftedLegendre]

theorem HeatMoments.mass (hh : HeatMoments h) {t : ℝ} (ht : 0 < t) :
    (∫ x in Icc (-1 : ℝ) 1, h t x) = 2 := by
  have hm := hh t ht 0
  simp [legendre_zero] at hm
  linarith

theorem HeatMoments.integrable (hh : HeatMoments h) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (h t) (Icc (-1 : ℝ) 1) := by
  apply Integrable.of_integral_ne_zero
  rw [hh.mass ht]
  norm_num

private lemma heat_test (hh : HeatKernel h) {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * (h t x * a)) =
      2 * ((1 - Real.exp (-t * (n * (n + 1 : ℝ)))) * a) := by
  have hi : IntegrableOn (fun x => legendre n x * h t x) (Icc (-1 : ℝ) 1) := by
    apply Integrable.of_integral_ne_zero
    intro hz
    have hm := hh.moment t ht n
    rw [hz, mul_zero] at hm
    exact (Real.exp_pos _).ne hm
  simp_rw [← mul_assoc (1 - legendre n _) (h t _) a, sub_mul (1 : ℝ) (legendre n _), one_mul]
  rw [integral_mul_const, integral_sub (hh.moment.integrable ht) hi, hh.moment.mass ht]
  linear_combination -2 * a * hh.moment t ht n

private lemma heat_first (hh : HeatKernel h) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, (1 - x) * (h t x * a)) =
      2 * ((1 - Real.exp (-t * 2)) * a) := by
  simpa only [legendre_linear, Nat.cast_one, one_mul, one_add_one_eq_two] using
    heat_test hh ht 1 a

/-- The first compensated heat moment controls the entire product integral. -/
theorem integrable_weighted_heat (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) :
    Integrable (fun p : ℝ × ℝ => (1 - p.2) * (h p.1 p.2 * w p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  apply (integrable_prod_iff
    ((measurable_const.sub measurable_snd).mul
      (hh.measurable.mul (hw.measurable.comp measurable_fst))).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact IntegrableOn.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
      ((hh.moment.integrable ht').mul_const (w t)) isCompact_Icc
  · apply ((hw.integrable_two hs ht).const_mul 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    refine (heat_first hh ht' (w t)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2)
      (mul_nonneg (hh.nonneg t ht' x hx) (hw.nonneg t ht')))).symm

private lemma integrable_heat_test (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (n : ℕ) :
    Integrable (Function.uncurry fun t x => (1 - legendre n x) * (h t x * w t))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  obtain ⟨q, hq⟩ := factor_at_pole (legendreSeq n)
  simp only [legendreSeq_eval, legendre_pole] at hq
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  simp only [hq, mul_assoc]
  refine (integrable_weighted_heat hs ht hh hw).bdd_mul (c := B)
    (q.continuous.measurable.comp measurable_snd).aestronglyMeasurable ?_
  exact Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_mem measurableSet_Icc).mono hB)

/-- Fubini identifies the normalized compensated heat moments with the
Bernstein symbol. No uniform estimate in the degree is needed. -/
theorem mixture_moment (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (n : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * mixture h w x) =
      2 * psi s (n * (n + 1 : ℝ)) := by
  simp only [mixture, ← integral_const_mul]
  rw [← integral_integral_swap (integrable_heat_test hs ht hh hw n),
    ← hw.identity _ (by positivity), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact heat_test hh ht' n (w t)

private lemma power_moment (hs : 0 < s) (ht : s < 1) (n : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * sinePower s x) =
      2 * psi s (n * (n + 1 : ℝ)) := by
  have hm := Spectral.eigenvalue_bPow hs ht n
  rw [Spectral.eigenvalue_eq_integral, intervalIntegral.integral_of_le (by norm_num),
    restrict_Ioc_eq_restrict_Icc] at hm
  change 1 / 2 * (∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * sinePower s x) = _ at hm
  linarith

private lemma first_integrable {k : Kernel} (hs : 0 < s) (ht : s < 1)
    (hm : ∀ n, (∫ x in Icc (-1 : ℝ) 1, (1 - legendre n x) * k x) =
      2 * psi s (n * (n + 1 : ℝ))) :
    IntegrableOn (fun x => (1 - x) * k x) (Icc (-1 : ℝ) 1) := by
  have h1 := hm 1
  norm_num only [legendre_linear, Nat.cast_one, one_mul, one_add_one_eq_two] at h1
  apply Integrable.of_integral_ne_zero
  rw [h1]
  exact (mul_pos (by norm_num) (psi_two_pos hs ht)).ne'

/-- Identification almost everywhere needs only positivity, measurability
and the two spectral identities. -/
theorem mixture_ae_eq_sinePower (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) :
    mixture h w =ᵐ[volume.restrict (Ico (-1 : ℝ) 1)] sinePower s := by
  have hi := first_integrable hs ht (mixture_moment hs ht hh hw)
  have hj := first_integrable hs ht (power_moment hs ht)
  have hd : IntegrableOn (fun x => (1 - x) * (mixture h w x - sinePower s x)) (Icc (-1) 1) := by
    simp_rw [mul_sub]
    exact hi.sub hj
  have hm (n : ℕ) : ∫ x in Icc (-1 : ℝ) 1,
      (1 - legendre n x) * (mixture h w x - sinePower s x) = 0 := by
    have h₁ := compensated_integrable hi (legendreSeq n)
    have h₂ := compensated_integrable hj (legendreSeq n)
    simp only [legendreSeq_eval, legendre_pole] at h₁ h₂
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, mixture_moment hs ht hh hw, power_moment hs ht, sub_self]
  filter_upwards [ae_zero_of_legendre_moments (d := fun x => mixture h w x - sinePower s x)
    hd hm] with x hx
  exact sub_eq_zero.mp hx

theorem continuousOn_sinePower (s : ℝ) : ContinuousOn (sinePower s) (Ico (-1) 1) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (div_pos (sub_pos.mpr hx.2) (by norm_num)).ne'

/-- Continuity off the pole extends the identification to the antipode
and to every interior cosine. -/
theorem identify_of_continuousOn (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w)
    (hc : ContinuousOn (mixture h w) (Ico (-1) 1)) :
    EqOn (mixture h w) (sinePower s) (Ico (-1) 1) :=
  Measure.eqOn_Ico_of_ae_eq volume (mixture_ae_eq_sinePower hs ht hh hw) hc
    (continuousOn_sinePower s)

end Fisher.HeatIdentify
