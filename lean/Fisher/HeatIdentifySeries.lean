-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HeatIdentifyShape

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Polynomial
open Fisher.Spectral (legendre)

namespace Fisher.HeatIdentify

/-! ## Reconstruction from exponentially decaying heat moments

A crude exponential bound on complex Legendre polynomials suffices
because the heat multipliers decay quadratically in the exponent.
Uniform convergence on a complex neighborhood gives smoothness on the
whole closed real interval, including the source. -/

open scoped ContDiff

private def legendreC (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    (-1 : ℂ)^k * (n.choose k : ℂ) * ((n+k).choose n : ℂ) * ((1-z)/2)^k

private lemma legendreC_real (n : ℕ) (x : ℝ) :
    legendreC n x = ↑(legendre n x) := by
  simp [legendreC, legendre, shiftedLegendre]

private lemma nat_pow_bound (n : ℕ) : (n : ℝ) + 1 ≤ 2^n := by
  exact_mod_cast Nat.lt_two_pow_self (n := n)

private lemma legendreC_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ < 2) :
    ‖legendreC n z‖ ≤ 32^n := by
  have hu : ‖(1-z)/2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    have hh := norm_sub_le (1 : ℂ) z
    rw [norm_one] at hh
    linarith
  unfold legendreC
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range (n+1), (2:ℝ)^n * 2^(n+n) * 2^n := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hl : (n.choose k : ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n k
      have hr : ((n+k).choose n : ℝ) ≤ 2^(n+n) := by
        refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (Nat.add_le_add_left hkn n))
        exact_mod_cast Nat.choose_le_two_pow (n+k) n
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul hl hr (by positivity) (by positivity))
        ((pow_le_pow_left₀ (norm_nonneg _) hu k).trans (pow_le_pow_right₀ (by norm_num) hkn))
        (by positivity) (by positivity)
    _ = ((n : ℝ)+1) * (2^n * 2^(n+n) * 2^n) := by simp
    _ ≤ 2^n * (2^n * 2^(n+n) * 2^n) :=
      mul_le_mul_of_nonneg_right (nat_pow_bound n) (by positivity)
    _ = 32^n := by simp only [pow_add, ← mul_pow]; norm_num

private def term (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 * (n : ℝ) + 1) * a n * legendre n x

private def termC (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ↑((2 * (n : ℝ) + 1) * a n) * legendreC n z

private lemma termC_real (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    termC a n x = ↑(term a n x) := by
  simp only [termC, legendreC_real, term, Complex.ofReal_mul]

private lemma termC_bound (a : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 2) :
    ‖termC a n z‖ ≤ 128^n * ‖a n‖ := by
  have hn : 2 * (n : ℝ) + 1 ≤ 4^n := by
    have he := nat_pow_bound (2*n)
    rw [pow_mul, Nat.cast_mul, Nat.cast_ofNat] at he
    norm_num at he
    exact he
  rw [termC, norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ 2*n + 1)]
  calc
    _ ≤ 4^n * ‖a n‖ * 32^n := by gcongr; exact legendreC_bound n hz
    _ = 128^n * ‖a n‖ := by rw [mul_right_comm, ← mul_pow]; norm_num

private lemma complex_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ‖(x : ℂ)‖ < 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_le.mpr hx).trans_lt (by norm_num)

private lemma term_bound (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖term a n x‖ ≤ 128^n * ‖a n‖ := by
  rw [← Complex.norm_real, ← termC_real]
  exact termC_bound a n (complex_mem hx)

private def decay (δ : ℝ) (n : ℕ) : ℝ := Real.exp (-δ * (n * (n+1 : ℝ)))

private lemma summable_decay {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => 128^n * decay δ n) := by
  refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((Real.log 128 + 1) / δ))] with n hn
  have hle := (div_le_iff₀ hδ).mp hn
  have he : (128 : ℝ)^n = Real.exp (n * Real.log 128) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [decay, he, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hn' : 0 ≤ (n : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle hn']

private lemma smooth_series {a : ℕ → ℝ} (ha : Summable (fun n => 128^n * ‖a n‖)) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, term a n x) (Icc (-1 : ℝ) 1) := by
  let U := {z : ℂ | ‖z‖ < 2}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hd : DifferentiableOn ℂ (fun z => ∑' n, termC a n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm ha ?_ hU
      (fun n _ hz => termC_bound a n hz)
    intro n
    unfold termC legendreC
    fun_prop
  have hdc : ContDiffOn ℝ ∞ (fun z => ∑' n, termC a n z) U :=
    (hd.contDiffOn hU).restrict_scalars ℝ
  have he := hdc.comp (Complex.ofRealCLM.contDiff.contDiffOn (n := ∞))
    (show MapsTo Complex.ofRealCLM (Icc (-1 : ℝ) 1) U from fun _ hx => complex_mem hx)
  apply (Complex.reCLM.contDiff.comp_contDiffOn he).congr
  intro x _
  change (∑' n, term a n x) = (∑' n, termC a n x).re
  simp_rw [termC_real, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma integral_series {a : ℕ → ℝ} (ha : Summable (fun n => 128^n * ‖a n‖)) (m : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, legendre m x * (∑' n, term a n x)) = 2 * a m := by
  let F := fun n x => legendre m x * term a n x
  have hi (n : ℕ) : IntegrableOn (F n) (Icc (-1 : ℝ) 1) :=
    ((continuous_legendre m).mul (continuous_const.mul
      (continuous_legendre n))).continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_legendre m).continuousOn
  have hsum : Summable (fun n => ∫ x in Icc (-1 : ℝ) 1, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      ((ha.mul_left B).mul_left ((volume : Measure ℝ).real (Icc (-1) 1)))
    intro n
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (hi n).norm (integrableOn_const (by finiteness))
      measurableSet_Icc ?_
    intro x hx
    rw [show F n x = legendre m x * term a n x from rfl, norm_mul]
    exact mul_le_mul (hB x hx) (term_bound a n hx) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))
  have ht (n : ℕ) : (∫ x in Icc (-1 : ℝ) 1, F n x) = if m = n then 2 * a m else 0 := by
    simp only [F, term, mul_left_comm (legendre m _) ((2 * (n : ℝ) + 1) * a n)]
    rw [integral_const_mul, integral_legendre_mul]
    split
    · next h => subst n; field_simp
    · exact mul_zero _
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm (F := F) hi hsum]
  simp [ht]

private lemma reconstruct {k : Kernel} {a : ℕ → ℝ} (hc : ContinuousOn k (Icc (-1) 1))
    (ha : Summable (fun n => 128^n * ‖a n‖))
    (hm : ∀ n, 1/2 * (∫ x in Icc (-1 : ℝ) 1, legendre n x * k x) = a n) :
    EqOn k (fun x => ∑' n, term a n x) (Icc (-1 : ℝ) 1) := by
  let g := fun x => ∑' n, term a n x
  let d := fun x => k x - g x
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := (smooth_series ha).continuousOn
  have hd : IntegrableOn d (Icc (-1 : ℝ) 1) :=
    (hc.sub hg).integrableOn_compact isCompact_Icc
  have he (n : ℕ) : ∫ x in Icc (-1 : ℝ) 1, legendre n x * d x = 0 := by
    simp only [d, mul_sub]
    rw [integral_sub
      ((hc.integrableOn_compact isCompact_Icc).continuousOn_mul
        (continuous_legendre n).continuousOn isCompact_Icc)
      ((hg.integrableOn_compact isCompact_Icc).continuousOn_mul
        (continuous_legendre n).continuousOn isCompact_Icc)]
    unfold g
    rw [integral_series ha]
    linarith [hm n]
  have h0 : (∫ x in Icc (-1 : ℝ) 1, d x) = 0 := by
    simpa [legendre, shiftedLegendre] using he 0
  have hz : ∀ᵐ x ∂volume.restrict (Ico (-1 : ℝ) 1), d x = 0 := by
    apply ae_zero_of_legendre_moments
      (hd.continuousOn_mul (continuous_const.sub continuous_id).continuousOn isCompact_Icc)
    intro n
    simp_rw [sub_mul, one_mul]
    rw [integral_sub hd (hd.continuousOn_mul (continuous_legendre n).continuousOn isCompact_Icc),
      h0, he, sub_zero]
  rw [restrict_Ico_eq_restrict_Icc] at hz
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num)
    (hz.mono fun _ hx => sub_eq_zero.mp hx) hc hg

/-- Quadratic exponential decay of Legendre moments gives smoothness
right through the endpoints of the cosine interval. -/
theorem smooth_of_heat_moments {k : Kernel} {a : ℕ → ℝ} {δ M : ℝ}
    (hc : ContinuousOn k (Icc (-1) 1)) (hδ : 0 < δ)
    (hb : ∀ n, ‖a n‖ ≤ M * Real.exp (-δ * (n * (n+1 : ℝ))))
    (hm : ∀ n, 1/2 * (∫ x in Icc (-1 : ℝ) 1, legendre n x * k x) = a n) :
    ContDiffOn ℝ ∞ k (Icc (-1 : ℝ) 1) := by
  have ha : Summable (fun n => 128^n * ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((summable_decay hδ).mul_left M)
    intro n
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
  exact (smooth_series ha).congr (reconstruct hc ha hm)

/-! ## The normalized heat series -/

/-- Spherical heat kernel for normalized surface area in the cosine variable. -/
def sphericalHeat (t : ℝ) : Kernel := fun x =>
  ∑' n : ℕ, (2 * (n : ℝ) + 1) * Real.exp (-t * (n * (n+1 : ℝ))) * legendre n x

private lemma summable_heat {t : ℝ} (ht : 0 < t) :
    Summable (fun n => 128^n * ‖decay t n‖) := by
  simpa only [decay, Real.norm_of_nonneg (Real.exp_pos _).le] using summable_decay ht

theorem hasSum_sphericalHeat {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ =>
      (2 * (n : ℝ) + 1) * Real.exp (-t * (n * (n+1 : ℝ))) * legendre n x)
      (sphericalHeat t x) :=
  (Summable.of_norm_bounded (summable_heat ht) (fun n => term_bound (decay t) n hx)).hasSum

theorem contDiffOn_sphericalHeat {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (sphericalHeat t) (Icc (-1 : ℝ) 1) :=
  smooth_series (summable_heat ht)

theorem continuousHeat_sphericalHeat : ContinuousHeat sphericalHeat :=
  fun _ ht => (contDiffOn_sphericalHeat ht).continuousOn

/-- The explicit series is jointly measurable and pointwise nonnegative
at positive times, and has the normalized Legendre moments. -/
theorem heatKernel_sphericalHeat : HeatKernel sphericalHeat := by
  have hm : HeatMoments sphericalHeat := by
    intro t ht n
    change 1/2 * (∫ x in Icc (-1 : ℝ) 1, legendre n x * (∑' i, term (decay t) i x)) =
      decay t n
    rw [integral_series (summable_heat ht)]
    ring
  refine ⟨?_, hm.nonneg continuousHeat_sphericalHeat, hm⟩
  apply Measurable.tsum
  intro n
  exact (measurable_const.mul
    ((measurable_fst.neg.mul measurable_const).exp)).mul
    ((continuous_legendre n).measurable.comp measurable_snd)

/-- Uniqueness of the continuous heat kernel from its Legendre moments. -/
theorem HeatMoments.eq_sphericalHeat {h : ℝ → Kernel} (hh : HeatMoments h)
    (hr : ContinuousHeat h) {t : ℝ} (ht : 0 < t) :
    EqOn (h t) (sphericalHeat t) (Icc (-1 : ℝ) 1) :=
  reconstruct (hr t ht) (summable_heat ht) (hh t ht)

/-- A uniform bound on the heat kernel for all times above any positive
threshold, deduced from its normalized moments. -/
theorem HeatKernel.uniform_bound {h : ℝ → Kernel} (hh : HeatKernel h)
    (hr : ContinuousHeat h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ t ∈ Ioi δ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖h t x‖ ≤ B := by
  refine ⟨∑' n, 128^n * decay δ n, fun t ht x hx => ?_⟩
  have ht' := hδ.trans ht
  rw [hh.moment.eq_sphericalHeat hr ht' hx]
  have hle (n : ℕ) : ‖term (decay t) n x‖ ≤ 128^n * decay δ n := by
    apply (term_bound (decay t) n hx).trans
    unfold decay
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hdt : -t ≤ -δ := neg_le_neg (le_of_lt ht)
    gcongr
  have hj := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (summable_decay hδ)
  exact (norm_tsum_le_tsum_norm hj).trans (hj.tsum_le_tsum hle (summable_decay hδ))

end Fisher.HeatIdentify
