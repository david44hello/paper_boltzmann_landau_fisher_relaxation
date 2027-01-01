-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HeatIdentifyMoments

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Polynomial
open Fisher.Spectral (legendre)

namespace Fisher.HeatIdentify

/-- Spatial continuity of each positive-time heat kernel. -/
def ContinuousHeat (h : ℝ → Kernel) : Prop :=
  ∀ t, 0 < t → ContinuousOn (h t) (Icc (-1) 1)

/-! ## Radial monotonicity from heat moments

Test against the probability densities proportional to `((1+x)/2)^m`.
Their heat evolutions satisfy a triangular system with nonnegative
off-diagonal coefficients. This gives a positivity criterion for heat
averages of continuous functions, and hence monotonicity in the cosine. -/

private def rate (n : ℕ) : ℝ := n * (n + 1 : ℝ)

private def coeff (n k : ℕ) : ℝ :=
  (-1 : ℝ)^n * ((-1 : ℝ)^k * n.choose k * (n + k).choose n)

private lemma expansion (n : ℕ) (u : ℝ) :
    legendre n (2*u - 1) = ∑ k ∈ Finset.range (n + 1), coeff n k * u^k := by
  rw [legendre, shiftedLegendre_eval_symm,
    show 1 - (1 - (2*u - 1))/2 = u by ring]
  simp [shiftedLegendre, coeff, Finset.mul_sum, mul_assoc]

private lemma coeff_step {n k : ℕ} (hk : k ≤ n) :
    ((k : ℝ) + 1)^2 * coeff n (k+1) = (rate k - rate n) * coeff n k := by
  have ha := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  have hb := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (n+k) n)
  rw [show n + k + 1 - n = k + 1 by omega] at hb
  push_cast [Nat.cast_sub hk] at ha hb
  rw [coeff, coeff, ← Nat.add_assoc, pow_succ, rate, rate]
  calc
    _ = -((-1 : ℝ)^n * (-1 : ℝ)^k) *
        ((n.choose (k + 1) : ℝ) * (k + 1)) *
        (((n + k + 1).choose n : ℝ) * (k + 1)) := by ring
    _ = _ := by rw [ha, ← hb]; ring

private def avg (m : ℕ) (f : Kernel) : ℝ :=
  ((m : ℝ) + 1) / 2 * ∫ x in Icc (-1 : ℝ) 1, ((1+x)/2)^m * f x

private lemma avg_eq (m : ℕ) (f : Kernel) :
    avg m f = ((m : ℝ) + 1) * ∫ u in (0 : ℝ)..1, u^m * f (2*u-1) := by
  have he := intervalIntegral.integral_comp_mul_sub
    (fun x : ℝ => ((1+x)/2)^m * f x) (a := (0 : ℝ)) (b := 1) (by norm_num : (2 : ℝ) ≠ 0) 1
  norm_num only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul,
    show ∀ u : ℝ, (1+(2*u-1))/2 = u from fun u => by ring] at he
  rw [avg, he, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    restrict_Ioc_eq_restrict_Icc]
  ring

private def piece (m n k : ℕ) : ℝ :=
  coeff n k * (((m : ℝ) + 1) / (m + (k : ℝ) + 1))

private lemma avg_legendre (m n : ℕ) :
    avg m (legendre n) = ∑ k ∈ Finset.range (n+1), piece m n k := by
  rw [avg_eq]
  simp_rw [expansion, Finset.mul_sum, mul_left_comm (_ ^ m) (coeff n _) _, ← pow_add]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (show Continuous (fun u : ℝ => coeff n k * u^(m+k)) by fun_prop).intervalIntegrable
      _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega), sub_zero,
    Nat.cast_add, piece]
  ring

private def flux (m n k : ℕ) : ℝ :=
  ((m : ℝ)+1) * coeff n k * (k : ℝ)^2 / (m + (k : ℝ))

private lemma piece_step (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    rate m * (piece m n k - piece (m-1) n k) - rate n * piece m n k =
      flux m n (k+1) - flux m n k := by
  have hnext : flux m n (k+1) =
      ((m : ℝ)+1) * ((rate k - rate n) * coeff n k) / (m + (k : ℝ) + 1) := by
    rw [← coeff_step hk, flux, Nat.cast_succ]
    ring
  rw [hnext]
  unfold piece flux rate
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    by_cases hk' : k = 0
    · subst k; simp
    · have : (0 : ℝ) < k := by positivity
      field_simp
      ring
  · rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have : (0 : ℝ) < m := by positivity
    rw [show (m : ℝ) - 1 + k + 1 = m + (k : ℝ) by ring]
    field_simp
    ring

/-- The coefficient recurrence telescopes after integration against the
power density. This is the action of the spherical Laplacian on the averages. -/
private lemma avg_step (m n : ℕ) :
    rate m * (avg m (legendre n) - avg (m-1) (legendre n)) =
      rate n * avg m (legendre n) := by
  rw [← sub_eq_zero, avg_legendre, avg_legendre, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  trans ∑ k ∈ Finset.range (n+1), (flux m n (k+1) - flux m n k)
  · exact Finset.sum_congr rfl fun k hk => piece_step m
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub]
  simp [flux, coeff]

private lemma avg_limit (n : ℕ) :
    Tendsto (fun m => avg m (legendre n)) atTop (𝓝 1) := by
  have hsum : (∑ k ∈ Finset.range (n+1), coeff n k * 1) = 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, legendre_pole] using (expansion n 1).symm
  simp_rw [avg_legendre]
  rw [← hsum]
  refine tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ?_
  have ht := tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) ((k : ℝ) + 1) 1 one_ne_zero
  simp only [one_mul, div_one] at ht
  exact ht.congr' (Eventually.of_forall fun m => by dsimp; ring)

private lemma avg_integrable (m : ℕ) {f : Kernel} (hf : ContinuousOn f (Icc (-1) 1)) :
    IntegrableOn (fun x => ((1+x)/2)^m * f x) (Icc (-1 : ℝ) 1) :=
  ((show Continuous (fun x : ℝ => ((1+x)/2)^m) by fun_prop).continuousOn.mul hf).integrableOn_compact
    isCompact_Icc

private lemma avg_add (m : ℕ) {f g : Kernel}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    avg m (fun x => f x + g x) = avg m f + avg m g := by
  simp only [avg, mul_add]
  rw [integral_add (avg_integrable m hf) (avg_integrable m hg), mul_add]

private lemma avg_mul (m : ℕ) (r : ℝ) (f : Kernel) :
    avg m (fun x => r * f x) = r * avg m f := by
  unfold avg
  simp_rw [mul_left_comm (_ ^ m) r, integral_const_mul]
  ring

private lemma avg_mono (m : ℕ) {f g : Kernel}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hle : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) :
    avg m f ≤ avg m g := by
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (avg_integrable m hf) (avg_integrable m hg) measurableSet_Icc ?_)
    (by positivity)
  intro x hx
  exact mul_le_mul_of_nonneg_left (hle x hx)
    (pow_nonneg (div_nonneg (by linarith [hx.1]) (by norm_num)) _)

/-- The averages of a heat-evolved polynomial satisfy the pure death
equations with rates `m(m+1)`. Only a finite Legendre expansion is needed. -/
private lemma heat_averages {h : ℝ → Kernel} (hh : HeatMoments h) {t : ℝ} (ht : 0 < t)
    (p : ℝ[X]) :
    ∃ A : ℕ → ℝ → ℝ, (∀ m, A m 0 = avg m (fun x => p.eval x)) ∧
      (∀ m u, HasDerivAt (A m) (rate m * (A (m-1) u - A m u)) u) ∧
      Tendsto (fun m => A m t) atTop
        (𝓝 (1/2 * ∫ x in Icc (-1 : ℝ) 1, p.eval x * h t x)) := by
  have hspan := mem_span_legendre p
  induction hspan using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    simp only [legendreSeq_eval]
    refine ⟨fun m u => avg m (legendre n) * Real.exp (-u * rate n),
      fun m => by simp, ?_, ?_⟩
    · intro m u
      have hd := ((((hasDerivAt_id' u).neg).mul_const (rate n)).exp).const_mul
        (avg m (legendre n))
      convert hd using 1
      linear_combination -Real.exp (-u * rate n) * avg_step m n
    · rw [hh t ht n]
      simpa only [one_mul, rate] using (avg_limit n).mul_const (Real.exp (-t * rate n))
  | zero =>
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · simp [avg]
    · simpa using (fun _ : ℕ => fun u : ℝ => hasDerivAt_const u (0 : ℝ))
    · simp
  | add p q _ _ hp hq =>
    obtain ⟨A, hA, dA, lA⟩ := hp
    obtain ⟨B, hB, dB, lB⟩ := hq
    refine ⟨fun m u => A m u + B m u, ?_, ?_, ?_⟩
    · intro m
      simp only [eval_add, hA, hB]
      exact (avg_add m p.continuous.continuousOn q.continuous.continuousOn).symm
    · intro m u
      convert (dA m u).add (dB m u) using 1
      ring
    · simp only [eval_add, add_mul]
      rw [integral_add ((hh.integrable ht).continuousOn_mul p.continuous.continuousOn isCompact_Icc)
        ((hh.integrable ht).continuousOn_mul q.continuous.continuousOn isCompact_Icc), mul_add]
      exact lA.add lB
  | smul r p _ hp =>
    obtain ⟨A, hA, dA, lA⟩ := hp
    refine ⟨fun m u => r * A m u, ?_, ?_, ?_⟩
    · intro m
      simp only [eval_smul, smul_eq_mul, hA, avg_mul]
    · intro m u
      convert (dA m u).const_mul r using 1
      ring
    · simp only [eval_smul, smul_eq_mul, mul_assoc, integral_const_mul]
      rw [mul_left_comm (1/2 : ℝ) r]
      exact lA.const_mul r

private lemma averages_nonneg {A : ℕ → ℝ → ℝ} (hA : ∀ m, 0 ≤ A m 0)
    (dA : ∀ m u, HasDerivAt (A m) (rate m * (A (m-1) u - A m u)) u) (m : ℕ) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ A m t := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let F := fun u => Real.exp (u * rate m) * A m u
    have hd (u : ℝ) : HasDerivAt F (Real.exp (u * rate m) * rate m * A (m-1) u) u := by
      convert (((hasDerivAt_id' u).mul_const (rate m)).exp).mul (dA m u) using 1
      ring
    have hmono : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hd u).deriv]
      by_cases hm : m = 0
      · simp [hm, rate]
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold rate; positivity))
          (ih (m-1) (by omega) u (interior_subset hu))
    intro t ht
    have h0 : 0 ≤ F 0 := by simpa [F] using hA m
    exact nonneg_of_mul_nonneg_right (h0.trans (hmono (mem_Ici.mpr le_rfl) ht ht))
      (Real.exp_pos _)

private lemma integral_poly_nonneg {h : ℝ → Kernel} (hh : HeatMoments h) {t : ℝ}
    (ht : 0 < t) (p : ℝ[X]) (hp : ∀ m, 0 ≤ avg m (fun x => p.eval x)) :
    0 ≤ ∫ x in Icc (-1 : ℝ) 1, p.eval x * h t x := by
  obtain ⟨A, hA, dA, lA⟩ := heat_averages hh ht p
  have hn := averages_nonneg (A := A) (fun m => (hA m).symm ▸ hp m) dA
  exact nonneg_of_mul_nonneg_right (ge_of_tendsto' lA (fun m => hn m t ht.le)) (by norm_num)

private lemma integral_test_nonneg {h : ℝ → Kernel} (hh : HeatMoments h) {t : ℝ}
    (ht : 0 < t) {f : Kernel} (hf : ContinuousOn f (Icc (-1) 1)) (ha : ∀ m, 0 ≤ avg m f) :
    0 ≤ ∫ x in Icc (-1 : ℝ) 1, f x * h t x := by
  by_contra! hn
  let M := ∫ x in Icc (-1 : ℝ) 1, ‖h t x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let ε := -(∫ x in Icc (-1 : ℝ) 1, f x * h t x) / (2*M + 1)
  have hε : 0 < ε := div_pos (neg_pos.mpr hn) (by linarith)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn _ _ f hf ε hε
  let q := p + C ε
  have hq := integral_poly_nonneg hh ht q fun m => (ha m).trans
    (avg_mono m hf q.continuous.continuousOn (by
      intro x hx
      simp only [q, eval_add, eval_C]
      linarith [(abs_lt.mp (hp x hx)).1]))
  have hi := (hh.integrable ht).continuousOn_mul hf isCompact_Icc
  have hle : ‖∫ x in Icc (-1 : ℝ) 1, q.eval x * h t x - f x * h t x‖ ≤ (2*ε) * M := by
    unfold M
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hh.integrable ht).norm.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← sub_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [q, eval_add, eval_C, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_lt.mp (hp x hx)).1, (abs_lt.mp (hp x hx)).2]
  rw [integral_sub ((hh.integrable ht).continuousOn_mul q.continuous.continuousOn isCompact_Icc)
    hi, Real.norm_eq_abs] at hle
  have he : ε * (2*M + 1) = -(∫ x in Icc (-1 : ℝ) 1, f x * h t x) :=
    div_mul_cancel₀ _ (by linarith)
  replace hle := (le_abs_self _).trans hle
  linarith

private lemma positive_integral {f : Kernel} (hc : ContinuousOn f (Icc (-1) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hp : 0 < f x) : 0 < ∫ x in Icc (-1 : ℝ) 1, f x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] f :=
    (ae_restrict_mem measurableSet_Icc).mono hn
  refine (integral_nonneg_of_ae hnn).lt_of_ne fun hz => hp.ne' ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn
    (hc.integrableOn_compact isCompact_Icc)).mp hz.symm
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) he hc continuousOn_const hx

/-- Nonnegativity of a continuous representative follows from the heat moments. -/
theorem HeatMoments.nonneg {h : ℝ → Kernel} (hh : HeatMoments h) (hc : ContinuousHeat h)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ h t x := by
  by_contra! hneg
  let f := fun y => max 0 (-h t y)
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := continuousOn_const.sup (hc t ht).neg
  have hi := integral_test_nonneg hh ht hf (fun m => by
    unfold avg
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg (pow_nonneg (by linarith [hy.1]) _) (le_max_left ..))
  have hp : 0 < ∫ y in Icc (-1 : ℝ) 1, -(f y * h t y) := by
    refine positive_integral (hf.mul (hc t ht)).neg ?_ hx ?_
    · intro y _
      rcases le_total (h t y) 0 with hy | hy
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (le_max_left ..) hy)
      · simp [f, max_eq_left (neg_nonpos.mpr hy)]
    · exact neg_pos.mpr (mul_neg_of_pos_of_neg
        ((neg_pos.mpr hneg).trans_le (le_max_right ..)) hneg)
  rw [integral_neg] at hp
  exact hi.not_gt (neg_pos.mp hp)

/-- A test with zero mean, negative to the left of `z` and positive to its
right, has nonnegative heat average. -/
private lemma one_crossing {h : ℝ → Kernel} (hh : HeatKernel h) {t : ℝ} (ht : 0 < t)
    {f : Kernel} (hf : ContinuousOn f (Icc (-1) 1))
    (h0 : (∫ u in Icc (-1 : ℝ) 1, f u) = 0)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hl : ∀ u, f u < 0 → u ≤ z) (hr : ∀ u, 0 < f u → z ≤ u) :
    0 ≤ ∫ u in Icc (-1 : ℝ) 1, f u * h t u := by
  apply integral_test_nonneg hh.moment ht hf
  intro m
  let a := ((1+z)/2)^m
  have hi : IntegrableOn (fun u => a * f u) (Icc (-1 : ℝ) 1) :=
    (hf.integrableOn_compact isCompact_Icc).const_mul _
  refine mul_nonneg (by positivity) ?_
  rw [← show (∫ u in Icc (-1 : ℝ) 1, a * f u) = 0 by rw [integral_const_mul, h0, mul_zero]]
  refine setIntegral_mono_on hi (avg_integrable m hf) measurableSet_Icc ?_
  intro u hu
  have hp : 0 ≤ (1 + u) / 2 := by linarith [hu.1]
  have hq : 0 ≤ (1 + z) / 2 := by linarith [hz.1]
  unfold a
  rcases lt_trichotomy (f u) 0 with hneg | he | hpos
  · exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hp (by linarith [hl u hneg]) m) hneg.le
  · simp [he]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq (by linarith [hr u hpos]) m) hpos.le

/-- The normalized heat moments force every continuous representative
to be nondecreasing in the cosine. -/
theorem HeatKernel.monotoneOn {h : ℝ → Kernel} (hh : HeatKernel h) {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn (h t) (Icc (-1) 1)) : MonotoneOn (h t) (Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  by_contra! hlt
  obtain ⟨z, hxz, hzy⟩ := exists_between (hxy.lt_of_ne (fun he => hlt.ne (by rw [he])))
  obtain ⟨c, hyc, hcx⟩ := exists_between hlt
  let L := fun u => max 0 (z-u) * max 0 (h t u-c)
  let R := fun u => max 0 (u-z) * max 0 (c-h t u)
  have hL : ContinuousOn L (Icc (-1) 1) :=
    (continuousOn_const.sup (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_const.sup (hc.sub continuousOn_const))
  have hR : ContinuousOn R (Icc (-1) 1) :=
    (continuousOn_const.sup (continuousOn_id.sub continuousOn_const)).mul
      (continuousOn_const.sup (continuousOn_const.sub hc))
  have nL (u) : 0 ≤ L u := mul_nonneg (le_max_left ..) (le_max_left ..)
  have nR (u) : 0 ≤ R u := mul_nonneg (le_max_left ..) (le_max_left ..)
  let a := ∫ u in Icc (-1 : ℝ) 1, L u
  let b := ∫ u in Icc (-1 : ℝ) 1, R u
  have ha : 0 < a := positive_integral hL (fun u _ => nL u) hx
    (mul_pos ((sub_pos.mpr hxz).trans_le (le_max_right ..))
      ((sub_pos.mpr hcx).trans_le (le_max_right ..)))
  have hb : 0 < b := positive_integral hR (fun u _ => nR u) hy
    (mul_pos ((sub_pos.mpr hzy).trans_le (le_max_right ..))
      ((sub_pos.mpr hyc).trans_le (le_max_right ..)))
  let f := fun u => a * R u - b * L u
  have hf : ContinuousOn f (Icc (-1) 1) :=
    (continuousOn_const.mul hR).sub (continuousOn_const.mul hL)
  have h0 : (∫ u in Icc (-1 : ℝ) 1, f u) = 0 := by
    unfold f
    rw [integral_sub ((hR.integrableOn_compact isCompact_Icc).const_mul _)
      ((hL.integrableOn_compact isCompact_Icc).const_mul _),
      integral_const_mul, integral_const_mul]
    change a*b - b*a = 0
    ring
  have pair {a b : ℝ} (hp : 0 < max 0 a * max 0 b) : 0 < a ∧ 0 < b := by
    have ha' := pos_of_mul_pos_left hp (le_max_left ..)
    have hb' := pos_of_mul_pos_right hp (le_max_left ..)
    simpa only [lt_max_iff, lt_self_iff_false, false_or] using And.intro ha' hb'
  have hl (u) (hu : f u < 0) : u < z ∧ c < h t u := by
    have hl' : 0 < L u := pos_of_mul_pos_right
      ((mul_nonneg ha.le (nR u)).trans_lt (sub_neg.mp hu)) hb.le
    exact ⟨sub_pos.mp (pair hl').1, sub_pos.mp (pair hl').2⟩
  have hr (u) (hu : 0 < f u) : z < u ∧ h t u < c := by
    have hr' : 0 < R u := pos_of_mul_pos_right
      ((mul_nonneg hb.le (nL u)).trans_lt (sub_pos.mp hu)) ha.le
    exact ⟨sub_pos.mp (pair hr').1, sub_pos.mp (pair hr').2⟩
  have hpos : 0 < ∫ u in Icc (-1 : ℝ) 1, f u * (c - h t u) := by
    refine positive_integral (hf.mul (continuousOn_const.sub hc)) ?_ hy ?_
    · intro u _
      rcases lt_trichotomy (f u) 0 with hneg | he | hp
      · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr (hl u hneg).2.le)
      · simp [he]
      · exact mul_nonneg hp.le (sub_nonneg.mpr (hr u hp).2.le)
    · refine mul_pos ?_ (sub_pos.mpr hyc)
      have hLy : L y = 0 := by simp [L, max_eq_left (sub_nonpos.mpr hzy.le)]
      rw [show f y = a * R y - b * L y from rfl, hLy, mul_zero, sub_zero]
      exact mul_pos ha (mul_pos ((sub_pos.mpr hzy).trans_le (le_max_right ..))
        ((sub_pos.mpr hyc).trans_le (le_max_right ..)))
  have hi := hf.integrableOn_compact (μ := volume) isCompact_Icc
  simp_rw [mul_sub] at hpos
  rw [integral_sub (hi.mul_const c) ((hh.moment.integrable ht).continuousOn_mul hf isCompact_Icc),
    integral_mul_const, h0, zero_mul] at hpos
  exact (one_crossing hh ht hf h0 ⟨hx.1.trans hxz.le, hzy.le.trans hy.2⟩
    (fun u hu => (hl u hu).1.le) (fun u hu => (hr u hu).1.le)).not_gt (sub_pos.mp hpos)

/-! ## Orthogonality and normalization

The same triangular recurrence determines the normalization constants
for the heat series. -/

theorem continuous_legendre (n : ℕ) : Continuous (legendre n) := by
  rw [← funext (legendreSeq_eval n)]
  exact (legendreSeq n).continuous

private lemma step_succ (m n : ℕ) :
    rate (m+1) * avg m (legendre n) =
      (rate (m+1) - rate n) * avg (m+1) (legendre n) := by
  have he := avg_step (m+1) n
  rw [Nat.add_sub_cancel] at he
  linarith

private lemma rate_lt {m n : ℕ} (hm : m < n) : rate m < rate n := by
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  unfold rate
  gcongr

private lemma avg_vanish {m n : ℕ} (hm : m < n) : avg m (legendre n) = 0 := by
  induction m with
  | zero =>
    have he := avg_step 0 n
    have hpos : 0 < rate n := by simpa only [rate, Nat.cast_zero, zero_mul] using rate_lt hm
    rw [show rate 0 = 0 by simp [rate], zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hpos.ne'
  | succ m ih =>
    have he := step_succ m n
    rw [ih (by omega), mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr (rate_lt hm).ne)

/-- Adjacent degrees satisfy the same recurrence in the averaging index
after rescaling. The absolute difference is nondecreasing and tends to zero. -/
private lemma avg_next (n : ℕ) :
    avg (n+1) (legendre (n+1)) =
      (((n+1 : ℕ) : ℝ) - n) / (((n+1 : ℕ) : ℝ) + n + 2) * avg (n+1) (legendre n) := by
  let r := fun m : ℕ => ((m : ℝ) - n) / (m + (n : ℝ) + 2)
  let D := fun m => avg m (legendre (n+1)) - r m * avg m (legendre n)
  have hstep (m : ℕ) : rate (m+1) * D m =
      (rate (m+1) - rate (n+1)) * D (m+1) := by
    unfold D
    rw [mul_sub, step_succ, mul_left_comm (rate _) (r m), step_succ, mul_sub, sub_right_inj]
    unfold r rate
    push_cast
    field_simp
    ring
  have hr : Tendsto r atTop (𝓝 1) := by
    have hl := tendsto_add_mul_div_add_mul_atTop_nhds (-(n : ℝ)) ((n : ℝ) + 2) 1 one_ne_zero
    rw [div_one] at hl
    exact hl.congr' (Eventually.of_forall fun m => by unfold r; ring)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_one, sub_self] using (avg_limit (n+1)).sub (hr.mul (avg_limit n))
  have hmono (m : ℕ) (hm : n+1 ≤ m) : |D (n+1)| ≤ |D m| := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      apply ih.trans
      have hh := congrArg abs (hstep m)
      have hl := rate_lt (show n + 1 < m + 1 by omega)
      have hr' : 0 < rate (m+1) := by unfold rate; positivity
      rw [abs_mul, abs_mul, abs_of_pos hr', abs_of_pos (sub_pos.mpr hl)] at hh
      apply le_of_mul_le_mul_left _ hr'
      rw [hh]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by unfold rate; positivity)) (abs_nonneg _)
  have hh : |D (n+1)| ≤ |(0 : ℝ)| :=
    ge_of_tendsto hD.abs ((eventually_ge_atTop (n+1)).mono hmono)
  rw [abs_zero, abs_nonpos_iff] at hh
  exact sub_eq_zero.mp hh

private lemma diagonal_avg (n : ℕ) :
    (Nat.centralBinom n : ℝ) * (2*n+1) * avg n (legendre n) = n+1 := by
  induction n with
  | zero =>
    have h : legendre 0 = fun _ => 1 := by ext; simp [legendre, shiftedLegendre]
    norm_num [h, avg_eq, Nat.centralBinom]
  | succ n ih =>
    have he := step_succ n n
    unfold rate at he
    push_cast at he
    have hd : 2 * avg (n+1) (legendre n) = ((n : ℝ)+2) * avg n (legendre n) := by
      apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
      linear_combination -he
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hc
    rw [avg_next]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) + 1 = (n : ℝ) + 1 + n + 2 by ring]
    have hpos : (n : ℝ) + 1 + n + 2 ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 - n = 1 by ring, ← mul_assoc, mul_assoc _ ((n : ℝ) + 1 + n + 2),
      mul_one_div_cancel hpos, mul_one]
    apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
    rw [← mul_assoc, hc]
    calc
      _ = (Nat.centralBinom n : ℝ) * (2*n+1) * (2 * avg (n+1) (legendre n)) := by ring
      _ = _ := by rw [hd, mul_left_comm ((Nat.centralBinom n : ℝ) * _) _, ih]; ring

private lemma integral_legendre_le {m n : ℕ} (hm : m ≤ n) :
    (∫ x in Icc (-1 : ℝ) 1, legendre m x * legendre n x) =
      if m = n then 2 / (2*n + 1 : ℝ) else 0 := by
  have he (x : ℝ) : legendre m x * legendre n x =
      ∑ k ∈ Finset.range (m+1), coeff m k * (((1+x)/2)^k * legendre n x) := by
    have h := expansion m ((1+x)/2)
    rw [show 2 * ((1+x)/2) - 1 = x by ring] at h
    rw [h, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ =>
    (avg_integrable k (continuous_legendre n).continuousOn).const_mul _),
    Finset.sum_range_succ]
  have hv (k : ℕ) (hk : k < n) :
      (∫ x in Icc (-1 : ℝ) 1, coeff m k * (((1+x)/2)^k * legendre n x)) = 0 := by
    rw [integral_const_mul]
    have h := avg_vanish hk
    unfold avg at h
    rw [(mul_eq_zero.mp h).resolve_left (by positivity), mul_zero]
  rw [Finset.sum_eq_zero (fun k hk => hv k ((Finset.mem_range.mp hk).trans_le hm)), zero_add]
  split
  · next h =>
    subst m
    have hcoeff : coeff n n = (Nat.centralBinom n : ℝ) := by
      rw [coeff, Nat.choose_self, Nat.cast_one, mul_one, ← mul_assoc, ← mul_pow]
      simp [Nat.centralBinom, two_mul]
    rw [integral_const_mul, hcoeff, eq_div_iff (by positivity)]
    have hh := diagonal_avg n
    unfold avg at hh
    apply mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
    linear_combination 2 * hh
  · next h => exact hv m (lt_of_le_of_ne hm h)

/-- Legendre orthogonality for Lebesgue measure in the cosine variable. -/
theorem integral_legendre_mul (m n : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, legendre m x * legendre n x) =
      if m = n then 2 / (2*n + 1 : ℝ) else 0 := by
  rcases le_or_gt m n with h | h
  · exact integral_legendre_le h
  · simp_rw [mul_comm (legendre m _) (legendre n _)]
    rw [integral_legendre_le h.le, ite_eq_right h.ne, ite_eq_right h.ne']

end Fisher.HeatIdentify
