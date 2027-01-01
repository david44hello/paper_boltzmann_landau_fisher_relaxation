-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxCorrection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

/-- A summable series of L² errors gives a single L² majorant and almost
everywhere convergence of the errors to zero. -/
lemma common_majorant (e : ℕ → Density) (he : ∀ n, MemLp (e n) 2 volume)
    (hε : ∀ n, eLpNorm (e n) 2 volume ≤ ENNReal.ofReal ((1/2 : ℝ) ^ n)) :
    ∃ d : Density, MemLp d 2 volume ∧ (∫ v, d v ^ 2) ≤ 4 ∧
      ∀ᵐ v, (∀ n, ‖e n v‖ ≤ d v) ∧ Tendsto (fun n => e n v) atTop (𝓝 0) := by
  have hgeom : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : ∑' n, eLpNorm (e n) 2 volume ≠ ⊤ :=
    ne_of_lt ((tsum_le_tsum hε).trans_lt hgeom.tsum_ofReal_ne_top.lt_top)
  let z : ℕ → Lp ℝ 2 (volume : Measure V) := fun n => (he n).norm.toLp _
  have hZ : ∑' n, ‖z n‖ₑ ≠ ⊤ := by
    simpa only [z, Lp.eNorm_toLp, eLpNorm_norm _ (he _).aestronglyMeasurable] using hs
  have hn (n : ℕ) : ‖z n‖ ≤ (1/2 : ℝ) ^ n := by
    unfold z
    rw [Lp.norm_toLp, eLpNorm_norm _ (he n).aestronglyMeasurable]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hε n))
  have hnorm : ‖∑' n, z n‖ ≤ 2 := by
    have hz := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hn hgeom
    refine (norm_tsum_le_tsum_norm hz).trans ((hz.tsum_le_tsum hn hgeom).trans ?_)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⇑(∑' n, z n), Lp.memLp _, ?_, ?_⟩
  · rw [← norm_two_sq_real (Lp.memLp _), ← toReal_eLpNorm, ← Lp.norm_def]
    nlinarith [norm_nonneg (∑' n, z n)]
  have ha : ∀ᵐ v, ∀ n, z n v = ‖e n v‖ :=
    ae_all_iff.mpr fun n => (he n).norm.coeFn_toLp
  filter_upwards [ha, Lp.coeFn_tsum hZ,
    summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs]
    with v hv hz hsum
  refine ⟨fun n => ?_, hsum.of_norm.tendsto_atTop_zero⟩
  rw [hz]
  simp only [hv]
  exact hsum.le_tsum n (fun _ _ => norm_nonneg _)

/-- Smooth approximation to the absolute value which still vanishes at zero. -/
def smoothAbs (ε t : ℝ) : ℝ := Real.sqrt (t ^ 2 + ε ^ 2) - ε

lemma smoothAbs_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothAbs ε t ∧ smoothAbs ε t ≤ |t| := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ε ^ 2)
  have h' := Real.sqrt_nonneg (t ^ 2 + ε ^ 2)
  unfold smoothAbs
  constructor
  · nlinarith [sq_nonneg t]
  · nlinarith [abs_nonneg t, sq_abs t, mul_nonneg (abs_nonneg t) hε.le]

lemma smoothAbs_test {ε : ℝ} (hε : 0 < ε) {g : Density}
    (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ k : tests, ∀ v, k.val v = smoothAbs ε (g v) := by
  let u := fun v => smoothAbs ε (g v)
  have hu : ContDiff ℝ ∞ u := by
    exact (((hd.pow 2).add contDiff_const).sqrt
      (fun v => by positivity)).sub contDiff_const
  have hc : HasCompactSupport u := by
    apply hk.mono
    intro v hv h
    apply hv
    simp [u, smoothAbs, h, Real.sqrt_sq hε.le]
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hu.continuous
  exact ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup u hu.continuous C hC, hu, hc⟩,
    fun _ => rfl⟩

lemma gauss_mem_two : MemLp gauss 2 volume := by
  apply (memLp_two_iff_integrable_sq continuous_gauss.aestronglyMeasurable).mpr
  obtain ⟨C, hC⟩ := (polynomial_weight 0).bounded
  simp only [Real.rpow_zero, one_mul] at hC
  simp only [sq]
  exact gauss_int.bdd_mul continuous_gauss.aestronglyMeasurable (.of_forall hC)

/-- The cutoff is in L² even when the original ratio is unbounded at infinity. -/
def cutoff (f : Density) (n : ℕ) : Density :=
  fun v => min ‖f v / gauss v‖ ((n : ℝ) * gauss v)

lemma cutoff_mem_two {f : Density} (hf : Normalized f) (n : ℕ) :
    MemLp (cutoff f n) 2 volume := by
  apply (gauss_mem_two.const_mul (n : ℝ)).mono'
  · have h := (int_of_normalized hf).aemeasurable
    have hm := continuous_gauss.measurable
    exact ((h.div hm.aemeasurable).norm.min (aemeasurable_const.mul
      hm.aemeasurable)).aestronglyMeasurable
  · filter_upwards with v
    rw [cutoff, Real.norm_of_nonneg (le_min (norm_nonneg _)
      (mul_nonneg (by positivity) (gauss_pos v).le))]
    exact min_le_right _ _

lemma cutoff_limit (f : Density) (v : V) (hv : 0 ≤ f v) :
    Tendsto (fun n => cutoff f n v) atTop (𝓝 (f v / gauss v)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (f v / gauss v / gauss v))] with n hn
  rw [cutoff, Real.norm_of_nonneg (div_nonneg hv (gauss_pos v).le),
    min_eq_left ((div_le_iff₀ (gauss_pos v)).mp hn)]

/-- One sequence, chosen without reference to any polynomial or exponential
order. All excess above the datum is controlled by a single L² error times
the Maxwellian. -/
theorem compact_ratios {f : Density} (hf : Normalized f) :
    ∃ (k : ℕ → tests) (d : Density), MemLp d 2 volume ∧ (∫ v, d v ^ 2) ≤ 4 ∧
      (∀ n v, 0 ≤ (k n).val v) ∧
      ∀ᵐ v, (∀ n, (k n).val v * gauss v ≤ f v + d v * gauss v) ∧
        Tendsto (fun n => (k n).val v * gauss v) atTop (𝓝 (f v)) := by
  let ε := fun n : ℕ => (1/2 : ℝ) ^ n
  have hp (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose g hk hd herror using fun n => (cutoff_mem_two hf n).exist_eLpNorm_sub_le
    (by norm_num) (by norm_num) (hp n)
  let e := fun n => cutoff f n - g n
  have he (n : ℕ) : MemLp (e n) 2 volume :=
    (cutoff_mem_two hf n).sub ((hd n).continuous.memLp_of_hasCompactSupport (hk n))
  obtain ⟨d, hD, hnorm, h⟩ := common_majorant e he herror
  choose k hK using fun n => smoothAbs_test (hp n) (hd n) (hk n)
  refine ⟨k, d, hD, hnorm, fun n v => by rw [hK]; exact (smoothAbs_bounds (hp n) _).1, ?_⟩
  filter_upwards [hf.nonneg, h] with v hv h
  have hm := gauss_pos v
  have hr := div_nonneg hv hm.le
  have heq (n : ℕ) : g n v = cutoff f n v - e n v := by simp [e]
  constructor
  · intro n
    have h1 : ‖cutoff f n v‖ ≤ f v / gauss v := by
      rw [cutoff, Real.norm_of_nonneg (le_min (norm_nonneg _)
        (mul_nonneg (by positivity) hm.le)), Real.norm_of_nonneg hr]
      exact min_le_left _ _
    have h2 : (k n).val v ≤ f v / gauss v + d v := by
      rw [hK]
      refine (smoothAbs_bounds (hp n) _).2.trans ?_
      rw [heq, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add h1 (h.1 n))
    simpa only [add_mul, div_mul_cancel₀ _ hm.ne'] using mul_le_mul_of_nonneg_right h2 hm.le
  · have hg : Tendsto (fun n => g n v) atTop (𝓝 (f v / gauss v)) := by
      simp_rw [heq]
      simpa using (cutoff_limit f v hv).sub h.2
    have hε : Tendsto ε atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simp_rw [hK, smoothAbs]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq hr, sub_zero, div_mul_cancel₀ _ hm.ne'] using
      ((((hg.pow 2).add (hε.pow 2)).sqrt).sub hε).mul_const (gauss v)

end Fisher.InitApprox
