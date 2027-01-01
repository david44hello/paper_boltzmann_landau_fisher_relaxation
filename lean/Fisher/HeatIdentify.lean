-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HeatIdentifySeries

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Fisher.Spectral (legendre)
open scoped ContDiff

namespace Fisher.HeatIdentify

variable {s : ℝ} {h : ℝ → Kernel} {w : Kernel}

/-! # Exact heat subordination and convergence of the cutoffs

The first compensated moment gives a finite measure. Equality of all the
compensated moments identifies the mixture almost everywhere. Monotonicity
in the cosine supplies an integrable majorant around every point below
the pole. The positive-time cutoffs are smooth by spectral decay, and
Dini's theorem gives uniform convergence on compact intervals off the pole.
-/

private lemma section_measurable (hh : HeatKernel h) (hw : BernsteinWeight s w) (x : ℝ) :
    Measurable (fun t => h t x * w t) :=
  (hh.measurable.comp (measurable_id.prodMk measurable_const)).mul hw.measurable

private lemma section_bound (hh : HeatKernel h) (hw : BernsteinWeight s w)
    (hr : ContinuousHeat h) {x y t : ℝ} (ht : 0 < t) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hxy : x ≤ y) :
    ‖h t x * w t‖ ≤ h t y * w t := by
  rw [Real.norm_of_nonneg (mul_nonneg (hh.nonneg t ht x hx) (hw.nonneg t ht))]
  exact mul_le_mul_of_nonneg_right (hh.monotoneOn ht (hr t ht) hx hy hxy) (hw.nonneg t ht)

/-- A finite section to the right dominates the mixture locally, including
at the antipode. This avoids a separate small-time Gaussian estimate. -/
theorem integrable_off_pole (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    IntegrableOn (fun t => h t x * w t) (Ioi (0 : ℝ)) := by
  have hsub : Ioo x 1 ⊆ Ico (-1 : ℝ) 1 :=
    fun _ hy => ⟨hx.1.trans hy.1.le, hy.2⟩
  obtain ⟨y, hy, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.2)).ne'
    (ae_restrict_of_ae_restrict_of_subset hsub (mixture_ae_eq_sinePower hs ht hh hw))
  have hi : IntegrableOn (fun t => h t y * w t) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    change mixture h w y ≠ 0
    rw [he]
    exact (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hy.2) (by norm_num)) _).ne'
  refine Integrable.mono' hi (section_measurable hh hw x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact section_bound hh hw hr ht' (Ico_subset_Icc_self hx)
    (Ico_subset_Icc_self (hsub hy)) hy.1.le

/-- Continuity of the integral with any nonnegative lower cutoff, including zero. -/
theorem continuousOn_off_pole (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousOn (fun x => ∫ t in Ioi δ, h t x * w t) (Ico (-1 : ℝ) 1) := by
  intro x hx
  obtain ⟨y, hxy, hy⟩ := exists_between hx.2
  have hym : y ∈ Ico (-1 : ℝ) 1 := ⟨hx.1.trans hxy.le, hy⟩
  refine continuousWithinAt_of_dominated (F := fun x t => h t x * w t)
    (Eventually.of_forall fun z => (section_measurable hh hw z).aestronglyMeasurable)
    ?_ ((integrable_off_pole hs ht hh hw hr hym).mono_set (Ioi_subset_Ioi hδ)) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
      with z hz hzy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact section_bound hh hw hr (hδ.trans_lt ht') (Ico_subset_Icc_self hz)
      (Ico_subset_Icc_self hym) (le_of_lt hzy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact ((hr t (hδ.trans_lt ht')).mono Ico_subset_Icc_self x hx).mul
      continuousWithinAt_const

/-- Exact heat subordination of the sine-power angular kernel at every
cosine away from the source, including `x = -1`. -/
theorem identify (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h) {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    (∫ t in Ioi (0 : ℝ), h t x * w t) = sinePower s x :=
  identify_of_continuousOn hs ht hh hw (continuousOn_off_pole hs ht hh hw hr le_rfl) hx

/-- Exact subordination for the explicit normalized spherical heat series.
The only kernel data supplied here are the Bernstein weight and its identity. -/
theorem identify_sphericalHeat (hs : 0 < s) (ht : s < 1) (hw : BernsteinWeight s w)
    {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    (∫ t in Ioi (0 : ℝ), sphericalHeat t x * w t) = sinePower s x :=
  identify hs ht heatKernel_sphericalHeat hw continuousHeat_sphericalHeat hx

/-! ## Cutoff convergence -/

/-- The heat mixture with the times below `δ` removed. -/
def cutoff (h : ℝ → Kernel) (w : Kernel) (δ : ℝ) : Kernel :=
  fun x => ∫ t in Ioi δ, h t x * w t

private lemma cutoff_le (hh : HeatKernel h) (hw : BernsteinWeight s w)
    {x δ ε : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hi : IntegrableOn (fun t => h t x * w t) (Ioi δ)) :
    cutoff h w ε x ≤ cutoff h w δ x := by
  refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ h => Ioi_subset_Ioi hδε h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact mul_nonneg (hh.nonneg t (hδ.trans_lt ht') x hx) (hw.nonneg t (hδ.trans_lt ht'))

theorem tendsto_cutoff (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    Tendsto (fun δ => cutoff h w δ x) (𝓝[>] 0) (𝓝 (sinePower s x)) := by
  rw [← identify hs ht hh hw hr hx]
  exact ((integrable_off_pole hs ht hh hw hr hx).continuousWithinAt_Ici_primitive_Ioi.mono
    Ioi_subset_Ici_self).tendsto

/-- Dini's theorem gives convergence for the full continuum of positive
cutoffs on each closed interval a positive distance from the pole. -/
theorem tendstoUniformlyOn_cutoff (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn (cutoff h w) (sinePower s) (𝓝[>] 0) (Icc (-1) (1 - η)) := by
  have hsub : Icc (-1 : ℝ) (1 - η) ⊆ Ico (-1) 1 :=
    fun _ hx => ⟨hx.1, hx.2.trans_lt (sub_lt_self _ hη)⟩
  have hu : TendstoUniformlyOn (fun a => cutoff h w (Real.exp (-a))) (sinePower s) atTop
      (Icc (-1) (1 - η)) := by
    refine Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun a => (continuousOn_off_pole hs ht hh hw hr (Real.exp_pos (-a)).le).mono hsub)
      ?_ ((continuousOn_sinePower s).mono hsub) ?_
    · intro x hx a b hab
      exact cutoff_le hh hw (Ico_subset_Icc_self (hsub hx)) (Real.exp_pos (-b)).le
        (Real.exp_le_exp.mpr (neg_le_neg hab)) ((integrable_off_pole hs ht hh hw hr (hsub hx)).mono_set
          (Ioi_subset_Ioi (Real.exp_pos (-b)).le))
    · intro x hx
      exact (tendsto_cutoff hs ht hh hw hr (hsub hx)).comp
        (Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot)
  intro u hu'
  have hl := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [hl.eventually (hu u hu'), self_mem_nhdsWithin]
    with δ hδ hpos
  simpa only [Function.comp_apply, neg_neg, Real.exp_log hpos] using hδ

/-! ## Positive cutoffs and divergence at the source -/

/-- Finiteness of the weight above any positive time follows from just
the Bernstein identity at the first positive spherical eigenvalue. -/
theorem BernsteinWeight.integrable_tail (hw : BernsteinWeight s w) (hs : 0 < s)
    (ht : s < 1) {δ : ℝ} (hδ : 0 < δ) : IntegrableOn w (Ioi δ) := by
  have hd : 0 < 1 - Real.exp (-δ * 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hi := (hw.integrable_two hs ht).mono_set (Ioi_subset_Ioi hδ.le)
  refine Integrable.mono' (hi.div_const (1 - Real.exp (-δ * 2)))
    hw.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hwt := hw.nonneg t (hδ.trans ht')
  rw [Real.norm_of_nonneg hwt, le_div_iff₀ hd, mul_comm (w t)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (Real.exp_le_exp.mpr (by linarith [show δ < t from ht'])) 1) hwt

theorem integrable_cutoff (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    IntegrableOn (fun t => h t x * w t) (Ioi δ) := by
  obtain ⟨B, hB⟩ := hh.uniform_bound hr hδ
  refine Integrable.mono' ((hw.integrable_tail hs ht hδ).const_mul B)
    (section_measurable hh hw x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  rw [norm_mul, Real.norm_of_nonneg (hw.nonneg t (hδ.trans ht'))]
  exact mul_le_mul_of_nonneg_right (hB t ht' x hx) (hw.nonneg _ (hδ.trans ht'))

/-- The cutoffs increase as the positive cutoff time decreases, even at the pole. -/
theorem antitoneOn_cutoff (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    AntitoneOn (fun δ => cutoff h w δ x) (Ioi 0) := by
  intro δ hδ ε _ hδε
  exact cutoff_le hh hw hx (le_of_lt hδ) hδε (integrable_cutoff hs ht hh hw hr hδ hx)

theorem monotoneOn_cutoff (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (cutoff h w δ) (Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  refine setIntegral_mono_on (integrable_cutoff hs ht hh hw hr hδ hx)
    (integrable_cutoff hs ht hh hw hr hδ hy) measurableSet_Ioi ?_
  intro t ht'
  exact mul_le_mul_of_nonneg_right (hh.monotoneOn (hδ.trans ht') (hr t (hδ.trans ht')) hx hy hxy)
    (hw.nonneg t (hδ.trans ht'))

theorem bounded_cutoff (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ cutoff h w δ x ∧ cutoff h w δ x ≤ B := by
  refine ⟨cutoff h w δ 1, fun x hx => ⟨?_, monotoneOn_cutoff hs ht hh hw hr hδ hx
    (right_mem_Icc.mpr (by norm_num)) hx.2⟩⟩
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact mul_nonneg (hh.nonneg t (hδ.trans ht') x hx) (hw.nonneg t (hδ.trans ht'))

/-- Divergence at the pole follows by comparison with all the off-pole
limits. No quantitative lower bound on the weight is required. -/
theorem tendsto_cutoff_pole (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h) :
    Tendsto (fun δ => cutoff h w δ 1) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hu1 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨u, hu, hu', hM⟩ := (eventually_mem_nhdsWithin.and (hu1.and
    ((tendsto_rpow_neg_nhdsGT_zero (show -1 - s < 0 by linarith)).eventually
      (eventually_gt_atTop M)))).exists
  have hx : 1 - 2 * u ∈ Ico (-1 : ℝ) 1 := by
    simp only [mem_Ioi, mem_Ico] at hu ⊢
    constructor <;> linarith
  have hpow : M < sinePower s (1 - 2 * u) := by
    rw [sinePower, show (1 - (1 - 2 * u)) / 2 = u by ring]
    exact hM
  filter_upwards [(tendsto_cutoff hs ht hh hw hr hx).eventually (lt_mem_nhds hpow),
    self_mem_nhdsWithin] with δ hδ hpos
  exact le_trans (le_of_lt hδ) (monotoneOn_cutoff hs ht hh hw hr hpos
    (Ico_subset_Icc_self hx) (right_mem_Icc.mpr (by norm_num)) hx.2.le)

/-! ## Smoothness of positive cutoffs -/

theorem continuousOn_cutoff (hs : 0 < s) (ht : s < 1) (hh : HeatKernel h)
    (hw : BernsteinWeight s w) (hr : ContinuousHeat h) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (cutoff h w δ) (Icc (-1 : ℝ) 1) := by
  refine continuousOn_of_dominated (F := fun x t => h t x * w t)
    (fun x _ => (section_measurable hh hw x).aestronglyMeasurable) ?_
    (integrable_cutoff hs ht hh hw hr hδ (right_mem_Icc.mpr (by norm_num))) ?_
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact section_bound hh hw hr (hδ.trans ht') hx (right_mem_Icc.mpr (by norm_num)) hx.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact (hr t (hδ.trans ht')).mul continuousOn_const

private lemma integrable_cutoff_test (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Integrable (Function.uncurry fun t x => legendre n x * (h t x * w t))
      ((volume.restrict (Ioi δ)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
  obtain ⟨B, hB⟩ := hh.uniform_bound hr hδ
  have hi := (hw.integrable_tail hs ht hδ).mul_prod
    ((continuous_legendre n).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
  have hb : ∀ᵐ p ∂(volume.restrict (Ioi δ)).prod (volume.restrict (Icc (-1 : ℝ) 1)),
      ‖Function.uncurry h p‖ ≤ B := by
    have htime : ∀ᵐ p ∂(volume.restrict (Ioi δ)).prod (volume.restrict (Icc (-1 : ℝ) 1)),
        p.1 ∈ Ioi δ := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have hspace : ∀ᵐ p ∂(volume.restrict (Ioi δ)).prod (volume.restrict (Icc (-1 : ℝ) 1)),
        p.2 ∈ Icc (-1 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Icc)
    filter_upwards [htime, hspace] with p hp hx using hB p.1 hp p.2 hx
  refine (hi.bdd_mul hh.measurable.aestronglyMeasurable hb).congr ?_
  filter_upwards with p
  simp only [Function.uncurry]
  ring

/-- Exact Legendre coefficients of the positive-time cutoff. -/
theorem cutoff_moment (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    1/2 * (∫ x in Icc (-1 : ℝ) 1, legendre n x * cutoff h w δ x) =
      ∫ t in Ioi δ, Real.exp (-t * (n * (n+1 : ℝ))) * w t := by
  have he (x : ℝ) : legendre n x * cutoff h w δ x =
      ∫ t in Ioi δ, legendre n x * (h t x * w t) := (integral_const_mul _ _).symm
  simp_rw [he]
  rw [← integral_integral_swap (integrable_cutoff_test hs ht hh hw hr hδ n), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  simp_rw [← mul_assoc (legendre n _) (h t _) (w t)]
  rw [integral_mul_const, ← mul_assoc, hh.moment t (hδ.trans ht') n]

/-- Every positive cutoff is smooth up to and including both endpoints.
The proof uses exponential decay of the cutoff moments. -/
theorem contDiffOn_cutoff (hs : 0 < s) (ht : s < 1)
    (hh : HeatKernel h) (hw : BernsteinWeight s w) (hr : ContinuousHeat h)
    {δ : ℝ} (hδ : 0 < δ) : ContDiffOn ℝ ∞ (cutoff h w δ) (Icc (-1 : ℝ) 1) := by
  refine smooth_of_heat_moments (M := ∫ t in Ioi δ, w t)
    (continuousOn_cutoff hs ht hh hw hr hδ) hδ ?_ (cutoff_moment hs ht hh hw hr hδ)
  intro n
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hw.integrable_tail hs ht hδ).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hwt := hw.nonneg t (hδ.trans ht')
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hwt), mul_comm (w t)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt ht')) (by positivity))) hwt

end Fisher.HeatIdentify
