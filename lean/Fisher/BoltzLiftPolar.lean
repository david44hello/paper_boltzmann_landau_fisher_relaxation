-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftCutoff

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- Fatou with a fixed integrable correction. The approximating signed
quantities need only dominate a pointwise convergent lower estimate. -/
theorem signed_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A D : X → ℝ} {P R : ℕ → X → ℝ} {u : ℝ}
    (hA : Integrable A μ) (ha : 0 ≤ᵐ[μ] A)
    (hD : AEStronglyMeasurable D μ) (hd : 0 ≤ᵐ[μ] D)
    (hP : ∀ n, Integrable (P n) μ)
    {W : ℕ → ℝ} (hw : ∀ n, (∫ x, P n x ∂μ) ≤ W n)
    (hlim : Tendsto W atTop (𝓝 u))
    (hr : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (D x)) ∧
      ∀ n, -A x ≤ R n x ∧ R n x ≤ P n x) :
    0 ≤ u ∧ (∫⁻ x, ENNReal.ofReal (D x) ∂μ) ≤ ENNReal.ofReal u := by
  let U := ∫ x, A x ∂μ
  have hp (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ P n x + A x := by
    filter_upwards [hr] with x hx
    exact neg_le_iff_add_nonneg.mp ((hx.2 n).1.trans (hx.2 n).2)
  have hpos (n : ℕ) : 0 ≤ (∫ x, P n x ∂μ) + U := by
    rw [show U = ∫ x, A x ∂μ from rfl, ← integral_add (hP n) hA]
    exact integral_nonneg_of_ae (hp n)
  have hlim' := hlim.add (tendsto_const_nhds (x := U))
  have hpu : 0 ≤ u + U := le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    (Eventually.of_forall fun n => (hpos n).trans (add_le_add_left (hw n) _))
  have hbound : (∫⁻ x, ENNReal.ofReal (D x) ∂μ) + ENNReal.ofReal U ≤
      ENNReal.ofReal (u + U) := by
    rw [show ENNReal.ofReal U = ∫⁻ x, ENNReal.ofReal (A x) ∂μ from
      ofReal_integral_eq_lintegral_ofReal hA ha,
      ← lintegral_add_left' hD.aemeasurable.ennreal_ofReal]
    have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (P n x + A x)) μ :=
      ((hP n).aemeasurable.add hA.aemeasurable).ennreal_ofReal
    refine le_trans (b := ∫⁻ x, liminf (fun n => ENNReal.ofReal (P n x + A x)) atTop ∂μ)
      (lintegral_mono_ae ?_) ((lintegral_liminf_le' hm).trans ?_)
    · filter_upwards [hr, ha, hd] with x hx ax dx
      rw [← ENNReal.ofReal_add dx ax, ← (ENNReal.tendsto_ofReal (hx.1.add_const (A x))).liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n =>
        ENNReal.ofReal_le_ofReal (add_le_add_left (hx.2 n).2 _))
    · have h (n : ℕ) : (∫⁻ x, ENNReal.ofReal (P n x + A x) ∂μ) =
          ENNReal.ofReal ((∫ x, P n x ∂μ) + U) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (fun x => P n x + A x) μ from
          (hP n).add hA) (hp n), integral_add (hP n) hA]
      simp_rw [h]
      refine le_trans ?_ (ENNReal.tendsto_ofReal hlim').liminf_eq.le
      exact liminf_le_liminf (Eventually.of_forall fun n =>
        ENNReal.ofReal_le_ofReal (add_le_add_left (hw n) U))
  have hn := (ENNReal.ofReal_le_ofReal_iff hpu).mp (le_add_self.trans hbound)
  have hu : 0 ≤ u := by linarith
  rw [ENNReal.ofReal_add hu (show 0 ≤ U from integral_nonneg_of_ae ha)] at hbound
  exact ⟨hu, (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hbound⟩

def polarProduction (b : Kernel) (γ : ℝ) (g : Density) (x : V × ℝ) : ℝ :=
  x.2 ^ (γ - 2) * production b γ g x * x.2 ^ 2

theorem positive_radius : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

theorem raw_measurable {g : Density} (hg : Continuous g) (hp : ∀ v, 0 < g v)
    {b : Kernel} (hb : Measurable b) (γ : ℝ) :
    Measurable (raw γ (boltzmannDefect b γ) g) := by
  have hf : Continuous (Function.uncurry (fiber g)) :=
    (hg.comp (f := fun z : (V × ℝ) × V => z.1.1 + (z.1.2 / 2) • z.2) (by fun_prop)).mul
      (hg.comp (f := fun z : (V × ℝ) × V => z.1.1 - (z.1.2 / 2) • z.2) (by fun_prop))
  have hm := measurable_boltzmannDefect hf (fun _ _ => mul_pos (hp _) (hp _)) hb γ
  exact ((measurable_snd.pow_const (γ - 2)).mul hm).mul (measurable_snd.pow_const (2 : ℕ))

/-- At a fixed regularization, only the Hellinger term needs an integrable
majorant. There is no positivity assumption on truncated defects. -/
theorem static_limit {b : Kernel} {γ L U : ℝ} (hb : AngularKernel b)
    (hL : γ ^ 2 / 4 ≤ L) (hc : Certified b L)
    {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    (hh : Integrable (raw γ (jumpH b) g) polarVolume)
    (hi : ∀ n, Integrable (polarProduction (boundedSymm b n) γ g) polarVolume)
    {W : ℕ → ℝ} (hw : ∀ n, 4 * Real.pi *
      (∫ x, polarProduction (boundedSymm b n) γ g x ∂polarVolume) ≤ W n)
    (hu : Tendsto W atTop (𝓝 U)) :
    0 ≤ U ∧ ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ x, ENNReal.ofReal (raw γ (boltzmannDefect b γ) g x) ∂polarVolume) ≤
        ENNReal.ofReal U := by
  have hπ : 0 < 4 * Real.pi := by positivity
  have hl (n : ℕ) : (∫ x, polarProduction (boundedSymm b n) γ g x ∂polarVolume) ≤
      W n / (4 * Real.pi) := (le_div_iff₀' hπ).mpr (hw n)
  have hA := hh.const_mul (γ ^ 2 / 2)
  have ha : ∀ᵐ x ∂polarVolume, 0 ≤ γ ^ 2 / 2 * raw γ (jumpH b) g x := by
    filter_upwards [positive_radius] with x hx
    have hF := fiber_positive hg hp x
    have h : 0 ≤ jumpH b (fiber g x) :=
      integral_nonneg fun p => mul_nonneg (hellCost_nonneg hF p) (hb.2.1 _ (cosine_mem p))
    exact mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) h) (sq_nonneg _))
  have hd : 0 ≤ᵐ[polarVolume] raw γ (boltzmannDefect b γ) g := by
    filter_upwards [positive_radius] with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
      (defect_nonneg hb hL hc (fiber_positive hg hp x) (fiber_even g x))) (sq_nonneg _)
  have hr : ∀ᵐ x ∂polarVolume,
      Tendsto (fun n => raw γ (boltzmannDefect (boundedSymm b n) γ) g x)
        atTop (𝓝 (raw γ (boltzmannDefect b γ) g x)) ∧ ∀ n,
      -(γ ^ 2 / 2 * raw γ (jumpH b) g x) ≤ raw γ (boltzmannDefect (boundedSymm b n) γ) g x ∧
      raw γ (boltzmannDefect (boundedSymm b n) γ) g x ≤ polarProduction (boundedSymm b n) γ g x := by
    filter_upwards [positive_radius] with x hx
    obtain ⟨hH, hT⟩ := fiber_cutoff hb hc hg hp γ x
    refine ⟨(tendsto_const_nhds.mul hT).mul tendsto_const_nhds, fun n => ?_⟩
    have hscale {a c : ℝ} (h : a ≤ c) :
        x.2 ^ (γ - 2) * a * x.2 ^ 2 ≤ x.2 ^ (γ - 2) * c * x.2 ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _))
        (sq_nonneg _)
    refine ⟨?_, hscale (cutoff_bound hg hp hb n γ x)⟩
    have hk : 0 ≤ jumpK (boundedSymm b n) (fiber g x) :=
      integral_nonneg fun p => mul_nonneg (jumpCost_nonneg (fiber_positive hg hp x) p)
        (cutoff_nonneg hb n p)
    unfold raw boltzmannDefect
    convert hscale (show -(γ ^ 2 / 2 * jumpH b (fiber g x)) ≤
        2 * jumpK (boundedSymm b n) (fiber g x) -
        γ ^ 2 / 2 * jumpH (boundedSymm b n) (fiber g x) from by
      linarith only [hk, mul_le_mul_of_nonneg_left (hH n) (sq_nonneg γ)]) using 1
    ring
  obtain ⟨hn, hu'⟩ := signed_fatou hA ha (raw_measurable hg.continuous hp hb.1 γ).aestronglyMeasurable
    hd hi hl (hu.div_const _) hr
  have he : 4 * Real.pi * (U / (4 * Real.pi)) = U := by field_simp
  exact ⟨he ▸ mul_nonneg hπ.le hn, (mul_le_mul_right hu' _).trans
    (by rw [← ENNReal.ofReal_mul hπ.le, he])⟩

end Fisher.BoltzLift
