-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftRegularization
public import Fisher.BoltzLiftPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

theorem curvature_limit {f : Density} {b : Kernel} {L : ℝ} (hb : AngularKernel b)
    (hc : Certified b L) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (x : V × ℝ) :
    ENNReal.ofReal (jumpK b (fiber f x)) ≤
      liminf (fun n => ENNReal.ofReal (jumpK b (fiber (regularize n f) x))) atTop := by
  let C := fun g => pairCost (jumpCost (fiber g x)) b
  have hi {g : Density} (hg : ContDiff ℝ ∞ g) (hg' : ∀ v, 0 < g v) :
      Integrable (C g) pairMeasure :=
    (hc _ (fiber_positive hg hg' x) (fiber_even g x)).1.curvature
  have he {g : Density} (hg : ContDiff ℝ ∞ g) (hg' : ∀ v, 0 < g v) :
      ENNReal.ofReal (jumpK b (fiber g x)) = ∫⁻ p, ENNReal.ofReal (C g p) ∂pairMeasure :=
    ofReal_integral_eq_lintegral_ofReal (hi hg hg') (ae_of_all _ fun p =>
      mul_nonneg (jumpCost_nonneg (fiber_positive hg hg' x) p) (hb.2.1 _ (cosine_mem p)))
  simp_rw [he hf hp, he (regularize_smooth hf _) (regularize_pos hp _)]
  have hm (n : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (C (regularize n f) p)) pairMeasure :=
    (hi (regularize_smooth hf n) (regularize_pos hp n)).aemeasurable.ennreal_ofReal
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le' hm)
  intro p
  have h1 := logGrad_lim hf hp x p.1
  have h2 := logGrad_lim hf hp x p.2
  have h3 := (tendsto_const_nhds (x := ⟪(p.2 : V), (p.1 : V)⟫)).smul h2
  have h4 := ((tendsto_const_nhds (x := (p.1 : V))).inner (𝕜 := ℝ) h2).smul
    (tendsto_const_nhds (x := (p.2 : V)))
  have hs := ((h2.norm.pow 2).add (h1.norm.pow 2)).sub
    ((h1.inner (𝕜 := ℝ) (h3.sub h4)).const_mul 2)
  have ht : Tendsto (fun n => C (regularize n f) p) atTop (𝓝 (C f p)) :=
    ((hs.mul (fiber_lim f x p.1)).div_const 2).mul_const (b (cosine p))
  exact (ENNReal.tendsto_ofReal ht).liminf_eq.ge

theorem hellinger_limit_bound {f : Density} {b : Kernel} {L : ℝ} (hb : AngularKernel b)
    (hc : Certified b L) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (x : V × ℝ) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (jumpH b (fiber f x))) ∧
      ∀ n, jumpH b (fiber (regularize n f) x) ≤ U n := by
  let F := fiber f x
  let M := mixedFiber f x
  let A := fiber background x
  refine ⟨fun n => jumpH b F + ε n * jumpH b M + ε n ^ 2 * jumpH b A, ?_, fun n => ?_⟩
  · simpa [F] using ((ε_lim.mul_const (jumpH b M)).const_add (jumpH b F)).add
      ((ε_lim.pow 2).mul_const (jumpH b A))
  let H := fun g => pairCost (hellCost g) b
  have iF : Integrable (H F) pairMeasure :=
    (hc _ (fiber_positive hf hp x) (fiber_even _ _)).1.hellinger
  have iM : Integrable (H M) pairMeasure :=
    (hc _ (mixed_positive hf hp x) (mixed_even _ _)).1.hellinger
  have iA : Integrable (H A) pairMeasure :=
    (hc _ (fiber_positive background_smooth background_pos x) (fiber_even _ _)).1.hellinger
  have iG : Integrable (H (fiber (regularize n f) x)) pairMeasure :=
    (hc _ (fiber_positive (regularize_smooth hf n) (regularize_pos hp n) x)
      (fiber_even _ _)).1.hellinger
  have iFM : Integrable (fun p => H F p + ε n * H M p) pairMeasure :=
    iF.add (iM.const_mul _)
  change _ ≤ (∫ p, H F p ∂pairMeasure) + ε n * (∫ p, H M p ∂pairMeasure) +
    ε n ^ 2 * (∫ p, H A p ∂pairMeasure)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add iF (iM.const_mul _),
    ← integral_add iFM (iA.const_mul _)]
  apply integral_mono iG (iFM.add (iA.const_mul _))
  intro p
  change H _ p ≤ H F p + ε n * H M p + ε n ^ 2 * H A p
  convert mul_le_mul_of_nonneg_right (regularize_hell_bound hf hp n x p)
    (hb.2.1 _ (cosine_mem p)) using 1
  all_goals dsimp [H, pairCost, F, M, A]
  ring

/-- Lower semicontinuity of the actual signed combination, after applying
the radial weight. Only the positive term uses Fatou. -/
theorem raw_limit {f : Density} {b : Kernel} {L : ℝ} (hb : AngularKernel b)
    (hc : Certified b L) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (γ : ℝ) (x : V × ℝ) (hx : 0 < x.2) :
    ENNReal.ofReal (raw γ (boltzmannDefect b γ) f x) ≤
      liminf (fun n => ENNReal.ofReal (raw γ (boltzmannDefect b γ) (regularize n f) x)) atTop := by
  let K := fun g => jumpK b (fiber g x)
  let D := fun k h : ℝ => x.2 ^ (γ - 2) * (2 * k - γ ^ 2 / 2 * h) * x.2 ^ 2
  obtain ⟨U, hu, hu'⟩ := hellinger_limit_bound hb hc hf hp x
  have hK := curvature_limit hb hc hf hp x
  have hkn (n : ℕ) : 0 ≤ K (regularize n f) :=
    integral_nonneg fun p => mul_nonneg
      (jumpCost_nonneg (fiber_positive (regularize_smooth hf n) (regularize_pos hp n) x) p)
      (hb.2.1 _ (cosine_mem p))
  have hl : ∀ a < K f, ∀ᶠ n in atTop, a ≤ K (regularize n f) := by
    intro a ha
    by_cases hz : a ≤ 0
    · exact Eventually.of_forall fun n => hz.trans (hkn n)
    have hlt : ENNReal.ofReal a < ENNReal.ofReal (K f) :=
      lt_of_not_ge fun h => ha.not_ge ((ENNReal.ofReal_le_ofReal_iff (le_of_not_ge hz)).mp h)
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hK)] with n hn
    exact le_of_not_gt fun h => hn.not_ge (ENNReal.ofReal_le_ofReal h.le)
  have hD : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  have hseq : Tendsto (fun n => K f - ε n) atTop (𝓝 (K f)) := by
    simpa using (tendsto_const_nhds (x := K f)).sub ε_lim
  apply (le_liminf_iff).mpr
  intro y hy
  have hx' : Tendsto (fun n => ENNReal.ofReal (D (K f - ε n) (jumpH b (fiber f x))))
      atTop (𝓝 (ENNReal.ofReal (raw γ (boltzmannDefect b γ) f x))) :=
    ENNReal.tendsto_ofReal (hD.continuousAt.tendsto.comp (hseq.prodMk_nhds tendsto_const_nhds))
  obtain ⟨j, hj⟩ := (hx'.eventually (lt_mem_nhds hy)).exists
  have huj : Tendsto (fun n => ENNReal.ofReal (D (K f - ε j) (U n))) atTop
      (𝓝 (ENNReal.ofReal (D (K f - ε j) (jumpH b (fiber f x))))) :=
    ENNReal.tendsto_ofReal (hD.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu))
  filter_upwards [hl _ (sub_lt_self _ (ε_pos j)), huj.eventually (lt_mem_nhds hj)] with n hn hn'
  exact hn'.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (hu' n) (by positivity : 0 ≤ γ ^ 2 / 2)))
      (Real.rpow_nonneg hx.le (γ - 2))) (sq_nonneg _)))

abbrev strip (a c : ℝ) : Measure (ℝ × V × ℝ) :=
  (volume.restrict (Icc a c)).prod polarVolume

def dissipation (b : Kernel) (γ : ℝ) (f : Flow) (z : ℝ × V × ℝ) : ℝ :=
  raw γ (boltzmannDefect b γ) (f z.1) z.2

theorem dissipation_limit {f : Flow} {a c L : ℝ} {b : Kernel}
    (hb : AngularKernel b) (hc : Certified b L)
    (hcont : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t)) (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v)
    (γ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (dissipation b γ f z) ∂strip a c) ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal (dissipation b γ (regularize n ∘ f) z)
        ∂strip a c) atTop := by
  have hm (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal
      (dissipation b γ (regularize n ∘ f) z)) (strip a c) := by
    have hv : ContinuousOn (Function.uncurry (regularize n ∘ f)) (Icc a c ×ˢ univ) :=
      hcont.add (continuousOn_const.mul (background_smooth.continuous.comp continuous_snd).continuousOn)
    exact (measurable_raw_boltzmann hv (fun t ht => regularize_pos (hp t ht) n)
      hb.1 γ).aemeasurable.ennreal_ofReal
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hm)
  have ht : ∀ᵐ z ∂strip a c, z.1 ∈ Icc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht, Measure.quasiMeasurePreserving_snd.ae positive_radius] with z hz hr
  exact raw_limit hb hc (hf _ hz) (hp _ hz) γ z.2 hr

theorem dissipation_iterated {f : Flow} {a c : ℝ} {b : Kernel}
    (hb : AngularKernel b) (hcont : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v) (γ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (dissipation b γ f z) ∂strip a c) =
      ∫⁻ t in Icc a c, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (boltzmannDefect b γ) (f t) (m, r)) := by
  have hm := measurable_raw_boltzmann hcont hp hb.1 γ
  unfold dissipation strip
  rw [lintegral_prod _ hm.aemeasurable.ennreal_ofReal]
  exact lintegral_congr_ae (hm.prodMk_left.mono fun _ h =>
    lintegral_prod _ h.aemeasurable.ennreal_ofReal)

theorem integrate_static {f : Flow} {a c γ : ℝ} {b : Kernel} {J : ℝ → ℝ}
    (hb : AngularKernel b) (hcont : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v)
    (hi : IntegrableOn J (Icc a c))
    (hs : ∀ t ∈ Icc a c, 0 ≤ J t ∧ ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ x, ENNReal.ofReal (raw γ (boltzmannDefect b γ) (f t) x) ∂polarVolume) ≤
        ENNReal.ofReal (J t)) :
    ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ z, ENNReal.ofReal (dissipation b γ f z) ∂strip a c) ≤
        ENNReal.ofReal (∫ t in Icc a c, J t) := by
  have hm := measurable_raw_boltzmann hcont hp hb.1 γ
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := a) (b := c))
  unfold dissipation strip
  rw [lintegral_prod _ hm.aemeasurable.ennreal_ofReal, ← lintegral_const_mul'
    _ _ ENNReal.ofReal_ne_top, ofReal_integral_eq_lintegral_ofReal hi
      (ht.mono fun t h => (hs t h).1)]
  exact lintegral_mono_ae (ht.mono fun t h => (hs t h).2)

end Fisher.BoltzLift
