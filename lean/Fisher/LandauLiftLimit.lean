-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HolderLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

private theorem smooth_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → V → E} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (fun z : ℝ × V => fderiv ℝ (u z.1) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × V => u z.1)) :=
    hu.comp (f := fun z : (ℝ × V) × V => (z.1.1,z.2)) (by fun_prop)
  exact h.fderiv contDiff_snd (by simp)

private theorem continuous_average {u : ℝ → Sphere → ℝ}
    (hu : Continuous (Function.uncurry u)) :
    Continuous (fun t => ∫ ξ, u t ξ ∂surf) := by
  simpa using continuous_parametric_integral_of_continuous (μ := surf) hu isCompact_univ

/-- For a smooth positive family the two signed terms are separately
continuous. The second derivatives are taken before restricting to the sphere. -/
theorem continuous_defect {F : ℝ → Density} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hp : ∀ t y, 0 < F t y) (γ : ℝ) :
    Continuous (fun t => landauDefect γ (F t)) := by
  let L : ℝ → Density := fun t => logD (F t)
  have hL : ContDiff ℝ ∞ (Function.uncurry L) :=
    hF.log (fun z => (hp z.1 z.2).ne')
  have hG : ContDiff ℝ ∞ (Function.uncurry fun t => gradient (L t)) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (smooth_spatial hL)
  let e : ℝ × Sphere → ℝ × V := fun z => (z.1,z.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hg : Continuous (fun z : ℝ × Sphere => gradient (L z.1) z.2) := hG.continuous.comp he
  have hd : Continuous (fun z : ℝ × Sphere => fderiv ℝ (gradient (L z.1)) z.2) :=
    (smooth_spatial hG).continuous.comp he
  have hf : Continuous (fun z : ℝ × Sphere => F z.1 z.2) := hF.continuous.comp he
  have hx : Continuous (fun z : ℝ × Sphere => (z.2 : V)) := he.snd
  have hu (i : Fin 3) : Continuous (fun z : ℝ × Sphere => tanProj z.2 (east i)) :=
    continuous_const.sub ((continuous_const.inner (𝕜 := ℝ) hx).smul hx)
  have hH : Continuous (fun z : ℝ × Sphere => hessNorm (L z.1) z.2) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((((hd.clm_apply (hu i)).inner (𝕜 := ℝ) (hu j)).sub
      ((hg.inner (𝕜 := ℝ) hx).mul ((hu i).inner (𝕜 := ℝ) (hu j)))).pow 2)
  have hq : Continuous (fun z : ℝ × Sphere => qGrad (L z.1) z.2) :=
    (hg.sub ((hg.inner (𝕜 := ℝ) hx).smul hx)).norm.pow 2
  have ha : Continuous (fun t => gammaTwo (F t)) :=
    continuous_average (u := fun t ξ => (hessNorm (L t) ξ + qGrad (L t) ξ) * F t ξ)
      ((hH.add hq).mul hf)
  have hb : Continuous (fun t => sFisher (F t)) :=
    continuous_average (u := fun t ξ => qGrad (L t) ξ * F t ξ) (hq.mul hf)
  exact (continuous_const.mul ha).sub (continuous_const.mul hb)

/-- The added tail can be any smooth positive density. -/
def perturb (A : Density) (δ : ℝ) (f : Density) : Density := fun y => f y + δ * A y

theorem raw_tendsto {f A : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ y, 0 < f y)
    (hA : ContDiff ℝ ∞ A) (hAp : ∀ y, 0 < A y) {δ : ℕ → ℝ} (hn : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (γ : ℝ) (x : V × ℝ) :
    Tendsto (fun n => raw γ (landauDefect γ) (perturb A (δ n) f) x) atTop
      (𝓝 (raw γ (landauDefect γ) f x)) := by
  let G := fun t : ℝ => perturb A (t ^ 2) f
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    (hf.comp contDiff_snd).add ((contDiff_fst.pow 2).mul (hA.comp contDiff_snd))
  have hg (t : ℝ) (v : V) : 0 < G t v :=
    add_pos_of_pos_of_nonneg (hp v) (mul_nonneg (sq_nonneg _) (hAp v).le)
  have h : ContDiff ℝ ∞ (Function.uncurry (fun t => fiber (G t) x)) :=
    (hG.comp (f := fun z : ℝ × V => (z.1,x.1 + (x.2 / 2) • z.2)) (by fun_prop)).mul
      (hG.comp (f := fun z : ℝ × V => (z.1,x.1 - (x.2 / 2) • z.2)) (by fun_prop))
  have hc := continuous_defect h (fun t _ => mul_pos (hg t _) (hg t _)) γ
  have ht := (hc.tendsto (Real.sqrt 0)).comp hδ.sqrt
  have he : G 0 = f := by ext; simp [G, perturb]
  have he' (n : ℕ) : G (Real.sqrt (δ n)) = perturb A (δ n) f := by
    unfold G
    rw [Real.sq_sqrt (hn n)]
  simp only [Function.comp_def, Real.sqrt_zero, he, he'] at ht
  exact (ht.const_mul _).mul_const _

abbrev strip (a c : ℝ) : Measure (ℝ × V × ℝ) :=
  (volume.restrict (Icc a c)).prod polarVolume

def dissipation (γ : ℝ) (f : Flow) (z : ℝ × V × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (raw γ (landauDefect γ) (f z.1) z.2)

theorem measurable_dissipation {a c : ℝ} {f : Flow}
    (h : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hd : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v) (γ : ℝ) :
    AEMeasurable (dissipation γ f) (strip a c) := by
  have hstrip : Continuous (Function.uncurry (fun t : Icc a c => f t)) :=
    h.comp_continuous (f := fun z : Icc a c × V => (z.1.val, z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hm := measurable_landauDefect (continuous_fiber_param hstrip)
    (fun z => fiber_smooth (hd z.1 z.1.property) z.2)
    (fun z _ => mul_pos (hp z.1 z.1.property _) (hp z.1 z.1.property _)) γ
  exact aemeasurable_const.mul
    (measurable_raw (f := f) (D := landauDefect γ) γ hm).aemeasurable.ennreal_ofReal

theorem dissipation_integral {a c γ : ℝ} {f : Flow}
    (hm : AEMeasurable (dissipation γ f) (strip a c)) :
    (∫⁻ z, dissipation γ f z ∂strip a c) = ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc a c, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (landauDefect γ) (f t) (m,r))) := by
  rw [strip, lintegral_prod _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (hm.aestronglyMeasurable.prodMk_left.mono fun t ht => ?_)
  dsimp only
  rw [polarVolume, lintegral_prod _ ht.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Fatou on the full strip for the curvature defect, including the
possibly singular radial factor. No integrability of the limit is assumed. -/
theorem dissipation_fatou {a c γ : ℝ} {f : Flow} {A : Density}
    (h : ContinuousOn (Function.uncurry f) (Icc a c ×ˢ univ))
    (hd : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v)
    (hA : ContDiff ℝ ∞ A) (hAp : ∀ y, 0 < A y) {δ : ℕ → ℝ} (hn : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    (∫⁻ z, dissipation γ f z ∂strip a c) ≤
      liminf (fun n => ∫⁻ z, dissipation γ (perturb A (δ n) ∘ f) z ∂strip a c) atTop := by
  have hm (n : ℕ) : AEMeasurable (dissipation γ (perturb A (δ n) ∘ f)) (strip a c) :=
    measurable_dissipation (a := a) (c := c) (f := perturb A (δ n) ∘ f)
      (h.add (continuousOn_const.mul (hA.continuous.comp continuous_snd).continuousOn))
      (fun t ht => (hd t ht).add (contDiff_const.mul hA))
      (fun t ht v => add_pos_of_pos_of_nonneg (hp t ht v)
        (mul_nonneg (hn n) (hAp v).le)) γ
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hm)
  have ht : ∀ᵐ z ∂strip a c, z.1 ∈ Icc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  have hu := ENNReal.tendsto_ofReal (raw_tendsto (hd _ hz) (hp _ hz) hA hAp hn hδ γ z.2)
  exact (ENNReal.Tendsto.const_mul hu (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.ge

end Fisher.LandauLift
