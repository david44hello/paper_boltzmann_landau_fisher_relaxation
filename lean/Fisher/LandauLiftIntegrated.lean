-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftError

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- The two integrations by parts in the unbounded variables and the
polar change of variables for a regularized density. -/
structure PolarIdentity (γ : ℝ) (g : Density) : Prop where
  integrable : Integrable (production γ g) polarVolume
  identity : pairing g (collision γ g) = 4 * Real.pi * ∫ x, production γ g x ∂polarVolume

theorem static_bound (hg : SphereGreen)
    (hr : ∀ F, PositiveSphere F → EvenSphere F → RoundCalculus F)
    {γ : ℝ} (hlo : -3 ≤ γ) (hhi : γ ≤ 1) {g : Density} (hd : ContDiff ℝ ∞ g)
    (hp : ∀ y, 0 < g y) (hi : PolarIdentity γ g) :
    0 ≤ pairing g (collision γ g) ∧
    (∫⁻ x, ENNReal.ofReal (4 * Real.pi) *
      ENNReal.ofReal (raw γ (landauDefect γ) g x) ∂polarVolume) ≤
        ENNReal.ofReal (pairing g (collision γ g)) := by
  have hpos : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have hle : ∀ᵐ x ∂polarVolume, raw γ (landauDefect γ) g x ≤ production γ g x :=
    hpos.mono fun x hx => production_bound hg sphere_chain hr hd hp γ x hx
  have hn : ∀ᵐ x ∂polarVolume, 0 ≤ production γ g x := by
    filter_upwards [hpos, hle] with x hx hu
    exact le_trans (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
      (defect_nonneg (gammaTwo_bound hr) hlo hhi (fiber_positive hd hp x)
        (fiber_even g x))) (sq_nonneg _)) hu
  rw [hi.identity]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae hn), ?_⟩
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
    ofReal_integral_eq_lintegral_ofReal hi.integrable hn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono_ae
    (hle.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)) _

variable {γ C B δ : ℝ} {f A : Density}

private theorem integrable_pair (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (bf : JetBound f C) {g : Density} (hg : ContDiff ℝ ∞ g)
    {M : ℝ} (hv : ∀ v, |firstVariation g v| ≤ M) :
    Integrable (fun v => -firstVariation g v * collision γ f v) := by
  have hm : Measurable (firstVariation g) := by
    have h₁ := measurable_fderiv ℝ g
    have h₂ := measurable_fderiv ℝ (fderiv ℝ g)
    have hL : Measurable (fun v => ∑ i, fderiv ℝ (fderiv ℝ g) v (east i) (east i)) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (ContinuousLinearMap.measurable_apply (east i)).comp
        ((ContinuousLinearMap.measurable_apply (east i)).comp h₂)
    exact ((measurable_const.mul hL).div hg.continuous.measurable).add
      ((h₁.norm.pow_const (2 : ℕ)).div (hg.continuous.measurable.pow_const (2 : ℕ)))
  have hn : Measurable (collision γ f) := by
    have hd := measurable_fderiv ℝ (averaged γ f)
    unfold collision divV
    fun_prop
  apply (decay_integrable.const_mul (M * collisionConstant γ C)).mono'
    (hm.neg.mul hn).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, Pi.mul_apply, Pi.neg_apply, abs_mul, abs_neg, mul_assoc]
  exact mul_le_mul (hv v) (collision_bound hlo hhi hf bf v) (abs_nonneg _)
    ((abs_nonneg _).trans (hv v))

theorem pairing_split (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (hp : ∀ v, 0 < f v) (ha : ∀ v, 0 < A v)
    (bf : JetBound f C) (bA : JetBound A C)
    (hd : 0 < δ) (hle : δ ≤ 1)
    (hv : ∀ v, |firstVariation (perturb A δ f) v| * perturb A δ f v ≤ B * A v) :
    pairing (perturb A δ f) (collision γ (perturb A δ f)) =
      pairing (perturb A δ f) (collision γ f) + ∫ v, error γ A δ f v := by
  have hb (v : V) : |firstVariation (perturb A δ f) v| ≤ B / δ := by
    rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ (ha v)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp v).le)
      (abs_nonneg _)).trans (hv v)
  have hg := perturb_smooth hf hA δ
  have h₁ := integrable_pair hlo hhi hf bf hg hb
  have h₂ := integrable_pair hlo hhi hg (JetBound.perturb_le hf hA bf bA ⟨hd.le, hle⟩) hg hb
  unfold pairing
  rw [← sub_eq_iff_eq_add', integral_sub h₂ h₁ |>.symm]
  exact integral_congr_ae (ae_of_all _ fun v => (mul_sub _ _ _).symm)

/-- Regularized Fisher information along the solution, on a closed strip.
These three inputs concern the regularization alone. -/
structure Regularization (T a c : ℝ) (u : Flow) (A : Density) (ε : ℕ → ℝ) : Prop where
  variation : ∃ B, 0 ≤ B ∧ ∀ n, ∀ t ∈ Icc a c, ∀ v,
    |firstVariation (perturb A (ε n) (u t)) v| * perturb A (ε n) (u t) v ≤ B * A v
  endpoints : ∀ t ∈ Icc a c,
    Tendsto (fun n => scoreInfo (perturb A (ε n) (u t))) atTop (𝓝 (scoreInfo (u t)))
  chain : ∀ n,
    IntegrableOn (fun t => pairing (perturb A (ε n) (u t)) (timeD T u t)) (Icc a c) ∧
    (∫ t in Icc a c, pairing (perturb A (ε n) (u t)) (timeD T u t)) =
      scoreInfo (perturb A (ε n) (u a)) - scoreInfo (perturb A (ε n) (u c))

theorem integrate_static {a c : ℝ} {u : Flow} {J : ℝ → ℝ}
    (hg : SphereGreen) (hr : ∀ F, PositiveSphere F → EvenSphere F → RoundCalculus F)
    (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hc : ContinuousOn (Function.uncurry u) (Icc a c ×ˢ univ))
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (u t)) (hp : ∀ t ∈ Icc a c, ∀ v, 0 < u t v)
    (hpolar : ∀ t ∈ Icc a c, PolarIdentity γ (u t)) (hi : IntegrableOn J (Icc a c))
    (he : ∀ t ∈ Icc a c, J t = pairing (u t) (collision γ (u t))) :
    0 ≤ (∫ t in Icc a c, J t) ∧
      (∫⁻ z, dissipation γ u z ∂strip a c) ≤ ENNReal.ofReal (∫ t in Icc a c, J t) := by
  have hs (t) (ht : t ∈ Icc a c) := static_bound hg hr hlo hhi (hf t ht) (hp t ht) (hpolar t ht)
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := a) (b := c))
  have hn : 0 ≤ᵐ[volume.restrict (Icc a c)] J :=
    ht.mono fun t h => (hs t h).1.trans_eq (he t h).symm
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, strip,
    lintegral_prod _ (measurable_dissipation hc hf hp γ)]
  refine lintegral_mono_ae (ht.mono fun t h => ?_)
  rw [he t h]
  exact (hs t h).2

theorem regularized_bound {a c T : ℝ} {u : Flow}
    (hg : SphereGreen) (hr : ∀ F, PositiveSphere F → EvenSphere F → RoundCalculus F)
    (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hu : Classical .landau γ T u) (hs : Icc a c ⊆ Ioc 0 T)
    (hA : ContDiff ℝ ∞ A) (ha : ∀ v, 0 < A v)
    (bf : ∀ t ∈ Icc a c, JetBound (u t) C) (bA : JetBound A C)
    (hd : 0 < δ) (hle : δ ≤ 1)
    (hv : ∀ t ∈ Icc a c, ∀ v, |firstVariation (perturb A δ (u t)) v| *
      perturb A δ (u t) v ≤ B * A v)
    (hpolar : ∀ t ∈ Icc a c, PolarIdentity γ (perturb A δ (u t)))
    (hi : IntegrableOn (fun t => ∫ v, error γ A δ (u t) v) (Icc a c))
    (ht : IntegrableOn (fun t => pairing (perturb A δ (u t)) (timeD T u t)) (Icc a c))
    (he : (∫ t in Icc a c, pairing (perturb A δ (u t)) (timeD T u t)) =
      scoreInfo (perturb A δ (u a)) - scoreInfo (perturb A δ (u c))) :
    let D := scoreInfo (perturb A δ (u a)) - scoreInfo (perturb A δ (u c)) +
      ∫ t in Icc a c, ∫ v, error γ A δ (u t) v
    0 ≤ D ∧ (∫⁻ z, dissipation γ (perturb A δ ∘ u) z ∂strip a c) ≤ ENNReal.ofReal D := by
  have hc : ContinuousOn (Function.uncurry (perturb A δ ∘ u)) (Icc a c ×ˢ univ) :=
    (hu.continuous.mono (prod_mono hs (Subset.refl _))).add
      (continuousOn_const.mul (hA.continuous.comp continuous_snd).continuousOn)
  have hf (t) (h : t ∈ Icc a c) := perturb_smooth (hu.smooth t (hs h)) hA δ
  have hp (t) (h : t ∈ Icc a c) := perturb_pos (hu.positive t (hs h)) ha hd.le
  dsimp only
  rw [← he, ← integral_add ht hi]
  refine integrate_static hg hr hlo hhi hc hf hp hpolar (ht.add hi) ?_
  intro t h
  dsimp only [Pi.add_apply, Function.comp_apply]
  rw [timeD_eq_collision hu (hs h)]
  exact (pairing_split hlo hhi (hu.smooth t (hs h)) hA (hu.positive t (hs h))
    ha (bf t h) bA hd hle (hv t h)).symm

end Fisher.LandauLift
