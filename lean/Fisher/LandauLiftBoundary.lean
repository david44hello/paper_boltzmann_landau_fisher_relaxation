-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftBalance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- Finiteness and radial boundary conditions for the polar integrations
by parts. All derivatives refer to the actual fiber pairings. -/
structure Boundary (γ : ℝ) (f : Density) : Prop where
  test_bound : ∃ K, BoundedTest (test f) K
  production_int : Integrable (production γ f) polarVolume
  translation : ∀ i, Integrable (centerFlux γ f i) polarVolume
  translation_deriv : ∀ i, Integrable (centerDiv γ f i) polarVolume
  radial_deriv : Integrable (radiusDiv γ f) polarVolume
  origin : ∀ m, Tendsto (fun r => radiusFlux γ f (m,r)) (𝓝[>] 0) (𝓝 0)
  infinity : ∀ m, Tendsto (fun r => radiusFlux γ f (m,r)) atTop (𝓝 0)

variable {f : Density} {γ C : ℝ}

theorem translation_zero (hg : SphereGreen) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (i : Fin 3) (hi : Integrable (centerFlux γ f i) polarVolume)
    (hd : Integrable (centerDiv γ f i) polarVolume) :
    (∫ x, centerDiv γ f i x ∂polarVolume) = 0 := by
  rw [polarVolume, integral_prod_symm _ hd]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae, hd.prod_left_ae] with r h₁ h₂
  let G := fun m => centerFlux γ f i (m,r)
  have he : Differentiable ℝ G := fun m => (center_flux_deriv hg hf hp γ (m,r) i).1
  have h : Integrable (fun m => fderiv ℝ G m (east i)) := h₂
  have hzero : ∀ m, fderiv ℝ (fun _ : V => (1 : ℝ)) m = 0 :=
    fun _ => by simp
  have hz : Integrable (fun m => fderiv ℝ (fun _ : V => (1:ℝ)) m (east i) * G m) := by
    simp [hzero]
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := east i)
    (f := fun _ : V => (1:ℝ)) (g := G) hz (by simpa using h)
    (by simpa [G] using h₁) (fun _ _ => differentiableAt_const _) (fun m _ => he m)
  change (∫ m, fderiv ℝ G m (east i)) = 0
  simpa [hzero] using ht

theorem radius_zero (hg : SphereGreen) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (radiusDiv γ f) polarVolume)
    (h₀ : ∀ m, Tendsto (fun r => radiusFlux γ f (m,r)) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ m, Tendsto (fun r => radiusFlux γ f (m,r)) atTop (𝓝 0)) :
    (∫ x, radiusDiv γ f x ∂polarVolume) = 0 := by
  rw [polarVolume, integral_prod _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_right_ae] with m hm
  have hderiv (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun s => radiusFlux γ f (m,s)) (radiusDiv γ f (m,r)) r :=
    (radius_flux_deriv hg hf hp γ (m,r) hr).1.hasDerivAt
  have hzero : radiusFlux γ f (m,0) = 0 := by
    simp [radiusFlux, form, dilation, gradient_log_fiber (hf.differentiable (by simp)) hp]
  have hc : ContinuousWithinAt (fun r => radiusFlux γ f (m,r)) (Ici 0) 0 := by
    rw [continuousWithinAt_Ioi_iff_Ici.symm]
    exact (h₀ m).trans_eq (by dsimp only; rw [hzero])
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto hc hderiv hm (htop m)
  simpa [hzero] using ht

/-- Integrating the exact local balance recovers the first variation
of the one-particle collision operator. -/
theorem polar_identity (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (bf : JetBound f C)
    (hb : Boundary γ f) : PolarIdentity γ f := by
  obtain ⟨K,hu⟩ := hb.test_bound
  have h₁ := hb.production_int
  have h₂ : Integrable (fun x => ∑ i, centerDiv γ f i x) polarVolume :=
    integrable_finsetSum _ fun i _ => hb.translation_deriv i
  have h₃ := hb.radial_deriv
  let H := fun x => production γ f x + 2 * (∑ i, centerDiv γ f i x) + 8 * radiusDiv γ f x
  have he : weakDensity γ f (test f) =ᵐ[polarVolume] H := by
    have hr : ∀ᵐ x ∂polarVolume, 0 < x.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    exact hr.mono fun x hx => polar_balance hg hf hp γ x hx
  have hs : Integrable (fun x => production γ f x + 2 * (∑ i, centerDiv γ f i x)) polarVolume :=
    h₁.add (h₂.const_mul 2)
  have hH : Integrable H polarVolume := hs.add (h₃.const_mul 8)
  have hw := hH.congr he.symm
  refine ⟨h₁, (weak_polar hg hlo hhi hf bf hu).trans ?_⟩
  congr 1
  rw [← integral_prod _ hw, integral_congr_ae he]
  unfold H
  rw [integral_add hs (h₃.const_mul 8), integral_add h₁ (h₂.const_mul 2),
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => hb.translation_deriv i),
    radius_zero hg hf hp h₃ hb.origin hb.infinity]
  have hz (i : Fin 3) := translation_zero hg hf hp i (hb.translation i) (hb.translation_deriv i)
  simp [hz]

end Fisher.LandauLift
