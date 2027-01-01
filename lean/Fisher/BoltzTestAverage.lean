-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestTaylor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

theorem zones : BoltzLift.SphericalZoneFormula := by
  intro ξ
  refine ⟨(continuous_coord ξ).measurable, ?_⟩
  change surf.map (coord ξ) = _
  rw [coord_law _ (sphere_unit _)]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem measurable_pole : Measurable pole := by
  unfold pole axis incoming normal
  apply Measurable.subtype_mk
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
  · exact measurable_const
  · fun_prop

theorem cosine_pole (z : V × V) (hne : z.1 ≠ z.2) (σ : Sphere) :
    cosine (pole z, σ) = angle z.1 z.2 σ := by
  have hz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  simp only [pole, cosine, axis, incoming, ite_eq_right hz, angle]

theorem measurable_change {ψ : Density} (hs : Continuous ψ) : Measurable (change ψ) := by
  have ht : Continuous (testSum ψ) := (hs.comp continuous_fst).add (hs.comp continuous_snd)
  have ha : Continuous after := by unfold after post; fun_prop
  exact ((ht.comp ha).sub (ht.comp continuous_fst)).measurable

theorem change_zero (ψ : Density) (v : V) (σ : Sphere) : change ψ ((v,v),σ) = 0 := by
  rw [change_eq]
  simp [profile]

theorem change_sq {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (e : Event) :
    change ψ e ^ 2 ≤ 2 * (scale ψ e.1) ^ 2 * (1 - angle e.1.1 e.1.2 e.2 ^ 2) := by
  obtain ⟨⟨v,w⟩,σ⟩ := e
  by_cases h : v = w
  · subst w
    simp [change_zero, scale]
  rw [change_eq, ← cosine_pole (v,w) h]
  exact profile_square hs hc _ _ _

theorem azimuth_bound {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (z : V × V) (σ : Sphere) :
    |azimuth ψ z σ| ≤ 2 * scale ψ z * (1 - cosine (pole z, σ) ^ 2) := by
  rw [azimuth, change_eq, change_eq, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have h := profile_cancel hs hc z (pole z) σ
  change |profile ψ z σ - profile ψ z (pole z) +
    (profile ψ z (BoltzLift.turn (pole z) σ) - profile ψ z (pole z))| / 4 ≤ _
  linarith only [h, (abs_nonneg _).trans h]

theorem measurable_azimuth {ψ : Density} (hs : Continuous ψ) :
    Measurable (Function.uncurry (azimuth ψ)) := by
  have ht : Measurable (fun e : Event => BoltzLift.turn (pole e.1) e.2) := by
    have hv : Measurable (fun e : Event => (BoltzLift.turn (pole e.1) e.2 : V)) := by
      clear hs ψ
      simp_rw [BoltzLift.turn_val]
      have hp : Measurable (fun e : Event => (pole e.1 : V)) :=
        measurable_subtypeVal.comp (measurable_pole.comp measurable_fst)
      unfold cosine
      fun_prop
    exact hv.subtype_mk (h := fun e : Event => (BoltzLift.turn (pole e.1) e.2).property)
  have hj := measurable_change hs
  exact (hj.add (hj.comp (measurable_fst.prodMk ht))).div_const 4

theorem measurable_A {b : Kernel} (hb : AngularKernel b) {ψ : Density} (hs : Continuous ψ) :
    Measurable (A b ψ) := by
  have hcos : Measurable cosine := by unfold cosine; fun_prop
  have hm : Measurable (fun e : Event =>
      azimuth ψ e.1 e.2 * symm b (cosine (pole e.1, e.2))) :=
    (measurable_azimuth hs).mul ((symmetric_kernel hb).1.comp
      (hcos.comp ((measurable_pole.comp measurable_fst).prodMk measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := surf)).measurable

theorem integrable_azimuth {b : Kernel} (hb : AngularKernel b) {ψ : Density}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z : V × V) :
    Integrable (fun σ => azimuth ψ z σ * symm b (cosine (pole z,σ))) surf := by
  have hm := ((measurable_azimuth hs.continuous).comp ((measurable_const (a := z)).prodMk measurable_id)).mul
    ((symmetric_kernel hb).1.comp (show Measurable (fun σ => cosine (pole z, σ)) by
      unfold cosine; fun_prop))
  refine ((BoltzLift.symm_moment zones hb (pole z)).1.const_mul (2 * scale ψ z)).mono'
    hm.aestronglyMeasurable (.of_forall fun σ => ?_)
  have hn := (symmetric_kernel hb).2.1 _ (cosine_mem (pole z,σ))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, BoltzLift.momentKernel, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (azimuth_bound hs hc z σ) hn

theorem A_bound {b : Kernel} (hb : AngularKernel b) {ψ : Density}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z : V × V) :
    |A b ψ z| ≤ 2 * hessianSup ψ * B₂ b * ‖z.1-z.2‖ ^ 2 := by
  obtain ⟨hi, he⟩ := BoltzLift.symm_moment zones hb (pole z)
  rw [A, ← Real.norm_eq_abs, show 2 * hessianSup ψ * B₂ b * ‖z.1-z.2‖ ^ 2 =
    2 * scale ψ z * B₂ b by unfold scale; ring, ← he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun σ => ?_)
  have hn := (symmetric_kernel hb).2.1 _ (cosine_mem (pole z,σ))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, BoltzLift.momentKernel, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (azimuth_bound hs hc z σ) hn

theorem A_add_smul {b d : Kernel} (hb : AngularKernel b) (hd : AngularKernel d)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (η : ℝ) (z : V × V) :
    A (fun c => b c + η * d c) ψ z = A b ψ z + η * A d ψ z := by
  unfold A
  rw [← integral_const_mul, ← integral_add (integrable_azimuth hb hs hc z)
    ((integrable_azimuth hd hs hc z).const_mul _)]
  apply integral_congr_ae
  filter_upwards with σ
  unfold symm
  ring

theorem A_limit {b d : Kernel} (hb : AngularKernel b) (hd : AngularKernel d)
    {ψ : Density} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (z : V × V) :
    Tendsto (fun n => A (fun c => b c + η n * d c) ψ z) atTop (𝓝 (A b ψ z)) := by
  simp_rw [A_add_smul hb hd hs hc]
  simpa using (hη.mul_const (A d ψ z)).const_add (A b ψ z)

theorem A_cutoff_limit {b : Kernel} (hb : AngularKernel b) {ψ : Density}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (z : V × V) :
    Tendsto (fun n => A (boundedSymm b n) ψ z) atTop (𝓝 (A b ψ z)) := by
  unfold A
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (integrable_azimuth (Povzner.truncated hb n).1 hs hc z).aestronglyMeasurable)
    (integrable_azimuth hb hs hc z).norm ?_ ?_
  · intro n
    filter_upwards with σ
    have hn := (symmetric_kernel hb).2.1 _ (cosine_mem (pole z,σ))
    rw [norm_mul, norm_mul, symm_bounded, Real.norm_of_nonneg hn,
      Real.norm_of_nonneg (bounded_nonneg hb n (cosine_mem _))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [bounded_limit b (cosine (pole z,σ))] with n hn
    rw [symm_bounded, hn]

theorem cutoff_A {b : Kernel} (hb : AngularKernel b) {ψ : Density}
    (hs : Continuous ψ) (k : ℕ) (z : V × V) :
    A (boundedSymm b k) ψ z =
      (∫ σ, change ψ (z,σ) * boundedSymm b k (angle z.1 z.2 σ) ∂surf) / 2 := by
  by_cases hne : z.1 = z.2
  · obtain ⟨v,w⟩ := z
    change v = w at hne
    subst w
    simp [A, azimuth, change_zero]
  let ξ := pole z
  let T := BoltzLift.turn ξ
  let J := fun σ => change ψ (z,σ) * boundedSymm b k (cosine (ξ,σ))
  have hj : Continuous (fun σ => change ψ (z,σ)) :=
    (((hs.comp (continuous_post z.1 z.2)).add
      (hs.comp ((continuous_post z.1 z.2).comp continuous_neg))).sub
        (show Continuous (fun _ : Sphere => testSum ψ z) from continuous_const))
  have hi : Integrable J surf := by
    have hm : Measurable (fun σ => cosine (ξ,σ)) := by unfold cosine; fun_prop
    exact (Povzner.sphere_integrable hj).mul_bdd
      ((BoltzLift.measurable_cutoff hb k).comp hm).aestronglyMeasurable
      (.of_forall fun σ => by
        rw [Real.norm_of_nonneg (bounded_nonneg hb k (cosine_mem (ξ,σ)))]
        exact min_le_right _ (k:ℝ))
  have ht : MeasurePreserving T surf surf := BoltzLift.surf_invariant _
  obtain ⟨hi', he⟩ := BoltzLift.surf_comp hi ht
  simp_rw [← cosine_pole z hne]
  calc
    _ = ∫ σ, (J σ + J (T σ)) / 4 ∂surf := by
      apply integral_congr_ae
      filter_upwards with σ
      dsimp only [J,T,ξ,azimuth]
      rw [symm_bounded, BoltzLift.cosine_turn]
      ring
    _ = _ := by
      rw [integral_div, integral_add hi hi', he]
      change _ = (∫ σ, J σ ∂surf) / 2
      ring

end Fisher.BoltzTest
