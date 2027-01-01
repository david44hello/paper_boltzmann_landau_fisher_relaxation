-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHTime
public import Fisher.BoltzHStatic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ T a c C : ℝ} {f : Flow} {g : Density} {b : Kernel}

private lemma zone : SphericalZoneFormula := by
  intro ξ
  refine ⟨(continuous_coord (ξ : V)).measurable, ?_⟩
  have he : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← he]
  exact coord_law _ (sphere_unit ξ)

/-- The angular bound also holds when the second moment vanishes. -/
lemma angular_bound (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (hg : ContDiff ℝ ∞ g) (h : SpatialBounds g C) :
    AngularControl b γ g (collisionEnvelope b C) := by
  obtain ⟨_, h₁, h₂⟩ := Povzner.truncated hb 0
  rcases (h₁.trans h₂).eq_or_lt with hB | hB
  · refine ⟨cutoff_finite hb hγ hγ' hg h, fun k v => ?_⟩
    have he : cutoffQ b γ k g v = 0 := by
      rw [cutoffQ, integral_prod _ (cutoff_finite hb hγ hγ' hg h k v)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [volume.ae_ne v] with w hw
      have hr : 0 < (Holder.centerRadius (v,w)).2 :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
      have ht := jump_average zone hb k h hg _ hr (BoltzLift.incoming v w hw.symm)
      rw [← hB, mul_zero] at ht
      simp_rw [collision_jump _ _ _ _ _ hw.symm]
      rw [integral_const_mul, abs_nonpos_iff.mp ht, mul_zero]
      rfl
    simp [he, collisionEnvelope, ← hB]
  · exact angular_control zone hb hB hγ hγ' hg h

/-- Fatou in collision space and then time. Only the upper rates need
to be measurable for this step. -/
lemma integrate_rates (hb : AngularKernel b)
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc a c, ∀ v, 0 < f t v)
    {U : ℕ → ℝ → ℝ} {L : ℝ}
    (hi : ∀ n, IntegrableOn (U n) (Icc a c))
    (hu : ∀ n, ∀ t ∈ Icc a c, 0 ≤ U n t ∧
      production γ b (regularize n (f t)) ≤ ENNReal.ofReal (U n t))
    (hl : Tendsto (fun n => ∫ t in Icc a c, U n t) atTop (𝓝 L)) :
    0 ≤ L ∧ (∫⁻ t in Icc a c, production γ b (f t)) ≤ ENNReal.ofReal L := by
  have hn (n) : 0 ≤ᵐ[volume.restrict (Icc a c)] U n :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hu n t ht).1
  refine ⟨ge_of_tendsto hl (.of_forall fun n => integral_nonneg_of_ae (hn n)), ?_⟩
  have hm (n) := (hi n).aemeasurable.ennreal_ofReal
  have hbnd := lintegral_liminf_le' (u := atTop) hm
  refine le_trans (lintegral_mono_ae ?_) (hbnd.trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (regularization_fatou hb (hf t ht) (hp t ht) γ).trans
      (liminf_le_liminf (.of_forall fun n => (hu n t ht).2))
  · simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact (ENNReal.tendsto_ofReal hl).liminf_eq.le

/-- Entropy dissipation on an arbitrary positive-time strip, prior to
converting the nonnegative integral into a real-valued time integral. -/
theorem entropy_strip (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (h : Classical (.boltzmann b) γ T f) (hd : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T) :
    entropy (f c) ≤ entropy (f a) ∧
    (∫⁻ t in Icc a c, production γ b (f t)) ≤
      ENNReal.ofReal (4 * (entropy (f a) - entropy (f c))) := by
  have hs : Icc a c ⊆ Ioc 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  have hf (t) (ht : t ∈ Icc a c) := h.smooth t (hs ht)
  have hp (t) (ht : t ∈ Icc a c) := h.positive t (hs ht)
  obtain ⟨K, hK, hsp⟩ := spatial_bounds hf hd.lift ha hac hc
  let A := collisionEnvelope b (K + 180)
  have hA : Integrable A := envelope_integrable _ _
  have hw : Integrable (fun v => logWeight K v * A v) := weighted_envelope _ _ _
  have hbg := BoltzH.angular_bound hb hγ hγ' background_smooth
    (background_bounds.enlarge (show 180 ≤ K + 180 by linarith))
  let U := fun n t => 4 * (rate T f n t + mixedError A K n)
  have hu (n : ℕ) (t) (ht : t ∈ Icc a c) :
      0 ≤ U n t ∧ production γ b (regularize n (f t)) ≤ ENNReal.ofReal (U n t) := by
    have h₁ := BoltzH.angular_bound hb hγ hγ' (hf t ht)
      ((hsp t ht 0).remove_background (hf t ht))
    have h₂ : AngularControl b γ (regularize 0 (f t)) A :=
      BoltzH.angular_bound hb hγ hγ' (regularize_smooth (hf t ht) 0)
        ((hsp t ht 0).enlarge (by linarith))
    have h' := static_bound hb hγ hγ' (hf t ht) (hp t ht)
      (equation_cutoff h (hs ht)) hA hw h₁ h₂ hbg hK n (hsp t ht n)
    exact ⟨mul_nonneg (by norm_num) h'.1, h'.2⟩
  have htime (n) := time_chain h hd ha hac hc hK n (fun t ht => hsp t ht n)
  have hconst (n) : IntegrableOn (fun _ => mixedError A K n) (Icc a c) :=
    integrable_const _
  have hi (n) : IntegrableOn (U n) (Icc a c) :=
    ((htime n).1.add (hconst n)).const_mul 4
  have hl := left_mem_Icc.mpr hac
  have hr := right_mem_Icc.mpr hac
  have htend : Tendsto (fun n => ∫ t in Icc a c, U n t) atTop
      (𝓝 (4 * (absoluteEntropy (f a) - absoluteEntropy (f c)))) := by
    have hlim := (entropy_lim (hf _ hl) (hp _ hl) hK (hsp _ hl)).sub
      (entropy_lim (hf _ hr) (hp _ hr) hK (hsp _ hr))
    have herr := (mixedError_lim hA hw).const_mul (volume.real (Icc a c))
    rw [mul_zero] at herr
    have ht := (hlim.add herr).const_mul 4
    rw [add_zero] at ht
    refine ht.congr' (.of_forall fun n => ?_)
    dsimp only [U]
    rw [integral_const_mul, integral_add (htime n).1 (hconst n), (htime n).2,
      setIntegral_const, smul_eq_mul]
  have he (t) (ht : t ∈ Icc a c) := (relative_entropy
    (hn t (Ioc_subset_Icc_self (hs ht))) (hp t ht)
    (entropy_integrable (hf t ht).continuous (hp t ht) (by linarith : 0 < K + 180)
      ((hsp t ht 0).remove_background (hf t ht)))).2
  obtain ⟨hpos,hbnd⟩ := integrate_rates hb hf hp hi hu htend
  rw [he c hr, he a hl, show ∀ x y z : ℝ, x - z + 3 / 2 - (y - z + 3 / 2) = x - y
    from fun x y z => by ring]
  exact ⟨by linarith, hbnd⟩

end Fisher.BoltzH
