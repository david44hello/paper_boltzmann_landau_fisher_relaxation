-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailTrace
public import Fisher.LandauTailPairing
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- The scalar Cauchy bound in the form used after integrating a time
derivative over an arbitrary subinterval. -/
theorem square_integral {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntegrableOn u (Ioc a b)) (hi₂ : IntegrableOn (fun t => (u t)^2) (Ioc a b)) :
    (∫ t in Ioc a b, u t)^2 ≤ (b-a) * ∫ t in Ioc a b, (u t)^2 := by
  rcases eq_or_lt_of_le hab with he | he
  · subst b; simp
  let m := ∫ t in Ioc a b, u t
  let L := b-a
  have hL : 0 < L := sub_pos.mpr he
  have hs : 0 ≤ ∫ t in Ioc a b, ((L^2*(u t)^2 - 2*L*m*u t) + m^2) := by
    apply integral_nonneg
    intro t
    change 0 ≤ L^2*(u t)^2 - 2*L*m*u t + m^2
    linarith only [sq_nonneg (L*u t - m)]
  have ha := Integrable.const_mul hi₂ (L^2)
  have hb := Integrable.const_mul hi (2*L*m)
  have hc : IntegrableOn (fun _ : ℝ => m^2) (Ioc a b) := integrableOn_const measure_Ioc_lt_top.ne
  have hd : IntegrableOn (fun t => L^2*(u t)^2 - 2*L*m*u t) (Ioc a b) := ha.sub hb
  rw [integral_add hd hc, integral_sub ha hb, integral_const_mul, integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hs
  change 0 ≤ L^2 * _ - 2*L*m*m + L*m^2 at hs
  change m^2 ≤ L * _
  apply le_of_mul_le_mul_left _ hL
  linarith only [hs]

variable {ψ : Density} {B γ T H : ℝ} {f : Flow}

theorem collision_ae_measurable (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f) :
    AEStronglyMeasurable (fun t => collision ψ γ (f t)) (volume.restrict (Ioc 0 T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine (measurable_deriv (fun t => tested ψ (f t))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (weak_derivative h hc hs.lift hγ.1 ht).deriv

/-- L² time control of the genuine weak collision pairing. -/
theorem collision_L2 (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0) (hT : 0 ≤ T)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t))
    (hi : IntegrableOn (fun t => dissipation γ (f t)) (Ioc 0 T))
    (hH : (∫ t in Ioc 0 T, dissipation γ (f t)) ≤ H) :
    IntegrableOn (fun t => collision ψ γ (f t)) (Ioc 0 T) ∧
    IntegrableOn (fun t => collision ψ γ (f t)^2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, collision ψ γ (f t)^2) ≤ 2*(578*B)^2 * (H+T) := by
  let u := fun t => collision ψ γ (f t)
  let D := fun t => dissipation γ (f t)
  let K := 578*B
  let G := fun t => 2*K^2 * (D t + 1)
  have hm := collision_ae_measurable h hγ hc hs
  have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hG : IntegrableOn G (Ioc 0 T) := (Integrable.add hi h₁).const_mul _
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (u t)^2 ≤ G t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu : |u t| ≤ K * (Real.sqrt (D t) + 1) := (time_test h hγ hc hs hn ht).2
    have hD : 0 ≤ D t := dissipation_nonneg (fun v => (hc.positive t ⟨ht.1,ht.2.le⟩ v).le) γ
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hu)).mpr hu
    rw [sq_abs, mul_pow] at hsq
    have hsqrt : (Real.sqrt (D t)+1)^2 ≤ 2*(D t+1) := by
      nlinarith [Real.sq_sqrt hD, sq_nonneg (Real.sqrt (D t)-1)]
    unfold G
    linarith only [hsq, mul_le_mul_of_nonneg_left hsqrt (sq_nonneg K)]
  have hu₂ : IntegrableOn (fun t => u t ^ 2) (Ioc 0 T) := by
    refine Integrable.mono' hG (by simp only [sq]; exact hm.mul hm) ?_
    exact hb.mono fun t ht => by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hu : IntegrableOn u (Ioc 0 T) := by
    refine Integrable.mono' (Integrable.add hu₂ h₁) hm ?_
    refine ae_of_all _ fun t => ?_
    change ‖u t‖ ≤ u t^2 + 1
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u t|-1), sq_abs (u t)]
  refine ⟨hu, hu₂, (integral_mono_ae hu₂ hG hb).trans ?_⟩
  unfold G D K
  rw [integral_const_mul, integral_add hi h₁, setIntegral_const, Real.volume_real_Ioc_of_le hT,
    smul_eq_mul, sub_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hH le_rfl) (by positivity)

/-- Time-integrated weak equation and uniform half-Hölder estimate. The
dissipation budget is the only entropy input. -/
theorem time_increment (h : Test ψ B) (hψ : ContDiff ℝ ∞ ψ) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : Classical .landau γ T f) (hs : SchwartzStrips T f)
    (hn : ∀ t ∈ Icc 0 T, Normalized (f t)) (h₀ : EnergyTrace T f)
    (hi : IntegrableOn (fun t => dissipation γ (f t)) (Ioc 0 T))
    (hH : (∫ t in Ioc 0 T, dissipation γ (f t)) ≤ H)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    tested ψ (f b) - tested ψ (f a) = (∫ t in Ioc a b, collision ψ γ (f t)) ∧
    |tested ψ (f b) - tested ψ (f a)| ≤
      578*B * Real.sqrt (2*(H+T)) * Real.sqrt (b-a) := by
  have hT := (ha.trans hab).trans hb
  obtain ⟨hu, hu₂, hbound⟩ := collision_L2 h hγ hT hc hs hn hi hH
  have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
  have he : (∫ t in Ioc a b, collision ψ γ (f t)) = tested ψ (f b) - tested ψ (f a) := by
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((continuous_tested h hψ hc hs h₀ hn).mono (Icc_subset_Icc ha hb)) ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hu.mono_set hsub))
    exact fun t ht => weak_derivative h hc hs.lift hγ.1 ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  refine ⟨he.symm, ?_⟩
  have he' := (setIntegral_mono_set hu₂ (ae_of_all _ (fun _ => sq_nonneg _))
    (ae_of_all _ (fun _ h => hsub h))).trans hbound
  have hh := (square_integral hab (hu.mono_set hsub) (hu₂.mono_set hsub)).trans
    (mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hab))
  have hH₀ : 0 ≤ H :=
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun t ht => dissipation_nonneg (fun v => (hc.positive t ht v).le) γ))).trans hH
  have hB := h.nonneg
  rw [← he]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.mpr hab)]
  linarith only [hh]

end Fisher.LandauTail
