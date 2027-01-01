-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HeatData
public import Fisher.Curvature

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {s θ δ : ℝ} {f : Density} {b : Kernel}

theorem moment_normalization (b : Kernel) : B₂ b = Spectral.B₂ b := by
  rw [Spectral.B₂_eq_integral, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  unfold B₂
  ring

theorem sine_moment (hs : 0 < s) (hs1 : s < 1) :
    B₂ (sinePower s) = 4 / ((1-s)*(2-s)) := by
  rw [moment_normalization]
  exact Spectral.B₂_bPow hs hs1

theorem sine_kernel (hs : 0 < s) (hs1 : s < 1) : AngularKernel (sinePower s) := by
  refine ⟨by unfold sinePower; fun_prop, fun c hc => Real.rpow_nonneg
    (div_nonneg (sub_nonneg.mpr hc.2) (by norm_num)) _, ?_⟩
  by_contra h
  have hn : 0 < B₂ (sinePower s) := by
    rw [sine_moment hs hs1]
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  rw [B₂, integral_undef h, zero_div] at hn
  exact (lt_irrefl _ hn)

/-- Standard smooth heat theory plus the two first-variation identities. -/
def HeatTheory (f : Density) : Prop :=
  ∃ F : Flow, SphericalHeat f heatKernel F ∧ HeatVariation f heatKernel F ∧
    ∀ t > 0, RoundCalculus (F t)

theorem HeatTheory.to_bounds (ht : HeatTheory f) (hf : PositiveSphere f) :
    ∃ F, SphericalHeat f heatKernel F ∧
      HeatBounds (sMass f) (heatInfo F) (heatCost heatKernel f) := by
  obtain ⟨F, e, v, c⟩ := ht
  exact ⟨F, e, spherical_riccati hf e v c
    (fun t ht => (sphere_integrable (e.smooth t ht)).1)
    (fun t ht => (sphere_integrable (e.smooth t ht)).2.1)⟩

theorem heat_spectral_lower (hf : PositiveSphere f) (ht : HeatTheory f)
    (m : Represents heatKernel (omegaWeight s) δ b) (hi : FinitePair b f)
    (hd : 0 ≤ δ) (hb : BernsteinFormula s) :
    partialSymbol s δ 10 / 2 * sFisher f ≤ jumpK b f := by
  obtain ⟨F,e,h⟩ := ht.to_bounds hf
  have hmi := m.cost hf (sphere_integrable hf).2.2.1 hi
  have hh : IntegrableOn (fun r => (1 - Real.exp (-r*10))*omegaWeight s r) (Ioi δ) :=
    (hb 10 (by norm_num)).1.mono_set (Ioi_subset_Ioi hd)
  calc
    _ = ∫ t in Ioi δ, ((1 - Real.exp (-t*10)) * omegaWeight s t) * (sFisher f/2) := by
      rw [integral_mul_const, partialSymbol]
      ring
    _ ≤ ∫ t in Ioi δ, heatCost heatKernel f t * omegaWeight s t := by
      apply setIntegral_mono_on (hh.mul_const _) hmi.1 measurableSet_Ioi
      intro t ht'
      have hx := h.linear (hd.trans_lt ht')
      rw [heatInfo, e.initial, show -10*t = -t*10 by ring] at hx
      convert mul_le_mul_of_nonneg_right hx (m.weight_nonneg t ht') using 1
      ring
    _ = _ := hmi.2

/-- Theorem 3.4(d), at local constant 5, from the heat representation. -/
theorem sine_spectral (hs : 0 < s) (hs1 : s < 1) (hb : BernsteinFormula s)
    (m : Represents heatKernel (omegaWeight s) 0 (sinePower s))
    (ht : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f)
    (ha : PairAdmissible (sinePower s)) (hj : BoundedSpectrum (sinePower s)) :
    Certified (sinePower s) (lambdaZero s) ∧
    rationalLower s ≤ lambdaZero s ∧ 3 < rationalLower s := by
  have hr := symbol_rational hs hs1 hb m.weight_nonneg
  have h6 : 0 < Spectral.psi s 6 := by
    rw [Spectral.psi_six hs hs1]
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have h10 : 0 < Spectral.psi s 10 := by
    have h' := (lt_div_iff₀ h6).mp (hr.1.trans_le hr.2)
    linarith
  have hB : 0 < B₂ (sinePower s) := by
    rw [sine_moment hs hs1]
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  refine ⟨?_, hr.2, hr.1⟩
  have hrat : lambdaZero s = 4*(Spectral.psi s 10/2) / B₂ (sinePower s) := by
    rw [lambdaZero, Spectral.psi_six hs hs1, sine_moment hs hs1]
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hrat]
  apply transfer_fisher (by positivity) (sine_kernel hs hs1) hB ha hj
  intro g hg he
  rw [(hb 10 (by norm_num)).2]
  exact heat_spectral_lower hg (ht g hg he) m (ha g hg he) le_rfl hb

/-- Theorem 4.1(a), θ-dependent and uniform constants, conditional on the
sine-power representation and spherical heat calculus. -/
theorem angular_strong (hs : 0 < s) (hs1 : s < 1)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hf : PositiveSphere f)
    (ht : HeatTheory f) (hi : FinitePair (sinePower s) f)
    (m : Represents heatKernel (omegaWeight s) 0 (sinePower s))
    (hw : LaplaceFinite s) :
    strongConstant s θ * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f ∧
    uniformConstant s * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (sinePower s) f := by
  obtain ⟨F,e,h⟩ := ht.to_bounds hf
  exact mixture_strong hf e h (sphere_integrable hf).2.2.1 m hi hθ hθs hs1 (weight_lower hs hs1 hw)

/-- Theorem 4.1(c) before even symmetrization. -/
theorem angular_cut (hs : 0 < s) (hs1 : s < 1)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hf : PositiveSphere f)
    (ht : HeatTheory f) (hi : FinitePair (truncated s δ) f)
    (m : Represents heatKernel (omegaWeight s) δ (truncated s δ))
    (hw : LaplaceFinite s) (hw0 : ∀ t > 0, 0 ≤ omegaWeight s t)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hu : sFisher f/sMass f ≤ 4/δ) :
    1/1700 / 64 * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (truncated s δ) f := by
  obtain ⟨F,e,h⟩ := ht.to_bounds hf
  exact mixture_truncated hf e h (sphere_integrable hf).2.2.1 m hi hθ hθs hs1 hd hd1 hu
    hw0 (weight_lower hs hs1 hw)

end Fisher
