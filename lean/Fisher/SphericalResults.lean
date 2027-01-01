-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LaplaceProof
public import Fisher.DirectSpectrum
public import Fisher.CircleEstimate
public import Fisher.RoundIdentity
public import Fisher.PhysicalLimit
public import Fisher.SpectralPoincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {s δ p : ℝ}

/-- Theorem 3.4(a), in the original spherical integral convention. -/
theorem spherical_eigenvalue (hs : 0 < s) (ht : s < 1) (n : ℕ) (x : Sphere) :
    (∫ z : Sphere, (1 - Spectral.legendre n (cosine (x,z))) *
      sinePower s (cosine (x,z)) ∂surf) = Spectral.psi s (n * (n+1:ℝ)) := by
  let g : ℝ → ℝ := fun c => (1 - Spectral.legendre n c) * sinePower s c
  have hg : Measurable g := (measurable_const.sub
    (HeatIdentify.continuous_legendre n).measurable).mul (sine_kernel hs ht).1
  have hu : Measurable (fun z : Sphere => cosine (x,z)) :=
    Variation.cosine_cont.measurable.comp (measurable_const.prodMk measurable_id)
  change (∫ z : Sphere, g (cosine (x,z)) ∂surf) = _
  rw [← integral_map hu.aemeasurable hg.aestronglyMeasurable,
    Variation.cosine_law,integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, ← Spectral.eigenvalue_bPow hs ht, Spectral.eigenvalue_eq_integral,
    intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc,one_div]
  rfl

theorem sine_mixture (hs : 0 < s) (hs1 : s < 1) : SineMixture s := by
  have hw := omega_bernstein hs hs1
  refine ⟨fun _ hx => subordination_pointwise hs hs1 hx,fun _ hd => cutoff_smooth hs hs1 hd,?_,
    fun _ hx => HeatIdentify.antitoneOn_cutoff hs hs1 heat_series hw heat_continuous hx,
    fun _ hx => HeatIdentify.tendsto_cutoff hs hs1 heat_series hw heat_continuous hx,
    fun _ he => HeatIdentify.tendstoUniformlyOn_cutoff hs hs1 heat_series hw heat_continuous he,
    HeatIdentify.tendsto_cutoff_pole hs hs1 heat_series hw heat_continuous⟩
  intro d hd
  obtain ⟨B,hB⟩ := HeatIdentify.bounded_cutoff hs hs1 heat_series hw heat_continuous hd
  exact ⟨B,fun x hx => ⟨truncated_pos hs hs1 hd hx,(hB x hx).2⟩⟩

/-- The spherical jump inequality by rotation averaging and the sharp
shift estimate for a periodic function on the circle. -/
theorem direct_spectrum {b : Kernel} (hb : AngularKernel b) : BoundedSpectrum b :=
  DirectSpectrum.spectrum (@CircleEstimate.bound) hb

namespace SphereAnalysis
theorem geometry (_ : SphereAnalysis) : SphereFacts := sphere_facts

variable (h : SphereAnalysis)
include h

theorem heat : ∀ g, PositiveSphere g → EvenSphere g → HeatTheory g :=
  h.geometry.heat h.evolution

theorem bounded {b : Kernel} (hb : AngularKernel b) : BoundedSpectrum b :=
  direct_spectrum hb

theorem sine (hs : 0 < s) (hs1 : s < 1) : SineInputs s :=
  sine_inputs hs hs1 (subordination hs hs1) h.heat (h.bounded (sine_kernel hs hs1))

theorem truncated_certificate (hs : 0 < s) (hs1 : s < 1) (hd : 0 < δ) :
    Certified (truncated s δ) (lambdaCut s δ) :=
  let hb := cutoff_angular hs hs1 hd
  cutoff_certificate hs hs1 hd hb (cutoff_second_mode hs hs1 hd)
    ((subordination hs hs1).cutoff δ hd) h.heat hb.pairAdmissible (h.bounded hb)

/-- Theorem 3.4(d), including the limit of the lower constants. -/
theorem sine_spectral_bounds (hs : 0 < s) (hs1 : s < 1) :
    (∀ f, PositiveSphere f → EvenSphere f →
      Spectral.psi s 10 / 2 * sFisher f ≤ jumpK (sinePower s) f) ∧
    lambdaZero s ≤ best (sinePower s) ∧ rationalLower s ≤ lambdaZero s ∧
    3 < rationalLower s ∧
    Approximates (fun d => symm (truncated s d)) (symm (sinePower s)) ∧
    (∀ d > 0, 3 < lambdaCut s d ∧ lambdaCut s d ≤ best (symm (truncated s d))) ∧
    Tendsto (lambdaCut s) (𝓝[>] 0) (𝓝 (lambdaZero s)) := by
  have hb := bernstein_exact hs hs1
  have hk := sine_kernel hs hs1
  have hm := subordination hs hs1
  obtain ⟨h₀,h₁,h₂⟩ := sine_best hs hs1 hm h.heat (h.bounded hk)
  refine ⟨?_,h₀,h₁,h₂,symm_approx hs hs1,fun _ hd => symm_cut_best hs hs1 hd h.heat
    (h.bounded (cutoff_angular hs hs1 hd)),(cutoff_spec hs hs1 hb).2⟩
  intro f hf he
  rw [(hb 10 (by norm_num)).2]
  exact heat_spectral_lower hf (h.heat f hf he) hm.exactKernel (hk.pairAdmissible f hf he)
    le_rfl hb

theorem physical_soft_bounds (hp : 1 < p) (hpr : p ≤ 4/3) :
    scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ≤ best (collisionKernel p) ∧
    25/24 * ((1-4*Scatter.s p)^2/4) ≤ scatteringRatio (Scatter.s p) * lambdaZero (Scatter.s p) ∧
    (1-4*Scatter.s p)^2/4 < 25/24 * ((1-4*Scatter.s p)^2/4) ∧
    Approximates (ratioCut p) (symm (collisionKernel p)) ∧
    ENNReal.ofReal (25/24*((1-4*Scatter.s p)^2/4)) ≤
      Filter.liminf (fun d => ENNReal.ofReal (best (ratioCut p d))) (𝓝[>] 0) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  obtain ⟨h₁,h₂,h₃⟩ := physical_very_soft_best hp hpr (h.sine hs hs1)
  exact ⟨h₁,h₂,h₃,ratio_approx hp,ratio_liminf hp hpr h.heat
    fun _ hd => h.bounded (cutoff_angular hs hs1 hd)⟩

theorem physical_other_bounds (hp : 4/3 < p) :
    1 ≤ best (collisionKernel p) ∧ (1-4*Scatter.s p)^2 / 4 < 1 ∧
    ∀ δ > 0, 1 ≤ best (clipped p δ) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hb,hg⟩ := physical_other_best hp (h.bounded (kernel_angular hp1))
  exact ⟨hb,hg,fun _ hd => clipped_best hp hd (h.bounded (clipped_angular hp1 hd))⟩

theorem physical_cutoffs (hp : 1 < p) (hp' : p ≤ 4/3) :
    let g := truncated (Scatter.s p)
    ∃ d : ℕ → ℝ, Scatter.CutoffSchedule p g (lambdaCut (Scatter.s p)) (lambdaZero (Scatter.s p)) d ∧
      Scatter.CutoffProperties p g d (fun k => Scatter.cutoff p g (d k)) ∧
      ∀ k, Certified (Scatter.cutoff p g (d k)) (99/98 * ((1-4*Scatter.s p)^2 / 4)) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  exact unsym_bridge hp hp' (cutoff_family hp) (fun _ hd => cutoff_angular hs hs1 hd)
    (fun _ hd => h.truncated_certificate hs hs1 hd)

end SphereAnalysis

end Fisher
