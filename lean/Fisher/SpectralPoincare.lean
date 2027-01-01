-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LaplaceEven
public import Fisher.Subordinate
public import Fisher.RoundGreen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Variation

theorem legendre_even_le (hl : LaplaceFormula) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    1 - Spectral.legendre (2*m) x ≤ (2*m:ℝ) * (2*m+1) / 4 * (1-x^2) := by
  let a : ℝ := (1-x^2)*m
  let c : ℝ := (1-x^2)*(2*m^2-(m:ℝ))
  have hc : Continuous (fun u => Real.cos u ^ 2) := by fun_prop
  have h₁ : Continuous (fun u => 1 - laplaceTerm (2*m) x u) := by
    unfold laplaceTerm
    fun_prop
  have h₂ : Continuous (fun u => a + c * Real.cos u ^ 2) := by fun_prop
  have hle (u : ℝ) : 1 - laplaceTerm (2*m) x u ≤ a + c * Real.cos u ^ 2 := by
    have h := laplace_even_upper m (abs_le.mpr hx) (Real.abs_cos_le_one u)
    unfold laplaceTerm a c
    dsimp only at h
    convert h using 1
    ring
  have h := intervalIntegral.integral_mono (μ := volume) Real.pi_pos.le
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _) hle
  have hi : Continuous (laplaceTerm (2*m) x) := by unfold laplaceTerm; fun_prop
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul c,integral_cos_sq,intervalIntegral.integral_const,
    intervalIntegral.integral_const] at h
  all_goals try (apply Continuous.intervalIntegrable; fun_prop)
  simp only [Real.sin_pi,Real.sin_zero,mul_zero,sub_zero,zero_add,smul_eq_mul] at h
  rw [hl _ _ hx, sub_le_comm, le_div_iff₀ Real.pi_pos]
  dsimp [a,c] at h
  linarith only [h]

theorem bounded_eigenvalue (hl : LaplaceFormula) (m : ℕ) {b : Kernel}
    (hm : Measurable b) (hp : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ b x)
    (hb : ∃ C : ℝ, ∀ x ∈ Icc (-1:ℝ) 1, ‖b x‖ ≤ C) :
    Spectral.eigenvalue b (2*m) ≤ (2*m:ℝ) * (2*m+1) / 4 * B₂ b := by
  let K := (2*m:ℝ) * (2*m+1) / 4
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntegrableOn (fun x => g x * b x) (Icc (-1:ℝ) 1) := by
    obtain ⟨C,hC⟩ := hb
    refine ((hg.continuousOn.integrableOn_compact isCompact_Icc).norm.mul_const C).mono'
      (hg.measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ hx) (norm_nonneg _)
  have h1 := hi (fun x => 1-Spectral.legendre (2*m) x)
    (continuous_const.sub (HeatIdentify.continuous_legendre _))
  have h2 := hi (fun x => 1-x^2) (by fun_prop)
  have hle := setIntegral_mono_on h1 (h2.const_mul K) measurableSet_Icc (by
    intro x hx
    rw [← mul_assoc K]
    exact mul_le_mul_of_nonneg_right (legendre_even_le hl m hx) (hp _ hx))
  rw [Spectral.eigenvalue_eq_integral,intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc,B₂]
  rw [integral_const_mul] at hle
  dsimp only [K] at hle
  linarith only [hle]

theorem spectrum (hl : LaplaceFormula) (hh : EvenHarmonics)
    {b : Kernel} (hb : AngularKernel b) : BoundedSpectrum b := by
  intro f hf he n
  let k : Kernel := fun t => min (b t) (n:ℝ)
  have hk : Measurable k := hb.1.min measurable_const
  have hp (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ k x :=
    le_min (hb.2.1 x hx) (Nat.cast_nonneg _)
  have hbd : ∃ C : ℝ, ∀ c ∈ Icc (-1:ℝ) 1, ‖k c‖ ≤ C :=
    ⟨n,fun x hx => by rw [Real.norm_of_nonneg (hp x hx)]; exact min_le_right _ _⟩
  have hr : Smooth (rootD f) := fun x => (hf.1 x).sqrt (hf.2 x).ne'
  have hre : EvenSphere (rootD f) := fun x => congrArg Real.sqrt (he x)
  obtain ⟨e,he₀,he₁,he₂⟩ := hh (rootD f) hr hre
  constructor
  · have hc : Continuous (fun z : Pair => (rootD f z.2 - rootD f z.1)^2) :=
      ((hr.one.cont.comp continuous_snd).sub (hr.one.cont.comp continuous_fst)).pow 2
    refine ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm.mul_const
      (n:ℝ)).mono' (hc.measurable.mul (hk.comp cosine_cont.measurable)).aestronglyMeasurable ?_
    filter_upwards with z
    change ‖(rootD f z.2 - rootD f z.1)^2 * k (cosine z)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hp _ (cosine_mem z))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
  · have h : (∫ z : Pair, (rootD f z.2 - rootD f z.1)^2 * k (cosine z) ∂pairMeasure) ≤
        B₂ k / 2 * rootEnergy f := by
      apply hasSum_le _ (he₂ k hk hbd) (he₁.mul_left _)
      intro m
      have hl' := mul_le_mul_of_nonneg_right (bounded_eigenvalue hl m hk hp hbd) (he₀ m)
      linarith only [hl']
    rw [← root_info hf]
    apply h.trans_eq
    change B₂ k / 2 * rootEnergy f = B₂ k / 8 * (4 * rootEnergy f)
    ring

end Fisher
