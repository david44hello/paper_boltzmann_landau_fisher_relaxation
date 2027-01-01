-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailCutoff
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff FourierTransform
namespace Fisher.LandauTail
open Fisher.LandauMoment

/-- Complex Fourier transform of a real scalar test. Frequencies are in
cycles per unit length, in the convention of the real Fourier integral. -/
def spectrum (ψ : Density) : V → ℂ := 𝓕 (Complex.ofRealLI ∘ ψ)

/-- Inhomogeneous H⁴ norm on smooth compact tests, using the frequency
weight (1 + |ξ|²)² before taking the L² norm. -/
def h4 (ψ : Density) :=
  Real.sqrt (∫ ξ, (s ξ ^ 2 * ‖spectrum ψ ξ‖)^2)

def invMass : ℝ := 1 + ∫ ξ, 1 / (s ξ)^2

theorem invMass_pos : 0 < invMass := by
  unfold invMass
  exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => by positivity)

def embeddingConstant : ℝ :=
  (2 * Real.pi * ‖-(innerSL ℝ (E := V))‖)^2 * Real.sqrt invMass

theorem embeddingConstant_nonneg : 0 ≤ embeddingConstant := by
  unfold embeddingConstant
  positivity

variable {ψ : Density}

theorem complex_smooth (hs : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (Complex.ofRealLI ∘ ψ) := Complex.ofRealLI.contDiff.comp hs

theorem complex_compact (hc : HasCompactSupport ψ) :
    HasCompactSupport (Complex.ofRealLI ∘ ψ) := hc.comp_left (map_zero _)

theorem spectrum_integrable (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (k : ℕ) :
    Integrable (fun ξ => ‖ξ‖^k * ‖spectrum ψ ξ‖) :=
  (𝓕 ((complex_compact hc).toSchwartzMap (complex_smooth hs))).integrable_pow_mul volume k

theorem freq_growth (ξ : V) : s ξ ^ 4 ≤ 16 * (1 + ‖ξ‖^8) := by
  unfold s
  rcases le_total (‖ξ‖^2) 1 with h | h
  · have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + ‖ξ‖^2 by positivity)
      (show 1 + ‖ξ‖^2 ≤ 2 by linarith) 4
    linarith only [h₁, show 0 ≤ ‖ξ‖^8 by positivity]
  · have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + ‖ξ‖^2 by positivity)
      (show 1 + ‖ξ‖^2 ≤ 2*‖ξ‖^2 by linarith) 4
    linarith only [h₁]

theorem h4_integrable (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun ξ => (s ξ^2 * ‖spectrum ψ ξ‖)^2) := by
  let C := ∫ v, ‖(Complex.ofRealLI ∘ ψ) v‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hm : Continuous (spectrum ψ) :=
    (𝓕 ((complex_compact hc).toSchwartzMap (complex_smooth hs))).continuous
  have h₀ : Integrable (fun ξ => ‖spectrum ψ ξ‖) := by simpa using spectrum_integrable hs hc 0
  refine ((h₀.add (spectrum_integrable hs hc 8)).const_mul (16*C)).mono' ?_ (ae_of_all _ ?_)
  · have h : Continuous s := by unfold s; fun_prop
    exact (((h.pow 2).mul hm.norm).pow 2).aestronglyMeasurable
  intro ξ
  have hb : ‖spectrum ψ ξ‖ ≤ C := Real.norm_fourier_le_integral_norm _ _
  have he := mul_le_mul (freq_growth ξ) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (mul_self_nonneg _) (by positivity)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg (s ξ ^ 2 * ‖spectrum ψ ξ‖))]
  linarith only [he]

theorem fourier_moment (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ ξ, ‖ξ‖^2 * ‖spectrum ψ ξ‖) ≤ Real.sqrt invMass * h4 ψ := by
  let m := ∫ ξ, ‖ξ‖^2 * ‖spectrum ψ ξ‖
  have hm : 0 ≤ m := integral_nonneg fun _ => by positivity
  have hM := invMass_pos
  have hi := spectrum_integrable hs hc 2
  have hi' := h4_integrable hs hc
  have h₁ := (reciprocal_integrable 1).const_mul (m^2)
  have h₂ := hi'.const_mul (invMass^2)
  have h :
      (∫ ξ, 2*m*invMass * (‖ξ‖^2 * ‖spectrum ψ ξ‖)) ≤
        ∫ ξ, m^2 * (1 / s ξ^2) + invMass^2 * (s ξ^2 * ‖spectrum ψ ξ‖)^2 := by
    apply integral_mono (hi.const_mul _) (h₁.add h₂)
    intro ξ
    have hx := s_pos ξ
    have he := mul_le_mul_of_nonneg_right (show ‖ξ‖^2 ≤ s ξ by unfold s; linarith)
      (show 0 ≤ 2*m*invMass*‖spectrum ψ ξ‖ by positivity)
    have hs' := sq_nonneg (m / s ξ - invMass * (s ξ^2 * ‖spectrum ψ ξ‖))
    have ha : (m / s ξ)^2 = m^2 * (1 / s ξ^2) := by rw [div_pow]; ring
    have hb : m / s ξ * (invMass * (s ξ^2 * ‖spectrum ψ ξ‖)) =
        m * invMass * s ξ * ‖spectrum ψ ξ‖ := by field_simp
    dsimp only [Pi.add_apply]
    rw [sub_sq, ha, mul_assoc (2:ℝ) (m/s ξ), hb] at hs'
    linarith only [he,hs']
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h
  let Q := ∫ ξ, (s ξ^2 * ‖spectrum ψ ξ‖)^2
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  change 2*m*invMass * m ≤ m^2 * _ + invMass^2 * Q at h
  have ha : (∫ ξ, 1 / s ξ^2) ≤ invMass := by unfold invMass; linarith
  change m ≤ _ * Real.sqrt Q
  apply (sq_le_sq₀ hm (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt hQ]
  apply le_of_mul_le_mul_left _ hM
  linarith only [h, mul_le_mul_of_nonneg_left ha (sq_nonneg m)]

theorem hessian_norm (hs : ContDiff ℝ ∞ ψ) (v : V) :
    ‖fderiv ℝ (gradient ψ) v‖ = ‖iteratedFDeriv ℝ 2 (Complex.ofRealLI ∘ ψ) v‖ := by
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (i := 2) hs.contDiffAt (by simp)]
  have he := (InnerProductSpace.toDual ℝ V).symm.norm_iteratedFDeriv_comp_left
    (fderiv ℝ ψ) v 1
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at he
  exact he

/-- Sobolev embedding for the test norm follows from Fourier inversion
of the full second derivative and weighted Cauchy–Schwarz. -/
theorem h4_test (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Test ψ (embeddingConstant * h4 ψ) := by
  refine ⟨hs.differentiable (by simp), (grad_smooth hs).differentiable one_ne_zero, ?_⟩
  let q := Complex.ofRealLI ∘ ψ
  let H := iteratedFDeriv ℝ 2 q
  let L := -(innerSL ℝ (E := V))
  let C := (2 * Real.pi * ‖L‖)^2
  have hq : ContDiff ℝ ∞ q := complex_smooth hs
  have hcompact : HasCompactSupport q := complex_compact hc
  have hcont (n : ℕ) : Continuous (iteratedFDeriv ℝ n q) :=
    hq.continuous_iteratedFDeriv (by simp)
  have hi (n : ℕ) : Integrable (iteratedFDeriv ℝ n q) :=
    (hcont n).integrable_of_hasCompactSupport (hcompact.iteratedFDeriv n)
  have hfreq : 𝓕 H = fun ξ => VectorFourier.fourierPowSMulRight L (spectrum ψ) ξ 2 :=
    Real.fourier_iteratedFDeriv (N := ⊤) hq (fun n _ => hi n) (by simp)
  have hm : Continuous (spectrum ψ) :=
    (𝓕 ((complex_compact hc).toSchwartzMap (complex_smooth hs))).continuous
  have hf : Integrable (𝓕 H) := by
    rw [hfreq]
    exact VectorFourier.integrable_fourierPowSMulRight L (spectrum_integrable hs hc 2)
      hm.aestronglyMeasurable
  intro v
  rw [hessian_norm hs]
  have he : 𝓕⁻ (𝓕 H) v = H v := (hi 2).fourierInv_fourier_eq hf (hcont 2).continuousAt
  change ‖H v‖ ≤ _
  rw [← he, Real.fourierInv_eq_fourier_neg]
  calc
    _ ≤ ∫ ξ, ‖𝓕 H ξ‖ := Real.norm_fourier_le_integral_norm _ _
    _ ≤ ∫ ξ, C * (‖ξ‖^2 * ‖spectrum ψ ξ‖) := by
      refine integral_mono hf.norm ((spectrum_integrable hs hc 2).const_mul C) ?_
      intro ξ
      dsimp only
      rw [hfreq, ← mul_assoc]
      exact VectorFourier.norm_fourierPowSMulRight_le L (spectrum ψ) ξ 2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (fourier_moment hs hc) (show 0 ≤ C from sq_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm

end Fisher.LandauTail
