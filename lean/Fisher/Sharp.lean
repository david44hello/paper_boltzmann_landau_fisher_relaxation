-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.SharpIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

/-- Proposition 4.3. The same even positive polynomials realize quadratic
Fisher growth, the power bound and the cutoff bound. Both pair integrals
are finite for each of the kernels. -/
theorem chebyshev_bounds {n : ℕ} (hn : 4 ≤ n) :
    PositiveSphere (chebyshev n) ∧ EvenSphere (chebyshev n) ∧ InRange (chebyshev n) ∧
    sMass (chebyshev n) ∈ Icc (1/2:ℝ) (3/2) ∧
    sFisher (chebyshev n) ∈ Icc ((n:ℝ)^2 / 100) (8 * (n:ℝ)^2) ∧
    (∀ s : ℝ, 0 < s → s < 1 →
      FinitePair (sinePower s) (chebyshev n) ∧
      jumpK (sinePower s) (chebyshev n) ≤ kernelConstant s * (n:ℝ) ^ (2+2*s) ∧
      kernelConstant s * (n:ℝ) ^ (2+2*s) ≤ (kernelConstant s * 100 * (150:ℝ)^s) *
        (sMass (chebyshev n) ^ (-s) * sFisher (chebyshev n) ^ (1+s))) ∧
    (∀ (b : Kernel) (B : ℝ), Cutoff b B →
      FinitePair b (chebyshev n) ∧ jumpK b (chebyshev n) ≤ 4 * B * sFisher (chebyshev n)) := by
  have hn' : 1 ≤ n := by omega
  refine ⟨chebyshev_positive n, chebyshev_even n, chebyshev_range n, chebyshev_mass n,
    ⟨chebyshev_fisher_lower hn, chebyshev_fisher_upper hn'⟩, ?_, ?_⟩
  · intro s hs hs'
    obtain ⟨hi, hk⟩ := power_kernel_bound hn' hs hs'
    exact ⟨hi, hk, frequency_to_power hn hs hs'⟩
  · exact fun _ _ hb => cutoff_bound (chebyshev_positive n) (chebyshev_range n) hb

/-- Proposition 4.3(a). Even restricting to the indicated density range and
finite pair integrals, no positive coefficient works above exponent `1+s`. -/
theorem power_sharpness {s θ : ℝ} (hs : 0 < s) (hs' : s < 1) (hθ : s < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : Density, PositiveSphere f → EvenSphere f →
      InRange f → FinitePair (sinePower s) f →
      c * sMass f ^ (-θ) * sFisher f ^ (1+θ) ≤ jumpK (sinePower s) f := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn, hk⟩ := ((eventually_ge_atTop 4).and (power_obstruction hs hs' hθ hc)).exists
  have hi := (power_kernel_bound (show 1 ≤ n by omega) hs hs').1
  apply hk.not_ge
  rw [power, ← mul_assoc]
  exact h _ (chebyshev_positive n) (chebyshev_even n) (chebyshev_range n) hi

/-- Proposition 4.3(b). Every positive excess exponent fails for a bounded
nonnegative measurable kernel, already on the same restricted class. -/
theorem cutoff_sharpness {b : Kernel} {B θ : ℝ} (hb : Cutoff b B) (hθ : 0 < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : Density, PositiveSphere f → EvenSphere f →
      InRange f → FinitePair b f →
      c * sMass f ^ (-θ) * sFisher f ^ (1+θ) ≤ jumpK b f := by
  rintro ⟨c, hc, h⟩
  have hf : ∀ᶠ n in atTop, PositiveSphere (chebyshev n) ∧ InRange (chebyshev n) :=
    Eventually.of_forall fun n => ⟨chebyshev_positive n, chebyshev_range n⟩
  obtain ⟨n, hk⟩ := (cutoff_obstruction hb hθ hc chebyshev_growth hf).exists
  have hi := (cutoff_bound (chebyshev_positive n) (chebyshev_range n) hb).1
  apply hk.not_ge
  rw [power, ← mul_assoc]
  exact h _ (chebyshev_positive n) (chebyshev_even n) (chebyshev_range n) hi

end Fisher.Sharp
