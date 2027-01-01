-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Margin

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Order on kernels at almost every pair of scattering directions. -/
def Below (b c : Kernel) : Prop :=
  ∀ᵐ p ∂pairMeasure, b (cosine p) ≤ c (cosine p)

def PairAdmissible (b : Kernel) : Prop :=
  ∀ f : Density, PositiveSphere f → EvenSphere f → FinitePair b f

theorem cost_comparison {g : Pair → ℝ} {b c : Kernel} {r : ℝ}
    (hg : ∀ p, 0 ≤ g p) (hb : Integrable (pairCost g b) pairMeasure)
    (hc : Integrable (pairCost g c) pairMeasure) (hr : ScaledBelow r b c) :
    r * (∫ p, pairCost g b p ∂pairMeasure) ≤ ∫ p, pairCost g c p ∂pairMeasure := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hb.const_mul r) hc
  filter_upwards [hr] with p hp
  unfold pairCost
  simpa only [mul_left_comm r (g p)] using mul_le_mul_of_nonneg_left hp (hg p)

theorem jumpK_comparison {f : Density} {b c : Kernel} {r : ℝ}
    (hf : PositiveSphere f) (hb : FinitePair b f) (hc : FinitePair c f)
    (hr : ScaledBelow r b c) : r * jumpK b f ≤ jumpK c f :=
  cost_comparison (jumpCost_nonneg hf) hb.curvature hc.curvature hr

theorem jumpK_nonneg {f : Density} {b : Kernel} (hf : PositiveSphere f)
    (hb : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ b c) : 0 ≤ jumpK b f :=
  integral_nonneg (fun p => mul_nonneg (jumpCost_nonneg hf p) (hb _ (cosine_mem p)))

theorem jumpH_nonneg {f : Density} {b : Kernel} (hf : PositiveSphere f)
    (hb : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ b c) : 0 ≤ jumpH b f :=
  integral_nonneg (fun p => mul_nonneg (hellCost_nonneg hf p) (hb _ (cosine_mem p)))

theorem Certified.weaken {b : Kernel} {L L' : ℝ} (cert : Certified b L)
    (hb : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ b c) (h : L' ≤ L) : Certified b L' := by
  intro f hf he
  obtain ⟨hi, hle⟩ := cert f hf he
  exact ⟨hi, (mul_le_mul_of_nonneg_right h (jumpH_nonneg hf hb)).trans hle⟩

/-- The comparison factor is the ratio of the lower and upper kernel constants. -/
theorem Certified.compare {b c : Kernel} {a A L : ℝ} (cert : Certified b L)
    (hc : PairAdmissible c) (ha : 0 ≤ a) (hA : 0 < A) (hL : 0 ≤ L)
    (hl : ScaledBelow a b c)
    (hu : ∀ᵐ p ∂pairMeasure, c (cosine p) ≤ A * b (cosine p)) :
    Certified c (a / A * L) := by
  intro f hf he
  have hi := hc f hf he
  obtain ⟨hb, hcert⟩ := cert f hf he
  have hr : ScaledBelow (1/A) c b := by
    filter_upwards [hu] with p hp
    rw [one_div, inv_mul_le_iff₀ hA]
    exact hp
  have hh : 1/A * jumpH c f ≤ jumpH b f :=
    cost_comparison (hellCost_nonneg hf) hi.hellinger hb.hellinger hr
  refine ⟨hi, ?_⟩
  calc
    _ = a * (L * (1/A * jumpH c f)) := by ring
    _ ≤ a * (L * jumpH b f) := by gcongr
    _ ≤ a * jumpK b f := mul_le_mul_of_nonneg_left hcert ha
    _ ≤ _ := jumpK_comparison hf hb hi hl

/-- Transfer of the spectral comparison and the strict margin in Theorem 3.5(b). -/
theorem physical_soft {b c : Kernel} {a A s L : ℝ}
    (hs : 3/4 ≤ s) (hs1 : s < 1) (ha : 0 < a) (hA : 0 < A)
    (hr : a/A = scatteringRatio s) (hL : rationalLower s ≤ L)
    (hc : PairAdmissible c) (cert : Certified b L)
    (hl : ScaledBelow a b c)
    (hu : ∀ᵐ p ∂pairMeasure, c (cosine p) ≤ A * b (cosine p)) :
    Certified c (scatteringRatio s * L) ∧
      25/24 * ((1-4*s)^2/4) ≤ scatteringRatio s * L ∧
      (1-4*s)^2/4 < 25/24 * ((1-4*s)^2/4) := by
  have h4 := (rationalLower_ge_four hs hs1.le).trans hL
  have ht := cert.compare hc ha.le hA (by linarith) hl hu
  rw [hr] at ht
  exact ⟨ht, physical_margin hs hs1.le hL⟩

/-- Pointwise Hellinger comparison at any pair of nonnegative values. -/
theorem hellinger_root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1/2 * ((a-b)^2 / (a+b)) ≤ (Real.sqrt a - Real.sqrt b)^2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h, div_zero, mul_zero]
    exact sq_nonneg _
  rw [← mul_div_assoc, div_le_iff₀ h]
  have hd : a-b = (Real.sqrt a - Real.sqrt b)*(Real.sqrt a + Real.sqrt b) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hab : (Real.sqrt a + Real.sqrt b)^2 ≤ 2*(a+b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]
  rw [hd, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg (Real.sqrt a - Real.sqrt b))]

end Fisher
