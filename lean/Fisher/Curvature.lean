-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Azimuth
public import Fisher.Regular
public import Fisher.CutPoincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Classical bounded-kernel spectral inequality, applied to the square
root of an even density and the truncations of b. -/
def BoundedJump (b : Kernel) (f : Density) : Prop :=
  ∀ n : ℕ, let c : Kernel := fun t => min (b t) (n:ℝ)
          let g : Pair → ℝ := fun p => (Real.sqrt (f p.2) - Real.sqrt (f p.1))^2
          Integrable (pairCost g c) pairMeasure ∧
          (∫ p, pairCost g c p ∂pairMeasure) ≤ B₂ c / 8 * sFisher f

/-- First two moments in polar coordinates, with normalized azimuth. -/
def PolarMoments (b : Kernel) : Prop :=
  ∀ (x : Sphere) (y : V), ⟪y,(x:V)⟫ = 0 →
    let a : Sphere → ℝ := fun z => (1-⟪(z:V),(x:V)⟫^2) * b (cosine (x,z))
    let c : Sphere → ℝ := fun z => ⟪(z:V),y⟫^2 * b (cosine (x,z))
    Integrable a surf ∧ Integrable c surf ∧
    (∫ z, a z ∂surf) = B₂ b ∧ (∫ z, c z ∂surf) = B₂ b/2 * ‖y‖^2

def BoundedSpectrum (b : Kernel) : Prop :=
  ∀ f, PositiveSphere f → EvenSphere f → BoundedJump b f

variable {b : Kernel} {f : Density}

theorem hellinger_upper (hf : PositiveSphere f) (hb : AngularKernel b)
    (hi : FinitePair b f) (hj : BoundedJump b f) :
    jumpH b f ≤ B₂ b / 4 * sFisher f := by
  obtain ⟨hl, hu⟩ := jump_poincare hf hb hi.hellinger hj
  linarith only [hl.trans hu]

theorem curvature_lower (hf : PositiveSphere f) (hb : AngularKernel b)
    (hi : Integrable (pairCost (jumpCost f) b) pairMeasure) (hp : PolarMoments b) :
    B₂ b / 4 * sFisher f ≤ jumpK b f :=
  azimuth_lower hf hb hi (sphere_integrable hf).1 hp

theorem certified_one (hb : AngularKernel b) (ha : PairAdmissible b)
    (hj : BoundedSpectrum b) (hp : PolarMoments b) : Certified b 1 := by
  intro f hf he
  have hi := ha f hf he
  refine ⟨hi, ?_⟩
  rw [one_mul]
  exact (hellinger_upper hf hb hi (hj f hf he)).trans (curvature_lower hf hb hi.curvature hp)

theorem transfer_fisher {k : ℝ} (hk : 0 ≤ k) (hb : AngularKernel b)
    (hB : 0 < B₂ b) (ha : PairAdmissible b) (hj : BoundedSpectrum b)
    (hle : ∀ f, PositiveSphere f → EvenSphere f → k * sFisher f ≤ jumpK b f) :
    Certified b (4*k / B₂ b) := by
  intro f hf he
  have hi := ha f hf he
  refine ⟨hi, ?_⟩
  calc
    _ ≤ 4*k / B₂ b * (B₂ b / 4 * sFisher f) :=
      mul_le_mul_of_nonneg_left (hellinger_upper hf hb hi (hj f hf he)) (by positivity)
    _ = k * sFisher f := by field_simp
    _ ≤ _ := hle f hf he

/-- One nondegenerate density suffices to bound the set of constants. -/
def NontrivialJump (b : Kernel) : Prop :=
  ∃ f, PositiveSphere f ∧ EvenSphere f ∧ 0 < jumpH b f

theorem Certified.le_best {L : ℝ} (hl : 0 ≤ L) (cert : Certified b L)
    (hj : NontrivialJump b) : L ≤ best b := by
  obtain ⟨g,hg,he,hp⟩ := hj
  refine le_csSup ?_ ⟨hl,cert⟩
  refine ⟨jumpK b g / jumpH b g, fun l h => (le_div_iff₀ hp).mpr ?_⟩
  exact (h.2 g hg he).2

theorem certified_best {L : ℝ} (hl : 0 ≤ L) (cert : Certified b L)
    (hb : AngularKernel b) : Certified b (best b) := by
  intro f hf he
  have hcurr := cert f hf he
  refine ⟨hcurr.1, ?_⟩
  rcases (jumpH_nonneg hf hb.2.1).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact jumpK_nonneg hf hb.2.1
  rw [← le_div_iff₀ hp]
  apply csSup_le (show (constants b).Nonempty from ⟨L,hl,cert⟩)
  intro l h
  exact (le_div_iff₀ hp).mpr (h.2 f hf he).2

end Fisher
