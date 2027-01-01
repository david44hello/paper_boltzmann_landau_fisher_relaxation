-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Physical
public import Fisher.Symmetry
public import Fisher.OffPoles

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {s θ : ℝ} {f : Density}

structure Subordination (s : ℝ) : Prop where
  exactKernel : Represents heatKernel (omegaWeight s) 0 (sinePower s)
  cutoff : ∀ δ > 0, Represents heatKernel (omegaWeight s) δ (truncated s δ)

def FiniteAngular : Prop :=
  ∀ b : Kernel, AngularKernel b → PairAdmissible b

theorem angular_general {b : Kernel} {a : ℝ} (ha : 0 < a)
    (hf : PositiveSphere f) (he : EvenSphere f)
    (hi : FinitePair (sinePower s) f) (hb : FinitePair b f)
    (hl : ScaledBelow a (symm (sinePower s)) (symm b)) :
    a * jumpK (sinePower s) f ≤ jumpK b f := by
  obtain ⟨hs,hs',_⟩ := even_pair hf he hi
  obtain ⟨hc,hc',_⟩ := even_pair hf he hb
  rw [← hs', ← hc']
  exact jumpK_comparison hf hs hc hl

theorem superlinear (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hf : PositiveSphere f) (he : EvenSphere f)
    (ht : HeatTheory f) (hm : Subordination s)
    (hi : FiniteAngular) (hc : ∀ δ > 0, AngularKernel (truncated s δ)) :
    Superlinear s θ f := by
  have hfin := hi _ (sine_kernel hs hs1) f hf he
  obtain ⟨h1,h2⟩ := angular_strong hs hs1 hθ hθs hf ht hfin hm.exactKernel (weight_finite hs hs1)
  refine ⟨h1,h2,?_,?_⟩
  · intro b hb a ha hl
    have h3 := angular_general ha hf he hfin (hi b hb f hf he) hl
    exact ⟨h3, by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2 ha.le).trans h3⟩
  · intro δ hd hu
    have hfi := hi _ (hc _ hd.1) f hf he
    rw [(even_pair hf he hfi).2.1]
    exact angular_cut hs hs1 hθ hθs hf ht hfi (hm.cutoff δ hd.1) (weight_finite hs hs1)
      (fun _ hr => (omega_pos hs hs1 hr).le) hd.1 hd.2 hu

theorem physical_scaled {p : ℝ} (hp : 1 < p) :
    ScaledBelow (Scatter.cLower p) (symm (sinePower (Scatter.s p)))
      (symm (Scatter.angularKernel p)) :=
  off_poles.mono fun _ hx => (Scatter.even_comparison hp hx).1

theorem physical_superlinear {p : ℝ} (hp : 1 < p) (hf : PositiveSphere f) (he : EvenSphere f)
    (hi : FinitePair (sinePower (Scatter.s p)) f)
    (hc : FinitePair (Scatter.angularKernel p) f)
    (h : Superlinear (Scatter.s p) θ f) :
    Scatter.cLower p * uniformConstant (Scatter.s p) *
      (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK (Scatter.angularKernel p) f := by
  have hx := angular_general (scat_positive hp).1 hf he hi hc (physical_scaled hp)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.uniform (scat_positive hp).1.le).trans hx

end Fisher
