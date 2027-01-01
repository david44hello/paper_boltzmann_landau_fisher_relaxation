-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevEstimates

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

/-- The three time-slice estimates, with the derivatives in the two
Sobolev norms exhibited as weak gradients. -/
structure Bounds (f : Density) (G : V → V) (Φ C₁ C : ℝ) : Prop where
  info_int : Integrable (fun v => ‖(2 : ℝ) • G v + Real.sqrt (f v) • v‖ ^ 2)
  weak_density : WeakGrad (f - gauss) (gradDiff f G)
  density_int : Integrable (f - gauss)
  grad_int : Integrable (gradDiff f G)
  weak_root : WeakGrad (root f - root gauss) (G - maxwellGrad)
  root_mem : MemLp (root f - root gauss) 2 volume
  grad_mem : MemLp (G - maxwellGrad) 2 volume
  density_mem : MemLp (f - gauss) 3 volume
  w11 : lpNorm (f - gauss) 1 volume + lpNorm (gradDiff f G) 1 volume ≤
    (2 + Real.sqrt 6) * Real.sqrt Φ
  h1 : lpNorm (root f - root gauss) 2 volume ^ 2 + lpNorm (G - maxwellGrad) 2 volume ^ 2
    ≤ 3 / 2 * Φ
  l3 : lpNorm (f - gauss) 3 volume ≤ C * (1 + Real.sqrt C₁) * Real.sqrt Φ

/-- Corollary 6.5. A single positive constant works for every normalized
velocity density, weak square-root gradient and pair of information bounds.
The numerical bounds may be the time-dependent envelope and a uniform bound. -/
theorem time_slice :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Density) (G : V → V) (Φ C₁ : ℝ),
      Normalized f → RootGrad f G → relativeInfo f G ≤ Φ → relativeInfo f G ≤ C₁ →
      Bounds f G Φ C₁ C := by
  have hS := sobolevConstant_pos
  refine ⟨2 * sobolevConstant ^ 2, by positivity, ?_⟩
  intro f G Φ C₁ hf hg hΦ hC
  obtain ⟨wd, i, j⟩ := weak_grad_diff hf hg
  obtain ⟨m, b⟩ := l3_bound hf hg hΦ hC
  have ho := (oscillator_norm hf hg).1
  exact ⟨(memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).mp ho, wd, i, j,
    weak_sub hg.1 weak_maxwell, (root_norm hf.nonneg hf.mass).1.sub root_gauss_norm.1,
    hg.2.sub maxwell_root_grad.2, m, w11_bound hf hg hΦ, (h1_bound hf hg hΦ).2, b⟩

end Fisher.Sobolev
