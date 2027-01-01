-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Representative
public import Fisher.KernelPerturbation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Representative
variable {γ s A B L δ : ℝ} {b : Kernel}

theorem PowerComparison.lower (h : PowerComparison b s A B) :
    ScaledBelow A (symm (sinePower s)) (symm b) :=
  cosine_quasiMeasurePreserving.ae (h.2.2.mono fun _ hc => hc.1)

theorem physical_comparison_both {p : ℝ} (hp : 1 < p) :
    PowerComparison (collisionKernel p) (Scatter.s p) (Scatter.cLower p) (Scatter.cUpper p) := by
  refine ⟨Scatter.cLower_pos hp,Scatter.cUpper_pos hp,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [symm,symm,physical_open hp hx,physical_open hp (neg_mem hx)]
  exact Scatter.even_comparison hp hx

theorem PowerComparison.perturbed (h : PowerComparison b s A B) (hs : s ≤ 3/4) (hd : 0 < δ) :
    PowerComparison (perturb b δ) (3/4) δ (B+δ) := by
  refine ⟨hd,add_pos h.2.1 hd,?_⟩
  filter_upwards [h.2.2,ae_restrict_mem measurableSet_Ioo] with x hu hx
  rw [symm_perturb,add_mul]
  exact ⟨le_add_of_nonneg_left ((mul_pos h.1 (symm_sinePower_pos s hx)).le.trans hu.1),
    add_le_add_left (hu.2.trans (mul_le_mul_of_nonneg_left (symm_sinePower_mono hs hx) h.2.1.le)) _⟩

theorem PowerComparison.versions (h : PowerComparison b s A B) (hs : 0 < s)
    (hb : AngularKernel b) : KernelVersions b s := by
  obtain ⟨ha,hB,hc⟩ := h
  let d := evenVersion s b A B
  obtain ⟨ht,_,hr⟩ := representatives hb ha hB hc
  have h₁ := hr d (by simp [d])
  have h₂ := hr (tilde s d A) (by simp [d])
  have h₃ := hr (b22 s d) (by simp [d])
  refine ⟨⟨d,h₁.1,h₁.2.2.1,h₁.2.1,A/2*(Real.pi/2)^(-2-2*s),by positivity,
    B*Real.pi^(2+2*s),by positivity,?_⟩,⟨_,h₂.1,h₂.2.2.1,A,ha,
    B*Real.pi^(2+2*s),by positivity,fun _ hθ => tilde_theta hs.le ht hθ⟩,
    ⟨_,h₃.1,h₃.2.2.1,A/2*(Real.pi/2)^(-2-2*s),by positivity,
    2*B*Real.pi^(2+2*s)/(Real.pi/2)^(-1-2*s),by positivity,fun _ hθ =>
      b22_theta hs.le ht hθ⟩⟩
  intro θ hθ
  have H := symm_sin_bounds hs.le ht hθ
  rw [h₁.2.1] at H
  exact H

theorem perturb_range (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis)
    (h : PowerComparison b s A B) (hs : γ+2*s ≤ -2) (hd : 0 < δ) :
    BoltzmannRange (perturb b δ) γ (3/4) δ (min L (lambdaZero (3/4))) ∧
    PowerComparison (perturb b δ) (3/4) δ (B+δ) ∧ -2 < γ+2*(3/4:ℝ) := by
  have hs' : (0:ℝ) < 3/4 := by norm_num
  have hs1 : (3:ℝ)/4 < 1 := by norm_num
  have hk := sine_kernel hs' hs1
  have hc := h.perturbed (by linarith [r.allowed.1]) hd
  obtain ⟨hU,hl,h₃⟩ := (hg.sine hs' hs1).spectral hs' hs1
  have hγ : γ^2/4 < lambdaZero (3/4) := by nlinarith [r.allowed.1,r.allowed.2.1]
  refine ⟨⟨allowed_perturb r.allowed hk hd.le,hs',hs1,hd,hc.lower,lt_min r.margin hγ,
    mix_certificate r.allowed.2.2.1 hk hd.le r.cert ?_⟩,hc,by linarith [r.allowed.1]⟩
  exact hU

end Fisher
