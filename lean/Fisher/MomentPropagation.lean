-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.EntropyGrowth
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {T c C H B : ℝ} {m D : ℝ → ℝ}

/-- The coefficient B may be arbitrarily large or small. An affine barrier
for the hard-potential moment keeps the bound independent of B. -/
theorem hard_barrier (hT : 0 < T) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 < B)
    (hm : ContinuousOn m (Icc 0 T)) (hm0 : 0 ≤ m 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt m d t ∧ d ≤ B * (C - c * m t)) :
    m T ≤ m 0 + C/c := by
  let F := fun t => Real.exp (B*c*t) * (m t - C/c)
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_const.mul continuous_id).rexp.continuousOn.mul
        (hm.sub continuousOn_const)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,h,_⟩ := hd t ht
      exact ((((hasDerivAt_id' t).const_mul (B*c)).exp).mul (h.sub_const (C/c))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,h,hb⟩ := hd t ht
    have hf := (((hasDerivAt_id' t).const_mul (B*c)).exp).mul (h.sub_const (C/c))
    rw [show deriv F t = _ from hf.deriv]
    simp only [mul_one]
    have hp := mul_le_mul_of_nonneg_left hb (Real.exp_pos (B*c*t)).le
    rw [mul_sub, show Real.exp (B*c*t)*(B*c)*(C/c) = Real.exp (B*c*t)*B*C by field_simp]
    linarith only [hp]
  have he := hanti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) hT.le
  simp only [F, mul_zero, Real.exp_zero, one_mul] at he
  have he1 : 1 ≤ Real.exp (B*c*T) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases h : 0 ≤ m T - C/c
  · linarith [mul_le_mul_of_nonneg_right he1 h, div_nonneg hC hc.le]
  · linarith

theorem moderate_barrier (hT : 0 < T) (hm : ContinuousOn m (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt m d t ∧ d ≤ C * B) :
    m T ≤ m 0 + C*B*T := by
  let F := fun t => m t - C*B*t
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hm.sub (continuous_const.mul continuous_id).continuousOn
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,h,_⟩ := hd t ht
      exact (h.sub ((hasDerivAt_id' t).const_mul (C*B))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,h,hb⟩ := hd t ht
    rw [show deriv F t = _ from (h.sub ((hasDerivAt_id' t).const_mul (C*B))).deriv]
    linarith
  have he := hanti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) hT.le
  simp only [F, mul_zero, sub_zero] at he
  linarith

/-- The last time comparison for all three polynomial moment regimes. -/
def Propagated (γ B H C m₀ t : ℝ) : ℝ :=
  if 0 ≤ γ then m₀ + C else if -2 ≤ γ then m₀ + C*B*t else Real.exp H * (m₀ + C*B*t)

theorem propagation_envelope {γ m₀ t : ℝ} (hm : 0 ≤ m₀) (hC : 0 ≤ C)
    (hB : 0 < B) (hH : 0 ≤ H) (ht : 0 ≤ t) :
    Propagated γ B H C m₀ t ≤
      if 0 ≤ γ then (1+C) * (1+m₀)
      else Real.exp H * (1+C*B) * (1+m₀) * (1+t) := by
  have hh := Real.one_le_exp_iff.mpr hH
  have hn : m₀ + C*B*t ≤ (1+C*B) * (1+m₀) * (1+t) := by
    have hcb := mul_nonneg hC hB.le
    nlinarith only [hm,ht,hcb, mul_nonneg hm ht, mul_nonneg hcb hm,
      mul_nonneg (mul_nonneg hcb hm) ht, zero_le_one (α := ℝ)]
  have hu := mul_le_mul_of_nonneg_left hn (Real.exp_pos H).le
  rw [Propagated]
  split_ifs <;> nlinarith [mul_nonneg hm hC,
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ m₀ + C*B*t)]

end Fisher
