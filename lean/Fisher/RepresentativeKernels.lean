-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeSymm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

open Real

variable {s A B x θ : ℝ} {b : Kernel}

/-- The one-pole representative, including the value at the back pole. -/
def tilde (s : ℝ) (b : Kernel) (A : ℝ) : Kernel := fun c =>
  if c ∈ Ioo (-1 : ℝ) 1 then
    symm b c / symm (sinePower s) c * sinePower s c
  else A * sinePower s c

theorem tilde_neg_one (s : ℝ) (b : Kernel) (A : ℝ) :
    tilde s b A (-1) = A * sinePower s (-1) := by
  simp [tilde]

theorem measurable_tilde (hb : Measurable b) (s A : ℝ) : Measurable (tilde s b A) :=
  Measurable.ite measurableSet_Ioo
    (((measurable_symm hb).div (measurable_symm (measurable_sinePower s))).mul
      (measurable_sinePower s)) (measurable_const.mul (measurable_sinePower s))

theorem symm_tilde_of_mem (s : ℝ) (b : Kernel) (A : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    symm (tilde s b A) x = symm b x := by
  change (tilde s b A x + tilde s b A (-x)) / 2 = _
  simp only [tilde, ite_eq_left hx, ite_eq_left (neg_mem hx), symm_neg]
  rw [← mul_add, mul_div_assoc]
  exact div_mul_cancel₀ _ (symm_sinePower_pos s hx).ne'

theorem sameSymm_tilde (s : ℝ) (b : Kernel) (A : ℝ) : SameSymm b (tilde s b A) :=
  SameSymm.of_forall fun _ hx => (symm_tilde_of_mem s b A hx).symm

theorem tilde_bounds (h : TwoSided s b A B) (hx : x ∈ Icc (-1 : ℝ) 1) :
    A * sinePower s x ≤ tilde s b A x ∧ tilde s b A x ≤ B * sinePower s x := by
  have hp : 0 ≤ sinePower s x := Real.rpow_nonneg (by linarith [hx.2] :
    0 ≤ (1 - x) / 2) _
  unfold tilde
  split
  · rename_i hi
    have hl := (le_div_iff₀ (symm_sinePower_pos s hi)).2 (h.2.2 x hi).1
    have hu := (div_le_iff₀ (symm_sinePower_pos s hi)).2 (h.2.2 x hi).2
    exact ⟨mul_le_mul_of_nonneg_right hl hp, mul_le_mul_of_nonneg_right hu hp⟩
  · exact ⟨le_rfl, mul_le_mul_of_nonneg_right h.le hp⟩

theorem angular_tilde (hb : AngularKernel b) (h : TwoSided s b A B) :
    AngularKernel (tilde s b A) := by
  apply (sameSymm_tilde s b A).angular hb (measurable_tilde hb.1 s A)
  intro x hx
  exact (mul_nonneg h.1.le (Real.rpow_nonneg (by linarith [hx.2] :
    0 ≤ (1 - x) / 2) _)).trans (tilde_bounds h hx).1

/-- Angular density used to apportion the even part between opposite directions. -/
def profile (s θ : ℝ) : ℝ := θ ^ (-1 - 2 * s)

lemma profile_pos (s : ℝ) (hθ : 0 < θ) : 0 < profile s θ := rpow_pos_of_pos hθ _

/-- Representative for the bound on the angular density including the sine Jacobian. -/
def b22 (s : ℝ) (b : Kernel) : Kernel := fun c =>
  if c ∈ Ioo (-1 : ℝ) 1 then
    2 * symm b c * profile s (arccos c) /
      (profile s (arccos c) + profile s (arccos (-c)))
  else symm b c

theorem measurable_b22 (hb : Measurable b) (s : ℝ) : Measurable (b22 s b) := by
  have hm := measurable_symm hb
  have hp : Measurable (fun x : ℝ => profile s (arccos x)) :=
    continuous_arccos.measurable.pow_const _
  exact Measurable.ite measurableSet_Ioo
    (((measurable_const.mul hm).mul hp).div (hp.add (hp.comp measurable_neg))) hm

theorem symm_b22 (s : ℝ) (b : Kernel) : symm (b22 s b) = symm b := by
  funext x
  change (b22 s b x + b22 s b (-x)) / 2 = _
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have hp := add_pos (profile_pos s (arccos_pos.mpr hx.2))
      (profile_pos s (arccos_pos.mpr (neg_mem hx).2))
    simp only [b22, ite_eq_left hx, ite_eq_left (neg_mem hx), symm_neg, neg_neg]
    rw [add_comm (profile s (arccos (-x))), ← add_div, ← mul_add,
      mul_div_cancel_right₀ _ hp.ne']
    ring
  · have hn : -x ∉ Ioo (-1 : ℝ) 1 := fun hi => hx (by simpa using neg_mem hi)
    simp only [b22, ite_eq_right hx, ite_eq_right hn, symm_neg]
    ring

theorem sameSymm_b22 (s : ℝ) (b : Kernel) : SameSymm b (b22 s b) := by
  unfold SameSymm
  rw [symm_b22]

theorem angular_b22 (hb : AngularKernel b) (s : ℝ) : AngularKernel (b22 s b) := by
  apply (sameSymm_b22 s b).angular hb (measurable_b22 hb.1 s)
  intro x hx
  have hn := (angular_symm hb).2.1 x hx
  unfold b22
  split
  · rename_i hi
    have hp := profile_pos s (arccos_pos.mpr hi.2)
    have hq := profile_pos s (arccos_pos.mpr (neg_mem hi).2)
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hn) hp.le) (add_pos hp hq).le
  · exact hn

lemma cos_mem (hθ : θ ∈ Ioo 0 π) : cos θ ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  · simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1

theorem b22_cos (s : ℝ) (b : Kernel) (hθ : θ ∈ Ioo 0 π) :
    b22 s b (cos θ) = 2 * symm b (cos θ) * profile s θ /
      (profile s θ + profile s (π - θ)) := by
  simp only [b22, ite_eq_left (cos_mem hθ), arccos_neg, arccos_cos hθ.1.le hθ.2.le]

/-- With the common endpoint convention all three even parts agree everywhere. -/
theorem representatives_symm (s : ℝ) (b : Kernel) (A B : ℝ) :
    let d := evenVersion s b A B
    symm d = d ∧ symm (tilde s d A) = d ∧ symm (b22 s d) = d := by
  intro d
  have hd : symm d = d := symm_evenVersion s b A B
  refine ⟨hd, ?_, (symm_b22 s d).trans hd⟩
  funext x
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [symm_tilde_of_mem s d A hx, hd]
  · have hn : -x ∉ Ioo (-1 : ℝ) 1 := fun hi => hx (by simpa using neg_mem hi)
    change (tilde s d A x + tilde s d A (-x)) / 2 = evenVersion s b A B x
    simp only [tilde, evenVersion, ite_eq_right hx, ite_eq_right hn, symm]
    ring

end Fisher.Representative
