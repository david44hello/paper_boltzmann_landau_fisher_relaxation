-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open scoped ContDiff

/-- Local bounds on the first two spatial derivatives and the density. -/
def jet (u : Density) (x : V) :=
  |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖

lemma jet_nonneg (u : Density) (x : V) : 0 ≤ jet u x := by unfold jet; positivity

lemma jet_value (u : Density) (x : V) : |u x| ≤ jet u x := by
  unfold jet
  linarith [norm_nonneg (fderiv ℝ u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]

def first (u : Density) (x d : V) := fderiv ℝ u x d
def second (u : Density) (x d : V) := fderiv ℝ (fderiv ℝ u) x d d

lemma jet_first (u : Density) (x d : V) : |first u x d| ≤ jet u x * ‖d‖ := by
  rw [first, ← Real.norm_eq_abs]
  refine ((fderiv ℝ u x).le_opNorm d).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold jet
  linarith [abs_nonneg (u x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]

lemma jet_second (u : Density) (x d : V) : |second u x d| ≤ jet u x * ‖d‖^2 := by
  rw [second, ← Real.norm_eq_abs, sq, ← mul_assoc]
  have h := (fderiv ℝ (fderiv ℝ u) x).le_opNorm d
  refine ((fderiv ℝ (fderiv ℝ u) x d).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      (norm_nonneg _))
  unfold jet
  exact le_add_of_nonneg_left (by positivity)

lemma jet_decay {T t : ℝ} {f : Flow} (hd : SchwartzStrips T f)
    (ht : t ∈ Ioc 0 T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, s v ^ N * jet (f t) v ≤ C := by
  have h : ∀ j : ℕ, ∃ C : ℝ, ∀ v, s v ^ N * ‖iteratedFDeriv ℝ j (f t) v‖ ≤ C := by
    intro j
    obtain ⟨C,hC⟩ := (hd j).1 t t ht.1 le_rfl ht.2 (2*N)
    refine ⟨C,fun v => ?_⟩
    have h := hC t ⟨le_rfl,le_rfl⟩ v
    rwa [pow_mul, bracket, Real.sq_sqrt (by positivity)] at h
  obtain ⟨C₀,h₀⟩ := h 0
  obtain ⟨C₁,h₁⟩ := h 1
  obtain ⟨C₂,h₂⟩ := h 2
  refine ⟨max (C₀+C₁+C₂) 0, le_max_right _ _, fun v => ?_⟩
  have he : ‖iteratedFDeriv ℝ 2 (f t) v‖ = ‖fderiv ℝ (fderiv ℝ (f t)) v‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  specialize h₀ v
  specialize h₁ v
  specialize h₂ v
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [he] at h₂
  unfold jet
  exact le_trans (by linarith) (le_max_left _ _)

lemma along_first {u : Density} (hu : ContDiff ℝ ∞ u) (x d : V) (r : ℝ) :
    HasDerivAt (fun t : ℝ => u (x+t • d)) (first u (x+r • d) d) r := by
  have h := ((hasDerivAt_id' r).smul_const d).const_add x
  simpa only [one_smul, first] using! ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h)

lemma along_second {u : Density} (hu : ContDiff ℝ ∞ u) (x d : V) (r : ℝ) :
    HasDerivAt (fun t : ℝ => first u (x+t • d) d) (second u (x+r • d) d) r := by
  have h := ((hasDerivAt_id' r).smul_const d).const_add x
  have h' := (hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hd := ((h' _).hasFDerivAt.comp_hasDerivAt r h).clm_apply (hasDerivAt_const r d)
  simpa only [one_smul, first, second, map_zero, add_zero, Function.comp_apply] using! hd

lemma remainder_unit {p q r : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (r t) t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, |r t| ≤ B) :
    |p 1 - p 0 - q 0| ≤ B := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope p q zero_lt_one
    (fun t _ => (hp t).continuousAt.continuousWithinAt) (fun t _ => hp t)
  rw [sub_zero, div_one] at h
  obtain ⟨y,hy,h'⟩ := exists_hasDerivAt_eq_slope q r hx.1
    (fun t _ => (hq t).continuousAt.continuousWithinAt) (fun t _ => hq t)
  rw [sub_zero, eq_div_iff hx.1.ne'] at h'
  rw [← h, ← h', abs_mul, abs_of_pos hx.1]
  exact (mul_le_mul (hr y ⟨hy.1.le, (hy.2.trans hx.2).le⟩) hx.2.le hx.1.le hB).trans
    (by rw [mul_one])


def linearChange (u : Density) (v w d : V) :=
  first u v d * u w + u v * first u w (-d)

lemma linearChange_add (u : Density) (v w d e : V) :
    linearChange u v w d + linearChange u v w e = linearChange u v w (d+e) := by
  simp only [linearChange, first, map_add, map_neg]
  ring

lemma linearChange_abs (u : Density) (v w d : V) :
    |linearChange u v w d| ≤ 2 * jet u v * jet u w * ‖d‖ := by
  have h₁ := mul_le_mul (jet_first u v d) (jet_value u w) (abs_nonneg _)
    (mul_nonneg (jet_nonneg _ _) (norm_nonneg _))
  have h₂ := mul_le_mul (jet_value u v) (jet_first u w (-d)) (abs_nonneg _) (jet_nonneg _ _)
  rw [norm_neg] at h₂
  unfold linearChange
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [h₁,h₂]

def quadraticChange (u : Density) (v w d : V) :=
  second u v d * u w + first u v d * first u w (-d) +
    (first u v d * first u w (-d) + u v * second u w (-d))

lemma quadraticChange_abs (u : Density) (v w d : V) :
    |quadraticChange u v w d| ≤ 4 * jet u v * jet u w * ‖d‖^2 := by
  have h₁ := mul_le_mul (jet_second u v d) (jet_value u w) (abs_nonneg _)
    (mul_nonneg (jet_nonneg _ _) (sq_nonneg _))
  have h₂ := mul_le_mul (jet_first u v d) (jet_first u w (-d)) (abs_nonneg _)
    (mul_nonneg (jet_nonneg _ _) (norm_nonneg _))
  have h₃ := mul_le_mul (jet_value u v) (jet_second u w (-d)) (abs_nonneg _) (jet_nonneg _ _)
  rw [norm_neg] at h₂ h₃
  unfold quadraticChange
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  linarith only [h₁,h₂,h₃]

theorem pair_taylor {u : Density} (hu : ContDiff ℝ ∞ u) (v w d : V) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, jet u (v+t • d) * jet u (w+t • (-d)) ≤ A) :
    |u (v+d) * u (w-d) - u v * u w - linearChange u v w d| ≤ 4*A*‖d‖^2 := by
  have hp := fun t => (along_first hu v d t).mul (along_first hu w (-d) t)
  have hq := fun t => ((along_second hu v d t).mul (along_first hu w (-d) t)).add
    ((along_first hu v d t).mul (along_second hu w (-d) t))
  have h := remainder_unit (p := fun t => u (v+t • d) * u (w+t • (-d)))
    (q := fun t => linearChange u (v+t • d) (w+t • (-d)) d)
    (r := fun t => quadraticChange u (v+t • d) (w+t • (-d)) d)
    (B := 4*A*‖d‖^2) (by positivity) hp hq (by
      intro t ht
      refine (quadraticChange_abs _ _ _ _).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (hb t ht) (sq_nonneg ‖d‖)])
  simpa only [one_smul, zero_smul, add_zero, ← sub_eq_add_neg] using h

end Fisher.Povzner
