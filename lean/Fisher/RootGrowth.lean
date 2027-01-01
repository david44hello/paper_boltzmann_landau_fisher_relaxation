-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

open scoped ContDiff

private theorem local_decay_bound (n : ℕ) (A : ℝ) (x z : V)
    (hz : ‖z - x‖ ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (h : (1 + ‖z‖)^n * b ≤ A) :
    b ≤ (|A| + 1) * 2^n / (1 + ‖x‖)^n := by
  have hdist : 1 + ‖x‖ ≤ 2 * (1 + ‖z‖) := by
    have ht := norm_sub_le z (z - x)
    rw [sub_sub_cancel] at ht
    linarith [norm_nonneg z]
  have hpow : (1 + ‖x‖)^n ≤ (2 * (1 + ‖z‖))^n :=
    pow_le_pow_left₀ (by positivity) hdist n
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖)^n)).2
  calc
    b * (1 + ‖x‖)^n ≤ b * (2 * (1 + ‖z‖))^n :=
      mul_le_mul_of_nonneg_left hpow hb
    _ = ((1 + ‖z‖)^n * b) * 2^n := by
      rw [mul_pow]
      ring
    _ ≤ (|A| + 1) * 2^n :=
      mul_le_mul_of_nonneg_right
        (h.trans (by linarith [le_abs_self A])) (by positivity)

private theorem root_gradient_sq (f : Density) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x, 0 < f x) (x : V) :
    ‖gradient (fun z => Real.sqrt (f z)) x‖^2 =
      ‖gradient f x‖^2 / (4 * f x) := by
  have hd :=
    ((hf.differentiable (by simp) x).hasFDerivAt.sqrt (hp x).ne').fderiv
  simp only [gradient, Function.comp_apply, LinearIsometryEquiv.norm_map]
  rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [div_pow, inv_pow, mul_pow, one_pow, Real.sq_sqrt (hp x).le] <;>
    ring

/-- Spatial decay of the first two derivatives transfers to the weak root energy. -/
theorem root_decay (f : Density) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x : V, (1+‖x‖)^n *
      (‖gradient f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖) ≤ C)
    (htaylor : ∀ (x : V) (C : ℝ), 0 < C → ‖gradient f x‖ ≤ C →
      (∀ z : V, ‖z-x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) →
      ‖gradient f x‖^2 ≤ 4*C*f x) :
    ∀ n : ℕ, ∃ C : ℝ, ∀ x : V, (1+‖x‖)^n *
      ‖gradient (fun z => Real.sqrt (f z)) x‖^2 ≤ C := by
  intro n
  obtain ⟨A, hA⟩ := h n
  refine ⟨(|A| + 1) * 2^n, ?_⟩
  intro x
  let Cx : ℝ := (|A| + 1) * 2^n / (1 + ‖x‖)^n
  have hpos : 0 < Cx := by
    unfold Cx
    positivity
  have hlocal : ∀ z : V, ‖z - x‖ ≤ 1 →
      ‖gradient f z‖ + ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ Cx := by
    intro z hz
    exact local_decay_bound n A x z hz (by positivity) (hA z)
  have hg : ‖gradient f x‖ ≤ Cx := by
    have hx := hlocal x (by simp)
    linarith only [hx, norm_nonneg (fderiv ℝ (fderiv ℝ f) x)]
  have hh : ∀ z : V, ‖z - x‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ Cx := by
    intro z hz
    linarith only [hlocal z hz, norm_nonneg (gradient f z)]
  have ht := htaylor x Cx hpos hg hh
  have hroot : ‖gradient (fun z => Real.sqrt (f z)) x‖^2 ≤ Cx := by
    rw [root_gradient_sq f hf hp x]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (hp x))).2
    calc
      ‖gradient f x‖^2 ≤ 4 * Cx * f x := ht
      _ = Cx * (4 * f x) := by ring
  rw [mul_comm ((1 + ‖x‖)^n)]
  unfold Cx at hroot
  exact (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖)^n)).1 hroot

end Fisher
