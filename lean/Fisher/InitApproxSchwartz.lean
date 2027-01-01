-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxNormalize

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian
open scoped SchwartzMap

lemma norm_le_bracket (x : V) : ‖x‖ ≤ bracket x := by
  have h : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [bracket_pos x]

lemma one_le_bracket (x : V) : 1 ≤ bracket x := by
  have h : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [bracket_pos x, sq_nonneg ‖x‖]

theorem homogeneous_weight {q : ℝ} (hq : 0 ≤ q) :
    GaussianWeight (fun v : V => ‖v‖ ^ q) := by
  have hc : Continuous (fun v : V => ‖v‖ ^ q) :=
    continuous_id.norm.rpow_const (fun _ => Or.inr hq)
  have h (v : V) : ‖‖v‖ ^ q * gauss v‖ ≤ ‖bracket v ^ q * gauss v‖ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg v)
      (norm_le_bracket v) hq) (norm_nonneg _)
  obtain ⟨C, hC⟩ := (polynomial_weight q).bounded
  exact ⟨hc, (polynomial_weight q).integrable.mono
    (hc.mul continuous_gauss).aestronglyMeasurable (.of_forall h),
    C, fun v => (h v).trans (hC v)⟩

section Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : V → E}

private lemma temperate_derivative (hp : Function.HasTemperateGrowth p) :
    Function.HasTemperateGrowth (fderiv ℝ p) := by
  refine ⟨hp.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hp.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩

/-- A Gaussian times a function of temperate growth retains this form
under differentiation, also for operator-valued factors. -/
private lemma derivative_factor (hp : Function.HasTemperateGrowth p) :
    ∃ q : V → (V →L[ℝ] E), Function.HasTemperateGrowth q ∧
      fderiv ℝ (gauss • p) = gauss • q := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).flip
  let B := StrongDual.smulRightL ℝ V E
  have hb := B.bilinear_hasTemperateGrowth L.hasTemperateGrowth hp
  refine ⟨_, (temperate_derivative hp).sub hb, ?_⟩
  ext x w
  rw [fderiv_smul (smooth_gauss.differentiable (by simp) x)
    (hp.1.differentiable (by simp) x)]
  change gauss x • fderiv ℝ p x w + (fderiv ℝ gauss x w) • p x =
    gauss x • (fderiv ℝ p x w - ⟪w, x⟫ • p x)
  rw [gauss_deriv, smul_sub, smul_smul, mul_comm, neg_smul, sub_eq_add_neg]

private lemma factor_bound (hp : Function.HasTemperateGrowth p) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖(gauss • p) x‖ ≤ C := by
  obtain ⟨j, A, ha⟩ := hp.2 0
  simp only [norm_iteratedFDeriv_zero] at ha
  obtain ⟨B, hb⟩ := (polynomial_weight ((k + j : ℕ) : ℝ)).bounded
  refine ⟨|A| * 2 ^ j * B, fun x => ?_⟩
  have hm := gauss_pos x
  have hx := norm_le_bracket x
  have hx0 := bracket_pos x
  have hy : 1 + ‖x‖ ≤ 2 * bracket x := by linarith [one_le_bracket x]
  have hz := hb x
  rw [Real.rpow_natCast, Real.norm_of_nonneg (mul_nonneg
    (pow_nonneg (bracket_pos _).le _) hm.le)] at hz
  change ‖x‖ ^ k * ‖gauss x • p x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  calc
    _ ≤ bracket x ^ k * (gauss x * (|A| * (2 * bracket x) ^ j)) := by
      have h' : ‖p x‖ ≤ |A| * (2 * bracket x) ^ j := by
        refine (ha x).trans ?_
        gcongr
        exact le_abs_self A
      gcongr
    _ = |A| * 2 ^ j * (bracket x ^ (k + j) * gauss x) := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

private lemma factor_decay (n k : ℕ) (hp : Function.HasTemperateGrowth p) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gauss • p) x‖ ≤ C := by
  induction n generalizing E with
  | zero => simpa only [norm_iteratedFDeriv_zero] using factor_bound hp k
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := derivative_factor hp
    simp_rw [← norm_iteratedFDeriv_fderiv, h]
    exact ih hq

end Decay

/-- The standard Maxwellian as a Schwartz function. -/
def maxwellian : 𝓢(V, ℝ) where
  toFun := gauss
  smooth' := smooth_gauss
  decay' k n := by
    have h := factor_decay n k (Function.HasTemperateGrowth.const (E := V) (1 : ℝ))
    rwa [show gauss • (fun _ : V => (1 : ℝ)) = gauss by ext; simp] at h

/-- All derivatives have rapid decay, by the exact Maxwellian tail. -/
theorem Prepared.schwartz {g : Density} (hg : Prepared g) :
    ∃ F : 𝓢(V, ℝ), (F : Density) = g := by
  obtain ⟨c, _, hk⟩ := hg.tail
  have hd : ContDiff ℝ ∞ (g - c • gauss) := hg.smooth.sub (contDiff_const.smul smooth_gauss)
  refine ⟨hk.toSchwartzMap hd + c • maxwellian, ?_⟩
  change g - c • gauss + c • gauss = g
  exact sub_add_cancel _ _

variable {g : Density}

/-- The lower bound is uniform on every fixed ball. -/
theorem Prepared.lower_ball (hg : Prepared g) (R : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, ‖v‖ ≤ R → b ≤ g v := by
  obtain ⟨c, hc, h⟩ := hg.lower
  let A := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨c * (A * Real.exp (-(R ^ 2) / 2)), by positivity, fun v hv => ?_⟩
  refine le_trans ?_ (h v)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg v])) ha.le) hc.le

/-- Each smooth datum individually has finite moments and weighted supremum
bounds, even at orders for which the original datum has infinite moments. -/
theorem Prepared.weighted {w : Density} (hg : Prepared g) (hw : GaussianWeight w) :
    Integrable (fun v => w v * g v) ∧ ∃ C : ℝ, ∀ v, ‖w v * g v‖ ≤ C := by
  obtain ⟨A, ha, hu⟩ := hg.upper
  have h (v : V) : ‖w v * g v‖ ≤ A * ‖w v * gauss v‖ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hg.positive v).le,
      Real.norm_of_nonneg (gauss_pos v).le, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (hu v) (norm_nonneg _)
  obtain ⟨B, hb⟩ := hw.bounded
  exact ⟨(hw.integrable.norm.const_mul A).mono'
    (hw.cont.mul hg.smooth.continuous).aestronglyMeasurable (.of_forall h),
    A * B, fun v => (h v).trans (mul_le_mul_of_nonneg_left (hb v) ha.le)⟩

/-- The square root differs from a Maxwellian square root by a smooth
compactly supported function, so its classical gradient is in L². -/
theorem Prepared.rootGrad (hg : Prepared g) : RootGrad g (gradient (root g)) := by
  have hs : ContDiff ℝ ∞ (root g) := hg.smooth.sqrt fun v => (hg.positive v).ne'
  have hd := hs.differentiable (by simp)
  refine ⟨weak_of_classical hd (grad_cont hs) (fun _ _ => inner_gradient_left.symm), ?_⟩
  obtain ⟨c, hc, hk⟩ := hg.tail
  let u := root g - Real.sqrt c • root gauss
  have hu : ContDiff ℝ ∞ u := hs.sub (contDiff_const.smul smooth_root_gauss)
  have hcu : HasCompactSupport u := by
    apply hk.mono
    intro v hv he
    apply hv
    change g v - c * gauss v = 0 at he
    change Real.sqrt (g v) - Real.sqrt c * Real.sqrt (gauss v) = 0
    rw [sub_eq_zero.mp he, Real.sqrt_mul hc.le, sub_self]
  have hcg : HasCompactSupport (gradient u) := by
    apply (hcu.fderiv ℝ).mono
    intro v hv he
    apply hv
    change fderiv ℝ u v = 0 at he
    simp [gradient, he]
  have hmem : MemLp (gradient u) 2 volume := (grad_cont hu).memLp_of_hasCompactSupport hcg
  suffices he : gradient u + Real.sqrt c • maxwellGrad = gradient (root g) by
    rw [← he]
    exact hmem.add (maxwell_root_grad.2.const_smul (Real.sqrt c))
  funext v
  apply ext_inner_right ℝ
  intro w
  change ⟪gradient u v + Real.sqrt c • maxwellGrad v, w⟫ = ⟪gradient (root g) v, w⟫
  have dm := smooth_root_gauss.differentiable (by simp) v
  rw [inner_add_left, real_inner_smul_left, inner_gradient_left, inner_gradient_left,
    ← deriv_root_gauss]
  unfold u
  rw [fderiv_sub (hd v) (dm.const_smul _), fderiv_const_smul dm]
  change fderiv ℝ (root g) v w - Real.sqrt c * fderiv ℝ (root gauss) v w + _ = _
  ring

theorem Prepared.smoothInfo_integrable (hg : Prepared g) :
    Integrable (fun v => ‖(2 : ℝ) • gradient (root g) v + Real.sqrt (g v) • v‖ ^ 2) := by
  have h := (oscillator_norm hg.normalized hg.rootGrad).1
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

end Fisher.InitApprox
