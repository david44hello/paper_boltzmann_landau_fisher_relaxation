-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

def drift (u : Density) : V → V := fun v => u v • v

/-- The first-order operator annihilating the square root of the Maxwellian. -/
def oscillator (u : Density) (G : V → V) : V → V := (2 : ℝ) • G + drift u

/-- Gradient of the square root of the Maxwellian. -/
def maxwellGrad : V → V := (-(1/2) : ℝ) • drift (root gauss)

/-- Density gradient reconstructed from the weak square-root gradient. -/
def densityGrad (f : Density) (G : V → V) : V → V := root f • ((2 : ℝ) • G)

variable {f : Density} {G : V → V}

lemma norm_two_sq {E : Type*} [NormedAddCommGroup E] {u : V → E}
    (h : MemLp u 2 volume) :
    lpNorm u 2 volume ^ 2 = ∫ v, ‖u v‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

lemma norm_two_sq_real {u : Density} (h : MemLp u 2 volume) :
    lpNorm u 2 volume ^ 2 = ∫ v, u v ^ 2 := by
  simp [norm_two_sq h]

lemma holder_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Density} {A : V → E} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hu : MemLp u p volume) (hA : MemLp A q volume) :
    lpNorm (u • A) r volume ≤ lpNorm u p volume * lpNorm A q volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hA.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hA.aestronglyMeasurable)

lemma norm_ae_eq {E : Type*} [NormedAddCommGroup E] {u w : V → E}
    (h : u =ᵐ[volume] w) (p : ℝ≥0∞) : lpNorm u p volume = lpNorm w p volume :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

lemma root_sq (hf : ∀ᵐ v, 0 ≤ f v) : (fun v => root f v ^ 2) =ᵐ[volume] f :=
  hf.mono fun _ h => Real.sq_sqrt h

lemma root_norm (hf : ∀ᵐ v, 0 ≤ f v) (hm : ∫ v, f v = 1) :
    MemLp (root f) 2 volume ∧ lpNorm (root f) 2 volume = 1 := by
  have hi : Integrable f := .of_integral_ne_zero (by rw [hm]; norm_num)
  have h : MemLp (root f) 2 volume :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).2
        (hi.congr (root_sq hf).symm)
  refine ⟨h, ?_⟩
  have hh := norm_two_sq_real h
  rw [integral_congr_ae (root_sq hf), hm] at hh
  nlinarith [lpNorm_nonneg (f := root f) (p := 2) (μ := volume)]

lemma drift_norm (hf : ∀ᵐ v, 0 ≤ f v) (hm : ∫ v, f v = 1)
    (he : ∫ v, ‖v‖ ^ 2 * f v = 3) :
    MemLp (drift (root f)) 2 volume ∧ lpNorm (drift (root f)) 2 volume = Real.sqrt 3 := by
  have hi : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    .of_integral_ne_zero (by rw [he]; norm_num)
  have eq : (fun v => ‖drift (root f) v‖ ^ 2) =ᵐ[volume] fun v => ‖v‖ ^ 2 * f v := by
    filter_upwards [root_sq hf] with v hv
    simp only [drift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hv, mul_comm]
  have h : MemLp (drift (root f)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((root_norm hf hm).1.aestronglyMeasurable.smul aestronglyMeasurable_id)).2
        (hi.congr eq.symm)
  refine ⟨h, ?_⟩
  rw [← Real.sqrt_sq (lpNorm_nonneg (f := drift (root f)) (p := 2) (μ := volume)),
    norm_two_sq h, integral_congr_ae eq, he]

lemma oscillator_norm (hf : Normalized f) (hg : RootGrad f G) :
    MemLp (oscillator (root f) G) 2 volume ∧
    lpNorm (oscillator (root f) G) 2 volume ^ 2 = relativeInfo f G := by
  have h := (hg.2.const_smul (2 : ℝ)).add (drift_norm hf.nonneg hf.mass hf.energy).1
  exact ⟨h, norm_two_sq h⟩

lemma gauss_pos (v : V) : 0 < gauss v := by
  unfold gauss
  positivity

lemma gauss_mass : ∫ v, gauss v = 1 := by
  unfold gauss
  rw [integral_const_mul]
  simp_rw [show ∀ v : V, -(‖v‖ ^ 2) / 2 = -(1/2 : ℝ) * ‖v‖ ^ 2 by intro v; ring]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  norm_num [V, show Real.pi / (1/2) = 2 * Real.pi by ring, neg_div,
    Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
  exact inv_mul_cancel₀ (by positivity)

lemma gauss_nonneg : ∀ᵐ v, 0 ≤ gauss v :=
  .of_forall fun v => (gauss_pos v).le

lemma root_gauss_norm : MemLp (root gauss) 2 volume ∧ lpNorm (root gauss) 2 volume = 1 :=
  root_norm gauss_nonneg gauss_mass

lemma root_factor (hf : ∀ᵐ v, 0 ≤ f v) :
    (root f - root gauss) • (root f + root gauss) =ᵐ[volume] f - gauss := by
  filter_upwards [root_sq hf, root_sq gauss_nonneg] with v hv hm
  change (root f v - root gauss v) * (root f v + root gauss v) = f v - gauss v
  rw [← hv, ← hm]
  ring

lemma root_pair (hf : Normalized f) :
    lpNorm (root f - root gauss) 2 volume ^ 2 =
      2 - 2 * (∫ v, root f v * root gauss v) ∧
    lpNorm (root f + root gauss) 2 volume ^ 2 =
      2 + 2 * (∫ v, root f v * root gauss v) := by
  obtain ⟨hu, nu⟩ := root_norm hf.nonneg hf.mass
  obtain ⟨hw, nw⟩ := root_gauss_norm
  have hprod : Integrable (fun v => root f v * root gauss v) :=
    memLp_one_iff_integrable.mp (hu.mul hw)
  have i : Integrable (fun v => root f v ^ 2 + root gauss v ^ 2) :=
    hu.integrable_sq.add hw.integrable_sq
  have j := hprod.const_mul 2
  have mass : (∫ v, root f v ^ 2 + root gauss v ^ 2) = 2 := by
    rw [integral_add hu.integrable_sq hw.integrable_sq,
        ← norm_two_sq_real hu, ← norm_two_sq_real hw, nu, nw]
    norm_num
  rw [norm_two_sq_real (hu.sub hw), norm_two_sq_real (hu.add hw)]
  constructor
  · simp_rw [Pi.sub_apply, show ∀ a b : ℝ, (a-b)^2 = (a^2+b^2) - 2*(a*b) by intros; ring]
    rw [integral_sub i j, mass, integral_const_mul]
  · simp_rw [Pi.add_apply, show ∀ a b : ℝ, (a+b)^2 = (a^2+b^2) + 2*(a*b) by intros; ring]
    rw [integral_add i j, mass, integral_const_mul]

private lemma local_inner {A : V → V} (h : LocallyIntegrable A volume) (w : V) :
    LocallyIntegrable (fun v => ⟪A v, w⟫) volume :=
  locallyIntegrable_iff.mpr fun _ hk => (h.integrableOn_isCompact hk).inner_const w

private lemma test_int {u φ : Density} (hu : LocallyIntegrable u volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun v => u v * φ v) :=
  hu.integrable_smul_right_of_hasCompactSupport hφ hc

private lemma test_deriv {φ : Density} (hφ : ContDiff ℝ ∞ φ) (w : V) :
    Continuous (fun v => fderiv ℝ φ v w) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma weak_sub {u z : Density} {A B : V → V} (hu : WeakGrad u A) (hz : WeakGrad z B) :
    WeakGrad (u - z) (A - B) := by
  refine ⟨hu.1.sub hz.1, hu.2.1.sub hz.2.1, fun w φ hφ hc => ?_⟩
  simp only [Pi.sub_apply, inner_sub_left, sub_mul]
  rw [integral_sub (test_int (local_inner hu.2.1 w) hφ.continuous hc)
      (test_int (local_inner hz.2.1 w) hφ.continuous hc),
    integral_sub (test_int hu.1 (test_deriv hφ w) (hc.fderiv_apply ℝ w))
      (test_int hz.1 (test_deriv hφ w) (hc.fderiv_apply ℝ w)),
    hu.2.2 w φ hφ hc, hz.2.2 w φ hφ hc]
  ring

lemma weak_of_classical {u : Density} {A : V → V}
    (hu : Differentiable ℝ u) (hA : Continuous A)
    (hd : ∀ v w : V, fderiv ℝ u v w = ⟪A v, w⟫) : WeakGrad u A := by
  have h := hu.continuous.locallyIntegrable (μ := volume)
  refine ⟨h, hA.locallyIntegrable, fun w φ hφ hc => ?_⟩
  have i : Integrable (fun v => fderiv ℝ u v w * φ v) := by
    simp_rw [hd]
    exact test_int (local_inner hA.locallyIntegrable w) hφ.continuous hc
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i
    (test_int h (test_deriv hφ w) (hc.fderiv_apply ℝ w)) (test_int h hφ.continuous hc)
    (fun x _ => hu x) (fun x _ => hφ.differentiable (by simp) x), neg_neg]
  simp_rw [hd]

lemma root_gauss_eq : root gauss = fun v : V =>
    Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)/2)) * Real.exp ((-1/4 : ℝ) * ‖v‖ ^ 2) := by
  funext v
  unfold root gauss
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
  ring_nf

lemma smooth_root_gauss : ContDiff ℝ ∞ (root gauss) := by
  rw [root_gauss_eq]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

lemma deriv_root_gauss (v w : V) : fderiv ℝ (root gauss) v w = ⟪maxwellGrad v, w⟫ := by
  have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul
    (-1/4 : ℝ)).exp.const_mul (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)/2))))
  unfold maxwellGrad drift
  rw [root_gauss_eq, h.fderiv]
  simp [real_inner_smul_left]
  ring

lemma weak_maxwell : WeakGrad (root gauss) maxwellGrad := by
  apply weak_of_classical (smooth_root_gauss.differentiable (by simp)) _ deriv_root_gauss
  exact continuous_const.smul (smooth_root_gauss.continuous.smul continuous_id)

lemma maxwell_drift_mem : MemLp (drift (root gauss)) 2 volume := by
  let c := (2 * Real.pi) ^ (-(3 : ℝ)/2)
  have hi : Integrable (fun v : V => Real.exp (-(1/4 : ℝ) * ‖v‖ ^ 2)) :=
    .of_integral_ne_zero (by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
      positivity)
  have hmeas : Continuous (drift (root gauss)) :=
    smooth_root_gauss.continuous.smul continuous_id
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  refine (hi.const_mul (4 * c)).mono' (by fun_prop) (.of_forall fun v => ?_)
  have hpos : 0 ≤ c := by unfold c; positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), drift, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, show root gauss v ^ 2 = gauss v from Real.sq_sqrt (gauss_pos v).le]
  change c * Real.exp (-(‖v‖ ^ 2) / 2) * ‖v‖ ^ 2 ≤ _
  calc
    _ ≤ c * Real.exp (-(‖v‖ ^ 2) / 2) * (4 * Real.exp (‖v‖ ^ 2 / 4)) := by
      gcongr
      linarith [Real.add_one_le_exp (‖v‖ ^ 2 / 4)]
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      ring_nf

lemma maxwell_root_grad : RootGrad gauss maxwellGrad :=
  ⟨weak_maxwell, maxwell_drift_mem.const_smul _⟩

lemma inner_integrable {A B : V → V} (ha : MemLp A 2 volume) (hb : MemLp B 2 volume) :
    Integrable (fun v => ⟪A v, B v⟫) := by
  have i : Integrable (fun v => ‖A v‖ * ‖B v‖) :=
    memLp_one_iff_integrable.mp (ha.norm.mul hb.norm)
  exact i.mono' (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
    (.of_forall fun v => norm_inner_le_norm _ _)

lemma drift_sub (u z : Density) : drift (u - z) = drift u - drift z := by
  ext1 v
  exact sub_smul _ _ _

lemma oscillator_sub_maxwell (u : Density) (A : V → V) :
    oscillator (u - root gauss) (A - maxwellGrad) = oscillator u A := by
  unfold oscillator maxwellGrad
  rw [drift_sub]
  module

end Fisher.Sobolev
