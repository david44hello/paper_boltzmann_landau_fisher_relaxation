-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevApprox
public import Fisher.SobolevGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

lemma oscillator_product {ψ : Density} (h : ContDiff ℝ ∞ ψ) (v : V) :
    oscillator (ψ * root gauss) (gradient (ψ * root gauss)) v =
      (2 * root gauss v) • gradient ψ v := by
  apply ext_inner_right ℝ
  intro w
  change ⟪(2 : ℝ) • gradient (ψ * root gauss) v + (ψ v * root gauss v) • v, w⟫ = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left, fderiv_mul (h.differentiable (by simp) v)
      (smooth_root_gauss.differentiable (by simp) v)]
  change 2 * (ψ v * fderiv ℝ (root gauss) v w + root gauss v * fderiv ℝ ψ v w) +
    ψ v * root gauss v * ⟪v, w⟫ = _
  rw [deriv_root_gauss]
  change 2 * (ψ v * ⟪(-(1/2) : ℝ) • (root gauss v • v), w⟫ + _) + _ = _
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

lemma test_gap {φ : Density} (h : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hu : MemLp φ 2 volume)
    (ha : MemLp (gradient φ) 2 volume) (hd : MemLp (drift φ) 2 volume) :
    4 * (lpNorm φ 2 volume ^ 2 - (∫ v, φ v * root gauss v) ^ 2) ≤
      lpNorm (oscillator φ (gradient φ)) 2 volume ^ 2 := by
  have hm : MemLp (oscillator φ (gradient φ)) 2 volume := (ha.const_smul _).add hd
  rw [norm_two_sq_real hu, norm_two_sq hm]
  let ψ := φ / root gauss
  have hp (v : V) : root gauss v ≠ 0 := (Real.sqrt_pos.mpr (gauss_pos v)).ne'
  have hh : ContDiff ℝ ∞ ψ := h.div smooth_root_gauss hp
  have hk : HasCompactSupport ψ := by
    rw [show ψ = φ * (root gauss)⁻¹ from div_eq_mul_inv _ _]
    exact hc.mul_right
  have eq : φ = ψ * root gauss := funext fun v => (div_mul_cancel₀ (φ v) (hp v)).symm
  have hsq (v : V) : root gauss v ^ 2 = gauss v := Real.sq_sqrt (gauss_pos v).le
  have hprod (v : V) : φ v * root gauss v = ψ v * gauss v := by
    rw [eq, Pi.mul_apply, mul_assoc, ← sq, hsq]
  have huv (v : V) : φ v ^ 2 = ψ v ^ 2 * gauss v := by
    rw [eq, Pi.mul_apply, mul_pow, hsq]
  have hob (v : V) : ‖oscillator φ (gradient φ) v‖ ^ 2 =
      4 * (‖gradient ψ v‖ ^ 2 * gauss v) := by
    rw [eq, oscillator_product hh, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
    ring
  simp_rw [huv, hprod, hob]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Gaussian.poincare ψ hh hk) (by norm_num)

/-- Gaussian Poincaré in ground-state form on Lebesgue space.
For a field u, this is the variance estimate for u / √M under M dv. -/
theorem gaussian_gap :
  ∀ (u : Density) (A : V → V), WeakGrad u A → MemLp u 2 volume →
    MemLp A 2 volume → MemLp (drift u) 2 volume →
    4 * (lpNorm u 2 volume ^ 2 - (∫ v, u v * root gauss v) ^ 2) ≤
      lpNorm (oscillator u A) 2 volume ^ 2 := by
  intro u A hw hu ha hd
  obtain ⟨φ, h, hc, hf, hg, hm⟩ := smooth_approximation u A hw hu ha
  have hv := hm hd
  have hs : Converges₂ (fun n => oscillator (φ n) (gradient (φ n))) (oscillator u A) := by
    refine ⟨fun n => ((hg.each n).const_smul _).add (hv.each n),
      (ha.const_smul _).add hd, ?_⟩
    exact (hg.limit.const_smul (2 : ℝ)).add hv.limit
  have l := ((hf.norm.pow 2).sub ((hf.mul root_gauss_norm.1).pow 2)).const_mul 4
  exact le_of_tendsto_of_tendsto l (hs.norm.pow 2) (.of_forall fun n =>
    test_gap (h n) (hc n) (hf.each n) (hg.each n) (hv.each n))

variable {f : Density} {G : V → V}

/-- The Gaussian spectral gap controls the Hellinger distance and the
total variation estimate, with no separate entropy hypothesis. -/
theorem hellinger_and_l1 (hf : Normalized f) (hg : RootGrad f G) :
    lpNorm (root f - root gauss) 2 volume ^ 2 ≤ relativeInfo f G / 2 ∧
    lpNorm (f - gauss) 1 volume ≤ Real.sqrt (relativeInfo f G) := by
  obtain ⟨hu, nu⟩ := root_norm hf.nonneg hf.mass
  have hw := root_gauss_norm.1
  have h := gaussian_gap (root f) G hg.1 hu hg.2 (drift_norm hf.nonneg hf.mass hf.energy).1
  rw [nu, (oscillator_norm hf hg).2] at h
  obtain ⟨hd, hs⟩ := root_pair hf
  have hn : 0 ≤ (∫ v, root f v * root gauss v) :=
    integral_nonneg fun v => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · rw [hd]
    have ht : (∫ v, root f v * root gauss v) ≤ 1 := by
      linarith [sq_nonneg (lpNorm (root f - root gauss) 2 volume)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr ht)]
  · rw [← norm_ae_eq (root_factor hf.nonneg) 1]
    refine (holder_smul (hu.sub hw) (hu.add hw)).trans (Real.le_sqrt_of_sq_le ?_)
    rw [mul_pow, hd, hs]
    linarith

lemma maxwell_drift_norm :
    lpNorm (drift (root gauss)) 2 volume = Real.sqrt 3 := by
  have h := radial_ibp _ _ weak_maxwell root_gauss_norm.1 maxwell_root_grad.2 maxwell_drift_mem
  simp only [maxwellGrad, Pi.smul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    integral_const_mul, root_gauss_norm.2, ← norm_two_sq maxwell_drift_mem] at h
  rw [← Real.sqrt_sq (lpNorm_nonneg (f := drift (root gauss)) (p := 2) (μ := volume))]
  congr 1
  linarith

lemma oscillator_identity {u : Density} {A : V → V}
    (hw : WeakGrad u A) (hu : MemLp u 2 volume) (ha : MemLp A 2 volume)
    (hd : MemLp (drift u) 2 volume) :
    lpNorm (oscillator u A) 2 volume ^ 2 =
      4 * lpNorm A 2 volume ^ 2 + lpNorm (drift u) 2 volume ^ 2 -
        6 * lpNorm u 2 volume ^ 2 := by
  have i := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have j := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have k := inner_integrable ha hd
  have p (v : V) : ‖oscillator u A v‖ ^ 2 =
      (4 * ‖A v‖ ^ 2 + ‖drift u v‖ ^ 2) + 4 * ⟪A v, drift u v⟫ := by
    simp only [oscillator, Pi.add_apply, Pi.smul_apply, norm_add_sq_real, norm_smul,
      real_inner_smul_left, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have t : Integrable (fun v => 4 * ‖A v‖ ^ 2 + ‖drift u v‖ ^ 2) :=
    (i.const_mul 4).add j
  have hm : MemLp (oscillator u A) 2 volume := (ha.const_smul _).add hd
  rw [norm_two_sq hm]
  simp_rw [p]
  rw [integral_add t (k.const_mul 4), integral_add (i.const_mul 4) j,
    integral_const_mul, integral_const_mul, ← norm_two_sq ha, ← norm_two_sq hd]
  linarith [radial_ibp _ _ hw hu ha hd]

/-- Identity on the square-root difference, including the velocity weight. -/
theorem relative_identity (hf : Normalized f) (hg : RootGrad f G) :
    relativeInfo f G = 4 * lpNorm (G - maxwellGrad) 2 volume ^ 2 +
      lpNorm (drift (root f - root gauss)) 2 volume ^ 2 -
      6 * lpNorm (root f - root gauss) 2 volume ^ 2 := by
  rw [← (oscillator_norm hf hg).2, ← oscillator_sub_maxwell]
  apply oscillator_identity (weak_sub hg.1 weak_maxwell)
    ((root_norm hf.nonneg hf.mass).1.sub root_gauss_norm.1) (hg.2.sub maxwell_root_grad.2)
  rw [drift_sub]
  exact (drift_norm hf.nonneg hf.mass hf.energy).1.sub maxwell_drift_mem

/-- The gradient estimate retains the information at the given time. -/
theorem h1_bound
    (hf : Normalized f) (hg : RootGrad f G) {Φ : ℝ} (hΦ : relativeInfo f G ≤ Φ) :
    lpNorm (G - maxwellGrad) 2 volume ^ 2 ≤ relativeInfo f G ∧
    lpNorm (root f - root gauss) 2 volume ^ 2 + lpNorm (G - maxwellGrad) 2 volume ^ 2
      ≤ 3 / 2 * Φ := by
  have he := relative_identity hf hg
  have hr := (hellinger_and_l1 hf hg).1
  have hn := sq_nonneg (lpNorm (drift (root f - root gauss)) 2 volume)
  constructor <;> linarith

lemma weak_congr {u z : Density} {A : V → V} (hu : WeakGrad u A)
    (h : u =ᵐ[volume] z) : WeakGrad z A := by
  refine ⟨hu.1.congr h, hu.2.1, fun w φ hφ hc => ?_⟩
  rw [hu.2.2 w φ hφ hc]
  exact congrArg Neg.neg (integral_congr_ae (h.mono fun _ hx => congrArg (· * _) hx))

lemma square_gradient (hf : ∀ᵐ v, 0 ≤ f v) (hm : ∫ v, f v = 1)
    (hg : RootGrad f G) :
    WeakGrad f (densityGrad f G) ∧ Integrable (densityGrad f G) := by
  have hu := (root_norm hf hm).1
  exact ⟨weak_congr (square_rule (root f) G hg.1 hu hg.2) (root_sq hf),
    memLp_one_iff_integrable.mp (hu.smul (hg.2.const_smul _))⟩

def gradDiff (f : Density) (G : V → V) : V → V :=
  densityGrad f G - densityGrad gauss maxwellGrad

lemma weak_grad_diff (hf : Normalized f) (hg : RootGrad f G) :
    WeakGrad (f - gauss) (gradDiff f G) ∧ Integrable (f - gauss) ∧
    Integrable (gradDiff f G) := by
  obtain ⟨wf, i⟩ := square_gradient hf.nonneg hf.mass hg
  obtain ⟨wm, j⟩ := square_gradient gauss_nonneg gauss_mass maxwell_root_grad
  have fi : Integrable f := .of_integral_ne_zero (by rw [hf.mass]; norm_num)
  have mi : Integrable gauss := .of_integral_ne_zero (by rw [gauss_mass]; norm_num)
  exact ⟨weak_sub wf wm, fi.sub mi, i.sub j⟩

lemma grad_diff_eq (f : Density) (G : V → V) :
    gradDiff f G = root f • oscillator (root f) G -
      (root f - root gauss) • (drift (root f) + drift (root gauss)) := by
  ext1 v
  change root f v • ((2 : ℝ) • G v) -
      root gauss v • ((2 : ℝ) • ((-(1/2) : ℝ) • (root gauss v • v))) =
    root f v • ((2 : ℝ) • G v + root f v • v) -
      (root f v - root gauss v) • (root f v • v + root gauss v • v)
  module

/-- L¹ control of the density gradient difference using only the second moments. -/
theorem grad_l1_bound (hf : Normalized f)
    (hg : RootGrad f G) :
    lpNorm (gradDiff f G) 1 volume ≤ (1 + Real.sqrt 6) * Real.sqrt (relativeInfo f G) := by
  have hi : 0 ≤ relativeInfo f G := integral_nonneg fun _ => sq_nonneg _
  have hu := (root_norm hf.nonneg hf.mass).1
  obtain ⟨ha, e⟩ := oscillator_norm hf hg
  obtain ⟨hd, ed⟩ := drift_norm hf.nonneg hf.mass hf.energy
  have hb := maxwell_drift_mem
  have hs := lpNorm_add_le (g := drift (root gauss)) hd (by norm_num)
  rw [ed, maxwell_drift_norm] at hs
  have he : lpNorm (oscillator (root f) G) 2 volume = Real.sqrt (relativeInfo f G) := by
    rw [← e, Real.sqrt_sq lpNorm_nonneg]
  have hr := Real.le_sqrt_of_sq_le (hellinger_and_l1 hf hg).1
  rw [grad_diff_eq]
  refine (lpNorm_sub_le (hu.smul ha) le_rfl).trans ?_
  refine (add_le_add (holder_smul hu ha)
    (holder_smul (hu.sub root_gauss_norm.1) (hd.add hb))).trans ?_
  rw [(root_norm hf.nonneg hf.mass).2, he]
  refine (add_le_add le_rfl (mul_le_mul hr hs lpNorm_nonneg (Real.sqrt_nonneg _))).trans ?_
  rw [one_mul, add_mul, one_mul]
  refine add_le_add le_rfl (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt hi, ← two_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- The W¹,¹ norm is the sum of the L¹ norms of the function and gradient. -/
theorem w11_bound
    (hf : Normalized f) (hg : RootGrad f G) {Φ : ℝ} (hΦ : relativeInfo f G ≤ Φ) :
    lpNorm (f - gauss) 1 volume + lpNorm (gradDiff f G) 1 volume ≤
      (2 + Real.sqrt 6) * Real.sqrt Φ := by
  refine (add_le_add (hellinger_and_l1 hf hg).2 (grad_l1_bound hf hg)).trans ?_
  calc
    _ = (2 + Real.sqrt 6) * Real.sqrt (relativeInfo f G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΦ) (by positivity)

lemma six_six_three : ENNReal.HolderTriple 6 6 3 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

lemma factor_l3 (hf : ∀ᵐ v, 0 ≤ f v)
    (hd : MemLp (root f - root gauss) 6 volume)
    (hu : MemLp (root f) 6 volume) (hw : MemLp (root gauss) 6 volume) :
    MemLp (f - gauss) 3 volume ∧ lpNorm (f - gauss) 3 volume ≤
      lpNorm (root f - root gauss) 6 volume *
        (lpNorm (root f) 6 volume + lpNorm (root gauss) 6 volume) := by
  let _ := six_six_three
  refine ⟨(hd.smul (hu.add hw)).ae_eq (root_factor hf), ?_⟩
  rw [← norm_ae_eq (root_factor hf) 3]
  exact (holder_smul hd (hu.add hw)).trans
    (mul_le_mul_of_nonneg_left (lpNorm_add_le hu (by norm_num)) lpNorm_nonneg)

lemma grad_sum_bound {C₁ : ℝ}
    (h : lpNorm (G - maxwellGrad) 2 volume ^ 2 ≤ C₁) :
    lpNorm G 2 volume + lpNorm maxwellGrad 2 volume ≤ 2 * (1 + Real.sqrt C₁) := by
  have hm : lpNorm maxwellGrad 2 volume = (1/2 : ℝ) * Real.sqrt 3 := by
    rw [maxwellGrad, lpNorm_const_smul, maxwell_drift_norm]
    norm_num
  have hs := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G) maxwell_root_grad.2 (by norm_num)
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [Real.le_sqrt_of_sq_le h, Real.sqrt_nonneg C₁]

/-- L³ control by the product of the two L⁶ factors. -/
theorem l3_bound
    (hf : Normalized f) (hg : RootGrad f G)
    {Φ C₁ : ℝ} (hΦ : relativeInfo f G ≤ Φ) (hC : relativeInfo f G ≤ C₁) :
    MemLp (f - gauss) 3 volume ∧
    lpNorm (f - gauss) 3 volume ≤ 2 * sobolevConstant ^ 2 * (1 + Real.sqrt C₁) * Real.sqrt Φ := by
  have hS := sobolevConstant_pos
  have hu := (root_norm hf.nonneg hf.mass).1
  have hw := root_gauss_norm.1
  obtain ⟨mu, bu⟩ := embedding (root f) G hg.1 hu hg.2
  obtain ⟨mw, bw⟩ := embedding _ _ weak_maxwell hw maxwell_root_grad.2
  obtain ⟨md, bd⟩ := embedding (root f - root gauss) (G - maxwellGrad)
    (weak_sub hg.1 weak_maxwell) (hu.sub hw) (hg.2.sub maxwell_root_grad.2)
  obtain ⟨m, b⟩ := factor_l3 hf.nonneg md mu mw
  have hd := (h1_bound hf hg hΦ).1
  have d := bd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hd.trans hΦ)) hS.le)
  have s := add_le_add bu bw
  rw [← mul_add] at s
  have t := s.trans (mul_le_mul_of_nonneg_left (grad_sum_bound (hd.trans hC)) hS.le)
  refine ⟨m, b.trans ?_⟩
  exact (mul_le_mul d t (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)).trans_eq
    (by ring)

end Fisher.Sobolev
