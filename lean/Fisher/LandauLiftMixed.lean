-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftFlux
public import Fisher.LandauLiftLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

variable {f A : Density} {γ C δ : ℝ}

theorem perturb_smooth (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) (δ : ℝ) :
    ContDiff ℝ ∞ (perturb A δ f) :=
  hf.add (contDiff_const.mul hA)

theorem perturb_grad (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) (δ : ℝ) (v : V) :
    gradient (perturb A δ f) v = gradient f v + δ • gradient A v := by
  have hd : fderiv ℝ (perturb A δ f) v = fderiv ℝ f v + δ • fderiv ℝ A v :=
    ((hf.differentiable (by simp) v).hasFDerivAt.add
      ((hA.differentiable (by simp) v).hasFDerivAt.const_smul δ)).fderiv
  unfold gradient
  rw [hd, map_add, map_smul]

theorem JetBound.perturb_le (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (bf : JetBound f C) (bA : JetBound A C) (hδ : δ ∈ Icc (0:ℝ) 1) :
    JetBound (perturb A δ f) (2 * C) := by
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : E} {v : V}
      (hu : ‖u‖ ≤ C * decay 10 v) (hw : ‖w‖ ≤ C * decay 10 v) :
      ‖u + δ • w‖ ≤ 2 * C * decay 10 v := by
    rw [mul_assoc, two_mul]
    refine (norm_add_le _ _).trans (add_le_add hu ?_)
    rw [norm_smul, Real.norm_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans hw
  refine ⟨fun v => bound (bf.value v) (bA.value v), fun v => ?_, fun v => ?_⟩
  · have hd : fderiv ℝ (perturb A δ f) v = fderiv ℝ f v + δ • fderiv ℝ A v :=
      ((hf.differentiable (by simp) v).hasFDerivAt.add
        ((hA.differentiable (by simp) v).hasFDerivAt.const_smul δ)).fderiv
    rw [hd]
    exact bound (bf.slope v) (bA.slope v)
  · have hd : fderiv ℝ (gradient (perturb A δ f)) v =
        fderiv ℝ (gradient f) v + δ • fderiv ℝ (gradient A) v := by
      rw [funext (perturb_grad hf hA δ)]
      exact (((smooth_gradient hf).differentiable (by simp) v).hasFDerivAt.add
        (((smooth_gradient hA).differentiable (by simp) v).hasFDerivAt.const_smul δ)).fderiv
    rw [hd]
    exact bound (bf.curvature v) (bA.curvature v)

theorem JetBound.mono {B : ℝ} (h : JetBound f C) (hle : C ≤ B) : JetBound f B :=
  ⟨fun v => (h.value v).trans (mul_le_mul_of_nonneg_right hle (decay_pos _ _).le),
   fun v => (h.slope v).trans (mul_le_mul_of_nonneg_right hle (decay_pos _ _).le),
   fun v => (h.curvature v).trans (mul_le_mul_of_nonneg_right hle (decay_pos _ _).le)⟩

/-- Exact polarization of the relative flux. This keeps the mixed term
symmetric in the two densities. -/
theorem current_expand (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (γ δ : ℝ) (v z : V) :
    current γ (perturb A δ f) v z = current γ f v z +
      δ • (current γ (perturb A 1 f) v z - current γ f v z +
        (δ - 1) • current γ A v z) := by
  unfold current
  rw [← map_smul, ← map_sub, ← map_add, ← map_smul, ← map_add]
  congr 1
  simp only [relative, perturb_grad hf hA]
  unfold perturb
  module

theorem averaged_expand (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (bf : JetBound f C) (bA : JetBound A C) (δ : ℝ) :
    averaged γ (perturb A δ f) = fun v => averaged γ f v +
      δ • (averaged γ (perturb A 1 f) v - averaged γ f v + (δ - 1) • averaged γ A v) := by
  funext v
  have iF := current_integrable hlo hhi hf bf v
  have iA := current_integrable hlo hhi hA bA v
  have iG := current_integrable hlo hhi (perturb_smooth hf hA 1)
    (JetBound.perturb_le hf hA bf bA ⟨zero_le_one, le_rfl⟩) v
  unfold averaged
  simp only [← integral_current, current_expand hf hA γ δ]
  have hi : Integrable (fun z => current γ (perturb A 1 f) v z - current γ f v z) := iG.sub iF
  have hj : Integrable (fun z => (δ - 1) • current γ A v z) := iA.smul (δ - 1)
  have hk : Integrable (fun z => δ • (current γ (perturb A 1 f) v z - current γ f v z +
      (δ - 1) • current γ A v z)) := (hi.add hj).smul δ
  rw [integral_add iF hk, integral_smul, integral_add hi hj, integral_sub iG iF, integral_smul]

theorem collision_expand (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (bf : JetBound f C) (bA : JetBound A C) (δ : ℝ) (v : V) :
    collision γ (perturb A δ f) v = collision γ f v + δ *
      (collision γ (perturb A 1 f) v - collision γ f v + (δ - 1) * collision γ A v) := by
  have dF := averaged_hasFDerivAt hlo hhi hf bf v
  have dA := averaged_hasFDerivAt hlo hhi hA bA v
  have dG := averaged_hasFDerivAt hlo hhi (perturb_smooth hf hA 1)
    (JetBound.perturb_le hf hA bf bA ⟨zero_le_one, le_rfl⟩) v
  have he := (dF.add (((dG.sub dF).add (dA.const_smul (δ - 1))).const_smul δ)).fderiv
  unfold collision divV
  rw [averaged_expand hlo hhi hf hA bf bA δ]
  erw [he, dF.fderiv, dG.fderiv, dA.fderiv]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

theorem collision_error (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (hC : 0 ≤ C) (bf : JetBound f C) (bA : JetBound A C)
    (hδ : δ ∈ Icc (0:ℝ) 1) (v : V) :
    |collision γ (perturb A δ f) v - collision γ f v| ≤
      δ * (3 * collisionConstant γ (2 * C) * decay (7/2) v) := by
  rw [collision_expand hlo hhi hf hA bf bA, add_sub_cancel_left, abs_mul, abs_of_nonneg hδ.1]
  have hle : C ≤ 2 * C := by linarith
  have h₁ := collision_bound hlo hhi hf (bf.mono hle) v
  have h₂ := collision_bound hlo hhi hA (bA.mono hle) v
  have h₃ := collision_bound hlo hhi (perturb_smooth hf hA 1)
    (JetBound.perturb_le hf hA bf bA ⟨zero_le_one, le_rfl⟩) v
  apply mul_le_mul_of_nonneg_left _ hδ.1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hs : |δ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have he := (mul_le_of_le_one_left (abs_nonneg _) hs).trans h₂
  linarith only [he, (abs_sub _ _).trans (add_le_add h₃ h₁)]

theorem timeD_eq_collision {T : ℝ} {u : Flow} (hc : Classical .landau γ T u)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : timeD T u t = collision γ (u t) := by
  funext v
  obtain ⟨d, hd, hq⟩ := hc.pde t ht v
  change LandauAt γ (u t) v d at hq
  exact (hd.derivWithin (uniqueDiffOn_Ioc 0 T t ht)).trans hq.2.2.symm

theorem norm_gradient_derivative (hf : ContDiff ℝ ∞ f) (v : V) :
    ‖fderiv ℝ (gradient f) v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) v‖ := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v).hasFDerivAt
  have he : fderiv ℝ (gradient f) v =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) v) :=
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      v hd).fderiv
  refine (fderiv ℝ (gradient f) v).opNorm_le_bound
    (norm_nonneg (fderiv ℝ (fderiv ℝ f) v)) fun u => ?_
  rw [he]
  change ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ f) v u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _

theorem jet_on_strip {a c T : ℝ} {u : Flow} (hs : SchwartzStrips T u)
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (u t)) (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a c, JetBound (u t) B := by
  have aux (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ v,
      ‖iteratedFDeriv ℝ k (u t) v‖ ≤ B * decay 10 v := by
    obtain ⟨D, hD⟩ := (hs k).1 a c ha hac hc 10
    refine ⟨2^10 * |D|, by positivity, fun t ht v => ?_⟩
    have h : 1 + ‖v‖ ≤ 2 * bracket v := by
      unfold bracket
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity),
        Real.sqrt_nonneg (1 + ‖v‖ ^ 2), sq_nonneg (‖v‖ - 1), norm_nonneg v]
    unfold decay
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 10)
      (norm_nonneg _)).trans ?_
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left
      ((hD t ht v).trans (le_abs_self D)) (show (0:ℝ) ≤ 2^10 by positivity)]
  obtain ⟨B₀,h₀,hv⟩ := aux 0
  obtain ⟨B₁,h₁,hd⟩ := aux 1
  obtain ⟨B₂,h₂,he⟩ := aux 2
  refine ⟨B₀+B₁+B₂, by positivity, fun t ht => ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero] using
      (hv t ht v).trans (mul_le_mul_of_nonneg_right (show B₀ ≤ B₀+B₁+B₂ by linarith)
        (decay_pos _ _).le)
  · simpa only [norm_iteratedFDeriv_one] using
      (hd t ht v).trans (mul_le_mul_of_nonneg_right (show B₁ ≤ B₀+B₁+B₂ by linarith)
        (decay_pos _ _).le)
  · refine (norm_gradient_derivative (hf _ ht) v).trans ?_
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (he t ht v).trans (mul_le_mul_of_nonneg_right (by linarith) (decay_pos _ _).le)

end Fisher.LandauLift
