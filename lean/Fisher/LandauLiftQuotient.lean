-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftDecay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

abbrev Hessian := V →L[ℝ] V →L[ℝ] ℝ

/-- The ambient trace of a bilinear form. -/
def trace : Hessian →L[ℝ] ℝ := ∑ i : Fin 3,
  (ContinuousLinearMap.apply ℝ ℝ (east i)).comp
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (east i))

theorem trace_apply (L : Hessian) : trace L = ∑ i, L (east i) (east i) := by
  simp [trace]

theorem trace_norm (L : Hessian) : ‖trace L‖ ≤ 3 * ‖L‖ := by
  have he (i : Fin 3) : ‖east i‖ = 1 := by simp [east]
  have h (i : Fin 3) : ‖L (east i) (east i)‖ ≤ ‖L‖ := by
    refine ((L (east i)).le_opNorm _).trans ?_
    rw [he,mul_one]
    simpa [he] using L.le_opNorm (east i)
  rw [trace_apply]
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)


/-- Bounds relative to the density for its first three derivatives. -/
structure RelativeBounds (f : Density) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  first : ∀ v, ‖fderiv ℝ f v‖ ≤ K * f v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ K * f v
  third : ∀ v, ‖iteratedFDeriv ℝ 3 f v‖ ≤ K * f v

variable {f : Density} {K : ℝ}

private theorem factor_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : V → E} {C : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (h : RelativeBounds f K) (hG : Differentiable ℝ G)
    (h₀ : ∀ v, ‖f v • G v‖ ≤ C * f v)
    (h₁ : ∀ v, ‖fderiv ℝ (f • G) v‖ ≤ C * f v) (v : V) :
    ‖G v‖ ≤ C ∧ ‖fderiv ℝ G v‖ ≤ C + K*C := by
  have hv := hp v
  have hb : ‖G v‖ ≤ C := by
    have he := h₀ v
    rw [norm_smul, Real.norm_of_nonneg hv.le, mul_comm C] at he
    exact le_of_mul_le_mul_left he hv
  have hd := ((hf.differentiable (by simp) v).hasFDerivAt.smul (hG v).hasFDerivAt).fderiv
  have hs := h₁ v
  rw [hd] at hs
  have he := norm_sub_le (f v • fderiv ℝ G v + (fderiv ℝ f v).smulRight (G v))
    ((fderiv ℝ f v).smulRight (G v))
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hv.le,
    ContinuousLinearMap.norm_smulRight_apply] at he
  refine ⟨hb, le_of_mul_le_mul_left ?_ hv⟩
  exact he.trans ((add_le_add hs (mul_le_mul (h.first v) hb (norm_nonneg _)
    (mul_nonneg h.nonneg hv.le))).trans_eq (by ring))

theorem RelativeBounds.score (h : RelativeBounds f K) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) (v : V) :
    ‖gradient (logD f) v‖ ≤ K ∧ ‖fderiv ℝ (gradient (logD f)) v‖ ≤ K + K*K := by
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  refine factor_bound hf hp h ((smooth_gradient hl).differentiable (by simp))
    (fun w => ?_) (fun w => ?_) v
  · have he : f w • gradient (logD f) w = gradient f w := congrFun (gradient_factor hf hp).symm w
    rw [he]
    simpa only [gradient, LinearIsometryEquiv.norm_map] using h.first w
  · rw [← gradient_factor hf hp]
    exact (norm_gradient_derivative hf w).trans (h.second w)

theorem RelativeBounds.logBound (h : RelativeBounds f K) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 < f v) : LogBound f (K + K*K) :=
  ⟨add_nonneg h.nonneg (mul_nonneg h.nonneg h.nonneg),
    fun v => (h.score hf hp v).1.trans (le_add_of_nonneg_right (mul_nonneg h.nonneg h.nonneg)),
    fun v => (h.score hf hp v).2⟩

def lapRatio (f : Density) (v : V) : ℝ := trace (fderiv ℝ (fderiv ℝ f) v) / f v

theorem lapRatio_smooth (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    ContDiff ℝ ∞ (lapRatio f) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have ht : ContDiff ℝ ∞ (fun v => trace (fderiv ℝ (fderiv ℝ f) v)) := by
    simp_rw [trace_apply]
    refine ContDiff.sum fun i _ => ?_
    exact (hd.clm_apply contDiff_const).clm_apply contDiff_const
  exact ht.div hf (fun v => (hp v).ne')

private theorem derivative_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : V → E) (v u : V) :
    ‖fderiv ℝ g v u‖ ≤ ‖fderiv ℝ g v‖ * ‖u‖ := (fderiv ℝ g v).le_opNorm _

theorem RelativeBounds.lapRatio_bound (h : RelativeBounds f K)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (v : V) :
    ‖lapRatio f v‖ ≤ 3*K ∧ ‖fderiv ℝ (lapRatio f) v‖ ≤ 3*K + K*(3*K) := by
  have he (w : V) : f w • lapRatio f w = trace (fderiv ℝ (fderiv ℝ f) w) := by
    rw [smul_eq_mul, lapRatio, mul_div_cancel₀ _ (hp w).ne']
  have hk := h.nonneg
  refine factor_bound hf hp h ((lapRatio_smooth hf hp).differentiable (by simp))
    (fun w => ?_) (fun w => ?_) v
  · rw [he]
    exact (trace_norm _).trans ((mul_le_mul_of_nonneg_left (h.second w)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  · have he' : f • lapRatio f = trace ∘ fderiv ℝ (fderiv ℝ f) := funext he
    have hd := (((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) w).hasFDerivAt
    rw [he', (trace.hasFDerivAt.comp w hd).fderiv]
    have hw := hp w
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    change ‖trace (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) w u)‖ ≤ _
    refine (trace_norm _).trans ?_
    have hD := h.third w
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at hD
    have hL := derivative_bound (E := Hessian) (fderiv ℝ (fderiv ℝ f)) w u
    exact (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg u)))
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

theorem test_ratio (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) :
    test f = fun v => 2 * lapRatio f v - ⟪gradient (logD f) v,gradient (logD f) v⟫ := by
  funext v
  have he : gradient f v = f v • gradient (logD f) v := congrFun (gradient_factor hf hp) v
  have hn : ‖fderiv ℝ f v‖ = ‖gradient f v‖ := by simp only [gradient, LinearIsometryEquiv.norm_map]
  have hv := hp v
  rw [test, firstVariation, lapRatio, trace_apply, real_inner_self_eq_norm_sq,
    hn, he, norm_smul, Real.norm_of_nonneg hv.le]
  field_simp
  ring

theorem RelativeBounds.test_bound (h : RelativeBounds f K)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) : ∃ M, BoundedTest (test f) M := by
  let U := gradient (logD f)
  have hl : ContDiff ℝ ∞ (logD f) := hf.log fun v => (hp v).ne'
  have hu := smooth_gradient hl
  have ht := lapRatio_smooth hf hp
  let M₀ := 2 * (3*K) + K*K
  let M₁ := 2 * (3*K + K*(3*K)) + (K*(K + K*K) + (K + K*K)*K)
  have hk := h.nonneg
  rw [test_ratio hf hp]
  refine ⟨max M₀ M₁, ⟨(contDiff_const.mul ht).sub (hu.inner ℝ hu), fun v => ?_, fun v => ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    have hb := (h.score hf hp v).1
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (h.lapRatio_bound hf hp v).1 (by norm_num)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul hb hb (norm_nonneg _) hk)
  · refine le_trans ?_ (le_max_right _ _)
    have hL := ht.differentiable (by simp) v
    have hG := hu.differentiable (by simp) v
    have hd := (hL.hasFDerivAt.const_mul 2).sub (hG.hasFDerivAt.inner ℝ hG.hasFDerivAt)
    erw [hd.fderiv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (h.lapRatio_bound hf hp v).2 (by norm_num)
    · obtain ⟨hv,hdv⟩ := h.score hf hp v
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change ‖⟪U v,fderiv ℝ U v w⟫ + ⟪fderiv ℝ U v w,U v⟫‖ ≤ _
      have hw := (fderiv ℝ U v).le_of_opNorm_le hdv w
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul hv hw (norm_nonneg _) hk))
        ((norm_inner_le_norm _ _).trans (mul_le_mul hw hv (norm_nonneg _) (by positivity)))).trans_eq
          (by ring))

end Fisher.LandauLift
