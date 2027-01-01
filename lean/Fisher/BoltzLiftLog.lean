-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftGreen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

abbrev Chart := V × ℝ

def expPoint (z : Chart) : Chart := (z.1, Real.exp z.2)

theorem transfer_exp {F : Chart → ℝ} (hm : Measurable F)
    (hi : Integrable (fun z : Chart => Real.exp z.2 * F (expPoint z))) :
    Integrable F polarVolume ∧ (∫ x, F x ∂polarVolume) =
      ∫ z : Chart, Real.exp z.2 * F (expPoint z) := by
  rw [Measure.volume_eq_prod] at hi ⊢
  have hi' : Integrable F polarVolume := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi.prod_right_ae] with v hv
      exact (integrable_comp_exp (fun r => F (v,r))).mp hv
    · refine hi.integral_norm_prod_left.congr (.of_forall fun v => ?_)
      change (∫ s, ‖Real.exp s * F (v, Real.exp s)‖) = ∫ r in Ioi (0:ℝ), ‖F (v,r)‖
      simp_rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact integral_comp_exp (fun r => ‖F (v,r)‖)
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hi', integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun v => (integral_comp_exp (fun r => F (v,r))).symm)

def mean (k : Kernel) (F : State → ℝ) (x : Chart) :=
  ∫ p, F (state x p) * k (cosine p) ∂pairMeasure

def lifted (k : Kernel) (γ : ℝ) (F : State → ℝ) (z : Chart) :=
  Real.exp ((γ + 1) * z.2) * mean k F (expPoint z)

theorem vector_continuous (j : Mode) : Continuous (vector j) := by
  cases j <;> unfold vector <;> fun_prop

theorem directional_eq {F : State → ℝ} (hf : ContDiff ℝ ∞ F) (j : Mode) (y : State) :
    directional j F y = fderiv ℝ F y (vector j y) :=
  ((hf.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt (vector j y)).deriv

theorem directional_continuous {F : State → ℝ} (hf : ContDiff ℝ ∞ F) (j : Mode) :
    Continuous (directional j F) := by
  simp_rw [funext (directional_eq hf j)]
  exact (hf.continuous_fderiv (by simp)).clm_apply (vector_continuous j)

theorem state_continuous : Continuous (Function.uncurry state) := by
  unfold Function.uncurry state
  fun_prop

theorem kernel_integrable {k : Kernel} (hm : Measurable k) (hb : ∃ B : ℝ, ∀ p, |k (cosine p)| ≤ B) :
    Integrable (fun p => k (cosine p)) pairMeasure := by
  obtain ⟨B,hB⟩ := hb
  let : IsProbabilityMeasure pairMeasure := by unfold pairMeasure; infer_instance
  have hc : Measurable cosine := by unfold cosine; fun_prop
  exact (integrable_const B).mono' (hm.comp hc).aestronglyMeasurable
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB p)

theorem continuous_mean {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F) :
    Continuous (mean k F) := by
  have hu := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (𝕜 := ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x p => F (state x p)) (s := univ) (isCompact_univ (X := Pair))
    (hf.comp state_continuous).continuousOn (fun _ p _ hp => (hp (mem_univ p)).elim) hi.integrableOn
  simp only [continuousOn_univ, ContinuousLinearMap.mul_apply'] at hu
  unfold mean
  simpa only [mul_comm] using hu

theorem continuous_lifted {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F) (γ : ℝ) :
    Continuous (lifted k γ F) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
    ((continuous_mean hi hf).comp (by unfold expPoint; fun_prop))

theorem transfer_lift {k : Kernel} {F : State → ℝ} {φ : Chart → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : Continuous F)
    (hp : Continuous φ) (hc : HasCompactSupport φ) (γ : ℝ) :
    Integrable (fun x => φ (logPoint x) * average k γ F x) polarVolume ∧
    (∫ x, φ (logPoint x) * average k γ F x ∂polarVolume) =
      ∫ z, φ z * lifted k γ F z := by
  have hm : Measurable (fun x => φ (logPoint x) * average k γ F x) :=
    (hp.measurable.comp (show Measurable logPoint by unfold logPoint; fun_prop)).mul
      ((measurable_snd.pow_const _).mul (continuous_mean hi hf).measurable)
  have he : (fun z : Chart => Real.exp z.2 * (φ (logPoint (expPoint z)) *
      average k γ F (expPoint z))) = fun z => φ z * lifted k γ F z := by
    ext z
    rw [show logPoint (expPoint z) = z by simp [logPoint, expPoint]]
    change Real.exp z.2 * (φ z * (Real.exp z.2 ^ γ * mean k F (expPoint z))) = _
    rw [lifted, add_mul, one_mul, Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, mul_comm z.2 γ]
    ring
  have h : Integrable (fun z => φ z * lifted k γ F z) := (hp.mul (continuous_lifted hi hf γ)).integrable_of_hasCompactSupport
    (hc.mul_right (f' := lifted k γ F))
  rw [← he] at h ⊢
  exact transfer_exp hm h

theorem pair_integrable {w : Pair → ℝ} (hi : Integrable w pairMeasure)
    {u : Pair → ℝ} (hu : Continuous u) :
    Integrable (fun p => u p * w p) pairMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  exact hi.bdd_mul (c := B) hu.aestronglyMeasurable
    (.of_forall fun p => hB (mem_image_of_mem _ (mem_univ p)))

/-- Differentiation of a moving angular average. The kernel is a fixed
integrable weight and all derivatives fall on the smooth test. -/
theorem moving_average {w : Pair → ℝ} (hi : Integrable w pairMeasure)
    {F : State → ℝ} (hf : ContDiff ℝ ∞ F) {Y Z : ℝ → Pair → State}
    (hy : Continuous (Function.uncurry Y)) (hz : Continuous (Function.uncurry Z))
    (hd : ∀ t p, HasDerivAt (fun s => Y s p) (Z t p) t)
    (j : Mode) (x : Chart) (h₀ : ∀ p, Y 0 p = state x p)
    (h₁ : ∀ p, Z 0 p = vector j (state x p)) :
    HasDerivAt (fun t => ∫ p, F (Y t p) * w p ∂pairMeasure)
      (∫ p, directional j F (state x p) * w p ∂pairMeasure) 0 := by
  let D := fun t p => fderiv ℝ F (Y t p) (Z t p)
  have hc : Continuous (Function.uncurry D) :=
    ((hf.continuous_fderiv (by simp)).comp hy).clm_apply hz
  have hd₀ (p) : directional j F (state x p) = D 0 p := by
    rw [directional_eq hf]
    dsimp [D]
    rw [h₀, h₁]
  simp_rw [hd₀]
  have hint (t) : Integrable (fun p => F (Y t p) * w p) pairMeasure :=
    pair_integrable hi (hf.continuous.comp (hy.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_univ (X := Pair))).bddAbove_image hc.norm.continuousOn
  have hB : ∀ᵐ p ∂pairMeasure, ∀ t ∈ Icc (-1:ℝ) 1, ‖D t p * w p‖ ≤ K * ‖w p‖ := by
    filter_upwards with p
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ (mk_mem_prod ht (mem_univ p))))
      (norm_nonneg _)
  have hd' : ∀ᵐ p ∂pairMeasure, ∀ t ∈ Icc (-1:ℝ) 1,
      HasDerivAt (fun r => F (Y r p) * w p) (D t p * w p) t := by
    filter_upwards with p
    intro t _
    exact (((hf.differentiable (by simp) (Y t p)).hasFDerivAt.comp_hasDerivAt t (hd t p)).mul_const _)
  have hm : Integrable (fun p => D 0 p * w p) pairMeasure :=
    pair_integrable hi (hc.comp (continuous_const.prodMk continuous_id))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t p => F (Y t p) * w p) (F' := fun t p => D t p * w p)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (.of_forall fun t => (hint t).aestronglyMeasurable) (hint 0) hm.aestronglyMeasurable
    hB (hi.norm.const_mul K) hd').2

theorem log_mean_derivative {k : Kernel} {F : State → ℝ}
    (hi : Integrable (fun p => k (cosine p)) pairMeasure) (hf : ContDiff ℝ ∞ F)
    (j : Mode) (z d : Chart)
    (hv : ∀ p, ((d.1, Real.exp z.2 * d.2), (0 : V), (0 : V)) =
      vector j (state (expPoint z) p)) :
    HasDerivAt (fun t : ℝ => mean k F (expPoint (z + t • d)))
      (mean k (directional j F) (expPoint z)) 0 := by
  let Y := fun (t : ℝ) p => state (expPoint (z + t • d)) p
  let Z := fun t (_ : Pair) =>
    ((d.1, Real.exp (z.2 + t * d.2) * d.2), (0:V), (0:V))
  have hy : Continuous (Function.uncurry Y) := by
    unfold Function.uncurry Y state expPoint
    fun_prop
  have hz : Continuous (Function.uncurry Z) := by unfold Function.uncurry Z; fun_prop
  have hd (t p) : HasDerivAt (fun s => Y s p) (Z t p) t := by
    have hu : HasDerivAt (fun s : ℝ => z.1 + s • d.1) d.1 t := by
      simpa using ((hasDerivAt_id' t).smul_const d.1).const_add z.1
    have hr : HasDerivAt (fun s : ℝ => Real.exp (z.2 + s * d.2))
        (Real.exp (z.2 + t * d.2) * d.2) t := by
      simpa using (((hasDerivAt_id' t).mul_const d.2).const_add z.2).exp
    exact (hu.prodMk hr).prodMk (hasDerivAt_const t ((p.1 : V), (p.2 : V)))
  exact moving_average hi hf hy hz hd j (expPoint z) (by simp [Y]) (by simpa [Z] using hv)

end Fisher.BoltzLift
