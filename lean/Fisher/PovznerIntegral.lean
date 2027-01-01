-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- The second angular moment in spherical coordinates. -/
def Isotropic (b : Kernel) : Prop :=
  ∀ v w : V, ‖v-w‖ ≠ 0 →
    (∫ ω, (1-angle v w ω ^ 2) * symm b (angle v w ω) ∂surf) = B₂ b

/-- The usual pre/post-collision change of variables, restricted to an
invariant ball of relative velocities. -/
def Reversible (k γ : ℝ) (b : Kernel) : Prop :=
  ∀ g : (V × V) → (V × V) → ℝ,
    Integrable (fun e => nearSection k γ b e * g (pre e) (after e)) eventMeasure →
    Integrable (fun e => nearSection k γ b e * g (after e) (pre e)) eventMeasure ∧
    (∫ e, nearSection k γ b e * g (after e) (pre e) ∂eventMeasure) =
      ∫ e, nearSection k γ b e * g (pre e) (after e) ∂eventMeasure

variable {k γ : ℝ} {b : Kernel} {f : Density}

lemma quadratic_swap (hrev : Reversible k γ b)
    (hi : Integrable (quadratic k γ b f pre) eventMeasure) :
    Integrable (quadratic k γ b f after) eventMeasure ∧
    (∫ e, quadratic k γ b f after e ∂eventMeasure) =
      ∫ e, quadratic k γ b f pre e ∂eventMeasure := by
  let g := fun p q : V × V => pairDensity f p *
    (s q.1 ^ k + s q.2 ^ k - (s p.1 ^ k + s p.2 ^ k)) ^ 2
  have he : (fun e => nearSection k γ b e * g (after e) (pre e)) =
      quadratic k γ b f after := by
    funext e
    simp only [g, quadratic, pre, after, changePower, sub_sq_comm]
  have h := hrev g hi
  rw [he] at h
  exact h

lemma quadratic_nonneg (hb : AngularKernel b) (hf : ∀ v, 0 < f v)
    (k γ : ℝ) (e : Event) : 0 ≤ quadratic k γ b f pre e := by
  have h₁ : 0 ≤ nearSection k γ b e := by
    unfold nearSection
    split
    · exact cross_nonneg hb _ _
    · exact le_rfl
  exact mul_nonneg h₁ (mul_nonneg (mul_pos (hf _) (hf _)).le (sq_nonneg _))

lemma nearSection_measurable (hb : AngularKernel b) (k γ : ℝ) :
    Measurable (nearSection k γ b) := by
  have h := hb.1
  unfold Kernel at b
  unfold nearSection
  apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
  · unfold crossSection angle normal symm
    fun_prop
  · exact measurable_const

lemma quadratic_measurable (hb : AngularKernel b) (hf : Measurable f) (k γ : ℝ) :
    Measurable (quadratic k γ b f pre) := by
  unfold Density at f
  unfold quadratic pre pairDensity changePower s post
  apply (nearSection_measurable hb k γ).mul
  fun_prop

lemma near_measurable (hb : AngularKernel b) (hf : Measurable f) (k γ : ℝ) :
    Measurable (nearIntegrand k γ b f) := by
  unfold Density at f
  unfold nearIntegrand pre after pairDensity changePower s post
  apply (nearSection_measurable hb k γ).mul
  fun_prop

def productWeight (k : ℝ) (f : Density) (p : V × V) :=
  (s p.1 ^ k * f p.1) * (s p.2 ^ (k-2) * f p.2)

lemma quadratic_fiber (hk : 2 ≤ k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hiso : Isotropic b) (hf : ∀ v, 0 < f v) (hm : Measurable f) (p : V × V) :
    Integrable (fun ω => quadratic k γ b f pre (p, ω)) surf ∧
    (∫ ω, quadratic k γ b f pre (p, ω) ∂surf) ≤
      nearCoeff k * B₂ b * productWeight k f p := by
  obtain ⟨v,w⟩ := p
  have hv := s_pos v
  have hw := s_pos w
  have hn := nearCoeff_pos hk
  have hh : 0 < productWeight k f (v,w) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hv _) (hf _))
      (mul_pos (Real.rpow_pos_of_pos hw _) (hf _))
  by_cases hz : ‖v-w‖ = 0
  · have he : (fun ω => quadratic k γ b f pre ((v,w), ω)) = 0 := by
      funext ω
      have h₁ : post v w ω = v := by
        rw [post, hz, zero_div, zero_smul, add_zero, sub_eq_zero.mp (norm_eq_zero.mp hz)]
        module
      have h₂ : post v w (-ω) = w := by
        rw [post, hz, zero_div, zero_smul, add_zero, sub_eq_zero.mp (norm_eq_zero.mp hz)]
        module
      simp [quadratic, changePower, h₁, h₂]
    rw [he]
    refine ⟨integrable_zero _ _ _, ?_⟩
    change (∫ _ : Sphere, (0:ℝ) ∂surf) ≤ _
    rw [integral_zero]
    positivity
  have hi : Integrable (fun ω => (1-angle v w ω ^ 2) * symm b (angle v w ω)) surf :=
    Integrable.of_integral_ne_zero (by rw [hiso v w hz]; exact hB.ne')
  have h₀ := hi.const_mul (nearCoeff k * productWeight k f (v,w))
  have h₁ : ∀ ω, quadratic k γ b f pre ((v,w), ω) ≤
      nearCoeff k * productWeight k f (v,w) * ((1-angle v w ω ^ 2) * symm b (angle v w ω)) := by
    intro ω
    have h₂ := sub_nonneg.mpr (angle_sq v w ω hz)
    have h₃ := symm_nonneg hb v w ω
    unfold quadratic nearSection
    split
    next hr =>
      have h₄ := mul_le_mul_of_nonneg_right (near_square hk hg v w ω hr hz)
        (mul_nonneg (mul_pos (hf v) (hf w)).le h₃)
      simp only [crossSection, pairDensity, pre, productWeight]
      linarith only [h₄]
    next => rw [zero_mul]; positivity
  have ht : Integrable (fun ω => quadratic k γ b f pre ((v,w), ω)) surf := by
    refine Integrable.mono' h₀ ((quadratic_measurable hb hm k γ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (quadratic_nonneg hb hf _ _ _)]
    exact h₁ ω
  refine ⟨ht, (integral_mono ht h₀ h₁).trans ?_⟩
  rw [integral_const_mul, hiso v w hz]
  exact le_of_eq (by ring)


/-- The unsymmetrized quadratic term integrates to a product of two
weighted moments. -/
theorem quadratic_bound (hk : 2 ≤ k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hiso : Isotropic b) (hf : ∀ v, 0 < f v) (hm : Measurable f)
    (hn : Normalized f) (ht : FiniteMoment k f) :
    Integrable (quadratic k γ b f pre) eventMeasure ∧
    (∫ e, quadratic k γ b f pre e ∂eventMeasure) ≤
      nearCoeff k * B₂ b * (weightMoment (2*k) f * weightMoment (2*(k-2)) f) := by
  have hl := finite_lower hn (show k-2 ≤ k by linarith) ht
  unfold FiniteMoment at hl ht
  have hi : Integrable (productWeight k f) := ht.mul_prod hl
  have hi' := hi.const_mul (nearCoeff k * B₂ b)
  have he := quadratic_fiber hk hg hb hB hiso hf hm
  have hmeas := (quadratic_measurable hb hm k γ).aestronglyMeasurable (μ := eventMeasure)
  have hc : Integrable (fun p : V × V => ∫ ω, quadratic k γ b f pre (p,ω) ∂surf) := by
    refine Integrable.mono' hi' hmeas.integral_prod_right' ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => quadratic_nonneg hb hf k γ (p,ω)))]
    exact (he p).2
  have h₀ : Integrable (quadratic k γ b f pre) eventMeasure := by
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ (fun p => (he p).1), ?_⟩
    simp only [Real.norm_of_nonneg (quadratic_nonneg hb hf k γ _)]
    exact hc
  refine ⟨h₀, ?_⟩
  rw [eventMeasure, integral_prod _ h₀]
  refine (integral_mono hc hi' (fun p => (he p).2)).trans ?_
  rw [integral_const_mul, Measure.volume_eq_prod]
  unfold productWeight
  rw [integral_prod_mul (fun v => s v ^ k * f v) (fun w => s w ^ (k-2) * f w),
    integral_s_pow, integral_s_pow]


lemma one_le_moment (hn : Normalized f) (hk : 0 ≤ k) (ht : FiniteMoment k f) :
    1 ≤ weightMoment (2*k) f := by
  have h := moment_mono hn hk ht
  rwa [← integral_s_pow, show (∫ v, s v ^ (0:ℝ) * f v) = 1 by simpa using hn.mass] at h

/-- The contribution of small relative velocities is controlled by entropy
production times the moment, plus a moment of strictly lower order. -/
theorem near_moment (hk : 2 ≤ k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hiso : Isotropic b) (hrev : Reversible k γ b)
    (hf : ∀ v, 0 < f v) (hm : Measurable f) (hn : Normalized f) (ht : FiniteMoment k f)
    (hD : Integrable (entropyIntegrand γ b f) eventMeasure) :
    Integrable (nearIntegrand k γ b f) eventMeasure ∧
    nearRate k γ b f ≤ dissipation γ b f * weightMoment (2*k) f +
      B₂ b * (nearCoeff k / 2 * weightMoment (2*(k-2)) f) := by
  obtain ⟨hi,he⟩ := quadratic_bound hk hg hb hB hiso hf hm hn ht
  obtain ⟨hj,hj'⟩ := quadratic_swap hrev hi
  have hnear : Integrable (nearIntegrand k γ b f) eventMeasure := by
    refine Integrable.mono' ((hD.add hi).add hj)
      (near_measurable hb hm k γ).aestronglyMeasurable ?_
    filter_upwards with e
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith only [entropy_pointwise hb hf k γ 1 e, entropy_pointwise hb hf k γ (-1) e]
  refine ⟨hnear, ?_⟩
  let M := weightMoment (2*k) f
  have hM : 0 < M := zero_lt_one.trans_le (one_le_moment hn (by linarith) ht)
  have h := integral_mono (hnear.const_mul M) (((hD.const_mul (M^2)).add hi).add hj)
    (entropy_pointwise hb hf k γ M)
  rw [integral_const_mul, integral_add' ((hD.const_mul (M^2)).add hi) hj,
    integral_add' (hD.const_mul (M^2)) hi, integral_const_mul, hj'] at h
  apply le_of_mul_le_mul_left _ hM
  unfold nearRate dissipation
  dsimp [M] at *
  linarith only [he,h]

end Fisher.Povzner
