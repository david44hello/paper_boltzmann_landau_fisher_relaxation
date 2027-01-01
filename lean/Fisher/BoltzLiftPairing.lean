-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftCollision

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open Holder

def pairedTest (g : Density) (x : V × ℝ) (ξ : Sphere) : ℝ :=
  let z := velocityPair x.1 x.2 ξ
  (-firstVariation g z.1 - firstVariation g z.2) / 2

def weakValue (g : Density) (x : V × ℝ) (p : Pair) : ℝ :=
  x.2 ^ 2 * pairedTest g x p.1 * (fiber g x p.2 - fiber g x p.1)

def weakPolar (b : Kernel) (γ : ℝ) (g : Density) (x : V × ℝ) : ℝ :=
  x.2 ^ γ * ∫ p, pairCost (weakValue g x) b p ∂pairMeasure

theorem Slice.variation_continuous {g : Density} {δ C : ℝ} (h : Slice g δ C) :
    Continuous (firstVariation g) := by
  have h₁ := (smooth_fderiv h.smooth).continuous
  have h₂ := (smooth_fderiv h.smooth).continuous_fderiv (by simp)
  have hL : Continuous (euclideanLap g) := by
    unfold euclideanLap
    fun_prop
  exact ((continuous_const.mul hL).div h.smooth.continuous (fun v => (h.pos v).ne')).add
    ((h₁.norm.pow 2).div (h.smooth.continuous.pow 2) (fun v => pow_ne_zero _ (h.pos v).ne'))

theorem Slice.weak_continuous {g : Density} {δ C : ℝ} (h : Slice g δ C) :
    Continuous (Function.uncurry (weakValue g)) := by
  have hP : Continuous (fun z : (V × ℝ) × Pair => velocityPair z.1.1 z.1.2 z.2.1) := by
    unfold velocityPair; fun_prop
  have hS : Continuous (fun z : (V × ℝ) × Pair => velocityPair z.1.1 z.1.2 z.2.2) := by
    unfold velocityPair; fun_prop
  have ht := ((h.variation_continuous.comp hP.fst).neg.sub
    (h.variation_continuous.comp hP.snd)).div_const 2
  have hv := h.smooth.continuous
  exact ((continuous_fst.snd.pow 2).mul ht).mul
    (((hv.comp hS.fst).mul (hv.comp hS.snd)).sub ((hv.comp hP.fst).mul (hv.comp hP.snd)))

theorem Slice.paired_bound {g : Density} {δ C : ℝ} (h : Slice g δ C)
    (x : V × ℝ) (ξ : Sphere) : |pairedTest g x ξ| ≤ 2922 * C / δ := by
  let z := velocityPair x.1 x.2 ξ
  have h₁ := h.variation_bound z.1
  have h₂ := h.variation_bound z.2
  rw [Real.norm_eq_abs] at h₁ h₂
  change |(-firstVariation g z.1 - firstVariation g z.2) / 2| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [abs_neg] at h₂
  linarith [(abs_sub (-firstVariation g z.1) (firstVariation g z.2)).trans (add_le_add h₁ h₂)]

theorem Slice.weak_integrable {g : Density} {δ C γ : ℝ} {b : Kernel} (h : Slice g δ C)
    (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) :
    Integrable (weakPolar (boundedSymm b k) γ g) polarVolume := by
  have hcos : Measurable cosine := by unfold cosine; fun_prop
  have hm : Measurable (fun z : (V × ℝ) × Pair =>
      pairCost (weakValue g z.1) (boundedSymm b k) z.2) :=
    h.weak_continuous.measurable.mul (((measurable_cutoff hb k).comp hcos).comp measurable_snd)
  let : SFinite pairMeasure := by unfold pairMeasure; infer_instance
  have hm' : Measurable (weakPolar (boundedSymm b k) γ g) :=
    (measurable_snd.pow_const γ).mul
      (hm.stronglyMeasurable.integral_prod_right' (ν := pairMeasure)).measurable
  have hi := polar_envelope (p := γ + 4) (by linarith) (by linarith)
  refine (hi.const_mul (2922 * C / δ * (6 * (4 ^ 6 * C ^ 2)) * k)).mono'
    hm'.aestronglyMeasurable ?_
  filter_upwards [positive_radius] with x hx
  have hl (p : Pair) : ‖pairCost (weakValue g x) (boundedSymm b k) p‖ ≤
      x.2 ^ 2 * (2922 * C / δ) * (6 * chordBound C x) * k := by
    rw [pairCost, weakValue, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (cutoff_nonneg hb k p)]
    have ht := h.paired_bound x p.1
    have ht' := (abs_nonneg _).trans ht
    have hn := chord_nonneg C x
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (jump_bound h.decay h.smooth x hx _ _) (abs_nonneg _) (by positivity))
      (min_le_right _ _) (cutoff_nonneg hb k p) (by positivity)
  let : IsProbabilityMeasure pairMeasure := by unfold pairMeasure; infer_instance
  have hn := Real.rpow_nonneg hx.le γ
  rw [weakPolar, norm_mul, Real.norm_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall hl)) hn).trans ?_
  rw [show γ + 4 = γ + ((4 : ℕ) : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_natCast]
  simp only [probReal_univ, mul_one, chordBound]
  exact le_of_eq (by ring)

def velocityTest (b : Kernel) (γ : ℝ) (g : Density) (z : V × V) : ℝ :=
  -firstVariation g z.1 * ∫ σ, boltzIntegrand γ b g z.1 (z.2, σ) ∂surf

theorem Slice.velocity_integrable {g : Density} {δ C γ : ℝ} {b : Kernel} (h : Slice g δ C)
    (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) :
    Integrable (velocityTest (boundedSymm b k) γ g) := by
  let F := fun z : V × V => ∫ σ, boltzIntegrand γ (boundedSymm b k) g z.1 (z.2, σ) ∂surf
  have h₁ := h.smooth.continuous
  have hJ : Continuous (fun z : (V × V) × Sphere => jump g z.1.1 z.1.2 z.2) :=
    ((h₁.comp (f := fun z : (V × V) × Sphere => post z.1.1 z.1.2 z.2)
      (by unfold post; fun_prop)).mul
      (h₁.comp (f := fun z : (V × V) × Sphere => post z.1.1 z.1.2 (-z.2))
      (by unfold post; fun_prop))).sub ((h₁.comp continuous_fst.fst).mul (h₁.comp continuous_fst.snd))
  have hA : Measurable (fun z : (V × V) × Sphere => angle z.1.1 z.1.2 z.2) := by
    unfold angle normal; fun_prop
  have hm : Measurable (fun z : (V × V) × Sphere =>
      boltzIntegrand γ (boundedSymm b k) g z.1.1 (z.1.2, z.2)) :=
    (hJ.measurable.mul ((measurable_fst.fst.sub measurable_fst.snd).norm.pow_const _)).mul
      ((measurable_cutoff hb k).comp hA)
  have hmF : Measurable F := (hm.stronglyMeasurable.integral_prod_right' (ν := surf)).measurable
  let K := 6 * k * (4 ^ 7 * C ^ 2)
  have hi : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff hmF.aestronglyMeasurable).mpr
    have hf (v) : Integrable (fun w => F (v, w)) :=
      (cutoff_finite hb hγ hγ' h.smooth h.decay k v).integral_prod_left
    refine ⟨.of_forall hf, ?_⟩
    have hm' : Measurable (fun v => ∫ w, ‖F (v,w)‖) :=
      (hmF.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    refine ((tail_integrable.const_mul K).mul_const (∫ z, relativeWeight z)).mono'
      hm'.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← integral_sub_left_eq_self relativeWeight volume v, ← integral_const_mul]
    refine integral_mono_ae (hf v).norm ((relativeWeight_integrable.comp_sub_left v).const_mul _) ?_
    filter_upwards [volume.ae_ne v] with w hw
    simpa [F, K] using norm_integral_le_of_norm_le_const
      (ae_of_all surf (cutoff_absolute hb hγ hγ' h.smooth h.decay k v w hw.symm))
  exact hi.bdd_mul ((firstVariation_measurable h₁).neg.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun z => h.variation_bound z.1)

theorem boltz_swap (b : Kernel) (γ : ℝ) (k : ℕ) (g : Density) (v w : V) (σ : Sphere) :
    boltzIntegrand γ (boundedSymm b k) g w (v, σ) =
      boltzIntegrand γ (boundedSymm b k) g v (w, σ) := by
  have ha : angle w v σ = -angle v w σ := by
    unfold angle normal
    rw [norm_sub_rev w, ← neg_sub v w, smul_neg, inner_neg_left]
  simp only [boltzIntegrand, jump, post, ha, boundedSymm, symm, neg_neg,
    norm_sub_rev w v, add_comm w v, mul_comm (g w) (g v), add_comm (b (-angle v w σ))]

theorem boltz_at_pair (b : Kernel) (γ : ℝ) (g : Density) (m : V) {r : ℝ}
    (hr : 0 < r) (ξ σ : Sphere) :
    let z := velocityPair m r ξ
    boltzIntegrand γ b g z.1 (z.2, σ) =
      r ^ γ * angularJump b (fiber g (m,r)) ξ σ := by
  let z := velocityPair m r ξ
  have hz : z.1 - z.2 = r • (ξ : V) := by dsimp [z, velocityPair]; module
  have hn : ‖z.1 - z.2‖ = r := by rw [hz, norm_smul, Real.norm_of_nonneg hr.le, sphere_unit, mul_one]
  have hne : z.1 ≠ z.2 := sub_ne_zero.mp (norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖z.1 - z.2‖))
  have he : incoming z.1 z.2 hne = ξ := by
    apply Subtype.ext
    change ‖z.1 - z.2‖⁻¹ • (z.1 - z.2) = (ξ : V)
    rw [hn, hz, inv_smul_smul₀ hr.ne']
  change boltzIntegrand γ b g z.1 (z.2, σ) = _
  rw [collision_jump _ _ _ _ _ hne, hn, he, show centerRadius (z.1, z.2) = (m,r) from
    centerRadius_velocityPair _ hr.le ξ]

theorem Slice.weak_at_pair {g : Density} {δ C : ℝ} (h : Slice g δ C) {b : Kernel}
    (hb : AngularKernel b) (γ : ℝ) (k : ℕ) (m : V) {r : ℝ} (hr : 0 < r) :
    let G := velocityTest (boundedSymm b k) γ g
    r ^ 2 * (∫ ξ, G (velocityPair m r ξ) + G (velocityPair m r ξ).swap ∂surf) =
      2 * weakPolar (boundedSymm b k) γ g (m,r) := by
  have hi : Integrable (pairCost (weakValue g (m,r)) (boundedSymm b k)) (surf.prod surf) :=
    integrable_cutoff hb k (h.weak_continuous.comp (continuous_const.prodMk continuous_id))
  dsimp only [weakPolar, pairMeasure]
  rw [integral_prod _ hi, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  let z := velocityPair m r ξ
  unfold velocityTest
  change r ^ 2 * (-firstVariation g z.1 *
      (∫ σ, boltzIntegrand γ (boundedSymm b k) g z.1 (z.2, σ) ∂surf) +
      -firstVariation g z.2 * (∫ σ, boltzIntegrand γ (boundedSymm b k) g z.2 (z.1, σ) ∂surf)) = _
  simp_rw [boltz_swap b γ k g z.1 z.2]
  dsimp only [z]
  simp_rw [boltz_at_pair _ _ _ _ hr]
  rw [integral_const_mul]
  let B := boundedSymm b k
  have he : (∫ σ, pairCost (weakValue g (m,r)) B (ξ,σ) ∂surf) =
      r ^ 2 * pairedTest g (m,r) ξ *
        ∫ σ, angularJump B (fiber g (m,r)) ξ σ ∂surf := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    dsimp only [pairCost, weakValue, angularJump]
    ring
  dsimp [B] at he
  rw [he]
  dsimp only [pairedTest]
  ring

theorem Slice.pairing_polar {g : Density} {δ C γ : ℝ} {b : Kernel} (h : Slice g δ C)
    (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) :
    pairing g (cutoffQ b γ k g) =
      4 * Real.pi * ∫ x, weakPolar (boundedSymm b k) γ g x ∂polarVolume := by
  let G := velocityTest (boundedSymm b k) γ g
  have hi : Integrable G (volume.prod volume) := h.velocity_integrable hb hγ hγ' k
  have hs : Integrable (fun z : V × V => G z.swap) (volume.prod volume) := hi.swap
  have he : (∫ z, G z) = pairing g (cutoffQ b γ k g) := by
    rw [Measure.volume_eq_prod, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with v
    unfold cutoffQ
    rw [integral_prod _ (cutoff_finite hb hγ hγ' h.smooth h.decay k v), ← integral_const_mul]
    rfl
  have hi' : Integrable (fun z => G z + G z.swap) := hi.add hs
  have hsum : (∫ z, G z + G z.swap) = 2 * pairing g (cutoffQ b γ k g) := by
    rw [Measure.volume_eq_prod, integral_add hi hs, integral_prod_swap G, ← Measure.volume_eq_prod, he, two_mul]
  rw [integral_polar_pair hi'] at hsum
  have hI := h.weak_integrable hb hγ hγ' k
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← hsum, integral_prod _ hI, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with m
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [mul_assoc, h.weak_at_pair hb γ k m hr]
  ring

end Fisher.BoltzLift
