-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftRegularization
public import Fisher.BoltzLiftPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def euclideanLap (g : Density) (v : V) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ g) v (east i) (east i)

def firstVariation (g : Density) (v : V) : ℝ :=
  -2 * euclideanLap g v / g v + ‖fderiv ℝ g v‖ ^ 2 / (g v) ^ 2

def pairing (g q : Density) : ℝ := ∫ v, -firstVariation g v * q v

abbrev collisionMeasure : Measure (V × Sphere) := volume.prod surf

def cutoffQ (b : Kernel) (γ : ℝ) (k : ℕ) (f : Density) (v : V) : ℝ :=
  ∫ p, boltzIntegrand γ (boundedSymm b k) f v p ∂collisionMeasure

theorem cutoffQ_measurable {b : Kernel} (hb : AngularKernel b) (γ : ℝ) (k : ℕ)
    {f : Density} (hf : Continuous f) : Measurable (cutoffQ b γ k f) := by
  have hpost : Continuous (fun z : V × V × Sphere => post z.1 z.2.1 z.2.2) := by
    unfold post
    fun_prop
  have hpost' : Continuous (fun z : V × V × Sphere => post z.1 z.2.1 (-z.2.2)) := by
    unfold post
    fun_prop
  have hj : Continuous (fun z : V × V × Sphere => jump f z.1 z.2.1 z.2.2) :=
    ((hf.comp hpost).mul (hf.comp hpost')).sub
      ((hf.comp continuous_fst).mul (hf.comp continuous_snd.fst))
  have ha : Measurable (fun z : V × V × Sphere => angle z.1 z.2.1 z.2.2) := by
    unfold angle normal
    fun_prop
  have hm : Measurable (fun z : V × V × Sphere =>
      boltzIntegrand γ (boundedSymm b k) f z.1 z.2) :=
    (hj.measurable.mul ((measurable_fst.sub measurable_snd.fst).norm.pow_const γ)).mul
      ((measurable_cutoff hb k).comp ha)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := collisionMeasure)).measurable

theorem firstVariation_measurable {g : Density} (hg : Continuous g) :
    Measurable (firstVariation g) := by
  have h₁ := measurable_fderiv ℝ g
  have h₂ := measurable_fderiv ℝ (fderiv ℝ g)
  have hL : Measurable (euclideanLap g) := by
    unfold euclideanLap
    fun_prop
  exact ((measurable_const.mul hL).div hg.measurable).add
    ((h₁.norm.pow_const (2 : ℕ)).div (hg.measurable.pow_const (2 : ℕ)))

theorem equation_cutoff {T γ : ℝ} {f : Flow} {b : Kernel}
    (h : Classical (.boltzmann b) γ T f) {t : ℝ} (ht : t ∈ Ioc 0 T) (v : V) :
    BoltzmannAt γ b (f t) v (timeD T f t v) := by
  obtain ⟨d, hd, hq⟩ := h.pde t ht v
  unfold timeD
  rw [hd.derivWithin (uniqueDiffOn_Ioc 0 T t ht)]
  exact hq

/-- The cutoff operator on the two fixed backgrounds. The symmetric
cross term is recovered by polarization, without separate nonsymmetric
angular integrals. -/
structure AngularControl (b : Kernel) (γ : ℝ) (g A : Density) : Prop where
  finite : ∀ k v, Integrable (boltzIntegrand γ (boundedSymm b k) g v) collisionMeasure
  bound : ∀ k v, |cutoffQ b γ k g v| ≤ A v

theorem cutoffQ_expand {b : Kernel} {γ : ℝ} {f : Density} (n k : ℕ) (v : V)
    (hf : Integrable (boltzIntegrand γ (boundedSymm b k) f v) collisionMeasure)
    (hm : Integrable (boltzIntegrand γ (boundedSymm b k) (regularize 0 f) v) collisionMeasure)
    (ha : Integrable (boltzIntegrand γ (boundedSymm b k) background v) collisionMeasure) :
    cutoffQ b γ k (regularize n f) v = cutoffQ b γ k f v + ε n *
      (cutoffQ b γ k (regularize 0 f) v - cutoffQ b γ k f v +
        (ε n - 1) * cutoffQ b γ k background v) := by
  let B := fun g => boltzIntegrand γ (boundedSymm b k) g v
  have he : B (regularize n f) = fun p => B f p +
      ε n * (B (regularize 0 f) p - B f p + (ε n - 1) * B background p) := by
    funext p
    have h0 : ε 0 = 1 := by simp [ε]
    dsimp only [B, boltzIntegrand, jump, regularize]
    rw [h0]
    ring
  have hi : Integrable (fun p => B (regularize 0 f) p - B f p) collisionMeasure := hm.sub hf
  have hi' : Integrable (fun p => B (regularize 0 f) p - B f p +
      (ε n - 1) * B background p) collisionMeasure :=
    hi.add (ha.const_mul _)
  change (∫ p, B (regularize n f) p ∂collisionMeasure) = _
  rw [he, integral_add hf (hi'.const_mul _), integral_const_mul, integral_add hi (ha.const_mul _),
    integral_sub hm hf, integral_const_mul]
  rfl

theorem cutoffQ_error {b : Kernel} {γ : ℝ} {f A : Density} (n k : ℕ)
    (hf : AngularControl b γ f A) (hm : AngularControl b γ (regularize 0 f) A)
    (ha : AngularControl b γ background A) (v : V) :
    |cutoffQ b γ k (regularize n f) v - cutoffQ b γ k f v| ≤ ε n * (3 * A v) := by
  rw [cutoffQ_expand n k v (hf.finite _ _) (hm.finite _ _) (ha.finite _ _),
    add_sub_cancel_left, abs_mul, abs_of_pos (ε_pos n)]
  apply mul_le_mul_of_nonneg_left _ (ε_pos n).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h : |ε n - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ε_pos n], by linarith [ε_le n]⟩
  have h' := (mul_le_mul_of_nonneg_right h (abs_nonneg (cutoffQ b γ k background v))).trans
    (by simpa using ha.bound k v : 1 * |cutoffQ b γ k background v| ≤ A v)
  linarith only [h', (abs_sub _ _).trans (add_le_add (hm.bound k v) (hf.bound k v))]

/-- A uniform bound on the Fisher density and the numerator of the
first variation. -/
structure ScoreBounds (g : Density) (C : ℝ) : Prop where
  fisher : ∀ v, ‖gradient (logD g) v‖ ^ 2 * g v ≤ C * background v
  variation : ∀ v, |firstVariation g v| * g v ≤ C * background v

def remainder (C : ℝ) (A : Density) (n : ℕ) (f : Density) (v : V) : ℝ :=
  (ε n * background v / regularize n f v) * (C * (3 * A v))

theorem ratio_bound {f : Density} (hp : ∀ v, 0 < f v) (n : ℕ) (v : V) :
    ε n * background v / regularize n f v ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_pos (ε_pos n) (background_pos v)).le (regularize_pos hp n v).le,
    (div_le_one (regularize_pos hp n v)).mpr (le_add_of_nonneg_left (hp v).le)⟩

theorem variation_bound {f : Density} (hp : ∀ v, 0 < f v) {C : ℝ}
    (n : ℕ) (hs : ScoreBounds (regularize n f) C) (v : V) :
    |firstVariation (regularize n f) v| ≤ C / ε n := by
  rw [le_div_iff₀ (ε_pos n)]
  apply le_of_mul_le_mul_right _ (background_pos v)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp v).le) (abs_nonneg _))
    (hs.variation v)

theorem remainder_integrable {f A : Density} (hf : Continuous f) (hp : ∀ v, 0 < f v)
    (hA : Integrable A) (C : ℝ) (n : ℕ) : Integrable (remainder C A n f) := by
  have hg : Continuous (regularize n f) := hf.add (continuous_const.mul background_smooth.continuous)
  have hm : Measurable (fun v => ε n * background v / regularize n f v) :=
    (measurable_const.mul background_smooth.continuous.measurable).div hg.measurable
  apply ((hA.const_mul 3).const_mul C).bdd_mul hm.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_of_nonneg (ratio_bound hp n v).1]
  exact (ratio_bound hp n v).2

theorem weak_limit {b : Kernel} {γ : ℝ} {f q A : Density}
    (hb : AngularKernel b) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hq : ∀ v, BoltzmannAt γ b f v (q v)) (hA : Integrable A)
    (hc : AngularControl b γ f A) (hm : AngularControl b γ (regularize 0 f) A)
    (ha : AngularControl b γ background A) {C : ℝ}
    (n : ℕ) (hs : ScoreBounds (regularize n f) C) :
    ∃ W : ℕ → ℝ, (∀ k, pairing (regularize n f) (cutoffQ b γ k (regularize n f)) ≤ W k) ∧
      Tendsto W atTop (𝓝 (pairing (regularize n f) q + ∫ v, remainder C A n f v)) := by
  let g := regularize n f
  let J := fun k v => -firstVariation g v * cutoffQ b γ k f v
  let R := remainder C A n f
  have hg := (regularize_smooth hf n).continuous
  have hJ (k : ℕ) : Measurable (J k) :=
    (firstVariation_measurable hg).neg.mul (cutoffQ_measurable hb γ k hf.continuous)
  have hC : 0 ≤ C / ε n := le_trans (abs_nonneg _) (variation_bound hp n hs 0)
  have hB (k : ℕ) (v : V) : ‖J k v‖ ≤ C / ε n * A v := by
    dsimp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul (variation_bound hp n hs v) (hc.bound k v) (abs_nonneg _) hC
  have hR := remainder_integrable hf.continuous hp hA C n
  refine ⟨fun k => (∫ v, J k v) + ∫ v, R v, fun k => ?_, ?_⟩
  · let D := fun v => -firstVariation g v * (cutoffQ b γ k g v - cutoffQ b γ k f v)
    have hd : Measurable D := (firstVariation_measurable hg).neg.mul
      ((cutoffQ_measurable hb γ k hg).sub (cutoffQ_measurable hb γ k hf.continuous))
    have hle (v : V) : ‖D v‖ ≤ R v := by
      have ha' : 0 ≤ A v := (abs_nonneg _).trans (ha.bound k v)
      have hv : 0 < g v := regularize_pos hp n v
      have htest : |firstVariation g v| ≤ C * background v / g v :=
        (le_div_iff₀ hv).mpr (hs.variation v)
      dsimp only [D]
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      refine (mul_le_mul htest (cutoffQ_error n k hc hm ha v) (abs_nonneg _)
        ((abs_nonneg _).trans htest)).trans ?_
      dsimp only [g, R, remainder]
      exact le_of_eq (by ring)
    have hi : Integrable D := hR.mono' hd.aestronglyMeasurable (.of_forall hle)
    have hj : Integrable (J k) :=
      (hA.const_mul _).mono' (hJ k).aestronglyMeasurable (.of_forall (hB k))
    have he : pairing g (cutoffQ b γ k g) = ∫ v, J k v + D v := by
      unfold pairing
      apply integral_congr_ae
      filter_upwards with v
      dsimp [J, D]
      ring
    rw [he, integral_add hj hi]
    exact add_le_add_right (integral_mono hi hR (fun v =>
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hle v))) _
  · apply Tendsto.add_const
    unfold pairing
    refine tendsto_integral_of_dominated_convergence _ (fun k => (hJ k).aestronglyMeasurable)
      (hA.const_mul (C / ε n)) (fun k => .of_forall (hB k)) ?_
    filter_upwards with v
    exact tendsto_const_nhds.mul (hq v).2

/-- Differential identity at bounded angular cutoff and absolute
integrability of the polar production. -/
structure CutoffIdentity (b : Kernel) (γ : ℝ) (g : Density) : Prop where
  integrable : ∀ k, Integrable (polarProduction (boundedSymm b k) γ g) polarVolume
  ibp : ∀ k, 4 * Real.pi * (∫ x, polarProduction (boundedSymm b k) γ g x ∂polarVolume) =
    pairing g (cutoffQ b γ k g)

theorem regularized_static {b : Kernel} {γ L : ℝ} {f q A : Density}
    (hb : AngularKernel b) (hL : γ ^ 2 / 4 ≤ L) (hcert : Certified b L)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hq : ∀ v, BoltzmannAt γ b f v (q v)) (hA : Integrable A)
    (hc : AngularControl b γ f A) (hm : AngularControl b γ (regularize 0 f) A)
    (ha : AngularControl b γ background A) {C : ℝ}
    (n : ℕ) (hs : ScoreBounds (regularize n f) C)
    (hi : CutoffIdentity b γ (regularize n f))
    (hh : Integrable (raw γ (jumpH b) (regularize n f)) polarVolume) :
    let U := pairing (regularize n f) q + ∫ v, remainder C A n f v
    0 ≤ U ∧ ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ x, ENNReal.ofReal (raw γ (boltzmannDefect b γ) (regularize n f) x) ∂polarVolume) ≤
        ENNReal.ofReal U := by
  obtain ⟨W, hw, ht⟩ := weak_limit hb hf hp hq hA hc hm ha n hs
  exact static_limit hb hL hcert (regularize_smooth hf n) (regularize_pos hp n)
    hh hi.integrable (fun k => (hi.ibp k).le.trans (hw k)) ht

end Fisher.BoltzLift
