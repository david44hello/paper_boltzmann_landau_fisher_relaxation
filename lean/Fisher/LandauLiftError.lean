-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftMixed

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- Euclidean first variation of absolute Fisher information. -/
def firstVariation (g : Density) (v : V) : ℝ :=
  -2 * (∑ i, fderiv ℝ (fderiv ℝ g) v (east i) (east i)) / g v +
    ‖fderiv ℝ g v‖ ^ 2 / (g v) ^ 2

def pairing (g q : Density) : ℝ := ∫ v, -firstVariation g v * q v

/-- Signed error between the static regularized production and the
negative derivative along the original equation. -/
def error (γ : ℝ) (A : Density) (δ : ℝ) (f : Density) (v : V) : ℝ :=
  let g := perturb A δ f
  (-firstVariation g v) * (collision γ g v - collision γ f v)

section Measurability

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → Density} {γ C : ℝ}

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem directional_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {U : X → V → E}
    (hm : Measurable (Function.uncurry U)) (hd : ∀ t, Differentiable ℝ (U t)) (w : V) :
    Measurable (fun z : X × V => fderiv ℝ (U z.1) z.2 w) := by
  let q := fun (r : ℝ) (z : X × V) => r⁻¹ • (U z.1 (z.2 + r • w) - U z.1 z.2)
  refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] (0 : ℝ)) ?_ ?_
  · intro r
    have ha := hm.comp (measurable_fst.prodMk (measurable_snd.add (measurable_const (a := r • w))))
    exact (measurable_const (a := r⁻¹)).smul (ha.sub hm)
  · exact tendsto_pi_nhds.mpr fun z =>
      ((hd z.1 z.2).hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero

theorem variation_measurable (hc : Continuous (Function.uncurry f))
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) :
    Measurable (fun z : X × V => firstVariation (f z.1) z.2) := by
  have hm := measurable_fderiv_with_param ℝ hc
  have hl : Measurable (fun z : X × V =>
      ∑ i, fderiv ℝ (fderiv ℝ (f z.1)) z.2 (east i) (east i)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.measurable_apply (east i)).comp
      (directional_measurable (U := fun t => fderiv ℝ (f t)) hm
        (fun t => ((hf t).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) (east i))
  exact ((measurable_const.mul hl).div hc.measurable).add
    ((hm.norm.pow_const (2 : ℕ)).div (hc.measurable.pow_const (2 : ℕ)))

theorem collision_measurable (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hc : Continuous (Function.uncurry f)) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hb : ∀ t, JetBound (f t) C) :
    Measurable (fun z : X × V => collision γ (f z.1) z.2) := by
  have hm : Measurable (fun z : X × V => gradient (f z.1) z.2) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp
      (measurable_fderiv_with_param ℝ hc)
  have hp : Measurable (fun z : (X × V) × V => flux γ (f z.1.1) z.1.2 z.2) := by
    have hw : Measurable (fun z : (X × V) × V => (z.1.1,z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hd : Measurable (fun z : (X × V) × V => z.1.2 - z.2) :=
      measurable_fst.snd.sub measurable_snd
    have hr := ((hc.measurable.comp hw).smul (hm.comp measurable_fst)).sub
      ((hc.measurable.comp measurable_fst).smul (hm.comp hw))
    have hv : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
    unfold flux
    simp_rw [← matrix_apply]
    exact hv.measurable.comp (((matrix_measurable γ).comp hd).prodMk hr)
  have ha : Measurable (Function.uncurry fun t => averaged γ (f t)) :=
    (hp.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  unfold collision divV
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (directional_measurable ha (fun t v =>
    (averaged_hasFDerivAt hlo hhi (hf t) (hb t) v).differentiableAt) (east i)).inner
    (𝕜 := ℝ) measurable_const

end Measurability

variable {f A : Density} {C B γ δ : ℝ}

theorem perturb_pos (hp : ∀ v, 0 < f v) (ha : ∀ v, 0 < A v)
    (hδ : 0 ≤ δ) (v : V) : 0 < perturb A δ f v :=
  add_pos_of_pos_of_nonneg (hp v) (mul_nonneg hδ (ha v).le)

theorem collisionConstant_nonneg (γ C : ℝ) : 0 ≤ collisionConstant γ C :=
  mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

def envelope (γ C B : ℝ) (v : V) : ℝ :=
  (B * (3 * collisionConstant γ (2 * C))) * decay (7/2) v

theorem envelope_integrable (γ C B : ℝ) : Integrable (envelope γ C B) :=
  decay_integrable.const_mul _

theorem error_bound (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A)
    (hp : ∀ v, 0 < f v) (ha : ∀ v, 0 < A v)
    (hC : 0 ≤ C) (bf : JetBound f C) (bA : JetBound A C)
    (hδ : δ ∈ Icc (0:ℝ) 1)
    (hv : ∀ v, |firstVariation (perturb A δ f) v| * perturb A δ f v ≤ B * A v)
    (v : V) :
    ‖error γ A δ f v‖ ≤ δ * A v / perturb A δ f v * envelope γ C B v := by
  have h := perturb_pos hp ha hδ.1 v
  have he := (le_div_iff₀ h).mpr (hv v)
  unfold error envelope
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_neg]
  refine (mul_le_mul he (collision_error hlo hhi hf hA hC bf bA hδ v)
    (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq ?_
  ring

private theorem strip_measurable {a c : ℝ} {U : ℝ × V → ℝ}
    (hm : Measurable (fun z : Icc a c × V => U (z.1,z.2))) :
    AEStronglyMeasurable U ((volume.restrict (Icc a c)).prod (volume : Measure V)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype (measurableSet_Icc.prod MeasurableSet.univ)
  exact hm.comp ((measurable_subtypeVal.fst.subtype_mk (h := fun z => z.property.1)).prodMk
    measurable_subtypeVal.snd)

private theorem error_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {u : X → Density} (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hc : Continuous (Function.uncurry u)) (hf : ∀ t, ContDiff ℝ ∞ (u t))
    (hA : ContDiff ℝ ∞ A) (bf : ∀ t, JetBound (u t) C) (bA : JetBound A C)
    (hd : δ ∈ Icc (0:ℝ) 1) :
    Measurable (fun z : X × V => error γ A δ (u z.1) z.2) := by
  let g : X → Density := fun t => perturb A δ (u t)
  have hg : Continuous (Function.uncurry g) :=
    hc.add (continuous_const.mul (hA.continuous.comp continuous_snd))
  have hs (t : X) : ContDiff ℝ ∞ (g t) := perturb_smooth (hf t) hA δ
  have hb (t : X) : JetBound (g t) (2 * C) := JetBound.perturb_le (hf t) hA (bf t) bA hd
  have h₁ := variation_measurable (f := g) hg hs
  have h₂ := collision_measurable (f := g) (C := 2 * C) hlo hhi hg hs hb
  have h₃ := collision_measurable (f := u) (C := C) hlo hhi hc hf bf
  exact h₁.neg.mul (h₂.sub h₃)

/-- The signed mixed collision error vanishes in the strip integral.
The dominating function is independent of the regularization parameter. -/
theorem error_limit {a c : ℝ} {u : Flow} {ε : ℕ → ℝ}
    (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hc : ContinuousOn (Function.uncurry u) (Icc a c ×ˢ univ))
    (hf : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (u t)) (hp : ∀ t ∈ Icc a c, ∀ v, 0 < u t v)
    (hA : ContDiff ℝ ∞ A) (ha : ∀ v, 0 < A v)
    (hC : 0 ≤ C) (bf : ∀ t ∈ Icc a c, JetBound (u t) C) (bA : JetBound A C)
    (hε : ∀ n, ε n ∈ Icc (0:ℝ) 1) (hlim : Tendsto ε atTop (𝓝 0))
    (hB : 0 ≤ B)
    (hv : ∀ n, ∀ t ∈ Icc a c, ∀ v, |firstVariation (perturb A (ε n) (u t)) v| *
      perturb A (ε n) (u t) v ≤ B * A v) :
    (∀ n, IntegrableOn (fun t => ∫ v, error γ A (ε n) (u t) v) (Icc a c)) ∧
      Tendsto (fun n => ∫ t in Icc a c, ∫ v, error γ A (ε n) (u t) v) atTop (𝓝 0) := by
  let μ := (volume.restrict (Icc a c)).prod (volume : Measure V)
  let E := fun n (z : ℝ × V) => error γ A (ε n) (u z.1) z.2
  let D := fun z : ℝ × V => envelope γ C B z.2
  have hi : Integrable D μ := (envelope_integrable _ _ _).comp_snd _
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Icc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hm (n : ℕ) : AEStronglyMeasurable (E n) μ := by
    let f : Icc a c → Density := fun t => u t
    have hc' : Continuous (Function.uncurry f) :=
      hc.comp_continuous (f := fun z : Icc a c × V => (z.1.val, z.2))
        (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
    exact strip_measurable (U := E n) (a := a) (c := c)
      (error_measurable (u := f) hlo hhi hc' (fun t => hf _ t.property)
        hA (fun t => bf _ t.property) bA (hε n))
  have hl (n : ℕ) : ∀ᵐ z ∂μ, ‖E n z‖ ≤ D z := by
    filter_upwards [ht] with z hz
    refine (error_bound hlo hhi (hf _ hz) hA (hp _ hz) ha hC (bf _ hz) bA
      (hε n) (hv n _ hz) z.2).trans (mul_le_of_le_one_left ?_ ?_)
    · exact mul_nonneg (mul_nonneg hB (mul_nonneg (by norm_num)
        (collisionConstant_nonneg _ _))) (decay_pos _ _).le
    · exact (div_le_one (perturb_pos (hp _ hz) ha (hε n).1 _)).mpr
        (le_add_of_nonneg_left (hp _ hz _).le)
  have hi' (n : ℕ) : Integrable (E n) μ := hi.mono' (hm n) (hl n)
  refine ⟨fun n => (hi' n).integral_prod_left, ?_⟩
  have h : Tendsto (fun n => ∫ z, E n z ∂μ) atTop (𝓝 (∫ _ : ℝ × V, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence D hm hi hl ?_
    filter_upwards [ht] with z hz
    have hu := hlim.mul_const (A z.2)
    have hg : Tendsto (fun n => perturb A (ε n) (u z.1) z.2) atTop (𝓝 (u z.1 z.2)) := by
      simpa [perturb] using hu.const_add (u z.1 z.2)
    have hs := (hu.div hg (hp _ hz _).ne').mul_const (D z)
    apply squeeze_zero_norm (fun n => error_bound hlo hhi (hf _ hz) hA (hp _ hz) ha hC
      (bf _ hz) bA (hε n) (hv n _ hz) z.2)
    simpa [D] using hs
  rw [integral_zero] at h
  exact h.congr' (Eventually.of_forall fun n => integral_prod (E n) (hi' n))

end Fisher.LandauLift
