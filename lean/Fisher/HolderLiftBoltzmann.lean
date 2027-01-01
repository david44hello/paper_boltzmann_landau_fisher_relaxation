-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.HolderLiftComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.HolderLift
open Holder

/-- Absolute Fisher information in the logarithmic gradient convention. -/
def scoreInfo (f : Density) : ℝ := ∫ v, ‖gradient (logD f) v‖ ^ 2 * f v

/-- The score and square root conventions for absolute Fisher information agree. -/
theorem scoreInfo_eq_fisherInfo {f : Density} (hf : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) : scoreInfo f = fisherInfo (gradient (rootD f)) := by
  rw [scoreInfo, fisherInfo, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have hv := hp v
  unfold gradient logD rootD
  rw [((hf v).hasFDerivAt.log hv.ne').fderiv, ((hf v).hasFDerivAt.sqrt hv.ne').fderiv]
  simp only [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, inv_pow, Real.sq_sqrt hv.le]
  field_simp
  norm_num

/-- A certified constant suffices for the angular comparison. No attainment
of the optimal constant is required. -/
theorem boltzmann_sphere {b : Kernel} {c₁ s γ L θ : ℝ} {g : Density}
    (hL : γ ^ 2 / 4 < L) (hcert : Certified b L)
    (hg : PositiveSphere g) (he : EvenSphere g)
    (hK : c₁ * (1 / (54400 * (1 - s))) * sMass g ^ (-θ) * sFisher g ^ (1 + θ) ≤ jumpK b g) :
    boltzmannFactor c₁ s γ L * (sMass g * (sFisher g / sMass g) ^ (1 + θ)) ≤
      boltzmannDefect b γ g := by
  have hm := sMass_positive hg
  have hL₀ : 0 < L := lt_of_le_of_lt (by positivity) hL
  have hgap : 0 < 4 * L - γ ^ 2 := by linarith
  have hscale : sMass g * (sFisher g / sMass g) ^ (1 + θ) =
      sMass g ^ (-θ) * sFisher g ^ (1 + θ) := by
    rw [Real.div_rpow (sFisher_nonneg hg) hm.le, Real.rpow_add hm, Real.rpow_one,
      Real.rpow_neg hm.le]
    field_simp
  have hcert' := (hcert g hg he).2
  calc
    _ = (4 * L - γ ^ 2) / (2 * L) *
        (c₁ * (1 / (54400 * (1 - s))) * sMass g ^ (-θ) * sFisher g ^ (1 + θ)) := by
      rw [hscale, boltzmannFactor]
      ring
    _ ≤ (4 * L - γ ^ 2) / (2 * L) * jumpK b g := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ boltzmannDefect b γ g := by
      unfold boltzmannDefect
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * L)]
      linarith only [mul_le_mul_of_nonneg_left hcert' (sq_nonneg γ)]

/-- Theorem 4.4(b) from the finite raw integral in part (a), a strict
curvature certificate and the general spherical bound of Theorem 4.1(b).
The weighted dissipation is integrable both on almost every time slice
and in time. -/
theorem boltzmann {f : Flow} {b : Kernel} {t₁ t₂ c₁ s γ L θ : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc t₁ t₂ ×ˢ univ))
    (hf : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc t₁ t₂, ∀ v, 0 < f t v)
    (hc₁ : 0 < c₁) (hs : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hL : γ ^ 2 / 4 < L) (hcert : Certified b L)
    (hK : ∀ g : Density, PositiveSphere g → EvenSphere g → ∀ q : ℝ, 0 < q → q ≤ s →
      c₁ * (1 / (54400 * (1 - s))) * sMass g ^ (-q) * sFisher g ^ (1 + q) ≤ jumpK b g)
    (hi : Integrable (fun z : ℝ × V × ℝ => raw γ (boltzmannDefect b γ) (f z.1) z.2)
      ((volume.restrict (Icc t₁ t₂)).prod polarVolume))
    (ha : scoreInfo (f t₂) + 4 * Real.pi *
      (∫ t in Icc t₁ t₂, ∫ m : V, ∫ r in Ioi (0 : ℝ),
        raw γ (boltzmannDefect b γ) (f t) (m, r)) ≤ scoreInfo (f t₁)) :
    (∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      Integrable (weightedPower γ θ (angularInfo (f t))) (fiberMeasure (f t))) ∧
    IntegrableOn (fun t => ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t))
      (Icc t₁ t₂) ∧
    scoreInfo (f t₂) + boltzmannFactor c₁ s γ L *
      (∫ t in Icc t₁ t₂, ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t)) ≤
      scoreInfo (f t₁) := by
  have hbound (t : ℝ) (ht : t ∈ Icc t₁ t₂) (x : V × ℝ) (_hr : 0 < x.2) :=
    boltzmann_sphere hL hcert (fiber_positive (hf t ht) (hp t ht) x) (fiber_even (f t) x)
      (hK _ (fiber_positive (hf t ht) (hp t ht) x) (fiber_even (f t) x) θ hθ hθs)
  obtain ⟨hspace, htime, hle⟩ :=
    integrated_lift (D := boltzmannDefect b γ) (P := fun u : ℝ => u ^ (1 + θ)) (γ := γ)
      hc (fun t ht => (hf t ht).differentiable (by simp)) hp (boltzmannFactor_pos hc₁ hs hL)
      (measurable_id.pow_const _) (fun _ hu => Real.rpow_nonneg hu _) hbound hi
  exact ⟨hspace, htime, (add_le_add_right hle _).trans ha⟩

private theorem measurable_cost {T : Type*} [MeasurableSpace T] {u v x y : T → V}
    (hu : Measurable u) (hv : Measurable v) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => cost (u t) (v t) (x t) (y t)) := by
  unfold cost transport
  fun_prop

private theorem measurable_pair_integral {T : Type*} [MeasurableSpace T]
    {A : T → Pair → ℝ} {b : Kernel} (hA : Measurable (Function.uncurry A)) (hb : Measurable b) :
    Measurable (fun t => ∫ p, pairCost (A t) b p ∂pairMeasure) := by
  have hcos : Measurable cosine := by unfold cosine; fun_prop
  have h : Measurable (fun z : T × Pair => pairCost (A z.1) b z.2) :=
    hA.mul ((hb.comp hcos).comp measurable_snd)
  let : SFinite pairMeasure := by unfold pairMeasure; infer_instance
  exact (h.stronglyMeasurable.integral_prod_right' (ν := pairMeasure)).measurable

private theorem measurable_jump_integrand {T : Type*} [MeasurableSpace T]
    {g : T → Density} {U : T → Sphere → V}
    (hg : Measurable (Function.uncurry g)) (hm : Measurable (fun z : T × Sphere => U z.1 z.2)) :
    Measurable (fun z : T × Pair => cost z.2.2 z.2.1 (U z.1 z.2.2) (U z.1 z.2.1) *
      g z.1 z.2.1 / 2) := by
  have hu : Measurable (fun z : T × Pair => (z.2.2 : V)) :=
    measurable_subtypeVal.comp measurable_snd.snd
  have hv : Measurable (fun z : T × Pair => (z.2.1 : V)) :=
    measurable_subtypeVal.comp measurable_snd.fst
  have hx : Measurable (fun z : T × Pair => U z.1 z.2.2) :=
    hm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hy : Measurable (fun z : T × Pair => U z.1 z.2.1) :=
    hm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hf₁ : Measurable (fun z : T × Pair => g z.1 z.2.1) :=
    hg.comp (measurable_fst.prodMk hv)
  exact ((measurable_cost hu hv hx hy).mul hf₁).div_const 2

private theorem measurable_hellCost_param {T : Type*} [MeasurableSpace T]
    {g : T → Density} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : T × Pair => hellCost (g z.1) z.2) := by
  have hf₁ : Measurable (fun z : T × Pair => g z.1 z.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd.fst))
  have hf₂ : Measurable (fun z : T × Pair => g z.1 z.2.2) :=
    hg.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd.snd))
  exact ((hf₂.sub hf₁).pow_const (2 : ℕ)).div (hf₂.add hf₁)

/-- Joint measurability of the angular curvature and Hellinger integrals
in a continuous family of positive densities. -/
theorem measurable_boltzmannDefect {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {g : T → Density} {b : Kernel}
    (hg : Continuous (Function.uncurry g)) (hp : ∀ t v, 0 < g t v)
    (hb : Measurable b) (γ : ℝ) :
    Measurable (fun t => boltzmannDefect b γ (g t)) := by
  have hk : Measurable (fun t => jumpK b (g t)) := by
    refine measurable_pair_integral (A := fun t => jumpCost (g t)) ?_ hb
    unfold Function.uncurry jumpCost
    exact measurable_jump_integrand (g := g) (U := fun t => logGrad (g t))
      hg.measurable (measurable_logGrad_param hg hp)
  have hh : Measurable (fun t => jumpH b (g t)) :=
    measurable_pair_integral (A := fun t => hellCost (g t)) (measurable_hellCost_param hg.measurable) hb
  exact (measurable_const.mul hk).sub (measurable_const.mul hh)

theorem measurable_raw_boltzmann {f : Flow} {b : Kernel} {t₁ t₂ : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc t₁ t₂ ×ˢ univ))
    (hp : ∀ t ∈ Icc t₁ t₂, ∀ v, 0 < f t v) (hb : Measurable b) (γ : ℝ) :
    AEStronglyMeasurable (fun z : ℝ × V × ℝ => raw γ (boltzmannDefect b γ) (f z.1) z.2)
      ((volume.restrict (Icc t₁ t₂)).prod polarVolume) := by
  have hstrip : Continuous (Function.uncurry (fun t : Icc t₁ t₂ => f t)) :=
    hc.comp_continuous (f := fun z : Icc t₁ t₂ × V => (z.1.val, z.2))
      (by fun_prop) (fun z => ⟨z.1.property, mem_univ _⟩)
  have hd := measurable_boltzmannDefect (continuous_fiber_param hstrip)
    (fun z _ => mul_pos (hp z.1 z.1.property _) (hp z.1 z.1.property _)) hb γ
  exact measurable_raw γ hd

/-- The nonnegative extended integral formulation of Theorem 4.4(a)
supplies the integrability and real inequality needed for the lift. -/
theorem boltzmann_raw_of_lintegral {f : Flow} {b : Kernel} {t₁ t₂ γ L : ℝ}
    (ht : t₁ ≤ t₂) (hc : ContinuousOn (Function.uncurry f) (Icc t₁ t₂ ×ˢ univ))
    (hf : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc t₁ t₂, ∀ v, 0 < f t v)
    (hb : AngularKernel b) (hL : γ ^ 2 / 4 ≤ L) (hcert : Certified b L)
    (ha : ENNReal.ofReal (scoreInfo (f t₂)) + ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc t₁ t₂, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (boltzmannDefect b γ) (f t) (m, r))) ≤
      ENNReal.ofReal (scoreInfo (f t₁))) :
    Integrable (fun z : ℝ × V × ℝ => raw γ (boltzmannDefect b γ) (f z.1) z.2)
      ((volume.restrict (Icc t₁ t₂)).prod polarVolume) ∧
    scoreInfo (f t₂) + 4 * Real.pi *
      (∫ t in Icc t₁ t₂, ∫ m : V, ∫ r in Ioi (0 : ℝ),
        raw γ (boltzmannDefect b γ) (f t) (m, r)) ≤ scoreInfo (f t₁) := by
  let μ := (volume.restrict (Icc t₁ t₂)).prod polarVolume
  let d := fun z : ℝ × V × ℝ => raw γ (boltzmannDefect b γ) (f z.1) z.2
  have hm : AEStronglyMeasurable d μ := measurable_raw_boltzmann hc hp hb.1 γ
  have hnonneg : 0 ≤ᵐ[μ] d := by
    apply raw_nonneg (D := boltzmannDefect b γ) γ hf hp
    intro g hg he
    have hH : 0 ≤ jumpH b g :=
      integral_nonneg fun p => mul_nonneg (hellCost_nonneg hg p) (hb.2.1 _ (cosine_mem p))
    unfold boltzmannDefect
    linarith only [(hcert g hg he).2, mul_le_mul_of_nonneg_right hL hH]
  have hI : 0 ≤ scoreInfo (f t₁) :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hp t₁ (left_mem_Icc.mpr ht) v).le
  exact finite_raw hI hm hnonneg ha

/-- Theorem 4.4(b) with the square root convention at the endpoints.
The extended inequality of part (a) suffices without separate integrability
hypotheses on the raw or weighted dissipation. -/
theorem boltzmann_of_lintegral {f : Flow} {b : Kernel} {t₁ t₂ c₁ s γ L θ : ℝ}
    (ht : t₁ ≤ t₂) (hc : ContinuousOn (Function.uncurry f) (Icc t₁ t₂ ×ˢ univ))
    (hf : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ ∞ (f t))
    (hp : ∀ t ∈ Icc t₁ t₂, ∀ v, 0 < f t v)
    (hb : AngularKernel b) (hc₁ : 0 < c₁) (hs : s < 1) (hθ : 0 < θ) (hθs : θ ≤ s)
    (hL : γ ^ 2 / 4 < L) (hcert : Certified b L)
    (hK : ∀ g : Density, PositiveSphere g → EvenSphere g → ∀ q : ℝ, 0 < q → q ≤ s →
      c₁ * (1 / (54400 * (1 - s))) * sMass g ^ (-q) * sFisher g ^ (1 + q) ≤ jumpK b g)
    (ha : ENNReal.ofReal (fisherInfo (gradient (rootD (f t₂)))) + ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc t₁ t₂, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (boltzmannDefect b γ) (f t) (m, r))) ≤
      ENNReal.ofReal (fisherInfo (gradient (rootD (f t₁))))) :
    (∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      Integrable (weightedPower γ θ (angularInfo (f t))) (fiberMeasure (f t))) ∧
    IntegrableOn (fun t => ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t))
      (Icc t₁ t₂) ∧
    fisherInfo (gradient (rootD (f t₂))) + boltzmannFactor c₁ s γ L *
      (∫ t in Icc t₁ t₂, ∫ x, weightedPower γ θ (angularInfo (f t)) x ∂fiberMeasure (f t)) ≤
      fisherInfo (gradient (rootD (f t₁))) := by
  have he (t) (h : t ∈ Icc t₁ t₂) :=
    scoreInfo_eq_fisherInfo ((hf t h).differentiable (by simp)) (hp t h)
  rw [← he t₁ (left_mem_Icc.mpr ht), ← he t₂ (right_mem_Icc.mpr ht)] at ha ⊢
  obtain ⟨hi, hraw⟩ := boltzmann_raw_of_lintegral ht hc hf hp hb hL.le hcert ha
  exact boltzmann hc hf hp hc₁ hs hθ hθs hL hcert hK hi hraw

end Fisher.HolderLift
