-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Round
public import Fisher.Mix
public import Fisher.HeatTruncated

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

instance pairMeasure_finite : IsFiniteMeasure pairMeasure := by
  unfold pairMeasure
  infer_instance

def firstVariation (f g : Density) : ℝ :=
  ∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * g x ∂surf

/-- Heat evolution, mass conservation and the classical heat derivative formula. -/
structure SphericalHeat (f : Density) (h : ℝ → Kernel) (F : Flow) : Prop where
  initial : F 0 = f
  action : ∀ t > 0, ∀ x : Sphere, F t x = heatAction h f t x
  normalized : ∀ t > 0, sMass (F t) = sMass f
  smooth : ∀ t > 0, PositiveSphere (F t)
  even : ∀ t > 0, EvenSphere (F t)
  cont : ContinuousOn (fun t => sFisher (F t)) (Ici 0)
  derivative : ∀ t > 0, HasDerivAt (fun r => sFisher (F r)) (-2 * gammaTwo (F t)) t

/-- Convexity and the jump variation formula, separated so they can be applied
before integration in time. -/
structure HeatVariation (f : Density) (h : ℝ → Kernel) (F : Flow) : Prop where
  convex : ∀ t > 0, firstVariation f (F t - f) ≤ sFisher (F t) - sFisher f
  jump : ∀ t > 0, -firstVariation f (F t - f) = 2 * jumpK (h t) f

def heatInfo (F : Flow) (t : ℝ) : ℝ := sFisher (F t)
def heatCost (h : ℝ → Kernel) (f : Density) (t : ℝ) : ℝ := jumpK (h t) f

variable {h : ℝ → Kernel} {f : Density} {F : Flow} {s θ : ℝ}

theorem spherical_riccati (hf : PositiveSphere f) (e : SphericalHeat f h F)
    (v : HeatVariation f h F) (c : ∀ t > 0, RoundCalculus (F t))
    (hi : ∀ t > 0, Integrable (fun x : Sphere => ‖logGrad (F t) x‖^2 * F t x) surf)
    (hq : ∀ t > 0, Integrable (fun x : Sphere => (‖logGrad (F t) x‖^2)^2 * F t x) surf) :
    HeatBounds (sMass f) (heatInfo F) (heatCost h f) := by
  refine ⟨sMass_positive hf, ?_, e.cont, ?_, ?_⟩
  · intro t ht
    rcases ht.eq_or_lt with h0 | hp
    · subst t
      rw [heatInfo, e.initial]
      exact sFisher_nonneg hf
    · exact sFisher_nonneg (e.smooth t hp)
  · intro t ht
    have hpos := e.smooth t ht
    have hb := local_bound hpos (e.even t ht) (c t ht)
    have hl := quartic_lower hpos (hi t ht) (hq t ht)
    rw [e.normalized t ht] at hl
    have hn := sFisher_nonneg hpos
    have hm := sMass_positive hf
    have hnn : 0 ≤ sFisher (F t)^2 / sMass f := by positivity
    refine ⟨_, e.derivative t ht, ?_, ?_⟩
    · unfold heatInfo
      linarith
    · rw [heatInfo, show sFisher (F t)^2 / (8*sMass f) = sFisher (F t)^2 / sMass f / 8 by
        field_simp]
      linarith
  · intro t ht
    rw [heatInfo, e.initial, heatInfo, heatCost]
    linarith only [v.convex t ht, v.jump t ht]

/-- A heat mixture represented at almost every pair. The diagonal need not
carry a finite value. -/
structure Represents (h : ℝ → Kernel) (w : ℝ → ℝ) (δ : ℝ) (b : Kernel) : Prop where
  measurable : Measurable (Function.uncurry h)
  weight : Measurable w
  nonneg : ∀ r > δ, ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ h r c
  weight_nonneg : ∀ r > δ, 0 ≤ w r
  formula : ∀ᵐ p ∂pairMeasure,
    IntegrableOn (fun t => h t (cosine p) * w t) (Ioi δ) ∧
    (∫ t in Ioi δ, h t (cosine p) * w t) = b (cosine p)

variable {w : ℝ → ℝ} {b : Kernel} {δ : ℝ}

theorem Represents.cost (m : Represents h w δ b) (hf : PositiveSphere f)
    (hc : Continuous (jumpCost f)) (hi : FinitePair b f) :
    IntegrableOn (fun r => heatCost h f r * w r) (Ioi δ) ∧
    (∫ r in Ioi δ, heatCost h f r * w r) = jumpK b f := by
  apply pair_mixture pairMeasure cosine (jumpCost f) h w b δ _ _ m.formula hi.curvature
  · have hcos : Continuous cosine := by unfold cosine; fun_prop
    have hh : Measurable (fun p : Pair × ℝ => h p.2 (cosine p.1)) :=
      m.measurable.comp (measurable_snd.prodMk (hcos.measurable.comp measurable_fst))
    exact ((hc.measurable.comp measurable_fst).mul
      (hh.mul (m.weight.comp measurable_snd))).aestronglyMeasurable
  · intro x t ht
    exact mul_nonneg (jumpCost_nonneg hf x)
      (mul_nonneg (m.nonneg t ht _ (cosine_mem x)) (m.weight_nonneg t ht))

/-- Superlinear Fisher estimates for a heat representation. -/
theorem mixture_strong (hf : PositiveSphere f) (e : SphericalHeat f h F)
    (hflow : HeatBounds (sMass f) (heatInfo F) (heatCost h f))
    (hc : Continuous (jumpCost f)) (m : Represents h w 0 b) (hi : FinitePair b f)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, 1/1700*r^(-1-s) ≤ w r) :
    strongConstant s θ * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK b f ∧
    uniformConstant s * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK b f := by
  have hmi := m.cost hf hc hi
  have hx := hflow.full hθ hθs hs m.weight_nonneg hw hmi.1
  rw [hmi.2, heatInfo, e.initial] at hx
  exact ⟨hx, (mul_le_mul_of_nonneg_right (constant_le hθs hs)
    (mul_nonneg (Real.rpow_nonneg (sMass_positive hf).le _)
      (Real.rpow_nonneg (sFisher_nonneg hf) _))).trans hx⟩

theorem mixture_truncated (hf : PositiveSphere f) (e : SphericalHeat f h F)
    (hflow : HeatBounds (sMass f) (heatInfo F) (heatCost h f))
    (hc : Continuous (jumpCost f)) (m : Represents h w δ b) (hi : FinitePair b f)
    (hθ : 0 < θ) (hθs : θ ≤ s) (hs : s < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : sFisher f/sMass f ≤ 4/δ)
    (hw0 : ∀ r > 0, 0 ≤ w r)
    (hw : ∀ r ∈ Ioc (0:ℝ) 1, 1/1700*r^(-1-s) ≤ w r) :
    1/1700 / 64 * (sMass f ^(-θ) * sFisher f ^(1+θ)) ≤ jumpK b f := by
  have hmi := m.cost hf hc hi
  have hx := hflow.truncated hθ hθs hs hδ hδ' (by rwa [heatInfo, e.initial]) hw0 hw hmi.1
  rw [hmi.2, heatInfo, e.initial] at hx
  exact hx

end Fisher
