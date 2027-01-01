-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Holder
public import Fisher.Rates
public import Fisher.Decay
public import Fisher.MomentExp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- The integrated conclusion in Theorem 5.2 at a fixed exponent. -/
def FisherDecay (f : Flow) (T γ κ θ : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v ≤ T →
    IntegrableOn (fun t => Holder.fisherRate γ θ (f t)) (Icc u v) ∧
    smoothInfo (f v) + κ * (∫ t in Icc u v, Holder.fisherRate γ θ (f t)) ≤ smoothInfo (f u)

/-- Polynomial moments on the positive-time interval. -/
structure FiniteFlow (f : Flow) (T : ℝ) : Prop where
  measurable : Measurable (Function.uncurry f)
  normalized : ∀ t ∈ Ioc 0 T, Normalized (f t)
  finite : ∀ t ∈ Ioc 0 T, ∀ q : ℝ, 1 ≤ q → Integrable (fun x => ‖x‖ ^ q * f t x)

variable {T γ κ θ s q t A : ℝ} {f : Flow}

theorem order_ge_one (hg : γ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    1 ≤ (2-γ)/θ := (le_div_iff₀ hθ).mpr (by linarith)

theorem FisherDecay.dissipation (h : FisherDecay f T γ κ θ) (hf : FiniteFlow f T)
    (hg : γ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Dissipation T κ θ (fun r => moment ((2-γ)/θ) (f r)) (fun r => smoothInfo (f r)) := by
  refine ⟨fun r hr => Holder.moment_pos (hf.normalized _ hr)
    (hf.finite _ hr _ (order_ge_one hg hθ hθ1)), ?_, ?_, h⟩
  · have hm : Measurable (fun p : ℝ × V => ‖p.2‖ ^ ((2-γ)/θ) * f p.1 p.2) :=
      (measurable_snd.norm.pow_const _).mul hf.measurable
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · intro r _
    exact integral_nonneg fun _ => sq_nonneg _

/-- Theorem 6.2(a), raw estimate, before using any moment propagation. -/
theorem fisher_creation_raw (h : FisherDecay f T γ κ s) (hf : FiniteFlow f T)
    (hg : γ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 0 < κ)
    (ht : 0 < t) (htT : t ≤ T) :
    smoothInfo (f t) ≤ (s*κ)^(-1/s) *
      (∫ r in Ioc 0 t, moment ((2-γ)/s) (f r) ^ (-s)) ^ (-1/s) := by
  have hh := (h.dissipation hf hg hs hs1).bound hk hs ht htT
  have hp : 0 ≤ ∫ r in Ioc 0 t, moment ((2-γ)/s) (f r) ^ (-s) := by
    apply setIntegral_nonneg measurableSet_Ioc
    exact fun r hr => Real.rpow_nonneg
      ((h.dissipation hf hg hs hs1).moment_pos r ⟨hr.1,hr.2.trans htT⟩).le _
  rw [Real.mul_rpow (mul_pos hs hk).le hp] at hh
  exact hh

/-- Theorem 6.2(a), using a moment envelope linear in time for soft potentials
and uniform in time for the others. -/
theorem fisher_creation (h : FisherDecay f T γ κ s) (hf : FiniteFlow f T)
    (hg : γ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 0 < κ)
    (hA : 0 < A) (hm : MomentEnvelope T γ A (fun r => moment ((2-γ)/s) (f r)))
    (ht : 0 < t) (htT : t ≤ T) :
    smoothInfo (f t) ≤ (s*κ)^(-1/s) * A * creationRate γ s t :=
  (h.dissipation hf hg hs hs1).creation hk hs hs1 ht htT hA hm

/-- The polynomial estimate of Theorem 6.4(a) at every available moment order q. -/
theorem fisher_polynomial (h : ∀ θ ∈ Ioc 0 s, FisherDecay f T γ κ θ) (hf : FiniteFlow f T)
    (hg : γ ≤ 1) (hs1 : s ≤ 1) (hk : 0 < κ)
    (hq : 0 < q) (hsq : (2-γ)/q ≤ s) (hA : 0 < A)
    (hm : MomentEnvelope T γ A (fun r => moment q (f r)))
    (ht : 1 ≤ t) (htT : t ≤ T) :
    let θ := (2-γ)/q
    smoothInfo (f t) ≤ (θ*κ)^(-1/θ) * A * (2:ℝ)^(1/θ) * decayRate γ q t := by
  let θ := (2-γ)/q
  have hγ : 0 < 2-γ := by linarith
  have hθ : 0 < θ := div_pos hγ hq
  have hd := (h θ ⟨hθ,hsq⟩).dissipation hf hg hθ (hsq.trans hs1)
  have he : (2-γ)/θ = q := by dsimp [θ]; field_simp
  rw [he] at hd
  exact hd.polynomial hk hθ ht htT hA hm (by linarith) hq rfl

/-- Stretched-exponential relaxation for smooth solutions with a uniform
exponential envelope and with the integrated family of Theorem 5.2. -/
theorem fisher_stretched {β a : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hg : γ ≤ 1)
    (hβ : 0 < β) (ha : 0 < a) (hk : 0 < κ) :
    ∃ C > 0, ∃ c > 0, ∀ (f : Flow) (E₀ : ℝ),
      0 < E₀ → Decay.ExpEnvelope f β a E₀ →
      (∀ T > 0, FiniteFlow f T) →
      (∀ T > 0, ∀ θ ∈ Ioc 0 s, FisherDecay f T γ κ θ) →
      ∀ t ≥ 1, smoothInfo (f t) ≤ C * E₀ * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  obtain ⟨C,hC,c,hc,h⟩ := Decay.stretched_decay_of_flow
    (fun {q a β r} => @power_exp q a β r) hs (show γ < 2 by linarith) hβ ha hk
  refine ⟨C,hC,c,hc,?_⟩
  intro g E hE he hf hd
  apply h g (fun r => smoothInfo (g r)) E hE he
  intro u hu v hv
  exact ((hd v hv u hu).dissipation (hf v hv) hg hu.1 (hu.2.trans hs1)).bound hk hu.1 hv le_rfl

end Fisher
