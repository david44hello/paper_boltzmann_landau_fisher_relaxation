-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauTailKernel
public import Fisher.LandauTailSobolev
public import Fisher.PairLimit
public import Fisher.RoughInfoLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.LandauPass
open Fisher.LandauTail Fisher.LandauMoment

variable {ψ f : Density} {B γ : ℝ} {F : ℕ → Density} {G : V → V}

theorem increment_formula (h : Test ψ B) (v w : V) :
    increment ψ (v,w) =
      ‖v-w‖^2 * divV (gradient ψ) v -
        ⟪fderiv ℝ (gradient ψ) v (v-w), v-w⟫ -
        2 * ⟪gradient ψ v - gradient ψ w, v-w⟫ :=
  direction_div h v w

lemma increment_measurable (h : Test ψ B) : Measurable (increment ψ) := by
  have he : increment ψ = fun p : V × V =>
      ‖p.1-p.2‖^2 * divV (gradient ψ) p.1 -
        ⟪fderiv ℝ (gradient ψ) p.1 (p.1-p.2), p.1-p.2⟫ -
        2 * ⟪gradient ψ p.1 - gradient ψ p.2, p.1-p.2⟫ :=
    funext fun p => direction_div h p.1 p.2
  rw [he]
  have hd := div_measurable (gradient ψ)
  have hg := h.grad.continuous.measurable
  have hf := measurable_fderiv ℝ (gradient ψ)
  have happ : Continuous (fun a : (V →L[ℝ] V) × V => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  have hj : Measurable (fun p : V × V => fderiv ℝ (gradient ψ) p.1 (p.1-p.2)) :=
    happ.measurable.comp ((hf.comp measurable_fst).prodMk (measurable_fst.sub measurable_snd))
  fun_prop

lemma increment_bound (h : Test ψ B) (p : V × V) :
    |increment ψ p| ≤ 6 * B * ‖p.1 - p.2‖ ^ 2 :=
  direction_div_bound h p.1 p.2

theorem integrable_of_l3 (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hf : Normalized f) (h₃ : MemLp f 3 volume) :
    Integrable (integrand ψ γ f) pairs := by
  have hb := h.nonneg
  rw [show pairs = (volume : Measure (V × V)) from (Measure.volume_eq_prod V V).symm]
  exact PairLimit.integrable_pair
    ((((measurable_fst.sub measurable_snd).norm.pow_const γ).mul
      (increment_measurable h)).aestronglyMeasurable)
    (PairLimit.quadratic_increment_bound hγ (by positivity : 0 ≤ 6*B)
      (.of_forall (increment_bound h))) hf h₃

/-- Absolute integrability includes the Coulomb endpoint. The gradient
of the root is used only to supply the L³ estimate. -/
theorem rough_integrable (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hf : Normalized f) (hg : RootGrad f G) :
    Integrable (integrand ψ γ f) pairs :=
  integrable_of_l3 (h4_test hs hc) hγ hf (RoughInfo.l3_estimate hf hg).1

/-- Stability of the integrated form, also allowing varying exponents. -/
theorem rough_limit {γₙ : ℕ → ℝ} {C : ℝ} (h : Test ψ B)
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3:ℝ) 0)
    (ht : Tendsto γₙ atTop (𝓝 γ)) (hf : Normalized f)
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ C)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand ψ γ f) pairs ∧
      (∀ᶠ n in atTop, Integrable (integrand ψ (γₙ n) (F n)) pairs) ∧
      Tendsto (fun n => roughCollision ψ (γₙ n) (F n)) atTop (𝓝 (roughCollision ψ γ f)) := by
  have hb := h.nonneg
  unfold roughCollision integrand
  rw [show pairs = (volume : Measure (V × V)) from (Measure.volume_eq_prod V V).symm]
  exact PairLimit.power_pairing_limit (Aₙ := fun _ => increment ψ) (A := increment ψ)
    (by positivity : 0 ≤ 6 * B) hγ ht
    (.of_forall fun _ => ⟨increment_measurable h, .of_forall (increment_bound h)⟩)
    (.of_forall fun _ => tendsto_const_nhds) hf hn hl

end Fisher.LandauPass
