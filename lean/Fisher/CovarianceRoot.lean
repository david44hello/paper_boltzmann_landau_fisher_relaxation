-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceTranslation
public import Fisher.CovarianceDensity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Covariance

variable {u φ : Density} {g : V → V}

private theorem pairing_zero (u φ : Density) (w : V) :
    pairing u φ w 0 = ∫ x, u x * φ x := by simp [pairing]

private theorem zero_derivative_nonneg (hg : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg₂ : MemLp g 2 volume) (hn : ∀ x, 0 ≤ u x) (w : V) :
    ∀ᵐ x, u x = 0 → 0 ≤ ⟪g x, w⟫ → ⟪g x, w⟫ = 0 := by
  let d : Density := fun x => ⟪g x, w⟫
  have hd : MemLp d 2 volume := hg₂.inner_const w
  let A := {x | u x = 0} ∩ {x | 0 ≤ d x}
  have hA : NullMeasurableSet A volume :=
    (nullMeasurableSet_eq_fun hu.aestronglyMeasurable.aemeasurable aemeasurable_const).inter
      (nullMeasurableSet_le aemeasurable_const hd.aestronglyMeasurable.aemeasurable)
  have ht : MemLp (A.indicator d) 2 volume := hd.indicator hA
  have hmin : IsLocalMin (pairing u (A.indicator d) w) 0 := by
    have he : pairing u (A.indicator d) w 0 = 0 := by
      rw [pairing_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · exact mul_eq_zero_of_left hx.1 _
      · simp [indicator_of_notMem hx]
    refine Eventually.of_forall fun t => ?_
    change pairing u (A.indicator d) w 0 ≤ pairing u (A.indicator d) w t
    rw [he]
    refine integral_nonneg fun x => mul_nonneg (hn _) ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact hx.2
    · simp [indicator_of_notMem hx]
  have he := hmin.hasDerivAt_eq_zero (pairing_deriv_weak hg hu hg₂ ht w 0)
  rw [pairing_zero] at he
  have hnn : 0 ≤ (fun x => d x * A.indicator d x) := by
    intro x
    change 0 ≤ d x * A.indicator d x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact mul_self_nonneg _
    · simp [indicator_of_notMem hx]
  have hz := (integral_eq_zero_iff_of_nonneg hnn (hd.integrable_mul ht)).mp he
  filter_upwards [hz] with x hx hux hdx
  change d x * A.indicator d x = 0 at hx
  rw [indicator_of_mem (show x ∈ A from ⟨hux, hdx⟩)] at hx
  exact mul_self_eq_zero.mp hx

/-- The gradient of a nonnegative Sobolev function vanishes almost everywhere
on its zero set. Pair translations with the positive part of each directional
derivative restricted to this set. The pairing has a minimum at zero. -/
theorem gradient_zero_set (hg : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg₂ : MemLp g 2 volume) (hn : ∀ x, 0 ≤ u x) :
    ∀ᵐ x, u x = 0 → g x = 0 := by
  have hi (i : Fin 3) : ∀ᵐ x, u x = 0 → g x i = 0 := by
    let w : V := EuclideanSpace.single i 1
    filter_upwards [zero_derivative_nonneg hg hu hg₂ hn w,
      zero_derivative_nonneg hg hu hg₂ hn (-w)] with x hp hm hx
    have he : ⟪g x, w⟫ = 0 := by
      rcases le_total 0 ⟪g x, w⟫ with h | h
      · exact hp hx h
      · simpa using hm hx (by rw [inner_neg_right]; exact neg_nonneg.mpr h)
    simpa [w, EuclideanSpace.inner_single_right] using he
  filter_upwards [ae_all_iff.mpr hi] with x hx hz
  ext i
  exact hx i hz

/- For a nonnegative bounded weight, the integral of the squared translation
difference has a minimum at zero. Differentiate its two nonconstant terms. -/
private theorem square_stationary (hg : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg₂ : MemLp g 2 volume) (hφ : MemLp φ ∞ volume) (hn : ∀ x, 0 ≤ φ x)
    (w : V) {a : ℝ} (ha : HasDerivAt (pairing (fun x => u x ^ 2) φ w) a 0) :
    a = 2 * ∫ x, ⟪g x, w⟫ * (u x * φ x) := by
  have ht : MemLp (fun x => u x * φ x) 2 volume := hu.mul hφ
  have hmin : IsLocalMin (fun t => pairing (fun x => u x ^ 2) φ w t -
      2 * pairing u (fun x => u x * φ x) w t) 0 := by
    refine Eventually.of_forall fun t => ?_
    have hv (s : ℝ) : MemLp (fun x => u (x + s • w)) 2 volume :=
      hu.comp_measurePreserving (measurePreserving_add_right volume (s • w))
    have hi (s : ℝ) : Integrable (fun x => u (x + s • w) ^ 2 * φ x) :=
      (hv s).integrable_sq.mul_of_top_left hφ
    have hj (s : ℝ) : Integrable (fun x => 2 * (u (x + s • w) * (u x * φ x))) :=
      ((hv s).integrable_mul ht).const_mul _
    simp only [pairing, ← integral_const_mul, ← integral_sub (hi _) (hj _)]
    refine integral_mono ((hi 0).sub (hj 0)) ((hi t).sub (hj t)) ?_
    intro x
    simp only [zero_smul, add_zero]
    nlinarith only [mul_nonneg (sq_nonneg (u (x + t • w) - u x)) (hn x)]
  have he := hmin.hasDerivAt_eq_zero
    (ha.sub ((pairing_deriv_weak hg hu hg₂ ht w 0).const_mul 2))
  rw [pairing_zero] at he
  exact sub_eq_zero.mp he

private theorem square_pairing_const (u : Density) (w : V) (c : ℝ) :
    HasDerivAt (pairing (fun x => u x ^ 2) (fun _ => c) w) 0 0 := by
  have he : pairing (fun x => u x ^ 2) (fun _ => c) w =
      fun _ => ∫ x, u x ^ 2 * c := funext fun t => pairing_shift _ _ _ t
  rw [he]
  exact hasDerivAt_const _ _

/-- Weak square rule for a square integrable function with square integrable
weak gradient. Adding a constant to the test makes it nonnegative, and the
constant contribution cancels by translation invariance. -/
theorem weak_gradient_square (hg : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg₂ : MemLp g 2 volume) :
    WeakGrad (fun x => u x ^ 2) (fun x => (2 * u x) • g x) := by
  have hi : Integrable (fun x => (2 * u x) • g x) :=
    memLp_one_iff_integrable.mp ((hu.const_mul 2).smul hg₂)
  refine ⟨hu.integrable_sq.locallyIntegrable, hi.locallyIntegrable, ?_⟩
  intro w ψ hψ hs
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hψ.continuous
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hψ' := hψ.continuous.memLp_top_of_hasCompactSupport hs volume
  have hc : MemLp (fun _ : V => C) ∞ volume := memLp_top_const _
  have h₀ := square_stationary hg hu hg₂ hc (fun _ => hC₀) w (square_pairing_const u w C)
  have hp := pairing_deriv_test hu.integrable_sq.locallyIntegrable hψ hs w 0
  simp only [zero_smul, sub_zero] at hp
  have he : pairing (fun x => u x ^ 2) (fun x => ψ x + C) w =
      pairing (fun x => u x ^ 2) ψ w + pairing (fun x => u x ^ 2) (fun _ => C) w := by
    funext t
    have hv : MemLp (fun x => u (x + t • w)) 2 volume :=
      hu.comp_measurePreserving (measurePreserving_add_right volume (t • w))
    simp only [Pi.add_apply, pairing, mul_add]
    exact integral_add (hv.integrable_sq.mul_of_top_left hψ') (hv.integrable_sq.mul_const _)
  have hd := hp.add (square_pairing_const u w C)
  rw [← he, add_zero] at hd
  have h₁ := square_stationary hg hu hg₂ (φ := fun x => ψ x + C)
    (hψ'.add hc) (fun x => by
      have hx := hC x
      rw [Real.norm_eq_abs] at hx
      linarith [(neg_le_abs (ψ x))]) w hd
  have hdir : MemLp (fun x => ⟪g x, w⟫) 2 volume := hg₂.inner_const w
  have hj : Integrable (fun x => ⟪g x, w⟫ * (u x * ψ x)) :=
    hdir.integrable_mul (hu.mul (r := 2) hψ')
  have hk : Integrable (fun x => ⟪g x, w⟫ * (u x * C)) :=
    hdir.integrable_mul (hu.mul (r := 2) hc)
  simp only [mul_add] at h₁
  rw [integral_add hj hk] at h₁
  have hrew (x) : ⟪(2 * u x) • g x, w⟫ * ψ x = 2 * (⟪g x, w⟫ * (u x * ψ x)) := by
    rw [real_inner_smul_left]
    ring
  simp only [hrew, integral_const_mul]
  linarith

variable {f : Density}

theorem sqrt_square_integrable (hf : Normalized f) :
    MemLp (fun x => Real.sqrt (f x)) 2 volume := by
  have hi := density_integrable hf
  rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable]
  exact hi.congr (hf.nonneg.mono fun x hx => (Real.sq_sqrt hx).symm)

theorem root_gradient_zero (hf : Normalized f) (hg : RootGrad f g) :
    ∀ᵐ x, f x = 0 → g x = 0 := by
  filter_upwards [gradient_zero_set hg.1 (sqrt_square_integrable hf) hg.2
    (fun _ => Real.sqrt_nonneg _)] with x hx hz
  exact hx (by rw [hz, Real.sqrt_zero])

theorem density_gradient (hf : Normalized f) (hg : RootGrad f g) :
    WeakGrad f (fun x => (2 * Real.sqrt (f x)) • g x) := by
  have hs := weak_gradient_square hg.1 (sqrt_square_integrable hf) hg.2
  refine ⟨(density_integrable hf).locallyIntegrable, hs.2.1, ?_⟩
  intro w φ hc hk
  rw [hs.2.2 w φ hc hk]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hf.nonneg] with x hx
  rw [Real.sq_sqrt hx]

/-- Both score moments, derived from the weak gradient of the square root. -/
theorem density_score (hf : Normalized f) (hg : RootGrad f g) :
    Score (velocityLaw f) (rootScore f g) := by
  let _ := law_probability hf
  exact (weak_score_of_gradient hf (density_gradient hf hg)).score
    (root_score_square hf hg (root_gradient_zero hf hg)) (law_second hf)

end Fisher.Covariance
