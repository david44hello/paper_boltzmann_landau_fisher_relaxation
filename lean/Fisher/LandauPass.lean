-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauPassParts
public import Fisher.WeakLandauStrips

@[expose] public section

/-!
# Passage to the weak Landau collision pairing

Integration by parts transfers the velocity derivatives from each smooth
approximant to the test. Tangency eliminates derivatives of the radial
cutoff. The remaining divergence vanishes quadratically at the diagonal,
which permits passage to the limit under a uniform L³ bound.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.LandauPass
open Fisher.LandauTail Fisher.LandauMoment

open Fisher.Sobolev

variable {ψ f : Density} {γ B C : ℝ} {F : ℕ → Density} {A : ℕ → V → V} {G : V → V}

/-- Strong mass convergence and a uniform L³ bound suffice to pass from
the classical flux to the weak collision functional. The potential
exponent may also vary along the sequence. -/
theorem collision_limit_l3 {γₙ : ℕ → ℝ} (h : Test ψ B)
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3:ℝ) 0) (ht : Tendsto γₙ atTop (𝓝 γ))
    (hn : ∀ᶠ n in atTop, Rapid (F n) ∧ Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand ψ γ f) pairs ∧
      (∀ᶠ n in atTop, Integrable (weakTerm ψ (γₙ n) (F n)) pairs) ∧
      Tendsto (fun n => collision ψ (γₙ n) (F n)) atTop (𝓝 (roughCollision ψ γ f)) := by
  obtain ⟨hi, hi', hm⟩ := rough_limit h hγ ht hf (hn.mono fun _ h => h.2) hl
  refine ⟨hi, ?_, hm.congr' ?_⟩
  · filter_upwards [hn, hγ] with n hs he
    exact (weak_integral h hs.1 he.1).1
  · filter_upwards [hn, hγ, hi'] with n hs he hj
    exact (collision_eq_rough h he hs.1 hj).symm

/-- Passage from the smooth weak pairing under a positive-time Fisher
bound. The limiting density need only be normalized. -/
theorem collision_limit (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hn : ∀ᶠ n in atTop, Rapid (F n) ∧ Normalized (F n) ∧ RootGrad (F n) (A n))
    (hb : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand ψ γ f) pairs ∧
      (∀ᶠ n in atTop, Integrable (weakTerm ψ γ (F n)) pairs) ∧
      Tendsto (fun n => collision ψ γ (F n)) atTop (𝓝 (roughCollision ψ γ f)) := by
  refine collision_limit_l3 (γₙ := fun _ => γ)
    (C := (1/4:ℝ) * sobolevConstant ^ 2 * (3 + C))
    h (.of_forall fun _ => hγ) tendsto_const_nhds ?_ hf hl
  filter_upwards [hn, hb] with n hs hc
  obtain ⟨hi, hi'⟩ := RoughInfo.l3_estimate hs.2.1 hs.2.2
  exact ⟨hs.1, hs.2.1, hi, hi'.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by positivity))⟩

/-- Scalar convergence for smooth compactly supported velocity tests. -/
theorem collision_tendsto (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hn : ∀ᶠ n in atTop, Rapid (F n) ∧ Normalized (F n) ∧ RootGrad (F n) (A n))
    (hb : ∀ᶠ n in atTop, relativeInfo (F n) (A n) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => collision ψ γ (F n)) atTop (𝓝 (roughCollision ψ γ f)) :=
  (collision_limit (h4_test hs hc) hγ hn hb hf hl).2.2

variable {T t : ℝ}

/-- Spatial decay on a positive strip gives the rapid envelope also
at the upper endpoint, where the equation uses a left derivative. -/
lemma rapid_at {U : Flow} (hc : Classical .landau γ T U)
    (hd : ∀ k ≤ 1, DecayOnStrips T U k) (ht : t ∈ Ioc 0 T) :
    Rapid (U t) := by
  have hp := hc.positive t ht
  have hs := hc.smooth t ht
  have hn (v : V) : 0 ≤ envelope (U t) v :=
    add_nonneg (hp v).le (norm_nonneg _)
  have hw (p : ℝ) : ∃ C : ℝ, ∀ v, W (envelope (U t)) p v ≤ C := by
    obtain ⟨q,hq⟩ := exists_nat_ge p
    obtain ⟨a,_,ha⟩ := WeakLandau.derivative_weight q ht.1 le_rfl ht.2 (hd 0 (by norm_num))
    obtain ⟨b,_,hb⟩ := WeakLandau.derivative_weight q ht.1 le_rfl ht.2 (hd 1 le_rfl)
    refine ⟨a+b, fun v => (W_mono hn hq v).trans ?_⟩
    have hx := ha t ⟨le_rfl,le_rfl⟩ v
    have hy := hb t ⟨le_rfl,le_rfl⟩ v
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hp v).le] at hx
    rw [norm_iteratedFDeriv_one] at hy
    rw [W, Real.rpow_natCast, envelope, norm_grad, mul_add]
    exact add_le_add hx hy
  refine ⟨hp, hs.differentiable (by simp), fun p => ?_, hw⟩
  obtain ⟨C,hC⟩ := hw (p+2)
  have hm : Measurable (envelope (U t)) :=
    hs.continuous.measurable.add (gradient_measurable _).norm
  refine (reciprocal_integrable C).mono' (W_measurable hm p).aestronglyMeasurable
    (.of_forall fun v => ?_)
  have hv := s_pos v
  rw [W, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (hn v)),
    le_div_iff₀ (by positivity)]
  have h := hC v
  rw [W, Real.rpow_add hv, Real.rpow_two] at h
  exact (mul_right_comm _ _ _).trans_le h

/-- Fixed positive time passage for classical approximants, with no
separate hypotheses on the integrability of their flux or gradients.
Only spatial decay through order two is needed. -/
theorem classical_limit {U : ℕ → Flow} (h : Test ψ B)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (ht : t ∈ Ioc 0 T)
    (hn : ∀ᶠ n in atTop, Classical .landau γ T (U n) ∧
      (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧ Normalized (U n t))
    (hb : ∀ᶠ n in atTop, smoothInfo (U n t) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (U n t - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand ψ γ f) pairs ∧
      (∀ᶠ n in atTop, Integrable (weakTerm ψ γ (U n t)) pairs) ∧
      Tendsto (fun n => collision ψ γ (U n t)) atTop (𝓝 (roughCollision ψ γ f)) := by
  refine collision_limit (F := fun n => U n t) (A := fun n => gradient (root (U n t)))
    h hγ ?_ hb hf hl
  filter_upwards [hn] with n hj
  obtain ⟨hc,hd,hN⟩ := hj
  exact ⟨rapid_at hc (fun k hk => hd k (by omega)) ht, hN,
    WeakLandau.smooth_rootGrad (hc.smooth t ht) (hc.positive t ht)
      (WeakLandau.root_gradient_mem hc hd ht)⟩

/-- Symmetric Hessian and drift form. Differentiation of the tangential
field in three dimensions produces the first-order drift term. -/
def symmetricIntegrand (ψ : Density) (γ : ℝ) (f : Density) (p : V × V) : ℝ :=
  let z := p.1 - p.2
  let D := gradient ψ
  (1/2 : ℝ) * ‖z‖^γ *
    (‖z‖^2 * (divV D p.1 + divV D p.2) -
      ⟪fderiv ℝ D p.1 z + fderiv ℝ D p.2 z, z⟫ -
      4 * ⟪D p.1 - D p.2, z⟫) * f p.1 * f p.2

lemma symmetric_eq_average (h : Test ψ B) (γ : ℝ) (f : Density) (p : V × V) :
    symmetricIntegrand ψ γ f p =
      (1/2 : ℝ) * (integrand ψ γ f p + integrand ψ γ f p.swap) := by
  rcases p with ⟨v,w⟩
  simp only [symmetricIntegrand, integrand, Prod.swap_prod_mk, increment_formula h]
  rw [norm_sub_rev w v, ← neg_sub v w, ← neg_sub (gradient ψ v) (gradient ψ w),
    map_neg, inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, inner_add_left]
  ring

/-- The density-only collision functional equals the absolutely
integrable symmetric expression even at γ = −3. -/
theorem rough_symmetric (h : Test ψ B) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hf : Normalized f) (hg : RootGrad f G) :
    Integrable (symmetricIntegrand ψ γ f) pairs ∧
      roughCollision ψ γ f = ∫ p, symmetricIntegrand ψ γ f p ∂pairs := by
  have hi := integrable_of_l3 h hγ hf (RoughInfo.l3_estimate hf hg).1
  have hj : Integrable (fun p : V × V => integrand ψ γ f p.swap) pairs := hi.swap
  rw [show symmetricIntegrand ψ γ f = fun p : V × V =>
      (1/2 : ℝ) * (integrand ψ γ f p + integrand ψ γ f p.swap) from
        funext (symmetric_eq_average h γ f)]
  refine ⟨(hi.add hj).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi hj, integral_prod_swap, roughCollision]
  ring

end Fisher.LandauPass
