-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftStatic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open scoped Pointwise

theorem antipode_preserving : MeasurePreserving (fun ξ : Sphere => -ξ) surf surf := by
  have hn : Measurable (fun ξ : Sphere => -ξ) := by fun_prop
  refine ⟨hn, ?_⟩
  ext s hs
  have he : Ioo (0 : ℝ) 1 • ((↑) '' ((fun ξ : Sphere => -ξ) ⁻¹' s) : Set V) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set V)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨-ξ, hξ, rfl⟩, smul_neg _ _⟩
    · rintro ⟨r, hr, _, ⟨ξ, hξ, rfl⟩, hv⟩
      change r • (ξ : V) = -v at hv
      refine ⟨r, hr, _, ⟨-ξ, by simpa using hξ, rfl⟩, ?_⟩
      change r • (-(ξ : V)) = v
      rw [smul_neg, hv, neg_neg]
  rw [Measure.map_apply hn hs, surf, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hn hs), Measure.toSphere_apply' _ hs, he,
    Measure.measure_preimage_neg]

/-- Changing the sign of the outgoing direction identifies both angular
moments of an even product with their symmetrized versions. -/
theorem integral_symm {C : Pair → ℝ} {b : Kernel}
    (he : ∀ p : Pair, C (p.1, -p.2) = C p)
    (hi : Integrable (pairCost C b) pairMeasure) :
    Integrable (pairCost C (symm b)) pairMeasure ∧
    (∫ p, pairCost C (symm b) p ∂pairMeasure) = ∫ p, pairCost C b p ∂pairMeasure := by
  let s := fun p : Pair => (p.1, -p.2)
  have hs : MeasurePreserving s pairMeasure pairMeasure :=
    (MeasurePreserving.id surf).prod antipode_preserving
  let G := pairCost C b
  have hj : Integrable (fun p => G (s p)) pairMeasure := hs.integrable_comp_of_integrable hi
  have ha : (∫ p, G (s p) ∂pairMeasure) = ∫ p, G p ∂pairMeasure := by
    have hm : AEStronglyMeasurable G (pairMeasure.map s) := hs.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← integral_map hs.measurable.aemeasurable hm, hs.map_eq]
  have h : pairCost C (symm b) = fun p => (G p + G (s p)) / 2 := by
    funext p
    have hc : cosine (s p) = - cosine p := inner_neg_right _ _
    have hC : C (s p) = C p := he p
    simp only [G, pairCost, symm, hc, hC]
    ring
  rw [h]
  refine ⟨(hi.add hj).div_const _, ?_⟩
  change (∫ p, (G p + G (s p)) / 2 ∂pairMeasure) = ∫ p, G p ∂pairMeasure
  rw [integral_div, integral_add hi hj, ha]
  ring

theorem cutoff_convergence {C : Pair → ℝ} {b : Kernel}
    (hb : AngularKernel b) (hc : Continuous C) (hn : ∀ p, 0 ≤ C p)
    (he : ∀ p : Pair, C (p.1, -p.2) = C p)
    (hi : Integrable (pairCost C b) pairMeasure) :
    (∀ n, (∫ p, pairCost C (boundedSymm b n) p ∂pairMeasure) ≤
      ∫ p, pairCost C b p ∂pairMeasure) ∧
    Tendsto (fun n => ∫ p, pairCost C (boundedSymm b n) p ∂pairMeasure)
      atTop (𝓝 (∫ p, pairCost C b p ∂pairMeasure)) := by
  obtain ⟨his, hes⟩ := integral_symm he hi
  have hle (n : ℕ) (p : Pair) :
      pairCost C (boundedSymm b n) p ≤ pairCost C (symm b) p :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hn p)
  rw [← hes]
  refine ⟨fun n => integral_mono (integrable_cutoff hb n hc) his (hle n),
    tendsto_integral_of_dominated_convergence (pairCost C (symm b))
      (fun n => (integrable_cutoff hb n hc).aestronglyMeasurable) his ?_ ?_⟩
  · intro n
    filter_upwards with p
    rw [pairCost, Real.norm_of_nonneg (mul_nonneg (hn p) (cutoff_nonneg hb n p))]
    exact hle n p
  · filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (symm b (cosine p)))] with n hn'
    simp only [pairCost, boundedSymm, min_eq_left hn']

theorem fiber_jump_even {g : Density} (hg : Differentiable ℝ g) (hp : ∀ v, 0 < g v)
    (x : V × ℝ) (p : Pair) :
    jumpCost (fiber g x) (p.1, -p.2) = jumpCost (fiber g x) p := by
  let F := fiber g x
  have hu (ξ : Sphere) : gradient (logD F) (- (ξ : V)) = -gradient (logD F) ξ := by
    dsimp only [F]
    rw [gradient_log_fiber hg hp, gradient_log_fiber hg hp,
      smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← smul_neg, neg_sub]
  have hL (ξ : Sphere) : logGrad F (-ξ) = -logGrad F ξ := by
    change tanProj (-(ξ : V)) (gradient (logD F) (- (ξ : V))) =
      -tanProj (ξ : V) (gradient (logD F) ξ)
    rw [tanProj, tanProj, hu, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
    abel
  have hR (ξ : Sphere) : rotationScore F (-ξ) = rotationScore F ξ := by
    rw [rotationScore, rotationScore, hL]
    change WithLp.toLp 2 (crossProduct (WithLp.ofLp (-(ξ : V))) _) = _
    simp
  change cost (-p.2 : Sphere) p.1 (logGrad F (-p.2)) (logGrad F p.1) * F p.1 / 2 =
    cost p.2 p.1 (logGrad F p.2) (logGrad F p.1) * F p.1 / 2
  rw [← rotation_cost, ← rotation_cost, hR]

theorem fiber_cutoff {b : Kernel} {L : ℝ} (hb : AngularKernel b) (hc : Certified b L)
    {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) (γ : ℝ) (x : V × ℝ) :
    (∀ n, jumpH (boundedSymm b n) (fiber g x) ≤ jumpH b (fiber g x)) ∧
    Tendsto (fun n => boltzmannDefect (boundedSymm b n) γ (fiber g x)) atTop
      (𝓝 (boltzmannDefect b γ (fiber g x))) := by
  have hF := fiber_positive hg hp x
  have hi := (hc _ hF (fiber_even _ _)).1
  have h := (sphere_integrable hF).2.2
  have hh (p : Pair) : hellCost (fiber g x) (p.1, -p.2) = hellCost (fiber g x) p := by
    have he : fiber g x ((-p.2 : Sphere) : V) = fiber g x p.2 := fiber_even g x p.2
    simp only [hellCost, he]
  have hk := cutoff_convergence hb h.1 (jumpCost_nonneg hF)
    (fiber_jump_even (hg.differentiable (by simp)) hp x) hi.curvature
  have hl := cutoff_convergence hb h.2 (hellCost_nonneg hF) hh hi.hellinger
  exact ⟨hl.1, (tendsto_const_nhds.mul hk.2).sub (tendsto_const_nhds.mul hl.2)⟩

end Fisher.BoltzLift
