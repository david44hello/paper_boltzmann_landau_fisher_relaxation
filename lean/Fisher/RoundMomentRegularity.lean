-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Sharp
public import Fisher.EvenGrad
public import Fisher.RoundMomentPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.RoundMoment

/-- Local smoothness in ambient neighborhoods suffices for a single
Lipschitz constant with respect to the chordal distance. -/
lemma sphere_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V → E}
    (hg : ∀ x : Sphere, ContDiffAt ℝ 1 g x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Sphere, ‖g x - g y‖ ≤ L * ‖(x : V)-y‖ := by
  have hlocal : LocallyLipschitzOn Sphere g := by
    intro x hx
    obtain ⟨K, t, ht, h⟩ := (hg ⟨x,hx⟩).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  refine ⟨K, K.coe_nonneg, fun x y => ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul _ x.property _ y.property

variable {f : Density} {b : Kernel}

theorem score_lipschitz (hf : PositiveSphere f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Sphere, ‖logGrad f x - logGrad f y‖ ≤ L * ‖(x : V)-y‖ := by
  let g := fun v => Real.log (f v)
  let G := gradient g
  refine sphere_lipschitz (g := fun v => G v - ⟪G v,v⟫ • v) ?_
  intro x
  have h : ContDiffAt ℝ ∞ g (x : V) := (hf.1 x).log (hf.2 x).ne'
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) (x : V) := h.fderiv_right (by simp)
  have hG : ContDiffAt ℝ 1 G (x : V) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp_contDiffAt _ hd
  exact hG.sub ((hG.inner (𝕜 := ℝ) contDiffAt_id).smul contDiffAt_id)

lemma jump_chord_bound (hf : PositiveSphere f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, jumpCost f p ≤ C * ‖(p.2 : V)-p.1‖^2 := by
  obtain ⟨L, hL, hl⟩ := score_lipschitz hf
  obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.continuous_logGrad hf).continuousOn
  obtain ⟨F, hF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.continuous_on_sphere hf).continuousOn
  have hM (x : Sphere) : ‖logGrad f x‖ ≤ M := hm x (mem_univ _)
  have hF' (x : Sphere) : f x ≤ F := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using hF x (mem_univ _))
  let a : Sphere := ⟨Sharp.axis, by simp [Sharp.axis_norm]⟩
  have h₁ := (norm_nonneg _).trans (hM a)
  have h₂ := (hf.2 a).le.trans (hF' a)
  refine ⟨(L^2 + 3*M^2) * F / 2, by positivity, fun p => ?_⟩
  have h : cost p.2 p.1 (logGrad f p.2) (logGrad f p.1) ≤
      (L^2 + 3*M^2) * ‖(p.2 : V)-p.1‖^2 := by
    refine (Sharp.cost_chord _ _ (logGrad f p.2) (logGrad f p.1)
      (sphere_unit _) (sphere_unit _) (tangent_orthogonal _ _) (tangent_orthogonal _ _)).trans ?_
    calc
      _ ≤ (L * ‖(p.2 : V)-p.1‖)^2 + 3 * ‖(p.2 : V)-p.1‖^2 * M * M := by
        gcongr
        · exact hl _ _
        · exact hM _
        · exact hM _
      _ = _ := by ring
  unfold jumpCost
  refine (div_le_div_of_nonneg_right (mul_le_mul h (hF' p.1) (hf.2 _).le
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

lemma hell_chord_bound (hf : PositiveSphere f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, hellCost f p ≤ C * ‖(p.2 : V)-p.1‖^2 := by
  obtain ⟨L, hL, hl⟩ := sphere_lipschitz (g := f) (fun x => (hf.1 x).of_le (by simp))
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Sphere).Nonempty from ⟨⟨Sharp.axis, by simp [Sharp.axis_norm]⟩, mem_univ _⟩)
    (Sharp.continuous_on_sphere hf).continuousOn
  have h := hf.2 a
  refine ⟨L^2 / f a, by positivity, fun p => ?_⟩
  have hs := hl p.2 p.1
  rw [Real.norm_eq_abs] at hs
  have hm : f a ≤ f p.2 + f p.1 :=
    (show f a ≤ f p.2 from ha (mem_univ _)).trans (le_add_of_nonneg_right (hf.2 _).le)
  unfold hellCost
  refine (div_le_div₀ (sq_nonneg _) (sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2)
    h hm).trans_eq ?_
  ring

lemma jump_antipodal (hf : PositiveSphere f) (he : EvenSphere f) (x y : Sphere) :
    jumpCost f (x,-y) = jumpCost f (x,y) := by
  have ht (u v w : V) : transport (-u) v (-w) = transport u v w := by
    simp [transport, inner_neg_left, inner_neg_right]
  change cost (-(y : V)) x (logGrad f (-y)) (logGrad f x) * f x / 2 = _
  rw [sphere_score_odd hf he, cost, ht, norm_neg]
  rfl

lemma hell_antipodal (he : EvenSphere f) (x y : Sphere) :
    hellCost f (x,-y) = hellCost f (x,y) := by
  change (f (-(y : V)) - f x)^2 / (f (-(y : V)) + f x) = _
  rw [he y]
  rfl

/-- An even cost with quadratic decay at coincidence has the same
decay at the opposite pole. -/
theorem both_poles {g : Pair → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : Pair, g p ≤ C * ‖(p.2 : V)-p.1‖^2)
    (he : ∀ x y : Sphere, g (x,-y) = g (x,y)) (p : Pair) :
    g p ≤ 2 * C * (1 - cosine p ^ 2) := by
  rcases le_total 0 (cosine p) with hp | hp
  · have hs := sub_nonneg.mpr (cosine_mem p).2
    refine (h p).trans ?_
    rw [Sharp.chord_eq, Sharp.halfChordSq]
    linarith only [mul_nonneg hC (mul_nonneg hp hs)]
  · have h' := h (p.1,-p.2)
    rw [he, Sharp.chord_eq, Sharp.halfChordSq,
      show cosine (p.1,-p.2) = -cosine p from inner_neg_right _ _] at h'
    have hs : 0 ≤ 1+cosine p := by linarith [(cosine_mem p).1]
    linarith only [h', mul_nonneg hC (mul_nonneg (neg_nonneg.mpr hp) hs)]

lemma integrable_pair_of_chord {g : Pair → ℝ} (hb : AngularKernel b)
    (hm : Measurable (pairCost g b)) (hg : ∀ p, 0 ≤ g p)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, g p ≤ C * ‖(p.2 : V)-p.1‖^2)
    (he : ∀ x y : Sphere, g (x,-y) = g (x,y)) :
    Integrable (pairCost g b) pairMeasure := by
  obtain ⟨C,hC,h⟩ := h
  refine ((radial_integrable hb).const_mul (2*C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  have hk := hb.2.1 _ (cosine_mem p)
  unfold pairCost radial
  rw [Real.norm_of_nonneg (mul_nonneg (hg p) hk), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (both_poles hC h he p) hk

end Fisher.RoundMoment

namespace Fisher.AngularKernel
open RoundMoment

/-- Both jump forms are finite on every smooth positive even density. -/
theorem pairAdmissible {b : Kernel} (hb : AngularKernel b) : PairAdmissible b := by
  intro f hf he
  exact ⟨integrable_pair_of_chord hb (Sharp.measurable_pairCost hf hb.1)
      (jumpCost_nonneg hf) (jump_chord_bound hf) (jump_antipodal hf he),
    integrable_pair_of_chord hb (Sharp.measurable_hellinger hf hb.1)
      (hellCost_nonneg hf) (hell_chord_bound hf) (hell_antipodal he)⟩

end Fisher.AngularKernel
