-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.HolderLiftBoltzmann
public import Fisher.Regular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open WithLp

/-- The sharp radial loss. The variables s and t are logarithmic derivatives
with respect to log radius on the incoming and outgoing rays. -/
theorem radial_completion {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (γ s t : ℝ) :
    -(γ ^ 2 / 2) * ((v - u) ^ 2 / (v + u)) ≤
      (v + u) / 2 * (t - s) ^ 2 + γ * (t - s) * (v - u) := by
  have h : 0 < v + u := by positivity
  field_simp
  nlinarith only [sq_nonneg ((v + u) * (t - s) + γ * (v - u))]

/-- Derivative of the log product under translations of the center. -/
def centerScore (g : Density) (x : V × ℝ) (ξ : Sphere) : V :=
  let z := Holder.velocityPair x.1 x.2 ξ
  gradient (logD g) z.1 + gradient (logD g) z.2

def dilationScore (F : Density) (ξ : Sphere) : ℝ :=
  ⟪gradient (logD F) ξ, (ξ : V)⟫

/-- Simultaneous infinitesimal rotations preserve the scattering angle. -/
def rotationScore (F : Density) (ξ : Sphere) : V :=
  toLp 2 (crossProduct (ofLp (ξ : V)) (ofLp (logGrad F ξ)))

private theorem cross_inner (a b c d : V) :
    ⟪toLp 2 (crossProduct (ofLp a) (ofLp b)),
      toLp 2 (crossProduct (ofLp c) (ofLp d))⟫ =
      ⟪a,c⟫ * ⟪b,d⟫ - ⟪a,d⟫ * ⟪b,c⟫ := by
  have dot (u v : V) : dotProduct (ofLp u) (ofLp v) = ⟪v,u⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, cross_dot_cross,
    dot, dot, dot, dot]
  ring

theorem rotation_cost (F : Density) (ξ σ : Sphere) :
    ‖rotationScore F σ - rotationScore F ξ‖ ^ 2 =
      cost σ ξ (logGrad F σ) (logGrad F ξ) := by
  have hn (x : Sphere) : ‖rotationScore F x‖ ^ 2 = ‖logGrad F x‖ ^ 2 := by
    have hz : ⟪logGrad F x, (x : V)⟫ = 0 := tangent_orthogonal _ _
    rw [← real_inner_self_eq_norm_sq, rotationScore, cross_inner,
      real_inner_self_eq_norm_sq, sphere_unit, hz, real_inner_self_eq_norm_sq]
    ring
  rw [norm_sub_sq_real, hn, hn, rotationScore, rotationScore, cross_inner,
    cost, transport, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (logGrad F σ) (logGrad F ξ), real_inner_comm (σ : V) (logGrad F ξ),
    real_inner_comm (logGrad F σ) (ξ : V)]
  ring

/-- Negative first variation in the direction of a gain minus loss.
Here u and v are density values and s and t are their logarithmic gradients. -/
def variation (u v : ℝ) (s t : V) : ℝ :=
  ‖s‖ ^ 2 * (v - u) - 2 * ⟪s, v • t - u • s⟫

def radialVariation (γ u v s t : ℝ) : ℝ :=
  s ^ 2 * (v - u) - 2 * s * (v * t - u * s + γ * (v - u))

/-- Differential form of the cutoff pairing. The common radial multiplier
and Jacobian are accounted for in the polar integral. -/
def differential (γ : ℝ) (g : Density) (x : V × ℝ) (p : Pair) : ℝ :=
  let F := fiber g x
  let u := F p.1
  let v := F p.2
  x.2 ^ 2 / 4 * variation u v (centerScore g x p.1) (centerScore g x p.2) +
    radialVariation γ u v (dilationScore F p.1) (dilationScore F p.2) +
    variation u v (rotationScore F p.1) (rotationScore F p.2)

theorem variation_swap (u v : ℝ) (s t : V) :
    variation u v s t + variation v u t s = (v + u) * ‖t - s‖ ^ 2 := by
  simp only [variation, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm s t]
  ring

theorem differential_bound {g : Density} (hp : ∀ v, 0 < g v)
    (γ : ℝ) (x : V × ℝ) (p : Pair) :
    let F := fiber g x
    jumpCost F p + jumpCost F p.swap - γ ^ 2 / 2 * hellCost F p ≤
      (differential γ g x p + differential γ g x p.swap) / 2 := by
  let F := fiber g x
  have hF (w : V) : 0 < F w := mul_pos (hp _) (hp _)
  have hr := radial_completion (hF p.1) (hF p.2) γ (dilationScore F p.1) (dilationScore F p.2)
  have hc := mul_nonneg (mul_nonneg (sq_nonneg x.2) (add_pos (hF p.2) (hF p.1)).le)
    (sq_nonneg ‖centerScore g x p.2 - centerScore g x p.1‖)
  have hm := variation_swap (F p.1) (F p.2) (centerScore g x p.1) (centerScore g x p.2)
  have ha := variation_swap (F p.1) (F p.2) (rotationScore F p.1) (rotationScore F p.2)
  simp only [differential, Prod.fst_swap, Prod.snd_swap, jumpCost, hellCost,
    ← rotation_cost, norm_sub_rev (rotationScore _ p.1), radialVariation]
  dsimp [F] at hr hc hm ha
  linarith only [hr, hc, ha, congrArg (fun y : ℝ => x.2 ^ 2 * y) hm]

theorem defect_nonneg {b : Kernel} {γ L : ℝ} {F : Density} (hb : AngularKernel b)
    (hL : γ ^ 2 / 4 ≤ L) (hc : Certified b L) (hp : PositiveSphere F) (he : EvenSphere F) :
    0 ≤ boltzmannDefect b γ F := by
  have hh : 0 ≤ jumpH b F :=
    integral_nonneg fun p => mul_nonneg (hellCost_nonneg hp p) (hb.2.1 _ (cosine_mem p))
  unfold boltzmannDefect
  linarith only [(hc F hp he).2, mul_le_mul_of_nonneg_right hL hh]

theorem cutoff_nonneg {b : Kernel} (hb : AngularKernel b) (n : ℕ) (p : Pair) :
    0 ≤ boundedSymm b n (cosine p) := by
  have hp := cosine_mem p
  have hn : -cosine p ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2, neg_le.mp hp.1⟩
  exact le_min (div_nonneg (add_nonneg (hb.2.1 _ hp) (hb.2.1 _ hn)) (by norm_num))
    (Nat.cast_nonneg _)

theorem measurable_cutoff {b : Kernel} (hb : AngularKernel b) (n : ℕ) :
    Measurable (boundedSymm b n) :=
  ((hb.1.add (hb.1.comp measurable_neg)).div_const _).min measurable_const

theorem integrable_cutoff {b : Kernel} (hb : AngularKernel b) (n : ℕ)
    {C : Pair → ℝ} (hC : Continuous C) :
    Integrable (pairCost C (boundedSymm b n)) pairMeasure := by
  have hi : Integrable C (surf.prod surf) :=
    hC.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : Measurable cosine := by unfold cosine; fun_prop
  exact hi.mul_bdd ((measurable_cutoff hb n).comp hm).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (cutoff_nonneg hb n p)]
      exact min_le_right _ (n : ℝ))

private theorem continuous_score {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) :
    Continuous (gradient (logD g)) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    ((hg.log (fun v => (hp v).ne')).continuous_fderiv (by simp))

theorem continuous_differential {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    (γ : ℝ) (x : V × ℝ) : Continuous (differential γ g x) := by
  have hF := fiber_smooth hg x
  have hU := continuous_score hg hp
  have hG := continuous_score hF (fun _ => mul_pos (hp _) (hp _))
  have hm : Continuous (centerScore g x) := by
    unfold centerScore Holder.velocityPair
    fun_prop
  have hd : Continuous (dilationScore (fiber g x)) := by
    unfold dilationScore
    fun_prop
  have hR : Continuous (rotationScore (fiber g x)) := by
    have hl := positiveSphere_gradient (fiber_positive hg hp x)
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun w : Sphere => crossProduct (ofLp (w : V)) (ofLp (logGrad (fiber g x) w)))
    apply continuous_pi
    intro i
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have hv : Continuous (fun a : Sphere => fiber g x a) := hF.continuous.comp continuous_subtypeVal
  have aux (v : Sphere → ℝ) (W R : Sphere → V) (S : Sphere → ℝ)
      (iv : Continuous v) (iw : Continuous W) (ir : Continuous R) (is : Continuous S) :
      Continuous (fun p : Pair =>
        x.2 ^ 2 / 4 * variation (v p.1) (v p.2) (W p.1) (W p.2) +
        radialVariation γ (v p.1) (v p.2) (S p.1) (S p.2) +
        variation (v p.1) (v p.2) (R p.1) (R p.2)) := by
    clear hv
    unfold variation radialVariation
    fun_prop
  exact aux _ _ _ _ hv hm hR hd

/-- The signed cutoff production at fixed center and radius. -/
def production (b : Kernel) (γ : ℝ) (g : Density) (x : V × ℝ) : ℝ :=
  ∫ p, pairCost (differential γ g x) b p ∂pairMeasure

theorem cutoff_bound {g : Density} (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    {b : Kernel} (hb : AngularKernel b) (n : ℕ) (γ : ℝ) (x : V × ℝ) :
    boltzmannDefect (boundedSymm b n) γ (fiber g x) ≤
      production (boundedSymm b n) γ g x := by
  let k := boundedSymm b n
  let F := fiber g x
  let K := pairCost (jumpCost F) k
  let H := pairCost (hellCost F) k
  let D := pairCost (differential γ g x) k
  have hc := sphere_integrable (fiber_positive hg hp x)
  have hi : Integrable K (surf.prod surf) := integrable_cutoff hb n hc.2.2.1
  have hj : Integrable H (surf.prod surf) := integrable_cutoff hb n hc.2.2.2
  have hd : Integrable D (surf.prod surf) :=
    integrable_cutoff hb n (continuous_differential hg hp γ x)
  have he : ∀ p : Pair, K p + K p.swap - γ ^ 2 / 2 * H p ≤ (D p + D p.swap) / 2 := by
    intro p
    have hs : cosine p.swap = cosine p := real_inner_comm _ _
    dsimp only [K, H, D, pairCost]
    rw [hs]
    convert mul_le_mul_of_nonneg_right (differential_bound hp γ x p) (cutoff_nonneg hb n p)
      using 1 <;> dsimp [F, k] <;> ring
  have hi' : Integrable (fun p : Pair => K p.swap) (surf.prod surf) := hi.swap
  have hd' : Integrable (fun p : Pair => D p.swap) (surf.prod surf) := hd.swap
  have hr := integral_mono ((hi.add hi').sub (hj.const_mul (γ ^ 2 / 2)))
    ((hd.add hd').div_const 2) he
  simp only [Pi.sub_apply, Pi.add_apply] at hr
  rw [integral_sub (show Integrable (fun p : Pair => K p + K p.swap) _ from hi.add hi') (hj.const_mul _), integral_add hi hi', integral_const_mul,
    integral_div, integral_add hd hd', integral_prod_swap K, integral_prod_swap D] at hr
  change 2 * (∫ p, K p ∂surf.prod surf) - γ ^ 2 / 2 * (∫ p, H p ∂surf.prod surf) ≤
    ∫ p, D p ∂surf.prod surf
  linarith only [hr]

end Fisher.BoltzLift
