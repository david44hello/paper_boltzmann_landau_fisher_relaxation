-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeSymm
public import Fisher.RepresentativeProjection
public import Fisher.RepresentativeReflection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

/-- The diagonal in the velocity integral is null, and off the diagonal the relative
direction is a unit vector. -/
theorem angle_quasiMeasurePreserving (v : V) :
    QuasiMeasurePreserving (fun p : V × Sphere => angle v p.1 p.2)
      ((volume : Measure V).prod surf) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hm : Measurable (fun p : V × Sphere => angle v p.1 p.2) := by
    unfold angle normal
    fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hz => ?_⟩
  rw [Measure.map_apply hm hN, Measure.prod_apply (hm hN)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.ae_ne volume v] with w hw
  have he : ‖normal (v - w)‖ = 1 := by
    rw [normal, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm))]
  exact (projection_quasiMeasurePreserving _ he).preimage_null hz

theorem jump_exchange (f : Density) (v w : V) (σ : Sphere) :
    jump f v w (-σ) = jump f v w σ := by
  simp only [jump, neg_neg, mul_comm (f (post v w (-σ)))]

variable {b d : Kernel}

/-- Direct exchange of the post-collisional velocities when the integral is absolute.
This uses the product of two copies of the same density in the gain term. -/
theorem boltzIntegrand_symm {γ : ℝ} {f : Density} {v : V}
    (hi : Integrable (boltzIntegrand γ b f v) ((volume : Measure V).prod surf)) :
    Integrable (boltzIntegrand γ (symm b) f v) ((volume : Measure V).prod surf) ∧
    (∫ p, boltzIntegrand γ (symm b) f v p ∂(volume.prod surf)) =
      ∫ p, boltzIntegrand γ b f v p ∂(volume.prod surf) := by
  let R := (Homeomorph.refl V).prodCongr (Homeomorph.neg Sphere)
  let μ := (volume : Measure V).prod surf
  have hr : MeasurePreserving R μ μ := (MeasurePreserving.id volume).prod surf_neg
  let F := boltzIntegrand γ b f v
  have hi' : Integrable (fun p => F (R p)) μ := hr.integrable_comp_of_integrable hi
  have he : boltzIntegrand γ (symm b) f v = fun p => (F p + F (R p)) / 2 := by
    funext p
    change _ = (F p + F (p.1, -p.2)) / 2
    have ha : angle v p.1 (-p.2) = -angle v p.1 p.2 := inner_neg_right _ _
    simp only [F, boltzIntegrand, jump_exchange, ha, symm]
    ring
  rw [he]
  refine ⟨(hi.add hi').div_const 2, ?_⟩
  change (∫ p, (F p + F (R p)) / 2 ∂μ) = ∫ p, F p ∂μ
  have hF : Integrable F μ := hi
  rw [integral_div, integral_add hF hi', hr.integral_comp R.measurableEmbedding F]
  ring

theorem SameSymm.boltzIntegral (h : SameSymm b d) {γ : ℝ} {f : Density} {v : V}
    (hb : Integrable (boltzIntegrand γ b f v) ((volume : Measure V).prod surf))
    (hd : Integrable (boltzIntegrand γ d f v) ((volume : Measure V).prod surf)) :
    (∫ p, boltzIntegrand γ b f v p ∂(volume.prod surf)) =
      ∫ p, boltzIntegrand γ d f v p ∂(volume.prod surf) := by
  rw [← (boltzIntegrand_symm hb).2, ← (boltzIntegrand_symm hd).2]
  apply integral_congr_ae
  filter_upwards [(angle_quasiMeasurePreserving v).ae_eq_comp h] with p hp
  exact congrArg (jump f v p.1 p.2 * ‖v - p.1‖ ^ γ * ·) hp

theorem SameSymm.cutoff (h : SameSymm b d) (γ : ℝ) (f : Density) (v : V) (n : ℕ) :
    boltzIntegrand γ (boundedSymm b n) f v =ᵐ[(volume : Measure V).prod surf]
      boltzIntegrand γ (boundedSymm d n) f v := by
  filter_upwards [(angle_quasiMeasurePreserving v).ae_eq_comp h] with p hp
  change symm b (angle v p.1 p.2) = symm d (angle v p.1 p.2) at hp
  simp only [boltzIntegrand, boundedSymm, hp]

/-- Equivalence of the full nonlinear equations, including integrability at every cutoff. -/
theorem SameSymm.boltzmannAt (h : SameSymm b d) (γ : ℝ) (f : Density) (v : V) (rhs : ℝ) :
    BoltzmannAt γ b f v rhs ↔ BoltzmannAt γ d f v rhs := by
  unfold BoltzmannAt
  dsimp only
  simp_rw [fun n => integrable_congr (h.cutoff γ f v n),
    fun n => integral_congr_ae (h.cutoff γ f v n)]

theorem SameSymm.classical (h : SameSymm b d) (γ T : ℝ) (f : Flow) :
    Classical (.boltzmann b) γ T f ↔ Classical (.boltzmann d) γ T f := by
  constructor
  · intro H
    refine ⟨H.positive, H.smooth, H.mass, H.continuous, fun t ht v => ?_⟩
    obtain ⟨r, hr, hq⟩ := H.pde t ht v
    exact ⟨r, hr, (h.boltzmannAt γ (f t) v r).mp hq⟩
  · intro H
    refine ⟨H.positive, H.smooth, H.mass, H.continuous, fun t ht v => ?_⟩
    obtain ⟨r, hr, hq⟩ := H.pde t ht v
    exact ⟨r, hr, (h.boltzmannAt γ (f t) v r).mpr hq⟩

end Fisher.Representative
