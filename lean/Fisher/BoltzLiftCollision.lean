-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftAzimuth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open Holder

theorem jump_bound {g : Density} {C : ℝ} (h : SpatialBounds g C) (hg : ContDiff ℝ ∞ g)
    (x : V × ℝ) (hr : 0 < x.2) (ξ σ : Sphere) :
    |fiber g x σ - fiber g x ξ| ≤ 6 * chordBound C x := by
  have aux (τ : Sphere) (hc : 0 ≤ cosine (ξ, τ)) :
      |fiber g x τ - fiber g x ξ| ≤ 6 * chordBound C x := by
    have hn := norm_sub_le (τ : V) (ξ : V)
    rw [sphere_unit, sphere_unit] at hn
    have h' := mul_le_mul_of_nonneg_left hn (chord_nonneg C x)
    linarith only [chord_jump h hg x hr ξ τ hc, h']
  by_cases hc : 0 ≤ cosine (ξ, σ)
  · exact aux σ hc
  have he : cosine (ξ, -σ) = -cosine (ξ, σ) := inner_neg_right _ _
  have h' := aux (-σ) (by rw [he]; linarith)
  rwa [show fiber g x ((-σ : Sphere) : V) = fiber g x σ from fiber_even g x σ] at h'

def incoming (v w : V) (h : v ≠ w) : Sphere :=
  ⟨normal (v - w), by
    rw [mem_sphere_zero_iff_norm, normal, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]⟩

theorem collision_coords (v w : V) (hne : v ≠ w) :
    let x := centerRadius (v, w)
    velocityPair x.1 x.2 (incoming v w hne) = (v, w) := by
  have h : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have he : (‖v-w‖ / 2) • normal (v-w) = (1/2 : ℝ) • (v-w) := by
    rw [normal, smul_smul, show ‖v - w‖ / 2 * ‖v - w‖⁻¹ = 1 / 2 by field_simp]
  dsimp only [velocityPair, centerRadius, incoming]
  rw [he]
  exact Prod.ext (by dsimp; module) (by dsimp; module)

theorem collision_jump (b : Kernel) (γ : ℝ) (g : Density) (v w : V) (hne : v ≠ w) (σ : Sphere) :
    boltzIntegrand γ b g v (w, σ) = ‖v-w‖ ^ γ *
      angularJump b (fiber g (centerRadius (v, w))) (incoming v w hne) σ := by
  let x := centerRadius (v,w)
  let ξ := incoming v w hne
  have he : fiber g x ξ = g v * g w := by
    change g (velocityPair x.1 x.2 ξ).1 * g (velocityPair x.1 x.2 ξ).2 = _
    rw [show velocityPair x.1 x.2 ξ = (v,w) from collision_coords v w hne]
  have hp : post v w (-σ) = x.1 - (x.2 / 2) • (σ : V) := by
    change x.1 + (x.2 / 2) • (-(σ : V)) = _
    rw [smul_neg, sub_eq_add_neg]
  change (g (x.1 + (x.2 / 2) • (σ : V)) * g (post v w (-σ)) - g v * g w) *
      ‖v-w‖ ^ γ * b (cosine (ξ, σ)) = ‖v-w‖ ^ γ * angularJump b (fiber g x) ξ σ
  rw [hp, angularJump, he]
  dsimp only [fiber]
  ring

theorem chord_weight {γ : ℝ} (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (C : ℝ)
    (v w : V) (hne : v ≠ w) :
    ‖v-w‖ ^ γ * chordBound C (centerRadius (v,w)) ≤
      4 ^ 7 * C ^ 2 * tail v * relativeWeight (v - w) := by
  have h := target_weight (p := γ + 2) (by linarith) (by linarith) v w hne
  rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), Real.rpow_two] at h
  change ‖v-w‖ ^ γ * (‖v-w‖ ^ 2 * (4 ^ 6 * C ^ 2 * envelope (centerRadius (v,w)))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg C)]

theorem collision_measurable {b : Kernel} (hb : Measurable b) (γ : ℝ) {g : Density}
    (hg : Continuous g) (v : V) : Measurable (boltzIntegrand γ b g v) := by
  have hj : Continuous (fun p : V × Sphere => jump g v p.1 p.2) := by
    exact ((hg.comp (f := fun p : V × Sphere => post v p.1 p.2) (by unfold post; fun_prop)).mul
      (hg.comp (f := fun p : V × Sphere => post v p.1 (-p.2)) (by unfold post; fun_prop))).sub
        (continuous_const.mul (hg.comp continuous_fst))
  have ha : Measurable (fun p : V × Sphere => angle v p.1 p.2) := by
    unfold angle normal
    fun_prop
  exact (hj.measurable.mul ((measurable_const.sub measurable_fst).norm.pow_const _)).mul
    (hb.comp ha)

theorem cutoff_absolute {b : Kernel} {γ C : ℝ} {g : Density} (hb : AngularKernel b)
    (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (hg : ContDiff ℝ ∞ g) (h : SpatialBounds g C)
    (k : ℕ) (v w : V) (hne : v ≠ w) (σ : Sphere) :
    ‖boltzIntegrand γ (boundedSymm b k) g v (w, σ)‖ ≤
      6 * k * (4 ^ 7 * C ^ 2) * tail v * relativeWeight (v - w) := by
  let x := centerRadius (v,w)
  let ξ := incoming v w hne
  have hr : 0 < x.2 := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hJ := jump_bound h hg x hr ξ σ
  have hk : boundedSymm b k (cosine (ξ, σ)) ≤ k := min_le_right _ _
  have hm := mul_le_mul hJ hk (cutoff_nonneg hb k _) ((abs_nonneg _).trans hJ)
  have hn := Real.rpow_nonneg (norm_nonneg (v-w)) γ
  rw [collision_jump _ _ _ _ _ hne, angularJump, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hn, abs_mul, abs_of_nonneg (cutoff_nonneg hb k _)]
  refine (mul_le_mul_of_nonneg_left hm hn).trans ?_
  dsimp [x]
  linarith only [mul_le_mul_of_nonneg_left (chord_weight hγ hγ' C v w hne) (Nat.cast_nonneg k)]

theorem cutoff_finite {b : Kernel} {γ C : ℝ} {g : Density} (hb : AngularKernel b)
    (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (hg : ContDiff ℝ ∞ g) (h : SpatialBounds g C)
    (k : ℕ) (v : V) :
    Integrable (boltzIntegrand γ (boundedSymm b k) g v) collisionMeasure := by
  have hi := ((relativeWeight_integrable.comp_sub_left v).const_mul
    (6 * k * (4 ^ 7 * C ^ 2) * tail v)).comp_fst surf
  refine hi.mono' (collision_measurable (measurable_cutoff hb k) γ hg.continuous v).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne v)] with p hp
  exact cutoff_absolute hb hγ hγ' hg h k v p.1 hp.symm p.2

def collisionEnvelope (b : Kernel) (C : ℝ) (v : V) : ℝ :=
  3 * B₂ b * (4 ^ 7 * C ^ 2) * tail v * (∫ z, relativeWeight z)

theorem envelope_integrable (b : Kernel) (C : ℝ) : Integrable (collisionEnvelope b C) :=
  (tail_integrable.const_mul _).mul_const _

theorem angular_control (hz : SphericalZoneFormula) {b : Kernel} {γ C : ℝ} {g : Density}
    (hb : AngularKernel b) (hB : 0 < B₂ b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (hg : ContDiff ℝ ∞ g) (h : SpatialBounds g C) :
    AngularControl b γ g (collisionEnvelope b C) := by
  refine ⟨cutoff_finite hb hγ hγ' hg h, fun k v => ?_⟩
  rw [cutoffQ, integral_prod _ (cutoff_finite hb hγ hγ' hg h k v), ← Real.norm_eq_abs,
    collisionEnvelope, ← integral_sub_left_eq_self relativeWeight volume v, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((relativeWeight_integrable.comp_sub_left v).const_mul _) ?_
  filter_upwards [volume.ae_ne v] with w hw
  let ξ := incoming v w hw.symm
  let x := centerRadius (v,w)
  have hr : 0 < x.2 := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  simp_rw [collision_jump _ _ _ _ _ hw.symm]
  rw [integral_const_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left (jump_average hz hb k h hg x hr ξ)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  dsimp [x]
  linarith only [mul_le_mul_of_nonneg_left (chord_weight hγ hγ' C v w hw.symm) hB.le]

theorem SpatialBounds.enlarge {g : Density} {C D : ℝ} (h : SpatialBounds g C) (hCD : C ≤ D) :
    SpatialBounds g D :=
  ⟨fun v => (h.value v).trans (mul_le_mul_of_nonneg_right hCD (background_pos v).le),
    fun v => (h.first v).trans (mul_le_mul_of_nonneg_right hCD (background_pos v).le),
    fun v => (h.second v).trans (mul_le_mul_of_nonneg_right hCD (background_pos v).le)⟩

theorem background_bounds : SpatialBounds background 180 := by
  refine ⟨fun v => ?_, fun v => ?_, background_hessian_bound⟩
  · rw [Real.norm_of_nonneg (background_pos v).le]
    linarith [background_pos v]
  · linarith [background_deriv_bound v, background_pos v]

theorem SpatialBounds.remove_background {g : Density} {C : ℝ}
    (h : SpatialBounds (regularize 0 g) C) (hg : ContDiff ℝ ∞ g) :
    SpatialBounds g (C + 180) := by
  have h₀ : ε 0 = 1 := by simp [ε]
  have aux {E : Type} [NormedAddCommGroup E] {u v : E} {w : V}
      (hu : ‖u + v‖ ≤ C * background w) (hv : ‖v‖ ≤ 180 * background w) :
      ‖u‖ ≤ (C + 180) * background w := by
    rw [add_mul]
    exact (by simpa using norm_sub_le (u + v) v : ‖u‖ ≤ ‖u + v‖ + ‖v‖).trans (add_le_add hu hv)
  constructor
  · intro v
    exact aux (by simpa only [regularize, h₀, one_mul] using h.value v) (background_bounds.value v)
  · intro v
    exact aux (by simpa only [regularize_fderiv (hg.differentiable (by simp)), h₀, one_smul]
      using h.first v) (background_bounds.first v)
  · intro v
    exact aux (u := fderiv ℝ (fderiv ℝ g) v) (w := v)
      (by simpa only [regularize_hessian hg, h₀, one_smul] using h.second v)
      (background_bounds.second v)

end Fisher.BoltzLift
