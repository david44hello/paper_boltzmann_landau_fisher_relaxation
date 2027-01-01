-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift
open scoped Pointwise

theorem surf_invariant (U : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (onSphere U) surf surf := by
  have hm : Measurable (onSphere U) := by unfold onSphere; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  have he : Ioo (0 : ℝ) 1 • ((↑) '' (onSphere U ⁻¹' s) : Set V) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set V)) := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨onSphere U ξ, hξ, rfl⟩, (map_smul U r (ξ : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨ξ, hξ, rfl⟩, hv⟩
      change r • (ξ : V) = U v at hv
      have hu : onSphere U (onSphere U.symm ξ) = ξ := Subtype.ext (U.apply_symm_apply _)
      refine ⟨r, hr, _, ⟨onSphere U.symm ξ, by rw [mem_preimage, hu]; exact hξ, rfl⟩, ?_⟩
      exact U.injective (by rw [map_smul]; exact (congrArg (r • ·) (U.apply_symm_apply _)).trans hv)
  rw [Measure.map_apply hm hs, surf, smul_apply, smul_apply, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, he,
    U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

theorem turn_val (ξ σ : Sphere) : (turn ξ σ : V) =
    (2 * cosine (ξ, σ)) • (ξ : V) - (σ : V) := by
  change (Submodule.reflection (Submodule.span ℝ {(ξ : V)})) σ = _
  rw [Submodule.reflection_singleton_apply, sphere_unit]
  simp only [cosine, RCLike.ofReal_one, one_pow, div_one, mul_smul, two_smul]

theorem cosine_turn (ξ σ : Sphere) : cosine (ξ, turn ξ σ) = cosine (ξ, σ) := by
  change ⟪(ξ : V), (turn ξ σ : V)⟫ = _
  rw [turn_val, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_unit]
  dsimp [cosine]
  ring

theorem turn_neg (ξ σ : Sphere) : turn ξ (-σ) = -(turn ξ σ) :=
  Subtype.ext (map_neg (Submodule.reflection (Submodule.span ℝ {(ξ : V)})) (σ : V))

theorem cancellation {g : Density} {C : ℝ} (h : SpatialBounds g C) (hg : ContDiff ℝ ∞ g)
    (x : V × ℝ) (hr : 0 < x.2) (ξ σ : Sphere) :
    |fiber g x σ - fiber g x ξ + (fiber g x (turn ξ σ) - fiber g x ξ)| ≤
      6 * chordBound C x * (1 - cosine (ξ, σ) ^ 2) := by
  let F := fiber g x
  let D := fderiv ℝ F (ξ : V)
  let B := chordBound C x
  have aux (τ : Sphere) (hc : 0 ≤ cosine (ξ, τ)) :
      |F τ - F ξ + (F (turn ξ τ) - F ξ)| ≤ 6 * B * (1 - cosine (ξ, τ) ^ 2) := by
    have hb : 0 ≤ B := chord_nonneg _ _
    have h₁ := chord_taylor h hg x hr ξ τ hc
    have h₂ := chord_taylor h hg x hr ξ (turn ξ τ) (by rwa [cosine_turn])
    have h₃ := (chord_geometry ξ τ hc)
    have h₄ := (chord_geometry ξ (turn ξ τ) (by rwa [cosine_turn])).1
    rw [cosine_turn] at h₄
    rw [h₄] at h₂
    rw [h₃.1] at h₁
    have hlin : D ((τ : V) - ξ) + D ((turn ξ τ : V) - ξ) =
        (2 * cosine (ξ, τ) - 2) * D ξ := by
      rw [turn_val, map_sub, map_sub, map_sub, map_smul, smul_eq_mul]
      ring
    have hd := (D.le_opNorm (ξ : V)).trans
      (mul_le_mul_of_nonneg_right (fiber_first h hg x hr ξ) (norm_nonneg _))
    rw [sphere_unit, mul_one, Real.norm_eq_abs] at hd
    have hs : |(2 * cosine (ξ, τ) - 2) * D ξ| ≤ 2 * (1 - cosine (ξ, τ)) * B := by
      have hu := (cosine_mem (ξ, τ)).2
      rw [abs_mul, abs_of_nonpos (by linarith : 2 * cosine (ξ, τ) - 2 ≤ 0),
        show -(2 * cosine (ξ, τ) - 2) = 2 * (1 - cosine (ξ, τ)) by ring]
      exact mul_le_mul_of_nonneg_left hd (by linarith)
    have hs' := mul_le_mul_of_nonneg_left (h₃.1.symm.le.trans h₃.2.1) hb
    dsimp only [F, D, B] at hlin hs hs' ⊢
    apply abs_le.mpr
    constructor <;> linarith only [hlin, hs', (abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp hs).1, (abs_le.mp hs).2]
  by_cases hc : 0 ≤ cosine (ξ, σ)
  · exact aux σ hc
  have he : cosine (ξ, -σ) = -cosine (ξ, σ) := inner_neg_right _ _
  have h' := aux (-σ) (by rw [he]; linarith)
  have hf (τ : Sphere) : F (-τ : Sphere) = F τ := fiber_even _ _ _
  rw [turn_neg, hf, hf, he, neg_sq] at h'
  exact h'

theorem surf_comp {f : Sphere → ℝ} (hi : Integrable f surf)
    {U : Sphere → Sphere} (hu : MeasurePreserving U surf surf) :
    Integrable (fun σ => f (U σ)) surf ∧ (∫ σ, f (U σ) ∂surf) = ∫ σ, f σ ∂surf := by
  have hm : AEStronglyMeasurable f (surf.map U) := by rw [hu.map_eq]; exact hi.aestronglyMeasurable
  exact ⟨hu.integrable_comp_of_integrable hi, by rw [← integral_map hu.measurable.aemeasurable hm,
    hu.map_eq]⟩

theorem symm_moment (hz : SphericalZoneFormula) {b : Kernel} (hb : AngularKernel b)
    (ξ : Sphere) : Integrable (momentKernel (symm b) ξ) surf ∧
      (∫ σ, momentKernel (symm b) ξ σ ∂surf) = B₂ b := by
  obtain ⟨hi, h⟩ := angular_moment hz hb ξ
  obtain ⟨hi', h'⟩ := surf_comp hi antipode_preserving
  have he : momentKernel (symm b) ξ =
      fun σ => (momentKernel b ξ σ + momentKernel b ξ (-σ)) / 2 := by
    ext σ
    have hn : cosine (ξ, -σ) = -cosine (ξ, σ) := inner_neg_right _ _
    simp only [momentKernel, symm, hn, neg_sq]
    ring
  rw [he]
  refine ⟨(hi.add hi').div_const 2, ?_⟩
  rw [integral_div, integral_add hi hi', h', h]
  ring

def angularJump (b : Kernel) (F : Density) (ξ σ : Sphere) : ℝ :=
  (F σ - F ξ) * b (cosine (ξ, σ))

theorem jump_integrable {b : Kernel} (hb : AngularKernel b) (k : ℕ)
    {F : Density} (hf : Continuous F) (ξ : Sphere) :
    Integrable (angularJump (boundedSymm b k) F ξ) surf := by
  have hi : Integrable (fun σ : Sphere => F σ - F ξ) surf :=
    ((hf.comp continuous_subtypeVal).sub continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm : Measurable (fun σ : Sphere => cosine (ξ, σ)) := by unfold cosine; fun_prop
  exact hi.mul_bdd ((measurable_cutoff hb k).comp hm).aestronglyMeasurable
    (.of_forall fun σ => by
      rw [Real.norm_of_nonneg (cutoff_nonneg hb k (ξ, σ))]
      exact min_le_right _ (k : ℝ))

theorem jump_average (hz : SphericalZoneFormula) {b : Kernel} (hb : AngularKernel b)
    (k : ℕ) {g : Density} {C : ℝ} (h : SpatialBounds g C) (hg : ContDiff ℝ ∞ g)
    (x : V × ℝ) (hr : 0 < x.2) (ξ : Sphere) :
    |∫ σ, angularJump (boundedSymm b k) (fiber g x) ξ σ ∂surf| ≤
      3 * chordBound C x * B₂ b := by
  let J := angularJump (boundedSymm b k) (fiber g x) ξ
  have hi : Integrable J surf := jump_integrable hb k (fiber_smooth hg x).continuous ξ
  have ht : MeasurePreserving (turn ξ) surf surf := surf_invariant _
  obtain ⟨hi', he⟩ := surf_comp hi ht
  obtain ⟨hm, hm'⟩ := symm_moment hz hb ξ
  have hle (σ : Sphere) :
      ‖J σ + J (turn ξ σ)‖ ≤ 6 * chordBound C x * momentKernel (symm b) ξ σ := by
    dsimp only [J, angularJump, momentKernel]
    rw [cosine_turn, ← add_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (cutoff_nonneg hb k (ξ, σ)), ← mul_assoc]
    exact mul_le_mul (cancellation h hg x hr ξ σ) (min_le_left _ _)
      (cutoff_nonneg hb k (ξ, σ)) ((abs_nonneg _).trans (cancellation h hg x hr ξ σ))
  have hu := norm_integral_le_of_norm_le (hm.const_mul _) (.of_forall hle)
  rw [integral_add hi hi', he, integral_const_mul, hm', ← two_mul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  change |∫ σ, J σ ∂surf| ≤ _
  linarith

end Fisher.BoltzLift
