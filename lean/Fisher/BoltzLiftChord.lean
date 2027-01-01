-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftPair
public import Fisher.BoltzLiftSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def chordBound (C : ℝ) (x : V × ℝ) : ℝ := x.2 ^ 2 * (4 ^ 6 * C ^ 2 * envelope x)

theorem chord_nonneg (C : ℝ) (x : V × ℝ) : 0 ≤ chordBound C x := by
  unfold chordBound
  have := envelope_pos x
  positivity

theorem chord_geometry (ξ σ : Sphere) (hc : 0 ≤ cosine (ξ, σ)) :
    ‖(σ : V) - ξ‖ ^ 2 = 2 * (1 - cosine (ξ, σ)) ∧
    ‖(σ : V) - ξ‖ ^ 2 ≤ 2 * (1 - cosine (ξ, σ) ^ 2) ∧
    ∀ y ∈ segment ℝ (ξ : V) (σ : V), 1 / 2 ≤ ‖y‖ ^ 2 := by
  have he : ‖(σ : V) - ξ‖ ^ 2 = 2 * (1 - cosine (ξ, σ)) := by
    rw [norm_sub_sq_real, sphere_unit, sphere_unit, real_inner_comm (ξ : V)]
    dsimp [cosine]
    ring
  refine ⟨he, by nlinarith [(cosine_mem (ξ, σ)).2], ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sphere_unit]
  change 0 ≤ ⟪(ξ : V), (σ : V)⟫ at hc
  nlinarith only [sq_nonneg (a - b), congrArg (fun t : ℝ => t ^ 2) hab,
    mul_nonneg ha (mul_nonneg hb hc)]

theorem chord_taylor {g : Density} {C : ℝ} (h : SpatialBounds g C) (hg : ContDiff ℝ ∞ g)
    (x : V × ℝ) (hr : 0 < x.2) (ξ σ : Sphere) (hc : 0 ≤ cosine (ξ, σ)) :
    |fiber g x σ - fiber g x ξ - fderiv ℝ (fiber g x) ξ ((σ : V) - ξ)| ≤
      chordBound C x * ‖(σ : V) - ξ‖ ^ 2 := by
  have hs := convex_segment (𝕜 := ℝ) (ξ : V) (σ : V)
  have hl := left_mem_segment ℝ (ξ : V) (σ : V)
  have h₁ (v) (hv : v ∈ segment ℝ (ξ : V) (σ : V)) :=
    fiber_second h hg x hr v (.inr ((chord_geometry ξ σ hc).2.2 v hv))
  have hd (v) (hv : v ∈ segment ℝ (ξ : V) (σ : V)) :
      ‖fderiv ℝ (fiber g x) v - fderiv ℝ (fiber g x) ξ‖ ≤
        chordBound C x * ‖(σ : V) - ξ‖ := by
    refine (hs.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (smooth_fderiv (fiber_smooth hg x)).differentiable (by simp) z)
      h₁ hl hv).trans (mul_le_mul_of_nonneg_left ?_ (chord_nonneg C x))
    rw [← dist_eq_norm]
    exact (convex_closedBall (ξ : V) ‖(σ : V) - ξ‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm]) hv
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (fiber_smooth hg x).differentiable (by simp) z)
    hd hl (right_mem_segment _ _ _)

theorem chord_jump {g : Density} {C : ℝ} (h : SpatialBounds g C) (hg : ContDiff ℝ ∞ g)
    (x : V × ℝ) (hr : 0 < x.2) (ξ σ : Sphere) (hc : 0 ≤ cosine (ξ, σ)) :
    |fiber g x σ - fiber g x ξ| ≤ 3 * chordBound C x * ‖(σ : V) - ξ‖ := by
  have ht := chord_taylor h hg x hr ξ σ hc
  have hd := (fderiv ℝ (fiber g x) ξ).le_opNorm ((σ : V) - ξ)
  rw [Real.norm_eq_abs] at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (fiber_first h hg x hr ξ) (norm_nonneg _))
  have hn := norm_sub_le (σ : V) (ξ : V)
  rw [sphere_unit, sphere_unit] at hn
  have hu := mul_le_mul_of_nonneg_left hn (mul_nonneg (chord_nonneg C x)
    (norm_nonneg ((σ : V) - ξ)))
  have ha := abs_sub_le (fiber g x σ - fiber g x ξ) (fderiv ℝ (fiber g x) ξ ((σ : V) - ξ)) 0
  simp only [sub_zero] at ha
  unfold chordBound at *
  linarith only [ht, hd', hu, ha]

theorem Slice.log_lipschitz {g : Density} {δ C : ℝ} (h : Slice g δ C) (v w : V) :
    |Real.log (g w) - Real.log (g v)| ≤ C / δ * ‖w - v‖ := by
  have hd : Differentiable ℝ (logD g) :=
    fun z => (h.smooth.differentiable (by simp) z).log (h.pos z).ne'
  have hb (z) : ‖fderiv ℝ (logD g) z‖ ≤ C / δ := by
    unfold logD
    rw [((h.smooth.differentiable (by simp) z).hasFDerivAt.log (h.pos z).ne').fderiv,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (h.pos z).le), inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (h.decay.first z) (h.pos z).le).trans (h.ratio z)
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (mem_univ v) (mem_univ w)

theorem Slice.log_fiber {g : Density} {δ C : ℝ} (h : Slice g δ C)
    (x : V × ℝ) (hr : 0 < x.2) (ξ σ : Sphere) :
    |Real.log (fiber g x σ) - Real.log (fiber g x ξ)| ≤ C / δ * x.2 * ‖(σ : V) - ξ‖ := by
  let s := x.2 / 2
  have h₁ := h.log_lipschitz (x.1 + s • (ξ : V)) (x.1 + s • (σ : V))
  have h₂ := h.log_lipschitz (x.1 - s • (ξ : V)) (x.1 - s • (σ : V))
  rw [show x.1 + s • (σ : V) - (x.1 + s • (ξ : V)) = s • ((σ : V) - ξ) by module,
    norm_smul, Real.norm_of_nonneg (half_pos hr).le] at h₁
  rw [show x.1 - s • (σ : V) - (x.1 - s • (ξ : V)) = -(s • ((σ : V) - ξ)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr).le] at h₂
  unfold fiber
  rw [Real.log_mul (h.pos _).ne' (h.pos _).ne', Real.log_mul (h.pos _).ne' (h.pos _).ne',
    add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
  ring

private theorem abs_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |b - a| / (b + a) ≤ |Real.log b - Real.log a| := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hle : x ≤ y) :
      (y - x) / (y + x) ≤ Real.log y - Real.log x := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hh
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hy (le_add_of_nonneg_right hx.le)).trans ?_
    rw [sub_div, div_self hy.ne']
    linarith
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux _ _ ha hb h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), add_comm, abs_sub_comm (Real.log b)]
    exact (aux _ _ hb ha h).trans (le_abs_self _)

theorem Slice.hell_bound {g : Density} {δ C : ℝ} (h : Slice g δ C)
    (x : V × ℝ) (hr : 0 < x.2) (p : Pair) :
    hellCost (fiber g x) p ≤
      6 * chordBound C x * (C / δ * x.2) * (1 - cosine p ^ 2) := by
  have aux (ξ σ : Sphere) (hc : 0 ≤ cosine (ξ, σ)) :
      hellCost (fiber g x) (ξ, σ) ≤
        6 * chordBound C x * (C / δ * x.2) * (1 - cosine (ξ, σ) ^ 2) := by
    have hp := (fiber_positive h.smooth h.pos x).2
    have h₁ := chord_jump h.decay h.smooth x hr ξ σ hc
    have h₂ := (abs_ratio (hp ξ) (hp σ)).trans (h.log_fiber x hr ξ σ)
    have hn := chord_nonneg C x
    have h₃ := mul_le_mul h₁ h₂ (div_nonneg (abs_nonneg _) (add_pos (hp σ) (hp ξ)).le)
      (by positivity)
    rw [← mul_div_assoc, ← sq, sq_abs] at h₃
    refine h₃.trans ?_
    have hd := h.positive
    have hC := h.bound_pos
    convert mul_le_mul_of_nonneg_left (chord_geometry ξ σ hc).2.1
      (by positivity : 0 ≤ 3 * chordBound C x * (C / δ * x.2)) using 1 <;> ring
  by_cases hc : 0 ≤ cosine p
  · exact aux _ _ hc
  have he : cosine (p.1, -p.2) = -cosine p := inner_neg_right _ _
  have ha := aux p.1 (-p.2) (by rw [he]; linarith)
  rw [he, neg_sq] at ha
  have hf : fiber g x ((-p.2 : Sphere) : V) = fiber g x p.2 := fiber_even _ _ _
  simpa only [hellCost, hf] using ha

end Fisher.BoltzLift
