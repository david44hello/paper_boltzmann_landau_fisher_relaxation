-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSpherePolynomial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

namespace Approximation

variable {f : Sphere → ℝ}

lemma avg_cont (hf : Integrable f surf) (n : ℕ) :
    Continuous (fun x : Sphere => avg n f x) :=
  (avg_smooth hf n).continuous.comp continuous_subtypeVal

lemma avg_integral (n : ℕ) (hf : Integrable f surf) :
    (∫ x : Sphere, avg n f x ∂surf) = ∫ x, f x ∂surf := by
  have hc : Continuous (fun p : Pair => kernel n p.1 p.2) := by
    unfold kernel peak
    fun_prop
  have hi : Integrable (fun p : Pair => kernel n p.1 p.2 * f p.2) (surf.prod surf) :=
    (hf.comp_snd surf).mul_of_top_right
      (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  unfold avg
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  simp_rw [kernel_symm n _ (y : V)]
  rw [integral_mul_const, kernel_int, one_mul]

lemma avg_square (n : ℕ) (hf : MemLp f 2 surf) (x : Sphere) :
    avg n f x ^ 2 ≤ avg n (fun y => f y ^ 2) x := by
  let a := avg n f x
  have hi := int_mul (kernel_cont n x) (hf.integrable (by norm_num))
  have hj := int_cont (kernel_cont n x)
  have hh := int_mul (kernel_cont n x) hf.integrable_sq
  have h : (∫ y : Sphere, (2*a * (kernel n x y * f y) - a^2 * kernel n x y) ∂surf) ≤
      ∫ y : Sphere, kernel n x y * f y ^ 2 ∂surf := by
    apply integral_mono ((hi.const_mul _).sub (hj.const_mul _)) hh
    intro y
    simp only [Pi.sub_apply]
    linarith only [mul_nonneg (kernel_nonneg n x y) (sq_nonneg (f y - a))]
  rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, kernel_int] at h
  change 2 * a * a - a^2 * 1 ≤ avg n (fun y => f y ^ 2) x at h
  change a^2 ≤ _
  linarith only [h]

/-- The averages are contractions in L². -/
lemma avg_contraction (n : ℕ) (hf : MemLp f 2 surf) :
    (∫ x : Sphere, avg n f x ^ 2 ∂surf) ≤ ∫ x, f x ^ 2 ∂surf := by
  refine le_trans ?_ (avg_integral n hf.integrable_sq).le
  exact integral_mono (int_cont ((avg_cont (hf.integrable (by norm_num)) n).pow 2))
    (int_cont (avg_cont hf.integrable_sq n)) (avg_square n hf)

def residual (n : ℕ) (f : Sphere → ℝ) (x : Sphere) := (avg n f x - f x)^2

lemma residual_int (n : ℕ) (hf : MemLp f 2 surf) : Integrable (residual n f) surf :=
  ((avg_cont (hf.integrable (by norm_num)) n).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.sub hf).integrable_sq

private lemma residual_cont (hf : Continuous f) :
    Tendsto (fun n => ∫ x, residual n f x ∂surf) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hbound (n : ℕ) (x : Sphere) : ‖avg n f x‖ ≤ C := by
    refine (norm_integral_le_of_norm_le ((int_cont (kernel_cont n x)).mul_const C) ?_).trans ?_
    · exact Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg n x y)]
        exact mul_le_mul_of_nonneg_left (hC y (mem_univ _)) (kernel_nonneg n x y)
    · rw [integral_mul_const, kernel_int, one_mul]
  have h : Tendsto (fun n => ∫ x, residual n f x ∂surf) atTop (𝓝 (∫ _ : Sphere, (0:ℝ) ∂surf)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2)
      (fun n => (residual_int n (hf.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [residual, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hbound n x) (hC x (mem_univ _)))) _
    · exact Eventually.of_forall fun x => by
        simpa [residual] using! ((avg_tendsto_continuous hf x).sub_const (f x)).pow 2
  simpa using h

private lemma residual_le {g : Sphere → ℝ} (hf : MemLp f 2 surf) (hg : MemLp g 2 surf)
    (n : ℕ) :
    (∫ x, residual n f x ∂surf) ≤
      6 * (∫ x, (f x - g x)^2 ∂surf) + 3 * (∫ x, residual n g x ∂surf) := by
  have hi := hf.integrable (by norm_num)
  have hj := hg.integrable (by norm_num)
  have hav : Integrable (fun x : Sphere => avg n (f - g) x ^ 2) surf :=
    int_cont ((avg_cont (hi.sub hj) n).pow 2)
  have he : Integrable (fun x => (f x - g x)^2) surf := (hf.sub hg).integrable_sq
  have h : (∫ x, residual n f x ∂surf) ≤ ∫ x : Sphere, (3 * (avg n (f-g) x ^ 2 +
      (f x - g x)^2) + 3 * residual n g x) ∂surf := by
    refine integral_mono (residual_int n hf)
      (((hav.add he).const_mul _).add ((residual_int n hg).const_mul _)) ?_
    intro x
    have ha : avg n (f-g) x = avg n f x - avg n g x := by
      simp only [avg, Pi.sub_apply, mul_sub]
      rw [integral_sub (int_mul (kernel_cont n x) hi) (int_mul (kernel_cont n x) hj)]
    simp only [residual, ha]
    linarith only [sq_nonneg ((avg n f x - avg n g x) - (avg n g x - g x)),
      sq_nonneg ((avg n f x - avg n g x) + (f x - g x)),
      sq_nonneg ((avg n g x - g x) + (f x - g x))]
  have hsum : Integrable (fun x : Sphere => avg n (f-g) x ^ 2 + (f x - g x)^2) surf :=
    hav.add he
  rw [integral_add (hsum.const_mul _) ((residual_int n hg).const_mul _),
    integral_const_mul, integral_const_mul, integral_add hav he] at h
  have hc := avg_contraction n (hf.sub hg)
  simp only [Pi.sub_apply] at hc h
  linarith only [hc, h]

/-- Strong L² convergence follows by density of continuous functions. -/
theorem residual_tendsto (hf : MemLp f 2 surf) :
    Tendsto (fun n => ∫ x, residual n f x ∂surf) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro ε hε
  have hf' : MemLp f (ENNReal.ofReal 2) surf := by simpa
  obtain ⟨g, _, he, hg, hm⟩ := hf'.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num) (show 0 < ε / 12 by positivity)
  have hmg : MemLp g 2 surf := by simpa using hm
  have h₁ : (∫ x, (f x - g x)^2 ∂surf) ≤ ε / 12 := by
    simpa [Real.rpow_two, Real.norm_eq_abs] using he
  filter_upwards [(residual_cont hg).eventually (gt_mem_nhds
    (show 0 < ε / 6 by positivity))] with n hn
  linarith only [residual_le hf hmg n, h₁, hn]

end Approximation
end Fisher.WeakSphere
