-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

variable {f : Density} {C K M : ℝ} {x : V × ℝ}

theorem LogBound.lap (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (hr : 0 < x.2) (ξ : Sphere) :
    |Fisher.lap (fiber f x) ξ| ≤ (6*K + K^2) * x.2^2 * (C^2 * weight x) := by
  let F := fiber f x
  let L := logD F
  have h := b.fiber_hess hf hp hr ξ
  have hh (v : V) (hv : ‖v‖ = 1) :
      |⟪fderiv ℝ (gradient L) ξ v,v⟫| ≤ K * x.2^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
    exact ((fderiv ℝ (gradient L) ξ).le_opNorm v).trans (by rw [hv,mul_one]; exact h)
  have hd : |divV (gradient L) ξ| ≤ 3 * (K * x.2^2) := by
    unfold divV
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hh (east i) (by simp [east]))
  have hs : |⟪gradient L ξ,(ξ:V)⟫| ≤ K * x.2^2 := (b.dilation_bounds hf hp hr ξ).2.1
  have hl : |Fisher.lap L ξ| ≤ 6*K * x.2^2 := by
    rw [lap_decomposition]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [(abs_sub _ _).trans (add_le_add hd (hh _ (sphere_unit ξ))), hs]
  have hq : |qGrad L ξ| ≤ (K * x.2)^2 := by
    rw [qGrad, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((tangent_le L ξ).trans (b.fiber_grad hf hp hr ξ).1) _
  rw [sphere_chain _ (fiber_smooth hf x) (fun _ => mul_pos (hp _) (hp _)) ξ,
    abs_mul, mul_comm]
  refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using fiber_weight bf x ξ)
    (abs_nonneg _) (by have := b.nonneg; positivity)
  exact (abs_add_le _ _).trans ((add_le_add hl hq).trans_eq (by ring))

private theorem average_bound {u : Sphere → ℝ} {B : ℝ} (h : ∀ ξ, |u ξ| ≤ B) :
    |∫ ξ, u ξ ∂surf| ≤ B := by
  have hi : Integrable (fun _ : Sphere => B) surf := integrable_const _
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := u) hi
    (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact h ξ)

theorem LogBound.form (b : LogBound f K) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (hr : 0 < x.2) {s : Density} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ ξ : Sphere, |s ξ| ≤ B) :
    |LandauLift.form s (fiber f x)| ≤ B * ((6*K+K^2) * x.2^2 * (C^2 * weight x)) := by
  apply average_bound
  intro ξ
  rw [abs_mul]
  exact mul_le_mul (hs ξ) (b.lap hf hp bf hr ξ) (abs_nonneg _) hB

theorem LogBound.product_form (b : LogBound f K) (hg : SphereGreen)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (hr : 0 < x.2) {s : Density} {B D : ℝ}
    (hs : ContDiff ℝ ∞ s) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ ξ : Sphere, |s ξ| ≤ B) (hv : ∀ ξ : Sphere, ‖tangential s ξ‖ ≤ D) :
    let F := fiber f x
    |LandauLift.form s (fun y => F y * s y)| ≤
      D * (C^2 * weight x * D + B * (C^2 * weight x * (K*x.2))) := by
  dsimp only
  rw [LandauLift.form, hg _ _ hs ((fiber_smooth hf x).mul hs), abs_neg]
  apply average_bound
  intro ξ
  have he := fiber_weight bf x ξ
  have hw := (norm_nonneg _).trans he
  refine (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hv ξ) ?_ (norm_nonneg _) hD)
  rw [tangent_mul (fiber_smooth hf x) hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, tangent_log (fiber_smooth hf x) (fun _ => mul_pos (hp _) (hp _)),
    norm_smul, Real.norm_eq_abs (s ξ)]
  exact add_le_add (mul_le_mul he (hv ξ) (norm_nonneg _) hw)
    (mul_le_mul (hu ξ) (mul_le_mul he ((tangent_le _ ξ).trans (b.fiber_grad hf hp hr ξ).1)
      (norm_nonneg _) hw) (by positivity) hB)

theorem center_estimate (b : LogBound f K) (hg : SphereGreen)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (hr : 0 < x.2) (i : Fin 3) :
    let F := fiber f x
    let s := center f x i
    |form s F| ≤ 2*K*(6*K+K^2)*C^2 * (x.2^2 * weight x) ∧
    |form (centerDeriv f x i) F + form s (fun y => F y * s y)| ≤
      (2*K*(6*K+K^2) + K^2 + 2*K^3)*C^2 * (x.2^2 * weight x) := by
  have hk := b.nonneg
  have ht := b.center_bounds hf hp hr i
  have h₁ := b.form hf hp bf hr (s := center f x i)
    (show 0 ≤ 2*K by positivity) (fun ξ => (ht ξ).1)
  have h₂ := b.form hf hp bf hr (s := centerDeriv f x i)
    (show 0 ≤ 2*K by positivity) (fun ξ => (ht ξ).2.1)
  have h₃ := b.product_form hg hf hp bf hr (family_smooth (smooth_center hf hp i) x)
    (show 0 ≤ 2*K by positivity) (show 0 ≤ K*x.2 by positivity)
    (fun ξ => (ht ξ).1) (fun ξ => (ht ξ).2.2)
  exact ⟨h₁.trans_eq (by ring), (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))⟩

theorem radius_estimate (b : LogBound f K) (hg : SphereGreen)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (bf : JetBound f C) (hr : 0 < x.2) (γ : ℝ) :
    let F := fiber f x
    let s := dilation F
    |form s F| ≤ K*(6*K+K^2)*C^2 * (x.2^4 * weight x) ∧
    |(γ+1) * form s F + (form (dilationDeriv F) F + form s (fun y => F y * s y))| ≤
      ((|γ+1|+2)*K*(6*K+K^2) + 4*K^2 + 2*K^3)*C^2 * (x.2^4 * weight x) := by
  have hk := b.nonneg
  have ht := b.dilation_bounds hf hp hr
  have h₁ := b.form hf hp bf hr (s := dilation (fiber f x))
    (show 0 ≤ K*x.2^2 by positivity) (fun ξ => (ht ξ).2.1)
  have h₂ := b.form hf hp bf hr (s := dilationDeriv (fiber f x))
    (show 0 ≤ 2*K*x.2^2 by positivity) (fun ξ => (ht ξ).2.2.1)
  have h₃ := b.product_form hg hf hp bf hr (family_smooth (smooth_dilation hf hp) x)
    (show 0 ≤ K*x.2 by positivity) (show 0 ≤ 2*K*x.2^2 by positivity)
    (fun ξ => (ht ξ).1) (fun ξ => (ht ξ).2.2.2)
  refine ⟨h₁.trans_eq (by ring), (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans_eq (by ring)

end Fisher.LandauLift
