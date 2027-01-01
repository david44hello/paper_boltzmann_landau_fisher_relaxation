-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.EvenGapModes
public import Fisher.WeakSpherePolynomial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.EvenGap

open Variation
open WeakSphere.Approximation

variable {g : Density}

private def power (k : ℕ) (x : Sphere) : Density := fun y => peak x y ^ k

private lemma power_smooth (k : ℕ) (x : Sphere) : Smooth (power k x) :=
  fun _ => (contDiffAt_const.add (contDiffAt_const.inner ℝ contDiffAt_id)).pow k

private lemma power_deriv (k : ℕ) (x y : Sphere) (z : V) :
    fderiv ℝ (power (k+1) x) y z = ((k : ℝ)+1) * peak x y ^ k * ⟪(x : V),z⟫ := by
  have hd : HasFDerivAt (peak x) (innerSL ℝ (x : V)) (y : V) :=
    (innerSL ℝ (x : V)).hasFDerivAt.const_add 1
  unfold power
  rw [(hd.pow (k+1)).fderiv]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    smul_apply, smul_eq_mul]
  rfl

private lemma power_grad (k : ℕ) (x y : Sphere) (g : Density) :
    ⟪tangential g y, tangential (power (k+1) x) y⟫ =
      ((k : ℝ)+1) * peak x y ^ k * fderiv ℝ g y (tanProj y x) := by
  have hd : ⟪(x : V), tangential g y⟫ = fderiv ℝ g y (tanProj y x) := by
    rw [← inner_gradient_left, real_inner_comm (tangential g y) (x : V), tangential, tanProj,
      inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm (x : V) (y : V)]
    ring
  change ⟪tangential g y, gradient (power (k+1) x) y -
    ⟪gradient (power (k+1) x) y,(y : V)⟫ • (y : V)⟫ = _
  rw [inner_sub_right, real_inner_smul_right, tangent_orthogonal, mul_zero, sub_zero,
    real_inner_comm, inner_gradient_left, power_deriv, hd]

private def flux (n : ℕ) (x : Sphere) (g : Density) : Density :=
  fun y => power (n+1) x y * g y

private lemma flux_smooth (n : ℕ) (x : Sphere) (hg : Smooth g) :
    Smooth (flux n x g) :=
  fun y => (power_smooth _ _ y).mul (hg y)

private lemma power_identity (n : ℕ) (x y : Sphere) (hg : Smooth g) :
    ⟪tangential g y, tangential (power (n+2) x) y⟫ -
      (rate n * (power (n+2) x y * g y) - 2 * ((n : ℝ)+2)^2 * (power (n+1) x y * g y)) =
    ((n : ℝ)+2) * (fderiv ℝ (flux n x g) y (tanProj y x) -
      2 * ⟪(x : V),(y : V)⟫ * flux n x g y) := by
  have hd := ((power_smooth (n+1) x).one.diff y).hasFDerivAt.mul (hg.one.diff y).hasFDerivAt
  have hprod (z : V) : fderiv ℝ (flux n x g) y z =
      power (n+1) x y * fderiv ℝ g y z + g y * fderiv ℝ (power (n+1) x) y z := by
    change HasFDerivAt (flux n x g) _ (y : V) at hd
    rw [hd.fderiv]
    rfl
  have ht : ⟪(x : V),tanProj y x⟫ = 1 - ⟪(x : V),(y : V)⟫^2 := by
    rw [tanProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sphere_unit]
    ring
  rw [power_grad (n+1), hprod, power_deriv, ht]
  simp only [flux, power, rate, pow_succ, peak, Nat.cast_succ]
  ring

/-- The positive Laplacian on a zonal power is triangular in consecutive powers. -/
private lemma power_step (n : ℕ) (x : Sphere) (hg : Smooth g) :
    pair (power (n+2) x) (L g) =
      rate n * pair (power (n+2) x) g -
        2 * ((n : ℝ)+2)^2 * pair (power (n+1) x) g := by
  have ha := power_smooth (n+2) x
  have hb := power_smooth (n+1) x
  have hi := int_sphere (hg.one.tan.inner (𝕜 := ℝ) ha.one.tan)
  have hj := (int_sphere (ha.one.cont.mul hg.one.cont)).const_mul (rate n)
  have hk := (int_sphere (hb.one.cont.mul hg.one.cont)).const_mul (2 * ((n : ℝ)+2)^2)
  simp only [Pi.mul_apply] at hj hk
  rw [pair_comm, pair_green hg ha, pair, pair, ← sub_eq_zero,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub hj hk,
    ← integral_sub hi]
  · simp_rw [power_identity n x _ hg]
    rw [integral_const_mul, integral_projected (flux_smooth n x hg).one, mul_zero]
  · exact hj.sub hk

/-- Normalized averaging with the kernel proportional to (1 + x · y)^k. -/
def T (k : ℕ) (g : Density) : Density := avg k (fun y : Sphere => g y)

lemma smooth_T (k : ℕ) (hg : Smooth g) : Smooth (T k g) :=
  fun _ => (avg_smooth (int_sphere hg.one.cont) k).contDiffAt

private lemma T_eq (k : ℕ) (g : Density) (x : Sphere) :
    T k g x = (mass k)⁻¹ * pair (power k x) g := by
  simp only [T, avg, kernel, mul_assoc, integral_const_mul, power, pair]

def coeff (n : ℕ) : ℝ := (mass (n+2))⁻¹ * (2 * ((n : ℝ)+2)^2) * mass (n+1)

/-- Moving the Laplacian onto the averaging kernel lowers the degree by at most one. -/
lemma T_step (n : ℕ) (hg : Smooth g) (x : Sphere) :
    T (n+2) (L g) x = rate n * T (n+2) g x - coeff n * T (n+1) g x := by
  rw [T_eq, T_eq, T_eq, power_step n x hg, coeff]
  have hm := (mass_pos (n+1)).ne'
  field_simp

variable {f : Density}

/-- The normalized kernels are self-adjoint. -/
lemma pair_T (k : ℕ) (hf : Smooth f) (hg : Smooth g) : pair (T k f) g = pair (T k g) f := by
  have hk : Continuous (fun p : Pair => kernel k p.1 p.2) := by
    unfold kernel peak
    fun_prop
  have hc : Continuous (fun p : Pair => kernel k p.1 p.2 * f p.2 * g p.1) :=
    (hk.mul (hf.one.cont.comp continuous_snd)).mul (hg.one.cont.comp continuous_fst)
  have hi : Integrable (fun p : Pair => kernel k p.1 p.2 * f p.2 * g p.1) (surf.prod surf) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [pair, T, avg, ← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [kernel_symm k (y : V) (x : V)]
  ring

private lemma pair_step (n : ℕ) (hf : Smooth f) (hg : Smooth g) :
    pair (T (n+2) (L f)) g =
      rate n * pair (T (n+2) f) g - coeff n * pair (T (n+1) f) g := by
  have hi := (int_sphere ((smooth_T (n+2) hf).one.cont.mul hg.one.cont)).const_mul (rate n)
  have hj := (int_sphere ((smooth_T (n+1) hf).one.cont.mul hg.one.cont)).const_mul (coeff n)
  simp only [Pi.mul_apply] at hi hj
  simp only [pair, T_step n hf, sub_mul, mul_assoc]
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul]

lemma pair_T_step (n : ℕ) (hf : Smooth f) (hg : Smooth g) :
    pair (T (n+2) f) (L g) =
      rate n * pair (T (n+2) f) g - coeff n * pair (T (n+1) f) g := by
  rw [pair_T _ hf (smooth_L hg), pair_step n hg hf, pair_T _ hg hf, pair_T _ hg hf]

/-- Averaging commutes weakly with the positive Laplacian. -/
lemma T_comm (n : ℕ) (hf : Smooth f) (hg : Smooth g) :
    pair (T (n+2) f) (L g) = pair (T (n+2) (L f)) g := by
  rw [pair_T_step n hf hg, pair_step n hf hg]

private lemma T_one (hg : Smooth g) (he : EvenSphere g) (x : Sphere) :
    T 1 g x = ∫ y : Sphere, (mass 1)⁻¹ * g y ∂surf := by
  have hneg : T 1 g (-(x : V)) = T 1 g x :=
    avg_even (u := fun y : Sphere => g y) (Eventually.of_forall fun y => he y) 1 x
  have hsum : T 1 g (-(x : V)) + T 1 g x =
      2 * ∫ y : Sphere, (mass 1)⁻¹ * g y ∂surf := by
    unfold T avg
    rw [← integral_add, ← integral_const_mul]
    · apply integral_congr_ae
      filter_upwards with y
      simp only [kernel, peak, inner_neg_left, pow_one]
      ring
    · exact int_sphere ((kernel_cont 1 _).mul hg.one.cont)
    · exact int_sphere ((kernel_cont 1 _).mul hg.one.cont)
  linarith only [hneg, hsum]

private lemma base_eigen (hg : Smooth g) (he : EvenSphere g) : Eigen 0 (T 1 g) := by
  intro φ hφ
  let c := ∫ y : Sphere, (mass 1)⁻¹ * g y ∂surf
  have hs : Smooth (fun _ => c) := fun _ => contDiffAt_const
  have h : pair (T 1 g) (L φ) = pair (fun _ => c) (L φ) := by
    simp only [pair, T_one hg he, c]
  rw [h, pair_comm, pair_green hφ hs, zero_mul]
  simp [tangential, gradient]

/-- For even data the first average is constant. Every subsequent average
is a finite sum of eigenfunctions with eigenvalues zero or at least six. -/
theorem T_modes (hg : Smooth g) (he : EvenSphere g) (n : ℕ) :
    Modes n (T (n+1) g) := by
  induction n with
  | zero => exact .base (smooth_T 1 hg) (base_eigen hg he)
  | succ n ih => exact ih.lift (smooth_T (n+2) hg) (coeff n) (fun _ => pair_T_step n hg)

end Fisher.EvenGap
