-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Round

@[expose] public section
namespace Fisher.Bochner

noncomputable section
open Filter Topology
open scoped ContDiff RealInnerProductSpace

/-! # The Bochner identity on the unit two-sphere

Write v for the projected gradient and u for a projected coordinate vector.
Compare half the Hessian of the squared length of v in direction u with
the derivative along v of the corresponding diagonal Hessian entry.
Symmetry cancels the third derivatives. After extracting the squared Hessian
row, the curvature contribution is ‖v‖² ‖u‖² − ⟪v, u⟫². Summing over the
three coordinates gives ‖v‖² because the tangent projection has trace two.
The remaining term from differentiating the frame sums to zero. -/

variable {g : Density} {z : V}

private lemma grad_smooth (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (gradient g) z :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.contDiffAt.comp z
    (hg.fderiv_right (by simp))

private lemma grad_deriv_smooth (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fderiv ℝ (gradient g)) z :=
  (grad_smooth hg).fderiv_right (by simp)

private lemma inner_const_deriv {F : V → V} (h : DifferentiableAt ℝ F z) (u v : V) :
    fderiv ℝ (fun y => ⟪F y, v⟫) z u = ⟪fderiv ℝ F z u, v⟫ := by
  rw [fderiv_inner_apply ℝ h (differentiableAt_const v)]
  simp

private lemma eval_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : V → V →L[ℝ] E} (h : DifferentiableAt ℝ B z) (u v : V) :
    fderiv ℝ (fun y => B y v) z u = fderiv ℝ B z u v := by
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

private lemma grad_pair (hg : DifferentiableAt ℝ (gradient g) z) (u v : V) :
    ⟪fderiv ℝ (gradient g) z u, v⟫ =
      fderiv ℝ (fun y => fderiv ℝ g y v) z u := by
  rw [← inner_const_deriv hg]
  simp only [inner_gradient_left]

private lemma second_symm (hg : ContDiffAt ℝ 2 g z) (u v : V) :
    ⟪fderiv ℝ (gradient g) z u, v⟫ = ⟪fderiv ℝ (gradient g) z v, u⟫ := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 1 (gradient g) z :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.contDiffAt.comp z hd
  have h₁ := hd.differentiableAt (by simp)
  have h₂ := hG.differentiableAt (by simp)
  rw [grad_pair h₂, grad_pair h₂, eval_deriv h₁, eval_deriv h₁]
  exact hg.isSymmSndFDerivAt (by simp) u v

/- Differentiate symmetry of the scalar Hessian in a neighborhood, then
commute the two derivatives of the vector-valued gradient. -/
private lemma third_symm (hg : ContDiffAt ℝ ∞ g z) (u v : V) :
    ⟪fderiv ℝ (fderiv ℝ (gradient g)) z u u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient g)) z v u, u⟫ := by
  have hd := (grad_deriv_smooth hg).differentiableAt (by simp)
  have he : (fun y => ⟪fderiv ℝ (gradient g) y u, v⟫) =ᶠ[𝓝 z]
      (fun y => ⟪fderiv ℝ (gradient g) y v, u⟫) := by
    have h₂ : ContDiffAt ℝ 2 g z := hg.of_le (by simp)
    filter_upwards [h₂.eventually (by simp)] with y hy
    exact second_symm hy u v
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [inner_const_deriv (hd.clm_apply (differentiableAt_const u)),
    inner_const_deriv (hd.clm_apply (differentiableAt_const v)),
    eval_deriv hd, eval_deriv hd,
    (grad_smooth hg).isSymmSndFDerivAt (by simp) u v] at h
  exact h

/-! ### The projected coordinate frame -/

private lemma resolution (u v : V) :
    ∑ i, ⟪u, east i⟫ * ⟪east i, v⟫ = ⟪u, v⟫ := by
  simpa [EuclideanSpace.basisFun_apply, east] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner u v

private lemma self (x : Sphere) : ⟪(x : V), (x : V)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow]

private lemma orthogonal (x : Sphere) (b : V) :
    ⟪tanProj x b, (x : V)⟫ = 0 := by
  rw [tanProj, inner_sub_left, real_inner_smul_left, self, mul_one, sub_self]

private lemma projected (x : Sphere) (b v : V) :
    ⟪v, tanProj x b⟫ = ⟪tanProj x v, b⟫ := by
  rw [tanProj, tanProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm b (x : V), mul_comm]

private lemma projected_sq (x : Sphere) (v : V) :
    ∑ i, ⟪v, tanProj x (east i)⟫ ^ 2 = ⟪v, v⟫ - ⟪v, (x : V)⟫ ^ 2 := by
  have h := resolution (tanProj x v) (tanProj x v)
  simp_rw [real_inner_comm (tanProj x v) (east _)] at h
  simp_rw [projected, sq]
  rw [h]
  simp only [tanProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, self, real_inner_comm (x : V) v]
  ring

private lemma projected_trace (x : Sphere) :
    ∑ i, ⟪tanProj x (east i), tanProj x (east i)⟫ = 2 := by
  have h (i : Fin 3) : ⟪tanProj x (east i), tanProj x (east i)⟫ =
      1 - ⟪(x : V), east i⟫ * ⟪east i, (x : V)⟫ := by
    have he : ⟪east i, east i⟫ = 1 := by simp [east]
    conv_lhs => rhs; rw [tanProj]
    rw [inner_sub_right, real_inner_smul_right, orthogonal, mul_zero, sub_zero,
      tanProj, inner_sub_left, real_inner_smul_left, he, mul_comm]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, resolution, self]
  norm_num

private lemma projected_cancel (x : Sphere) (v : V) :
    ∑ i, ⟪(x : V), east i⟫ * ⟪v, tanProj x (east i)⟫ = 0 := by
  simp_rw [projected, real_inner_comm (east _) (tanProj x v)]
  rw [resolution, real_inner_comm, orthogonal]

/-! ### Differentiating the squared length of a vector field -/

private lemma norm_deriv {F : V → V} (hF : DifferentiableAt ℝ F z) (u : V) :
    fderiv ℝ (fun y => ‖F y‖ ^ 2) z u = 2 * ⟪F z, fderiv ℝ F z u⟫ := by
  rw [hF.hasFDerivAt.norm_sq.fderiv]
  simp [two_smul, two_mul]

private lemma norm_second {F : V → V} (hF : ContDiffAt ℝ ∞ F z) (u : V) :
    ⟪fderiv ℝ (gradient (fun y => ‖F y‖ ^ 2)) z u, u⟫ =
      2 * (⟪F z, fderiv ℝ (fderiv ℝ F) z u u⟫ +
        ⟪fderiv ℝ F z u, fderiv ℝ F z u⟫) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  have h₁ := hF.differentiableAt (by simp)
  have h₂ := hd.differentiableAt (by simp)
  have hu := h₂.clm_apply (differentiableAt_const u)
  have he : (fun y => fderiv ℝ (fun w => ‖F w‖ ^ 2) y u) =ᶠ[𝓝 z]
      (fun y => 2 * ⟪F y, fderiv ℝ F y u⟫) := by
    have h : ContDiffAt ℝ 1 F z := hF.of_le (by simp)
    filter_upwards [h.eventually (by simp)] with y hy
    exact norm_deriv (hy.differentiableAt (by simp)) u
  rw [grad_pair ((grad_smooth (hF.norm_sq ℝ)).differentiableAt (by simp)), he.fderiv_eq,
    fderiv_const_mul (h₁.inner ℝ hu)]
  change 2 * fderiv ℝ (fun y => ⟪F y, fderiv ℝ F y u⟫) z u = _
  rw [fderiv_inner_apply ℝ h₁ hu, eval_deriv h₂]

private lemma norm_hess {F : V → V} (x : Sphere) (hF : ContDiffAt ℝ ∞ F x) (i : Fin 3) :
    let u := tanProj x (east i)
    1/2 * Hess (fun y => ‖F y‖ ^ 2) x i i =
      ⟪fderiv ℝ F x u, fderiv ℝ F x u⟫ +
      ⟪F x, fderiv ℝ (fderiv ℝ F) x u u⟫ -
      ⟪F x, fderiv ℝ F x x⟫ * ⟪u, u⟫ := by
  dsimp only [Hess]
  rw [norm_second hF, inner_gradient_left, norm_deriv (hF.differentiableAt (by simp))]
  ring

/-! ### The normal coefficient and the projected gradient -/

private def radial (g : Density) (y : V) : ℝ := ⟪gradient g y, y⟫

private def field (g : Density) (y : V) : V := tanProj y (gradient g y)

private lemma radial_smooth (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (radial g) z :=
  (grad_smooth hg).inner ℝ contDiffAt_id

private lemma field_smooth (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (field g) z :=
  (grad_smooth hg).sub ((radial_smooth hg).smul contDiffAt_id)

private lemma radial_deriv (hg : ContDiffAt ℝ ∞ g z) (u : V) :
    fderiv ℝ (radial g) z u = ⟪gradient g z, u⟫ + ⟪fderiv ℝ (gradient g) z u, z⟫ := by
  have hd := (grad_smooth hg).differentiableAt (by simp)
  exact (fderiv_inner_apply ℝ hd differentiableAt_id u).trans (by simp)

private lemma field_deriv (hG : DifferentiableAt ℝ (gradient g) z) (u : V) :
    fderiv ℝ (field g) z u =
      fderiv ℝ (gradient g) z u - (radial g z • u + fderiv ℝ (radial g) z u • z) := by
  have hr : DifferentiableAt ℝ (radial g) z := hG.inner ℝ differentiableAt_id
  have h := hG.hasFDerivAt.sub (hr.hasFDerivAt.smul (hasFDerivAt_id z))
  exact DFunLike.congr_fun h.fderiv u

private lemma field_second (hg : ContDiffAt ℝ ∞ g z) (u : V) :
    fderiv ℝ (fderiv ℝ (field g)) z u u =
      fderiv ℝ (fderiv ℝ (gradient g)) z u u -
        (fderiv ℝ (radial g) z u • u +
          (fderiv ℝ (radial g) z u • u + fderiv ℝ (fderiv ℝ (radial g)) z u u • z)) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (field g)) z := (field_smooth hg).fderiv_right (by simp)
  have hr : ContDiffAt ℝ ∞ (fderiv ℝ (radial g)) z :=
    (radial_smooth hg).fderiv_right (by simp)
  have he : (fun y => fderiv ℝ (field g) y u) =ᶠ[𝓝 z] fun y =>
      fderiv ℝ (gradient g) y u - (radial g y • u + fderiv ℝ (radial g) y u • y) := by
    have h : ContDiffAt ℝ 1 (gradient g) z := (grad_smooth hg).of_le (by simp)
    filter_upwards [h.eventually (by simp)] with y hy
    exact field_deriv (hy.differentiableAt (by simp)) u
  have hB := (grad_deriv_smooth hg).differentiableAt (by simp)
  have hR := hr.differentiableAt (by simp)
  have h₁ := (hB.clm_apply (differentiableAt_const u)).hasFDerivAt
  have h₂ := ((radial_smooth hg).differentiableAt (by simp)).hasFDerivAt.smul_const u
  have h₃ := (hR.clm_apply (differentiableAt_const u)).hasFDerivAt.smul (hasFDerivAt_id z)
  rw [← eval_deriv (hd.differentiableAt (by simp)), he.fderiv_eq]
  refine (DFunLike.congr_fun (h₁.sub (h₂.add h₃)).fderiv u).trans ?_
  change fderiv ℝ (fun y => fderiv ℝ (gradient g) y u) z u -
    (fderiv ℝ (radial g) z u • u +
      (fderiv ℝ (radial g) z u • u + fderiv ℝ (fun y => fderiv ℝ (radial g) y u) z u • z)) = _
  rw [eval_deriv hB, eval_deriv hR]

private lemma tangent_pair (g : Density) (x : Sphere) {u : V} (hu : ⟪u, (x : V)⟫ = 0) :
    ⟪gradient g x, u⟫ = ⟪tangential g x, u⟫ := by
  have h : ⟪(x : V), u⟫ = 0 := (real_inner_comm _ _).trans hu
  rw [tangential, inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero]

private lemma tangent_sq (g : Density) (x : Sphere) :
    ⟪tangential g x, tangential g x⟫ = qGrad g x :=
  real_inner_self_eq_norm_sq _

private lemma field_normal (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) {u : V}
    (hu : ⟪u, (x : V)⟫ = 0) :
    ⟪fderiv ℝ (field g) x u, (x : V)⟫ = -⟪tangential g x, u⟫ := by
  rw [field_deriv ((grad_smooth hg).differentiableAt (by simp)), inner_sub_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, self,
    radial_deriv hg, tangent_pair g x hu]
  ring

/- Projecting the output of the derivative discards its normal component. -/
private lemma hess_row (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) (i : Fin 3) :
    let u := tanProj x (east i)
    ∑ j, Hess g x i j ^ 2 =
      ⟪fderiv ℝ (field g) x u, fderiv ℝ (field g) x u⟫ - ⟪tangential g x, u⟫ ^ 2 := by
  have h (j : Fin 3) : Hess g x i j =
      ⟪fderiv ℝ (field g) x (tanProj x (east i)), tanProj x (east j)⟫ := by
    have hz : ⟪(x : V), tanProj x (east j)⟫ = 0 :=
      (real_inner_comm _ _).trans (orthogonal x _)
    rw [field_deriv ((grad_smooth hg).differentiableAt (by simp)), inner_sub_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, hz, mul_zero, add_zero]
    rfl
  dsimp only
  simp_rw [h]
  rw [projected_sq, field_normal x hg (orthogonal x _), neg_sq]

private lemma radial_pair (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) :
    ⟪field g x, fderiv ℝ (field g) x x⟫ = ⟪fderiv ℝ (gradient g) x (tangential g x), (x : V)⟫ := by
  rw [show field g x = tangential g x from rfl,
    field_deriv ((grad_smooth hg).differentiableAt (by simp)), inner_sub_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, tangent_orthogonal,
    mul_zero, mul_zero, add_zero, sub_zero, real_inner_comm]
  exact second_symm (hg.of_le (by simp)) _ _

private lemma field_second_pair (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) {u : V}
    (hu : ⟪u, (x : V)⟫ = 0) :
    ⟪field g x, fderiv ℝ (fderiv ℝ (field g)) x u u⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient g)) x (tangential g x) u, u⟫ -
      2 * (⟪tangential g x, u⟫ + ⟪fderiv ℝ (gradient g) x u, (x : V)⟫) * ⟪tangential g x, u⟫ := by
  rw [show field g x = tangential g x from rfl, field_second hg, inner_sub_right,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    tangent_orthogonal, radial_deriv hg, tangent_pair g x hu, real_inner_comm, third_symm hg]
  ring

private lemma energy_row (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) (i : Fin 3) :
    let u := tanProj x (east i)
    let v := tangential g x
    let B := fderiv ℝ (gradient g) (x : V)
    1/2 * Hess (qGrad g) x i i =
      (∑ j, Hess g x i j ^ 2) + ⟪fderiv ℝ (fderiv ℝ (gradient g)) x v u, u⟫ -
      2 * ⟪B u, (x : V)⟫ * ⟪v, u⟫ - ⟪v, u⟫ ^ 2 - ⟪B v, (x : V)⟫ * ⟪u, u⟫ := by
  refine (norm_hess x (field_smooth hg) i).trans ?_
  rw [hess_row x hg, field_second_pair x hg (orthogonal x _), radial_pair x hg]
  ring

/-! ### Differentiating the projected Hessian trace -/

private def axis (i : Fin 3) (y : V) : V := tanProj y (east i)

private lemma axis_diff (i : Fin 3) : DifferentiableAt ℝ (axis i) z := by
  exact (differentiableAt_const (east i)).sub
    ((innerSL ℝ (east i)).differentiableAt.smul differentiableAt_id)

private lemma axis_deriv (i : Fin 3) (v : V) :
    fderiv ℝ (axis i) z v = 0 - (⟪east i, z⟫ • v + ⟪east i, v⟫ • z) := by
  have h := (hasFDerivAt_const (east i) z (𝕜 := ℝ)).sub
    ((innerSL ℝ (east i)).hasFDerivAt.smul (hasFDerivAt_id z))
  exact DFunLike.congr_fun h.fderiv v

private lemma hess_diff (hg : ContDiffAt ℝ ∞ g z) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => Hess g y i i) z := by
  have hB := (grad_deriv_smooth hg).differentiableAt (by simp)
  have hr := (radial_smooth hg).differentiableAt (by simp)
  have hu := axis_diff (z := z) i
  exact ((hB.clm_apply hu).inner ℝ hu).sub (hr.mul (hu.inner ℝ hu))

private lemma hess_deriv (hg : ContDiffAt ℝ ∞ g z) (i : Fin 3) (v : V) :
    let u := axis i z
    let w := fderiv ℝ (axis i) z v
    let B := fderiv ℝ (gradient g) z
    fderiv ℝ (fun y => Hess g y i i) z v =
      ⟪fderiv ℝ (fderiv ℝ (gradient g)) z v u, u⟫ +
      2 * (⟪B w, u⟫ - radial g z * ⟪w, u⟫) - fderiv ℝ (radial g) z v * ⟪u, u⟫ := by
  intro u w B
  have hB := ((grad_deriv_smooth hg).differentiableAt (by simp)).hasFDerivAt
  have hr := ((radial_smooth hg).differentiableAt (by simp)).hasFDerivAt
  have hu := (axis_diff (z := z) i).hasFDerivAt
  have h := ((hB.clm_apply hu).inner ℝ hu).sub (hr.mul (hu.inner ℝ hu))
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  change ⟪B u, w⟫ + ⟪B w + fderiv ℝ (fderiv ℝ (gradient g)) z v u, u⟫ -
    (radial g z * (⟪u, w⟫ + ⟪w, u⟫) + ⟪u, u⟫ * fderiv ℝ (radial g) z v) = _
  have hs : ⟪B u, w⟫ = ⟪B w, u⟫ := second_symm (hg.of_le (by simp)) u w
  rw [hs, inner_add_left, real_inner_comm w u]
  ring

private lemma moving_axis (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) (i : Fin 3) :
    let u := axis i x
    let v := tangential g x
    let w := fderiv ℝ (axis i) x v
    let B := fderiv ℝ (gradient g) (x : V)
    ⟪B w, u⟫ - radial g x * ⟪w, u⟫ =
      -⟪(x : V), east i⟫ * ⟪B v - radial g x • v, u⟫ -
      ⟪B u, (x : V)⟫ * ⟪v, u⟫ := by
  intro u v w B
  have hu : ⟪(x : V), u⟫ = 0 := (real_inner_comm _ _).trans (orthogonal x _)
  have hv : ⟪east i, v⟫ = ⟪v, u⟫ := by
    change _ = ⟪tangential g x, east i - ⟪east i, (x : V)⟫ • (x : V)⟫
    rw [inner_sub_right, real_inner_smul_right, tangent_orthogonal, mul_zero, sub_zero]
    exact real_inner_comm _ _
  have hs : ⟪B x, u⟫ = ⟪B u, (x : V)⟫ := second_symm (hg.of_le (by simp)) _ _
  dsimp only [w]
  rw [axis_deriv, hv, real_inner_comm (x : V) (east i)]
  simp only [map_sub, map_zero, map_add, map_smul, inner_sub_left, inner_add_left,
    inner_zero_left, real_inner_smul_left, hs, hu]
  ring

/- The derivative of the moving frame leaves a term proportional to the
normal coordinate. Its trace vanishes by orthogonality. -/
private lemma comparison (x : Sphere) (hg : ContDiffAt ℝ ∞ g x) (i : Fin 3) :
    let u := tanProj x (east i)
    let v := tangential g x
    let b := fderiv ℝ (gradient g) x v - radial g x • v
    1/2 * Hess (qGrad g) x i i =
      (∑ j, Hess g x i j ^ 2) + qGrad g x * ⟪u, u⟫ - ⟪v, u⟫ ^ 2 +
      2 * (⟪(x : V), east i⟫ * ⟪b, u⟫) + fderiv ℝ (fun y => Hess g y i i) x v := by
  dsimp only
  rw [energy_row x hg, hess_deriv hg, moving_axis x hg, radial_deriv hg,
    tangent_pair g x (tangent_orthogonal g x), tangent_sq]
  unfold axis
  ring

private lemma lap_deriv (hg : ContDiffAt ℝ ∞ g z) (v : V) :
    fderiv ℝ (lap g) z v = ∑ i, fderiv ℝ (fun y => Hess g y i i) z v := by
  have h := fderiv_fun_sum (u := Finset.univ) (A := fun i y => Hess g y i i)
    (fun i _ => hess_diff hg i)
  unfold lap
  rw [h]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ v)
    (fun i => fderiv ℝ (fun y => Hess g y i i) z) Finset.univ

/-- Pointwise Bochner identity on the unit two-sphere. The curvature term is
the squared length of the spherical gradient. -/
theorem identity (g : Density) (hg : ∀ x : Sphere, ContDiffAt ℝ ∞ g x) (x : Sphere) :
    1/2 * lap (qGrad g) x = hessNorm g x + qGrad g x +
      ⟪tangential g x, tangential (lap g) x⟫ := by
  have hd : ⟪tangential g x, tangential (lap g) x⟫ =
      fderiv ℝ (lap g) x (tangential g x) := by
    rw [real_inner_comm, ← tangent_pair (lap g) x (tangent_orthogonal g x), inner_gradient_left]
  rw [hd, lap_deriv (hg x), lap, hessNorm, Finset.mul_sum]
  simp_rw [comparison x (hg x)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, projected_trace, projected_sq,
    tangent_orthogonal, tangent_sq, ← Finset.mul_sum, projected_cancel]
  ring

end
end Fisher.Bochner
