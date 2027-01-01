-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftFrame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- Infinitesimal translations, changes of log radius, and simultaneous
rotations of the incoming and outgoing directions. -/
inductive Mode
  | center (i : Fin 3)
  | dilation
  | spin (i : Fin 3)

abbrev State := (V × ℝ) × V × V

def state (x : V × ℝ) (p : Pair) : State := (x, p.1, p.2)

def direction : Bool → State → V
  | false, y => y.2.1
  | true, y => y.2.2

def velocity (s : ℝ) (o : Bool) (y : State) : V :=
  y.1.1 + (s * y.1.2) • direction o y

def vector (j : Mode) (y : State) : State :=
  match j with
  | .center i => ((east i, 0), 0, 0)
  | .dilation => ((0, y.1.2), 0, 0)
  | .spin i => ((0, 0), axis i y.2.1, axis i y.2.2)

def line (j : Mode) (y : State) (t : ℝ) := y + t • vector j y

@[simp] theorem line_zero (j : Mode) (y : State) : line j y 0 = y := by simp [line]

def speed (j : Mode) (s : ℝ) (o : Bool) (y : State) : V :=
  match j with
  | .center i => east i
  | .dilation => (s * y.1.2) • direction o y
  | .spin i => (s * y.1.2) • axis i (direction o y)

def acceleration (j : Mode) (s : ℝ) (o : Bool) (y : State) : V :=
  match j with
  | .center _ => 0
  | .dilation => (s * y.1.2) • direction o y
  | .spin i => (s * y.1.2) • axis i (axis i (direction o y))

def logSlope (g : Density) (j : Mode) (s : ℝ) (o : Bool) (y : State) : ℝ :=
  fderiv ℝ (logD g) (velocity s o y) (speed j s o y)

def curvature (g : Density) (j : Mode) (s : ℝ) (o : Bool) (y : State) : ℝ :=
  fderiv ℝ (fderiv ℝ (logD g)) (velocity s o y) (speed j s o y) (speed j s o y) +
  fderiv ℝ (logD g) (velocity s o y) (acceleration j s o y)

def product (g : Density) (o : Bool) (y : State) : ℝ :=
  g (velocity (1/2) o y) * g (velocity (-1/2) o y)

def slope (g : Density) (j : Mode) (o : Bool) (y : State) : ℝ :=
  logSlope g j (1/2) o y + logSlope g j (-1/2) o y

def bend (g : Density) (j : Mode) (y : State) : ℝ :=
  curvature g j (1/2) false y + curvature g j (-1/2) false y

def factor (j : Mode) (y : State) : ℝ :=
  match j with
  | .center _ => y.1.2 ^ 2 / 2
  | _ => 2

def current (g : Density) (j : Mode) (y : State) : ℝ :=
  factor j y * slope g j false y * (product g true y - product g false y)

def directional (j : Mode) (F : State → ℝ) (y : State) : ℝ :=
  deriv (F ∘ line j y) 0

def divergence (γ : ℝ) (J : Mode → State → ℝ) (y : State) : ℝ :=
  (∑ i, directional (.center i) (J (.center i)) y) +
  directional .dilation (J .dilation) y + (γ + 1) * J .dilation y +
  ∑ i, directional (.spin i) (J (.spin i)) y

theorem velocity_deriv (j : Mode) (s : ℝ) (o : Bool) (y : State) :
    HasDerivAt (velocity s o ∘ line j y) (speed j s o y) 0 := by
  have he : velocity s o ∘ line j y = fun t => velocity s o y + t • speed j s o y := by
    ext1 t
    cases j <;> cases o <;>
      simp [velocity, line, vector, direction, speed] <;> module
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (speed j s o y)).const_add (velocity s o y)

theorem speed_deriv (j : Mode) (s : ℝ) (o : Bool) (y : State) :
    HasDerivAt (speed j s o ∘ line j y) (acceleration j s o y) 0 := by
  have he : speed j s o ∘ line j y = fun t => speed j s o y + t • acceleration j s o y := by
    ext1 t
    cases j <;> cases o <;>
      simp [speed, line, vector, direction, acceleration] <;> module
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (acceleration j s o y)).const_add (speed j s o y)

variable {g : Density} {δ C : ℝ}

theorem Slice.log_smooth (h : Slice g δ C) : ContDiff ℝ ∞ (logD g) :=
  h.smooth.log fun v => (h.pos v).ne'

theorem Slice.slope_deriv (h : Slice g δ C) (j : Mode) (y : State) :
    HasDerivAt (slope g j false ∘ line j y) (bend g j y) 0 := by
  have aux (s : ℝ) : HasDerivAt (logSlope g j s false ∘ line j y)
      (curvature g j s false y) 0 := by
    have hd := ((smooth_fderiv h.log_smooth).differentiable (by simp) (velocity s false y)).hasFDerivAt
    have h' := hd.comp_hasDerivAt_of_eq 0 (velocity_deriv j s false y) (by simp)
    have hu := h'.clm_apply (speed_deriv j s false y)
    simp only [Function.comp_apply, line_zero] at hu
    exact hu
  exact (aux (1/2)).add (aux (-1/2))

theorem Slice.product_deriv (h : Slice g δ C) (j : Mode) (o : Bool) (y : State) :
    HasDerivAt (product g o ∘ line j y) (product g o y * slope g j o y) 0 := by
  have aux (s : ℝ) : HasDerivAt (g ∘ velocity s o ∘ line j y)
      (g (velocity s o y) * logSlope g j s o y) 0 := by
    have hv := h.pos (velocity s o y)
    have hd := (h.smooth.differentiable (by simp) (velocity s o y)).hasFDerivAt
    have he : g (velocity s o y) * logSlope g j s o y =
        fderiv ℝ g (velocity s o y) (speed j s o y) := by
      unfold logSlope logD
      rw [(hd.log hv.ne').fderiv]
      change g _ * ((g _)⁻¹ * _) = _
      exact mul_inv_cancel_left₀ hv.ne' _
    rw [he]
    exact hd.comp_hasDerivAt_of_eq 0 (velocity_deriv j s o y) (by simp)
  have hd := (aux (1/2)).mul (aux (-1/2))
  simp only [Function.comp_apply, line_zero] at hd
  convert hd using 1
  · rfl
  unfold product slope
  ring

theorem Slice.current_derivative (h : Slice g δ C) (j : Mode) (y : State) :
    directional j (current g j) y =
      factor j y * (bend g j y * (product g true y - product g false y) +
      slope g j false y * (product g true y * slope g j true y -
        product g false y * slope g j false y)) := by
  have h₁ := (h.slope_deriv j y).mul
    ((h.product_deriv j true y).sub (h.product_deriv j false y))
  have he : current g j ∘ line j y =
      fun t => factor j y * ((slope g j false ∘ line j y) t *
        ((product g true ∘ line j y) t - (product g false ∘ line j y) t)) := by
    ext t
    have hc : factor j (line j y t) = factor j y := by cases j <;> simp [factor, line, vector]
    simp only [Function.comp_apply, current, hc, mul_assoc]
  rw [directional, he]
  simpa only [Function.comp_apply, line_zero, Pi.mul_apply, Pi.sub_apply] using
    (h₁.const_mul (factor j y)).deriv

theorem Slice.current_smooth (h : Slice g δ C) (j : Mode) :
    ContDiff ℝ ∞ (current g j) := by
  have hv (s : ℝ) (o : Bool) : ContDiff ℝ ∞ (velocity s o) := by
    cases o <;> unfold velocity <;> simp only [direction] <;> fun_prop
  have hu (s : ℝ) (o : Bool) : ContDiff ℝ ∞ (speed j s o) := by
    cases j <;> cases o <;> unfold speed <;> dsimp [direction] <;> fun_prop
  have hp (o) : ContDiff ℝ ∞ (product g o) :=
    (h.smooth.comp (hv _ o)).mul (h.smooth.comp (hv _ o))
  have hl (s) : ContDiff ℝ ∞ (logSlope g j s false) :=
    ((smooth_fderiv h.log_smooth).comp (hv s false)).clm_apply (hu s false)
  have hc : ContDiff ℝ ∞ (factor j) := by cases j <;> unfold factor <;> fun_prop
  exact (hc.mul ((hl _).add (hl _))).mul ((hp true).sub (hp false))

end Fisher.BoltzLift
