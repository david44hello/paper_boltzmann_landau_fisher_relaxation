-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationGreen
public import Fisher.RoundSmooth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.EvenGap

open Variation

/-- Negative Laplace–Beltrami operator, using ambient representatives. -/
def L (f : Density) : Density := fun x => -lap f x

/-- The real spherical pairing. -/
def pair (f g : Density) : ℝ := ∫ x : Sphere, f x * g x ∂surf

variable {f g u v : Density}

lemma smooth_L (hf : Smooth f) : Smooth (L f) :=
  fun x => ((round_smooth hf).1 x).neg

lemma smooth_add (hf : Smooth f) (hg : Smooth g) : Smooth (f + g) :=
  fun x => (hf x).add (hg x)

lemma smooth_sub (hf : Smooth f) (hg : Smooth g) : Smooth (f - g) :=
  fun x => (hf x).sub (hg x)

lemma smooth_smul (c : ℝ) (hf : Smooth f) : Smooth (c • f) :=
  fun x => contDiffAt_const.mul (hf x)

lemma pair_comm (f g : Density) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm (f _)]

lemma pair_add (hf : Smooth f) (hg : Smooth g) (hu : Smooth u) :
    pair (f + g) u = pair f u + pair g u := by
  simp only [pair, Pi.add_apply, add_mul]
  exact integral_add (int_sphere (hf.one.cont.mul hu.one.cont))
    (int_sphere (hg.one.cont.mul hu.one.cont))

lemma pair_sub (hf : Smooth f) (hg : Smooth g) (hu : Smooth u) :
    pair (f - g) u = pair f u - pair g u := by
  simp only [pair, Pi.sub_apply, sub_mul]
  exact integral_sub (int_sphere (hf.one.cont.mul hu.one.cont))
    (int_sphere (hg.one.cont.mul hu.one.cont))

lemma pair_smul (c : ℝ) (f g : Density) : pair (c • f) g = c * pair f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma pair_self (f : Density) : 0 ≤ pair f f :=
  integral_nonneg fun _ => mul_self_nonneg _

lemma pair_green (hf : Smooth f) (hg : Smooth g) :
    pair (L f) g = ∫ x : Sphere, ⟪tangential f x, tangential g x⟫ ∂surf := by
  have h := green hf hg.one
  unfold Green at h
  simp only [pair, L, neg_mul, integral_neg, h, neg_neg]

lemma pair_L (hf : Smooth f) (hg : Smooth g) : pair f (L g) = pair g (L f) := by
  rw [pair_comm f, pair_comm g, pair_green hg hf, pair_green hf hg]
  simp_rw [real_inner_comm (tangential g _)]

lemma pair_LL (hf : Smooth f) (hg : Smooth g) :
    pair f (L (L g)) = pair (L f) (L g) := by
  rw [pair_L hf (smooth_L hg), pair_comm (L g)]

/-- Weak eigenfunction identity, independent of the chosen extension off the sphere. -/
def Eigen (a : ℝ) (u : Density) : Prop :=
  ∀ φ, Smooth φ → pair u (L φ) = a * pair u φ

/-- Each step adds a single degree, starting with degree two. -/
def rate (n : ℕ) : ℝ := (n + 2 : ℝ) * (n + 3 : ℝ)

lemma rate_ge (n : ℕ) : 6 ≤ rate n := by
  unfold rate
  nlinarith [show (0 : ℝ) ≤ n by positivity]

lemma rate_strict (n : ℕ) : rate n < rate (n+1) := by
  unfold rate
  push_cast
  linarith [show (0 : ℝ) ≤ n by positivity]

/-- A finite sum of modes of degrees zero and two through n+1.
The degree-one component has been excluded. -/
inductive Modes : ℕ → Density → Prop
  | base {u : Density} (hu : Smooth u) (he : Eigen 0 u) : Modes 0 u
  | step {n : ℕ} {u v : Density} (hu : Modes n u) (hv : Smooth v)
      (he : Eigen (rate n) v) : Modes (n+1) (u + v)

lemma Modes.smooth {n : ℕ} (h : Modes n u) : Smooth u := by
  induction h with
  | base hu _ => exact hu
  | step _ hv _ ih => exact smooth_add ih hv

variable {a : ℝ} {n : ℕ}

lemma Eigen.smul (he : Eigen a u) (c : ℝ) : Eigen a (c • u) := by
  intro φ hφ
  rw [pair_smul, he φ hφ, pair_smul]
  ring

/-- On the lower degrees, a scalar above the spectrum minus the positive
Laplacian can be inverted one mode at a time. -/
lemma Modes.solve (hu : Modes n u) (ha : rate n ≤ a) (c : ℝ) :
    ∃ w, Modes n w ∧ ∀ φ, Smooth φ →
      pair w (L φ) = a * pair w φ - c * pair u φ := by
  induction hu with
  | @base u hs he =>
    have hpos : 0 < a := by linarith [rate_ge 0]
    refine ⟨(c / a) • u, .base (smooth_smul _ hs) (he.smul _), ?_⟩
    intro φ hφ
    rw [pair_smul, he φ hφ, pair_smul]
    field_simp
    ring
  | @step n u v hu hv he ih =>
    have hlt := (rate_strict n).trans_le ha
    obtain ⟨w, hw, hwφ⟩ := ih hlt.le
    let d := c / (a - rate n)
    have hds := smooth_smul d hv
    refine ⟨w + d • v, .step hw hds (he.smul d), ?_⟩
    intro φ hφ
    rw [pair_add hw.smooth hds (smooth_L hφ), pair_add hw.smooth hds hφ,
      pair_add hu.smooth hv hφ, hwφ φ hφ, pair_smul, pair_smul, he φ hφ]
    have hd : d * (a - rate n) = c := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
    linear_combination -pair v φ * hd

/-- A triangular Laplacian relation adds at most one new eigenvalue. -/
lemma Modes.lift (hu : Modes n u) (hv : Smooth v) (c : ℝ)
    (h : ∀ φ, Smooth φ → pair v (L φ) = rate n * pair v φ - c * pair u φ) :
    Modes (n+1) v := by
  obtain ⟨w, hw, hwφ⟩ := hu.solve le_rfl c
  have he : Eigen (rate n) (v - w) := by
    intro φ hφ
    rw [pair_sub hv hw.smooth (smooth_L hφ), pair_sub hv hw.smooth hφ, h φ hφ, hwφ φ hφ]
    ring
  have hsum : w + (v - w) = v := by abel
  exact hsum ▸ hw.step (smooth_sub hv hw.smooth) he

lemma Modes.orthogonal (hu : Modes n u) (hv : Smooth v) (he : Eigen (rate n) v) :
    pair v u = 0 := by
  obtain ⟨w, hw, hwφ⟩ := hu.solve le_rfl 1
  have h := hwφ v hv
  rw [pair_L hw.smooth hv, he w hw.smooth, pair_comm w, pair_comm u] at h
  linarith

private def form (u v : Density) : ℝ := pair u (L (L v)) - 6 * pair u (L v)

private lemma form_comm (hu : Smooth u) (hv : Smooth v) : form u v = form v u := by
  rw [form, form, pair_LL hu hv, pair_LL hv hu, pair_comm (L u), pair_L hu hv]

private lemma form_add (hu : Smooth u) (hv : Smooth v) (hf : Smooth f) :
    form (u + v) f = form u f + form v f := by
  unfold form
  rw [pair_add hu hv (smooth_L (smooth_L hf)), pair_add hu hv (smooth_L hf)]
  ring

private lemma form_eigen (he : Eigen a u) (hv : Smooth v) :
    form u v = a * (a - 6) * pair u v := by
  rw [form, he _ (smooth_L hv), he _ hv]
  ring

private lemma Modes.nonneg (hu : Modes n u) : 0 ≤ form u u := by
  induction hu with
  | base hs he => simp [form_eigen he hs]
  | @step n u v hu hv he ih =>
    have hs := hu.smooth
    have hs' := smooth_add hs hv
    rw [form_add hs hv hs', form_comm hs hs', form_comm hv hs',
      form_add hs hv hs, form_add hs hv hv, form_comm hs hv,
      form_eigen he hs, hu.orthogonal hv he, mul_zero, add_zero, zero_add,
      form_eigen he hv]
    have hn := rate_ge n
    exact add_nonneg ih (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hn)) (pair_self v))

/-- The sharp gap on any such finite sum, in weak form. -/
theorem Modes.gap (hu : Modes n u) : 6 * pair u (L u) ≤ pair u (L (L u)) :=
  sub_nonneg.mp hu.nonneg

end Fisher.EvenGap
