-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftTrace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def average (k : Kernel) (γ : ℝ) (F : State → ℝ) (x : V × ℝ) : ℝ :=
  x.2 ^ γ * ∫ p, F (state x p) * k (cosine p) ∂pairMeasure

def logPoint (x : V × ℝ) : V × ℝ := (x.1, Real.log x.2)

def boundary (k : Kernel) (γ : ℝ) (J : Mode → State → ℝ) (φ : V × ℝ → ℝ)
    (x : V × ℝ) : ℝ :=
  (∑ i, fderiv ℝ φ (logPoint x) (east i, 0) * average k γ (J (.center i)) x) +
    fderiv ℝ φ (logPoint x) (0, 1) * average k γ (J .dilation) x

/-- Green's formula against a compactly supported test in the center and
log radius. Simultaneous rotations preserve the angular measure. -/
def CompactGreen : Prop :=
  ∀ (γ : ℝ) (k : Kernel), Measurable k → (∃ B : ℝ, ∀ p, |k (cosine p)| ≤ B) →
    ∀ J : Mode → State → ℝ, (∀ j, ContDiff ℝ ∞ (J j)) →
    ∀ φ : V × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => φ (logPoint x) * average k γ (divergence γ J) x) polarVolume ∧
    (∫ x, φ (logPoint x) * average k γ (divergence γ J) x ∂polarVolume) =
      -∫ x, boundary k γ J φ x ∂polarVolume

theorem weighted_average {b : Kernel} (hb : AngularKernel b) (k : ℕ) (γ : ℝ)
    {F : State → ℝ} (hf : Continuous F) {A : ℝ} {m : ℕ}
    (hγ : 0 ≤ γ + m) (hγ' : γ + m ≤ 6)
    (h : ∀ x : V × ℝ, 0 < x.2 → ∀ p, ‖F (state x p)‖ ≤ A * x.2 ^ m * envelope x) :
    Integrable (average (boundedSymm b k) γ F) polarVolume := by
  have hs : Continuous (Function.uncurry state) := by unfold Function.uncurry state; fun_prop
  have hc : Measurable cosine := by unfold cosine; fun_prop
  have hm := (hf.comp hs).measurable.mul (((measurable_cutoff hb k).comp hc).comp
    (measurable_snd (α := V × ℝ)))
  let : IsProbabilityMeasure pairMeasure := by unfold pairMeasure; infer_instance
  have hm' : Measurable (average (boundedSymm b k) γ F) :=
    (measurable_snd.pow_const _).mul
      (hm.stronglyMeasurable.integral_prod_right' (ν := pairMeasure)).measurable
  refine ((polar_envelope hγ hγ').const_mul (A * k)).mono' hm'.aestronglyMeasurable ?_
  filter_upwards [positive_radius] with x hx
  have he (p) : ‖F (state x p) * boundedSymm b k (cosine p)‖ ≤ A * x.2 ^ m * envelope x * k := by
    rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg hb k p)]
    exact mul_le_mul (h x hx p) (min_le_right _ _) (cutoff_nonneg hb k p)
      ((norm_nonneg _).trans (h x hx p))
  unfold average
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall he))
    (Real.rpow_nonneg hx.le _)).trans ?_
  rw [Real.rpow_add hx, Real.rpow_natCast, probReal_univ, mul_one]
  exact le_of_eq (by ring)

variable {g : Density} {δ C : ℝ}

theorem Slice.log_bound (h : Slice g δ C) (v : V) : ‖gradient (logD g) v‖ ≤ C / δ := by
  unfold gradient logD
  rw [LinearIsometryEquiv.norm_map, ((h.smooth.differentiable (by simp) v).hasFDerivAt.log
    (h.pos v).ne').fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (h.pos v).le),
    inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (h.decay.first v) (h.pos v).le).trans (h.ratio v)

theorem Slice.center_integrable {b : Kernel} {γ : ℝ} (h : Slice g δ C)
    (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) (i : Fin 3) :
    Integrable (average (boundedSymm b k) γ (current g (.center i))) polarVolume := by
  refine weighted_average hb k γ (h.current_smooth _).continuous (A := C / δ * 6 * (4 ^ 6 * C ^ 2))
    (m := 4) (by norm_num; linarith) (by norm_num; linarith) ?_
  intro x hx p
  have hs : |⟪centerScore g x p.1, east i⟫| ≤ C / δ + C / δ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [east_norm, mul_one, centerScore]
    exact (norm_add_le _ _).trans (add_le_add (h.log_bound _) (h.log_bound _))
  rw [current, slope_center, product_false, product_swap, Real.norm_eq_abs, abs_mul, abs_mul]
  change |x.2 ^ 2 / 2| * _ * _ ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ x.2 ^ 2 / 2)]
  have hJ := jump_bound h.decay h.smooth x hx p.1 p.2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x.2 ^ 2 / 2))
    hJ (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans hs))).trans ?_
  unfold chordBound
  exact le_of_eq (by ring)

theorem Slice.dilation_integrable {b : Kernel} {γ : ℝ} (h : Slice g δ C)
    (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) :
    Integrable (average (boundedSymm b k) γ (current g .dilation)) polarVolume := by
  refine weighted_average hb k γ (h.current_smooth _).continuous
    (A := 2 * (C / δ) * 6 * (4 ^ 6 * C ^ 2))
    (m := 3) (by norm_num; linarith) (by norm_num; linarith) ?_
  intro x hx p
  have hs : |dilationScore (fiber g x) p.1| ≤ x.2 / 2 * (C / δ + C / δ) := by
    unfold dilationScore
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sphere_unit, mul_one, gradient_log_fiber (h.smooth.differentiable (by simp)) h.pos,
      norm_smul, Real.norm_of_nonneg (half_pos hx).le]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (h.log_bound _) (h.log_bound _))) (by positivity)
  rw [current, h.slope_radial, product_false, product_swap, Real.norm_eq_abs, abs_mul, abs_mul]
  change |(2:ℝ)| * _ * _ ≤ _
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hJ := jump_bound h.decay h.smooth x hx p.1 p.2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    hJ (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hs))).trans ?_
  unfold chordBound
  exact le_of_eq (by ring)

end Fisher.BoltzLift
