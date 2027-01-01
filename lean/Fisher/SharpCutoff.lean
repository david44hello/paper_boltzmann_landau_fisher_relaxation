-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Angular
public import Fisher.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Sharp

/-- Uniform bounds on the density, with no normalization condition. -/
def InRange (f : Density) : Prop :=
  ∀ x : Sphere, f x ∈ Icc (1/2 : ℝ) (3/2)

/-- A measurable bounded nonnegative angular kernel. -/
def Cutoff (b : Kernel) (B : ℝ) : Prop :=
  Measurable b ∧ ∀ c ∈ Icc (-1:ℝ) 1, b c ∈ Icc 0 B

lemma cost_upper (u v x y : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hy : ⟪y,v⟫ = 0) :
    cost u v x y ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  have h := cost_nonneg u v x (-y) hu hv (by rw [inner_neg_left, hy, neg_zero])
  rw [cost, norm_neg, inner_neg_left] at h
  unfold cost
  linarith

variable {f : Density} {b : Kernel} {B : ℝ}

lemma continuous_on_sphere (hf : PositiveSphere f) : Continuous fun x : Sphere => f x :=
  continuous_iff_continuousAt.mpr fun x =>
    (hf.1 x).continuousAt.comp continuous_subtypeVal.continuousAt

lemma continuous_logGrad (hf : PositiveSphere f) : Continuous (logGrad f) := by
  have hg : Continuous fun x : Sphere => gradient (fun v => Real.log (f v)) x := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h := ((hf.1 x).log (hf.2 x).ne').continuousAt_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.comp
      (h.comp continuous_subtypeVal.continuousAt)
  exact hg.sub ((hg.inner (𝕜 := ℝ) continuous_subtypeVal).smul continuous_subtypeVal)

lemma continuous_jumpCost (hf : PositiveSphere f) : Continuous (jumpCost f) := by
  have hg := continuous_logGrad hf
  have h := continuous_on_sphere hf
  unfold jumpCost
  refine Continuous.div_const (Continuous.mul ?_ (h.comp continuous_fst)) _
  unfold cost transport
  fun_prop

lemma measurable_pairCost (hf : PositiveSphere f) (hb : Measurable b) :
    Measurable (pairCost (jumpCost f) b) :=
  (continuous_jumpCost hf).measurable.mul (hb.comp
    (show Continuous cosine by unfold cosine; fun_prop).measurable)

lemma measurable_hellinger (hf : PositiveSphere f) (hb : Measurable b) :
    Measurable (pairCost (hellCost f) b) := by
  have h := (continuous_on_sphere hf).measurable
  have h₁ : Measurable (fun p : Pair => f p.1) := h.comp measurable_fst
  have h₂ : Measurable (fun p : Pair => f p.2) := h.comp measurable_snd
  exact (((h₂.sub h₁).pow_const 2).div (h₂.add h₁)).mul
    (hb.comp (show Continuous cosine by unfold cosine; fun_prop).measurable)

lemma hellinger_le_sq (hr : InRange f) (p : Pair) :
    hellCost f p ≤ (f p.2 - f p.1)^2 := by
  have h : 1 ≤ f p.2 + f p.1 := by linarith [(hr p.2).1, (hr p.1).1]
  exact div_le_self (sq_nonneg _) h

lemma cutoff_hellinger (hf : PositiveSphere f) (hr : InRange f) (hb : Cutoff b B) :
    Integrable (pairCost (hellCost f) b) pairMeasure := by
  refine (integrable_const (μ := surf.prod surf) B).mono'
    (measurable_hellinger hf hb.1).aestronglyMeasurable ?_
  filter_upwards with p
  have h := hb.2 _ (cosine_mem p)
  have hd : (f p.2 - f p.1)^2 ≤ 1 := by
    obtain ⟨hl, hu⟩ := hr p.1
    obtain ⟨hl', hu'⟩ := hr p.2
    have h₁ : -1 ≤ f p.2 - f p.1 := by linarith
    simpa using sq_le_sq' h₁ (by linarith : f p.2 - f p.1 ≤ 1)
  unfold pairCost
  rw [Real.norm_of_nonneg (mul_nonneg (hellCost_nonneg hf p) h.1)]
  exact (mul_le_of_le_one_left h.1 ((hellinger_le_sq hr p).trans hd)).trans h.2

def energy (f : Density) (x : Sphere) : ℝ := ‖logGrad f x‖^2 * f x

lemma integrable_energy (hf : PositiveSphere f) : Integrable (energy f) surf :=
  (((continuous_logGrad hf).norm.pow 2).mul (continuous_on_sphere hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mass_bounds (hf : PositiveSphere f) (hr : InRange f) :
    sMass f ∈ Icc (1/2:ℝ) (3/2) := by
  have hi : Integrable (fun x : Sphere => f x) surf :=
    (continuous_on_sphere hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · simpa [sMass] using integral_mono (integrable_const (1/2:ℝ)) hi (fun x => (hr x).1)
  · simpa [sMass] using integral_mono hi (integrable_const (3/2:ℝ)) (fun x => (hr x).2)

lemma cutoff_pointwise (hf : PositiveSphere f) (hr : InRange f) (hb : Cutoff b B)
    (p : Pair) : pairCost (jumpCost f) b p ≤ B * (energy f p.1 + 3 * energy f p.2) := by
  have hc := cost_upper (p.2 : V) p.1 (logGrad f p.2) (logGrad f p.1)
    (sphere_unit _) (sphere_unit _) (tangent_orthogonal _ _)
  have hd : f p.1 ≤ 3 * f p.2 := by linarith [(hr p.1).2, (hr p.2).1]
  have h := hb.2 _ (cosine_mem p)
  unfold pairCost
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right h.2 (jumpCost_nonneg hf p)).trans
    (mul_le_mul_of_nonneg_left ?_ (h.1.trans h.2))
  unfold jumpCost energy
  linarith only [mul_le_mul_of_nonneg_right hc (hf.2 p.1).le,
    mul_le_mul_of_nonneg_left hd (sq_nonneg ‖logGrad f p.2‖)]

/-- The bounded kernel estimate of Proposition 4.3(b), also for non-even densities. -/
theorem cutoff_bound (hf : PositiveSphere f) (hr : InRange f) (hb : Cutoff b B) :
    FinitePair b f ∧ jumpK b f ≤ 4 * B * sFisher f := by
  have hi := integrable_energy hf
  have hu : Integrable (fun p : Pair => B * (energy f p.1 + 3 * energy f p.2)) pairMeasure :=
    ((hi.comp_fst surf).add ((hi.comp_snd surf).const_mul 3)).const_mul B
  have hm := cutoff_pointwise hf hr hb
  have hk : Integrable (pairCost (jumpCost f) b) pairMeasure :=
    hu.mono' (measurable_pairCost hf hb.1).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (show 0 ≤ pairCost (jumpCost f) b p from
          mul_nonneg (jumpCost_nonneg hf p) (hb.2 _ (cosine_mem p)).1)]
        exact hm p)
  refine ⟨⟨hk, cutoff_hellinger hf hr hb⟩, (integral_mono hk hu hm).trans_eq ?_⟩
  rw [pairMeasure, integral_const_mul, integral_add (hi.comp_fst surf)
    ((hi.comp_snd surf).const_mul 3), integral_const_mul, integral_fun_fst, integral_fun_snd]
  simp [energy, sFisher]
  ring

/-- The homogeneous quantity in the proposed superlinear inequality. -/
def power (θ : ℝ) (f : Density) : ℝ :=
  sMass f ^ (-θ) * sFisher f ^ (1 + θ)

lemma power_eq (hf : PositiveSphere f) {θ : ℝ} (ht : 0 ≤ θ) :
    power θ f = sFisher f * (sFisher f / sMass f) ^ θ := by
  have hI := sFisher_nonneg hf
  have hM := sMass_positive hf
  rcases hI.eq_or_lt with h | h
  · simp [power, ← h, Real.zero_rpow (show 1 + θ ≠ 0 by linarith)]
  rw [power, Real.div_rpow hI hM.le, Real.rpow_add h, Real.rpow_one, Real.rpow_neg hM.le]
  ring

/-- An upper bound at exponent `s` rules out every larger exponent along
any family with diverging Fisher information per unit mass. -/
theorem obstruction {F : ℕ → Density} {s θ C c : ℝ}
    (hs : 0 ≤ s) (hθ : s < θ) (hc : 0 < c)
    (hu : Tendsto (fun n => sFisher (F n) / sMass (F n)) atTop atTop)
    (hf : ∀ᶠ n in atTop, PositiveSphere (F n))
    (hk : ∀ᶠ n in atTop, jumpK b (F n) ≤ C * power s (F n)) :
    ∀ᶠ n in atTop, jumpK b (F n) < c * power θ (F n) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hθ)).comp hu
  filter_upwards [hf, hk, hu.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (C/c))] with n hn hnK hnU hnT
  let u := sFisher (F n) / sMass (F n)
  change 0 < u at hnU
  change C/c < u ^ (θ-s) at hnT
  have hi : 0 < sFisher (F n) := by
    simpa using (lt_div_iff₀ (sMass_positive hn)).mp hnU
  refine hnK.trans_lt ?_
  rw [power_eq hn hs, power_eq hn (hs.trans hθ.le)]
  calc
    _ < c * u ^ (θ-s) * (sFisher (F n) * u ^ s) := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      rw [mul_comm c]
      exact (div_lt_iff₀ hc).mp hnT
    _ = c * (sFisher (F n) * u ^ θ) := by
      rw [Real.rpow_sub hnU]
      field_simp

theorem cutoff_obstruction {F : ℕ → Density} {θ c : ℝ} (hb : Cutoff b B)
    (hθ : 0 < θ) (hc : 0 < c)
    (hu : Tendsto (fun n => sFisher (F n) / sMass (F n)) atTop atTop)
    (hf : ∀ᶠ n in atTop, PositiveSphere (F n) ∧ InRange (F n)) :
    ∀ᶠ n in atTop, jumpK b (F n) < c * power θ (F n) := by
  refine obstruction le_rfl hθ hc hu (hf.mono fun _ h => h.1) (C := 4*B) ?_
  filter_upwards [hf] with n hn
  simpa [power] using (cutoff_bound hn.1 hn.2 hb).2

end Fisher.Sharp
