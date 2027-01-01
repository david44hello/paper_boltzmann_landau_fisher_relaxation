-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftStatic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- A fixed positive background with polynomial tails of order twelve. -/
def background (v : V) : ℝ := ((1 + ‖v‖ ^ 2) ^ 6)⁻¹

def ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def regularize (n : ℕ) (f : Density) : Density := fun v => f v + ε n * background v

theorem ε_pos (n : ℕ) : 0 < ε n := by unfold ε; positivity

theorem ε_le (n : ℕ) : ε n ≤ 1 := by
  unfold ε
  rw [div_le_iff₀ (by positivity)]
  simp

theorem ε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem background_pos (v : V) : 0 < background v := by unfold background; positivity

theorem background_smooth : ContDiff ℝ ∞ background := by
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 6).inv fun v => by
    change (1 + ‖v‖ ^ 2) ^ 6 ≠ (0 : ℝ)
    positivity

theorem regularize_pos {f : Density} (hp : ∀ v, 0 < f v) (n : ℕ) (v : V) :
    0 < regularize n f v :=
  add_pos (hp v) (mul_pos (ε_pos n) (background_pos v))

theorem regularize_smooth {f : Density} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (regularize n f) := hf.add (contDiff_const.mul background_smooth)

theorem regularize_lim (f : Density) (v : V) :
    Tendsto (fun n => regularize n f v) atTop (𝓝 (f v)) := by
  simpa [regularize] using (ε_lim.mul_const (background v)).const_add (f v)

theorem regularize_fderiv {f : Density} (hf : Differentiable ℝ f) (n : ℕ) (v : V) :
    fderiv ℝ (regularize n f) v =
      fderiv ℝ f v + ε n • fderiv ℝ background v :=
  ((hf v).hasFDerivAt.add
    (((background_smooth.differentiable (by simp)) v).hasFDerivAt.const_smul (ε n))).fderiv

theorem regularize_fderiv_lim {f : Density} (hf : Differentiable ℝ f) (v : V) :
    Tendsto (fun n => fderiv ℝ (regularize n f) v) atTop (𝓝 (fderiv ℝ f v)) := by
  simp_rw [regularize_fderiv hf]
  simpa using (ε_lim.smul_const (fderiv ℝ background v)).const_add (fderiv ℝ f v)

theorem score_lim {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (v : V) :
    Tendsto (fun n => gradient (logD (regularize n f)) v) atTop (𝓝 (gradient (logD f) v)) := by
  have he (g : Density) (hg : ContDiff ℝ ∞ g) (h : 0 < g v) :
      fderiv ℝ (logD g) v = (g v)⁻¹ • fderiv ℝ g v :=
    (((hg.differentiable (by simp)) v).hasFDerivAt.log h.ne').fderiv
  unfold gradient
  simp_rw [he _ (regularize_smooth hf _) (regularize_pos hp _ _), he _ hf (hp v)]
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.tendsto.comp
    (((regularize_lim f v).inv₀ (hp v).ne').smul
      (regularize_fderiv_lim (hf.differentiable (by simp)) v))

theorem logGrad_lim {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) (ξ : Sphere) :
    Tendsto (fun n => logGrad (fiber (regularize n f) x) ξ) atTop (𝓝 (logGrad (fiber f x) ξ)) := by
  have hg : Tendsto (fun n => gradient (logD (fiber (regularize n f) x)) ξ) atTop
      (𝓝 (gradient (logD (fiber f x)) ξ)) := by
    simp_rw [gradient_log_fiber ((regularize_smooth hf _).differentiable (by simp))
      (regularize_pos hp _), gradient_log_fiber (hf.differentiable (by simp)) hp]
    exact tendsto_const_nhds.smul ((score_lim hf hp _).sub (score_lim hf hp _))
  exact hg.sub ((hg.inner tendsto_const_nhds).smul tendsto_const_nhds)

/-- The mixed coefficient is even although its individual summands need
not be. This lets the certificate control the whole mixed term. -/
def mixedFiber (f : Density) (x : V × ℝ) : Density := fun ξ =>
  f (x.1 + (x.2 / 2) • ξ) * background (x.1 - (x.2 / 2) • ξ) +
  background (x.1 + (x.2 / 2) • ξ) * f (x.1 - (x.2 / 2) • ξ)

theorem mixed_even (f : Density) (x : V × ℝ) : EvenSphere (mixedFiber f x) := by
  intro ξ
  simp only [mixedFiber, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem mixed_positive {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (x : V × ℝ) : PositiveSphere (mixedFiber f x) := by
  have ha := background_smooth
  have hc : ContDiff ℝ ∞ (mixedFiber f x) := by
    have hl : ContDiff ℝ ∞ (fun ξ : V => x.1 + (x.2 / 2) • ξ) := by fun_prop
    have hr : ContDiff ℝ ∞ (fun ξ : V => x.1 - (x.2 / 2) • ξ) := by fun_prop
    exact ((hf.comp hl).mul (ha.comp hr)).add ((ha.comp hl).mul (hf.comp hr))
  exact ⟨fun _ => hc.contDiffAt, fun _ => add_pos (mul_pos (hp _) (background_pos _))
    (mul_pos (background_pos _) (hp _))⟩

theorem fiber_expansion (n : ℕ) (f : Density) (x : V × ℝ) (ξ : V) :
    fiber (regularize n f) x ξ = fiber f x ξ +
      ε n * mixedFiber f x ξ + ε n ^ 2 * fiber background x ξ := by
  unfold fiber regularize mixedFiber
  ring

theorem fiber_lim (f : Density) (x : V × ℝ) (ξ : V) :
    Tendsto (fun n => fiber (regularize n f) x ξ) atTop (𝓝 (fiber f x ξ)) :=
  (regularize_lim f _).mul (regularize_lim f _)

private theorem quotient_sum (a b : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (a + b) ^ 2 / (A + B) ≤ a ^ 2 / A + b ^ 2 / B := by
  field_simp
  nlinarith only [sq_nonneg (a * B - b * A)]

theorem hell_sum {f g : Density} (hf : PositiveSphere f) (hg : PositiveSphere g)
    {c : ℝ} (hc : 0 < c) (p : Pair) :
    hellCost (fun v => f v + c * g v) p ≤ hellCost f p + c * hellCost g p := by
  have ha := add_pos (hf.2 p.2) (hf.2 p.1)
  have hb := add_pos (hg.2 p.2) (hg.2 p.1)
  have h := quotient_sum (f p.2 - f p.1) (c * (g p.2 - g p.1)) ha (mul_pos hc hb)
  unfold hellCost
  convert h using 1
  · congr 1 <;> ring
  · field_simp

theorem regularize_hell_bound {f : Density} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (n : ℕ) (x : V × ℝ) (p : Pair) :
    hellCost (fiber (regularize n f) x) p ≤
      hellCost (fiber f x) p + ε n * hellCost (mixedFiber f x) p +
        ε n ^ 2 * hellCost (fiber background x) p := by
  have hF := fiber_positive hf hp x
  have hM := mixed_positive hf hp x
  have hA := fiber_positive background_smooth background_pos x
  have hG : PositiveSphere (fun v => fiber f x v + ε n * mixedFiber f x v) :=
    ⟨fun ξ => (hF.1 ξ).add (contDiffAt_const.mul (hM.1 ξ)),
      fun ξ => add_pos (hF.2 ξ) (mul_pos (ε_pos n) (hM.2 ξ))⟩
  rw [show fiber (regularize n f) x = _ from funext (fiber_expansion n f x)]
  exact (hell_sum hG hA (pow_pos (ε_pos n) 2) p).trans
    (add_le_add_left (hell_sum hF hM (ε_pos n) p) _)

end Fisher.BoltzLift
