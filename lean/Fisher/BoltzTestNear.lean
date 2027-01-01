-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzTestExchange
public import Fisher.BoltzTestMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzTest
open Povzner

def closePairs : Set (V × V) := {z | ‖z.1-z.2‖ < 1}

theorem closePairs_measurable : MeasurableSet closePairs :=
  measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const

def closeEvent (γ : ℝ) (b : Kernel) (ψ f : Density) (e : Event) :=
  if pre e ∈ closePairs then weakEvent γ b ψ f e else 0

theorem close_reverse (e : Event) : pre (reverseEvent e) ∈ closePairs ↔ pre e ∈ closePairs := by
  change ‖post e.1.1 e.1.2 e.2 - post e.1.1 e.1.2 (-e.2)‖ < 1 ↔ ‖e.1.1-e.1.2‖ < 1
  rw [post_difference, norm_smul, Real.norm_of_nonneg (norm_nonneg _), sphere_unit, mul_one]

theorem angularMass_reverse (b : Kernel) (f : Density) (e : Event) :
    angularMass b f (reverseEvent e) =
      (1 - angle e.1.1 e.1.2 e.2 ^ 2) * symm b (angle e.1.1 e.1.2 e.2) * pairDensity f (after e) := by
  let d := fun c => (1-c^2) * b c
  have he (c) : symm d c = (1 - c ^ 2) * symm b c := by
    unfold symm d
    rw [neg_sq]
    ring
  have h := reverse_section 0 d e
  simp only [crossSection, Real.rpow_zero, one_mul, he] at h
  unfold angularMass
  rw [h]
  rfl

theorem entropy_positive {b : Kernel} {f : Density} (hb : AngularKernel b)
    (hp : ∀ v, 0 < f v) (γ : ℝ) (e : Event) : 0 ≤ entropyIntegrand γ b f e :=
  mul_nonneg (cross_nonneg hb _ _) (entropy_nonneg (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _)))

theorem small_speed {γ : ℝ} (hγ : -3 < γ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    r ^ γ * r ^ 4 ≤ 1 := by
  rcases hr.eq_or_lt with h | h
  · subst r; norm_num
  rw [← Real.rpow_natCast r 4, ← Real.rpow_add h]
  exact Real.rpow_le_one hr hr'.le (by norm_num; linarith)

theorem weighted_square {b : Kernel} {γ : ℝ} {ψ : Density} (hb : AngularKernel b)
    (hγ : -3 < γ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (n : ℕ) (e : Event) (he : pre e ∈ closePairs) :
    crossSection γ (boundedSymm b n) e * change ψ e ^ 2 ≤
      2 * hessianSup ψ ^ 2 * ((1 - angle e.1.1 e.1.2 e.2 ^ 2) *
        symm b (angle e.1.1 e.1.2 e.2)) := by
  let c := angle e.1.1 e.1.2 e.2
  let r := ‖e.1.1 - e.1.2‖
  have hn : 0 ≤ boundedSymm b n c := bounded_nonneg hb n (angle_range e.1 e.2)
  have hu : r ^ γ * r ^ 4 * boundedSymm b n c ≤ symm b c :=
    (mul_le_of_le_one_left hn (small_speed hγ (norm_nonneg _) he)).trans (min_le_left _ _)
  have hh : 0 ≤ 1 - c ^ 2 := sine_sq_nonneg e
  have hv := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg (hessianSup ψ)) hh)
  refine (mul_le_mul_of_nonneg_left (change_sq hs hc e)
    (cross_nonneg (Povzner.truncated hb n).1 γ e)).trans ?_
  rw [crossSection, symm_bounded, scale]
  dsimp only [c,r] at hv
  linarith only [hv]

/-- A free Young parameter avoids any division by the dissipation or by
the Hessian norm. The right side uses the full entropy integrand. -/
theorem near_young {b : Kernel} {γ : ℝ} {ψ f : Density}
    (hb : AngularKernel b) (hγ : -3 < γ) (hp : ∀ v, 0 < f v)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (n : ℕ) (M : ℝ) (e : Event) :
    2 * M * (closeEvent γ (boundedSymm b n) ψ f e +
      closeEvent γ (boundedSymm b n) ψ f (reverseEvent e)) ≤
      M ^ 2 * entropyIntegrand γ b f e + 2 * hessianSup ψ ^ 2 *
        (angularMass b f e + angularMass b f (reverseEvent e)) := by
  have hE := mul_nonneg (sq_nonneg M) (entropy_positive hb hp γ e)
  by_cases he : pre e ∈ closePairs
  · rw [closeEvent, closeEvent, ite_eq_left he, ite_eq_left ((close_reverse e).mpr he),
      weakEvent, weakEvent, change_reverse, (mass_reverse _ _ _ _).1, angularMass_reverse]
    have hu : 0 < pairDensity f (pre e) := mul_pos (hp _) (hp _)
    have hv : 0 < pairDensity f (after e) := mul_pos (hp _) (hp _)
    have hl : crossSection γ (boundedSymm b n) e ≤ crossSection γ b e := by
      rw [crossSection, crossSection, symm_bounded]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    have h₁ := mul_le_mul_of_nonneg_left (log_young hu hv M (change ψ e))
      (cross_nonneg (Povzner.truncated hb n).1 γ e)
    have h₂ := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg M) (entropy_nonneg hu hv))
    have h₃ := mul_le_mul_of_nonneg_right (weighted_square hb hγ hs hc n e he) (add_pos hu hv).le
    unfold massIn massOut entropyIntegrand angularMass
    linarith only [h₁, h₂, h₃]
  · have hr : pre (reverseEvent e) ∉ closePairs := mt (close_reverse e).mp he
    simp only [closeEvent, ite_eq_right he, ite_eq_right hr, add_zero, mul_zero]
    exact add_nonneg hE (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (hessianSup ψ)))
      (add_nonneg (angularMass_nonneg hb hp _) (angularMass_nonneg hb hp _)))

theorem close_integrable {b : Kernel} {γ : ℝ} {ψ f : Density}
    (hi : Integrable (weakEvent γ b ψ f) eventMeasure) :
    Integrable (closeEvent γ b ψ f) eventMeasure :=
  hi.indicator (measurable_fst closePairs_measurable)

theorem near_integral {b : Kernel} {γ : ℝ} {ψ f : Density}
    (hb : AngularKernel b) (hγ : -3 < γ) (hp : ∀ v, 0 < f v) (hm : Measurable f)
    (hn : Normalized f) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hE : Integrable (entropyIntegrand γ b f) eventMeasure)
    (n : ℕ) (hi : Integrable (weakEvent γ (boundedSymm b n) ψ f) eventMeasure) (M : ℝ) :
    M * (∫ e, closeEvent γ (boundedSymm b n) ψ f e ∂eventMeasure) ≤
      M ^ 2 * dissipation γ b f + hessianSup ψ ^ 2 * B₂ b := by
  let U := closeEvent γ (boundedSymm b n) ψ f
  let G := angularMass b f
  obtain ⟨hg, hG⟩ := angularMass_integral hb hp hm hn
  have hg' : Integrable (fun e => G (reverseEvent e)) eventMeasure :=
    reverse_preserving.integrable_comp_of_integrable hg
  have hu : Integrable U eventMeasure := close_integrable hi
  have hu' : Integrable (fun e => U (reverseEvent e)) eventMeasure :=
    reverse_preserving.integrable_comp_of_integrable hu
  have hgg : Integrable (fun e => G e + G (reverseEvent e)) eventMeasure := hg.add hg'
  have huu : Integrable (fun e => U e + U (reverseEvent e)) eventMeasure := hu.add hu'
  have h := integral_mono (huu.const_mul (2*M))
    ((hE.const_mul (M^2)).add (hgg.const_mul (2 * hessianSup ψ ^ 2)))
    (near_young hb hγ hp hs hc n M)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hu hu', map_integral reverse_preserving hu,
    integral_add (hE.const_mul _) (hgg.const_mul _), integral_const_mul, integral_const_mul,
    integral_add hg hg', map_integral reverse_preserving hg, hG] at h
  change M * (∫ e, U e ∂eventMeasure) ≤ _
  unfold dissipation
  linarith only [h]

private theorem optimize {I D H B : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (h : ∀ M : ℝ, M * I ≤ M ^ 2 * D + H ^ 2 * B) :
    |I| ≤ (1 + B) * H * (Real.sqrt D + 1) := by
  have h₁ (M : ℝ) : M * I ≤ M ^ 2 * (D+1) + H ^ 2 * B := by
    linarith only [h M, sq_nonneg M]
  have h₂ := h₁ (I / (2*(D+1)))
  have h₃ : I ^ 2 ≤ 4 * B * H ^ 2 * (D+1) := by
    field_simp at h₂
    linarith only [h₂]
  have h₄ : 4 * B ≤ (1+B)^2 := by nlinarith [sq_nonneg (1-B)]
  have h₅ : D+1 ≤ (Real.sqrt D + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt hD, Real.sqrt_nonneg D]
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow]
  exact h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)) h₅
    (by positivity) (by positivity))

theorem close_bound {b : Kernel} {γ : ℝ} {ψ f : Density}
    (hb : AngularKernel b) (hγ : -3 < γ) (hp : ∀ v, 0 < f v) (hm : Measurable f)
    (hn : Normalized f) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hE : Integrable (entropyIntegrand γ b f) eventMeasure)
    (n : ℕ) (hi : Integrable (weakEvent γ (boundedSymm b n) ψ f) eventMeasure) :
    |∫ e, closeEvent γ (boundedSymm b n) ψ f e ∂eventMeasure| ≤
      (1 + B₂ b) * hessianSup ψ * (Real.sqrt (dissipation γ b f) + 1) :=
  optimize (div_nonneg (integral_nonneg (entropy_positive hb hp γ)) (by norm_num))
    (hessianSup_nonneg _) (B_nonneg hb) (near_integral hb hγ hp hm hn hs hc hE n hi)

end Fisher.BoltzTest
