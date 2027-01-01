-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzHWeights

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzH
open BoltzLift Povzner

variable {γ C : ℝ} {b : Kernel} {g q A : Density}

/-- The extended integral retains infinite dissipation until finiteness
has been proved. The factor of four is kept on the entropy side. -/
def production (γ : ℝ) (b : Kernel) (g : Density) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (entropyIntegrand γ b g e) ∂eventMeasure

lemma production_measurable (hb : AngularKernel b) (hg : Measurable g) (γ : ℝ) :
    Measurable (entropyIntegrand γ b g) := by
  have hm := cross_measurable hb γ
  unfold entropyIntegrand pairDensity pre after post
  unfold Density at g
  fun_prop

lemma cutoff_fatou (hb : AngularKernel b) (hg : Continuous g) (γ : ℝ) :
    production γ b g ≤ liminf (fun k => production γ (boundedSymm b k) g) atTop := by
  have hm (k : ℕ) := (production_measurable (Povzner.truncated hb k).1 hg.measurable γ).ennreal_ofReal
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le hm)
  intro e
  refine le_of_eq (Tendsto.liminf_eq ?_).symm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [bounded_limit b (angle e.1.1 e.1.2 e.2)] with k hk
  simp only [entropyIntegrand, crossSection, symm_bounded, hk]

lemma regularization_fatou (hb : AngularKernel b) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ v, 0 < g v) (γ : ℝ) :
    production γ b g ≤ liminf (fun n => production γ b (regularize n g)) atTop := by
  have hm (n : ℕ) := (production_measurable hb
    (regularize_smooth hg n).continuous.measurable γ).ennreal_ofReal
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le hm)
  intro e
  have hl (p : V × V) : Tendsto (fun n => pairDensity (regularize n g) p) atTop
      (𝓝 (pairDensity g p)) := (regularize_lim g p.1).mul (regularize_lim g p.2)
  have hlog := ((hl (pre e)).div (hl (after e)) (pair_pos hp _).ne').log
    (div_pos (pair_pos hp _) (pair_pos hp _)).ne'
  exact (ENNReal.tendsto_ofReal ((((hl (pre e)).sub (hl (after e))).mul hlog).const_mul
    (crossSection γ b e))).liminf_eq.ge

/-- Compare the two cutoff operators with the same log test. -/
lemma mixed_bound (hb : AngularKernel b) (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v)
    (ha : Integrable A) (hw : Integrable (fun v => logWeight C v * A v))
    (hf : AngularControl b γ g A) (hm : AngularControl b γ (regularize 0 g) A)
    (hbg : AngularControl b γ background A) (hC : 0 < C) (n k : ℕ)
    (hsp : SpatialBounds (regularize n g) C) :
    (∫ v, test (regularize n g) v * cutoffQ b γ k (regularize n g) v) ≤
      (∫ v, test (regularize n g) v * cutoffQ b γ k g v) + mixedError A C n := by
  let G := regularize n g
  let J := fun v => test G v * cutoffQ b γ k g v
  let D := fun v => test G v * (cutoffQ b γ k G v - cutoffQ b γ k g v)
  let B := fun v => majorant C n v * A v
  have ht := test_measurable (regularize_smooth hg n).continuous
  have hj := cutoffQ_measurable hb γ k hg.continuous
  have hi : Integrable B := majorant_integrable ha hw n
  have htest (v) := log_test_bound hp hC n hsp v
  have hJ : Integrable J := by
    refine hi.mono' (ht.mul hj).aestronglyMeasurable (.of_forall fun v => ?_)
    dsimp only [J]
    rw [norm_mul, Real.norm_eq_abs (cutoffQ _ _ _ _ _)]
    exact mul_le_mul (htest v) (hf.bound k v) (abs_nonneg _) ((norm_nonneg _).trans (htest v))
  have hbd (v) : ‖D v‖ ≤ ε n * 3 * B v := by
    dsimp only [D]
    rw [norm_mul, Real.norm_eq_abs (_ - _)]
    refine (mul_le_mul (htest v) (cutoffQ_error n k hf hm hbg v)
      (abs_nonneg _) ((norm_nonneg _).trans (htest v))).trans ?_
    exact le_of_eq (by dsimp only [B]; ring)
  have hD : Integrable D := (hi.const_mul (ε n * 3)).mono'
    (ht.mul ((cutoffQ_measurable hb γ k (regularize_smooth hg n).continuous).sub hj)).aestronglyMeasurable
    (.of_forall hbd)
  have he : (fun v => test (regularize n g) v * cutoffQ b γ k (regularize n g) v) =
      fun v => J v + D v := by
    funext v
    dsimp only [J, D, G]
    ring
  rw [he, integral_add hJ hD]
  have hle := integral_mono hD (hi.const_mul (ε n * 3)) fun v =>
    (le_abs_self (D v)).trans (hbd v)
  rw [integral_const_mul] at hle
  exact add_le_add_right hle _

/-- The cutoff limit is taken with a fixed positive background. This
avoids any growth assumption on the logarithm of the original density. -/
theorem static_bound (hb : AngularKernel b) (hγ : -3 ≤ γ) (hγ' : γ ≤ 1)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ v, 0 < g v) (hq : ∀ v, BoltzmannAt γ b g v (q v))
    (ha : Integrable A) (hw : Integrable (fun v => logWeight C v * A v))
    (hf : AngularControl b γ g A) (hm : AngularControl b γ (regularize 0 g) A)
    (hbg : AngularControl b γ background A) (hC : 0 < C) (n : ℕ)
    (hsp : SpatialBounds (regularize n g) C) :
    let U := (∫ v, test (regularize n g) v * q v) + mixedError A C n
    0 ≤ U ∧ production γ b (regularize n g) ≤ ENNReal.ofReal (4 * U) := by
  let G := regularize n g
  let W := fun k => (∫ v, test G v * cutoffQ b γ k g v) + mixedError A C n
  have hwlim : Tendsto W atTop (𝓝 ((∫ v, test G v * q v) + mixedError A C n)) := by
    apply Tendsto.add_const
    refine tendsto_integral_of_dominated_convergence _
      (fun k => ((test_measurable (regularize_smooth hg n).continuous).mul
        (cutoffQ_measurable hb γ k hg.continuous)).aestronglyMeasurable)
      (majorant_integrable ha hw n) (fun k => .of_forall fun v => ?_)
      (.of_forall fun v => tendsto_const_nhds.mul (hq v).2)
    rw [norm_mul, Real.norm_eq_abs (cutoffQ _ _ _ _ _)]
    have ht := log_test_bound hp hC n hsp v
    exact mul_le_mul ht (hf.bound k v) (abs_nonneg _) ((norm_nonneg _).trans ht)
  have hbnd (k : ℕ) : 0 ≤ W k ∧
      production γ (boundedSymm b k) G ≤ ENNReal.ofReal (4 * W k) := by
    have ht := BoltzH.tested_integrable hb hγ hγ' (regularize_smooth hg n)
      hsp (test_tail hg hp hC n hsp) k
    obtain ⟨hi, he⟩ := cutoff_identity (regularize_pos hp n) ht
    have hn := production_nonneg (Povzner.truncated hb k).1 (regularize_pos hp n) γ
    have hl := he.le.trans (mul_le_mul_of_nonneg_left
      (mixed_bound hb hg hp ha hw hf hm hbg hC n k hsp) (by norm_num : (0:ℝ) ≤ 4))
    refine ⟨?_, ?_⟩
    · have hh : 0 ≤ 4 * W k := (integral_nonneg hn).trans hl
      linarith
    · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hl)
  refine ⟨ge_of_tendsto hwlim (.of_forall fun k => (hbnd k).1), ?_⟩
  exact (cutoff_fatou hb (regularize_smooth hg n).continuous γ).trans
    ((liminf_le_liminf (.of_forall fun k => (hbnd k).2)).trans
      (ENNReal.tendsto_ofReal (hwlim.const_mul 4)).liminf_eq.le)

end Fisher.BoltzH
