-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevCutoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

open scoped NNReal

lemma sobolevConstant_pos : 0 < sobolevConstant := by
  unfold sobolevConstant
  positivity

lemma test_embedding {φ : Density} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    lpNorm φ 6 volume ≤ sobolevConstant * lpNorm (gradient φ) 2 volume := by
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure V)
    (h.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))) hc (p := 2) (p' := 6) (by norm_num)
    (by simp [V]) (by norm_num [V])
  have hd : Continuous (fderiv ℝ φ) := h.continuous_fderiv (by simp)
  have hm : MemLp (fderiv ℝ φ) 2 volume := hd.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp hd
  have he : eLpNorm (fderiv ℝ φ) 2 volume = eLpNorm (gradient φ) 2 volume :=
    eLpNorm_congr_norm_ae hd.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun x => by simp [gradient])
  norm_num only [ENNReal.coe_ofNat] at hs
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top) hm.eLpNorm_ne_top) hs
  rw [ENNReal.toReal_mul, he, ENNReal.coe_toReal, toReal_eLpNorm, toReal_eLpNorm] at ht
  unfold sobolevConstant
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) lpNorm_nonneg)

/-- Homogeneous Sobolev embedding in dimension three, with one constant
for all square-integrable functions having square-integrable weak gradient. -/
theorem embedding :
  ∀ (u : Density) (A : V → V), WeakGrad u A → MemLp u 2 volume →
    MemLp A 2 volume → MemLp u 6 volume ∧
      lpNorm u 6 volume ≤ sobolevConstant * lpNorm A 2 volume := by
  intro u A hw hu ha
  obtain ⟨φ, hd, hc, h, k, _⟩ := smooth_approximation u A hw hu ha
  have ht := k.norm.const_mul sobolevConstant
  have hb : eLpNorm u 6 volume ≤ ENNReal.ofReal (sobolevConstant * lpNorm A 2 volume) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have he := ((ENNReal.tendsto_ofReal ht).eventually (gt_mem_nhds hb))
    refine eLpNorm_le_of_tendstoInMeasure ?_ h.measure (fun i => (h.each i).aestronglyMeasurable)
    filter_upwards [he] with i hi
    have hm : MemLp (φ i) 6 volume := (hd i).continuous.memLp_of_hasCompactSupport (hc i)
    rw [← ofReal_lpNorm hm]
    exact (ENNReal.ofReal_le_ofReal (test_embedding (hd i) (hc i))).trans hi.le
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal
    (mul_nonneg sobolevConstant_pos.le lpNorm_nonneg)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

section IntegrationByParts

variable {u b : Density} {A : V → V} {φ : ℕ → Density}

/-- Test the weak derivative against a smooth approximation multiplied by b.
This permits an unbounded multiplier when the indicated products converge. -/
lemma test_product (hw : WeakGrad u A) (w : V)
    (hd : ∀ n, ContDiff ℝ ∞ (φ n)) (hc : ∀ n, HasCompactSupport (φ n))
    (h : Converges₂ φ u) (k : Converges₂ (fun n => gradient (φ n)) A)
    (hb : ContDiff ℝ ∞ b)
    (hm : MemLp (fun v => u v * b v) 2 volume)
    (ht : MemLp (fun v => u v * fderiv ℝ b v w) 2 volume)
    (hl : Tendsto (fun n => ∫ v, ⟪A v, w⟫ * (φ n v * b v)) atTop
      (𝓝 (∫ v, ⟪A v, w⟫ * (u v * b v)))) :
    2 * (∫ v, ⟪A v, w⟫ * (u v * b v)) = -(∫ v, u v ^ 2 * fderiv ℝ b v w) := by
  have m : MemLp (fun v => (u v * b v) • w) 2 volume :=
    hm.smul (memLp_top_const w)
  have l := h.mul ht
  have r := k.inner m
  have eq (n : ℕ) :
      (∫ v, ⟪A v, w⟫ * (φ n v * b v)) =
      -((∫ v, φ n v * (u v * fderiv ℝ b v w)) +
        (∫ v, ⟪gradient (φ n) v, (u v * b v) • w⟫)) := by
    have i : Integrable (fun v => φ n v * (u v * fderiv ℝ b v w)) :=
      memLp_one_iff_integrable.mp ((h.each n).mul ht)
    rw [← integral_add i (inner_integrable (k.each n) m)]
    refine (hw.2.2 w (φ n * b) ((hd n).mul hb) (hc n).mul_right).trans ?_
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with v
    rw [fderiv_mul ((hd n).differentiable (by simp) v) (hb.differentiable (by simp) v)]
    rw [real_inner_smul_right, inner_gradient_left]
    change u v * (φ n v * fderiv ℝ b v w + b v * fderiv ℝ (φ n) v w) = _
    ring
  have id := tendsto_nhds_unique hl ((l.add r).neg.congr (fun n => (eq n).symm))
  simp only [real_inner_smul_right, mul_comm (u _ * b _) _, ← mul_assoc (u _) (u _),
    ← sq] at id
  linarith

/-- The Sobolev product rule for the square of a real H¹ field. -/
theorem square_rule :
  ∀ (u : Density) (A : V → V), WeakGrad u A → MemLp u 2 volume →
    MemLp A 2 volume → WeakGrad (fun v => u v ^ 2) (u • ((2 : ℝ) • A)) := by
  intro u A hw hu ha
  obtain ⟨φ, hd, hc, h, k, _⟩ := smooth_approximation u A hw hu ha
  have hi : Integrable (u • ((2 : ℝ) • A)) :=
    memLp_one_iff_integrable.mp (hu.smul (ha.const_smul _))
  refine ⟨hu.integrable_sq.locallyIntegrable, hi.locallyIntegrable, fun w b hb hbc => ?_⟩
  have bm := hb.continuous.memLp_top_of_hasCompactSupport hbc volume
  have bd : Continuous (fun v => fderiv ℝ b v w) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have db := bd.memLp_top_of_hasCompactSupport (hbc.fderiv_apply ℝ w) volume
  have ml : MemLp (fun v => b v * ⟪A v, w⟫) 2 volume :=
    bm.mul (ha.inner_const w)
  have hl : Tendsto (fun n => ∫ v, ⟪A v, w⟫ * (φ n v * b v)) atTop
      (𝓝 (∫ v, ⟪A v, w⟫ * (u v * b v))) := by
    simp_rw [mul_comm ⟪A _, w⟫, mul_assoc]
    exact h.mul ml
  refine Eq.trans ?_ (test_product hw w hd hc h k hb (hu.mul bm) (hu.mul db) hl)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  change ⟪u v • ((2 : ℝ) • A v), w⟫ * b v = _
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

end IntegrationByParts

lemma radial_coordinate {u : Density} {A : V → V}
    (hw : WeakGrad u A) (hu : MemLp u 2 volume) (ha : MemLp A 2 volume)
    (hm : MemLp (drift u) 2 volume) (w : V) (hn : ‖w‖ = 1) :
    2 * (∫ v, ⟪A v, w⟫ * ⟪w, drift u v⟫) = -lpNorm u 2 volume ^ 2 := by
  obtain ⟨φ, hd, hc, h, k, hv⟩ := smooth_approximation u A hw hu ha
  let b := innerSL ℝ w
  have db (v : V) : fderiv ℝ b v w = 1 := by
    rw [b.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq, hn, one_pow]
  have mb : MemLp (fun v => u v * b v) 2 volume := by
    simpa only [b, drift, innerSL_apply_apply, real_inner_smul_right] using
      (hm.const_inner (𝕜 := ℝ) w)
  have md : MemLp (fun v => u v * fderiv ℝ b v w) 2 volume := by
    simpa only [db, mul_one] using hu
  have ma : MemLp (fun v => ⟪A v, w⟫ • w) 2 volume :=
    (ha.inner_const (𝕜 := ℝ) w).smul (memLp_top_const w)
  have hl := (hv hm).inner ma
  simp only [drift, real_inner_smul_right, real_inner_comm w] at hl
  have eq := test_product hw w hd hc h k b.contDiff mb md (by
    simpa only [b, innerSL_apply_apply, real_inner_comm w] using hl)
  simp only [db, mul_one] at eq
  rw [norm_two_sq_real hu]
  simpa only [drift, b, innerSL_apply_apply, real_inner_smul_right] using eq

/-- Integration by parts against the radial vector field in dimension three.
The last L² condition is exactly the weighted hypothesis for the cross term. -/
theorem radial_ibp :
  ∀ (u : Density) (A : V → V), WeakGrad u A → MemLp u 2 volume →
    MemLp A 2 volume → MemLp (drift u) 2 volume →
    2 * (∫ v, ⟪A v, drift u v⟫) = -3 * lpNorm u 2 volume ^ 2 := by
  intro u A hw hu ha hm
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi (i : Fin 3) : Integrable (fun v => ⟪A v, e i⟫ * ⟪e i, drift u v⟫) :=
    memLp_one_iff_integrable.mp ((ha.inner_const (e i)).mul (hm.const_inner (e i)))
  simp_rw [← e.sum_inner_mul_inner (A _) (drift u _)]
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  simp_rw [fun i => radial_coordinate hw hu ha hm (e i) (e.orthonormal.1 i)]
  norm_num

end Fisher.Sobolev
