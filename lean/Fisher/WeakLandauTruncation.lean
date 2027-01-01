-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauBasic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment

/-- Square root of the radial factor, including the normalization for roots. -/
def weight (γ : ℝ) (p : V × V) : ℝ := Real.sqrt (2 * ‖p.1 - p.2‖ ^ (γ+2))

/-- Bounded radial multipliers approximate the full projected gradient.
No lower bound on the density or on the distance is used. -/
def truncated (γ : ℝ) (n : ℕ) (u : Density) (G : V → V) (p : V × V) : V :=
  min (weight γ p) (n : ℝ) • project (p.1 - p.2) (pairGrad u G p)

variable {u v : Density} {G H : V → V}

lemma lpNorm_sq_pairs {E : Type*} [NormedAddCommGroup E] {B : V × V → E}
    (h : MemLp B 2 pairs) : lpNorm B 2 pairs ^ 2 = ∫ p, ‖B p‖ ^ 2 ∂pairs := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

lemma mul_prod_two (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    MemLp (fun p : V × V => u p.1 * v p.2) 2 pairs ∧
    lpNorm (fun p : V × V => u p.1 * v p.2) 2 pairs =
      lpNorm u 2 volume * lpNorm v 2 volume := by
  have h : MemLp (fun p : V × V => u p.1 * v p.2) 2 pairs := by
    have hmeas : AEStronglyMeasurable (fun p : V × V => u p.1 * v p.2) pairs :=
      hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd
    apply (memLp_two_iff_integrable_sq hmeas).mpr
    simp_rw [mul_pow]
    exact hu.integrable_sq.mul_prod hv.integrable_sq
  refine ⟨h, (sq_eq_sq₀ lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg)).mp ?_⟩
  rw [lpNorm_sq_pairs h, mul_pow, norm_two_sq_real hu, norm_two_sq_real hv,
    ← integral_prod_mul]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]

lemma truncated_bound (γ : ℝ) (n : ℕ) (u : Density) (G : V → V) (p : V × V) :
    ‖truncated γ n u G p‖ ≤
      (n : ℝ) * (‖G p.1‖ * ‖u p.2‖ + ‖u p.1‖ * ‖G p.2‖) := by
  have h : 0 ≤ min (weight γ p) (n : ℝ) := le_min (Real.sqrt_nonneg _) (by positivity)
  unfold truncated
  rw [norm_smul, Real.norm_of_nonneg h]
  refine mul_le_mul (min_le_right _ _) ((norm_project_le _ _).trans ?_)
    (norm_nonneg _) (by positivity)
  unfold pairGrad
  simpa only [norm_smul, mul_comm ‖u p.2‖] using norm_sub_le (u p.2 • G p.1) (u p.1 • G p.2)

lemma truncated_two (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    MemLp (truncated γ n u G) 2 pairs ∧
    lpNorm (truncated γ n u G) 2 pairs ≤
      (2 * (n : ℝ) * lpNorm u 2 volume) * lpNorm G 2 volume := by
  obtain ⟨ha, na⟩ := mul_prod_two hg.norm hu.norm
  obtain ⟨hb, nb⟩ := mul_prod_two hu.norm hg.norm
  have h := (ha.add hb).const_smul (n : ℝ)
  have hm : AEStronglyMeasurable (truncated γ n u G) pairs := by
    have hw : Measurable (fun p : V × V => min (weight γ p) (n : ℝ)) := by
      unfold weight
      fun_prop
    exact hw.aestronglyMeasurable.smul (projected_measurable hu hg)
  refine ⟨h.mono' hm (.of_forall (truncated_bound γ n u G)),
    (lpNorm_mono_real h (truncated_bound γ n u G)).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (lpNorm_add_le ha (by norm_num)) (Nat.cast_nonneg n)).trans_eq ?_
  rw [na, nb, lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable]
  ring

lemma truncated_sq (γ : ℝ) (n : ℕ) (u : Density) (G : V → V) (p : V × V) :
    ‖truncated γ n u G p‖ ^ 2 = min (weight γ p) (n : ℝ) ^ 2 *
      ‖project (p.1 - p.2) (pairGrad u G p)‖ ^ 2 := by
  rw [truncated, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable {f : Density}

lemma weight_sq (γ : ℝ) (p : V × V) :
    weight γ p ^ 2 = 2 * ‖p.1 - p.2‖ ^ (γ+2) :=
  Real.sq_sqrt (by positivity)

lemma truncated_energy (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    ENNReal.ofReal (lpNorm (truncated γ n u G) 2 pairs ^ 2) =
    ∫⁻ p, ENNReal.ofReal (‖truncated γ n u G p‖ ^ 2) ∂pairs := by
  have hm := (truncated_two γ n hu hg).1
  rw [lpNorm_sq_pairs hm]
  exact ofReal_integral_eq_lintegral_ofReal hm.norm.integrable_sq (.of_forall fun _ => sq_nonneg _)

lemma truncated_le_production (γ : ℝ) (n : ℕ) (hu : MemLp (root f) 2 volume)
    (hg : MemLp G 2 volume) :
    ENNReal.ofReal (lpNorm (truncated γ n (root f) G) 2 pairs ^ 2) ≤ production γ f G := by
  rw [truncated_energy γ n hu hg]
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  rw [truncated_sq, ← weight_sq γ p]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_min (Real.sqrt_nonneg _) (Nat.cast_nonneg n)) (min_le_left _ _) 2) (sq_nonneg _)

/-- Removing the multiplier cutoff also works when production is infinite. -/
theorem production_le_of_truncated (γ : ℝ) (hu : MemLp (root f) 2 volume)
    (hg : MemLp G 2 volume) {D : ℝ≥0∞}
    (h : ∀ n : ℕ, ENNReal.ofReal (lpNorm (truncated γ n (root f) G) 2 pairs ^ 2) ≤ D) :
    production γ f G ≤ D := by
  let F := fun n p => ENNReal.ofReal (‖truncated γ n (root f) G p‖ ^ 2)
  have hm (n : ℕ) : AEMeasurable (F n) pairs :=
    ((truncated_two γ n hu hg).1.norm.integrable_sq.aemeasurable).ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
    (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n => ?_))))
  · apply lintegral_mono
    intro p
    refine le_of_eq (Tendsto.liminf_eq ?_).symm
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (weight γ p))]
      with n hn
    dsimp only [F]
    rw [truncated_sq, min_eq_left hn, weight_sq]
  · rw [← truncated_energy γ n hu hg]
    exact h n

end Fisher.WeakLandau
