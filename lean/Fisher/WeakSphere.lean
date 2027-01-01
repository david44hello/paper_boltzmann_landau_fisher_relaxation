-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereLimit
public import Fisher.WeakSphereApprox
public import Fisher.WeakSphereCutoff
public import Fisher.WeakSphereDomain
public import Fisher.WeakSphereHellinger
public import Fisher.WeakSphereDensity
public import Fisher.WeakSphereCalculus

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

/-! # Weak-score extension of the spherical inequality

A smooth even approximation of the square root is composed with
t ↦ (t² + δ) / (1 + δ t²). For fixed δ the densities and logarithmic
derivatives are bounded. After taking the smooth approximation limit,
the regularized score vanishes on the zero set and is dominated in
norm by the unweighted score as δ decreases to zero.
The two limits therefore preserve both pair integrals.
-/

variable {b : Kernel} {m M L : ℝ} {f u : Sphere → ℝ} {g : Sphere → V}

/-- Approximate the square root first, then apply a fixed smooth
truncation. The logarithmic derivative is bounded uniformly in the
smooth approximation index. -/
theorem regular_bound (hb : Bounds b m M) (hc : Certified b L)
    (h : Sobolev u g) (he : ∀ᵐ x ∂surf, u (-x) = u x) {δ : ℝ}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ENNReal.ofReal L * H b (fun x => regular δ (u x)) ≤
      K b (fun x => regular δ (u x)) (fun x => slope δ (u x) • g x) := by
  obtain ⟨φ, A, hφ, heφ, hi, hl, hg, hA⟩ := dominated_approximation evenSobolevDensity h he
  let F (n : ℕ) (x : Sphere) := regular δ (φ n x)
  let S (n : ℕ) (x : Sphere) := slope δ (φ n x) • tangential (φ n) x
  have hmaj : Majorants F S (fun _ => 1 / δ) (fun x => (2/δ)^2 * A x)
      (fun x => 1 / δ * ((2/δ)^2 * A x)) := by
    refine ⟨integrable_const _, hi.const_mul _, (hi.const_mul _).const_mul _, ?_⟩
    intro n
    filter_upwards [hA n] with x hx
    have hs : ‖S n x‖^2 ≤ (2/δ)^2 * A x := by
      dsimp only [S]
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (slope_bound hδ h₁ _) 2)
        hx (sq_nonneg _) (sq_nonneg _)
    exact ⟨(regular_pos hδ _).le, regular_upper hδ h₁ _, hs,
      mul_le_mul (regular_upper hδ h₁ _) hs (sq_nonneg _) (by positivity)⟩
  have hφc (n : ℕ) : Continuous (fun x : Sphere => φ n x) :=
    (hφ n).continuous.comp continuous_subtypeVal
  refine pass_bound hb hmaj
    (fun n => ((regular_smooth hδ).continuous.comp (hφc n)).aemeasurable)
    (fun n => (((slope_continuous hδ).comp (hφc n)).smul
      (continuous_tangential (hφ n))).aemeasurable) ?_ ?_ ?_ ?_ ?_
  · exact fun n => Eventually.of_forall fun x => by
      simp only [S, real_inner_smul_left, tangent_orthogonal, mul_zero]
  · exact Eventually.of_forall fun x => (regular_pos hδ _).le
  · filter_upwards [hl] with x hx
    exact ((regular_smooth hδ).continuous.tendsto _).comp hx
  · filter_upwards [hl, hg] with x hx hy
    exact (((slope_continuous hδ).tendsto _).comp hx).smul hy
  · intro n
    let ψ : Density := fun v => regular δ (φ n v)
    have hψ : PositiveSphere ψ :=
      ⟨fun x => ((regular_smooth hδ).comp (hφ n)).contDiffAt, fun _ => regular_pos hδ _⟩
    have heψ : EvenSphere ψ := fun x => congrArg (regular δ) (heφ n x)
    have hS : S n = logGrad ψ := funext fun x => (logGrad_regular hδ (hφ n) x).symm
    have hF : F n = fun x : Sphere => ψ x := rfl
    rw [hF, hS]
    exact smooth_bound (u := ψ) hb hc hψ heψ

lemma weighted_score_le (hn : 0 ≤ᵐ[surf] f) (g : Sphere → V) :
    ∀ᵐ x ∂surf, f x * ‖score f g x‖^2 ≤ 4 * ‖g x‖^2 := by
  filter_upwards [hn] with x hx
  change 0 ≤ f x at hx
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    positivity
  rw [score, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hx]
  field_simp
  norm_num [mul_comm]

private lemma regular_score_le {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) (x : Sphere) :
    ‖slope δ (Real.sqrt (f x)) • g x‖^2 ≤ ‖score f g x‖^2 := by
  rw [score, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt (f x))]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (slope_le_score hδ h₁ (Real.sqrt_nonneg _)) (norm_nonneg _)) 2

/-- The weak-score inequality for any specified weak square-root
gradient. No hypothesis on the measure of the zero set is needed. -/
theorem certified_of_sobolev (hb : Bounds b m M) (hc : Certified b L)
    (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) (he : ∀ᵐ x ∂surf, f (-x) = f x)
    (h : Sobolev (fun x => Real.sqrt (f x)) g) :
    ENNReal.ofReal L * H b f ≤ K b f (score f g) := by
  by_cases hk : K b f (score f g) = ⊤
  · rw [hk]
    exact le_top
  have hs := score_memLp hb hf hn h hk
  have hi := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  have hj := (memLp_two_iff_integrable_sq_norm h.grad.aestronglyMeasurable).mp h.grad
  let d (n : ℕ) := (1 / 2 : ℝ)^n
  have hd₀ (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd₁ (n : ℕ) : d n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdl : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let u (x : Sphere) := Real.sqrt (f x)
  let F (n : ℕ) (x : Sphere) := regular (d n) (u x)
  let S (n : ℕ) (x : Sphere) := slope (d n) (u x) • g x
  have hmaj : Majorants F S (fun x => f x + 1) (fun x => ‖score f g x‖^2)
      (fun x => 4 * ‖g x‖^2 + ‖score f g x‖^2) := by
    refine ⟨hf.add (integrable_const _), hi, (hj.const_mul _).add hi, ?_⟩
    intro n
    filter_upwards [hn, weighted_score_le hn g] with x hx hw
    have hle : F n x ≤ f x + 1 := by
      simpa only [u, Real.sq_sqrt hx] using regular_le (hd₀ n) (hd₁ n) (u x)
    have hsq : ‖S n x‖^2 ≤ ‖score f g x‖^2 :=
      regular_score_le (f := f) (g := g) (hd₀ n) (hd₁ n) x
    refine ⟨(regular_pos (hd₀ n) _).le, hle, hsq, ?_⟩
    refine (mul_le_mul hle hsq (sq_nonneg _) (add_nonneg hx zero_le_one)).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hw le_rfl
  have hu : AEMeasurable u surf := h.value.aemeasurable
  refine pass_bound hb hmaj
    (fun n => (regular_smooth (hd₀ n)).continuous.measurable.comp_aemeasurable hu)
    (fun n => ((slope_continuous (hd₀ n)).measurable.comp_aemeasurable hu).smul
      h.grad.aemeasurable) ?_ hn ?_ ?_ ?_
  · intro n
    filter_upwards [h.tangent] with x hx
    simp only [S, real_inner_smul_left, hx, mul_zero]
  · filter_upwards [hn] with x hx
    simpa only [u, Real.sq_sqrt hx] using regular_tendsto hdl (u x)
  · exact Eventually.of_forall fun x => (slope_tendsto hdl (u x)).smul tendsto_const_nhds
  · have hue : ∀ᵐ x ∂surf, u (-x) = u x := he.mono fun _ hx => congrArg Real.sqrt hx
    exact fun n => regular_bound hb hc h hue (hd₀ n) (hd₁ n)

/-- Theorem 3.5(c)(ii), extension of a smooth certificate to all
nonnegative even L¹ densities, including infinite curvature. -/
theorem certified_weak (hb : Bounds b m M) (hc : Certified b L)
    (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) (he : ∀ᵐ x ∂surf, f (-x) = f x) :
    ENNReal.ofReal L * H b f ≤ weakK b f := by
  unfold weakK
  split
  · rename_i h
    exact certified_of_sobolev hb hc hf hn he h.choose_spec
  · exact le_top

/-- On the compact cosine interval positivity and continuity alone
supply the required two uniform bounds. -/
theorem certified_continuous (hc : Certified b L)
    (hbc : ContinuousOn b (Icc (-1 : ℝ) 1)) (hbp : ∀ c ∈ Icc (-1 : ℝ) 1, 0 < b c)
    (hf : Integrable f surf) (hn : 0 ≤ᵐ[surf] f) (he : ∀ᵐ x ∂surf, f (-x) = f x) :
    ENNReal.ofReal L * H b f ≤ weakK b f := by
  have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hbc
  obtain ⟨c, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hbc
  have hb : Bounds b (b a) (b c) :=
    ⟨hbc, hbp a ha, fun _ h => hmin h, fun _ h => hmax h⟩
  exact certified_weak hb hc hf hn he

lemma H_smooth (hb : Bounds b m M) {φ : Density} (h : PositiveSphere φ) :
    H b (fun x => φ x) = ENNReal.ofReal (jumpH b φ) := by
  have hi : Integrable (fun x : Sphere => φ x) surf :=
    Approximation.int_cont (continuous_iff_continuousAt.mpr fun x =>
      ((h.1 x).continuousAt.comp continuous_subtypeVal.continuousAt))
  have hn : 0 ≤ᵐ[surf] (fun x : Sphere => φ x) := Eventually.of_forall fun x => (h.2 x).le
  exact (ofReal_integral_eq_lintegral_ofReal (hellinger_integrable hb hi hn)
    (hellinger_nonneg hb hn)).symm

/-- The quantitative coercivity estimate in Step 5. The mass multiplies
the squared L² norm of the score extended by zero. -/
theorem score_estimate (hb : Bounds b m M) (hf : Integrable f surf)
    (hn : 0 ≤ᵐ[surf] f) (h : Sobolev (fun x => Real.sqrt (f x)) g) (hk : weakK b f ≠ ⊤) :
    m / 4 * (∫ x, f x ∂surf) * (∫ x, ‖score f g x‖^2 ∂surf) ≤
      (weakK b f).toReal + m / 2 * (weakI f).toReal := by
  rw [weakK_eq h] at hk ⊢
  let S := score f g
  have hs : MemLp S 2 surf := score_memLp hb hf hn h hk
  have hi := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  have hj := (memLp_two_iff_integrable_sq_norm h.grad.aestronglyMeasurable).mp h.grad
  have ht := score_tangent f h.tangent
  have hmeas := (curvature_measurable hb hf.aemeasurable hs.aemeasurable).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[pairMeasure] curvature b f S := by
    filter_upwards [ae_fst hn, ae_fst ht] with p hp hpt
    exact mul_nonneg (div_nonneg (mul_nonneg (cost_nonneg _ _ _ _
      (sphere_unit _) (sphere_unit _) hpt) hp) (by norm_num)) (hb.nonneg p)
  have hc := (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hk
  have hpair : (∫ p : Pair, m / 4 * (f p.1 * ‖S p.2‖^2) ∂pairMeasure) ≤
      ∫ p : Pair, curvature b f S p + (2*m) * ‖g p.1‖^2 ∂pairMeasure := by
    refine integral_mono_ae ((hf.mul_prod hi).const_mul _)
      (hc.add ((hj.comp_fst surf).const_mul _)) ?_
    filter_upwards [ae_fst hn, ae_fst ht, ae_fst (weighted_score_le hn g)] with p hx ht' hw
    have hl := (cost_bounds p.2 p.1 (S p.2) (S p.1) (sphere_unit _) (sphere_unit _) ht').1
    have hcost := cost_nonneg p.2 p.1 (S p.2) (S p.1) (sphere_unit _) (sphere_unit _) ht'
    have hm := hb.positive.le
    change m / 4 * (f p.1 * ‖S p.2‖^2) ≤
      cost p.2 p.1 (S p.2) (S p.1) * f p.1 / 2 * b (cosine p) + 2 * m * ‖g p.1‖^2
    change f p.1 * ‖S p.1‖^2 ≤ _ at hw
    linarith only [mul_le_mul_of_nonneg_left hw hm,
      mul_le_mul_of_nonneg_right hl (mul_nonneg hx hm),
      mul_le_mul_of_nonneg_left (hb.lower _ (cosine_mem p)) (mul_nonneg hcost hx)]
  rw [integral_add hc ((hj.comp_fst surf).const_mul _),
    integral_const_mul, integral_const_mul] at hpair
  unfold pairMeasure at hpair
  rw [integral_prod_mul f (fun x => ‖S x‖^2), integral_fun_fst (fun x => ‖g x‖^2),
    probReal_univ, one_smul] at hpair
  have hkr : (K b f S).toReal = ∫ p, curvature b f S p ∂pairMeasure :=
    (integral_eq_lintegral_of_nonneg_ae hnn hmeas).symm
  rw [weakI_eq h, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))]
  change m / 4 * (∫ x, f x ∂surf) * (∫ x, ‖S x‖^2 ∂surf) ≤ (K b f S).toReal + _
  rw [hkr]
  unfold pairMeasure
  linarith only [hpair]

end Fisher.WeakSphere
