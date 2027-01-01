-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftGreen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

def dilate (φ : V × ℝ → ℝ) (n : ℕ) (x : V × ℝ) : ℝ := φ (ε n • x)

theorem dilate_smooth {φ : V × ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (n : ℕ) :
    ContDiff ℝ ∞ (dilate φ n) :=
  hf.comp (f := fun x : V × ℝ => ε n • x) (by fun_prop)

theorem boundary_term {φ A : V × ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : V × ℝ) (hi : Integrable A polarVolume) :
    let F := fun n x => fderiv ℝ (dilate φ n) (logPoint x) v * A x
    (∀ n, Integrable (F n) polarVolume) ∧
    Tendsto (fun n => ∫ x, F n x ∂polarVolume) atTop (𝓝 0) := by
  let F := fun n x => fderiv ℝ (dilate φ n) (logPoint x) v * A x
  obtain ⟨K, hK, hb⟩ := hc.exists_bound_iteratedFDeriv hf 1
  have hder (n) (x) :
      ‖fderiv ℝ (dilate φ n) (logPoint x) v‖ ≤ ε n * (K * ‖v‖) := by
    have hu := hb 1 le_rfl (ε n • logPoint x)
    rw [norm_iteratedFDeriv_one] at hu
    have hd : ‖fderiv ℝ (dilate φ n) (logPoint x)‖ ≤ ε n * K := by
      unfold dilate
      rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (ε_pos n).le]
      exact mul_le_mul_of_nonneg_left hu (ε_pos n).le
    rw [← mul_assoc]
    exact ((fderiv ℝ (dilate φ n) (logPoint x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hi' (n : ℕ) : Integrable (F n) polarVolume := by
    have hm : Measurable logPoint := by unfold logPoint; fun_prop
    have hD := ((dilate_smooth hf n).continuous_fderiv (by simp)).measurable.comp hm
    exact hi.bdd_mul (f := fun x => fderiv ℝ (dilate φ n) (logPoint x) v)
      (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall (hder n))
  refine ⟨hi', ?_⟩
  have hlim : Tendsto (fun n => ∫ x, F n x ∂polarVolume) atTop
      (𝓝 (∫ _ : V × ℝ, (0:ℝ) ∂polarVolume)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hi' n).aestronglyMeasurable)
      (hi.norm.const_mul (K * ‖v‖)) ?_ ?_
    · intro n
      filter_upwards with x
      rw [show F n x = fderiv ℝ (dilate φ n) (logPoint x) v * A x from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hder n x).trans
        (mul_le_of_le_one_left (by positivity) (ε_le n))) (norm_nonneg _)
    · filter_upwards with x
      have hu : Tendsto (fun n => fderiv ℝ (dilate φ n) (logPoint x) v) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hder n x) (by simpa using ε_lim.mul_const (K * ‖v‖))
      simpa [F] using hu.mul_const (A x)
  simpa using hlim

theorem boundary_limit {φ : V × ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {k : Kernel} {γ : ℝ} {J : Mode → State → ℝ}
    (hm : ∀ i, Integrable (average k γ (J (.center i))) polarVolume)
    (hr : Integrable (average k γ (J .dilation)) polarVolume) :
    Tendsto (fun n => ∫ x, boundary k γ J (dilate φ n) x ∂polarVolume) atTop (𝓝 0) := by
  let M := fun i n x => fderiv ℝ (dilate φ n) (logPoint x) (east i, 0) *
    average k γ (J (.center i)) x
  let R := fun n x => fderiv ℝ (dilate φ n) (logPoint x) (0, 1) * average k γ (J .dilation) x
  have hi (i n) : Integrable (M i n) polarVolume := (boundary_term hf hc (east i, 0) (hm i)).1 n
  have hR := boundary_term hf hc (0,1) hr
  have hlim (i) : Tendsto (fun n => ∫ x, M i n x ∂polarVolume) atTop (𝓝 0) :=
    (boundary_term hf hc (east i, 0) (hm i)).2
  have hl : Tendsto (fun n => (∑ i, ∫ x, M i n x ∂polarVolume) + ∫ x, R n x ∂polarVolume)
      atTop (𝓝 0) := by
    simpa [R] using (tendsto_finsetSum Finset.univ (fun i _ => hlim i)).add hR.2
  refine hl.congr' (.of_forall fun n => ?_)
  change _ = ∫ x, (∑ i, M i n x) + R n x ∂polarVolume
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i n)) (hR.1 n),
    integral_finsetSum _ (fun i _ => hi i n)]

/-- One-sided integrability suffices for passage from compact tests to
the constant one. Fatou gives the missing side before dominated convergence. -/
theorem exhaustion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D A : X → ℝ} {φ : ℕ → X → ℝ}
    (hA : Integrable A μ) (hn : 0 ≤ᵐ[μ] A) (hd : D ≤ᵐ[μ] A)
    (hf : ∀ n x, φ n x ∈ Icc (0:ℝ) 1) (hl : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => φ n x * D x) μ)
    (hz : Tendsto (fun n => ∫ x, φ n x * D x ∂μ) atTop (𝓝 0)) :
    Integrable D μ ∧ (∫ x, D x ∂μ) = 0 := by
  let P := fun n x => A x - φ n x * D x
  have hlim (x) : Tendsto (fun n => P n x) atTop (𝓝 (A x - D x)) := by
    simpa [P] using ((hl x).mul_const (D x)).const_sub (A x)
  have hp (n) : Integrable (P n) μ := hA.sub (hi n)
  have hn' (n) : ∀ᵐ x ∂μ, 0 ≤ P n x := by
    filter_upwards [hn, hd] with x ha hx
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hx (hf n x).1).trans
      (mul_le_of_le_one_left ha (hf n x).2))
  have hm : AEStronglyMeasurable (fun x => A x - D x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hp n).aestronglyMeasurable)
      (.of_forall hlim)
  have hfin : (∫⁻ x, ENNReal.ofReal (A x - D x) ∂μ) ≤ ENNReal.ofReal (∫ x, A x ∂μ) := by
    have hme (n) := (hp n).aemeasurable.ennreal_ofReal
    refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le' (u := atTop) hme).trans ?_)
    · exact fun x => (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.ge
    · have he (n) : (∫⁻ x, ENNReal.ofReal (P n x) ∂μ) =
          ENNReal.ofReal ((∫ x, A x ∂μ) - ∫ x, φ n x * D x ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hp n) (hn' n), ← integral_sub hA (hi n)]
      simp_rw [he]
      have hu := hz.const_sub (∫ x, A x ∂μ)
      rw [sub_zero] at hu
      exact (ENNReal.tendsto_ofReal hu).liminf_eq.le
  have hi' := (lintegral_ofReal_ne_top_iff_integrable hm
    (hd.mono fun _ h => sub_nonneg.mpr h)).mp (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top).ne
  have hD : Integrable D μ := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hA.sub hi'
  refine ⟨hD, tendsto_nhds_unique ?_ hz⟩
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    hD.norm ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (hf n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf n x).2
  · filter_upwards with x
    simpa using (hl x).mul_const (D x)

theorem CompactGreen.integral (green : CompactGreen)
    {b : Kernel} (hb : AngularKernel b) (k : ℕ) (γ : ℝ) (J : Mode → State → ℝ)
    (hs : ∀ j, ContDiff ℝ ∞ (J j))
    (hm : ∀ i, Integrable (average (boundedSymm b k) γ (J (.center i))) polarVolume)
    (hr : Integrable (average (boundedSymm b k) γ (J .dilation)) polarVolume)
    {A : V × ℝ → ℝ} (hA : Integrable A polarVolume) (hn : 0 ≤ᵐ[polarVolume] A)
    (hd : average (boundedSymm b k) γ (divergence γ J) ≤ᵐ[polarVolume] A) :
    Integrable (average (boundedSymm b k) γ (divergence γ J)) polarVolume ∧
      (∫ x, average (boundedSymm b k) γ (divergence γ J) x ∂polarVolume) = 0 := by
  obtain ⟨φ, _, hc, hf, hu, he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (univ_mem : (univ : Set (V × ℝ)) ∈ 𝓝 0)
  have hk : ∃ B : ℝ, ∀ p, |boundedSymm b k (cosine p)| ≤ B :=
    ⟨k, fun p => by rw [abs_of_nonneg (cutoff_nonneg hb k p)]; exact min_le_right _ _⟩
  have hg (n) := green γ _ (measurable_cutoff hb k) hk J hs (dilate φ n)
    (dilate_smooth hf n) (hc.comp_smul (ε_pos n).ne')
  refine exhaustion (φ := fun n x => dilate φ n (logPoint x)) hA hn hd
    (fun _ _ => hu (mem_range_self _)) ?_ (fun n => (hg n).1) ?_
  · intro x
    have hl : Tendsto (fun n => ε n • logPoint x) atTop (𝓝 0) := by
      simpa using ε_lim.smul_const (logPoint x)
    rw [← he]
    exact (hf.continuous.tendsto _).comp hl
  · have hl := (boundary_limit hf hc hm hr).neg
    rw [neg_zero] at hl
    exact hl.congr' (.of_forall fun n => (hg n).2.symm)

theorem Slice.average_divergence {g : Density} {δ C : ℝ} (h : Slice g δ C)
    {b : Kernel} (hb : AngularKernel b) (k : ℕ) (γ : ℝ) (x : V × ℝ) (hx : 0 < x.2) :
    average (boundedSymm b k) γ (divergence γ (current g)) x =
      weakPolar (boundedSymm b k) γ g x - polarProduction (boundedSymm b k) γ g x := by
  have hw : Integrable (pairCost (weakValue g x) (boundedSymm b k)) pairMeasure :=
    integrable_cutoff hb k (h.weak_continuous.comp (continuous_const.prodMk continuous_id))
  have hd := integrable_cutoff hb k (continuous_differential h.smooth h.pos γ x)
  have he : x.2 ^ (γ - 2) * x.2 ^ 2 = x.2 ^ γ := by
    rw [Real.rpow_sub hx, Real.rpow_two, div_mul_cancel₀ _ (by positivity)]
  unfold average weakPolar polarProduction production
  rw [mul_right_comm (x.2 ^ (γ - 2)), he, ← mul_sub, ← integral_sub hw hd]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [h.divergence_eq, sub_mul]
  rfl

theorem Slice.cutoff_identity {g : Density} {δ C : ℝ} (h : Slice g δ C)
    {γ L : ℝ} {b : Kernel} (hb : AngularKernel b) (hcert : Certified b L)
    (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (hz : SphericalZoneFormula) (green : CompactGreen) :
    CutoffIdentity b γ g := by
  have hh := h.hell_integrable hz hb hcert hγ hγ'
  have aux (k : ℕ) :
      Integrable (polarProduction (boundedSymm b k) γ g) polarVolume ∧
      4 * Real.pi * (∫ x, polarProduction (boundedSymm b k) γ g x ∂polarVolume) =
        pairing g (cutoffQ b γ k g) := by
    let W := weakPolar (boundedSymm b k) γ g
    let P := polarProduction (boundedSymm b k) γ g
    let D := average (boundedSymm b k) γ (divergence γ (current g))
    let A := fun x => |W x| + γ ^ 2 / 2 * raw γ (jumpH b) g x
    have hw : Integrable W polarVolume := h.weak_integrable hb hγ hγ' k
    have ha : Integrable A polarVolume := hw.abs.add (hh.const_mul _)
    have he : D =ᵐ[polarVolume] fun x => W x - P x :=
      positive_radius.mono (fun x hx => h.average_divergence hb k γ x hx)
    have hn : 0 ≤ᵐ[polarVolume] A := by
      filter_upwards [positive_radius] with x hx
      have hH : 0 ≤ jumpH b (fiber g x) := integral_nonneg fun p =>
        mul_nonneg (hellCost_nonneg (fiber_positive h.smooth h.pos x) p) (hb.2.1 _ (cosine_mem p))
      exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hH) (sq_nonneg _)))
    have hd : D ≤ᵐ[polarVolume] A := by
      filter_upwards [positive_radius, he] with x hx hx'
      have hH := (fiber_cutoff hb hcert h.smooth h.pos γ x).1 k
      have hK : 0 ≤ jumpK (boundedSymm b k) (fiber g x) := integral_nonneg fun p =>
        mul_nonneg (jumpCost_nonneg (fiber_positive h.smooth h.pos x) p) (cutoff_nonneg hb k p)
      have hP : -(γ ^ 2 / 2 * jumpH b (fiber g x)) ≤ production (boundedSymm b k) γ g x := by
        refine le_trans ?_ (cutoff_bound h.smooth h.pos hb k γ x)
        unfold boltzmannDefect
        linarith only [mul_le_mul_of_nonneg_left hH (sq_nonneg γ), hK]
      rw [hx']
      unfold A P raw polarProduction
      linarith only [le_abs_self (W x), mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hx.le (γ - 2))) (sq_nonneg x.2)]
    obtain ⟨hi, hi'⟩ := green.integral hb k γ (current g) h.current_smooth
      (h.center_integrable hb hγ hγ' k) (h.dilation_integrable hb hγ hγ' k) ha hn hd
    have hp : Integrable P polarVolume := (hw.sub hi).congr (he.mono fun x hx => by
      change W x - D x = P x
      rw [hx, sub_sub_cancel])
    rw [integral_congr_ae he, integral_sub hw hp, sub_eq_zero] at hi'
    refine ⟨hp, ?_⟩
    rw [h.pairing_polar hb hγ hγ' k]
    exact congrArg (fun a => 4 * Real.pi * a) hi'.symm
  exact ⟨fun k => (aux k).1, fun k => (aux k).2⟩

end Fisher.BoltzLift
