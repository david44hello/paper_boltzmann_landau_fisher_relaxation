-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentTime
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauMoment

/-- Coordinate expression of the real inner product in the basis used
to define the Landau divergence. -/
theorem sum_coord (x y : V) : (∑ i, ⟪x, east i⟫ * ⟪y, east i⟫) = ⟪x,y⟫ := by
  simp [east, PiLp.inner_apply, mul_comm]

theorem div_smul {A : V → V} {φ : Density} {x : V} (hA : DifferentiableAt ℝ A x)
    (hφ : DifferentiableAt ℝ φ x) :
    divV (fun w => φ w • A w) x = φ x * divV A x + fderiv ℝ φ x (A x) := by
  have hd := hφ.hasFDerivAt.smul hA.hasFDerivAt
  change divV (φ • A) x = _
  unfold divV
  rw [hd.fderiv, ← inner_gradient_left (f := φ), ← sum_coord, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_add_left, real_inner_smul_left, inner_gradient_left, add_comm]

abbrev Coord := Fin 3 → ℝ
def coords : V ≃L[ℝ] Coord := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

theorem coords_east (i : Fin 3) : coords.symm (Pi.single i 1) = east i := by
  ext j
  simp [coords, east, PiLp.single_apply]

theorem coord_le (v : V) (i : Fin 3) : |coords v i| ≤ ‖v‖ :=
  PiLp.norm_apply_le v i

/-- Divergence theorem on a box containing the support. Only differentiability
and integrability of the trace are required. -/
theorem div_integral_compact {A : V → V} (hd : Differentiable ℝ A)
    (hi : Integrable (divV A)) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ v, R ≤ ‖v‖ → A v = 0) : ∫ v, divV A v = 0 := by
  let F : Coord → Coord := fun x => coords (A (coords.symm x))
  let F' : Coord → Coord →L[ℝ] Coord := fun x =>
    coords.toContinuousLinearMap.comp
      ((fderiv ℝ A (coords.symm x)).comp coords.symm.toContinuousLinearMap)
  have hdF (x : Coord) : HasFDerivAt F (F' x) x :=
    coords.hasFDerivAt.comp x ((hd _).hasFDerivAt.comp x coords.symm.hasFDerivAt)
  let D := (divV A) ∘ coords.symm
  have he : D = (fun x : Coord => ∑ i, F' x (Pi.single i 1) i) := by
    funext x
    unfold D divV
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coords_east]
    simp [east, coords, EuclideanSpace.inner_single_right]
  have hmp : MeasurePreserving coords.symm volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hint : Integrable D := hmp.integrable_comp_of_integrable hi
  let a : Coord := fun _ => -R
  let b : Coord := fun _ => R
  have hab : a ≤ b := fun _ => neg_le_self hR
  have hzero (x : Coord) (hx : x ∉ Icc a b) : D x = 0 := by
    have hn : R < ‖coords.symm x‖ := by
      by_contra! h
      have hall (i : Fin 3) : |x i| ≤ R := by
        simpa using (coord_le (coords.symm x) i).trans h
      exact hx ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
    have hz : A =ᶠ[𝓝 (coords.symm x)] fun _ => (0 : V) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hn)).mono fun v hv => hA v hv.le
    change divV A _ = 0
    simp [divV, hz.fderiv_eq]
  have hface (i : Fin 3) (x : Fin 2 → ℝ) (r : ℝ) (hr : |r| = R) :
      F (i.insertNth r x) i = 0 := by
    let y : Coord := i.insertNth r x
    have hn : R ≤ ‖coords.symm y‖ := by simpa [y, hr] using coord_le (coords.symm y) i
    change coords (A (coords.symm y)) i = 0
    rw [hA _ hn, map_zero]
    rfl
  rw [← hmp.integral_comp coords.symm.toHomeomorph.measurableEmbedding]
  change ∫ x, D x = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, he]
  rw [he] at hint
  rw [integral_divergence_of_hasFDerivAt_off_countable (n := 2) a b hab F F' ∅
    countable_empty (continuous_iff_continuousAt.mpr
      (fun x => (hdF x).continuousAt)).continuousOn (fun x _ => hdF x) hint.integrableOn]
  simp [a, b, hface _ _ R (abs_of_nonneg hR), hface _ _ (-R) (by simp [abs_of_nonneg hR])]

theorem step_diff : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero

theorem step_deriv_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx|hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (gt_mem_nhds hx).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le
    rw [he.deriv_eq, deriv_const']
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      (lt_mem_nhds hx).mono fun _ h => Real.smoothTransition.one_of_one_le h.le
    rw [he.deriv_eq, deriv_const']

theorem step_bounded : ∃ B : ℝ, ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hc.abs.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [step_deriv_zero (by grind), abs_zero]
    exact le_max_right _ _

def cutoff (n : ℕ) (v : V) := Real.smoothTransition ((n:ℝ) - ‖v‖^2)

theorem cutoff_diff (n : ℕ) (v : V) :
    HasFDerivAt (cutoff n)
      (deriv Real.smoothTransition ((n:ℝ) - ‖v‖^2) • (-(2 • innerSL ℝ v) : V →L[ℝ] ℝ)) v :=
  (step_diff _).hasDerivAt.comp_hasFDerivAt v
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_sub (n:ℝ))

theorem div_cutoff {A : V → V} (hd : Differentiable ℝ A) (n : ℕ) (v : V) :
    divV (fun x => cutoff n x • A x) v =
      cutoff n v * divV A v - 2 * deriv Real.smoothTransition ((n:ℝ) - ‖v‖^2) * ⟪v,A v⟫ := by
  rw [div_smul (hd v) (cutoff_diff n v).differentiableAt, (cutoff_diff n v).fderiv]
  simp [innerSL_apply_apply]
  ring

/-- A whole-space divergence theorem with integrable trace and first
absolute moment of the field. -/
theorem div_integral_zero {A : V → V} (hd : Differentiable ℝ A)
    (hi : Integrable (divV A)) (hA : Integrable (fun v => ‖v‖ * ‖A v‖)) :
    ∫ v, divV A v = 0 := by
  obtain ⟨B,hB⟩ := step_bounded
  let F := fun n : ℕ => divV (fun x => cutoff n x • A x)
  let g := fun v => ‖divV A v‖ + 2*B * (‖v‖ * ‖A v‖)
  have hg : Integrable g := hi.norm.add (hA.const_mul _)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := (div_measurable _).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ v, ‖F n v‖ ≤ g v := by
    refine ae_of_all _ fun v => ?_
    unfold F g
    rw [div_cutoff hd]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, cutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
        (abs_real_inner_le_norm _ _) (abs_nonneg _)
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hB 0)))
  have hlim : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (divV A v)) := by
    refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (‖v‖^2+1))]
      with n hn
    have hh : 1 < (n:ℝ) - ‖v‖^2 := by linarith
    unfold F
    rw [div_cutoff hd, step_deriv_zero (Or.inr hh)]
    simp [cutoff, Real.smoothTransition.one_of_one_le hh.le]
  have h₀ (n : ℕ) : ∫ v, F n v = 0 := by
    apply div_integral_compact (fun v => (cutoff_diff n v).differentiableAt.smul (hd v))
      (hg.mono' (hmeas n) (hb n)) (Real.sqrt_nonneg n)
    intro v hv
    have hn := (Real.sqrt_le_iff.mp hv).2
    simp [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)]
  have h := tendsto_integral_of_dominated_convergence g hmeas hg hb hlim
  simp only [h₀] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Fisher.LandauMoment
