-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

/-- Pointwise contribution to the squared H¹ approximation error. -/
def errorSq (u : Sphere → ℝ) (g : Sphere → V) (φ : Density) (x : Sphere) : ℝ :=
  dist (φ x) (u x) ^ 2 + dist (tangential φ x) (g x) ^ 2

/-- Classical density of smooth even functions in the even subspace of
H¹ on the sphere. Smooth functions may be extended to ambient space.
There is no sign or uniform bound requirement on the approximants. -/
def EvenSobolevDensity : Prop :=
  ∀ (u : Sphere → ℝ) (g : Sphere → V), Sobolev u g → (∀ᵐ x ∂surf, u (-x) = u x) →
    ∀ ε : ℝ, 0 < ε → ∃ φ : Density, ContDiff ℝ ∞ φ ∧ EvenSphere φ ∧
      (∫⁻ x, ENNReal.ofReal (errorSq u g φ x) ∂surf) < ENNReal.ofReal ε

lemma continuous_tangential {φ : Density} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (tangential φ) := by
  have hv : Continuous (fun x : Sphere => (x : V)) := continuous_subtypeVal
  have hg : Continuous (fun x : Sphere => gradient φ x) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((hφ.continuous_fderiv (by simp)).comp hv)
  exact hg.sub ((hg.inner (𝕜 := ℝ) hv).smul hv)

private lemma error_measurable {u : Sphere → ℝ} {g : Sphere → V} {φ : Density}
    (h : Sobolev u g) (hφ : ContDiff ℝ ∞ φ) :
    AEMeasurable (fun x => ENNReal.ofReal (errorSq u g φ x)) surf := by
  have hu : Continuous (fun x : Sphere => φ x) := hφ.continuous.comp continuous_subtypeVal
  exact (((hu.aemeasurable.dist h.value.aemeasurable).pow_const 2).add
    (((continuous_tangential hφ).aemeasurable.dist h.grad.aemeasurable).pow_const 2)).ennreal_ofReal

private lemma tendsto_of_sq_bound {X : Type*} [PseudoMetricSpace X] {v : ℕ → X} {z : X}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hv : ∀ n, dist (v n) z ^ 2 ≤ e n) :
    Tendsto v atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hs : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by simpa using he.sqrt
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs
  simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt (hv n)

/-- Taking summable errors gives pointwise convergence and one L¹
majorant for all the squared gradients. -/
theorem dominated_approximation (hd : EvenSobolevDensity) {u : Sphere → ℝ} {g : Sphere → V}
    (h : Sobolev u g) (he : ∀ᵐ x ∂surf, u (-x) = u x) :
    ∃ (φ : ℕ → Density) (A : Sphere → ℝ), (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n, EvenSphere (φ n)) ∧ Integrable A surf ∧
      (∀ᵐ x : Sphere ∂surf, Tendsto (fun n => φ n x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂surf, Tendsto (fun n => tangential (φ n) x) atTop (𝓝 (g x))) ∧
      ∀ n, ∀ᵐ x ∂surf, ‖tangential (φ n) x‖^2 ≤ A x := by
  choose φ hφ hpar herr using fun n : ℕ =>
    hd u g h he ((1 / 2 : ℝ) ^ n) (by positivity)
  let E (n : ℕ) (x : Sphere) := ENNReal.ofReal (errorSq u g (φ n) x)
  let B (x : Sphere) := ∑' n, E n x
  have hm : ∀ n, AEMeasurable (E n) surf := fun n => error_measurable h (hφ n)
  have hmB : AEMeasurable B surf := AEMeasurable.tsum hm
  have hi : (∫⁻ x, B x ∂surf) ≠ ⊤ := by
    unfold B
    rw [lintegral_tsum hm]
    exact (lt_of_le_of_lt (tsum_le_tsum fun n => (herr n).le)
      summable_geometric_two.tsum_ofReal_lt_top).ne
  have hB := ae_lt_top' hmB hi
  have hnn (n : ℕ) (x : Sphere) : 0 ≤ errorSq u g (φ n) x :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl : ∀ᵐ x ∂surf, Tendsto (fun n => errorSq u g (φ n) x) atTop (𝓝 0) := by
    filter_upwards [hB] with x hx
    have ht := (ENNReal.summable_toReal (f := fun n => E n x) hx.ne).tendsto_atTop_zero
    simpa only [E, ENNReal.toReal_ofReal (hnn _ _)] using ht
  have hgr := (memLp_two_iff_integrable_sq_norm h.grad.aestronglyMeasurable).mp h.grad
  refine ⟨φ, fun x => 2 * ((B x).toReal + ‖g x‖^2), hφ, hpar,
    ((integrable_toReal_of_lintegral_ne_top hmB hi).add hgr).const_mul 2, ?_, ?_, ?_⟩
  · filter_upwards [hl] with x hx
    exact tendsto_of_sq_bound hx fun _ => le_add_of_nonneg_right (sq_nonneg _)
  · filter_upwards [hl] with x hx
    exact tendsto_of_sq_bound hx fun _ => le_add_of_nonneg_left (sq_nonneg _)
  · intro n
    filter_upwards [hB] with x hx
    have hne : E n x ≤ B x := le_tsum (fun n => E n x) n
    have her := ENNReal.toReal_mono hx.ne hne
    simp only [E, ENNReal.toReal_ofReal (hnn n x)] at her
    have ht := norm_le_norm_sub_add (tangential (φ n) x) (g x)
    rw [← dist_eq_norm] at ht
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    unfold errorSq at her
    nlinarith only [hsq, her, sq_nonneg (dist (φ n x) (u x)),
      sq_nonneg (dist (tangential (φ n) x) (g x) - ‖g x‖)]

end Fisher.WeakSphere
