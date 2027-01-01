-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma trunc_le_self (R x : ℝ) (hR : 0 ≤ R) : |max (-R) (min R x)| ≤ R := by
  rw [abs_le]
  constructor
  · exact le_max_left (-R) (min R x)
  · exact max_le (by linarith) (min_le_left R x)

private lemma trunc_sub_le (R x : ℝ) (hR : 0 < R) : |x - max (-R) (min R x)| ≤ x ^ 2 / R := by
  have h1 : |x - max (-R) (min R x)| ≤ |x| := by
    rcases le_total x (-R) with hx | hx
    · have hm : min R x = x := min_eq_right (by linarith)
      have hM : max (-R) (min R x) = -R := by rw [hm]; exact max_eq_left hx
      rw [hM, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total R x with hx2 | hx2
      · have hm : min R x = R := min_eq_left hx2
        have hM : max (-R) (min R x) = R := by rw [hm]; exact max_eq_right (by linarith)
        rw [hM, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hm : min R x = x := min_eq_right hx2
        have hM : max (-R) (min R x) = x := by rw [hm]; exact max_eq_right hx
        rw [hM, sub_self, abs_zero]
        exact abs_nonneg x
  by_cases hxR : |x| < R
  · rw [abs_lt] at hxR
    have hm : min R x = x := min_eq_right (le_of_lt hxR.2)
    have hM : max (-R) (min R x) = x := by rw [hm]; exact max_eq_right (le_of_lt hxR.1)
    rw [hM, sub_self, abs_zero]
    exact div_nonneg (sq_nonneg x) (le_of_lt hR)
  · push_neg at hxR
    have h2 : |x| ≤ x ^ 2 / R := by
      rw [le_div_iff₀ hR]
      calc |x| * R ≤ |x| * |x| := mul_le_mul_of_nonneg_left hxR (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq_abs, sq]
    exact le_trans h1 h2

private lemma integrable_of_sq_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun t => f t ^ 2) μ) :
    Integrable f μ := by
  have hbound : ∀ t, ‖f t‖ ≤ 1 + f t ^ 2 := by
    intro t
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f t), sq_nonneg (|f t| - 1)]
  refine Integrable.mono' (integrable_const (1 : ℝ) |>.add hsq) hf ?_
  exact Filter.Eventually.of_forall hbound

private lemma continuous_trunc (R : ℝ) : Continuous (fun x : ℝ => max (-R) (min R x)) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma fatou_sq_bound {T C : ℝ} (hT : 0 < T)
    (U : ℕ → ℝ → ℝ) (u : ℝ → ℝ)
    (hi : ∀ᶠ n in atTop, IntegrableOn (fun t => U n t ^ 2) (Ioc 0 T))
    (hm : ∀ n, AEStronglyMeasurable (U n) (volume.restrict (Ioc 0 T)))
    (hb : ∀ᶠ n in atTop, (∫ t in Ioc 0 T, U n t ^ 2) ≤ C)
    (ht : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun n => U n t) atTop (𝓝 (u t))) :
    AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) ∧
    IntegrableOn (fun t => u t ^ 2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, u t ^ 2) ≤ C := by
  set μ := volume.restrict (Ioc 0 T)
  have hmu : AEStronglyMeasurable u μ := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hsq_cont : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
  have hmu2 : AEStronglyMeasurable (fun t => u t ^ 2) μ :=
    hsq_cont.comp_aestronglyMeasurable hmu
  have hC0 : 0 ≤ C := by
    rcases (hi.and hb).exists with ⟨n, _, hbn⟩
    exact le_trans (integral_nonneg (fun t => sq_nonneg (U n t))) hbn
  have hF_meas : ∀ n, AEMeasurable (fun t => ENNReal.ofReal (U n t ^ 2)) μ := by
    intro n
    have h1 : AEStronglyMeasurable (fun t => U n t ^ 2) μ :=
      hsq_cont.comp_aestronglyMeasurable (hm n)
    exact h1.aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ t ∂μ, ENNReal.ofReal (u t ^ 2) =
      liminf (fun n => ENNReal.ofReal (U n t ^ 2)) atTop := by
    filter_upwards [ht] with t htt
    have hsq : Tendsto (fun n => U n t ^ 2) atTop (𝓝 (u t ^ 2)) := htt.pow 2
    have hof : Tendsto (fun n => ENNReal.ofReal (U n t ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (u t ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hsq
    exact hof.liminf_eq.symm
  have hfatou : (∫⁻ t, ENNReal.ofReal (u t ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    calc (∫⁻ t, ENNReal.ofReal (u t ^ 2) ∂μ)
        = ∫⁻ t, liminf (fun n => ENNReal.ofReal (U n t ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun n => ∫⁻ t, ENNReal.ofReal (U n t ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' ?_
          refine Filter.Eventually.frequently ?_
          filter_upwards [hi, hb] with n hin hbn
          rw [← ofReal_integral_eq_lintegral_ofReal hin
            (Filter.Eventually.of_forall (fun t => sq_nonneg (U n t)))]
          exact ENNReal.ofReal_le_ofReal hbn
  have hfin : HasFiniteIntegral (fun t => u t ^ 2) μ := by
    rw [HasFiniteIntegral]
    have heq : ∀ t, ‖u t ^ 2‖ₑ = ENNReal.ofReal (u t ^ 2) := by
      intro t
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (u t))]
    simp_rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hiu2 : Integrable (fun t => u t ^ 2) μ := ⟨hmu2, hfin⟩
  have hbu : (∫ t, u t ^ 2 ∂μ) ≤ C := by
    have hof : ENNReal.ofReal (∫ t, u t ^ 2 ∂μ) ≤ ENNReal.ofReal C := by
      rw [ofReal_integral_eq_lintegral_ofReal hiu2
        (Filter.Eventually.of_forall (fun t => sq_nonneg (u t)))]
      exact hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hof
  exact ⟨hmu, hiu2, hbu⟩

private lemma tendsto_integral_of_sq_bound {T C : ℝ} (hT : 0 < T)
    (U : ℕ → ℝ → ℝ) (u : ℝ → ℝ)
    (hi : ∀ᶠ n in atTop, IntegrableOn (fun t => U n t ^ 2) (Ioc 0 T))
    (hm : ∀ n, AEStronglyMeasurable (U n) (volume.restrict (Ioc 0 T)))
    (hb : ∀ᶠ n in atTop, (∫ t in Ioc 0 T, U n t ^ 2) ≤ C)
    (ht : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun n => U n t) atTop (𝓝 (u t)))
    (hmu : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hiu2 : IntegrableOn (fun t => u t ^ 2) (Ioc 0 T))
    (hiu : IntegrableOn u (Ioc 0 T))
    (hbu : (∫ t in Ioc 0 T, u t ^ 2) ≤ C) :
    Tendsto (fun n => ∫ t in Ioc 0 T, U n t) atTop (𝓝 (∫ t in Ioc 0 T, u t)) := by
  set μ := volume.restrict (Ioc 0 T)
  haveI : Fact (volume (Ioc 0 T) < ∞) := ⟨by simp⟩
  have hC0 : 0 ≤ C := le_trans (integral_nonneg (fun t => sq_nonneg (u t))) hbu
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 3 * (C + 1) / ε
  have hR_pos : 0 < R := div_pos (by linarith) hε
  have hCR : C / R < ε / 3 := by
    rw [div_lt_iff₀ hR_pos]
    have hR_def : ε / 3 * R = C + 1 := by
      dsimp [R]
      field_simp
    linarith
  let tr : ℝ → ℝ := fun x => max (-R) (min R x)
  have htr_cont : Continuous tr := continuous_trunc R
  have htr_U_meas : ∀ n, AEStronglyMeasurable (fun t => tr (U n t)) μ :=
    fun n => htr_cont.comp_aestronglyMeasurable (hm n)
  have htr_u_meas : AEStronglyMeasurable (fun t => tr (u t)) μ :=
    htr_cont.comp_aestronglyMeasurable hmu
  have htr_U_bound : ∀ n, ∀ᵐ t ∂μ, ‖tr (U n t)‖ ≤ R := by
    intro n
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs]
    exact trunc_le_self R (U n t) (le_of_lt hR_pos)
  have htr_u_bound : ∀ᵐ t ∂μ, ‖tr (u t)‖ ≤ R := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs]
    exact trunc_le_self R (u t) (le_of_lt hR_pos)
  have htr_U_int : ∀ n, Integrable (fun t => tr (U n t)) μ :=
    fun n => Integrable.mono' (integrable_const R) (htr_U_meas n) (htr_U_bound n)
  have htr_u_int : Integrable (fun t => tr (u t)) μ :=
    Integrable.mono' (integrable_const R) htr_u_meas htr_u_bound
  have htr_tendsto : Tendsto (fun n => ∫ t, tr (U n t) ∂μ) atTop (𝓝 (∫ t, tr (u t) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R)
      htr_U_meas (integrable_const R) htr_U_bound ?_
    filter_upwards [ht] with t htt
    exact (htr_cont.tendsto _).comp htt
  have h_u_tail : |(∫ t, tr (u t) ∂μ) - (∫ t, u t ∂μ)| < ε / 3 := by
    calc |(∫ t, tr (u t) ∂μ) - (∫ t, u t ∂μ)|
        = |∫ t, (tr (u t) - u t) ∂μ| := by rw [← integral_sub htr_u_int hiu]
      _ = ‖∫ t, (tr (u t) - u t) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖tr (u t) - u t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, u t ^ 2 / R ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            (hiu2.div_const R) (Filter.Eventually.of_forall (fun t => ?_))
          dsimp only
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact trunc_sub_le R (u t) hR_pos
      _ = (∫ t, u t ^ 2 ∂μ) / R := integral_div R _
      _ ≤ C / R := div_le_div_of_nonneg_right hbu (le_of_lt hR_pos)
      _ < ε / 3 := hCR
  have h_ev : ∀ᶠ n in atTop, dist (∫ t, U n t ∂μ) (∫ t, u t ∂μ) < ε := by
    have htr_ev : ∀ᶠ n in atTop, dist (∫ t, tr (U n t) ∂μ) (∫ t, tr (u t) ∂μ) < ε / 3 :=
      Metric.tendsto_nhds.mp htr_tendsto (ε / 3) (by linarith)
    filter_upwards [hi, hb, htr_ev] with n hin hbn htrn
    have hiU : Integrable (U n) μ := integrable_of_sq_integrable (hm n) hin
    have h_Un_tail : |(∫ t, U n t ∂μ) - (∫ t, tr (U n t) ∂μ)| < ε / 3 := by
      calc |(∫ t, U n t ∂μ) - (∫ t, tr (U n t) ∂μ)|
          = |∫ t, (U n t - tr (U n t)) ∂μ| := by rw [← integral_sub hiU (htr_U_int n)]
        _ = ‖∫ t, (U n t - tr (U n t)) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t, ‖U n t - tr (U n t)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t, U n t ^ 2 / R ∂μ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
              (hin.div_const R) (Filter.Eventually.of_forall (fun t => ?_))
            dsimp only
            rw [Real.norm_eq_abs]
            exact trunc_sub_le R (U n t) hR_pos
        _ = (∫ t, U n t ^ 2 ∂μ) / R := integral_div R _
        _ ≤ C / R := div_le_div_of_nonneg_right hbn (le_of_lt hR_pos)
        _ < ε / 3 := hCR
    rw [Real.dist_eq] at htrn ⊢
    have htri : |(∫ t, U n t ∂μ) - (∫ t, u t ∂μ)| ≤
        |(∫ t, U n t ∂μ) - (∫ t, tr (U n t) ∂μ)| +
        |(∫ t, tr (U n t) ∂μ) - (∫ t, tr (u t) ∂μ)| +
        |(∫ t, tr (u t) ∂μ) - (∫ t, u t ∂μ)| := by
      have h1 := abs_sub_le (∫ t, U n t ∂μ) (∫ t, tr (U n t) ∂μ) (∫ t, u t ∂μ)
      have h2 := abs_sub_le (∫ t, tr (U n t) ∂μ) (∫ t, tr (u t) ∂μ) (∫ t, u t ∂μ)
      linarith
    linarith
  rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
  exact ⟨N, hN⟩

theorem weak_pair_pass {T C : ℝ} (hT : 0 < T)
    (U : ℕ → ℝ → ℝ) (u : ℝ → ℝ)
    (hi : ∀ᶠ n in atTop, IntegrableOn (fun t => U n t ^ 2) (Ioc 0 T))
    (hm : ∀ n, AEStronglyMeasurable (U n) (volume.restrict (Ioc 0 T)))
    (hb : ∀ᶠ n in atTop, (∫ t in Ioc 0 T, U n t ^ 2) ≤ C)
    (ht : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun n => U n t) atTop (𝓝 (u t))) :
    IntegrableOn u (Ioc 0 T) ∧ IntegrableOn (fun t => u t ^ 2) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, u t ^ 2) ≤ C ∧
    Tendsto (fun n => ∫ t in Ioc 0 T, U n t) atTop (𝓝 (∫ t in Ioc 0 T, u t)) := by
  obtain ⟨hmu, hiu2, hbu⟩ := fatou_sq_bound hT U u hi hm hb ht
  haveI : Fact (volume (Ioc 0 T) < ∞) := ⟨by simp⟩
  have hiu : IntegrableOn u (Ioc 0 T) := integrable_of_sq_integrable hmu hiu2
  exact ⟨hiu, hiu2, hbu, tendsto_integral_of_sq_bound hT U u hi hm hb ht hmu hiu2 hiu hbu⟩

end Fisher
