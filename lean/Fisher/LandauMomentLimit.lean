-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentCutoff
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Fisher.LandauMoment

theorem production_abs_ordered {k : ℝ} (hk : 1 < k) (γ : ℝ)
    {v w : V} (hxy : s w ≤ s v) :
    |production k γ v w| ≤ 8*k^2 * ‖v-w‖^(γ+2) * s v^(k-1) := by
  have hx := s_pos v
  have hk₀ : 0 < k := by linarith
  by_cases he : v = w
  · subst w
    have hA : areaSq v v = 0 := by
      unfold areaSq
      rw [real_inner_self_eq_norm_sq]
      ring
    have hp : production k γ v v = 0 := by simp [production, drift, hA]
    rw [hp, abs_zero]
    positivity
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [Real.rpow_add hr, Real.rpow_two]
  have h₁ := drift_lower hk hxy
  have h₂ := drift_upper hk (s_pos w) hxy (sq_nonneg _) (areaSq_le_dist v w)
  have h₃ : 0 ≤ k * ‖v-w‖^γ := by positivity
  unfold production
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁ h₃]
  · linarith only [mul_le_mul_of_nonneg_left h₂ h₃,
      show 0 ≤ k^2 * ‖v-w‖^γ * ‖v-w‖^2 * s v^(k-1) by positivity]

theorem production_abs {k : ℝ} (hk : 1 < k) (γ : ℝ) (v w : V) :
    |production k γ v w| ≤ 8*k^2 * ‖v-w‖^(γ+2) * (s v^(k-1) * s w^(k-1)) := by
  have hk' : 0 ≤ k-1 := by linarith
  have hx := s_pos v
  have hy := s_pos w
  rcases le_total (s w) (s v) with h|h
  · refine (production_abs_ordered hk γ h).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_s w) hk')) (by positivity)
  · rw [production_comm, norm_sub_rev]
    refine (production_abs_ordered hk γ h).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (one_le_s v) hk')) (by positivity)

theorem full_integrable {g : Density} (hg : Rapid g) {k γ : ℝ}
    (hk : 1 < k) (hγ : -3 ≤ γ) : Integrable (pair g (production k γ)) pairs := by
  have hi := hg.major_integrable (show -3 < γ+2 by linarith) (k-1)
  refine (hi.const_mul (8*k^2)).mono' ?_ (ae_of_all _ ?_)
  · have hp : Measurable (fun u : V × V => production k γ u.1 u.2) := by
      unfold production drift areaSq s
      fun_prop
    exact (hp.mul ((hg.diff.continuous.measurable.comp measurable_fst).mul
      (hg.diff.continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  rintro ⟨v,w⟩
  have hx := s_pos v
  have hy := s_pos w
  have hv := (hg.positive v).le
  have hw := (hg.positive w).le
  have henv (x : V) : g x ≤ envelope g x := le_add_of_nonneg_right (norm_nonneg _)
  have h := mul_le_mul (production_abs hk γ v w)
    (mul_le_mul (henv v) (henv w) hw (hg.nonneg _)) (mul_nonneg hv hw) (by positivity)
  simp only [pair, major, tensor, W, Real.norm_eq_abs, abs_mul, abs_of_nonneg hv, abs_of_nonneg hw]
  linarith only [h]

def weakExterior (k γ : ℝ) (g : Density) (u : V × V) :=
  if γ < -2 ∧ ‖u.1-u.2‖ < 1 then 0 else weak k γ g u

theorem weakExterior_integrable {g : Density} (hg : Rapid g) {k γ : ℝ}
    (hk : 1 < k) (hγ : -3 ≤ γ) : Integrable (weakExterior k γ g) pairs := by
  have h : MeasurableSet {u : V × V | γ < -2 ∧ ‖u.1-u.2‖ < 1} :=
    (MeasurableSet.const (γ < -2)).inter
      (measurableSet_lt (show Measurable (fun u : V × V => ‖u.1-u.2‖) by fun_prop)
        (show Measurable (fun _ : V × V => (1:ℝ)) from measurable_const))
  have he : weakExterior k γ g =
      {u : V × V | γ < -2 ∧ ‖u.1-u.2‖ < 1}ᶜ.indicator (weak k γ g) := by
    funext u
    simp only [weakExterior, indicator, mem_compl_iff, mem_ofPred_eq, ite_not]
  rw [he]
  exact (weak_integral hg hγ hk).1.indicator h.compl

theorem energyCut_eventual (w v : V) :
    ∀ᶠ n : ℕ in atTop, energyCut n w v = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (‖v‖^2 + ‖w‖^2 + 1))] with n hn
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem exterior_inside {γ r : ℝ} (hγ : γ < -2) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ n : ℕ in atTop, exterior γ n (r^2) = 0 := by
  have hp : 0 < 1-r^2 := by nlinarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(1-r^2)))] with n hn
  apply Real.smoothTransition.zero_of_nonpos
  rw [argument, ite_eq_left hγ]
  linarith [(div_le_iff₀ hp).mp hn]

theorem exterior_outside {γ r : ℝ} (hr : 0 < r) (hout : ¬(γ < -2 ∧ r < 1)) :
    ∀ᶠ n : ℕ in atTop, exterior γ n (r^2) = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/r^2))] with n hn
  apply Real.smoothTransition.one_of_one_le
  unfold argument
  split
  next h =>
    have h₁ : 1 ≤ r := le_of_not_gt fun h' => hout ⟨h,h'⟩
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (by nlinarith))
  next =>
    linarith [(div_le_iff₀ (by positivity : 0 < r^2)).mp hn, sq_nonneg r]

theorem trace_eventual {g : Density} (hg : Differentiable ℝ g)
    (k γ : ℝ) (v w : V) :
    ∀ᶠ n in atTop, trace k γ n g (v,w) + trace k γ n g (w,v) =
      2 * (pair g (outer k γ) (v,w) - weakExterior k γ g (v,w)) := by
  by_cases hin : γ < -2 ∧ ‖v-w‖ < 1
  · filter_upwards [exterior_inside hin.1 (norm_nonneg _) hin.2] with n hn
    rw [trace_sum hg]
    simp [fraction, hn, pair, outer, weakExterior, hin]
  by_cases he : v = w
  · subst w
    have hA : areaSq v v = 0 := by
      unfold areaSq
      rw [real_inner_self_eq_norm_sq]
      ring
    exact Eventually.of_forall fun n => by
      rw [trace_sum hg]
      simp [pair, outer, weakExterior, production, drift, hA, weak]
  filter_upwards [energyCut_eventual w v,
    exterior_outside (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hin] with n hn hm
  rw [trace_sum hg]
  simp [fraction, hn, hm, pair, outer, weakExterior, hin]

/-- The second integration by parts. A compact energy cutoff and a smooth
radial cutoff remove all boundary terms before passing to the limit. -/
theorem exterior_identity {g : Density} (hg : Rapid g) (hs : ContDiff ℝ ∞ g)
    (hi : FiniteWeights g) {k γ : ℝ} (hk : 1 < k) (hγ : -3 ≤ γ) :
    (∫ u, weakExterior k γ g u ∂pairs) = ∫ u, pair g (outer k γ) u ∂pairs := by
  let F := fun (n : ℕ) (u : V × V) => trace k γ n g u + trace k γ n g u.swap
  let L := fun u => 2 * (pair g (outer k γ) u - weakExterior k γ g u)
  let G := fun u => 2 * ‖pair g (production k γ) u - weak k γ g u‖
  have hF (n : ℕ) : Integrable (F n) pairs :=
    (trace_integrable hs k γ n).add (trace_integrable hs k γ n).swap
  have h₀ (n : ℕ) : ∫ u, F n u ∂pairs = 0 := by
    have ht := trace_integrable hs k γ n
    unfold F
    rw [integral_add ht (show Integrable (fun u : V × V => trace k γ n g u.swap) pairs
      from ht.swap), integral_prod_swap, trace_integral hs]
    norm_num
  have hG : Integrable G pairs :=
    ((full_integrable hg hk hγ).sub (weak_integral hg hγ hk).1).norm.const_mul _
  have hb (n : ℕ) : ∀ᵐ u ∂pairs, ‖F n u‖ ≤ G u := by
    refine ae_of_all _ ?_
    rintro ⟨v,w⟩
    change ‖trace k γ n g (v,w) + trace k γ n g (w,v)‖ ≤ _
    have h := fraction_bounds γ n (v,w)
    rw [trace_sum hg.diff, norm_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num) h.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h.2) (norm_nonneg _)
  have hL : ∀ᵐ u ∂pairs, Tendsto (fun n => F n u) atTop (𝓝 (L u)) := by
    refine ae_of_all _ fun u => tendsto_const_nhds.congr' ?_
    exact (trace_eventual hg.diff k γ u.1 u.2).mono fun _ h => h.symm
  have ht := tendsto_integral_of_dominated_convergence G
    (fun n => (hF n).aestronglyMeasurable) hG hb hL
  simp only [h₀] at ht
  have h : (∫ u, L u ∂pairs) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  unfold L at h
  rw [integral_const_mul, integral_sub
    (outer_integrable hk γ (fun v => (hg.positive v).le) hi)
    (weakExterior_integrable hg hk hγ)] at h
  linarith only [h]

end Fisher.LandauMoment
