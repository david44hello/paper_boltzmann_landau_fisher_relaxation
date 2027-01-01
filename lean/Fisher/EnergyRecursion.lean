-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma energy_integral_bound {C A t : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (f : ℝ → ℝ) (hm : Measurable f)
    (hf : ∀ u ∈ Ioc 0 t, f u ∈ Icc 0 3)
    (hb : ∀ u ∈ Ioc 0 t, f u ≤ A * Real.exp ((2 * C + 1) * u)) :
    C * (∫ u in Ioc 0 t, f u) ≤ A / 2 * Real.exp ((2 * C + 1) * t) := by
  let F : ℝ → ℝ := fun u => A / 2 * Real.exp ((2 * C + 1) * u)
  let g : ℝ → ℝ := fun u =>
    A / 2 * (Real.exp ((2 * C + 1) * u) * (2 * C + 1))
  have hthree : IntervalIntegrable (fun _ : ℝ => (3 : ℝ)) volume 0 t :=
    continuous_const.intervalIntegrable _ _
  have hfi : Integrable f (volume.restrict (Ioc 0 t)) := by
    refine Integrable.mono' hthree.1 hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hf u hu).1]
    exact (hf u hu).2
  have hgi : IntervalIntegrable g volume 0 t := by
    have hc : Continuous g := by
      unfold g
      fun_prop
    exact hc.intervalIntegrable _ _
  have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt F (g x) x := by
    intro x _
    have hx : HasDerivAt (fun u : ℝ => (2 * C + 1) * u) (2 * C + 1) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * C + 1)
    exact hx.exp.const_mul (A / 2)
  calc
    C * (∫ u in Ioc 0 t, f u) ≤ ∫ u in Ioc 0 t, g u := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hfi.const_mul C) hgi.1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      calc
        C * f u ≤ C * (A * Real.exp ((2 * C + 1) * u)) :=
          mul_le_mul_of_nonneg_left (hb u hu) hC
        _ ≤ g u := by
          unfold g
          linarith only [mul_nonneg hA (Real.exp_pos ((2 * C + 1) * u)).le]
    _ = ∫ u in (0 : ℝ)..t, g u :=
      (intervalIntegral.integral_of_le ht).symm
    _ = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hgi
    _ ≤ F t := by
      apply sub_le_self
      unfold F
      positivity

theorem energy_recursion {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (Y : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (Y n))
    (hn : ∀ n t, t ∈ Icc 0 T → Y n t ∈ Icc 0 3)
    (h0 : Tendsto (fun n => Y n 0) atTop (𝓝 0))
    (hr : ∀ n t, t ∈ Icc 0 T → Y (n+1) t ≤ Y n 0 + C * ∫ u in Ioc 0 t, Y n u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, Y n t < ε := by
  intro ε hε
  have hk : 0 ≤ 2 * C + 1 := by positivity
  let B := Real.exp ((2 * C + 1) * T)
  have hB : 0 < B := Real.exp_pos _
  let η := ε / (4 * B)
  have hη : 0 < η := by
    unfold η
    positivity
  have hsmall : 2 * η * B < ε := by
    have heq : η * (4 * B) = ε := by
      unfold η
      exact div_mul_cancel₀ _ (by positivity)
    linarith only [heq, hε]
  have hinit : ∀ᶠ n in atTop, Y n 0 < η :=
    h0.eventually (gt_mem_nhds hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hinit
  let a : ℕ → ℝ := fun n => 2 * η + 3 * (1 / 2 : ℝ) ^ n
  have ha (n : ℕ) : 0 ≤ a n := by
    unfold a
    positivity
  have hexp (t : ℝ) (ht : 0 ≤ t) : 1 ≤ Real.exp ((2 * C + 1) * t) := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (mul_nonneg hk ht))
  have hbound : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Y (N + n) t ≤ a n * Real.exp ((2 * C + 1) * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      calc
        Y (N + 0) t ≤ 3 := (hn _ t ht).2
        _ ≤ a 0 := by
          simp only [a, pow_zero, mul_one]
          linarith only [hη]
        _ ≤ a 0 * Real.exp ((2 * C + 1) * t) :=
          le_mul_of_one_le_right (ha 0) (hexp t ht.1)
    | succ n ih =>
      intro t ht
      have hsub (u : ℝ) (hu : u ∈ Ioc 0 t) : u ∈ Icc 0 T :=
        ⟨hu.1.le, hu.2.trans ht.2⟩
      have hint := energy_integral_bound hC (ha n) ht.1
        (Y (N + n)) (hm (N + n))
        (fun u hu => hn (N + n) u (hsub u hu))
        (fun u hu => ih u (hsub u hu))
      have hbase : Y (N + n) 0 ≤ η * Real.exp ((2 * C + 1) * t) :=
        (hN (N + n) (Nat.le_add_right N n)).le.trans
          (le_mul_of_one_le_right hη.le (hexp t ht.1))
      have hsucc : a (n + 1) = η + a n / 2 := by
        unfold a
        rw [pow_succ]
        ring
      calc
        Y (N + (n + 1)) t ≤ Y (N + n) 0 + C * ∫ u in Ioc 0 t, Y (N + n) u :=
          hr (N + n) t ht
        _ ≤ η * Real.exp ((2 * C + 1) * t) +
            a n / 2 * Real.exp ((2 * C + 1) * t) :=
          add_le_add hbase hint
        _ = a (n + 1) * Real.exp ((2 * C + 1) * t) := by
          rw [hsucc]
          exact (add_mul η (a n / 2) (Real.exp ((2 * C + 1) * t))).symm
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => a n * B) atTop
      (𝓝 ((2 * η + 3 * 0) * B)) := by
    unfold a
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)).mul
      tendsto_const_nhds
  rw [mul_zero, add_zero] at hlim
  have htail : ∀ᶠ n in atTop, a n * B < ε :=
    hlim.eventually (gt_mem_nhds hsmall)
  obtain ⟨M, hM⟩ := eventually_atTop.1 htail
  refine eventually_atTop.2 ⟨N + M, ?_⟩
  intro n hn' t ht
  have hindex : N + (n - N) = n := Nat.add_sub_of_le (by omega)
  have hy := hbound (n - N) t ht
  rw [hindex] at hy
  have he : Real.exp ((2 * C + 1) * t) ≤ B :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)
  exact lt_of_le_of_lt
    (hy.trans (mul_le_mul_of_nonneg_left he (ha (n - N))))
    (hM (n - N) (by omega))

end Fisher
