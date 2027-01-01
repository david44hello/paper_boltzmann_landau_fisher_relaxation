-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentRegular
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

def current (γ : ℝ) (g : Density) (v : V) := ∫ w, flux γ g v w

theorem pde_interior {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (v : V) :
    HasDerivAt (fun r => f r v) (timeD T f t v) t ∧
      LandauAt γ (f t) v (timeD T f t v) := by
  obtain ⟨d,hd,hA⟩ := hc.pde t ⟨ht.1,ht.2.le⟩ v
  have hmem := Ioc_mem_nhds ht.1 ht.2
  have h := hd.hasDerivAt hmem
  unfold timeD
  rw [derivWithin_of_mem_nhds hmem, h.deriv]
  exact ⟨h,hA⟩

theorem timeD_eq_div {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : timeD T f t = divV (current γ (f t)) := by
  funext v
  exact (pde_interior hc ht v).2.2.2.symm

theorem div_measurable (A : V → V) : Measurable (divV A) := by
  unfold divV
  fun_prop

theorem W_measurable {g : Density} (hg : Measurable g) (k : ℝ) : Measurable (W g k) :=
  (show Measurable (fun v : V => s v ^ k) by unfold s; fun_prop).mul hg

theorem strip_bound {T a b : ℝ} {f : Flow} (hd : DecayOnStrips T f 0)
    (ha : 0 < a) (ha' : a ≤ b) (hb : b ≤ T) (k : ℝ) :
    ∃ g : Density, Integrable g ∧ ∀ v, ∀ r ∈ Icc a b, ‖W (f r) k v‖ ≤ g v := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(k+2))
  obtain ⟨C,hC⟩ := hd a b ha ha' hb m
  have hint : Integrable (fun v : V => s v ^ (-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [V])
  refine ⟨_, hint.mul_const C, ?_⟩
  intro v r hr
  apply weight_bound v hm
  simpa only [norm_iteratedFDeriv_zero] using hC r hr v

/-- Differentiation under the moment integral on a compact positive-time strip. -/
theorem moment_derivative {T γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : DecayOnStrips T f 0) (hd' : DecayOnStrips T (timeD T f) 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (k : ℝ) :
    Integrable (W (divV (current γ (f t))) k) ∧
    HasDerivAt (fun r => weightMoment (2*k) (f r))
      (∫ v, W (divV (current γ (f t))) k v) t := by
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  obtain ⟨b,hb,hb'⟩ := exists_between ht.2
  obtain ⟨g,hg,hbound⟩ := strip_bound hd' ha (ha'.trans hb).le hb'.le k
  rw [← timeD_eq_div hc ht]
  simp only [← integral_W]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => W (f r) k) (F' := fun r => W (timeD T f r) k)
    (Icc_mem_nhds ha' hb) ?_ (finiteWeights_of_strips hc hd ht k) ?_
    (ae_of_all _ hbound) hg (ae_of_all _ ?_)
  · filter_upwards [Ioc_mem_nhds ht.1 ht.2] with r hr
    exact (W_measurable (hc.smooth r hr).continuous.measurable k).aestronglyMeasurable
  · rw [timeD_eq_div hc ht]
    exact (W_measurable (div_measurable _) k).aestronglyMeasurable
  · intro v r hr
    have hrt : r ∈ Ioo 0 T := ⟨ha.trans_le hr.1, hr.2.trans_lt hb'⟩
    exact (pde_interior hc hrt v).1.const_mul (s v^k)

end Fisher.LandauMoment
