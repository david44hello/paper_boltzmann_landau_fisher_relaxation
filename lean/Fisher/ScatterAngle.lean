-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.ScatterComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Fisher.Scatter

variable {p x t y : ℝ}

theorem hasDerivAt_angleDensity (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => angleDensity p u t) (slopeDensity p x t / (2 * √x)) x := by
  have hx0 := hx.1
  have ht1 := sub_pos.mpr ht.2
  have hq : 0 < Q p x t := lt_of_lt_of_le zero_lt_one
    (Q_ge_one hp (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht))
  have hid := hasDerivAt_id' x
  have hQ : HasDerivAt (fun z => Q p z t) (1 + t - f p t) x := by
    simpa [Q, sub_eq_add_neg] using!
      (hid.mul_const (1+t)).add ((hid.const_sub 1).mul_const (f p t))
  have hden := (hQ.sqrt hq.ne').const_mul (√(1-t))
  unfold angleDensity slopeDensity
  convert (hid.sqrt hx0.ne').div hden (by dsimp; positivity) using 1
  field_simp
  rw [sq_sqrt hx0.le, sq_sqrt hq.le]
  unfold Q
  ring

theorem hasDerivAt_A (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (A p) (G p x / 2) x := by
  have hx0 := hx.1
  have hn : Ioo (x/2) (1:ℝ) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) hx.2
  have hsub : Ioo (x/2) (1:ℝ) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by positivity) le_rfl
  have hi := slopeDensity_integrable hp hx
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := angleDensity p)
    (F' := fun u t => slopeDensity p u t / (2 * √u)) hn
    (Filter.eventually_of_mem hn fun _ hu => (angleDensity_integrable hp (hsub hu)).1)
    (angleDensity_integrable hp hx) (hi.div_const _).1
    (bound := fun t => (p * referenceSlope (x/2) t) / (2 * √(x/2)))
  have hhalf : x/2 ∈ Ioo (0:ℝ) 1 := ⟨by positivity, by linarith [hx.2]⟩
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ u ∈ Ioo (x/2) (1:ℝ),
      ‖slopeDensity p u t / (2 * √u)‖ ≤ p * referenceSlope (x/2) t / (2 * √(x/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht u hu
    have hu' := hsub hu
    have ht0 := ht.1
    have ht1 := sub_pos.mpr ht.2
    have hu0 := hu'.1
    have hle := hu.1.le
    have hb := slopeDensity_bounds hp hu' ht
    have hn' : 0 ≤ slopeDensity p u t := le_trans (by unfold referenceSlope; positivity) hb.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hnn : 0 ≤ p * referenceSlope (x/2) t := by unfold referenceSlope; positivity
    gcongr ?_ / (2 * √?_)
    apply hb.2.trans
    unfold referenceSlope
    gcongr
  have hd := (h hbound (((reference_slope_integral hhalf).1.const_mul p).div_const _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht u hu
        exact hasDerivAt_angleDensity hp (hsub hu) ht)).2
  rw [integral_div] at hd
  unfold G slopeIntegral A
  convert hd using 1
  ring

theorem hasDerivAt_theta (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (theta p) (-G p x) x := by
  convert ((hasDerivAt_A hp hx).const_mul 2).const_sub π using 1
  · rfl
  · ring

theorem angleDensity_le_one (hp : 1 ≤ p) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    angleDensity p x t ≤ angleDensity p 1 t := by
  have hf := (f_bounds hp (Ioo_subset_Icc_self ht)).1
  have hq := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hQ : Q p 1 t = 1+t := by simp [Q]
  unfold angleDensity
  rw [hQ, sqrt_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_left_comm, ← sqrt_mul hx.1]
  gcongr
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) (by linarith))

theorem continuousOn_theta (hp : 1 ≤ p) : ContinuousOn (theta p) (Icc 0 1) := by
  have ha : ContinuousOn (A p) (Icc 0 1) := by
    refine continuousOn_of_dominated (F := angleDensity p)
      (fun x _ => (measurable_angleDensity p x).aestronglyMeasurable) ?_
      (angleDensity_one_integral p).1 ?_
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (show 0 ≤ angleDensity p x t by unfold angleDensity; positivity)]
      exact angleDensity_le_one hp hx ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := sub_pos.mpr ht.2
      apply ContinuousOn.div
      · fun_prop
      · unfold Q
        fun_prop
      · intro x hx
        have := Q_ge_one hp hx (Ioo_subset_Icc_self ht)
        positivity
  unfold theta
  fun_prop

theorem theta_zero (p : ℝ) : theta p 0 = π := by
  simp [theta, A, angleDensity]

theorem theta_one (p : ℝ) : theta p 1 = 0 := by
  rw [theta, (angleDensity_one_integral p).2]
  ring

theorem strictAntiOn_theta (hp : 1 ≤ p) : StrictAntiOn (theta p) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_theta hp)
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_theta hp hx).deriv]
  exact neg_neg_of_pos (G_pos hp hx)

theorem theta_bijOn (hp : 1 ≤ p) : BijOn (theta p) (Ioo 0 1) (Ioo 0 π) := by
  refine ⟨fun _ hx => theta_mem hp hx, (strictAntiOn_theta hp).injOn.mono Ioo_subset_Icc_self, ?_⟩
  have h := intermediate_value_Ioo' zero_le_one (continuousOn_theta hp)
  rwa [theta_zero, theta_one] at h

theorem angleParam_mem (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    angleParam p y ∈ Ioo (0:ℝ) 1 :=
  (theta_bijOn hp).surjOn.mapsTo_invFunOn hy

theorem angleParam_theta (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    angleParam p (theta p x) = x :=
  (theta_bijOn hp).invOn_invFunOn.left hx

theorem theta_angleParam (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    theta p (angleParam p y) = y :=
  (theta_bijOn hp).invOn_invFunOn.right hy

theorem strictAntiOn_angleParam (hp : 1 ≤ p) : StrictAntiOn (angleParam p) (Ioo 0 π) := by
  intro a ha b hb hab
  apply lt_of_not_ge
  intro h
  have hle := (strictAntiOn_theta hp).antitoneOn
    (Ioo_subset_Icc_self (angleParam_mem hp ha)) (Ioo_subset_Icc_self (angleParam_mem hp hb)) h
  rw [theta_angleParam hp ha, theta_angleParam hp hb] at hle
  exact hab.not_ge hle

theorem hasDerivAt_angleParam (hp : 1 ≤ p) (hy : y ∈ Ioo (0:ℝ) π) :
    HasDerivAt (angleParam p) (-G p (angleParam p y))⁻¹ y := by
  have hx := angleParam_mem hp hy
  have hi : angleParam p '' Ioo 0 π ∈ 𝓝 (angleParam p y) := by
    apply mem_of_superset (isOpen_Ioo.mem_nhds hx)
    exact fun x h => ⟨theta p x, theta_mem hp h, angleParam_theta hp h⟩
  have hc : ContinuousAt (angleParam p) y :=
    (strictAntiOn_angleParam hp).dual_right.continuousAt_of_image_mem_nhds
      (isOpen_Ioo.mem_nhds hy) hi
  apply (hasDerivAt_theta hp hx).of_local_left_inverse hc (neg_ne_zero.mpr (G_pos hp hx).ne')
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact theta_angleParam hp hz

/-- The inverse-power angular cross-section in the cosine variable. -/
def angularKernel (p : ℝ) : Kernel := fun c => paramKernel p (angleParam p (arccos c))

theorem angularKernel_param (hp : 1 ≤ p) (hx : x ∈ Ioo (0:ℝ) 1) :
    angularKernel p (cos (theta p x)) = paramKernel p x := by
  have ht := theta_mem hp hx
  rw [angularKernel, arccos_cos ht.1.le ht.2.le, angleParam_theta hp hx]

/-- Two-sided pointwise comparison at every physical angle. -/
theorem angular_comparison (hp : 1 < p) (hy : y ∈ Ioo (0:ℝ) π) :
    cLower p * powerKernel (s p) (cos y) ≤ angularKernel p (cos y) ∧
    angularKernel p (cos y) ≤ cUpper p * powerKernel (s p) (cos y) := by
  obtain ⟨x, hx, rfl⟩ := (theta_bijOn hp.le).surjOn hy
  rw [angularKernel_param hp.le hx]
  exact parametric_comparison hp hx

theorem cosine_comparison (hp : 1 < p) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    cLower p * powerKernel (s p) c ≤ angularKernel p c ∧
    angularKernel p c ≤ cUpper p * powerKernel (s p) c := by
  have h := angular_comparison hp (y := arccos c) ⟨arccos_pos.mpr hc.2, arccos_lt_pi.mpr hc.1⟩
  rwa [cos_arccos hc.1.le hc.2.le] at h

/-- Even part of an angular kernel. -/
def evenPart (b : Kernel) : Kernel := fun c => (b c + b (-c))/2

theorem even_comparison (hp : 1 < p) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    cLower p * evenPart (powerKernel (s p)) c ≤ evenPart (angularKernel p) c ∧
    evenPart (angularKernel p) c ≤ cUpper p * evenPart (powerKernel (s p)) c := by
  obtain ⟨hl, hu⟩ := cosine_comparison hp hc
  obtain ⟨hl', hu'⟩ := cosine_comparison hp (c := -c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  unfold evenPart
  constructor <;> linarith

end Fisher.Scatter
