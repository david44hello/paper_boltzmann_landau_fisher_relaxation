-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceRoot

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Covariance

variable {u B : Density} {g : V → V}

private def translationBound (u : Density) (g : V → V) : ℝ :=
  (∫ x, ‖g x‖ ^ 2) + ∫ x, u x ^ 2

private theorem translation_bound_nonneg : 0 ≤ translationBound u g :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem pairing_deriv_bound (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hb : MemLp B ∞ volume) (hb' : ∀ x, ‖B x‖ ≤ 1) (w : V) (t : ℝ) :
    ‖pairing (fun x => ⟪g x, w⟫) (fun x => u x * B x) w t‖ ≤
      ‖w‖ * translationBound u g := by
  have hd : MemLp (fun x => ⟪g (x + t • w), w⟫) 2 volume :=
    (hg.inner_const (𝕜 := ℝ) w).comp_measurePreserving (measurePreserving_add_right volume (t • w))
  have hi : Integrable (fun x => ⟪g (x + t • w), w⟫ * (u x * B x)) :=
    hd.integrable_mul (hu.mul (r := 2) hb)
  have hj := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hk : Integrable (fun x => ‖g (x + t • w)‖ ^ 2) := hj.comp_add_right _
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ‖w‖ * (‖g (x + t • w)‖ ^ 2 + u x ^ 2) := by
      refine integral_mono hi.norm ((hk.add hu.integrable_sq).const_mul _) fun x => ?_
      simp only [norm_mul]
      calc
        _ ≤ ‖g (x + t • w)‖ * ‖w‖ * (‖u x‖ * 1) := by
          gcongr
          · exact norm_inner_le_norm _ _
          · exact hb' x
        _ ≤ _ := by
          rw [mul_one, mul_comm _ ‖w‖, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          nlinarith [sq_nonneg (‖g (x + t • w)‖ - |u x|), sq_abs (u x)]
    _ = _ := by
      rw [integral_const_mul, integral_add hk hu.integrable_sq,
        integral_add_right_eq_self (fun x => ‖g x‖ ^ 2), translationBound]

private theorem translation_bound (hw : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hb : Integrable B) (hn : ∀ x, 0 ≤ B x)
    (hle : ∀ x, B x ≤ 1) (w : V) :
    (∫ x, B x * u x ^ 2) - 2 * ‖w‖ * translationBound u g ≤
      ∫ x, B x * u (x + w) ^ 2 := by
  have hb' (x) : ‖B x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hn x)]; exact hle x
  have ht := memLp_top_of_bound hb.aestronglyMeasurable 1 (Eventually.of_forall hb')
  have hf : MemLp (fun x => u x * B x) 2 volume := hu.mul ht
  have hd := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (pairing_deriv_weak hw hu hg hf w t).hasDerivWithinAt)
    (fun t _ => pairing_deriv_bound hu hg ht hb' w t)
  rw [Real.norm_eq_abs] at hd
  have hd' := (abs_le.mp hd).1
  simp only [pairing, one_smul, zero_smul, add_zero] at hd'
  have hv : MemLp (fun x => u (x + w)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume w)
  have hi : Integrable (fun x => B x * u (x + w) ^ 2) := hv.integrable_sq.mul_of_top_right ht
  have hj : Integrable (fun x => B x * u x ^ 2) := hu.integrable_sq.mul_of_top_right ht
  have hk : Integrable (fun x => u (x + w) * (u x * B x)) := hv.integrable_mul hf
  have hineq : 2 * (∫ x, u (x + w) * (u x * B x)) ≤
      (∫ x, B x * u (x + w) ^ 2) + ∫ x, B x * u x ^ 2 := by
    rw [← integral_const_mul, ← integral_add hi hj]
    exact integral_mono (hk.const_mul _) (hi.add hj) fun x => by
      nlinarith only [mul_nonneg (hn x) (sq_nonneg (u (x + w) - u x))]
  have he (x) : u x * (u x * B x) = B x * u x ^ 2 := by ring
  simp only [he] at hd'
  linarith

private theorem ball_average_bound (hw : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hm : (∫ x, u x ^ 2) = 1)
    (hb : Integrable B) (hn : ∀ x, 0 ≤ B x) (hle : ∀ x, B x ≤ 1) {r : ℝ} (hr : 0 < r) :
    r ^ 3 * volume.real (ball (0 : V) 1) *
      ((∫ x, B x * u x ^ 2) - 2 * r * translationBound u g) ≤ ∫ x, B x := by
  let F : V × V → ℝ := fun p => B p.1 * u (p.1 + p.2) ^ 2
  have hi : Integrable F (volume.prod volume) :=
    (measurePreserving_prod_add volume volume).integrable_comp_of_integrable
      (hb.mul_prod hu.integrable_sq)
  have hj : (∫ w, ∫ x, F (x, w)) = ∫ x, B x := by
    rw [← integral_prod_symm F hi, integral_prod F hi]
    simp only [F, integral_const_mul, integral_add_left_eq_self (f := fun x => u x ^ 2), hm, mul_one]
  have hvol : volume.real (ball (0 : V) r) = r ^ 3 * volume.real (ball (0 : V) 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace]
    simp
  rw [← hj, ← hvol, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s := ball (0 : V) r) hi.integral_prod_right
    (Eventually.of_forall fun w => integral_nonneg fun x => mul_nonneg (hn x) (sq_nonneg _)))
  refine setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
    hi.integral_prod_right.integrableOn measurableSet_ball fun w hw' => ?_
  refine le_trans (sub_le_sub_left ?_ _) (translation_bound hw hu hg hb hn hle w)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw').le (by norm_num))
    translation_bound_nonneg

private def layer (n : ℕ) (u : Density) (x : V) : ℝ :=
  min (u x ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 4) 1

private theorem layer_nonneg (n : ℕ) (x : V) : 0 ≤ layer n u x := by
  unfold layer
  positivity

private theorem layer_le (n : ℕ) (x : V) : layer n u x ≤ 1 := min_le_right _ _

private theorem layer_int (hu : MemLp u 2 volume) (n : ℕ) :
    Integrable (layer n u) := by
  refine (hu.integrable_sq.mul_const (((1 / 2 : ℝ) ^ n) ^ 4)).mono' ?_ ?_
  · have hm := hu.integrable_sq.aestronglyMeasurable.aemeasurable
    exact ((hm.mul aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (layer_nonneg _ _)]
      exact min_le_left _ _

private theorem layer_mass_int (hu : MemLp u 2 volume) (n : ℕ) :
    Integrable (fun x => layer n u x * u x ^ 2) :=
  hu.integrable_sq.bdd_mul (layer_int hu n).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (layer_nonneg _ _)]
    exact layer_le n x)

private theorem layer_mass_bound (hw : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hm : (∫ x, u x ^ 2) = 1) (n : ℕ) :
    (∫ x, layer n u x * u x ^ 2) ≤
      (2 * translationBound u g + (volume.real (ball (0 : V) 1))⁻¹) * (1 / 2 : ℝ) ^ n := by
  let r := (1 / 2 : ℝ) ^ n
  have hr : 0 < r := by unfold r; positivity
  let c := volume.real (ball (0 : V) 1)
  have hc : 0 < c := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top
  have h₁ := ball_average_bound hw hu hg hm (layer_int hu n)
    (layer_nonneg n) (layer_le n) hr
  have h₂ : (∫ x, layer n u x) ≤ r ^ 4 := by
    have ha : (∫ x, layer n u x) ≤ ∫ x, u x ^ 2 * r ^ 4 :=
      integral_mono (layer_int hu n) (hu.integrable_sq.mul_const _) (fun _ => min_le_left _ _)
    rwa [integral_mul_const, hm, one_mul] at ha
  have h₃ : (∫ x, layer n u x * u x ^ 2) - 2 * r * translationBound u g ≤ c⁻¹ * r := by
    apply le_of_mul_le_mul_left _ (show 0 < r ^ 3 * c by positivity)
    rw [show r ^ 3 * c * (c⁻¹ * r) = r ^ 4 by field_simp]
    exact h₁.trans h₂
  change _ ≤ (2 * translationBound u g + c⁻¹) * r
  linarith

private theorem log_layer_bound (u : Density) (x : V) :
    ENNReal.ofReal (u x ^ 2 * max (log (u x ^ 2)) 0) ≤
      ENNReal.ofReal (log 16) * ∑' k, ENNReal.ofReal (layer k u x * u x ^ 2) := by
  by_cases hx : 1 ≤ u x ^ 2
  · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 16 by norm_num)
    have hfull (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : layer k u x = 1 := by
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      refine min_eq_right ?_
      calc
        (1 : ℝ) = 16 ^ k * ((1 / 2 : ℝ) ^ k) ^ 4 := by
          rw [← pow_mul, mul_comm k 4, pow_mul, ← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hk').trans hlo) (by positivity)
    have hlog := (log_le_log_iff (by linarith : 0 < u x ^ 2) (by positivity :
      (0 : ℝ) < 16 ^ (n + 1))).mpr hhi.le
    rw [log_pow 16] at hlog
    refine le_trans ?_ (mul_le_mul_right (sum_le_tsum (Finset.range (n + 1))) _)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (layer_nonneg k x) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (log_nonneg (by norm_num : (1 : ℝ) ≤ 16))]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_congr rfl (g := fun _ => u x ^ 2) (fun k hk => by rw [hfull k hk, one_mul]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, max_eq_left (log_nonneg hx)]
    convert mul_le_mul_of_nonneg_left hlog (sq_nonneg (u x)) using 1
    ring
  · rw [max_eq_right (log_nonpos (sq_nonneg _) (le_of_not_ge hx)), mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- The positive logarithmic moment of the square is finite. At density
scale 16 to the power n, averaging over translations by a ball of radius
two to the power minus n yields a summable geometric bound. -/
theorem integrable_square_log_pos (hw : WeakGrad u g) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hm : (∫ x, u x ^ 2) = 1) :
    Integrable (fun x => u x ^ 2 * max (log (u x ^ 2)) 0) := by
  have hm' := hu.integrable_sq.aestronglyMeasurable.aemeasurable
  have hs : Summable (fun n => ∫ x, layer n u x * u x ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun x => mul_nonneg (layer_nonneg _ _) (sq_nonneg _))
      (layer_mass_bound hw hu hg hm) ?_
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left _
  have hmeas : AEStronglyMeasurable (fun x => u x ^ 2 * max (log (u x ^ 2)) 0) volume :=
    (hm'.mul (hm'.log.max aemeasurable_const)).aestronglyMeasurable
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (le_max_right _ _))]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (log_layer_bound u)) ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_tsum (fun n => (layer_mass_int hu n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  have he (n : ℕ) : (∫⁻ x, ENNReal.ofReal (layer n u x * u x ^ 2)) =
      ENNReal.ofReal (∫ x, layer n u x * u x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (layer_mass_int hu n)
      (Eventually.of_forall fun _ => mul_nonneg (layer_nonneg _ _) (sq_nonneg _))).symm
  simp only [he]
  exact hs.tsum_ofReal_lt_top

theorem integrable_density_log_pos {f : Density} (hf : Normalized f) (hg : RootGrad f g) :
    Integrable (fun x => f x * max (log (f x)) 0) := by
  have he : (fun x => Real.sqrt (f x) ^ 2) =ᵐ[volume] f :=
    hf.nonneg.mono fun _ hx => Real.sq_sqrt hx
  have hm := (integral_congr_ae he).trans hf.mass
  refine (integrable_square_log_pos hg.1 (sqrt_square_integrable hf) hg.2 hm).congr ?_
  filter_upwards [he] with x hx
  simp only [hx]

end Fisher.Covariance
