-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeOrder

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

variable {b d : Kernel} {s A B : ℝ}

theorem SameSymm.of_forall
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, symm b x = symm d x) : SameSymm b d :=
  (ae_restrict_mem measurableSet_Ioo).mono h

theorem symm_neg (b : Kernel) (x : ℝ) : symm b (-x) = symm b x := by
  simp [symm, add_comm]

theorem symm_symm (b : Kernel) : symm (symm b) = symm b := by
  funext x
  change (symm b x + symm b (-x)) / 2 = _
  rw [symm_neg]
  ring

theorem sameSymm_symm (b : Kernel) : SameSymm b (symm b) := by
  unfold SameSymm
  rw [symm_symm]

theorem measurable_symm (hb : Measurable b) : Measurable (symm b) :=
  (hb.add (hb.comp measurable_neg)).div_const 2

theorem measurable_sinePower (s : ℝ) : Measurable (sinePower s) := by
  unfold sinePower
  fun_prop

private lemma neg_mem_closed {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    -x ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hx.2, by linarith [hx.1]⟩

private lemma neg_preimage :
    Neg.neg ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
  ext x
  exact ⟨fun hx => by simpa only [neg_neg] using neg_mem_closed (x := -x) hx,
    fun hx => neg_mem_closed hx⟩

theorem SameSymm.of_ae (h : b =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] d) : SameSymm b d := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc (-1) 1)
  rw [neg_preimage, ← restrict_Ioo_eq_restrict_Icc] at hn
  filter_upwards [h, hn.quasiMeasurePreserving.ae_eq_comp h] with x hx hx'
  change b (-x) = d (-x) at hx'
  rw [symm, symm, hx, hx']

private lemma reflect_integrable (hb : AngularKernel b) :
    IntegrableOn (fun x => (1 - x ^ 2) * b (-x)) (Icc (-1 : ℝ) 1) := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).2 hb.2.2
  simpa only [neg_preimage, Function.comp_def, neg_sq] using h

theorem angular_symm (hb : AngularKernel b) : AngularKernel (symm b) := by
  refine ⟨measurable_symm hb.1, fun x hx => div_nonneg
    (add_nonneg (hb.2.1 _ hx) (hb.2.1 _ (neg_mem_closed hx))) zero_le_two, ?_⟩
  simp only [symm, ← mul_div_assoc, mul_add]
  exact (hb.2.2.integrable.add (reflect_integrable hb).integrable).div_const 2

theorem B₂_symm (hb : AngularKernel b) : B₂ (symm b) = B₂ b := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun x => (1 - x ^ 2) * b x) (Icc (-1) 1)
  simp only [neg_preimage, neg_sq] at h
  simp only [B₂, symm, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add hb.2.2.integrable (reflect_integrable hb).integrable, h]
  ring

/-- Nonnegativity bounds either half by twice the even kernel. -/
theorem SameSymm.angular (h : SameSymm b d) (hb : AngularKernel b)
    (hd : Measurable d) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ d x) : AngularKernel d := by
  refine ⟨hd, hn, ?_⟩
  have hi := (angular_symm hb).2.2.integrable.const_mul (2 : ℝ)
  unfold IntegrableOn
  rw [← restrict_Ioo_eq_restrict_Icc] at hi ⊢
  apply hi.mono' (((show Measurable (fun x : ℝ => 1 - x ^ 2) by fun_prop).mul
    hd).aestronglyMeasurable)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x he hx
  have hc := Ioo_subset_Icc_self hx
  have hx' : 0 ≤ 1 - x ^ 2 := by nlinarith [hc.1, hc.2]
  change ‖(1 - x ^ 2) * d x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx' (hn _ hc)), he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by unfold symm; linarith [hn _ (neg_mem_closed hc)]) hx'

theorem SameSymm.B₂_eq (h : SameSymm b d) (hb : AngularKernel b) (hd : AngularKernel d) :
    B₂ b = B₂ d := by
  rw [← B₂_symm hb, ← B₂_symm hd]
  unfold B₂
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact congrArg (· / 2) (integral_congr_ae (h.mono fun _ he => congrArg (_ * ·) he))

theorem SameSymm.allowed (h : SameSymm b d) (hd : AngularKernel d) {γ : ℝ}
    (hb : (Collision.boltzmann b).allowed γ) : (Collision.boltzmann d).allowed γ := by
  obtain ⟨hl, hu, ha, hp⟩ := hb
  exact ⟨hl, hu, hd, (h.B₂_eq ha hd) ▸ hp⟩

theorem TwoSided.le (h : TwoSided s b A B) : A ≤ B := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hr := h.2.2 0 hx
  exact le_of_mul_le_mul_right (hr.1.trans hr.2) (symm_sinePower_pos _ hx)

/-- The lower comparison on the open interval already gives a positive collision scale. -/
theorem TwoSided.B₂_pos (h : TwoSided s b A B) (hb : AngularKernel b) : 0 < B₂ b := by
  rw [← B₂_symm hb, B₂]
  apply div_pos _ zero_lt_two
  have hi := (angular_symm hb).2.2.integrable
  rw [← restrict_Ioo_eq_restrict_Icc] at hi ⊢
  have hp (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < (1 - x ^ 2) * symm b x :=
    mul_pos (by nlinarith [hx.1, hx.2])
      ((mul_pos h.1 (symm_sinePower_pos s hx)).trans_le (h.2.2 x hx).1)
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => (hp x hx).le) hi).mpr
  apply lt_of_lt_of_le _ (measure_mono (show Ioo (-1 : ℝ) 1 ⊆
      Function.support (fun x => (1 - x ^ 2) * symm b x) from fun x hx => (hp x hx).ne'))
  simp [Measure.restrict_apply measurableSet_Ioo]

theorem TwoSided.symm (h : TwoSided s b A B) : TwoSided s (Fisher.symm b) A B := by
  simpa only [TwoSided, symm_symm] using h

/-- A measurable even version with the prescribed values at both endpoints.
Clamping corrects an exceptional null set without choosing a measurable hull. -/
def evenVersion (s : ℝ) (b : Kernel) (A B : ℝ) : Kernel := fun x =>
  if x ∈ Ioo (-1 : ℝ) 1 then
    max (A * symm (sinePower s) x) (min (symm b x) (B * symm (sinePower s) x))
  else A * symm (sinePower s) x

theorem evenVersion_neg (s : ℝ) (b : Kernel) (A B x : ℝ) :
    evenVersion s b A B (-x) = evenVersion s b A B x := by
  have hi : -x ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨fun h => by simpa only [neg_neg] using neg_mem h, neg_mem⟩
  simp only [evenVersion, hi, symm_neg]

theorem symm_evenVersion (s : ℝ) (b : Kernel) (A B : ℝ) :
    symm (evenVersion s b A B) = evenVersion s b A B := by
  funext x
  rw [symm, evenVersion_neg]
  ring

theorem evenVersion_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hl : A * symm (sinePower s) x ≤ symm b x)
    (hu : symm b x ≤ B * symm (sinePower s) x) :
    evenVersion s b A B x = symm b x := by
  simp only [evenVersion, ite_eq_left hx, min_eq_left hu, max_eq_right hl]

/-- Almost-everywhere comparability suffices for a pointwise representative. -/
theorem repair (hb : AngularKernel b) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),
      A * symm (sinePower s) x ≤ symm b x ∧ symm b x ≤ B * symm (sinePower s) x) :
    SameSymm b (evenVersion s b A B) ∧ AngularKernel (evenVersion s b A B) ∧
      TwoSided s (evenVersion s b A B) A B := by
  have he : SameSymm b (evenVersion s b A B) := by
    unfold SameSymm
    rw [symm_evenVersion]
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hh hx
    exact (evenVersion_eq hx hh.1 hh.2).symm
  have hne : (volume : Measure ℝ) (Ioo (-1 : ℝ) 1) ≠ 0 := by simp
  have : NeZero ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)) :=
    ⟨by simpa only [Ne, Measure.restrict_eq_zero] using hne⟩
  obtain ⟨x, ⟨hl, hu⟩, hx⟩ := (h.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hAB := le_of_mul_le_mul_right (hl.trans hu) (symm_sinePower_pos _ hx)
  have hpow := measurable_symm (measurable_sinePower s)
  refine ⟨he, he.angular hb ?_ ?_, hA, hB, ?_⟩
  · exact Measurable.ite measurableSet_Ioo
      ((measurable_const.mul hpow).max ((measurable_symm hb.1).min (measurable_const.mul hpow)))
      (measurable_const.mul hpow)
  · intro y hy
    have hp (z : ℝ) (hz : z ≤ 1) : 0 ≤ sinePower s z :=
      Real.rpow_nonneg (by linarith : 0 ≤ (1 - z) / 2) _
    have hlow := mul_nonneg hA.le (show 0 ≤ symm (sinePower s) y from
      div_nonneg (add_nonneg (hp _ hy.2) (hp _ (neg_mem_closed hy).2)) zero_le_two)
    unfold evenVersion
    split
    · exact le_max_of_le_left hlow
    · exact hlow
  · intro y hy
    rw [symm_evenVersion]
    simp only [evenVersion, ite_eq_left hy]
    exact ⟨le_max_left _ _, max_le (mul_le_mul_of_nonneg_right hAB
      (symm_sinePower_pos _ hy).le) (min_le_right _ _)⟩

end Fisher.Representative
