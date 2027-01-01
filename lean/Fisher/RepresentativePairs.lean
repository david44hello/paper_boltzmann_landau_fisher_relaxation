-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeReflection
public import Fisher.RepresentativeProjection
public import Fisher.RepresentativeSymm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

variable {g : Pair → ℝ} {b d : Kernel} {f : Density}

private lemma pair_average (hg : ∀ p, g (reflect p) = g p) (b : Kernel) :
    pairCost g (symm b) =
      fun p => (pairCost g b p + pairCost g b (reflect p)) / 2 := by
  funext p
  rw [pairCost, pairCost, pairCost, hg, cosine_reflect, symm]
  ring

private lemma kernel_ratio (hb : AngularKernel b) (p : Pair) :
    ‖b (cosine p) / symm b (cosine p)‖ ≤ 2 ∧
      symm b (cosine p) * (b (cosine p) / symm b (cosine p)) = b (cosine p) := by
  have hc := cosine_mem p
  have hn := hb.2.1 _ hc
  have hm := (angular_symm hb).2.1 _ hc
  have hu : b (cosine p) ≤ 2 * symm b (cosine p) := by
    have hr := hb.2.1 (-cosine p) ⟨neg_le_neg hc.2, by linarith [hc.1]⟩
    unfold symm
    linarith
  rw [Real.norm_of_nonneg (div_nonneg hn hm)]
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero, zero_mul]
    exact ⟨zero_le_two, by linarith⟩
  · exact ⟨(div_le_iff₀ h).mpr hu, mul_div_cancel₀ _ h.ne'⟩

/-- Equivalence of absolute integrability does not require the unsymmetrized
kernels to be comparable. One of them may vanish on a whole hemisphere. -/
theorem pair_integrable_symm (hg : ∀ p, g (reflect p) = g p) (hb : AngularKernel b) :
    Integrable (pairCost g (symm b)) pairMeasure ↔ Integrable (pairCost g b) pairMeasure := by
  constructor
  · intro hi
    have hm : Measurable cosine := by unfold cosine; fun_prop
    have hr : Measurable (fun p => b (cosine p) / symm b (cosine p)) :=
      (hb.1.comp hm).div ((measurable_symm hb.1).comp hm)
    refine (hi.mul_bdd hr.aestronglyMeasurable
      (ae_of_all _ fun p => (kernel_ratio hb p).1)).congr ?_
    exact ae_of_all _ fun p => by
      simp only [pairCost, mul_assoc, (kernel_ratio hb p).2]
  · intro hi
    rw [pair_average hg]
    exact (hi.add (reflect_preserving.integrable_comp_of_integrable hi)).div_const 2

theorem pair_integral_symm (hg : ∀ p, g (reflect p) = g p) (hb : AngularKernel b) :
    (∫ p, pairCost g (symm b) p ∂pairMeasure) = ∫ p, pairCost g b p ∂pairMeasure := by
  by_cases hi : Integrable (pairCost g b) pairMeasure
  · have hi' : Integrable (fun p => pairCost g b (reflect p)) pairMeasure :=
      reflect_preserving.integrable_comp_of_integrable hi
    rw [pair_average hg, integral_div, integral_add hi hi',
      reflect_preserving.integral_comp reflect.measurableEmbedding (pairCost g b)]
    ring
  · rw [integral_undef (mt (pair_integrable_symm hg hb).mp hi), integral_undef hi]

theorem SameSymm.pair_ae (h : SameSymm b d) (g : Pair → ℝ) :
    pairCost g (symm b) =ᵐ[pairMeasure] pairCost g (symm d) := by
  filter_upwards [cosine_quasiMeasurePreserving.ae_eq_comp h] with p hp
  exact congrArg (g p * ·) hp

theorem SameSymm.pair_integrable (h : SameSymm b d) (hb : AngularKernel b)
    (hd : AngularKernel d) (hg : ∀ p, g (reflect p) = g p) :
    Integrable (pairCost g b) pairMeasure ↔ Integrable (pairCost g d) pairMeasure := by
  rw [← pair_integrable_symm hg hb, ← pair_integrable_symm hg hd]
  exact integrable_congr (h.pair_ae g)

theorem SameSymm.pair_integral (h : SameSymm b d) (hb : AngularKernel b)
    (hd : AngularKernel d) (hg : ∀ p, g (reflect p) = g p) :
    (∫ p, pairCost g b p ∂pairMeasure) = ∫ p, pairCost g d p ∂pairMeasure := by
  rw [← pair_integral_symm hg hb, ← pair_integral_symm hg hd]
  exact integral_congr_ae (h.pair_ae g)

theorem SameSymm.finitePair (h : SameSymm b d) (hb : AngularKernel b) (hd : AngularKernel d)
    (hf : PositiveSphere f) (he : EvenSphere f) : FinitePair b f ↔ FinitePair d f := by
  have hk := h.pair_integrable hb hd (jumpCost_reflect hf he)
  have hh := h.pair_integrable hb hd (hellCost_reflect he)
  exact ⟨fun H => ⟨hk.mp H.curvature, hh.mp H.hellinger⟩,
    fun H => ⟨hk.mpr H.curvature, hh.mpr H.hellinger⟩⟩

theorem SameSymm.jumpK_eq (h : SameSymm b d) (hb : AngularKernel b) (hd : AngularKernel d)
    (hf : PositiveSphere f) (he : EvenSphere f) : jumpK b f = jumpK d f :=
  h.pair_integral hb hd (jumpCost_reflect hf he)

theorem SameSymm.jumpH_eq (h : SameSymm b d) (hb : AngularKernel b) (hd : AngularKernel d)
    (he : EvenSphere f) : jumpH b f = jumpH d f :=
  h.pair_integral hb hd (hellCost_reflect he)

private lemma continuous_jumpCost (hf : PositiveSphere f) : Continuous (jumpCost f) := by
  have hc : Continuous (fun x : Sphere => f x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hf.1 x).continuousAt.comp continuous_subtypeVal.continuousAt
  have hg : Continuous (fun x : Sphere => gradient (fun z => Real.log (f z)) x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hd := ((hf.1 x).log (hf.2 x).ne').continuousAt_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.comp
      (hd.comp continuous_subtypeVal.continuousAt)
  have ht : Continuous (logGrad f) :=
    hg.sub ((hg.inner (𝕜 := ℝ) continuous_subtypeVal).smul continuous_subtypeVal)
  have hv : Continuous (fun p : Pair => f p.1) := hc.comp continuous_fst
  unfold jumpCost
  apply Continuous.div_const
  refine Continuous.mul ?_ hv
  unfold cost transport
  fun_prop

private lemma jumpExtended_ne_top (hb : AngularKernel b) (hf : PositiveSphere f) :
    jumpExtended b f ≠ ∞ ↔ Integrable (pairCost (jumpCost f) b) pairMeasure := by
  have hc : Measurable cosine := by unfold cosine; fun_prop
  have hm : Measurable (pairCost (jumpCost f) b) :=
    (continuous_jumpCost hf).measurable.mul (hb.1.comp hc)
  exact lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun p => mul_nonneg (jumpCost_nonneg hf p) (hb.2.1 _ (cosine_mem p)))

/-- The nonnegative extended functional agrees even before finiteness is known. -/
theorem SameSymm.jumpExtended_eq (h : SameSymm b d) (hb : AngularKernel b)
    (hd : AngularKernel d) (hf : PositiveSphere f) (he : EvenSphere f) :
    jumpExtended b f = jumpExtended d f := by
  have hi := h.pair_integrable hb hd (jumpCost_reflect hf he)
  by_cases hbi : Integrable (pairCost (jumpCost f) b) pairMeasure
  · have hfinite {k : Kernel} (hk : AngularKernel k)
        (hi : Integrable (pairCost (jumpCost f) k) pairMeasure) :
        jumpExtended k f = ENNReal.ofReal (jumpK k f) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun p => mul_nonneg (jumpCost_nonneg hf p) (hk.2.1 _ (cosine_mem p)))).symm
    rw [hfinite hb hbi, hfinite hd (hi.mp hbi), h.jumpK_eq hb hd hf he]
  · have hdi := mt hi.mpr hbi
    exact (not_ne_iff.mp (mt (jumpExtended_ne_top hb hf).mp hbi)).trans
      (not_ne_iff.mp (mt (jumpExtended_ne_top hd hf).mp hdi)).symm

/-- A given certificate transfers unchanged, including both finiteness conclusions. -/
theorem SameSymm.certified (h : SameSymm b d) (hb : AngularKernel b) (hd : AngularKernel d)
    (L : ℝ) : Certified b L ↔ Certified d L := by
  unfold Certified
  refine forall_congr' fun f => forall_congr' fun hf => forall_congr' fun he => ?_
  rw [h.finitePair hb hd hf he, h.jumpK_eq hb hd hf he, h.jumpH_eq hb hd he]

end Fisher.Representative
