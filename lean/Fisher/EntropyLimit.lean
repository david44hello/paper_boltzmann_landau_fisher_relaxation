-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.SmoothSolution
public import Fisher.InitApprox
public import Fisher.RoughInfo

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

/-- Subtracting the affine tangent gives a nonnegative integrand, so Fatou
applies on all of velocity space without an integrable lower bound for f log f. -/
def centeredEntropy (g : Density) : Density :=
  fun v => g v * Real.log (g v / gauss v) - (g v - gauss v)

theorem centered_nonneg {g : Density} (hn : Normalized g) :
    ∀ᵐ v, 0 ≤ centeredEntropy g v := by
  filter_upwards [hn.nonneg] with v hv
  have hg := Sobolev.gauss_pos v
  unfold centeredEntropy
  rcases hv.eq_or_lt with h|hp
  · rw [← h,zero_mul]
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hg hp)
  rw [Real.log_div hg.ne' hp.ne'] at h
  rw [Real.log_div hp.ne' hg.ne']
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub (g v) (gauss v / g v),mul_div_cancel₀ _ hp.ne'] at h'
  linarith

variable {g : Density} {F : ℕ → Density} {A : V → V}

private lemma gauss_integrable : Integrable gauss :=
  .of_integral_ne_zero (by rw [Sobolev.gauss_mass]; norm_num)

theorem centered_integrable (hn : Normalized g) (hA : RootGrad g A) :
    Integrable (centeredEntropy g) :=
  (Covariance.entropy_integrable hn hA).sub
    ((Covariance.density_integrable hn).sub gauss_integrable)

theorem centered_integral (hn : Normalized g) (hA : RootGrad g A) :
    (∫⁻ v, ENNReal.ofReal (centeredEntropy g v)) = ENNReal.ofReal (entropy g) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (centered_integrable hn hA) (centered_nonneg hn)]
  unfold centeredEntropy
  rw [integral_sub (Covariance.entropy_integrable hn hA)
      (show Integrable (fun v => g v - gauss v) from
        (Covariance.density_integrable hn).sub gauss_integrable),
    integral_sub (Covariance.density_integrable hn) gauss_integrable, hn.mass, Sobolev.gauss_mass,
    sub_self,sub_zero]
  rfl

theorem entropy_fatou (hn : Normalized g) (hA : RootGrad g A)
    (hF : ∀ n, Normalized (F n) ∧ ∃ G, RootGrad (F n) G)
    (ht : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (g v))) :
    ENNReal.ofReal (entropy g) ≤ liminf (fun n => ENNReal.ofReal (entropy (F n))) atTop := by
  let h := fun n v => ENNReal.ofReal (centeredEntropy (F n) v)
  have hm (n : ℕ) : AEMeasurable (h n) volume := by
    obtain ⟨h₁,G,h₂⟩ := hF n
    exact (centered_integrable h₁ h₂).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he : (fun n => ENNReal.ofReal (entropy (F n))) = fun n => ∫⁻ v, h n v := by
    funext n
    obtain ⟨h₁,G,h₂⟩ := hF n
    exact (centered_integral h₁ h₂).symm
  rw [he, ← centered_integral hn hA]
  apply le_trans _ (lintegral_liminf_le' (u := atTop) hm)
  apply lintegral_mono_ae
  filter_upwards [ht] with v hv
  have hc : Tendsto (fun n => centeredEntropy (F n) v) atTop (𝓝 (centeredEntropy g v)) :=
    (((InitApprox.continuous_entropy_at v).tendsto _).comp hv).sub (hv.sub_const _)
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hc).liminf_eq.symm.le

end Fisher
