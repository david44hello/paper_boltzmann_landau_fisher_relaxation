-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma le_liminf_add_ennreal (f₁ f₂ : ℕ → ℝ≥0∞) :
    liminf f₁ atTop + liminf f₂ atTop ≤ liminf (fun n => f₁ n + f₂ n) atTop := by
  have hne₁ : {a : ℝ≥0∞ | ∀ᶠ n in atTop, a ≤ f₁ n}.Nonempty :=
    ⟨0, Eventually.of_forall fun _ => zero_le⟩
  have hne₂ : {b : ℝ≥0∞ | ∀ᶠ n in atTop, b ≤ f₂ n}.Nonempty :=
    ⟨0, Eventually.of_forall fun _ => zero_le⟩
  rw [liminf_eq, liminf_eq, liminf_eq]
  rw [ENNReal.sSup_add hne₁]
  refine iSup₂_le fun a (ha : ∀ᶠ n in atTop, a ≤ f₁ n) => ?_
  rw [ENNReal.add_sSup hne₂]
  refine iSup₂_le fun b (hb : ∀ᶠ n in atTop, b ≤ f₂ n) => ?_
  refine le_sSup ?_
  exact (ha.and hb).mono fun n ⟨h1, h2⟩ => add_le_add h1 h2

theorem lower_integrals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (G : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞) (E : ℕ → ℝ≥0∞) (e A : ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (G n) μ)
    (hg : ∀ᵐ x ∂μ, g x ≤ liminf (fun n => G n x) atTop)
    (he : e ≤ liminf E atTop)
    (ha : ℕ → ℝ≥0∞) (ht : Tendsto ha atTop (𝓝 A))
    (hb : ∀ᶠ n in atTop, E n + (∫⁻ x, G n x ∂μ) ≤ ha n) :
    e + (∫⁻ x, g x ∂μ) ≤ A := by
  have h1 : ∫⁻ x, g x ∂μ ≤ ∫⁻ x, liminf (fun n => G n x) atTop ∂μ :=
    lintegral_mono_ae hg
  have h2 : ∫⁻ x, liminf (fun n => G n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, G n x ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le' hm
  have h3 : e + ∫⁻ x, g x ∂μ ≤ liminf E atTop + liminf (fun n => ∫⁻ x, G n x ∂μ) atTop :=
    add_le_add he (h1.trans h2)
  have h4 : liminf E atTop + liminf (fun n => ∫⁻ x, G n x ∂μ) atTop ≤
      liminf (fun n => E n + ∫⁻ x, G n x ∂μ) atTop :=
    le_liminf_add_ennreal E (fun n => ∫⁻ x, G n x ∂μ)
  have h5 : liminf (fun n => E n + ∫⁻ x, G n x ∂μ) atTop ≤ liminf ha atTop :=
    liminf_le_liminf hb
  have h6 : liminf ha atTop = A := ht.liminf_eq
  calc
    e + ∫⁻ x, g x ∂μ ≤ liminf E atTop + liminf (fun n => ∫⁻ x, G n x ∂μ) atTop := h3
    _ ≤ liminf (fun n => E n + ∫⁻ x, G n x ∂μ) atTop := h4
    _ ≤ liminf ha atTop := h5
    _ = A := h6

end Fisher
