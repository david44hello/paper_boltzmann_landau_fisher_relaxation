-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

variable {b : Kernel} {f u : Sphere → ℝ} {g g' : Sphere → V}

/-- Uniqueness in the distributional definition. Push the surface
measure forward to ambient space to test against compactly supported
smooth functions. -/
theorem Sobolev.unique (h : Sobolev u g) (h' : Sobolev u g') : g =ᵐ[surf] g' := by
  classical
  let ι : Sphere → V := Subtype.val
  let ext (a : Sphere → V) (v : V) := if hv : v ∈ Sphere then a ⟨v, hv⟩ else 0
  have hext (a : Sphere → V) (x : Sphere) : ext a (ι x) = a x := by
    simp [ext, ι]
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal
    (isCompact_sphere (0 : V) 1).isClosed.measurableSet
  have hi {a : Sphere → V} (ha : Sobolev u a) :
      LocallyIntegrable (ext a) (surf.map ι) := by
    apply Integrable.locallyIntegrable
    rw [hι.integrable_map_iff, show ext a ∘ ι = a from funext (hext a)]
    exact ha.grad.integrable (by norm_num)
  have hw (φ : Density) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (w : V)
      {a : Sphere → V} (ha : Sobolev u a) :
      ⟪w, ∫ x, φ x • ext a x ∂(surf.map ι)⟫ =
        -(∫ x : Sphere, u x * (⟪tangential φ x, w⟫ - 2 * ⟪w, (x : V)⟫ * φ x) ∂surf) := by
    rw [← integral_inner ((hi ha).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc), hι.integral_map, ← ha.parts w φ hφ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [hext, real_inner_smul_right, real_inner_comm, mul_comm]
  have heq : ext g =ᵐ[surf.map ι] ext g' := by
    apply ae_eq_of_integral_contDiff_smul_eq (hi h) (hi h')
    intro φ hφ hφc
    exact ext_inner_left ℝ fun w => (hw φ hφ hφc w h).trans (hw φ hφ hφc w h').symm
  filter_upwards [ae_of_ae_map hι.measurable.aemeasurable heq] with x hx
  simpa only [hext] using hx

lemma K_congr {s t : Sphere → V} {f' : Sphere → ℝ} (hf : f =ᵐ[surf] f')
    (hs : s =ᵐ[surf] t) : K b f s = K b f' t := by
  apply lintegral_congr_ae
  filter_upwards [ae_fst hf, ae_fst hs, ae_snd hs] with p hp h₁ h₂
  simp only [curvature, hp, h₁, h₂]

/-- The integral in the finite-domain branch can be computed with any
weak gradient of the square root. -/
theorem weakK_eq (h : Sobolev (fun x => Real.sqrt (f x)) g) :
    weakK b f = K b f (score f g) := by
  unfold weakK
  let hex : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g := ⟨g, h⟩
  rw [dite_eq_left hex]
  apply K_congr EventuallyEq.rfl
  filter_upwards [hex.choose_spec.unique h] with x hx
  simp only [score, hx]

theorem weakK_zero_ae (hf : f =ᵐ[surf] 0) : weakK b f = 0 := by
  have h : Sobolev (fun x => Real.sqrt (f x)) 0 := by
    refine ⟨MemLp.ae_eq ?_ MemLp.zero, MemLp.zero, ?_, ?_⟩
    · filter_upwards [hf] with x hx
      simp [hx]
    · simp
    · intro w φ _
      have hz : (fun x : Sphere => Real.sqrt (f x) *
          (⟪tangential φ x, w⟫ - 2 * ⟪w, (x : V)⟫ * φ x)) =ᵐ[surf] 0 := by
        filter_upwards [hf] with x hx
        simp [hx]
      rw [integral_congr_ae hz]
      simp
  rw [weakK_eq h, K_congr hf EventuallyEq.rfl]
  simp [K, curvature]

lemma Sobolev.congr {v : Sphere → ℝ} (h : Sobolev u g) (he : u =ᵐ[surf] v) :
    Sobolev v g := by
  refine ⟨MemLp.ae_eq he h.value, h.grad, h.tangent, ?_⟩
  intro w φ hφ
  rw [h.parts w φ hφ]
  congr 1
  exact integral_congr_ae (he.mul EventuallyEq.rfl)

lemma H_congr {f' : Sphere → ℝ} (he : f =ᵐ[surf] f') : H b f = H b f' := by
  apply lintegral_congr_ae
  filter_upwards [ae_fst he, ae_snd he] with p hp hq
  simp only [hellinger, hp, hq]

/-- The curvature depends only on the L¹ class, including on the
complement of the square-root Sobolev domain. -/
theorem weakK_congr {f' : Sphere → ℝ} (he : f =ᵐ[surf] f') : weakK b f = weakK b f' := by
  have hr : (fun x => Real.sqrt (f x)) =ᵐ[surf] (fun x => Real.sqrt (f' x)) :=
    he.fun_comp Real.sqrt
  by_cases h : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g
  · obtain ⟨g,hg⟩ := h
    rw [weakK_eq hg, weakK_eq (hg.congr hr)]
    apply K_congr he
    filter_upwards [he] with x hx
    simp only [score, hx]
  · rw [weakK_of_not_sobolev h, weakK_of_not_sobolev]
    exact fun ⟨g,hg⟩ => h ⟨g, hg.congr hr.symm⟩

open _root_.Classical in
/-- Spherical Fisher information, extended by infinity when the
square root has no square-integrable weak gradient. -/
def weakI (f : Sphere → ℝ) : ℝ≥0∞ :=
  if h : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g then
    ENNReal.ofReal (4 * ∫ x, ‖h.choose x‖^2 ∂surf)
  else ⊤

lemma weakI_eq (h : Sobolev (fun x => Real.sqrt (f x)) g) :
    weakI f = ENNReal.ofReal (4 * ∫ x, ‖g x‖^2 ∂surf) := by
  let hex : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g := ⟨g, h⟩
  rw [weakI, dite_eq_left hex]
  have hi : (∫ x, ‖hex.choose x‖^2 ∂surf) = ∫ x, ‖g x‖^2 ∂surf := by
    apply integral_congr_ae
    filter_upwards [hex.choose_spec.unique h] with x hx
    rw [hx]
  rw [hi]

lemma weakI_ne_top_iff : weakI f ≠ ⊤ ↔ ∃ g, Sobolev (fun x => Real.sqrt (f x)) g := by
  unfold weakI
  split
  · exact iff_of_true ENNReal.ofReal_ne_top ‹_›
  · exact iff_of_false (not_not.mpr rfl) ‹_›

theorem weakI_congr {f' : Sphere → ℝ} (he : f =ᵐ[surf] f') : weakI f = weakI f' := by
  have hr : (fun x => Real.sqrt (f x)) =ᵐ[surf] (fun x => Real.sqrt (f' x)) :=
    he.fun_comp Real.sqrt
  by_cases h : ∃ g, Sobolev (fun x => Real.sqrt (f x)) g
  · obtain ⟨g,hg⟩ := h
    rw [weakI_eq hg, weakI_eq (hg.congr hr)]
  · have h' : ¬∃ g, Sobolev (fun x => Real.sqrt (f' x)) g :=
      fun ⟨g,hg⟩ => h ⟨g, hg.congr hr.symm⟩
    simp [weakI, h, h']

end Fisher.WeakSphere
