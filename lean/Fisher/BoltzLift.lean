-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzLiftChain
public import Fisher.BoltzLiftExhaust
public import Fisher.BoltzLiftStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.BoltzLift
open HolderLift

/-- Theorem 4.4(a). Integrated radial and angular lifting for the Boltzmann
equation. The angular certificate may hold at the radial threshold, and
the lower endpoint of the kinetic exponent range is included. -/
theorem boltzmann_lift {f : Flow} {b : Kernel} {γ L T t₁ t₂ : ℝ}
    (hγ : -3 ≤ γ) (hγ' : γ ≤ 1) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hL : γ ^ 2 / 4 ≤ L) (hcert : Certified b L)
    (h : Classical (.boltzmann b) γ T f) (hreg : LiftRegularity T f)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (hz : SphericalZoneFormula) :
    ENNReal.ofReal (fisherInfo (gradient (rootD (f t₂)))) + ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ t in Icc t₁ t₂, ∫⁻ m : V, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (raw γ (boltzmannDefect b γ) (f t) (m, r))) ≤
      ENNReal.ofReal (fisherInfo (gradient (rootD (f t₁)))) := by
  have ht' : Icc t₁ t₂ ⊆ Ioc 0 T := fun _ h' => ⟨ht₁.trans_le h'.1, h'.2.trans ht₂⟩
  have hf (t) (h' : t ∈ Icc t₁ t₂) := h.smooth t (ht' h')
  have hp (t) (h' : t ∈ Icc t₁ t₂) := h.positive t (ht' h')
  have hcont : ContinuousOn (Function.uncurry f) (Icc t₁ t₂ ×ˢ univ) :=
    h.continuous.mono (Set.prod_mono ht' (Subset.refl _))
  obtain ⟨K, hK, hsp⟩ := spatial_bounds hf hreg ht₁ ht ht₂
  let A := collisionEnvelope b (K + 180)
  have hA : Integrable A := envelope_integrable _ _
  have ha := angular_control hz hb hB hγ hγ' background_smooth
    (background_bounds.enlarge (show 180 ≤ K + 180 by linarith))
  have hq (t) (htm : t ∈ Icc t₁ t₂) :
      AngularControl b γ (f t) A ∧ AngularControl b γ (regularize 0 (f t)) A :=
    ⟨angular_control hz hb hB hγ hγ' (hf t htm) ((hsp t htm 0).remove_background (hf t htm)),
      angular_control hz hb hB hγ hγ' (regularize_smooth (hf t htm) 0)
        ((hsp t htm 0).enlarge (by linarith))⟩
  let C := 2922 * K
  have hC (t) (htm : t ∈ Icc t₁ t₂) (n) : ScoreBounds (regularize n (f t)) C :=
    (hsp t htm n).score hK (regularize_smooth (hf t htm) n) (regularize_pos (hp t htm) n)
  have hslice (t) (htm : t ∈ Icc t₁ t₂) (n) : Slice (regularize n (f t)) (ε n) K :=
    ⟨regularize_smooth (hf t htm) n, fun v => le_add_of_nonneg_left (hp t htm v).le,
      hsp t htm n, ε_pos n, hK⟩
  have hvar := time_variation hb h hreg ht₁ ht ht₂
  obtain ⟨hi, herr⟩ := error_limit hcont hp hA C
  let J := fun n t => fisherRate T f n t + errorRate C A n f t
  let U := fun n => ∫ t in Icc t₁ t₂, J n t
  let D := fun n => ∫⁻ z, ENNReal.ofReal (dissipation b γ (regularize n ∘ f) z) ∂strip t₁ t₂
  have hbnd (n : ℕ) : 0 ≤ U n ∧ ENNReal.ofReal (4 * Real.pi) * D n ≤ ENNReal.ofReal (U n) := by
    have hJ : IntegrableOn (J n) (Icc t₁ t₂) := ((hvar n).integrable ht).add (hi n)
    have hs' (t) (htm : t ∈ Icc t₁ t₂) :=
      regularized_static hb hL hcert (hf t htm) (hp t htm)
        (equation_cutoff h (ht' htm)) hA (hq t htm).1 (hq t htm).2 ha n
        (hC t htm n) ((hslice t htm n).cutoff_identity hb hcert hγ hγ' hz compact_green)
        ((hslice t htm n).hell_integrable hz hb hcert hγ hγ')
    have hcont' : ContinuousOn (Function.uncurry (regularize n ∘ f)) (Icc t₁ t₂ ×ˢ univ) :=
      hcont.add (continuousOn_const.mul (background_smooth.continuous.comp continuous_snd).continuousOn)
    exact ⟨integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht' =>
      (hs' t ht').1), integrate_static hb hcont' (fun t h' => regularize_pos (hp t h') n)
        hJ hs'⟩
  have hl := left_mem_Icc.mpr ht
  have hr := right_mem_Icc.mpr ht
  let Δ := scoreInfo (f t₁) - scoreInfo (f t₂)
  have htend : Tendsto U atTop (𝓝 Δ) := by
    have hv := ((scoreInfo_limit (hf _ hl) (hp _ hl) (hC _ hl)).sub
      (scoreInfo_limit (hf _ hr) (hp _ hr) (hC _ hr))).add herr
    rw [add_zero] at hv
    refine hv.congr' (.of_forall fun n => ?_)
    dsimp [U, J]
    rw [integral_add ((hvar n).integrable ht) (hi n), (hvar n).integral ht]
  have hΔ : 0 ≤ Δ := ge_of_tendsto htend (.of_forall fun n => (hbnd n).1)
  have hlim : ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ z, ENNReal.ofReal (dissipation b γ f z) ∂strip t₁ t₂) ≤ ENNReal.ofReal Δ := by
    have hfat := dissipation_limit hb hcert hcont hf hp γ
    have hlower := ENNReal.le_liminf_mul (f := atTop)
      (u := fun _ : ℕ => ENNReal.ofReal (4 * Real.pi)) (v := D)
    rw [liminf_const] at hlower
    refine (mul_le_mul_right hfat _).trans (hlower.trans ?_)
    exact le_trans (liminf_le_liminf (Eventually.of_forall fun n => (hbnd n).2))
      (ENNReal.tendsto_ofReal htend).liminf_eq.le
  have hpos : 0 ≤ scoreInfo (f t₂) :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hp _ hr v).le
  rw [← scoreInfo_eq_fisherInfo ((hf _ hr).differentiable (by simp)) (hp _ hr),
      ← scoreInfo_eq_fisherInfo ((hf _ hl).differentiable (by simp)) (hp _ hl),
      ← dissipation_iterated hb hcont hp γ]
  refine (add_le_add_right hlim _).trans ?_
  rw [← ENNReal.ofReal_add hpos hΔ, show scoreInfo (f t₂) + Δ = scoreInfo (f t₁) by
    dsimp [Δ]; ring]

end Fisher.BoltzLift
