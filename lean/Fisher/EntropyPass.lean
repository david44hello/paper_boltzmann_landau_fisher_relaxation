-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.EntropyLimit
public import Fisher.LowerIntegrals
public import Fisher.TimeCompact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {Q : ℕ → Collision} {γ H : ℕ → ℝ} {f : Flow} {F : ℕ → Flow}
  {G : ℝ → V → V} {D : ℕ → ℝ → ℝ} {d : ℝ → ℝ≥0∞} {T : ℝ}

/-- A time slice of the smooth sequence and a root-gradient limit suffice
for passage to the integrated entropy inequality. The lower semicontinuity
of the collision dissipation is isolated from that of the density entropy. -/
theorem entropy_pass (hT : 0 < T)
    (h : ∀ n, SmoothSolution (Q n) (γ n) T (H n) (F n) (D n))
    (hn : Normalized (f T)) (hg : RootGrad (f T) (G T))
    (hi : Tendsto (fun n => entropy (F n 0)) atTop (𝓝 (entropy (f 0))))
    (ht : ∀ᵐ v, Tendsto (fun n => F n T v) atTop (𝓝 (f T v)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      d t ≤ liminf (fun n => ENNReal.ofReal (D n t)) atTop) :
    ENNReal.ofReal (entropy (f T)) + (∫⁻ t in Ioc 0 T, d t) ≤
      ENNReal.ofReal (entropy (f 0)) := by
  have hT' : T ∈ Ioc 0 T := ⟨hT,le_rfl⟩
  have roots (n : ℕ) : RootGrad (F n T) (gradient (rootD (F n T))) :=
    classical_root ((h n).classical.smooth T hT') ((h n).classical.positive T hT')
      ((h n).strip.root _ hT')
  have he := entropy_fatou (F := fun n => F n T) hn hg
    (fun n => ⟨(h n).strip.normalized T hT',_,roots n⟩) ht
  have hm (n : ℕ) := (h n).entropy.dissipation _ hT'
  apply lower_integrals (fun n t => ENNReal.ofReal (D n t)) _ _ _ _
    (fun n => (hm n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hd he
    (fun n => ENNReal.ofReal (entropy (F n 0))) ((ENNReal.continuous_ofReal.tendsto _).comp hi)
  apply Eventually.of_forall
  intro n
  have hE := (h n).entropy
  have hpos := relative_entropy_nonneg ((h n).strip.normalized _ hT')
    (Covariance.entropy_integrable ((h n).strip.normalized _ hT') (roots n))
  have hnn : 0 ≤ ∫ t in Ioc 0 T, D n t := setIntegral_nonneg measurableSet_Ioc hE.nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal (hm n) (ae_restrict_of_forall_mem
    measurableSet_Ioc hE.nonneg), ← ENNReal.ofReal_add hpos hnn]
  exact ENNReal.ofReal_le_ofReal (hE.bound _ hT')

theorem initial_distance {g : Density} {U : ℕ → Density}
    (hu : InitApprox.Approximation g U) :
    Tendsto (fun n => lpNorm (U n - g) 1 volume) atTop (𝓝 0) := by
  have hi := Covariance.density_integrable hu.normalized
  have h0 := (hu.homogeneous (q := 0) le_rfl (by simpa using hi)).2.1
  simp only [Real.rpow_zero,one_mul] at h0
  apply h0.congr
  intro n
  have hn := Covariance.density_integrable (hu.prepared n).normalized
  rw [lpNorm_one_eq_integral_norm (hn.sub hi).aestronglyMeasurable]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

theorem initial_pairings {g : Density} {U : ℕ → Density}
    (hu : InitApprox.Approximation g U) {φ : Density}
    (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => RoughInfo.pairing (U n) φ) atTop (𝓝 (RoughInfo.pairing g φ)) :=
  RoughInfo.pairing_continuous
    (fun n => Covariance.density_integrable (hu.prepared n).normalized)
    (Covariance.density_integrable hu.normalized) (initial_distance hu) hd hc

end Fisher
