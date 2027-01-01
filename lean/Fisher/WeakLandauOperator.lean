-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauTruncation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment

abbrev GradSpace := Lp V 2 (volume : Measure V)
abbrev PairSpace := Lp V 2 pairs

variable {u v : Density} {G H : V → V}

lemma truncated_congr (γ : ℝ) (n : ℕ) (u : Density) (h : G =ᵐ[volume] H) :
    truncated γ n u G =ᵐ[pairs] truncated γ n u H := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hv hw
  simp only [truncated, pairGrad, hv, hw]

lemma project_add (z a b : V) : project z (a + b) = project z a + project z b := by
  unfold project tanProj
  rw [inner_add_left, add_smul]
  abel

lemma truncated_sub (γ : ℝ) (n : ℕ) (u v : Density) (G : V → V) :
    truncated γ n (u - v) G = truncated γ n u G - truncated γ n v G := by
  have h (z a b : V) : project z (a - b) = project z a - project z b := by
    unfold project tanProj
    rw [inner_sub_left, sub_smul]
    abel
  funext p
  have e : pairGrad (u - v) G p = pairGrad u G p - pairGrad v G p := by
    simp only [pairGrad, Pi.sub_apply, sub_smul]
    abel
  simp only [truncated, Pi.sub_apply, e, h, smul_sub]

/-- With the root fixed, the truncated projected product gradient
depends continuously and linearly on the gradient. -/
def gradientMap (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) : GradSpace →L[ℝ] PairSpace :=
  LinearMap.mkContinuous
    { toFun := fun A => (truncated_two γ n hu (Lp.memLp A)).1.toLp _
      map_add' := by
        intro A B
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        refine (truncated_congr γ n u (Lp.coeFn_add A B)).trans (.of_forall fun p => ?_)
        have e : pairGrad u (⇑A + ⇑B) p = pairGrad u A p + pairGrad u B p := by
          simp only [pairGrad, Pi.add_apply, smul_add]
          abel
        simp only [truncated, Pi.add_apply, e, project_add, smul_add]
      map_smul' := by
        intro c A
        change _ = c • _
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        refine (truncated_congr γ n u (Lp.coeFn_smul c A)).trans (.of_forall fun p => ?_)
        have e : pairGrad u (c • ⇑A) p = c • pairGrad u A p := by
          simp only [pairGrad, Pi.smul_apply]
          module
        simp only [truncated, Pi.smul_apply, e, project_smul]
        exact smul_comm _ _ _ }
    (2 * (n : ℝ) * lpNorm u 2 volume)
    (by
      intro A
      change ‖(truncated_two γ n hu (Lp.memLp A)).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, toReal_eLpNorm]
      exact (truncated_two γ n hu (Lp.memLp A)).2.trans_eq
        (by rw [← toReal_eLpNorm, ← toReal_eLpNorm, Lp.norm_def]))

lemma gradientMap_apply (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    gradientMap γ n hu (hg.toLp G) = (truncated_two γ n hu hg).1.toLp _ :=
  MemLp.toLp_congr (truncated_two γ n hu (Lp.memLp (hg.toLp G))).1
    (truncated_two γ n hu hg).1 (truncated_congr γ n u hg.coeFn_toLp)

lemma gradientMap_dist (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hg : MemLp G 2 volume) :
    ‖gradientMap γ n hu (hg.toLp G) - gradientMap γ n hv (hg.toLp G)‖ ≤
      (2 * (n : ℝ) * ‖hu.toLp u - hv.toLp v‖) * lpNorm G 2 volume := by
  rw [gradientMap_apply, gradientMap_apply, ← MemLp.toLp_sub, Lp.norm_toLp,
    ← MemLp.toLp_sub, Lp.norm_toLp, ← truncated_sub, toReal_eLpNorm, toReal_eLpNorm]
  exact (truncated_two γ n (hu.sub hv) hg).2

variable {U : ℕ → Density} {A : ℕ → V → V} {C : ℝ}

/-- A strongly converging scalar factor and a weakly converging bounded
gradient give weak convergence of the projected pair fields. -/
theorem truncated_weak (γ : ℝ) (n : ℕ) (hu : Converges₂ U u)
    (ha : ∀ j, MemLp (A j) 2 volume) (hg : MemLp G 2 volume)
    (hb : ∀ j, lpNorm (A j) 2 volume ≤ C) (hw : RoughInfo.WeakLimit A G)
    (Z : PairSpace) :
    Tendsto (fun j => ⟪gradientMap γ n (hu.each j) ((ha j).toLp (A j)), Z⟫)
      atTop (𝓝 ⟪gradientMap γ n hu.mem (hg.toLp G), Z⟫) := by
  let T := gradientMap γ n hu.mem
  let y := ContinuousLinearMap.adjoint T Z
  have hweak : Tendsto (fun j => ⟪T ((ha j).toLp (A j)), Z⟫)
      atTop (𝓝 ⟪T (hg.toLp G), Z⟫) := by
    have h : Tendsto (fun j => ⟪(ha j).toLp (A j), y⟫) atTop (𝓝 ⟪hg.toLp G, y⟫) := by
      have e {B : V → V} (hm : MemLp B 2 volume) :
          ⟪hm.toLp B, y⟫ = ∫ v, ⟪B v, y v⟫ := by
        simpa only [Lp.toLp_coeFn] using inner_toLp hm (Lp.memLp y)
      simpa only [e] using hw y (Lp.memLp y)
    simpa only [y, ContinuousLinearMap.adjoint_inner_right] using h
  have hdiff : Tendsto (fun j => gradientMap γ n (hu.each j) ((ha j).toLp (A j)) -
      T ((ha j).toLp (A j))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs := ((tendsto_iff_norm_sub_tendsto_zero.mp hu.limit).const_mul
      (2 * (n : ℝ))).mul_const C
    rw [mul_zero, zero_mul] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => norm_nonneg _) (fun j => ?_)
    exact (gradientMap_dist γ n (hu.each j) hu.mem (ha j)).trans
      (mul_le_mul_of_nonneg_left (hb j) (by positivity))
  have h := (hdiff.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Z))).add hweak
  simpa only [inner_sub_left, sub_add_cancel, inner_zero_left, zero_add] using h

lemma gradientMap_norm (γ : ℝ) (n : ℕ) (hu : MemLp u 2 volume) (hg : MemLp G 2 volume) :
    ‖gradientMap γ n hu (hg.toLp G)‖ = lpNorm (truncated γ n u G) 2 pairs := by
  rw [gradientMap_apply, Lp.norm_toLp, toReal_eLpNorm]

/-- Weak lower bound with a prescribed extended limit of the approximating
energies. The lower bound is obtained from a supporting affine functional
at each truncated limit field. -/
theorem production_le_limit {F : ℕ → Density} {f : Density} {D : ℝ≥0∞} (γ : ℝ)
    (hu : Converges₂ (fun j => root (F j)) (root f))
    (ha : ∀ j, MemLp (A j) 2 volume) (hg : MemLp G 2 volume)
    (hb : ∀ j, lpNorm (A j) 2 volume ≤ C) (hw : RoughInfo.WeakLimit A G)
    (hd : Tendsto (fun j => production γ (F j) (A j)) atTop (𝓝 D)) :
    production γ f G ≤ D := by
  apply production_le_of_truncated γ hu.mem hg
  intro n
  let Z := gradientMap γ n hu.mem (hg.toLp G)
  let X := fun j => gradientMap γ n (hu.each j) ((ha j).toLp (A j))
  have t : Tendsto (fun j => ⟪X j, Z⟫) atTop (𝓝 ⟪Z, Z⟫) :=
    truncated_weak γ n hu ha hg hb hw Z
  have s := ENNReal.tendsto_ofReal ((t.const_mul 2).sub_const (‖Z‖ ^ 2))
  rw [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at s
  rw [← gradientMap_norm γ n hu.mem hg]
  refine le_of_tendsto_of_tendsto s hd (.of_forall fun j => ?_)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (truncated_le_production γ n (hu.each j) (ha j))
  rw [← gradientMap_norm γ n (hu.each j) (ha j)]
  change 2 * ⟪X j, Z⟫ - ‖Z‖ ^ 2 ≤ ‖X j‖ ^ 2
  have h := sq_nonneg ‖X j - Z‖
  rw [norm_sub_sq_real] at h
  linarith

end Fisher.WeakLandau
