-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakLandauOperator
public import Fisher.WeakLandauStrips
public import Fisher.WeakLandauCoulomb
public import Fisher.WeakLandauZeros

@[expose] public section

/-!
# Lower semicontinuity of Landau entropy production

At fixed positive time the square roots converge strongly in L².
After taking a subsequence realizing the liminf, the Fisher bound
gives weak convergence of their gradients. Truncating the radial
multiplier makes the projected product gradient a bounded linear map
of the gradient for each fixed root. An affine lower bound for its
squared norm and Fatou's lemma give the full inequality.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.WeakLandau
open Fisher.Sobolev Fisher.LandauMoment

variable {F : ℕ → Density} {A : ℕ → V → V} {f : Density} {G : V → V} {C : ℝ}

/-- The radial factor can be evaluated in the extended nonnegative
reals. Even when it is infinite on the diagonal, the product gradient
vanishes there, so its contribution is exactly zero. -/
theorem production_eq_extended (γ : ℝ) (f : Density) (G : V → V) :
    production γ f G = ∫⁻ p : V × V, 2 * ‖p.1-p.2‖ₑ^(γ+2) *
      ‖project (p.1-p.2) (pairGrad (root f) G p)‖ₑ ^ 2 ∂pairs := by
  apply lintegral_congr
  rintro ⟨v,w⟩
  by_cases h : v = w
  · simp [h, pairGrad, project, tanProj]
  · have hp : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    dsimp only
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_pow (norm_nonneg _)]
    simp

/-- Fixed-time lower semicontinuity of Landau production, including at zeros
of the density and at the Coulomb exponent. Only the approximating tail
needs to satisfy the Fisher bound. -/
theorem production_liminf (γ : ℝ)
    (hn : ∀ᶠ j in atTop, Normalized (F j) ∧ RootGrad (F j) (A j))
    (hb : ∀ᶠ j in atTop, relativeInfo (F j) (A j) ≤ C)
    (hf : Normalized f) (hg : RootGrad f G)
    (hl : Tendsto (fun j => lpNorm (F j - f) 1 volume) atTop (𝓝 0)) :
    production γ f G ≤ liminf (fun j => production γ (F j) (A j)) atTop := by
  let d := fun j => production γ (F j) (A j)
  obtain ⟨j, hd, hj⟩ : ∃ j : ℕ → ℕ,
      Tendsto (fun i => d (j i)) atTop (𝓝 (liminf d atTop)) ∧ Tendsto j atTop atTop :=
    exists_seq_tendsto_liminf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hj.eventually (hn.and hb))
  let k := fun i => j (i + N)
  have hk : Tendsto k atTop atTop := hj.comp (tendsto_add_atTop_nat N)
  have h (i : ℕ) : (Normalized (F (k i)) ∧ RootGrad (F (k i)) (A (k i))) ∧
      relativeInfo (F (k i)) (A (k i)) ≤ C := hN (i + N) (Nat.le_add_left _ _)
  obtain ⟨H, l, hm, hw, he⟩ := RoughInfo.of_l1 (F := F ∘ k) (A := A ∘ k)
    (fun i => (h i).1.1) (fun i => (h i).1.2) hf (hl.comp hk)
    (b := fun _ => C) (.of_forall fun i => (h i).2) tendsto_const_nhds
  have bound (i : ℕ) : lpNorm (A (k i)) 2 volume ≤ Real.sqrt (3 + C) := by
    apply Real.le_sqrt_of_sq_le
    linarith [RoughInfo.gradient_energy (h i).1.1 (h i).1.2, (h i).2,
      sq_nonneg (lpNorm (A (k i)) 2 volume)]
  have hr := RoughInfo.roots_converge (F := fun i => F (k (l i)))
    (fun i => (h (l i)).1.1) hf.nonneg hf.mass (hl.comp (hk.comp hm.tendsto_atTop))
  rw [production_congr γ hg he.rootGrad]
  exact production_le_limit (F := fun i => F (k (l i))) (A := fun i => A (k (l i)))
    γ hr (fun i => (h (l i)).1.2.2) he.rootGrad.2 (fun i => bound (l i)) hw
    ((hd.comp (tendsto_add_atTop_nat N)).comp hm.tendsto_atTop)

/-- Passage from the smooth logarithmic score formula to the weak root
formula. The finite integrals are stipulated for the two real-valued
functionals on the approximants. -/
theorem dissipation_liminf (γ : ℝ)
    (hn : ∀ᶠ j in atTop, Normalized (F j) ∧ ContDiff ℝ ∞ (F j) ∧ (∀ v, 0 < F j v) ∧
      MemLp (gradient (root (F j))) 2 volume ∧
      Integrable (pair (F j) (dissKernel γ (F j))) pairs)
    (hb : ∀ᶠ j in atTop, smoothInfo (F j) ≤ C)
    (hf : Normalized f) (hg : RootGrad f G)
    (hl : Tendsto (fun j => lpNorm (F j - f) 1 volume) atTop (𝓝 0)) :
    production γ f G ≤ liminf (fun j => ENNReal.ofReal (dissipation γ (F j))) atTop := by
  refine (production_liminf (A := fun j => gradient (root (F j))) γ ?_ hb hf hg hl).trans_eq ?_
  · filter_upwards [hn] with j hj
    exact ⟨hj.1, smooth_rootGrad hj.2.1 hj.2.2.1 hj.2.2.2.1⟩
  · apply liminf_congr
    filter_upwards [hn] with j hj
    exact production_eq_dissipation γ (hj.2.1.differentiable (by simp)) hj.2.2.1 hj.2.2.2.2

open Set

/-- For classical approximants the spatial decay hypotheses through order
two imply both finiteness conditions in the score formula. -/
theorem classical_liminf {T t γ : ℝ} {U : ℕ → Flow} (hγ : -3 ≤ γ) (ht : t ∈ Ioc 0 T)
    (hc : ∀ᶠ j in atTop, Classical .landau γ T (U j) ∧
      (∀ k ≤ 2, DecayOnStrips T (U j) k) ∧ Normalized (U j t))
    (hb : ∀ᶠ j in atTop, smoothInfo (U j t) ≤ C)
    (hf : Normalized f) (hg : RootGrad f G)
    (hl : Tendsto (fun j => lpNorm (U j t - f) 1 volume) atTop (𝓝 0)) :
    production γ f G ≤ liminf (fun j => ENNReal.ofReal (dissipation γ (U j t))) atTop := by
  refine dissipation_liminf (F := fun j => U j t) γ ?_ hb hf hg hl
  filter_upwards [hc] with j hj
  obtain ⟨hs, hd, hn⟩ := hj
  exact ⟨hn, hs.smooth t ht, hs.positive t ht, root_gradient_mem hs hd ht,
    strip_integrable hs hd ht hγ⟩

/-- Lower semicontinuity along a positive-time path in L¹. No time
regularity assumption is needed on the selected weak gradients. -/
theorem production_lowerSemicontinuousOn {S : Set ℝ} {g : Flow} {B : ℝ → V → V}
    (γ : ℝ) (hn : ∀ t ∈ S, Normalized (g t) ∧ RootGrad (g t) (B t))
    (hb : ∀ t ∈ S, ∃ K : ℝ, ∀ᶠ r in 𝓝[S] t, relativeInfo (g r) (B r) ≤ K)
    (hl : ∀ t ∈ S, Tendsto (fun r => lpNorm (g r - g t) 1 volume) (𝓝[S] t) (𝓝 0)) :
    LowerSemicontinuousOn (fun t => production γ (g t) (B t)) S := by
  rw [lowerSemicontinuousOn_iff_le_liminf]
  intro t ht
  let d := fun r => production γ (g r) (B r)
  have : (𝓝[S] t).NeBot := nhdsWithin_neBot_of_mem ht
  obtain ⟨r, hd, hr⟩ : ∃ r : ℕ → ℝ,
      Tendsto (fun i => d (r i)) atTop (𝓝 (liminf d (𝓝[S] t))) ∧ Tendsto r atTop (𝓝[S] t) :=
    exists_seq_tendsto_liminf
  obtain ⟨K, hK⟩ := hb t ht
  refine (production_liminf (F := g ∘ r) (A := B ∘ r) γ ?_ (hr.eventually hK)
    (hn t ht).1 (hn t ht).2 ((hl t ht).comp hr)).trans_eq hd.liminf_eq
  filter_upwards [hr.eventually eventually_mem_nhdsWithin] with i hi
  exact hn (r i) hi

/-- Fatou's inequality for a common finite time horizon. The information
bound may depend on the positive time and may diverge near time zero. -/
theorem lintegral_production_le {T γ : ℝ} {U : ℕ → Flow} {g : Flow} {B : ℝ → V → V}
    (hγ : -3 ≤ γ)
    (hc : ∀ j, Classical .landau γ T (U j) ∧ SchwartzStrips T (U j))
    (hn : ∀ t ∈ Ioc 0 T, ∀ᶠ j in atTop, Normalized (U j t))
    (hb : ∀ t ∈ Ioc 0 T, ∃ K : ℝ, ∀ᶠ j in atTop, smoothInfo (U j t) ≤ K)
    (hf : ∀ t ∈ Ioc 0 T, Normalized (g t) ∧ RootGrad (g t) (B t))
    (hl : ∀ t ∈ Ioc 0 T, Tendsto (fun j => lpNorm (U j t - g t) 1 volume) atTop (𝓝 0)) :
    (∫⁻ t in Ioc 0 T, production γ (g t) (B t)) ≤
      liminf (fun j => ∫⁻ t in Ioc 0 T, ENNReal.ofReal (dissipation γ (U j t))) atTop := by
  have hm (j : ℕ) : AEMeasurable (fun t => ENNReal.ofReal (dissipation γ (U j t)))
      (volume.restrict (Ioc 0 T)) :=
    ((score_continuousOn (hc j).1 (hc j).2 hγ).aemeasurable measurableSet_Ioc).ennreal_ofReal
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' (u := atTop) hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨K, hK⟩ := hb t ht
  exact classical_liminf (U := U) hγ ht ((hn t ht).mono fun j hj =>
    ⟨(hc j).1, fun k _ => ((hc j).2 k).1, hj⟩) hK (hf t ht).1 (hf t ht).2 (hl t ht)

/-- At and above the Coulomb exponent through γ = −2, finite relative
Fisher information alone supplies the necessary integrability. -/
theorem very_soft_liminf {γ : ℝ} (hγ : γ ∈ Icc (-3:ℝ) (-2))
    (hn : ∀ᶠ j in atTop, Normalized (F j) ∧ ContDiff ℝ ∞ (F j) ∧ (∀ v, 0 < F j v) ∧
      Integrable (fun v => ‖(2:ℝ) • gradient (root (F j)) v + root (F j) v • v‖ ^ 2))
    (hb : ∀ᶠ j in atTop, smoothInfo (F j) ≤ C)
    (hf : Normalized f) (hg : RootGrad f G)
    (hl : Tendsto (fun j => lpNorm (F j - f) 1 volume) atTop (𝓝 0)) :
    production γ f G ≤ liminf (fun j => ENNReal.ofReal (dissipation γ (F j))) atTop := by
  refine dissipation_liminf γ ?_ hb hf hg hl
  filter_upwards [hn] with j hj
  obtain ⟨h, hd, hp, hi⟩ := hj
  exact ⟨h, hd, hp, smooth_gradient_mem h hi, score_integrable hγ h hd hp hi⟩

/-- The extended logarithmic score inequality under just the positive-time
Fisher bound and L¹ convergence. The limit can vanish and either side
can be infinite. -/
theorem score_liminf (γ : ℝ)
    (hn : ∀ᶠ j in atTop, Normalized (F j) ∧ ContDiff ℝ ∞ (F j) ∧ (∀ v, 0 < F j v) ∧
      Integrable (fun v => ‖(2:ℝ) • gradient (root (F j)) v + root (F j) v • v‖ ^ 2))
    (hb : ∀ᶠ j in atTop, smoothInfo (F j) ≤ C)
    (hf : Normalized f) (hg : RootGrad f G)
    (hl : Tendsto (fun j => lpNorm (F j - f) 1 volume) atTop (𝓝 0)) :
    scoreProduction γ f (weakScore f G) ≤
      liminf (fun j => scoreProduction γ (F j) (gradient (logD (F j)))) atTop := by
  rw [← production_eq_score γ hf hg]
  refine (production_liminf (A := fun j => gradient (root (F j))) γ ?_ hb hf hg hl).trans_eq ?_
  · filter_upwards [hn] with j hj
    obtain ⟨h, hd, hp, hi⟩ := hj
    exact ⟨h, smooth_rootGrad hd hp (smooth_gradient_mem h hi)⟩
  · apply liminf_congr
    filter_upwards [hn] with j hj
    exact production_eq_smooth_score γ (hj.2.1.differentiable (by simp)) hj.2.2.1

end Fisher.WeakLandau
