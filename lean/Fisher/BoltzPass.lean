-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzPassEstimate
public import Fisher.PairLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Fisher.BoltzPass
open BoltzTest Sobolev

variable {γ C t T : ℝ} {b : Kernel} {ψ f : Density} {U : ℕ → Flow} {γₙ : ℕ → ℝ}

/-- Spatial decay through order two ensures that the classical Fisher
integral at a positive time controls the L³ norm, also at the final time. -/
theorem classical_l3 {Q : Collision} {u : Flow} (ht : t ∈ Ioc 0 T)
    (h : Classical Q γ T u) (hd : ∀ k ≤ 2, DecayOnStrips T u k)
    (hn : Normalized (u t)) :
    MemLp (u t) 3 volume ∧ lpNorm (u t) 3 volume ≤
      (1/4 : ℝ) * sobolevConstant ^ 2 * (3 + smoothInfo (u t)) := by
  have hs := h.smooth t ht
  have hp := h.positive t ht
  refine RoughInfo.l3_estimate hn (classical_root hs hp (weighted_root hs hp ?_).1)
  intro n
  obtain ⟨L, hL⟩ := (hd 1 (by decide)).slice ht n
  obtain ⟨M, hM⟩ := (hd 2 le_rfl).slice ht n
  refine ⟨L + M, fun v => ?_⟩
  rw [mul_add]
  apply add_le_add
  · simpa only [gradient, LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one] using hL v
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hM v

private theorem limit_of_averages {bₙ : ℕ → Kernel} {τ : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ᶠ n in atTop, Measurable (A (bₙ n) ψ) ∧
      ∀ᵐ z, |A (bₙ n) ψ z| ≤ D * ‖z.1 - z.2‖ ^ 2)
    (hAlim : ∀ᵐ z, Tendsto (fun n => A (bₙ n) ψ z) atTop (𝓝 (A b ψ z)))
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3 : ℝ) 0) (hlim : Tendsto γₙ atTop (𝓝 γ))
    (ht : ∀ n, τ n ∈ Ioc 0 T)
    (hn : ∀ᶠ n in atTop, Classical (.boltzmann (bₙ n)) (γₙ n) T (U n) ∧
      (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧ Normalized (U n (τ n)))
    (hI : ∀ᶠ n in atTop, smoothInfo (U n (τ n)) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (U n (τ n) - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand γ b ψ f) ∧
      (∀ᶠ n in atTop, Integrable (integrand (γₙ n) (bₙ n) ψ (U n (τ n)))) ∧
      Tendsto (fun n => R (γₙ n) (bₙ n) (U n) ψ (τ n)) atTop (𝓝 (collision γ b ψ f)) := by
  refine PairLimit.power_pairing_limit (Aₙ := fun n => A (bₙ n) ψ) (A := A b ψ)
    (F := fun n => U n (τ n)) (B := (1/4 : ℝ) * sobolevConstant ^ 2 * (3 + C))
    hD hγ hlim hA hAlim hf ?_ hl
  filter_upwards [hn, hI] with n h hc
  obtain ⟨hm, hb⟩ := classical_l3 (ht n) h.1 h.2.1 h.2.2
  exact ⟨h.2.2, hm, hb.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by positivity))⟩

/-- A vanishing inverse-power perturbation of the angular kernel is
allowed simultaneously with a convergent sequence of kinetic exponents.
The limiting density need only be normalized. -/
theorem perturbed_limit {s' : ℝ} {η : ℕ → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hb : AngularKernel b)
    (hs' : s' < 1) (hη : Tendsto η atTop (𝓝 0))
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3 : ℝ) 0) (hlim : Tendsto γₙ atTop (𝓝 γ))
    (ht : t ∈ Ioc 0 T)
    (hn : ∀ᶠ n in atTop, Classical (.boltzmann (fun c => b c + η n * sinePower s' c))
      (γₙ n) T (U n) ∧ (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧ Normalized (U n t))
    (hI : ∀ᶠ n in atTop, smoothInfo (U n t) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (U n t - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand γ b ψ f) ∧
      (∀ᶠ n in atTop, Integrable
        (integrand (γₙ n) (fun c => b c + η n * sinePower s' c) ψ (U n t))) ∧
      Tendsto (fun n => R (γₙ n) (fun c => b c + η n * sinePower s' c) (U n) ψ t)
        atTop (𝓝 (collision γ b ψ f)) := by
  obtain ⟨hD, hA, ha⟩ := power_pairing_data hb hs' hs hc hη
  exact limit_of_averages (bₙ := fun n c => b c + η n * sinePower s' c) (τ := fun _ => t)
    hD hA ha hγ hlim (fun _ => ht) hn hI hf hl

/-- Passage with a fixed angular kernel and varying kinetic exponent,
including convergence to the Maxwell exponent zero. -/
theorem varying_exponent_limit (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hb : AngularKernel b)
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3 : ℝ) 0) (hlim : Tendsto γₙ atTop (𝓝 γ))
    (ht : t ∈ Ioc 0 T)
    (hn : ∀ᶠ n in atTop, Classical (.boltzmann b) (γₙ n) T (U n) ∧
      (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧ Normalized (U n t))
    (hI : ∀ᶠ n in atTop, smoothInfo (U n t) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (U n t - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand γ b ψ f) ∧
      (∀ᶠ n in atTop, Integrable (integrand (γₙ n) b ψ (U n t))) ∧
      Tendsto (fun n => R (γₙ n) b (U n) ψ t) atTop (𝓝 (collision γ b ψ f)) := by
  have hD := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (hessianSup_nonneg ψ)) (B_nonneg hb)
  exact limit_of_averages (bₙ := fun _ => b) (τ := fun _ => t) hD
    (.of_forall fun _ => ⟨measurable_A hb hs.continuous, .of_forall (A_bound hb hs hc)⟩)
    (.of_forall fun _ => tendsto_const_nhds) hγ hlim (fun _ => ht) hn hI hf hl

/-- Fixed positive time convergence of the Boltzmann pairing for a
constant collision law under a uniform Fisher bound. -/
theorem classical_limit (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hb : AngularKernel b) (hγ : γ ∈ Icc (-3 : ℝ) 0) (ht : t ∈ Ioc 0 T)
    (hn : ∀ᶠ n in atTop, Classical (.boltzmann b) γ T (U n) ∧
      (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧ Normalized (U n t))
    (hI : ∀ᶠ n in atTop, smoothInfo (U n t) ≤ C)
    (hf : Normalized f)
    (hl : Tendsto (fun n => lpNorm (U n t - f) 1 volume) atTop (𝓝 0)) :
    Integrable (integrand γ b ψ f) ∧
      (∀ᶠ n in atTop, Integrable (integrand γ b ψ (U n t))) ∧
      Tendsto (fun n => R γ b (U n) ψ t) atTop (𝓝 (collision γ b ψ f)) :=
  varying_exponent_limit (γₙ := fun _ => γ) hs hc hb (.of_forall fun _ => hγ)
    tendsto_const_nhds ht hn hI hf hl

private theorem uniform_of_moving_times {S : Set ℝ} (hS : IsCompact S)
    {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ (j : ℕ → ℕ) (τ : ℕ → ℝ) (r : ℝ), Tendsto j atTop atTop →
      (∀ n, τ n ∈ S) → r ∈ S → Tendsto τ atTop (𝓝 r) →
      Tendsto (fun n => G (j n) (τ n)) atTop (𝓝 (g r))) :
    TendstoUniformlyOn G g atTop S := by
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_
    (fun r hr => h id (fun _ => r) r tendsto_id (fun _ => hr) hr tendsto_const_nhds)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  by_contra! he
  choose i hi j hj τ hτ hd using he
  obtain ⟨r, hr, k, hk, hl⟩ := hS.tendsto_subseq hτ
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have h₁ := h (i ∘ k) (τ ∘ k) r (ti.comp hk.tendsto_atTop) (fun n => hτ (k n)) hr hl
  have h₂ := h (j ∘ k) (τ ∘ k) r (tj.comp hk.tendsto_atTop) (fun n => hτ (k n)) hr hl
  have hdist := h₁.dist h₂
  rw [dist_self] at hdist
  obtain ⟨n, hn⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact hn.not_ge (hd (k n))

open RoughInfo

private theorem moving_mass_limit {S : Set ℝ} {u : ℝ → LOne}
    (hu : ContinuousOn u S)
    (hl : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ S, lpNorm (U n r - (u r : Density)) 1 volume < ε)
    {j : ℕ → ℕ} {τ : ℕ → ℝ} (hj : Tendsto j atTop atTop)
    (hτ : ∀ n, τ n ∈ S) (ht : t ∈ S) (hlim : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun n => lpNorm (U (j n) (τ n) - (u t : Density)) 1 volume) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => u (τ n)) atTop (𝓝 (u t)) :=
    (hu t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, .of_forall hτ⟩)
  have he (r : ℝ) : asL1 (u r) (L1.integrable_coeFn (u r)) = u r := Lp.toLp_coeFn _ _
  refine tendsto_order.mpr ⟨fun _ ha => .of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  filter_upwards [hj.eventually (hl (ε/2) (half_pos hε)),
    Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)] with n hn hd
  have hi := L1.integrable_coeFn (u (τ n))
  have hi' := L1.integrable_coeFn (u t)
  have hb := lpNorm_add_le' (f := U (j n) (τ n) - (u (τ n) : Density))
    (memLp_one_iff_integrable.mpr (hi.sub hi')) le_rfl
  rw [sub_add_sub_cancel, ← asL1_dist hi hi', he, he] at hb
  exact hb.trans_lt ((add_lt_add (hn _ (hτ n)) hd).trans_eq (add_halves ε))

/-- On a compact positive-time interval, uniform L¹ convergence to a
continuous normalized path and a uniform Fisher bound give uniform
convergence of the collision pairings. Both parameters may vary. -/
theorem uniform_limit {a s' : ℝ} {η : ℕ → ℝ} {u : ℝ → LOne}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hb : AngularKernel b)
    (hs' : s' < 1) (hη : Tendsto η atTop (𝓝 0))
    (hγ : ∀ᶠ n in atTop, γₙ n ∈ Icc (-3 : ℝ) 0) (hlim : Tendsto γₙ atTop (𝓝 γ))
    (ha : 0 < a)
    (hn : ∀ᶠ n in atTop, Classical (.boltzmann (fun c => b c + η n * sinePower s' c))
      (γₙ n) T (U n) ∧ (∀ k ≤ 2, DecayOnStrips T (U n) k) ∧
      ∀ r ∈ Icc a T, Normalized (U n r) ∧ smoothInfo (U n r) ≤ C)
    (hu : ContinuousOn u (Icc a T)) (hf : ∀ r ∈ Icc a T, Normalized (u r : Density))
    (hl : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc a T,
      lpNorm (U n r - (u r : Density)) 1 volume < ε) :
    TendstoUniformlyOn (fun n => R (γₙ n) (fun c => b c + η n * sinePower s' c) (U n) ψ)
      (fun r => collision γ b ψ (u r)) atTop (Icc a T) := by
  apply uniform_of_moving_times isCompact_Icc
  intro j τ r hj hτ hr htr
  obtain ⟨hD, hA, hA'⟩ := power_pairing_data hb hs' hs hc (hη.comp hj)
  refine (limit_of_averages (U := U ∘ j) (γₙ := γₙ ∘ j) (τ := τ) (C := C)
    (bₙ := fun n c => b c + η (j n) * sinePower s' c)
    hD hA hA' (hj.eventually hγ) (hlim.comp hj)
    (fun n => ⟨ha.trans_le (hτ n).1, (hτ n).2⟩) ?_ ?_ (hf r hr)
    (moving_mass_limit hu hl hj hτ hr htr)).2.2
  · filter_upwards [hj.eventually hn] with n h
    exact ⟨h.1, h.2.1, (h.2.2 _ (hτ n)).1⟩
  · filter_upwards [hj.eventually hn] with n h using (h.2.2 _ (hτ n)).2

end Fisher.BoltzPass
