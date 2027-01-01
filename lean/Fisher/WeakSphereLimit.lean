-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.WeakSphereCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.WeakSphere

variable {b : Kernel} {m M L : ℝ} {f : Sphere → ℝ} {s : Sphere → V}

/-- On smooth tests both extended integrals recover the certificate. -/
theorem smooth_bound (hb : Bounds b m M) (hc : Certified b L)
    {u : Density} (hu : PositiveSphere u) (he : EvenSphere u) :
    ENNReal.ofReal L * H b (fun x => u x) ≤ K b (fun x => u x) (logGrad u) := by
  obtain ⟨hi, hle⟩ := hc u hu he
  have hk : 0 ≤ᵐ[pairMeasure] pairCost (jumpCost u) b :=
    Eventually.of_forall fun p => mul_nonneg (jumpCost_nonneg hu p) (hb.nonneg p)
  have hh : 0 ≤ᵐ[pairMeasure] pairCost (hellCost u) b :=
    Eventually.of_forall fun p => mul_nonneg (hellCost_nonneg hu p) (hb.nonneg p)
  unfold H K
  change ENNReal.ofReal L *
      (∫⁻ p, ENNReal.ofReal (pairCost (hellCost u) b p) ∂pairMeasure) ≤
      ∫⁻ p, ENNReal.ofReal (pairCost (jumpCost u) b p) ∂pairMeasure
  rw [← ofReal_integral_eq_lintegral_ofReal hi.hellinger hh,
    ← ofReal_integral_eq_lintegral_ofReal hi.curvature hk]
  rcases le_total 0 L with hL | hL
  · rw [← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal hle
  · simp [ENNReal.ofReal_of_nonpos hL]

private lemma hell_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a-c)^2/(a+c) ≤ a+c := by
  rcases (add_nonneg ha hc).eq_or_lt with h | h
  · simp [← h]
  · apply (div_le_iff₀ h).mpr
    nlinarith [mul_nonneg ha hc]

private lemma hell_tendsto {a c : ℕ → ℝ} {x y : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ c n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : Tendsto a atTop (𝓝 x)) (h₂ : Tendsto c atTop (𝓝 y)) :
    Tendsto (fun n => (a n-c n)^2/(a n+c n)) atTop (𝓝 ((x-y)^2/(x+y))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n => 3 * (|a n - x| + |c n - y|)) atTop (𝓝 0) := by
    simpa using (((h₁.sub_const x).abs.add (h₂.sub_const y).abs).const_mul (3 : ℝ))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact hell_lipschitz (ha n) (hc n) hx hy

private lemma dominated {F : ℕ → Pair → ℝ} {G B : Pair → ℝ}
    (hB : Integrable B pairMeasure)
    (hmeas : ∀ n, AEMeasurable (F n) pairMeasure)
    (hle : ∀ n, F n ≤ᵐ[pairMeasure] B)
    (hlim : ∀ᵐ p ∂pairMeasure, Tendsto (fun n => F n p) atTop (𝓝 (G p))) :
    Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (F n p) ∂pairMeasure)
      atTop (𝓝 (∫⁻ p, ENNReal.ofReal (G p) ∂pairMeasure)) := by
  refine tendsto_lintegral_of_dominated_convergence' (fun p => ENNReal.ofReal (B p))
    (fun n => (hmeas n).ennreal_ofReal) ?_
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hB.2).ne ?_
  · exact fun n => (hle n).mono fun p hp => ENNReal.ofReal_le_ofReal hp
  · exact hlim.mono fun p hp => ENNReal.tendsto_ofReal hp

/-- Sufficient integrable bounds on the density, the squared score and
the density times the squared score, respectively. -/
structure Majorants (F : ℕ → Sphere → ℝ) (S : ℕ → Sphere → V)
    (D A W : Sphere → ℝ) : Prop where
  density : Integrable D surf
  square : Integrable A surf
  weighted : Integrable W surf
  bound : ∀ n, ∀ᵐ x ∂surf, 0 ≤ F n x ∧ F n x ≤ D x ∧
    ‖S n x‖^2 ≤ A x ∧ F n x * ‖S n x‖^2 ≤ W x

variable {F : ℕ → Sphere → ℝ} {S : ℕ → Sphere → V} {D A W : Sphere → ℝ}

theorem tendsto_H (hb : Bounds b m M) (hD : Integrable D surf)
    (hm : ∀ n, AEMeasurable (F n) surf)
    (hF : ∀ n, ∀ᵐ x ∂surf, 0 ≤ F n x ∧ F n x ≤ D x)
    (hn : 0 ≤ᵐ[surf] f) (hl : ∀ᵐ x ∂surf, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => H b (F n)) atTop (𝓝 (H b f)) := by
  refine dominated (((hD.comp_snd surf).add (hD.comp_fst surf)).mul_const M)
    (fun n => hellinger_measurable hb (hm n)) ?_ ?_
  · intro n
    filter_upwards [ae_fst (hF n), ae_snd (hF n)] with p h₁ h₂
    exact mul_le_mul ((hell_le h₂.1 h₁.1).trans (add_le_add h₂.2 h₁.2))
      (hb.upper _ (cosine_mem p)) (hb.nonneg p)
      (add_nonneg (h₂.1.trans h₂.2) (h₁.1.trans h₁.2))
  · have hpos : ∀ᵐ x ∂surf, ∀ n, 0 ≤ F n x := ae_all_iff.mpr fun n =>
      (hF n).mono fun _ h => h.1
    filter_upwards [ae_fst hpos, ae_snd hpos, ae_fst hn, ae_snd hn, ae_fst hl, ae_snd hl]
      with p h₁ h₂ hn₁ hn₂ hl₁ hl₂
    exact (hell_tendsto h₂ h₁ hn₂ hn₁ hl₂ hl₁).mul_const _

theorem tendsto_K (hb : Bounds b m M) (h : Majorants F S D A W)
    (hm : ∀ n, AEMeasurable (F n) surf) (hs : ∀ n, AEMeasurable (S n) surf)
    (ht : ∀ n, ∀ᵐ x ∂surf, ⟪S n x, (x : V)⟫ = 0)
    (hl : ∀ᵐ x ∂surf, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂surf, Tendsto (fun n => S n x) atTop (𝓝 (s x))) :
    Tendsto (fun n => K b (F n) (S n)) atTop (𝓝 (K b f s)) := by
  refine dominated (((h.density.mul_prod h.square).add (h.weighted.comp_fst surf)).mul_const M)
    (fun n => curvature_measurable hb (hm n) (hs n)) ?_ ?_
  · intro n
    filter_upwards [ae_fst (h.bound n), ae_snd (h.bound n), ae_fst (ht n)]
      with p h₁ h₂ horth
    have hc := (cost_bounds p.2 p.1 (S n p.2) (S n p.1)
      (sphere_unit _) (sphere_unit _) horth).2
    have hle : cost p.2 p.1 (S n p.2) (S n p.1) * F n p.1 / 2 ≤ D p.1 * A p.2 + W p.1 := by
      refine le_trans ?_ (add_le_add
        (mul_le_mul h₁.2.1 h₂.2.2.1 (sq_nonneg _) (h₁.1.trans h₁.2.1)) h₁.2.2.2)
      linarith only [mul_le_mul_of_nonneg_right hc h₁.1]
    have hnn := div_nonneg (mul_nonneg (cost_nonneg p.2 p.1 (S n p.2) (S n p.1)
      (sphere_unit _) (sphere_unit _) horth) h₁.1) (show (0 : ℝ) ≤ 2 by norm_num)
    exact mul_le_mul hle (hb.upper _ (cosine_mem p)) (hb.nonneg p) (hnn.trans hle)
  · filter_upwards [ae_fst hl, ae_fst hg, ae_snd hg] with p hp h₁ h₂
    have hc : Continuous (fun z : V × V => cost p.2 p.1 z.2 z.1) := by
      unfold cost transport
      fun_prop
    exact ((((hc.tendsto _).comp (h₁.prodMk_nhds h₂)).mul hp).div_const 2).mul_const _

/-- Pass a common curvature certificate through both pair integrals. -/
theorem pass_bound (hb : Bounds b m M) (h : Majorants F S D A W)
    (hm : ∀ n, AEMeasurable (F n) surf) (hs : ∀ n, AEMeasurable (S n) surf)
    (ht : ∀ n, ∀ᵐ x ∂surf, ⟪S n x, (x : V)⟫ = 0) (hn : 0 ≤ᵐ[surf] f)
    (hl : ∀ᵐ x ∂surf, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂surf, Tendsto (fun n => S n x) atTop (𝓝 (s x)))
    (hineq : ∀ n, ENNReal.ofReal L * H b (F n) ≤ K b (F n) (S n)) :
    ENNReal.ofReal L * H b f ≤ K b f s := by
  have hh := tendsto_H hb h.density hm
    (fun n => (h.bound n).mono fun _ hx => ⟨hx.1, hx.2.1⟩) hn hl
  exact le_of_tendsto_of_tendsto'
    (ENNReal.Tendsto.const_mul hh (Or.inr ENNReal.ofReal_ne_top))
    (tendsto_K hb h hm hs ht hl hg) hineq

end Fisher.WeakSphere
