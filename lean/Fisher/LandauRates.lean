-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauGrowth
public import Fisher.FasterAll
public import Fisher.LiftedResults

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder
variable {T H γ q t κ s C B : ℝ} {f : Flow}

def creationConstant (s κ γ B H C : ℝ) :=
  (s*κ)^(-1/s) * growthConstant γ B H C

def polynomialConstant (q κ γ B H C : ℝ) :=
  let θ := (2-γ)/q
  (θ*κ)^(-1/θ) * growthConstant γ B H C * (2:ℝ)^(1/θ)

theorem creationConstant_pos (hs : 0 < s) (hk : 0 < κ) (hB : 0 < B) (hC : 0 ≤ C) (γ H : ℝ) :
    0 < creationConstant s κ γ B H C :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos hs hk) _) (growthConstant_pos _ _ hB hC)

theorem polynomialConstant_pos (hq : 0 < q) (hk : 0 < κ) (hB : 0 < B) (hC : 0 ≤ C)
    (hg : γ ≤ 1) (H : ℝ) : 0 < polynomialConstant q κ γ B H C :=
  mul_pos (creationConstant_pos (div_pos (by linarith : 0 < 2-γ) hq) hk hB hC _ H)
    (by positivity)

theorem landau_coefficient (hγ : γ ∈ Icc (-3:ℝ) 1) (H : ℝ) : 0 < landauKappa H γ :=
  landauKappa_pos H (by nlinarith [hγ.1,hγ.2])

theorem landau_decay (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (h : SmoothLandau γ T H f) :
    ∀ θ ∈ Ioc (0:ℝ) 1, FisherDecay f T γ (landauKappa H γ) θ :=
  fun _ hθ a c ha hac hcT => universal_landau hγ.1 hγ.2 (h.ceiling ((ha.trans hac).le.trans hcT))
    h.classical h.decay h.strip hl (fun _ hf _ => hg.calculus hf) hθ.1 hθ.2 a c ha hac hcT

theorem landau_creation_raw (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (h : SmoothLandau γ T H f) (ht : t ∈ Ioc 0 T) :
    smoothInfo (f t) ≤ (landauKappa H γ)⁻¹ *
      (∫ r in Ioc 0 t, (moment (2-γ) (f r))⁻¹)⁻¹ := by
  simpa [Real.rpow_neg_one] using fisher_creation_raw (landau_decay hg hl hγ h 1 ⟨zero_lt_one,le_rfl⟩)
    h.strip.toFiniteFlow hγ.2 zero_lt_one le_rfl (landau_coefficient hγ H) ht.1 ht.2

/-- The constant in the Landau creation bound is uniform in all smooth
solutions, initial Fisher information, initial supremum norm and time. -/
theorem landau_creation (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothLandau γ T H f →
      MomentAtZero f T (initialOrder γ 1) → ∀ t ∈ Ioc 0 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment (initialOrder γ 1) (f 0)) * creationRate γ 1 t := by
  obtain ⟨C,hC,hp⟩ := landau_propagation hγ
    (order_of_initial zero_lt_one le_rfl (le_refl (initialOrder γ 1)))
  have hk := landau_coefficient hγ H
  refine ⟨_,creationConstant_pos zero_lt_one hk (by norm_num : (0:ℝ)<16) hC γ H,?_⟩
  intro T f h hm t ht
  have hT := ht.1.le.trans ht.2
  exact creation_from_growth (hp h hm) h.strip.toFiniteFlow (h.start hT)
    (landau_decay hg hl hγ h _ ⟨zero_lt_one,le_rfl⟩) (by norm_num) hC (h.ceiling hT)
    hγ.2 zero_lt_one le_rfl hk ht

theorem landau_polynomial (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (hq : initialOrder γ 1 ≤ q) (H : ℝ) :
    ∃ K > 0, ∀ {T : ℝ} {f : Flow}, SmoothLandau γ T H f →
      MomentAtZero f T q → ∀ t ∈ Icc 1 T,
      smoothInfo (f t) ≤ K * (1 + weightMoment q (f 0)) * decayRate γ q t := by
  have ho := order_of_initial zero_lt_one le_rfl hq
  obtain ⟨C,hC,hp⟩ := landau_propagation hγ ho
  have hk := landau_coefficient hγ H
  refine ⟨_,polynomialConstant_pos (by linarith [ho.lower] : 0 < q) hk
    (by norm_num : (0:ℝ)<16) hC hγ.2 H,?_⟩
  intro T f h hm t ht
  have hT := zero_le_one.trans (ht.1.trans ht.2)
  exact polynomial_from_growth (hp h hm) h.strip.toFiniteFlow (h.start hT)
    (landau_decay hg hl hγ h) (by norm_num) hC (h.ceiling hT) hγ.2
    zero_lt_one le_rfl hk hq ht.1 ht.2

theorem landau_all_orders (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (h : ∀ T > 0, SmoothLandau γ T H f)
    (hm : ∀ T > 0, ∀ q > initialOrder γ 1, MomentAtZero f T q) :
    ∀ N : ℝ, 0 ≤ N → Tendsto (fun t => t^N * smoothInfo (f t)) atTop (𝓝 0) := by
  refine faster_all (q₀ := initialOrder γ 1) (by linarith [hγ.2] : γ < 2)
    (fun t => smoothInfo (f t)) (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro r hr
  obtain ⟨K,_,hK⟩ := landau_polynomial hg hl hγ hr.le H
  refine ⟨K * (1 + weightMoment r (f 0)),?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le ht
  exact hK (h t ht') (hm t ht' r hr) _ ⟨ht,le_rfl⟩

theorem landau_stretched (hg : SphereFacts) (hl : LandauLifting)
    (hγ : γ ∈ Icc (-3:ℝ) 1) (H : ℝ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > 0, ∃ c > 0, ∀ (f : Flow) (E₀ : ℝ), 1 ≤ E₀ → Decay.ExpEnvelope f β a E₀ →
      (∀ T > 0, SmoothLandau γ T H f) →
      ∀ t ≥ 1, smoothInfo (f t) ≤ C * E₀ * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  obtain ⟨K,hK,c,hc,h⟩ := fisher_stretched zero_lt_one le_rfl hγ.2 hβ ha (landau_coefficient hγ H)
  exact ⟨K,hK,c,hc,fun g E hE he hf => h g E (zero_lt_one.trans_le hE) he
    (fun T hT => (hf T hT).strip.toFiniteFlow) (fun T hT => landau_decay hg hl hγ (hf T hT))⟩

end Fisher
