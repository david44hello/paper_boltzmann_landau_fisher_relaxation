-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.MaxwellRates
public import Fisher.LandauEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo

variable {F : ℕ → Flow} {u : ℝ → LOne} {G : ℝ → V → V}
  {k : ℕ → ℕ} {T γ s θ κ A L H q t : ℝ} {b : Kernel} {f : Flow} {φ : ℝ → ℝ}

def rootSequence (F : ℕ → Flow) (n : ℕ) (t : ℝ) := gradient (rootD (F n t))

theorem Rate.constant {y : ℝ} (h : ∀ᶠ n in atTop, smoothInfo (F n t) ≤ y) : Rate F t y :=
  ⟨fun _ => y,h,tendsto_const_nhds⟩

theorem Rate.bounded {y : ℝ} (h : Rate F t y) :
    ∀ᶠ n in atTop, smoothInfo (F n t) ≤ y+1 := by
  obtain ⟨c,hb,ht⟩ := h
  filter_upwards [hb,ht.eventually (ge_mem_nhds (lt_add_one y))] with n hn hm using hn.trans hm

theorem extract_rates (h : LocalBounds F (rootSequence F))
    (hr : ∀ t > 0, Rate F t (φ t)) :
    ∃ k u G, FisherLimit F k u G φ := by
  classical
  unfold Rate at hr
  choose! c hc ht using hr
  obtain ⟨l,v,A,hl,hv,hs,ha,hg⟩ :=
    compact_limit h (b := fun n t => c t n) hc ht
  refine ⟨l,v,A,hl,hv,hs,ha,fun t hp => (hg t hp).1,fun t hp => (hg t hp).2.1,?_⟩
  rintro t hp y ⟨d,hd,hh⟩
  exact (hg t hp).2.2 (d ∘ l) y (hl.tendsto_atTop.eventually hd) (hh.comp hl.tendsto_atTop)

theorem info_decay (hd : FisherDecay f T γ κ θ) (hf : FiniteFlow f T)
    (hg : γ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hk : 0 < κ) :
    AntitoneOn (fun r => smoothInfo (f r)) (Ioc 0 T) := by
  intro r hr t ht hrt
  rcases hrt.eq_or_lt with h|h
  · rw [h]
  have d := hd.dissipation hf hg hθ hθ1
  have hm := (d.drop r t hr.1 h ht.2).2
  refine (le_add_of_nonneg_right ?_).trans hm
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  have hx' : x ∈ Ioc 0 T := ⟨hr.1.trans hx.1,hx.2.trans ht.2⟩
  exact mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (d.moment_pos x hx').le _))
    (Real.rpow_nonneg (d.nonneg x hx') _)

theorem extract_from_pairings {Q : ℕ → Collision} {p : ℕ → ℝ} {D : ℕ → ℝ → ℝ}
    {U : ℕ → Density → ℝ → ℝ}
    (hs : ∀ n T, 0 < T → SmoothSolution (Q n) (p n) T H (F n) (D n))
    (he : ∀ T > 0, ∃ K ≥ 0, ∀ n, PairingEstimate (F n) T K (D n) (U n))
    (ht : ∀ a b : ℝ, 0 < a → a ≤ b → TightEnergy (fun n (t : Icc a b) => F n t))
    (hm : ∀ n, AntitoneOn (fun r => smoothInfo (F n r)) (Ioi 0))
    (hr : ∀ t > 0, Rate F t (φ t)) :
    ∃ k u G, FisherLimit F k u G φ := by
  refine extract_rates (local_bounds_of_estimates (A := Q) (p := p) (H := H) (B := D) (U := U) ?_) hr
  intro a b ha hab
  obtain ⟨K,hK,h⟩ := he b (ha.trans_le hab)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr a ha).bounded
  have hs' n := hs (n+N) b (ha.trans_le hab)
  refine ⟨N,K,φ a + 1,hK,hs',fun n => h (n+N),?_,?_⟩
  · intro n t h₁
    have ht' : t ∈ Ioc 0 b := ⟨ha.trans_le h₁.1,h₁.2⟩
    exact ⟨classical_root ((hs' n).classical.smooth _ ht') ((hs' n).classical.positive _ ht')
      ((hs' n).strip.root _ ht'),(hm (n+N) ha ht'.1 h₁.1).trans (hN _ (Nat.le_add_left _ _))⟩
  intro ε hε
  obtain ⟨R,hR,hbd⟩ := ht a b ha hab ε hε
  exact ⟨R,hR,fun n => hbd (n+N)⟩

end Fisher
