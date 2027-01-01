-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.BoltzmannSequence
public import Fisher.LandauRough

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Representative Holder
variable {b : Kernel} {γ s H T q A L C : ℝ} {g : Density}
    {F : ℕ → Flow} {p η : ℕ → ℝ}

theorem BoltzmannRange.max_pos (r : BoltzmannRange b γ s A L) : 0 < maxAngular b :=
  add_pos_of_pos_of_nonneg r.allowed.2.2.2 (Representative.B₂_nonneg extra_angular)

namespace BoltzmannSequence

theorem fixed (h : BoltzmannSequence b γ s A L H g F p η) (hγ : γ < 0) (n : ℕ) :
    p n = γ := (h.cases.resolve_right fun h => hγ.ne h.1).2 n

theorem soft_growth (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L) (hγ : γ < 0)
    (hC : 0 ≤ C) (hq : 1 ≤ q) (hc : BoltzmannPropagation γ q C)
    (hT : 0 < T) (n : ℕ) : MomentGrowth (F n) T γ (maxAngular b) H C q := by
  have hsol := (h.classical n).solution T hT
  rw [h.fixed hγ] at hsol
  have hall := allowed_perturb r.allowed extra_angular (h.small n).1
  have hm := (h.classical n).control.moment (T := T) (zero_le_one.trans hq)
  intro t ht
  refine (hc hall hsol hm t ht).trans ?_
  have hle := h.scale r n
  have ht' := ht.1
  unfold Propagated
  split_ifs <;> gcongr

theorem soft_creation (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hγ : γ < 0)
    (H : ℝ) :
    ∃ K > 0, ∀ {g F p η}, BoltzmannSequence b γ s A L H g F p η →
      FiniteMoment (initialOrder γ s) g → ∀ t > 0, Rate F t (creationBound γ s K g t) := by
  have ho := order_of_initial r.exponent r.subunit.le (le_refl (initialOrder γ s))
  obtain ⟨C,hC,hc⟩ := boltzmann_propagation ⟨r.allowed.1,r.allowed.2.1⟩ ho
  have hk := r.coefficient H
  refine ⟨_,creationConstant_pos r.exponent hk r.max_pos hC γ H,?_⟩
  intro g F p η h hi t ht
  refine converge_moment_rate h.initial hi (.of_forall fun n => ?_)
  have hs := (h.classical n).solution t ht
  have hd := h.decay r hg n ht _ ⟨r.exponent,le_rfl⟩
  rw [h.fixed hγ] at hd
  exact creation_from_growth (h.soft_growth r hγ hC (by linarith [ho.lower]) hc ht n)
    hs.strip.toFiniteFlow (hs.start ht.le) hd r.max_pos hC (hs.ceiling ht.le)
    r.allowed.2.1 r.exponent r.subunit.le hk ⟨ht,le_rfl⟩

theorem soft_polynomial (r : BoltzmannRange b γ s A L) (hg : SphereAnalysis) (hγ : γ < 0)
    (hq : initialOrder γ s ≤ q) (H : ℝ) :
    ∃ K > 0, ∀ {g F p η}, BoltzmannSequence b γ s A L H g F p η →
      FiniteMoment q g → ∀ t ≥ 1, Rate F t (K * (1 + weightMoment q g) * decayRate γ q t) := by
  have ho := order_of_initial r.exponent r.subunit.le hq
  obtain ⟨C,hC,hc⟩ := boltzmann_propagation ⟨r.allowed.1,r.allowed.2.1⟩ ho
  have hk := r.coefficient H
  refine ⟨_,polynomialConstant_pos (by linarith [ho.lower] : 0 < q) hk r.max_pos hC
    r.allowed.2.1 H,?_⟩
  intro g F p η h hi t ht
  have ht' := zero_lt_one.trans_le ht
  refine converge_moment_rate h.initial hi (.of_forall fun n => ?_)
  have hs := (h.classical n).solution t ht'
  have hd := h.decay r hg n ht'
  rw [h.fixed hγ] at hd
  exact polynomial_from_growth (h.soft_growth r hγ hC (by linarith [ho.lower]) hc ht' n)
    hs.strip.toFiniteFlow (hs.start ht'.le) hd r.max_pos hC (hs.ceiling ht'.le)
    r.allowed.2.1 r.exponent r.subunit.le hk hq ht le_rfl

theorem soft_tight (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L) (hγ : γ < 0) (hi : FiniteMoment (initialOrder γ s) g) :
    ∀ a b : ℝ, 0 < a → a ≤ b → TightEnergy (fun n (t : Icc a b) => F n t) := by
  have ho := order_of_initial r.exponent r.subunit.le (le_refl (initialOrder γ s))
  obtain ⟨C,hC,hc⟩ := boltzmann_propagation ⟨r.allowed.1,r.allowed.2.1⟩ ho
  intro a T ha haT
  have ht := ha.trans_le haT
  exact uniform_tight h.initial hi (ho.soft hγ) r.max_pos hC
    (fun n => ((h.classical n).solution T ht).strip.toFiniteFlow)
    (h.soft_growth r hγ hC (by linarith [ho.lower]) hc ht) ha

end BoltzmannSequence

end Fisher
