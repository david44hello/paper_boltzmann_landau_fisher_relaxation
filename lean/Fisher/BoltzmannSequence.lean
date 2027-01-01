-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Representative Holder
variable {b : Kernel} {γ s H T A B L : ℝ} {f : Flow} {g : Density}
    {F : ℕ → Flow} {p η : ℕ → ℝ}

theorem perturb_zero (b : Kernel) : perturb b 0 = b := by
  ext x
  simp [perturb]

theorem extra_angular : AngularKernel (sinePower (3/4)) :=
  sine_kernel (by norm_num) (by norm_num)

def maxAngular (b : Kernel) := B₂ b + B₂ (sinePower (3/4))

theorem boltzmann_sequence (hc : BoltzmannTheory) (hg : SphereAnalysis)
    (r : BoltzmannRange b γ s A L) (h : PowerComparison b s A B)
    (hγ : γ ≤ 0) (hn : Normalized g)
    (hi : Integrable (fun v => g v * Real.log (g v / gauss v))) (hh : entropy g ≤ H) :
    ∃ F p η, BoltzmannSequence b γ s A L (H+1) g F p η := by
  obtain ⟨U,ha,hu⟩ := uniform_initial hn hi hh
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rcases hγ.eq_or_lt with h₀|hneg
  · subst γ
    obtain ⟨j,hj⟩ := maxwell_schedule r U
    have hjn (n : ℕ) : -inverseIndex j n < 0 := neg_neg_of_pos (hj.positive n)
    have hjp (n : ℕ) : -2 < -inverseIndex j n + 2*s := by
      linarith [(hj.small n).2,r.exponent]
    choose F hf hF using fun n => global_boltzmann hc hg (hj.range n) h (hjn n)
      (hjp n) (ha.prepared n) (hu n)
    have he : (fun n => F n 0) = U := funext hf
    refine ⟨F,fun n => -inverseIndex j n,fun _ => 0,he.symm ▸ ha,
      fun n => ⟨(hj.range n).allowed.1,hjn n⟩,hj.limit,fun _ => hz,tendsto_const_nhds,
      fun n => by rw [perturb_zero]; exact hF n,
      Or.inr ⟨rfl,fun _ => rfl,j,?_,fun _ => rfl⟩⟩
    rwa [he]
  rcases lt_or_ge (-2) (γ + 2*s) with hplus|hsoft
  · choose F hf hF using fun n => global_boltzmann hc hg r h hneg hplus (ha.prepared n) (hu n)
    refine ⟨F,fun _ => γ,fun _ => 0,?_,fun _ => ⟨r.allowed.1,hneg⟩,tendsto_const_nhds,
      fun _ => hz,tendsto_const_nhds,fun n => by rw [perturb_zero]; exact hF n,
      Or.inl ⟨hneg,fun _ => rfl⟩⟩
    simp_rw [hf]
    exact ha
  have hd (n : ℕ) : 0 < errorScale n := by unfold errorScale; positivity
  have hr n := perturb_range r hg h hsoft (hd n)
  choose F hf hF using fun n => global_boltzmann hc hg (hr n).1 (hr n).2.1 hneg
    (hr n).2.2 (ha.prepared n) (hu n)
  refine ⟨F,fun _ => γ,errorScale,?_,fun _ => ⟨r.allowed.1,hneg⟩,tendsto_const_nhds,
    fun n => ⟨(hd n).le,?_⟩,errorScale_limit,hF,Or.inl ⟨hneg,fun _ => rfl⟩⟩
  · simp_rw [hf]
    exact ha
  · unfold errorScale
    exact (div_le_one (by positivity)).mpr (by simp)

namespace BoltzmannSequence

variable (h : BoltzmannSequence b γ s A L H g F p η)
    (r : BoltzmannRange b γ s A L)

include h r

theorem angular (n : ℕ) : AngularKernel (perturb b (η n)) :=
  angular_perturb r.allowed.2.2.1 extra_angular (h.small n).1

theorem scale (n : ℕ) : B₂ (perturb b (η n)) ≤ maxAngular b := by
  rw [B₂_perturb r.allowed.2.2.1 extra_angular, maxAngular]
  exact add_le_add le_rfl (mul_le_of_le_one_left (B₂_nonneg extra_angular) (h.small n).2)

theorem decay (hg : SphereAnalysis) (n : ℕ) (hT : 0 < T) (θ : ℝ) (hθ : θ ∈ Ioc 0 s) :
    FisherDecay (F n) T (p n) (boltzmannKappa H A s (p n) L) θ := by
  have hs := (h.classical n).solution T hT
  rcases h.cases with ⟨_,he⟩ | ⟨_,hd,j,hj,he⟩
  · rw [he] at hs ⊢
    exact perturb_three_quarters r hg (h.small n).1
      ⟨hs.classical,hs.decay,hs.strip.normalized,hs.entropy.upper⟩ hθ.1 hθ.2
  · rw [hd,perturb_zero,he] at hs
    rw [he]
    exact (hj.range n).decay hg boltzmann_lifting hs θ hθ

theorem coefficient (n : ℕ) : 0 < boltzmannKappa H A s (p n) L := by
  rcases h.cases with ⟨_,he⟩ | ⟨_,_,j,hj,he⟩
  · rw [he]
    exact r.coefficient H
  · rw [he]
    exact (hj.range n).coefficient H

theorem antitone (hg : SphereAnalysis) (n : ℕ) :
    AntitoneOn (fun t => smoothInfo (F n t)) (Ioi 0) := by
  intro a ha t ht hat
  have hs := (h.classical n).solution t ht
  exact info_decay (h.decay r hg n ht _ ⟨r.exponent,le_rfl⟩) hs.strip.toFiniteFlow
    ((h.kinetic n).2.le.trans zero_le_one) r.exponent r.subunit.le (h.coefficient r n)
    ⟨ha,hat⟩ ⟨ht,le_rfl⟩ hat

end BoltzmannSequence

end Fisher
