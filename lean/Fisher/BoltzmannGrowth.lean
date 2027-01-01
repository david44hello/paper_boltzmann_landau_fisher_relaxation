-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Povzner
public import Fisher.MomentTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {b : Kernel} {T γ H t q C : ℝ} {f : Flow}

def BoltzmannPropagation (γ q C : ℝ) : Prop :=
  ∀ {b : Kernel} {T H : ℝ} {f : Flow}, (Collision.boltzmann b).allowed γ →
    SmoothBoltzmann b γ T H f → MomentAtZero f T q → MomentGrowth f T γ (B₂ b) H C q

theorem boltzmann_hard_growth (hγ : 0 ≤ γ) (hq : 2 < q) :
    ∃ C > 0, BoltzmannPropagation γ q C := by
  obtain ⟨C,c,hC,hc,hd⟩ := Povzner.hard_classical (show 1 < q/2 by linarith) hγ
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro b T H f ha h h0 t ht
  have hB : 0 < B₂ b := ha.2.2.2
  rw [Propagated,ite_eq_left hγ]
  apply hard_barrier ht.1 hc hC.le hB
    ((h.weight_continuous h0).mono (Icc_subset_Icc_right ht.2))
    (weight_nonneg (h.start (ht.1.le.trans ht.2)) q)
  exact fun r hr => hd ha h.classical h.decay h.interior r ⟨hr.1,hr.2.trans_le ht.2⟩

theorem boltzmann_moderate_growth (hγ : γ ∈ Ico (-2:ℝ) 0) (hq : 2 < q) :
    ∃ C > 0, BoltzmannPropagation γ q C := by
  obtain ⟨C,hC,hd⟩ := Povzner.moderate_classical (show 1 < q/2 by linarith) hγ.1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  refine ⟨C,hC,?_⟩
  intro b T H f ha h h0 t ht
  rw [Propagated,ite_eq_right (not_le.mpr hγ.2),ite_eq_left hγ.1,mul_comm C]
  apply moderate_barrier ht.1 ((h.weight_continuous h0).mono (Icc_subset_Icc_right ht.2))
  exact fun r hr => hd ha h.classical h.decay h.interior r ⟨hr.1,hr.2.trans_le ht.2⟩

theorem boltzmann_soft_growth (hγ : γ ∈ Ioo (-3:ℝ) (-2)) (hq : 4 ≤ q) :
    ∃ C > 0, BoltzmannPropagation γ q C := by
  obtain ⟨C,hC,hd⟩ := Povzner.verySoft_classical_ae (show 2 ≤ q/2 by linarith) hγ.1 hγ.2
  refine ⟨C,hC,?_⟩
  intro b T H f ha h h0
  have hB : 0 < B₂ b := ha.2.2.2
  have dh := hd (D := boltzmannD γ b f) ha h.classical h.decay h.interior h.production
    (ae_of_all _ fun _ => le_rfl)
  have he : 2 * (q/2) = q := by ring
  have h0' : MomentAtZero f T (2*(q/2)) := by rwa [he]
  have h' := h.very_soft_growth h0' hC.le hB hγ.2 (fun _ ht =>
    Povzner.moment_derivative h.classical h.decay (q/2) ht) dh
  rwa [he] at h'

/-- Proposition 6.1(a)–(c) for Boltzmann, with the angular kernel quantified
after the constant. At order two the mass and energy give equality. -/
theorem boltzmann_propagation (hγ : γ ∈ Ioc (-3:ℝ) 1) (hq : AdmissibleOrder γ q) :
    ∃ C ≥ 0, BoltzmannPropagation γ q C := by
  rcases le_or_gt 0 γ with h|h
  · rcases hq.lower.eq_or_lt with he|hu
    · subst q
      refine ⟨0,le_rfl,?_⟩
      intro b T H f _ hf _ t ht
      exact growth_two hf.strip.toFiniteFlow (hf.start (ht.1.le.trans ht.2)) h t ht
    obtain ⟨C,hC,hp⟩ := boltzmann_hard_growth h hu
    exact ⟨C,hC.le,hp⟩
  rcases le_or_gt (-2) γ with he|he
  · obtain ⟨C,hC,hp⟩ := boltzmann_moderate_growth ⟨he,h⟩ (hq.soft h)
    exact ⟨C,hC.le,hp⟩
  obtain ⟨C,hC,hp⟩ := boltzmann_soft_growth ⟨hγ.1,he⟩ (hq.verySoft he)
  exact ⟨C,hC.le,hp⟩

end Fisher
