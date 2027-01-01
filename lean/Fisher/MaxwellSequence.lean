-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.MaxwellEstimate
public import Fisher.InitApprox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {b : Kernel} {L s A H d q C T : ℝ} {f : Flow}

theorem errorScale_limit : Tendsto errorScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem maxwell_order (hs : 0 < s) (hs1 : s < 1) : 2 < 2/s :=
  (lt_div_iff₀ hs).mpr (by linarith)

theorem BoltzmannRange.perturb_maxwell (h : BoltzmannRange b 0 s A L) (hd : 0 < d)
    (hsmall : d < 1/2) (hgap : d < Real.sqrt L) : BoltzmannRange b (-d) s A L := by
  have hL : 0 < L := by linarith [h.margin]
  have he := pow_lt_pow_left₀ hgap hd.le (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hL.le] at he
  exact ⟨⟨by linarith,by linarith,h.allowed.2.2⟩,h.exponent,h.subunit,h.scale,
    h.lower,by nlinarith,h.cert⟩

/-- At the highest order used by a given approximant we only need a
linear in time bound, uniform over the nearby kinetic exponents. -/
theorem near_maxwell_growth (hq : 2 < q) :
    ∃ C > 0, ∀ {b : Kernel} {d T H : ℝ} {f : Flow}, 0 ≤ d → d ≤ 1 →
      (Collision.boltzmann b).allowed (-d) → SmoothBoltzmann b (-d) T H f →
      MomentAtZero f T q → ∀ t ∈ Ioc 0 T,
        weightMoment q (f t) ≤ weightMoment q (f 0) + B₂ b * C * t := by
  obtain ⟨C,c,hC,hc,hd⟩ := Povzner.moderate_uniform hq
  refine ⟨C,hC,?_⟩
  intro b d T H f h₀ h₁ ha hf hm t ht
  have hB : 0 < B₂ b := ha.2.2.2
  apply moderate_barrier ht.1 ((hf.weight_continuous hm).mono (Icc_subset_Icc_right ht.2))
  intro r hr
  have hr' : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
  obtain ⟨y,hy,hb⟩ := hd (by linarith : -2 ≤ -d) (by linarith) ha
    hf.classical hf.decay hf.interior r hr'
  exact ⟨y,hy,hb.trans (sub_le_self _ (mul_nonneg (mul_pos hc hB).le
    (weight_nonneg (hf.interior _ hr') _)))⟩

theorem maxwell_schedule (h : BoltzmannRange b 0 s A L) (g : ℕ → Density) :
    ∃ j : ℕ → ℕ, MaxwellSchedule b s A L g j := by
  have hq := maxwell_order h.exponent h.subunit
  have ht (n : ℕ) : 2 < topOrder s n := hq.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hg (n : ℕ) := near_maxwell_growth (show 2 < topOrder s n + 1 by linarith [ht n])
  choose C hC hbound using hg
  let X := fun n => weightMoment (topOrder s n + 1) (g n)
  obtain ⟨j,hj,hpos,hl,hj'⟩ :=
    diagonal_choice X (fun _ => B₂ b) C (fun n => 1 + topOrder s n)
      h.exponent (show 0 < L by linarith [h.margin]) (fun n => by linarith [ht n])
  have hsmall (n : ℕ) := lt_min_iff.mp (hj' n).1
  have hd (n : ℕ) : 0 < inverseIndex j n :=
    one_div_pos.mpr (by exact_mod_cast hpos n)
  have hr (n : ℕ) := h.perturb_maxwell (hd n)
    (lt_min_iff.mp (hsmall n).1).2 (lt_min_iff.mp (hsmall n).2).2
  refine ⟨j,hj,hd,hl,fun n => lt_min_iff.mp (hsmall n).1,hr,?_,?_⟩
  · intro n q _ hqt
    have hp : 0 < 1 + topOrder s n := by linarith [ht n]
    have hm : inverseIndex j n * (1 + topOrder s n) < 1 :=
      (lt_div_iff₀ hp).mp (lt_min_iff.mp (hsmall n).2).1
    exact (mul_le_mul_of_nonneg_left (by linarith) (hd n).le).trans hm.le
  · intro n q hq' hqn T H f hT hf hs hm t hti
    have hB : 0 < B₂ b := h.allowed.2.2.2
    have hd' : inverseIndex j n ≤ 1 := le_trans (lt_min_iff.mp (hsmall n).1).2.le (by norm_num)
    have hb := hbound n (hd n).le hd' (hr n).allowed hs hm t hti
    rw [hf] at hb
    have hle := hs.strip.toFiniteFlow.weight_mono hti (by linarith : 1 ≤ q+1)
      (add_le_add_left hqn 1)
    have hM : weightMoment (q+1) (f t) ≤ X n + B₂ b * C n * n :=
      hle.trans (hb.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hti.2.trans hT) (mul_pos hB (hC n)).le)))
    have hM' := weight_nonneg (hs.strip.normalized _ hti) (q+1)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (show 1+q ≤ 1+(1+topOrder s n) by linarith) (hd n).le)
      hM hM' (mul_nonneg (hd n).le (by linarith [ht n]))).trans (hj' n).2

end Fisher
