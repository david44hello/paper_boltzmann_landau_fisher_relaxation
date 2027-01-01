-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitialControl
public import Fisher.BoltzmannTheorem
public import Fisher.Representative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open RoughInfo Sobolev Representative
variable {γ s H T q A L : ℝ} {f : Flow} {b : Kernel}

variable (r : BoltzmannRange b γ s A L)
  (hf : ∀ t ∈ Ioo 0 T, SmoothBoltzmann b γ t H f)

include r hf in
theorem continuation_moments (hT : 0 < T) (hc : InitialControl f) (hq : 1 ≤ q) :
    ∃ C, ∀ t ∈ Ico (T/2) T, FiniteMoment q (f t) ∧ weightMoment q (f t) ≤ C := by
  let m := max 4 q
  have hm : 4 ≤ m := le_max_left _ _
  obtain ⟨C,hC,hp⟩ := boltzmann_propagation ⟨r.allowed.1,r.allowed.2.1⟩
    (show AdmissibleOrder γ m from ⟨by linarith,fun _ => by linarith,fun _ => hm⟩)
  refine ⟨Propagated γ (B₂ b) H C (weightMoment m (f 0)) T,?_⟩
  intro t ht
  have ht' : 0 < t := (half_pos hT).trans_le ht.1
  have hs := hf t ⟨ht',ht.2⟩
  have h := hs.strip.toFiniteFlow
  have hti : t ∈ Ioc 0 t := ⟨ht',le_rfl⟩
  refine ⟨h.weight hti hq,(h.weight_mono hti hq (le_max_right 4 q)).trans ?_⟩
  have hB : 0 < B₂ b := r.allowed.2.2.2
  refine (hp r.allowed hs (hc.moment (by linarith)) t hti).trans ?_
  have hu := ht.2.le
  unfold Propagated
  split_ifs <;> gcongr

include r hf in
theorem continuation_cubic (hT : 0 < T) (hg : SphereAnalysis) :
    ∃ C, ∀ t ∈ Ico (T/2) T, MemLp (f t) 3 volume ∧ (∫ v, f t v ^ 3) ≤ C := by
  let B := (1/4:ℝ) * sobolevConstant ^ 2 * (3 + smoothInfo (f (T/2)))
  refine ⟨B^3,?_⟩
  intro t ht
  have ht' := (half_pos hT).trans_le ht.1
  have hti : t ∈ Ioc 0 t := ⟨ht',le_rfl⟩
  have h := hf t ⟨ht',ht.2⟩
  have hd := r.decay hg boltzmann_lifting h s ⟨r.exponent,le_rfl⟩
  have hle := info_decay hd h.strip.toFiniteFlow r.allowed.2.1 r.exponent r.subunit.le
    (r.coefficient H) (show T/2 ∈ Ioc 0 t from ⟨half_pos hT,ht.1⟩) hti ht.1
  have hn := h.strip.normalized _ hti
  have hr := classical_root (h.classical.smooth _ hti) (h.classical.positive _ hti)
    (h.strip.root _ hti)
  obtain ⟨hi,hb⟩ := l3_estimate hn hr
  have hj : lpNorm (f t) 3 volume ≤ B :=
    hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by positivity))
  have he : lpNorm (f t) 3 volume ^ 3 = ∫ v, ‖f t v‖ ^ 3 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hi.aestronglyMeasurable]
    norm_num
    simpa using Real.rpow_inv_natCast_pow (x := ∫ v, ‖f t v‖ ^ 3)
      (integral_nonneg fun _ => by positivity) (n := 3) (by norm_num)
  simp_rw [Real.norm_of_nonneg (h.classical.positive _ hti _).le] at he
  exact ⟨hi,he.symm.trans_le (pow_le_pow_left₀ lpNorm_nonneg hj 3)⟩

include r hf in
theorem continuation_bounds (hT : 0 < T) (hc : InitialControl f)
    (hg : SphereAnalysis) (hl : -2 < γ + 2*s) : ContinuationBounds f γ s T := by
  have hn (t : ℝ) (ht : t ∈ Ico (T/2) T) : Normalized (f t) :=
    (hf t ⟨(half_pos hT).trans_le ht.1,ht.2⟩).normalized t
      ⟨(half_pos hT).le.trans ht.1,le_rfl⟩
  refine ⟨hn,fun _ hq => continuation_moments r hf hT hc hq,?_⟩
  obtain ⟨p,hp,hp',ha⟩ := continuation_exponent hl
  obtain ⟨D,hD⟩ := continuation_cubic r hf hT hg
  refine ⟨p,hp,hp',?_⟩
  intro k hk
  let a := (3-p)/2
  have ha' : a ∈ Ioo (0:ℝ) 1 := ha
  have hka : 1 ≤ k / a := (le_div_iff₀ ha'.1).mpr (by linarith [ha'.2])
  obtain ⟨C,hC⟩ := continuation_moments r hf hT hc hka
  refine ⟨C ^ a * D ^ (1-a),?_⟩
  intro t ht
  have ht' := (half_pos hT).trans_le ht.1
  have hs := hf t ⟨ht',ht.2⟩
  have hv (v : V) := hs.classical.positive t ⟨ht',le_rfl⟩ v
  obtain ⟨hi,hj⟩ := weighted_interpolation ⟨(max_lt_iff.mp hp).1,hp'⟩
    (hn t ht).nonneg (hD t ht).1 k (hC t ht).1
  have hM := weight_nonneg (hn t ht) (k/a)
  have hN : 0 ≤ ∫ v, f t v ^ 3 := integral_nonneg fun v => pow_nonneg (hv v).le _
  exact ⟨hi,hj.trans (mul_le_mul (Real.rpow_le_rpow hM (hC t ht).2 ha'.1.le)
    (Real.rpow_le_rpow hN (hD t ht).2 (sub_nonneg.mpr ha'.2.le))
    (Real.rpow_nonneg hN _) (Real.rpow_nonneg (hM.trans (hC t ht).2) _))⟩

end Fisher
