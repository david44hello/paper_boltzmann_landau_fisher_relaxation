-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.StripBounds
public import Fisher.MomentPropagation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

variable {f : Flow} {T γ κ s t q C B H : ℝ}

lemma bracket_ge_one (v : V) : 1 ≤ bracket v := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  nlinarith [sq_nonneg ‖v‖]

lemma bracket_ge_norm (v : V) : ‖v‖ ≤ bracket v :=
  (Real.le_sqrt (norm_nonneg v) (by positivity)).mpr (by linarith)

lemma weight_nonneg {g : Density} (hn : Normalized g) (q : ℝ) :
    0 ≤ weightMoment q g := by
  apply integral_nonneg_of_ae
  filter_upwards [hn.nonneg] with v hv
  exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (bracket_ge_one _)) _) hv

theorem FiniteFlow.weight (h : FiniteFlow f T) (ht : t ∈ Ioc 0 T) (hq : 1 ≤ q) :
    Integrable (fun v => bracket v ^ q * f t v) := by
  have hn := h.normalized t ht
  have hi := Covariance.density_integrable hn
  have hb : Continuous bracket := by unfold bracket; fun_prop
  refine ((hi.add (h.finite _ ht q hq)).const_mul ((2:ℝ) ^ q)).mono_nonneg
    ((hb.measurable.pow_const q).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_ ?_
  · filter_upwards [hn.nonneg] with v hv
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (bracket_ge_one _)) _) hv
  filter_upwards [hn.nonneg] with v hv
  change bracket v ^ q * f t v ≤ (2:ℝ) ^ q * (f t v + ‖v‖ ^ q * f t v)
  have hq' := zero_le_one.trans hq
  have hup : bracket v ≤ 1 + ‖v‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [norm_nonneg v]⟩
  have hn' := zero_le_one.trans (bracket_ge_one v)
  rcases le_total ‖v‖ 1 with hu|hu
  · have he := Real.rpow_le_rpow hn' (show bracket v ≤ 2 by linarith) hq'
    exact mul_le_mul he (le_add_of_nonneg_right (by positivity)) hv (by positivity)
  · have he := Real.rpow_le_rpow hn' (show bracket v ≤ 2 * ‖v‖ by linarith) hq'
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at he
    apply (mul_le_mul_of_nonneg_right he hv).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) (by positivity)

theorem FiniteFlow.raw_le_weight (h : FiniteFlow f T) (ht : t ∈ Ioc 0 T)
    {r : ℝ} (hr : 1 ≤ r) (hq : r ≤ q) : moment r (f t) ≤ weightMoment q (f t) := by
  apply integral_mono_ae (h.finite _ ht r hr) (h.weight ht (hr.trans hq))
  filter_upwards [(h.normalized t ht).nonneg] with v hv
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (norm_nonneg _) (bracket_ge_norm v) (zero_le_one.trans hr)).trans
      (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hq)) hv

theorem weight_two {g : Density} (hn : Normalized g) : weightMoment 2 g = 4 := by
  have hi := Covariance.density_integrable hn
  have he : Integrable (fun v => ‖v‖^2 * g v) := by
    by_contra h
    have H := hn.energy
    rw [integral_undef h] at H
    norm_num at H
  have h (v : V) : bracket v ^ (2:ℝ) * g v = g v + ‖v‖^2 * g v := by
    rw [bracket, Real.rpow_two, Real.sq_sqrt (by positivity)]
    ring
  unfold weightMoment
  simp_rw [h]
  rw [integral_add hi he,hn.mass,hn.energy]
  norm_num

def MomentGrowth (f : Flow) (T γ B H C q : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, weightMoment q (f t) ≤ Propagated γ B H C (weightMoment q (f 0)) t

theorem growth_two (hf : FiniteFlow f T) (hn : Normalized (f 0)) (hγ : 0 ≤ γ) :
    MomentGrowth f T γ B H 0 2 := by
  intro t ht
  rw [weight_two (hf.normalized t ht), weight_two hn, Propagated, if_pos hγ, add_zero]

def growthConstant (γ B H C : ℝ) : ℝ :=
  if 0 ≤ γ then 1+C else Real.exp H * (1+C*B)

theorem growthConstant_pos (γ H : ℝ) (hB : 0 < B) (hC : 0 ≤ C) :
    0 < growthConstant γ B H C := by
  unfold growthConstant
  split_ifs <;> positivity

theorem MomentGrowth.envelope (hg : MomentGrowth f T γ B H C q)
    (hf : FiniteFlow f T) (hn : Normalized (f 0)) (hB : 0 < B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {r : ℝ} (hr : 1 ≤ r) (hrq : r ≤ q) :
    MomentEnvelope T γ (growthConstant γ B H C * (1 + weightMoment q (f 0)))
      (fun r' => moment r (f r')) := by
  intro τ hτ
  refine ((hf.raw_le_weight hτ hr hrq).trans (hg τ hτ)).trans ?_
  have h := propagation_envelope (γ := γ) (weight_nonneg hn q) hC hB hH hτ.1.le
  unfold growthConstant
  split_ifs at * <;> exact h

theorem creation_from_growth (hg : MomentGrowth f T γ B H C (initialOrder γ s))
    (hf : FiniteFlow f T) (hn : Normalized (f 0)) (hd : FisherDecay f T γ κ s)
    (hB : 0 < B) (hC : 0 ≤ C) (hH : 0 ≤ H) (hγ : γ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hk : 0 < κ) (ht : t ∈ Ioc 0 T) :
    smoothInfo (f t) ≤ (s*κ)^(-1/s) * growthConstant γ B H C *
      (1 + weightMoment (initialOrder γ s) (f 0)) * creationRate γ s t := by
  rw [mul_assoc ((s*κ)^(-1/s)) (growthConstant γ B H C)]
  exact fisher_creation hd hf hγ hs hs1 hk (mul_pos (growthConstant_pos _ _ hB hC)
    (add_pos_of_pos_of_nonneg zero_lt_one (weight_nonneg hn _)))
    (hg.envelope hf hn hB hC hH (order_ge_one hγ hs hs1) (le_max_right _ _)) ht.1 ht.2

theorem polynomial_from_growth (hg : MomentGrowth f T γ B H C q)
    (hf : FiniteFlow f T) (hn : Normalized (f 0)) (hd : ∀ θ ∈ Ioc 0 s, FisherDecay f T γ κ θ)
    (hB : 0 < B) (hC : 0 ≤ C) (hH : 0 ≤ H) (hγ : γ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hk : 0 < κ) (hq : initialOrder γ s ≤ q) (ht : 1 ≤ t) (htT : t ≤ T) :
    let θ := (2-γ)/q
    smoothInfo (f t) ≤ (θ*κ)^(-1/θ) * growthConstant γ B H C * (2:ℝ)^(1/θ) *
      (1 + weightMoment q (f 0)) * decayRate γ q t := by
  have h2 := (le_max_left _ _).trans hq
  have hq' : 0 < q := by linarith
  have hqs : (2-γ)/q ≤ s := by
    rw [div_le_iff₀ hq',mul_comm]
    exact (div_le_iff₀ hs).mp ((le_max_right _ _).trans hq)
  have h := fisher_polynomial hd hf hγ hs1 hk hq' hqs (mul_pos (growthConstant_pos γ H hB hC)
    (add_pos_of_pos_of_nonneg zero_lt_one (weight_nonneg hn q)))
    (hg.envelope hf hn hB hC hH (by linarith : 1 ≤ q) le_rfl) ht htT
  dsimp only at h ⊢
  convert h using 1
  ring

end Fisher
