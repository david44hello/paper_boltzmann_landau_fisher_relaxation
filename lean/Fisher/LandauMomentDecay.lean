-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauMomentDissipation
public import Fisher.LandauMomentTime
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.LandauMoment

def envelope (g : Density) (v : V) := g v + ‖gradient g v‖

structure Rapid (g : Density) : Prop where
  positive : ∀ v, 0 < g v
  diff : Differentiable ℝ g
  int : FiniteWeights (envelope g)
  bound : ∀ p : ℝ, ∃ C, ∀ v, W (envelope g) p v ≤ C

theorem rapid_strips {T t γ : ℝ} {f : Flow} (hc : Classical .landau γ T f)
    (hd : ∀ n ≤ 1, DecayOnStrips T f n) (ht : t ∈ Ioo 0 T) : Rapid (f t) := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hs := hc.smooth t ht'
  have hp := hc.positive t ht'
  have h (m : ℕ) : ∃ C, ∀ v, bracket v^m * ‖envelope (f t) v‖ ≤ C := by
    obtain ⟨A,hA⟩ := hd 0 (by norm_num) t t ht.1 le_rfl ht.2.le m
    obtain ⟨B,hB⟩ := hd 1 le_rfl t t ht.1 le_rfl ht.2.le m
    refine ⟨A+B, fun v => ?_⟩
    have ha := hA t ⟨le_rfl,le_rfl⟩ v
    have hb := hB t ⟨le_rfl,le_rfl⟩ v
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hp v).le] at ha
    rw [norm_iteratedFDeriv_one] at hb
    unfold envelope
    rw [Real.norm_of_nonneg (add_nonneg (hp v).le (norm_nonneg _)), norm_grad, mul_add]
    exact add_le_add ha hb
  have he : Continuous (envelope (f t)) := by
    have hg : Continuous (gradient (f t)) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hs.continuous_fderiv (by simp))
    exact hs.continuous.add hg.norm
  refine ⟨hp, hs.differentiable (by simp), weights_of_decay he h, fun p => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge (2*p)
  obtain ⟨C,hC⟩ := h m
  refine ⟨C, fun v => le_trans ?_ (hC v)⟩
  have hx := s_pos v
  have hb : 1 ≤ bracket v := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold W
  refine (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)).trans ?_
  rw [← bracket_pow, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb hm) (norm_nonneg _)

theorem Rapid.nonneg {g : Density} (hg : Rapid g) (v : V) : 0 ≤ envelope g v :=
  add_nonneg (hg.positive v).le (norm_nonneg _)

theorem Rapid.weight_nonneg {g : Density} (hg : Rapid g) (p : ℝ) (v : V) :
    0 ≤ W (envelope g) p v := mul_nonneg (Real.rpow_nonneg (s_pos v).le _) (hg.nonneg v)

theorem distance_prod (v w : V) : ‖v-w‖^2 ≤ 4*(s v*s w) := by
  rcases le_total (s w) (s v) with h|h
  · nlinarith only [dist_le_s h, mul_le_mul_of_nonneg_left (one_le_s w) (s_pos v).le]
  · rw [norm_sub_rev]
    nlinarith only [dist_le_s h, mul_le_mul_of_nonneg_left (one_le_s v) (s_pos w).le]

def major (g : Density) (a p : ℝ) (u : V × V) :=
  ‖u.1-u.2‖^a * tensor (envelope g) p p u

theorem Rapid.major_integrable {g : Density} (hg : Rapid g) {a : ℝ} (ha : -3 < a)
    (p : ℝ) : Integrable (major g a p) pairs := by
  rcases le_total a 0 with h|h
  · obtain ⟨C,hC⟩ := hg.bound p
    exact singular_prod_integrable ha h (hg.int p) (hg.int p)
      (hg.weight_nonneg p) (hg.weight_nonneg p) hC
  let q := p+a/2
  have hi := tensor_integrable hg.int q q
  refine (hi.const_mul ((4:ℝ)^(a/2))).mono' ?_ (ae_of_all _ ?_)
  · exact (show Measurable (fun u : V × V => ‖u.1-u.2‖^a) by fun_prop).aestronglyMeasurable.mul
      (tensor_integrable hg.int p p).aestronglyMeasurable
  rintro ⟨v,w⟩
  have hx := s_pos v
  have hy := s_pos w
  have hv := hg.nonneg v
  have hw := hg.nonneg w
  have hz := Real.rpow_le_rpow (sq_nonneg _) (distance_prod v w)
    (show 0 ≤ a/2 by positivity)
  rw [← norm_pow_half, Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow hx.le hy.le] at hz
  simp only [major, tensor, W, q, Real.rpow_add hx, Real.rpow_add hy]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hz
    (show 0 ≤ s v^p * s w^p * (envelope g v * envelope g w) by positivity)]

end Fisher.LandauMoment
