-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.LandauLiftQuotient

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.LandauLift
open HolderLift

/-- Polynomial regularizer of order 2p. -/
def tail (p : ℕ) : Density := fun v => ((1 + ‖v‖^2)^p)⁻¹

theorem tail_pos (p : ℕ) (v : V) : 0 < tail p v := by unfold tail; positivity

theorem tail_smooth (p : ℕ) : ContDiff ℝ ∞ (tail p) := by
  have h : ContDiff ℝ ∞ (fun v : V => 1 + ‖v‖^2) := contDiff_const.add (contDiff_norm_sq ℝ)
  exact (h.pow p).inv (fun v => by positivity)

private def linear (p : ℕ) : V →L[ℝ] V →L[ℝ] ℝ := (-2 * (p:ℝ)) • innerSL ℝ

private theorem tail_derivative {p : ℕ} (hp : 0 < p) :
    fderiv ℝ (tail p) = fun v => tail (p+1) v • linear p v := by
  funext v
  have h : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hd := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).pow p
  have hi := (hasDerivAt_inv (show (1 + ‖v‖ ^ 2) ^ p ≠ 0 by positivity)).comp_hasFDerivAt v hd
  refine hi.fderiv.trans ?_
  change _ = ((1 + ‖v‖ ^ 2) ^ (p + 1))⁻¹ • ((-2 * (p:ℝ)) • innerSL ℝ v)
  rw [nsmul_eq_mul, two_smul, ← two_smul ℝ, smul_smul, smul_smul, smul_smul, pow_succ]
  congr 1
  rw [show (1 + ‖v‖ ^ 2) ^ (p - 1) = (1 + ‖v‖ ^ 2) ^ p / (1 + ‖v‖ ^ 2) from
    by rw [eq_div_iff h.ne', ← pow_succ, Nat.sub_add_cancel hp]]
  field_simp
  ring

private theorem linear_bound (p j : ℕ) (v : V) :
    ‖iteratedFDeriv ℝ j (linear p) v‖ ≤ ‖linear p‖ * (1 + ‖v‖^2) := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ((linear p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _))
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (linear p) = fun _ => linear p from
      funext fun _ => (linear p).hasFDerivAt.fderiv]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (by simp)
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

/-- Differentiating a polynomial regularizer preserves a bound by a
constant multiple of the original regularizer, at every finite order. -/
theorem tail_relative (k p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, ∀ v, ‖iteratedFDeriv ℝ k (tail p) v‖ ≤ B * tail p v := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    cases k with
    | zero =>
      exact ⟨1, fun v => by rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (tail_pos p v).le,
        one_mul]⟩
    | succ n =>
      have aux (i : ℕ) (hi : i < n+1) := ih i hi (p+1) (by omega)
      choose! B hB using aux
      refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * ‖linear p‖, fun v => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, tail_derivative hp, Finset.sum_mul]
      refine (norm_iteratedFDeriv_smul_le (tail_smooth (p+1)) (linear p).contDiff v
        (n := n) (by simp)).trans (Finset.sum_le_sum fun i hi => ?_)
      have hv := hB i (Finset.mem_range.mp hi) v
      have he : tail (p+1) v * (1 + ‖v‖^2) = tail p v := by
        unfold tail
        rw [pow_succ, mul_inv]
        field_simp
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
        (linear_bound p (n-i) v) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hv))).trans_eq ?_
      rw [← he]
      ring

theorem tail_lower (p : ℕ) (v : V) : (bracket v ^ (2*p))⁻¹ = tail p v := by
  rw [pow_mul, bracket, Real.sq_sqrt (by positivity)]
  rfl

theorem tail_decay {p : ℕ} (hp : 5 ≤ p) (v : V) :
    tail p v ≤ 2^5 * decay 10 v := by
  have hv : (1 + ‖v‖)^2 ≤ 2 * (1 + ‖v‖^2) := by nlinarith [sq_nonneg (‖v‖-1)]
  have h := pow_le_pow_left₀ (by positivity) hv 5
  rw [← pow_mul, mul_pow] at h
  have he := pow_le_pow_right₀ (by simp : 1 ≤ 1 + ‖v‖^2) hp
  unfold tail decay
  rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- The spatial estimates required from one Schwartz slice. -/
def Rapid (f : Density) : Prop :=
  ∀ k m : ℕ, ∃ B, ∀ v, bracket v ^ m * ‖iteratedFDeriv ℝ k f v‖ ≤ B

theorem jet_tail {p : ℕ} (hp : 5 ≤ p) : ∃ C, JetBound (tail p) C := by
  have he (k : ℕ) : ∃ B, ∀ v, ‖iteratedFDeriv ℝ k (tail p) v‖ ≤ B * decay 10 v := by
    obtain ⟨B,hB⟩ := tail_relative k p (by omega)
    refine ⟨|B| * 2^5, fun v => ?_⟩
    rw [mul_assoc]
    exact (hB v).trans (mul_le_mul (le_abs_self _) (tail_decay hp v)
      (tail_pos p v).le (abs_nonneg _))
  obtain ⟨B₀,h₀⟩ := he 0
  obtain ⟨B₁,h₁⟩ := he 1
  obtain ⟨B₂,h₂⟩ := he 2
  refine ⟨max B₀ (max B₁ B₂), fun v => ?_, fun v => ?_, fun v => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using (h₀ v).trans (mul_le_mul_of_nonneg_right
      (le_max_left B₀ (max B₁ B₂)) (decay_pos _ _).le)
  · simpa only [norm_iteratedFDeriv_one] using (h₁ v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left B₁ B₂).trans (le_max_right B₀ _)) (decay_pos _ _).le)
  · refine (norm_gradient_derivative (tail_smooth p) v).trans ?_
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (h₂ v).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B₁ B₂).trans (le_max_right B₀ _)) (decay_pos _ _).le)

theorem relative_perturbation {f : Density} {p : ℕ} {δ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (hb : Rapid f)
    (h : 0 < p) (hd : 0 < δ) :
    ∃ K, RelativeBounds (perturb (tail p) δ f) K := by
  let g := perturb (tail p) δ f
  have hg (v : V) : 0 < g v := perturb_pos hp (tail_pos p) hd.le v
  have aux (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖iteratedFDeriv ℝ k g v‖ ≤ B * g v := by
    obtain ⟨U,hU⟩ := hb k (2*p)
    obtain ⟨W,hW⟩ := tail_relative k p h
    let B := |U| + δ * |W|
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨B/δ, by positivity, fun v => ?_⟩
    have hv : 0 < bracket v := by unfold bracket; positivity
    have hu : ‖iteratedFDeriv ℝ k f v‖ ≤ |U| * tail p v := by
      rw [← tail_lower, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (hU v).trans (le_abs_self _)
    have hw := (hW v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (tail_pos _ _).le)
    have ht : ContDiff ℝ k (tail p) := (tail_smooth p).of_le (by simp)
    have he : iteratedFDeriv ℝ k g v = iteratedFDeriv ℝ k f v + δ • iteratedFDeriv ℝ k (tail p) v := by
      change iteratedFDeriv ℝ k (f + fun y => δ • tail p y) v = _
      have hu' : ContDiff ℝ k f := hf.of_le (by simp)
      rw [iteratedFDeriv_add_apply hu'.contDiffAt
        (ht.const_smul δ).contDiffAt, iteratedFDeriv_const_smul_apply' ht.contDiffAt]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    calc
      _ ≤ |U| * tail p v + δ * (|W| * tail p v) :=
        add_le_add hu (mul_le_mul_of_nonneg_left hw hd.le)
      _ = B / δ * (δ * tail p v) := by unfold B; field_simp
      _ ≤ B / δ * g v := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hp v).le) (by positivity)
  obtain ⟨B₁,h₁,b₁⟩ := aux 1
  obtain ⟨B₂,h₂,b₂⟩ := aux 2
  obtain ⟨B₃,h₃,b₃⟩ := aux 3
  refine ⟨B₁+B₂+B₃, by positivity, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · simpa only [norm_iteratedFDeriv_one] using (b₁ v).trans (mul_le_mul_of_nonneg_right
      (show B₁ ≤ B₁+B₂+B₃ by linarith) (hg v).le)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (b₂ v).trans (mul_le_mul_of_nonneg_right (by linarith) (hg v).le)
  · exact (b₃ v).trans (mul_le_mul_of_nonneg_right (by linarith) (hg v).le)

/-- The static dissipation identity for a polynomially regularized
Schwartz density. No integration by parts or boundary input is needed
in the unbounded variables. -/
theorem static_identity {f : Density} {p : ℕ} {δ γ C : ℝ}
    (hg : SphereGreen) (hlo : -3 ≤ γ) (hhi : γ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (hb : Rapid f)
    (h : 5 ≤ p) (hd : 0 < δ) (bf : JetBound (perturb (tail p) δ f) C) :
    PolarIdentity γ (perturb (tail p) δ f) := by
  have hs := perturb_smooth hf (tail_smooth p) δ
  have hu := perturb_pos hp (tail_pos p) hd.le
  obtain ⟨K,hK⟩ := relative_perturbation hf hp hb (by omega : 0 < p) hd
  obtain ⟨M,hM⟩ := hK.test_bound hs hu
  exact polar_identity hg hlo hhi hs hu bf
    (boundary_of_bounds hg hlo hhi hs hu bf (hK.logBound hs hu) hM)

end Fisher.LandauLift
