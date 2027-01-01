-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SpectralBounds

@[expose] public section
noncomputable section

open MeasureTheory Finset Polynomial
open scoped Interval Real

namespace Fisher.Spectral

/- After the substitution u = (1 - x)/2 the constant term cancels. Integrating
   the remaining monomials gives a rational function of s. Interpolating
   the numerator of the finite Gamma product at the integers from 0 to n
   recovers the same partial fractions. This evaluates the convergent
   integral directly for 0 < s < 1. -/

/-- The sine-power kernel in the cosine variable. -/
def bPow (s x : ℝ) : ℝ := ((1 - x) / 2) ^ (-1 - s)

/-- Normalized second angular moment in the same variable. -/
def B₂ (b : Kernel) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - (1 - 2*u)^2) * b (1 - 2*u)

private theorem angular_substitution (f : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (1 - 2*u)) = 1/2 * ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_sub_mul f (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [smul_eq_mul]

theorem eigenvalue_eq_integral (b : Kernel) (n : ℕ) :
    eigenvalue b n = 1/2 * ∫ x in (-1 : ℝ)..1, (1 - legendre n x) * b x :=
  angular_substitution (fun x => (1 - legendre n x) * b x)

theorem B₂_eq_integral (b : Kernel) :
    B₂ b = 1/2 * ∫ x in (-1 : ℝ)..1, (1 - x^2) * b x :=
  angular_substitution (fun x => (1 - x^2) * b x)

private def coeffP (n i : ℕ) : ℝ :=
  (-1 : ℝ)^i * n.choose i * (n + i).choose n

private theorem legendre_expansion (n : ℕ) (u : ℝ) :
    legendre n (1 - 2*u) = ∑ i ∈ range (n+1), coeffP n i * u^i := by
  unfold legendre
  rw [show (1 - (1 - 2*u)) / 2 = u by ring]
  simp [shiftedLegendre, coeffP]

private theorem node_product {n i : ℕ} (hi : i ≤ n) :
    (∏ j ∈ (range (n+1)).erase i, ((i : ℝ) - j)) =
    (-1 : ℝ)^(n-i) * i.factorial * (n-i).factorial := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert (notMem_range_self), prod_range_natCast_sub,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    simp
  | succ n hn ih =>
    rw [range_add_one, erase_insert_of_ne (by omega : n+1 ≠ i),
      prod_insert (by simp), ih, Nat.succ_sub hn, Nat.factorial_succ, pow_succ]
    push_cast [Nat.cast_sub hn]
    ring

private def rising (n : ℕ) : ℝ[X] :=
  Lagrange.nodal (range n) (fun j => -((j : ℝ) + 1))

private lemma rising_eval (n : ℕ) (x : ℝ) :
    (rising n).eval x = ∏ j ∈ range n, (x + (j + 1 : ℝ)) := by
  simp only [rising, Lagrange.eval_nodal, sub_neg_eq_add]

private lemma rising_nat (n i : ℕ) :
    (rising n).eval (i : ℝ) = (n.factorial : ℝ) * (n + i).choose n := by
  rw [rising_eval, Nat.add_comm n i, ← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma interpolation_coeff {n i : ℕ} (hi : i ≤ n) :
    (-1 : ℝ)^n * Lagrange.nodalWeight (range (n+1)) (fun j : ℕ => (j : ℝ)) i *
      (rising n).eval (i : ℝ) = coeffP n i := by
  rw [Lagrange.nodalWeight, prod_inv_distrib, node_product hi, rising_nat, coeffP]
  have h : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hsgn : (-1 : ℝ)^n = (-1 : ℝ)^i * (-1 : ℝ)^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [← h, hsgn]
  field_simp

/-- Partial fractions of the finite product, interpolating its numerator at 0 through n. -/
private theorem interpolation (n : ℕ) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    (∏ j ∈ range n, (s + (j + 1 : ℝ))) =
      (∏ j ∈ range n, ((j : ℝ) + 1 - s)) *
        (s * ∑ i ∈ range (n+1), coeffP n i * (s - i)⁻¹) := by
  have hv : Set.InjOn (fun j : ℕ => (j : ℝ)) (range (n+1)) :=
    Nat.cast_injective.injOn
  have hd : (rising n).degree < ↑(range (n+1)).card := by
    simp only [rising, Lagrange.degree_nodal, card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hx : ∀ i ∈ range (n+1), s ≠ (i : ℝ) := by
    intro i _
    cases i with
    | zero => simpa using hs.ne'
    | succ i => push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hn : (Lagrange.nodal (range (n+1)) (fun j : ℕ => (j : ℝ))).eval s =
      (∏ j ∈ range n, ((j : ℝ) + 1 - s)) * s * (-1)^n := by
    rw [Lagrange.eval_nodal, prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    simp_rw [show ∀ j : ℕ, s - ((j : ℝ) + 1) = -1 * ((j : ℝ) + 1 - s) from
      fun j => by ring]
    rw [prod_mul_distrib, prod_const, card_range]
    ring
  rw [← rising_eval, Lagrange.eq_interpolate hv hd, Lagrange.eval_interpolate_not_at_node _ hx,
    hn, mul_assoc _ ((-1:ℝ)^n), mul_assoc, mul_sum]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [← interpolation_coeff (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

private theorem gamma_product (n : ℕ) {x : ℝ} (hx : -1 < x) :
    Real.Gamma ((n : ℝ) + 1 + x) =
    (∏ j ∈ range n, (x + (j + 1 : ℝ))) * Real.Gamma (1 + x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (n : ℝ) + 1 + x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, add_right_comm _ 1 x, Real.Gamma_add_one h.ne', ih,
      prod_range_succ]
    ring

/-- Values of the Gamma symbol at the spherical Laplacian eigenvalues. -/
theorem psi_product {s : ℝ} (hs : 0 < s) (ht : s < 1) (n : ℕ) :
    psi s (n * (n + 1 : ℝ)) =
    ((∏ j ∈ range n, (s + (j + 1 : ℝ))) /
      (∏ j ∈ range n, ((j : ℝ) + 1 - s)) - 1) / s := by
  have hz : Real.sqrt (n * (n + 1 : ℝ) + 1 / 4) + 1 / 2 = (n : ℝ) + 1 := by
    rw [show n * (n + 1 : ℝ) + 1 / 4 = ((n : ℝ) + 1 / 2)^2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hp : (∏ j ∈ range n, ((j : ℝ) + 1 - s)) ≠ 0 := by
    exact (prod_pos fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]).ne'
  have ha := (Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)).ne'
  have hb := (Real.Gamma_pos_of_pos (show 0 < 1 - s by linarith)).ne'
  rw [psi, hz, gamma_product n (by linarith : -1 < s), sub_eq_add_neg ((n : ℝ) + 1),
    gamma_product n (by linarith : -1 < -s), ← sub_eq_add_neg]
  simp_rw [show ∀ j : ℕ, -s + ((j : ℝ) + 1) = j + 1 - s from fun j => by ring]
  field_simp

private def term (s : ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  -coeffP n (k+1) * u ^ ((k : ℝ) - s)

private theorem integrand_eq_sum (s : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (1 - legendre n (1 - 2*u)) * bPow s (1 - 2*u) =
      ∑ k ∈ range n, term s n k u := by
  have h0 : coeffP n 0 = 1 := by simp [coeffP]
  rw [legendre_expansion, sum_range_succ', h0, pow_zero, one_mul, bPow,
    show (1 - (1 - 2*u)) / 2 = u by ring, show ∀ a : ℝ, 1 - (a + 1) = -a from
      fun a => by ring, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [term, neg_mul, neg_mul, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hu,
    Nat.cast_succ, show (k : ℝ) + 1 + (-1 - s) = k - s by ring]

private theorem term_integrable {s : ℝ} (ht : s < 1) (n k : ℕ) :
    IntervalIntegrable (term s n k) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow'
    (show -1 < (k : ℝ) - s by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _

/-- Cancellation of the constant term makes the angular integral finite for every degree. -/
theorem eigenvalue_integrable {s : ℝ} (ht : s < 1) (n : ℕ) :
    IntervalIntegrable (fun u => (1 - legendre n (1 - 2*u)) * bPow s (1 - 2*u))
      volume 0 1 := by
  apply (IntervalIntegrable.sum (range n) (fun k _ => term_integrable ht n k)).congr
  intro u hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  simp only [Finset.sum_apply]
  exact (integrand_eq_sum s n hu.1).symm

private theorem eigenvalue_sum {s : ℝ} (ht : s < 1) (n : ℕ) :
    eigenvalue (bPow s) n =
    ∑ k ∈ range n, coeffP n (k+1) * (s - ↑(k+1 : ℕ))⁻¹ := by
  unfold eigenvalue
  have h : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - legendre n (1 - 2*u)) * bPow s (1 - 2*u) = ∑ k ∈ range n, term s n k u := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Filter.Eventually.of_forall fun u hu => integrand_eq_sum s n hu.1
  rw [intervalIntegral.integral_congr_ae h,
    intervalIntegral.integral_finsetSum (fun k _ => term_integrable ht n k)]
  refine sum_congr rfl fun k _ => ?_
  have hk : -1 < (k : ℝ) - s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hk),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, Nat.cast_succ,
    show s - ((k : ℝ) + 1) = -(k - s + 1) by ring, inv_neg, one_div, neg_mul, mul_neg]

/-- Exact normalized Legendre spectrum of the sine-power kernel. -/
theorem eigenvalue_bPow {s : ℝ} (hs : 0 < s) (ht : s < 1) (n : ℕ) :
    eigenvalue (bPow s) n = psi s (n * (n + 1 : ℝ)) := by
  have hp : (∏ j ∈ range n, ((j : ℝ) + 1 - s)) ≠ 0 := by
    exact (prod_pos fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]).ne'
  have h0 : coeffP n 0 = 1 := by simp [coeffP]
  rw [psi_product hs ht, interpolation n hs ht, mul_div_cancel_left₀ _ hp,
    sum_range_succ', h0, Nat.cast_zero, sub_zero, one_mul, eigenvalue_sum ht]
  field_simp
  ring

theorem psi_zero {s : ℝ} (hs : 0 < s) (ht : s < 1) : psi s 0 = 0 := by
  simpa using psi_product hs ht 0

theorem psi_six {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    psi s 6 = 6 / ((1 - s) * (2 - s)) := by
  have h := psi_product hs ht 2
  norm_num [prod_range_succ] at h
  rw [h]
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 2 - s := by linarith
  field_simp
  ring

theorem psi_twelve {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    psi s 12 = (22 + 2*s^2) / ((1 - s) * (2 - s) * (3 - s)) := by
  have h := psi_product hs ht 3
  norm_num [prod_range_succ] at h
  rw [h]
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 2 - s := by linarith
  have h3 : 0 < 3 - s := by linarith
  field_simp
  ring

private theorem degree_two_integrand (b : Kernel) (u : ℝ) :
    (1 - (1 - 2*u)^2) * b (1 - 2*u) =
      2/3 * ((1 - legendre 2 (1 - 2*u)) * b (1 - 2*u)) := by
  rw [legendre_expansion]
  norm_num [sum_range_succ, coeffP, Nat.choose]
  ring

theorem B₂_bPow_integrable {s : ℝ} (ht : s < 1) :
    IntervalIntegrable (fun u => (1 - (1 - 2*u)^2) * bPow s (1 - 2*u)) volume 0 1 :=
  ((eigenvalue_integrable ht 2).const_mul (2/3)).congr
    (fun u _ => (degree_two_integrand (bPow s) u).symm)

theorem B₂_eq_eigenvalue_two (b : Kernel) : B₂ b = 2/3 * eigenvalue b 2 := by
  rw [B₂, eigenvalue, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => degree_two_integrand b u

theorem B₂_bPow {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    B₂ (bPow s) = 4 / ((1 - s) * (2 - s)) := by
  rw [B₂_eq_eigenvalue_two, eigenvalue_bPow hs ht]
  norm_num
  rw [psi_six hs ht]
  ring

/-- Agreement of the real and principal-branch complex symbols on the nonnegative axis. -/
theorem psiC_of_nonneg (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : psiC s t = ↑(psi s t) := by
  have h : ((t : ℂ) + 1/4).sqrt = ↑(Real.sqrt (t + 1/4)) := by
    have he : (t : ℂ) + 1/4 = ↑(t + 1/4 : ℝ) := by push_cast; rfl
    rw [he, Complex.sqrt_eq_real_add_ite, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t + 1/4), sub_self, zero_div,
      Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    ring_nf
  rw [psiC, h, symbolAt, psi]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_ofNat]

end Fisher.Spectral
