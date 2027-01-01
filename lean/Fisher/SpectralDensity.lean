-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section

open Filter
open scoped Real Topology ComplexConjugate
open Complex (I)

namespace Fisher.Spectral

/-- Complex symbol with the principal branch of the square root. -/
def psiC (s : ℝ) (z : ℂ) : ℂ := symbolAt s ((z + 1/4).sqrt + 1/2)

@[simp] theorem halfLine_re (y : ℝ) : (halfLine y).re = 1/2 := by
  norm_num [halfLine]

@[simp] theorem halfLine_im (y : ℝ) : (halfLine y).im = y := by
  norm_num [halfLine]

private theorem halfLine_reflection (s y : ℝ) :
    1 - (halfLine y - s) = conj (halfLine y + s) := by
  apply Complex.ext <;> simp
  ring

private theorem boundary_sine (s y : ℝ) :
    Complex.sin (π * (halfLine y - s)) =
      ↑(Real.cos (π * s) * Real.cosh (π * y)) +
        ↑(Real.sin (π * s) * Real.sinh (π * y)) * I := by
  rw [show (π : ℂ) * (halfLine y - s) =
      ((π : ℂ) / 2 - π * s) + (π * y : ℝ) * I by unfold halfLine; push_cast; ring,
    Complex.sin_add_mul_I, Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub]
  push_cast
  rfl

/-- Euler reflection on the upper or lower edge, including the zero of reciprocal Gamma. -/
theorem gamma_ratio_halfLine {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    Complex.Gamma (halfLine y + s) / Complex.Gamma (halfLine y - s) =
      ↑(‖Complex.Gamma (halfLine y + s)‖^2 / π : ℝ) *
        (↑(Real.cos (π * s) * Real.cosh (π * y)) +
          ↑(Real.sin (π * s) * Real.sinh (π * y)) * I) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (halfLine y - s)
  rw [halfLine_reflection, Complex.Gamma_conj, boundary_sine] at h
  have hn : conj (Complex.Gamma (halfLine y + s)) ≠ 0 := by
    rw [map_ne_zero]
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re, halfLine_re, Complex.ofReal_re]
    linarith
  rw [(eq_div_iff hn).mpr h, div_div_eq_mul_div, div_div_eq_mul_div,
    Complex.mul_conj', Complex.ofReal_div, Complex.ofReal_pow]
  ring

theorem gamma_halfLine_norm_sq (y : ℝ) :
    ‖Complex.Gamma (halfLine y)‖^2 = π / Real.cosh (π*y) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (halfLine y - (↑(0 : ℝ) : ℂ))
  rw [halfLine_reflection, Complex.Gamma_conj, boundary_sine] at h
  simp only [Complex.ofReal_zero, sub_zero, add_zero, mul_zero, Real.cos_zero, one_mul,
    Real.sin_zero, zero_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- Explicit density given by the reflection formula. -/
theorem rho_eq (s r : ℝ) (hs : 0 ≤ s) :
    rho s r = Real.Gamma (1 - s) * Real.sin (π*s) /
      (s * π^2 * Real.Gamma (1+s)) *
      ‖Complex.Gamma (halfLine (Real.sqrt (r-1/4)) + s)‖^2 *
      Real.sinh (π * Real.sqrt (r-1/4)) := by
  rw [rho, symbolAt, gamma_ratio_halfLine hs, div_eq_mul_inv _ (s : ℂ), ← Complex.ofReal_inv]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
    Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, mul_zero, sub_zero, zero_add, add_zero,
    mul_one]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

theorem rho_pos {s r : ℝ} (hs : 0 < s) (ht : s < 1) (hr : 1/4 < r) :
    0 < rho s r := by
  rw [rho_eq s r hs.le]
  have ha := Real.Gamma_pos_of_pos (show 0 < 1 - s by linarith)
  have hb := Real.Gamma_pos_of_pos (show 0 < 1 + s by linarith)
  have hc := Real.sin_pos_of_pos_of_lt_pi (show 0 < π * s by positivity)
    (by nlinarith [Real.pi_pos])
  have hd := Real.sinh_pos_iff.mpr (show 0 < π * Real.sqrt (r - 1/4) by
    exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith)))
  have he : 0 < ‖Complex.Gamma (halfLine (Real.sqrt (r-1/4)) + s)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re, halfLine_re, Complex.ofReal_re]
    linarith
  positivity

theorem differentiableAt_symbolAt {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.re) :
    DifferentiableAt ℂ (symbolAt s) w := by
  have ha : DifferentiableAt ℂ Complex.Gamma (w + s) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := ha.comp w (differentiableAt_id.add_const (s : ℂ))
  have hc := (Complex.differentiable_one_div_Gamma (w - s)).comp w
    (differentiableAt_id.sub_const (s : ℂ))
  unfold symbolAt
  simp only [div_eq_mul_inv]
  exact (((hb.mul hc).const_mul _).sub_const _).mul_const _

/-- Holomorphy off the cut, including the possible zero of reciprocal Gamma. -/
theorem differentiableAt_psiC {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z + 1/4 ∈ Complex.slitPlane) : DifferentiableAt ℂ (psiC s) z := by
  have hw : 0 ≤ ((z + 1/4).sqrt + 1/2).re := by
    rw [Complex.add_re, Complex.sqrt, Complex.cpow_inv_two_re]
    norm_num
    positivity
  exact (differentiableAt_symbolAt hs hw).comp z
    (((Complex.differentiableAt_sqrt hz).comp z (differentiableAt_id.add_const _)).add_const _)

private theorem sqrt_upper_limit {r : ℝ} (hr : 1/4 < r) :
    Tendsto (fun t : ℝ => (-(r : ℂ) + t * I + 1/4).sqrt + 1/2)
      (𝓝[>] 0) (𝓝 (halfLine (Real.sqrt (r-1/4)))) := by
  let g (z : ℂ) := (↑(Real.sqrt ((‖z‖ + z.re) / 2)) : ℂ) +
    ↑(Real.sqrt ((‖z‖ - z.re) / 2)) * I + 1/2
  let f (t : ℝ) : ℂ := -(r : ℂ) + t * I + 1/4
  have hc : Continuous (fun t => g (f t)) := by unfold g f; fun_prop
  have h0 : g (f 0) = halfLine (Real.sqrt (r-1/4)) := by
    have he : f 0 = ↑(-r + 1/4 : ℝ) := by simp [f]
    rw [he]
    unfold g halfLine
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : -r + 1/4 < 0),
      Complex.ofReal_re, neg_add_cancel, zero_div, Real.sqrt_zero, Complex.ofReal_zero,
      zero_add, show (-(-r + 1/4) - (-r + 1/4))/2 = r-1/4 by ring]
    ring
  rw [← h0]
  refine (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have him : 0 ≤ (f t).im := by simpa [f] using (le_of_lt (Set.mem_Ioi.mp ht))
  change g (f t) = (f t).sqrt + 1/2
  rw [Complex.sqrt_eq_real_add_ite, ite_eq_left him, one_mul]

/-- Boundary value from above with the principal branch. -/
theorem psiC_upper_limit {s r : ℝ} (hs : 0 < s) (hr : 1/4 < r) :
    Tendsto (fun t : ℝ => psiC s (-(r : ℂ) + t * I)) (𝓝[>] 0)
      (𝓝 (symbolAt s (halfLine (Real.sqrt (r-1/4))))) := by
  have hw : 0 ≤ (halfLine (Real.sqrt (r-1/4))).re := by rw [halfLine_re]; norm_num
  exact (differentiableAt_symbolAt hs hw).continuousAt.tendsto.comp (sqrt_upper_limit hr)

theorem rho_upper_limit {s r : ℝ} (hs : 0 < s) (hr : 1/4 < r) :
    Tendsto (fun t : ℝ => (psiC s (-(r : ℂ) + t * I)).im / π) (𝓝[>] 0) (𝓝 (rho s r)) :=
  (Complex.continuous_im.continuousAt.tendsto.comp (psiC_upper_limit hs hr)).div_const _

/-- Schwarz reflection away from the cut. -/
theorem psiC_conj (s : ℝ) {z : ℂ} (hz : z + 1/4 ∈ Complex.slitPlane) :
    psiC s (conj z) = conj (psiC s z) := by
  have h : (conj z + 1/4).sqrt = conj (z + 1/4).sqrt := by
    rw [show conj z + 1/4 = conj (z + 1/4) by simp [map_ofNat], Complex.sqrt, Complex.sqrt,
      Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hz)]
    simp [map_ofNat]
  rw [psiC, psiC, h]
  simp [symbolAt, ← Complex.Gamma_conj, map_ofNat]

/-- The lower boundary value is conjugate to the upper one. -/
theorem psiC_lower_limit {s r : ℝ} (hs : 0 < s) (hr : 1/4 < r) :
    Tendsto (fun t : ℝ => psiC s (-(r : ℂ) - t * I)) (𝓝[>] 0)
      (𝓝 (conj (symbolAt s (halfLine (Real.sqrt (r-1/4)))))) := by
  refine (psiC_upper_limit hs hr).star.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hz : -(r : ℂ) + t * I + 1/4 ∈ Complex.slitPlane := by
    right
    simpa using (Set.mem_Ioi.mp ht).ne'
  change conj (psiC s (-(r : ℂ) + t * I)) = _
  rw [← psiC_conj s hz]
  simp [sub_eq_add_neg]

/-- On the cut the principal root selects the upper edge. -/
theorem psiC_neg (s : ℝ) {r : ℝ} (hr : 1/4 ≤ r) :
    psiC s (-(r : ℂ)) = symbolAt s (halfLine (Real.sqrt (r-1/4))) := by
  rw [psiC, show -(r : ℂ) + 1/4 = ↑(-r + 1/4 : ℝ) by push_cast; rfl,
    Complex.sqrt_eq_real_add_ite, Complex.ofReal_im, ite_eq_left le_rfl, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : -r + 1/4 ≤ 0),
    Complex.ofReal_re, neg_add_cancel, zero_div, Real.sqrt_zero, Complex.ofReal_zero,
    zero_add, show (-(-r + 1/4) - (-r + 1/4))/2 = r-1/4 by ring, halfLine, add_comm]

/-- The density extends continuously by zero to the left of the cut. -/
theorem continuous_rho {s : ℝ} (hs : 0 < s) : Continuous (rho s) := by
  have hc : Continuous (fun r : ℝ => halfLine (Real.sqrt (r-1/4))) := by
    unfold halfLine
    fun_prop
  have hh : Continuous (fun r : ℝ => symbolAt s (halfLine (Real.sqrt (r-1/4)))) := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (differentiableAt_symbolAt hs (w := halfLine (Real.sqrt (r-1/4)))
      (by rw [halfLine_re]; norm_num)).continuousAt.tendsto.comp (hc.tendsto r)
  exact (Complex.continuous_im.comp hh).div_const π

theorem rho_eq_zero {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ 1/4) : rho s r = 0 := by
  rw [rho_eq s r hs, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero, Real.sinh_zero, mul_zero]

end Fisher.Spectral
