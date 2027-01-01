-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RepresentativeKernels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

open Real

variable {s A B θ : ℝ} {b : Kernel}

/-- The sine-power kernel in the angular variable, up to and including π. -/
theorem sinePower_cos (s : ℝ) (hθ : θ ∈ Ioc 0 π) :
    sinePower s (cos θ) = sin (θ / 2) ^ (-2 - 2 * s) := by
  have h : (1 - cos θ) / 2 = sin (θ / 2) ^ 2 := by
    have he := cos_two_mul_eq_one_sub (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at he
    linarith
  have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ / 2 by linarith [hθ.1])
    (by linarith [hθ.1, hθ.2])
  rw [sinePower, h, ← rpow_natCast_mul hn]
  norm_num
  ring_nf

theorem sinePower_theta (hs : 0 ≤ s) (hθ : θ ∈ Ioc 0 π) :
    θ ^ (-2 - 2 * s) ≤ sinePower s (cos θ) ∧
    sinePower s (cos θ) ≤ π ^ (2 + 2 * s) * θ ^ (-2 - 2 * s) := by
  rw [sinePower_cos s hθ]
  have hu : sin (θ / 2) ≤ θ :=
    (sin_le (by linarith [hθ.1])).trans (by linarith [hθ.1])
  have hl : θ / π ≤ sin (θ / 2) := by
    have h := mul_le_sin (show 0 ≤ θ / 2 by linarith [hθ.1]) (by linarith [hθ.2])
    convert h using 1
    ring
  have hp := div_pos hθ.1 pi_pos
  refine ⟨rpow_le_rpow_of_nonpos (hp.trans_le hl) hu (by linarith),
    (rpow_le_rpow_of_nonpos hp hl (by linarith : -2 - 2 * s ≤ 0)).trans_eq ?_⟩
  rw [div_rpow hθ.1.le pi_pos.le, show -2 - 2 * s = -(2 + 2 * s) by ring,
    rpow_neg pi_pos.le, div_inv_eq_mul, mul_comm]

/-- Pointwise one-pole bounds on the half-open interval required for the back pole. -/
theorem tilde_theta (hs : 0 ≤ s) (h : TwoSided s b A B) (hθ : θ ∈ Ioc 0 π) :
    A * θ ^ (-2 - 2 * s) ≤ tilde s b A (cos θ) ∧
    tilde s b A (cos θ) ≤ B * π ^ (2 + 2 * s) * θ ^ (-2 - 2 * s) := by
  have hb := tilde_bounds h (show cos θ ∈ Icc (-1 : ℝ) 1 from
    ⟨neg_one_le_cos θ, cos_le_one θ⟩)
  have hp := sinePower_theta hs hθ
  rw [mul_assoc B]
  exact ⟨(mul_le_mul_of_nonneg_left hp.1 h.1.le).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_left hp.2 h.2.1.le)⟩

/-- A sum of angular powers at the two poles. -/
def poles (p θ : ℝ) := θ ^ p + (π - θ) ^ p

theorem symm_theta (hs : 0 ≤ s) (h : TwoSided s b A B) (hθ : θ ∈ Ioo 0 π) :
    A / 2 * poles (-2 - 2 * s) θ ≤ symm b (cos θ) ∧
    symm b (cos θ) ≤ B / 2 * π ^ (2 + 2 * s) * poles (-2 - 2 * s) θ := by
  have h₁ := sinePower_theta hs (Ioo_subset_Ioc_self hθ)
  have h₂ := sinePower_theta hs (show π - θ ∈ Ioc 0 π from
    ⟨sub_pos.mpr hθ.2, sub_le_self _ hθ.1.le⟩)
  rw [cos_pi_sub] at h₂
  obtain ⟨hl, hu⟩ := h.2.2 _ (cos_mem hθ)
  refine ⟨le_trans ?_ hl, hu.trans ?_⟩
  · unfold symm poles
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁.1 h₂.1) h.1.le]
  · unfold symm poles
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) h.2.1.le]

/-- Comparing a pair of inverse powers with the sine of the angle. -/
theorem poles_bounds {p : ℝ} (hp : p ≤ 0) (hθ : θ ∈ Ioo 0 π) :
    (π / 2) ^ p * sin θ ^ p ≤ poles p θ ∧ poles p θ ≤ 2 * sin θ ^ p := by
  have hn := sin_pos_of_mem_Ioo hθ
  have hm : 0 < π - θ := sub_pos.mpr hθ.2
  have hd : sin θ ≤ π - θ := by simpa using sin_le hm.le
  have hnear {x : ℝ} (hx : 0 < x) (hu : x ≤ π / 2) (he : sin x = sin θ) :
      (π / 2) ^ p * sin θ ^ p ≤ x ^ p := by
    rw [← mul_rpow pi_div_two_pos.le hn.le]
    apply rpow_le_rpow_of_nonpos hx _ hp
    rw [← he]
    have h := mul_le_sin hx.le hu
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
    linarith
  unfold poles
  constructor
  · rcases le_total θ (π / 2) with ht | ht
    · exact le_add_of_le_of_nonneg (hnear hθ.1 ht rfl) (rpow_nonneg hm.le _)
    · exact le_add_of_nonneg_of_le (rpow_nonneg hθ.1.le _)
        (hnear hm (by linarith) (sin_pi_sub θ))
  · rw [two_mul]
    exact add_le_add (rpow_le_rpow_of_nonpos hn (sin_le hθ.1.le) hp)
      (rpow_le_rpow_of_nonpos hn hd hp)

/-- The even representative has the prescribed singularity at both poles. -/
theorem symm_sin_bounds (hs : 0 ≤ s) (h : TwoSided s b A B) (hθ : θ ∈ Ioo 0 π) :
    A / 2 * (π / 2) ^ (-2 - 2 * s) * sin θ ^ (-2 - 2 * s) ≤ symm b (cos θ) ∧
    symm b (cos θ) ≤ B * π ^ (2 + 2 * s) * sin θ ^ (-2 - 2 * s) := by
  have he := symm_theta hs h hθ
  have hp := poles_bounds (show -2 - 2 * s ≤ 0 by linarith) hθ
  have hB := h.2.1
  rw [mul_assoc (A / 2)]
  refine ⟨(mul_le_mul_of_nonneg_left hp.1 (half_pos h.1).le).trans he.1, he.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ B / 2 * π ^ (2 + 2 * s) by
    positivity)).trans_eq (by ring)

/-- The Jacobian cancels one inverse power and the apportionment removes the second pole. -/
theorem b22_theta (hs : 0 ≤ s) (h : TwoSided s b A B) (hθ : θ ∈ Ioo 0 π) :
    A / 2 * (π / 2) ^ (-2 - 2 * s) * profile s θ ≤ b22 s b (cos θ) * sin θ ∧
    b22 s b (cos θ) * sin θ ≤
      (2 * B * π ^ (2 + 2 * s) / (π / 2) ^ (-1 - 2 * s)) * profile s θ := by
  have he := symm_sin_bounds hs h hθ
  have hp := poles_bounds (show -1 - 2 * s ≤ 0 by linarith) hθ
  have hn := sin_pos_of_mem_Ioo hθ
  have hm := profile_pos s hθ.1
  have hd := add_pos hm (profile_pos s (sub_pos.mpr hθ.2))
  have hid : sin θ ^ (-2 - 2 * s) * sin θ = sin θ ^ (-1 - 2 * s) := by
    rw [← rpow_add_one hn.ne', show -2 - 2 * s + 1 = -1 - 2 * s by ring]
  have hl := mul_le_mul_of_nonneg_right he.1 hn.le
  have hu := mul_le_mul_of_nonneg_right he.2 hn.le
  rw [mul_assoc, hid] at hl
  rw [mul_assoc, hid] at hu
  have hA := h.1
  have hB := h.2.1
  let L := A / 2 * (π / 2) ^ (-2 - 2 * s)
  let U := B * π ^ (2 + 2 * s)
  let D := (π / 2) ^ (-1 - 2 * s)
  have hD : 0 < D := by unfold D; positivity
  have hlow : L * poles (-1 - 2 * s) θ ≤ 2 * (symm b (cos θ) * sin θ) := by
    refine (mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ L by unfold L; positivity)).trans ?_
    unfold L
    linarith only [hl]
  have hupp : 2 * (symm b (cos θ) * sin θ) ≤ (2 * U / D) * poles (-1 - 2 * s) θ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ 2 * U / D by
      unfold U; positivity))
    change _ ≤ 2 * U / D * (D * _)
    rw [← mul_assoc (2 * U / D) D, div_mul_cancel₀ _ hD.ne']
    unfold U
    linarith only [hu]
  rw [b22_cos s b hθ, div_mul_eq_mul_div (2 * symm b (cos θ) * profile s θ),
    le_div_iff₀ hd, div_le_iff₀ hd]
  change L * profile s θ * poles (-1 - 2 * s) θ ≤ _ ∧
    _ ≤ (2 * B * π ^ (2 + 2 * s) / D) * profile s θ * poles (-1 - 2 * s) θ
  rw [mul_assoc 2 B]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hlow hm.le]
  · change _ ≤ 2 * U / D * profile s θ * poles (-1 - 2 * s) θ
    linarith only [mul_le_mul_of_nonneg_right hupp hm.le]

end Fisher.Representative
