-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerPairs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner


/-- All pairs are retained for γ ≥ -2. -/
def cutoff (k γ : ℝ) := if -2 ≤ γ then 0 else 1/(4*k)

def lowerPower (k γ : ℝ) := k - 2 + max 0 (1+γ/2)

def topPower (k γ : ℝ) := k + γ/2

def radialCoeff (k γ : ℝ) :=
  if -2 ≤ γ then (2 * expansion k) ^ (1+γ/2) else (1/(4*k)) ^ (γ+2)

def drag (k γ : ℝ) := α k / 64 * min ((1/4:ℝ)^(γ/2)) ((4:ℝ)^(γ/2))

lemma drag_pos {k γ : ℝ} (hk : 1 < k) : 0 < drag k γ := by
  have := α_pos hk
  unfold drag
  positivity

lemma radialCoeff_pos {k γ : ℝ} (hk : 1 < k) : 0 < radialCoeff k γ := by
  have := expansion_pos hk
  have hk' : 0 < k := by linarith
  unfold radialCoeff
  split <;> positivity

lemma power_gap {k γ : ℝ} (hg : -4 < γ) : lowerPower k γ < topPower k γ := by
  unfold lowerPower topPower
  rcases le_total 0 (1+γ/2) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma cutoff_le {k γ : ℝ} (hk : 1 < k) : cutoff k γ ≤ 1 := by
  unfold cutoff
  split
  · norm_num
  · exact div_le_self (by norm_num) (by linarith)

lemma radial_upper {k γ : ℝ} (hk : 1 < k) (v w : V) (hr : ratio k * s w ≤ s v)
    (hout : cutoff k γ ≤ ‖v-w‖) :
    ‖v-w‖ ^ γ * ‖v-w‖ ^ 2 ≤ radialCoeff k γ * s v ^ (max 0 (1+γ/2)) := by
  have he := expansion_pos hk
  have hv := s_pos v
  have hk' : 0 < k := by linarith
  by_cases hz : ‖v-w‖ = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (radialCoeff_pos hk).le (Real.rpow_pos_of_pos hv _).le
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  rw [← Real.rpow_two, ← Real.rpow_add hp]
  unfold radialCoeff
  split
  next hg =>
    rw [max_eq_right (show 0 ≤ 1+γ/2 by linarith),
      ← Real.mul_rpow (by positivity) hv.le,
      show γ+2 = 2*(1+γ/2) by ring, Real.rpow_mul hp.le, Real.rpow_two]
    apply Real.rpow_le_rpow (sq_nonneg _) _ (by linarith)
    linarith [dist_sq_upper v w, comparable_sum hk hr]
  next hg =>
    rw [max_eq_left (show 1+γ/2 ≤ 0 by linarith), Real.rpow_zero, mul_one]
    rw [cutoff, ite_eq_right hg] at hout
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hout (by linarith)

lemma radial_lower {γ : ℝ} (v w : V) (hc : s w ≤ 1/16 * s v) :
    min ((1/4:ℝ)^(γ/2)) ((4:ℝ)^(γ/2)) * s v ^ (γ/2) ≤ ‖v-w‖ ^ γ := by
  obtain ⟨hl,hu,hp⟩ := cold_dist v w hc
  have hv := s_pos v
  have he : ‖v-w‖ ^ γ = (‖v-w‖ ^ 2) ^ (γ/2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show 2*(γ/2) = γ by ring]
  rw [he]
  rcases le_total 0 (γ/2) with h | h
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hv _).le).trans ?_
    rw [← Real.mul_rpow (by norm_num) hv.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) h
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hv _).le).trans ?_
    rw [← Real.mul_rpow (by norm_num) hv.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hu h


/-- The collision rate with the near region removed in the very soft range. -/
def far (μ : V → V → ℝ → Measure Sphere) (k γ : ℝ) (b : Kernel) (v w : V) :=
  if cutoff k γ ≤ ‖v-w‖ then ‖v-w‖ ^ γ * angular μ k b v w else 0

def growth (k γ : ℝ) := comparableCoeff k * radialCoeff k γ

lemma growth_pos {k γ : ℝ} (hk : 1 < k) : 0 < growth k γ :=
  mul_pos (comparableCoeff_pos hk) (radialCoeff_pos hk)

variable {μ : V → V → ℝ → Measure Sphere} {k γ : ℝ} {b : Kernel}

lemma far_upper (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : AngularData μ k b) (v w : V) :
    far μ k γ b v w ≤ B₂ b * (growth k γ * s v ^ lowerPower k γ * s w) := by
  have hv := s_pos v
  have hw := s_pos w
  have hp := growth_pos (γ := γ) hk
  have ha := α_pos hk
  unfold far
  split
  next hout =>
    have hh := mul_le_mul_of_nonneg_left (angular_bound hk hb hμ v w)
      (Real.rpow_nonneg (norm_nonneg (v-w)) γ)
    refine hh.trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hB.le
    by_cases hn : envelope k v w ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
    have hl : ratio k * s v ≤ s w := by
      by_contra! h
      exact hn ((asymmetric hk v w h.le).trans (by
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    have hr : ratio k * s w ≤ s v := by
      by_contra! h
      apply hn
      rw [envelope_comm]
      exact (asymmetric hk w v h.le).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hc := comparableCoeff_pos hk
    calc
      _ ≤ ‖v-w‖^γ * (comparableCoeff k * s v ^ (k-2) * s w * ‖v-w‖^2) :=
        mul_le_mul_of_nonneg_left (comparable hk v w hl hr) (by positivity)
      _ = comparableCoeff k * s v ^ (k-2) * s w * (‖v-w‖^γ * ‖v-w‖^2) := by ring
      _ ≤ comparableCoeff k * s v ^ (k-2) * s w *
          (radialCoeff k γ * s v ^ (max 0 (1+γ/2))) :=
        mul_le_mul_of_nonneg_left (radial_upper hk v w hr hout) (by positivity)
      _ = _ := by rw [growth, lowerPower, Real.rpow_add hv]; ring
  next => positivity

lemma far_cold (hk : 1 < k) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : AngularData μ k b) (v w : V) (hr : s w ≤ ratio k * s v) :
    far μ k γ b v w ≤ B₂ b * (-(8 * drag k γ) * s v ^ topPower k γ) := by
  have hv := s_pos v
  have ha := α_pos hk
  have hc := hr.trans (mul_le_mul_of_nonneg_right (ratio_le k) hv.le)
  have hout := (cutoff_le (γ := γ) hk).trans (cold_dist v w hc).2.2
  rw [far, ite_eq_left hout]
  have hh := (angular_bound hk hb hμ v w).trans
    (mul_le_mul_of_nonneg_left (asymmetric hk v w hr) hB.le)
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (norm_nonneg _) γ)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hB.le
  refine (mul_le_mul_of_nonpos_right (radial_lower (γ := γ) v w hc)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))).trans ?_
  rw [drag, topPower, Real.rpow_add hv]
  exact le_of_eq (by ring)


def farCoeff (k γ : ℝ) :=
  growth k γ + 8 * drag k γ * (8 / ratio k) ^ (topPower k γ - lowerPower k γ)

lemma growth_le_farCoeff (hk : 1 < k) : growth k γ ≤ farCoeff k γ := by
  have := drag_pos (γ := γ) hk
  have := ratio_pos hk
  unfold farCoeff
  exact le_add_of_nonneg_right (by positivity)

lemma farCoeff_pos (hk : 1 < k) : 0 < farCoeff k γ :=
  (growth_pos hk).trans_le (growth_le_farCoeff hk)

/-- The affine cold weight has integral four under the normalized density.
For high-energy first particles its positive part is supported on asymmetric
pairs. This form avoids a separate estimate of the cold ball's mass. -/
theorem far_pointwise (hk : 1 < k) (hg : -4 < γ) (hb : AngularKernel b) (hB : 0 < B₂ b)
    (hμ : AngularData μ k b) (v w : V) :
    far μ k γ b v w ≤ B₂ b * (farCoeff k γ * s v ^ lowerPower k γ * s w -
      drag k γ * s v ^ topPower k γ * (8 - s w)) := by
  have hv := s_pos v
  have hw := s_pos w
  have hd := drag_pos (γ := γ) hk
  have hρ := ratio_pos hk
  have hC := farCoeff_pos (γ := γ) hk
  by_cases hr : s w ≤ ratio k * s v
  · refine (far_cold hk hb hB hμ v w hr).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    linarith [show 0 ≤ farCoeff k γ * s v ^ lowerPower k γ * s w by positivity,
      show 0 ≤ drag k γ * s v ^ topPower k γ * s w by positivity]
  refine (far_upper hk hb hB hμ v w).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  by_cases hc : 8 ≤ s w
  · have h₀ : drag k γ * s v ^ topPower k γ * (8 - s w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (growth_le_farCoeff (γ := γ) hk) (Real.rpow_pos_of_pos hv (lowerPower k γ)).le) hw.le
    linarith
  have ht : s v ≤ 8 / ratio k := (le_div_iff₀ hρ).mpr (by linarith)
  have hh : s v ^ topPower k γ ≤
      (8 / ratio k) ^ (topPower k γ - lowerPower k γ) * s v ^ lowerPower k γ := by
    have h₁ := Real.rpow_le_rpow hv.le ht (sub_nonneg.mpr (power_gap (k := k) hg).le)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos hv (lowerPower k γ)).le
    rwa [← Real.rpow_add hv, sub_add_cancel] at h₂
  have h₃ : drag k γ * s v ^ topPower k γ * (8 - s w) ≤
      drag k γ * ((8 / ratio k) ^ (topPower k γ - lowerPower k γ) * s v ^ lowerPower k γ) *
        (8 * s w) := by
    gcongr
    · linarith
    · linarith [one_le_s w]
  unfold farCoeff
  linarith

end Fisher.Povzner
