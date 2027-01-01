-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Fisher.Decay

/-- The scalar power versus exponential comparison, in the form used for moments
and for absorbing a linear prefactor in time. -/
def PowerExp : Prop :=
  ∀ {q a β r : ℝ}, 0 < q → 0 < a → 0 < β → 0 ≤ r →
    r ^ q ≤ (q / (Real.exp 1 * a * β)) ^ (q / β) * Real.exp (a * r ^ β)

/-- Integrated Bernoulli estimates with the same dissipation constant for every
admissible exponent. Only positive times occur in the integration domain. -/
structure BernoulliFamily (s γ κ : ℝ) (M : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop where
  positive : ∀ θ ∈ Ioc 0 s, ∀ τ > 0, 0 < M ((2 - γ) / θ) τ
  measurable : ∀ θ ∈ Ioc 0 s,
    Measurable (fun τ : Ioi (0 : ℝ) => M ((2 - γ) / θ) τ)
  integrable : ∀ θ ∈ Ioc 0 s, ∀ t > 0,
    IntegrableOn (fun τ => M ((2 - γ) / θ) τ ^ (-θ)) (Ioc 0 t)
  estimate : ∀ θ ∈ Ioc 0 s, ∀ t > 0,
    y t ≤ (θ * κ * ∫ τ in Ioc 0 t, M ((2 - γ) / θ) τ ^ (-θ)) ^ (-1 / θ)

variable {s γ κ β a E₀ θ t : ℝ} {M : ℝ → ℝ → ℝ} {y E : ℝ → ℝ}

/-- A uniform moment bound on the whole integration interval yields a factor
linear in that bound after taking the negative power. -/
theorem BernoulliFamily.le_of_bound (h : BernoulliFamily s γ κ M y)
    (hκ : 0 < κ) (hθ : θ ∈ Ioc 0 s) (ht : 0 < t) {B : ℝ} (hB : 0 < B)
    (hM : ∀ τ ∈ Ioc 0 t, M ((2 - γ) / θ) τ ≤ B) :
    y t ≤ B * (1 / (θ * κ * t)) ^ (1 / θ) := by
  have hθ₀ := hθ.1
  have hI : B ^ (-θ) * t ≤ ∫ τ in Ioc 0 t, M ((2 - γ) / θ) τ ^ (-θ) := by
    have lower := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
      (fun τ hτ => Real.rpow_le_rpow_of_nonpos (h.positive θ hθ τ hτ.1)
        (hM τ hτ) (neg_nonpos.mpr hθ₀.le)) (h.integrable θ hθ t ht)
    rwa [Real.volume_real_Ioc_of_le ht.le, sub_zero] at lower
  apply (h.estimate θ hθ t ht).trans
  calc
    _ ≤ (θ * κ * (B ^ (-θ) * t)) ^ (-1 / θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hI (by positivity))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ₀.le)
    _ = B * (1 / (θ * κ * t)) ^ (1 / θ) := by
      rw [neg_div, Real.rpow_neg_eq_inv_rpow,
        show (θ * κ * (B ^ (-θ) * t))⁻¹ = B ^ θ * (1 / (θ * κ * t)) by
          rw [Real.rpow_neg hB.le]
          simp only [one_div, mul_inv_rev, inv_inv]
          ring,
        Real.mul_rpow (by positivity) (by positivity), one_div θ,
        Real.rpow_rpow_inv hB.le hθ₀.ne']

/-- Constant in the base obtained by using the full time interval. -/
def momentConstant (γ β a κ : ℝ) : ℝ :=
  ((2 - γ) / (Real.exp 1 * a * β)) ^ ((2 - γ) / β) / κ

theorem momentConstant_pos (hγ : γ < 2) (hβ : 0 < β) (ha : 0 < a) (hκ : 0 < κ) :
    0 < momentConstant γ β a κ := by
  unfold momentConstant
  have := sub_pos.mpr hγ
  positivity

private theorem combine_powers (hγ : γ < 2) (hβ : 0 < β) (ha : 0 < a)
    (hκ : 0 < κ) (hθ : 0 < θ) (ht : 0 < t) :
    ((2 - γ) / θ / (Real.exp 1 * a * β)) ^ ((2 - γ) / θ / β) *
      (1 / (θ * κ * t)) ^ (1 / θ) =
    (momentConstant γ β a κ / (θ ^ (1 + (2 - γ) / β) * t)) ^ (1 / θ) := by
  have hd := sub_pos.mpr hγ
  rw [show (2 - γ) / θ / β = (2 - γ) / β * (1 / θ) by ring,
    Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  unfold momentConstant
  rw [show (2 - γ) / θ / (Real.exp 1 * a * β) =
        (2 - γ) / (Real.exp 1 * a * β) / θ by ring,
    Real.div_rpow (by positivity) hθ.le, Real.rpow_add hθ, Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The pointwise moment comparison and the linear exponential envelope reduce
the time-integrated inequality to a scalar family for every positive time. -/
theorem BernoulliFamily.le_of_envelope (h : BernoulliFamily s γ κ M y)
    (hγ : γ < 2) (hβ : 0 < β) (ha : 0 < a) (hκ : 0 < κ) (hE₀ : 0 < E₀)
    (hM : ∀ q > 0, ∀ τ > 0, M q τ ≤
      (q / (Real.exp 1 * a * β)) ^ (q / β) * E τ)
    (hE : ∀ τ > 0, E τ ≤ E₀ * (1 + τ))
    (hθ : θ ∈ Ioc 0 s) (ht : 0 < t) :
    y t ≤ E₀ * (1 + t) *
      (momentConstant γ β a κ / (θ ^ (1 + (2 - γ) / β) * t)) ^ (1 / θ) := by
  have hθ₀ := hθ.1
  have hq := div_pos (sub_pos.mpr hγ) hθ₀
  rw [← combine_powers hγ hβ ha hκ hθ₀ ht, ← mul_assoc, mul_comm (E₀ * (1 + t))]
  apply h.le_of_bound hκ hθ ht (by positivity)
  intro τ hτ
  exact (hM _ hq τ hτ.1).trans (mul_le_mul_of_nonneg_left
    ((hE τ hτ.1).trans (mul_le_mul_of_nonneg_left (add_le_add_right hτ.2 _) hE₀.le))
    (by positivity))

section Optimization

variable {A p D z : ℝ}

/-- The exponent making the base in the scalar estimate exactly exp(-1). -/
def thetaChoice (A p t : ℝ) : ℝ := (Real.exp 1 * A / t) ^ p⁻¹

/-- The coefficient of the stretched power in the exponential before absorption. -/
def rate (A p : ℝ) : ℝ := ((Real.exp 1 * A) ^ p⁻¹)⁻¹

theorem rate_pos (hA : 0 < A) (p : ℝ) : 0 < rate A p := by
  unfold rate
  positivity

theorem thetaChoice_pos (hA : 0 < A) (p : ℝ) (ht : 0 < t) :
    0 < thetaChoice A p t := by
  unfold thetaChoice
  positivity

theorem thetaChoice_le_iff (hA : 0 < A) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    thetaChoice A p t ≤ s ↔ Real.exp 1 * A * s ^ (-p) ≤ t := by
  rw [thetaChoice, Real.rpow_inv_le_iff_of_pos (by positivity) hs.le hp,
    Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_iff₀ ht,
    div_le_iff₀ (Real.rpow_pos_of_pos hs _), mul_comm (s ^ p)]

theorem thetaChoice_pow (hA : 0 < A) (hp : 0 < p) (ht : 0 < t) :
    thetaChoice A p t ^ p = Real.exp 1 * A / t :=
  Real.rpow_inv_rpow (by positivity) hp.ne'

theorem one_div_thetaChoice (hA : 0 < A) (p : ℝ) (ht : 0 < t) :
    1 / thetaChoice A p t = rate A p * t ^ p⁻¹ := by
  rw [thetaChoice, rate, Real.div_rpow (by positivity) ht.le, one_div,
    inv_div, div_eq_inv_mul]

theorem base_at_thetaChoice (hA : 0 < A) (hp : 0 < p) (ht : 0 < t) :
    A / (thetaChoice A p t ^ p * t) = Real.exp (-1) := by
  rw [thetaChoice_pow hA hp ht, div_mul_cancel₀ _ ht.ne', Real.exp_neg,
    mul_comm (Real.exp 1), ← div_div, div_self hA.ne', one_div]

/-- Exact evaluation of the scalar power at the selected exponent. -/
theorem power_at_thetaChoice (hA : 0 < A) (hp : 0 < p) (ht : 0 < t) :
    (A / (thetaChoice A p t ^ p * t)) ^ (1 / thetaChoice A p t) =
      Real.exp (-(rate A p * t ^ p⁻¹)) := by
  rw [base_at_thetaChoice hA hp ht, one_div_thetaChoice hA p ht,
    ← Real.exp_mul, neg_one_mul]

/-- The loss from using the endpoint of the admissible range at early times. -/
def endpointFactor (A p s : ℝ) : ℝ :=
  max 1 ((A / s ^ p) ^ (1 / s) * Real.exp (1 / s))

theorem endpointFactor_pos (A p s : ℝ) : 0 < endpointFactor A p s :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Select the exponent with base exp(-1) when admissible, and the endpoint
otherwise. The latter case costs a constant independent of time and amplitude. -/
theorem optimize (hA : 0 < A) (hp : 0 < p) (hs : 0 < s) (ht : 1 ≤ t) (hD : 0 ≤ D)
    (h : ∀ θ ∈ Ioc 0 s, z ≤ D * (A / (θ ^ p * t)) ^ (1 / θ)) :
    z ≤ D * (endpointFactor A p s * Real.exp (-(rate A p * t ^ p⁻¹))) := by
  have ht₀ := zero_lt_one.trans_le ht
  by_cases hadm : thetaChoice A p t ≤ s
  · have hopt := h _ ⟨thetaChoice_pos hA p ht₀, hadm⟩
    rw [power_at_thetaChoice hA hp ht₀] at hopt
    exact hopt.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)) hD)
  · have hrecip := one_div_le_one_div_of_le hs (le_of_not_ge hadm)
    rw [one_div_thetaChoice hA p ht₀] at hrecip
    have hexp : 1 ≤ Real.exp (1 / s) * Real.exp (-(rate A p * t ^ p⁻¹)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg]
      exact sub_nonneg.mpr hrecip
    apply (h s ⟨hs, le_rfl⟩).trans
    apply mul_le_mul_of_nonneg_left _ hD
    calc
      _ ≤ (A / s ^ p) ^ (1 / s) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact div_le_div_of_nonneg_left hA.le (by positivity)
          (le_mul_of_one_le_right (by positivity) ht)
      _ ≤ (A / s ^ p) ^ (1 / s) * (Real.exp (1 / s) *
            Real.exp (-(rate A p * t ^ p⁻¹))) :=
        le_mul_of_one_le_right (by positivity) hexp
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The actual constrained minimum of the scalar power. In the interior the
minimizer makes the base exp(-p), while the comparison above uses exp(-1). -/
theorem optimal_theta (hA : 0 < A) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    let u := min s ((Real.exp p * A / t) ^ p⁻¹)
    u ∈ Ioc 0 s ∧ IsMinOn (fun θ : ℝ => (A / (θ ^ p * t)) ^ (1 / θ)) (Ioc 0 s) u := by
  let r := (Real.exp p * A / t) ^ p⁻¹
  let u := min s r
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 < u := lt_min hs hr
  refine ⟨⟨hu, min_le_left s r⟩, isMinOn_iff.mpr ?_⟩
  intro θ hθ
  have hθ₀ := hθ.1
  let L (x : ℝ) := Real.log (A / (x ^ p * t))
  have hLr : L r = -p := by
    unfold L r
    rw [Real.rpow_inv_rpow (by positivity) hp.ne', div_mul_cancel₀ _ ht.ne',
      mul_comm (Real.exp p), ← div_div, div_self hA.ne', one_div,
      Real.log_inv, Real.log_exp]
  have hsign : (L u + p) * (θ / u - 1) ≤ 0 := by
    rcases le_total r s with hrs | hsr
    · rw [show u = r from min_eq_right hrs, hLr, neg_add_cancel, zero_mul]
    · have hL : L r ≤ L u :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hA.le (by positivity)
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hu.le (min_le_right s r) hp.le) ht.le))
      have hθu : θ ≤ u := le_min hθ.2 (hθ.2.trans hsr)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hLr, hL])
        (sub_nonpos.mpr ((div_le_one hu).mpr hθu))
  have hdiff : L θ = L u - p * Real.log (θ / u) := by
    unfold L
    rw [Real.log_div hA.ne' (by positivity), Real.log_div hA.ne' (by positivity),
      Real.log_div hθ₀.ne' hu.ne', Real.log_mul (by positivity) ht.ne',
      Real.log_mul (by positivity) ht.ne', Real.log_rpow hθ₀, Real.log_rpow hu]
    ring
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hθ₀ hu)) hp.le
  change (A / (u ^ p * t)) ^ (1 / u) ≤ (A / (θ ^ p * t)) ^ (1 / θ)
  rw [Real.rpow_def_of_pos (by positivity : 0 < A / (u ^ p * t)),
    Real.rpow_def_of_pos (by positivity : 0 < A / (θ ^ p * t)), Real.exp_le_exp]
  change L u * (1 / u) ≤ L θ * (1 / θ)
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, le_div_iff₀ hθ₀,
    div_mul_eq_mul_div, mul_div_assoc, hdiff]
  linarith only [hsign, hlog]

end Optimization

/-- Absorb the time prefactor at the cost of half the exponential rate. -/
theorem absorb_linear (hpow : PowerExp) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (ht : 1 ≤ t) :
    (1 + t) * Real.exp (-(c * t ^ δ)) ≤
      (2 * (1 / (Real.exp 1 * (c / 2) * δ)) ^ (1 / δ)) *
        Real.exp (-(c / 2 * t ^ δ)) := by
  have h := hpow zero_lt_one (half_pos hc) hδ (zero_le_one.trans ht)
  rw [Real.rpow_one] at h
  calc
    _ ≤ (2 * t) * Real.exp (-(c * t ^ δ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht]) (Real.exp_pos _).le
    _ ≤ (2 * ((1 / (Real.exp 1 * (c / 2) * δ)) ^ (1 / δ) *
          Real.exp (c / 2 * t ^ δ))) * Real.exp (-(c * t ^ δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add,
        show c / 2 * t ^ δ + -(c * t ^ δ) = -(c / 2 * t ^ δ) by ring]

/-- The multiplicative constant separates the endpoint loss from absorption. -/
def prefactor (A p s : ℝ) : ℝ :=
  endpointFactor A p s * (2 * (1 / (Real.exp 1 * (rate A p / 2) * p⁻¹)) ^ (1 / p⁻¹))

theorem prefactor_pos {A p : ℝ} (hA : 0 < A) (hp : 0 < p) (s : ℝ) :
    0 < prefactor A p s := by
  unfold prefactor
  have := rate_pos hA p
  have := endpointFactor_pos A p s
  positivity

/-- Uniform stretched-exponential decay from the scalar power family. -/
theorem scalar_decay (hpow : PowerExp) {A p : ℝ} (hA : 0 < A) (hp : 0 < p)
    (hs : 0 < s) (hE₀ : 0 ≤ E₀) (ht : 1 ≤ t)
    (h : ∀ θ ∈ Ioc 0 s, y t ≤ E₀ * (1 + t) * (A / (θ ^ p * t)) ^ (1 / θ)) :
    y t ≤ prefactor A p s * E₀ * Real.exp (-(rate A p / 2 * t ^ p⁻¹)) := by
  have ht₀ := zero_lt_one.trans_le ht
  apply (optimize hA hp hs ht (by positivity) h).trans
  calc
    _ = (endpointFactor A p s * E₀) * ((1 + t) * Real.exp (-(rate A p * t ^ p⁻¹))) := by
      ring
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left
        (absorb_linear hpow (rate_pos hA p) (inv_pos.mpr hp) ht)
        (mul_nonneg (endpointFactor_pos A p s).le hE₀)
      refine hmul.trans_eq ?_
      unfold prefactor
      ring

theorem exponent_eq (γ : ℝ) (hβ : 0 < β) :
    (1 + (2 - γ) / β)⁻¹ = β / (β + 2 - γ) := by
  rw [add_sub_assoc, ← inv_div (β + (2 - γ)) β, add_div, div_self hβ.ne']

/-- Stretched-exponential comparison for an integrated Bernoulli family.
The constants are fixed before the time profiles, envelope size and time. -/
theorem stretched_decay (hpow : PowerExp) (hs : 0 < s) (hγ : γ < 2)
    (hβ : 0 < β) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ C > 0, ∃ c > 0, ∀ (M : ℝ → ℝ → ℝ) (E y : ℝ → ℝ) (E₀ : ℝ),
      0 < E₀ → BernoulliFamily s γ κ M y →
      (∀ q > 0, ∀ τ > 0, M q τ ≤ (q / (Real.exp 1 * a * β)) ^ (q / β) * E τ) →
      (∀ τ > 0, E τ ≤ E₀ * (1 + τ)) →
      ∀ t ≥ 1, y t ≤ C * E₀ * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  have hA := momentConstant_pos hγ hβ ha hκ
  have hp := add_pos zero_lt_one (div_pos (sub_pos.mpr hγ) hβ)
  refine ⟨_, prefactor_pos hA hp s, _, half_pos (rate_pos hA (1 + (2 - γ) / β)), ?_⟩
  intro M E y E₀ hE₀ h hM hE t ht
  rw [neg_mul, ← exponent_eq γ hβ]
  exact scalar_decay hpow hA hp hs hE₀.le ht (fun _ hθ =>
    h.le_of_envelope hγ hβ ha hκ hE₀ hM hE hθ (zero_lt_one.trans_le ht))

section Moments

variable {q B : ℝ} {f : Density}

/-- The exponential moment controls every positive polynomial moment, including
integrability of its defining function. -/
theorem moment_of_expMoment (hpow : PowerExp) (hq : 0 < q) (ha : 0 < a) (hβ : 0 < β)
    (hf : Normalized f) (hi : Integrable (fun v => Real.exp (a * bracket v ^ β) * f v)) :
    Integrable (fun v => ‖v‖ ^ q * f v) ∧
    moment q f ≤ (q / (Real.exp 1 * a * β)) ^ (q / β) * expMoment β a f := by
  let K := (q / (Real.exp 1 * a * β)) ^ (q / β)
  have hmass : Integrable f := Integrable.of_integral_ne_zero (by rw [hf.mass]; norm_num)
  have hle : ∀ᵐ v, ‖v‖ ^ q * f v ≤ K * (Real.exp (a * bracket v ^ β) * f v) := by
    filter_upwards [hf.nonneg] with v hv
    have hbr : ‖v‖ ≤ bracket v :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (norm_nonneg v) hbr hq.le).trans
        (hpow hq ha hβ ((norm_nonneg v).trans hbr))) hv
  have hqi : Integrable (fun v => ‖v‖ ^ q * f v) := by
    apply (hi.const_mul K).mono_nonneg _ _ hle
    · exact ((measurable_id.norm.pow_const q).aestronglyMeasurable).mul
        hmass.aestronglyMeasurable
    · filter_upwards [hf.nonneg] with v hv
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hv
  refine ⟨hqi, ?_⟩
  unfold moment expMoment
  rw [← integral_const_mul]
  exact integral_mono_ae hqi (hi.const_mul K) hle

/-- A fourth-moment bound prevents small positive moments from degenerating.
The same lower bound works at all orders, including orders below two. -/
theorem moment_lower_of_fourth (hq : 0 < q) (hf : Normalized f) (hB : 0 < B)
    (hqi : Integrable (fun v => ‖v‖ ^ q * f v))
    (h4i : Integrable (fun v => ‖v‖ ^ (4 : ℝ) * f v)) (h4 : moment 4 f ≤ B) :
    1 / B ≤ moment q f := by
  have hmass : Integrable f := Integrable.of_integral_ne_zero (by rw [hf.mass]; norm_num)
  have h2i : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (by rw [hf.energy]; norm_num)
  have hpoint (v : V) : ‖v‖ ^ 2 ≤ 1 + B * ‖v‖ ^ q + B⁻¹ * ‖v‖ ^ (4 : ℝ) := by
    by_cases hv : ‖v‖ ≤ 1
    · have hsq := pow_le_one₀ (norm_nonneg v) hv (n := 2)
      exact hsq.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    by_cases hsmall : ‖v‖ ^ 2 ≤ B
    · have hmul := le_mul_of_one_le_right hB.le (Real.one_le_rpow (le_of_not_ge hv) hq.le)
      exact (hsmall.trans hmul).trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_add_of_nonneg_right (by positivity)))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [← div_eq_inv_mul, le_div_iff₀ hB, Real.rpow_ofNat]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (sq_nonneg ‖v‖)).trans_eq
        (by ring)
  have hsum : Integrable (fun v => f v + B * (‖v‖ ^ q * f v)) :=
    hmass.add (hqi.const_mul B)
  have hle : (∫ v, ‖v‖ ^ 2 * f v) ≤
      ∫ v, (f v + B * (‖v‖ ^ q * f v)) + B⁻¹ * (‖v‖ ^ (4 : ℝ) * f v) := by
    apply integral_mono_ae h2i (hsum.add (h4i.const_mul B⁻¹))
    filter_upwards [hf.nonneg] with v hv
    simpa only [Pi.add_apply, add_mul, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (hpoint v) hv
  rw [hf.energy, integral_add hsum (h4i.const_mul B⁻¹),
    integral_add hmass (hqi.const_mul B), hf.mass, integral_const_mul, integral_const_mul] at hle
  have hlast : B⁻¹ * moment 4 f ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hB]
    exact h4
  rw [div_le_iff₀ hB, mul_comm]
  unfold moment at *
  linarith only [hle, hlast]

end Moments

namespace ExpEnvelope

variable {f : Flow}

theorem measurable_moment (h : ExpEnvelope f β a E₀) (q : ℝ) :
    Measurable (fun τ : Ioi (0 : ℝ) => moment q (f τ)) := by
  have hg : Measurable (fun z : Ioi (0 : ℝ) × V => ‖z.2‖ ^ q * f z.1 z.2) :=
    (measurable_snd.norm.pow_const q).mul h.measurable
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The common positive lower bound may depend on the time horizon. It is used
only for integrability and does not enter the decay constants. -/
theorem lower_on_interval (h : ExpEnvelope f β a E₀) (hpow : PowerExp)
    (ha : 0 < a) (hβ : 0 < β) (hE₀ : 0 < E₀) (ht : 0 < t) :
    ∃ b > 0, ∀ q > 0, ∀ τ ∈ Ioc 0 t, b ≤ moment q (f τ) := by
  let K := (4 / (Real.exp 1 * a * β)) ^ (4 / β)
  have hK : 0 < K := by unfold K; positivity
  let B := K * (E₀ * (1 + t))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 / B, by positivity, ?_⟩
  intro q hq τ hτ
  have hq' := moment_of_expMoment hpow hq ha hβ (h.normalized τ hτ.1) (h.integrable τ hτ.1)
  have h4 := moment_of_expMoment hpow (by norm_num : (0 : ℝ) < 4) ha hβ
    (h.normalized τ hτ.1) (h.integrable τ hτ.1)
  apply moment_lower_of_fourth hq (h.normalized τ hτ.1) hB hq'.1 h4.1
  exact h4.2.trans (mul_le_mul_of_nonneg_left ((h.bound τ hτ.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hτ.2 _) hE₀.le)) hK.le)

/-- For a normalized flow it suffices to supply the integrated estimates.
All regularity and positivity conditions on the moment profiles follow from
the exponential envelope. -/
theorem bernoulliFamily (h : ExpEnvelope f β a E₀) (hpow : PowerExp)
    (hγ : γ < 2) (ha : 0 < a) (hβ : 0 < β) (hE₀ : 0 < E₀)
    (hbern : ∀ θ ∈ Ioc 0 s, ∀ t > 0,
      y t ≤ (θ * κ * ∫ τ in Ioc 0 t, moment ((2 - γ) / θ) (f τ) ^ (-θ)) ^ (-1 / θ)) :
    BernoulliFamily s γ κ (fun q τ => moment q (f τ)) y := by
  refine ⟨?_, fun θ _ => h.measurable_moment ((2 - γ) / θ), ?_, hbern⟩
  · intro θ hθ τ hτ
    obtain ⟨b, hb, hlower⟩ := h.lower_on_interval hpow ha hβ hE₀ hτ
    exact hb.trans_le (hlower _ (div_pos (sub_pos.mpr hγ) hθ.1) τ ⟨hτ, le_rfl⟩)
  · intro θ hθ t ht
    obtain ⟨b, hb, hlower⟩ := h.lower_on_interval hpow ha hβ hE₀ ht
    let q := (2 - γ) / θ
    have hq : 0 < q := div_pos (sub_pos.mpr hγ) hθ.1
    have hm : Measurable (fun τ : Ioc 0 t => moment q (f τ)) :=
      (h.measurable_moment q).comp (measurable_inclusion Ioc_subset_Ioi_self)
    apply Integrable.mono_nonneg (integrableOn_const (C := b ^ (-θ)) measure_Ioc_lt_top.ne)
    · apply AEMeasurable.aestronglyMeasurable
      exact aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc (hm.pow_const (-θ))
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
        Real.rpow_nonneg (hb.le.trans (hlower q hq τ hτ)) _
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
        Real.rpow_le_rpow_of_nonpos hb (hlower q hq τ hτ) (neg_nonpos.mpr hθ.1.le)

end ExpEnvelope

/-- Stretched-exponential comparison for the velocity integrals of a normalized
flow. The two positive constants work simultaneously for all such flows, all
envelope sizes, all observables satisfying integrated Bernoulli and all t ≥ 1. -/
theorem stretched_decay_of_flow (hpow : PowerExp) (hs : 0 < s) (hγ : γ < 2)
    (hβ : 0 < β) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ C > 0, ∃ c > 0, ∀ (f : Flow) (y : ℝ → ℝ) (E₀ : ℝ),
      0 < E₀ → ExpEnvelope f β a E₀ →
      (∀ θ ∈ Ioc 0 s, ∀ t > 0, y t ≤
        (θ * κ * ∫ τ in Ioc 0 t, moment ((2 - γ) / θ) (f τ) ^ (-θ)) ^ (-1 / θ)) →
      ∀ t ≥ 1, y t ≤ C * E₀ * Real.exp (-c * t ^ (β / (β + 2 - γ))) := by
  obtain ⟨C, hC, c, hc, hdec⟩ := stretched_decay hpow hs hγ hβ ha hκ
  refine ⟨C, hC, c, hc, ?_⟩
  intro f y E₀ hE₀ h hbern
  apply hdec _ (fun τ => expMoment β a (f τ)) y E₀ hE₀
    (h.bernoulliFamily hpow hγ ha hβ hE₀ hbern) _ h.bound
  intro q hq τ hτ
  exact (moment_of_expMoment hpow hq ha hβ (h.normalized τ hτ) (h.integrable τ hτ)).2

end Fisher.Decay
