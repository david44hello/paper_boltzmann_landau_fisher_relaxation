-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Fisher.PairLimit

variable {a f g : Density} {B C : ℝ}

/-- The singular part of the Coulomb bound, restricted to the unit ball. -/
def localCoulomb : Density :=
  (Metric.ball (0 : V) 1).indicator fun x => ‖x‖⁻¹

lemma memLp_localCoulomb : MemLp localCoulomb (ENNReal.ofReal (3/2)) volume := by
  have hm : Measurable (fun x : V => ‖x‖⁻¹) := measurable_id.norm.inv
  rw [localCoulomb, memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet,
    ← integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by simp),
    ENNReal.toReal_ofReal (by norm_num)]
  have hd : Module.finrank ℝ V = 3 := by simp [V]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3/2) (by rw [hd]; norm_num)
    (by rw [hd]; norm_num) (.of_forall fun x => ?_) ?_
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), one_mul,
      Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  · exact (hm.norm.pow_const _).aestronglyMeasurable

/-- Hölder's estimate for the local Coulomb potential, uniform in the center. -/
theorem localCoulomb_bound (hg : MemLp g 3 volume) (v : V) :
    Integrable (fun w => localCoulomb (v - w) * g w) ∧
      (∫ w, ‖localCoulomb (v - w) * g w‖) ≤
        lpNorm localCoulomb (ENNReal.ofReal (3/2)) volume * lpNorm g 3 volume := by
  have hp : Real.HolderConjugate (3/2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have : ENNReal.HolderConjugate (ENNReal.ofReal (3/2)) 3 := by
    simpa only [ENNReal.ofReal_ofNat] using hp.ennrealOfReal
  have hsub := (volume : Measure V).measurePreserving_sub_left v
  have h := memLp_localCoulomb.comp_measurePreserving hsub
  have hi := h.integrable_mul hg
  refine ⟨hi, ?_⟩
  have he := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (3/2)) (q := 3) (r := 1)
    h.aestronglyMeasurable hg.aestronglyMeasurable
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top h.eLpNorm_ne_top hg.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul, eLpNorm_comp_measurePreserving
    memLp_localCoulomb.aestronglyMeasurable hsub] at ht
  change lpNorm ((localCoulomb ∘ fun w => v - w) * g) 1 volume ≤ _ at ht
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at ht
  exact ht

/-- Common majorant for the velocity kernels after angular integration. -/
def weight (z : V × V) : ℝ :=
  ‖z.1 - z.2‖⁻¹ + 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

lemma weight_nonneg (z : V × V) : 0 ≤ weight z := by
  unfold weight
  positivity

lemma weight_swap (z : V × V) : weight z.swap = weight z := by
  simp only [weight, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1]
  ring

lemma measurable_weight : Measurable weight := by
  unfold weight
  fun_prop

/-- The coefficient of the mass in the potential estimate for a normalized density. -/
def potentialBound (B : ℝ) : ℝ :=
  lpNorm localCoulomb (ENNReal.ofReal (3/2)) volume * B + 5

private lemma mass_int (hf : Normalized f) : Integrable f :=
  .of_integral_ne_zero (by rw [hf.mass]; norm_num)

private lemma energy_int (hf : Normalized f) : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
  .of_integral_ne_zero (by rw [hf.energy]; norm_num)

private lemma inv_le_localCoulomb (x : V) : ‖x‖⁻¹ ≤ localCoulomb x + 1 := by
  unfold localCoulomb
  by_cases h : x ∈ Metric.ball (0 : V) 1
  · rw [Set.indicator_of_mem h]
    exact le_add_of_nonneg_right zero_le_one
  · rw [Set.indicator_of_notMem h, zero_add]
    exact inv_le_one_of_one_le₀ (by simpa using h)

/-- A uniform potential estimate retaining the quadratic growth in the free variable.
The constant uses unit mass and kinetic energy three. -/
theorem potential_estimate (hg : Normalized g) (h₃ : MemLp g 3 volume)
    (hb : lpNorm g 3 volume ≤ B) (v : V) :
    Integrable (fun w => weight (v, w) * g w) ∧
      (∫ w, ‖weight (v, w) * g w‖) ≤ potentialBound B + ‖v‖ ^ 2 := by
  obtain ⟨hi, hle⟩ := localCoulomb_bound h₃ v
  have hm := (mass_int hg).const_mul (2 + ‖v‖ ^ 2)
  have he := energy_int hg
  have major := (hi.norm.add hm).add he
  have hdom : ∀ᵐ w, ‖weight (v, w) * g w‖ ≤
      ‖localCoulomb (v - w) * g w‖ + (2 + ‖v‖ ^ 2) * g w + ‖w‖ ^ 2 * g w := by
    filter_upwards [hg.nonneg] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _) hw)]
    have hr := mul_le_mul_of_nonneg_right (inv_le_localCoulomb (v - w)) hw
    simp only [weight]
    rw [Real.norm_eq_abs]
    linarith [le_abs_self (localCoulomb (v - w) * g w)]
  have hmeas : Measurable (fun w => weight (v, w)) :=
    measurable_weight.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun w => weight (v, w) * g w) :=
    major.mono' (hmeas.aestronglyMeasurable.mul h₃.aestronglyMeasurable) hdom
  refine ⟨hint, (integral_mono_ae hint.norm major hdom).trans ?_⟩
  rw [integral_add' (hi.norm.add hm) he, integral_add' hi.norm hm, integral_const_mul,
    hg.mass, hg.energy]
  unfold potentialBound
  linarith [hle.trans (mul_le_mul_of_nonneg_left hb lpNorm_nonneg)]

variable {K : V × V → ℝ}

/-- The velocity pair integrand, bilinear in the two density factors. -/
def pair (K : V × V → ℝ) (a g : Density) (z : V × V) : ℝ := K z * a z.1 * g z.2

lemma pair_measurable (hk : AEStronglyMeasurable K volume)
    (ha : Integrable a) (hg : Integrable g) :
    AEStronglyMeasurable (pair K a g) volume :=
  (hk.mul ha.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd

/-- Fubini estimate for a signed first factor. Only its mass and energy in absolute
value are needed, so it can be the difference of two densities. -/
theorem weight_estimate (ha : Integrable a) (ha₂ : Integrable (fun v => ‖v‖ ^ 2 * a v))
    (hg : Normalized g) (h₃ : MemLp g 3 volume) (hb : lpNorm g 3 volume ≤ B) :
    Integrable (pair weight a g) ∧
      (∫ z, ‖pair weight a g z‖) ≤
        potentialBound B * lpNorm a 1 volume + lpNorm (fun v => ‖v‖ ^ 2 * a v) 1 volume := by
  have hm := pair_measurable measurable_weight.aestronglyMeasurable ha (mass_int hg)
  have hsection (v : V) : (fun w => pair weight a g (v, w)) =
      fun w => a v * (weight (v, w) * g w) := by
    funext w
    unfold pair
    dsimp
    ring
  have hi (v : V) : Integrable (fun w => pair weight a g (v, w)) := by
    rw [hsection]
    exact (potential_estimate hg h₃ hb v).1.const_mul _
  have hdom (v : V) : (∫ w, ‖pair weight a g (v, w)‖) ≤
      potentialBound B * ‖a v‖ + ‖‖v‖ ^ 2 * a v‖ := by
    change (∫ w, ‖(fun w => pair weight a g (v, w)) w‖) ≤ _
    rw [hsection]
    simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    rw [integral_const_mul]
    have h := (potential_estimate hg h₃ hb v).2
    simp only [norm_mul] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have hmajor := (ha.norm.const_mul (potentialBound B)).add ha₂.norm
  have houter : Integrable (fun v => ∫ w, ‖pair weight a g (v, w)‖) := by
    refine hmajor.mono' hm.norm.integral_prod_right' (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
    exact hdom v
  have hint : Integrable (pair weight a g) :=
    (integrable_prod_iff hm).mpr ⟨.of_forall hi, houter⟩
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hint.norm]
  refine (integral_mono houter hmajor hdom).trans_eq ?_
  rw [integral_add' (ha.norm.const_mul _) ha₂.norm, integral_const_mul,
    lpNorm_one_eq_integral_norm ha.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm ha₂.aestronglyMeasurable]

private lemma pair_le_weight {z : V × V} (hk : |K z| ≤ C * weight z) (a g : Density) :
    ‖pair K a g z‖ ≤ C * ‖pair weight a g z‖ := by
  simp only [pair, norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg z)]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) (abs_nonneg _)

/-- Absolute integrability of a collision pairing on the product of Lebesgue spaces. -/
theorem integrable_pair (hk : AEStronglyMeasurable K volume)
    (hbound : ∀ᵐ z, |K z| ≤ C * weight z) (hf : Normalized f) (h₃ : MemLp f 3 volume) :
    Integrable (fun z => K z * f z.1 * f z.2) := by
  have hi := (weight_estimate (mass_int hf) (energy_int hf) hf h₃ le_rfl).1
  exact (hi.norm.const_mul C).mono' (pair_measurable hk (mass_int hf) (mass_int hf))
    (hbound.mono fun _ h => pair_le_weight h f f)

/-- Quantitative continuity of the pair integrand in both density factors.
The kernel need not be symmetric. -/
theorem pair_difference_le (hC : 0 ≤ C) (hk : AEStronglyMeasurable K volume)
    (hbound : ∀ᵐ z, |K z| ≤ C * weight z)
    (hf : Normalized f) (hf₃ : MemLp f 3 volume) (hfB : lpNorm f 3 volume ≤ B)
    (hg : Normalized g) (hg₃ : MemLp g 3 volume) (hgB : lpNorm g 3 volume ≤ B) :
    (∫ z, ‖pair K g g z - pair K f f z‖) ≤
      2 * C * (potentialBound B * lpNorm (g - f) 1 volume +
        lpNorm (fun v => ‖v‖ ^ 2 * g v - ‖v‖ ^ 2 * f v) 1 volume) := by
  have ha := (mass_int hg).sub (mass_int hf)
  have ha₂ : Integrable (fun v => ‖v‖ ^ 2 * (g - f) v) := by
    simp only [Pi.sub_apply, mul_sub]
    exact (energy_int hg).sub (energy_int hf)
  obtain ⟨i, ti⟩ := weight_estimate ha ha₂ hg hg₃ hgB
  obtain ⟨j, tj⟩ := weight_estimate ha ha₂ hf hf₃ hfB
  have hkf : Integrable (pair K f f) := integrable_pair hk hbound hf hf₃
  have hkg : Integrable (pair K g g) := integrable_pair hk hbound hg hg₃
  have hd : Integrable (fun z => ‖pair K g g z - pair K f f z‖) := (hkg.sub hkf).norm
  have hs : Integrable (fun z : V × V => ‖pair weight (g - f) f z.swap‖) := j.swap.norm
  have hmajor := (i.norm.add hs).const_mul C
  refine (integral_mono_ae hd hmajor ?_).trans ?_
  · filter_upwards [hbound] with z hz
    have he : pair K g g z - pair K f f z =
        pair K (g - f) g z + pair K f (g - f) z := by
      simp only [pair, Pi.sub_apply]
      ring
    have hswap : pair weight f (g - f) z = pair weight (g - f) f z.swap := by
      simp only [pair, weight_swap, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [he, Pi.add_apply, mul_add, ← hswap]
    exact (norm_add_le _ _).trans
      (add_le_add (pair_le_weight hz _ _) (pair_le_weight hz _ _))
  · rw [integral_const_mul, integral_add' i.norm hs]
    have he : (∫ z : V × V, ‖pair weight (g - f) f z.swap‖) =
        ∫ z, ‖pair weight (g - f) f z‖ :=
      integral_prod_swap (fun z => ‖pair weight (g - f) f z‖)
    rw [he]
    refine (mul_le_mul_of_nonneg_left (add_le_add ti tj) hC).trans_eq ?_
    simp only [Pi.sub_apply, mul_sub]
    ring

variable {F : ℕ → Density} {Kₙ : ℕ → V × V → ℝ}

/-- An almost everywhere limit inherits the common kernel bound.
A finite initial segment may be discarded. -/
lemma kernel_limit
    (hk : ∀ᶠ n in atTop, AEStronglyMeasurable (Kₙ n) volume ∧
      ∀ᵐ z, |Kₙ n z| ≤ C * weight z)
    (ht : ∀ᵐ z, Tendsto (fun n => Kₙ n z) atTop (𝓝 (K z))) :
    AEStronglyMeasurable K volume ∧ ∀ᵐ z, |K z| ≤ C * weight z := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  have h (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  have hl : ∀ᵐ z, Tendsto (fun n => Kₙ (n + N) z) atTop (𝓝 (K z)) :=
    ht.mono fun _ hz => hz.comp (tendsto_add_atTop_nat N)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h n).1) hl, ?_⟩
  filter_upwards [hl, ae_all_iff.2 (fun n => (h n).2)] with z hz hz'
  exact le_of_tendsto hz.abs (.of_forall hz')

private lemma in_measure (hf : Normalized f) (hn : ∀ᶠ n in atTop, Normalized (F n))
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    TendstoInMeasure volume F atTop f := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have ht := ENNReal.tendsto_ofReal h₁
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn] with n h
  exact ofReal_lpNorm (memLp_one_iff_integrable.2 ((mass_int h).sub (mass_int hf)))

/-- The uniform cubic bound passes to the strong mass limit. -/
lemma l3_limit (hf : Normalized f)
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ B)
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    MemLp f 3 volume ∧ lpNorm f 3 volume ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  have h (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  have ht : TendstoInMeasure volume (fun n => F (n + N)) atTop f :=
    in_measure hf (.of_forall fun n => (h n).1) (h₁.comp (tendsto_add_atTop_nat N))
  have hb : eLpNorm f 3 volume ≤ ENNReal.ofReal B := by
    refine eLpNorm_le_of_tendstoInMeasure ?_ ht
      (fun n => (h n).2.1.aestronglyMeasurable)
    filter_upwards with n
    rw [← ofReal_lpNorm (h n).2.1]
    exact ENNReal.ofReal_le_ofReal (h n).2.2
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (hb.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have hB := lpNorm_nonneg.trans (h 0).2.2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB)

/-- Dominated convergence for the kernel at the fixed limiting density. -/
theorem fixed_density_tendsto (hf : Normalized f) (h₃ : MemLp f 3 volume)
    (hk : ∀ᶠ n in atTop, AEStronglyMeasurable (Kₙ n) volume ∧
      ∀ᵐ z, |Kₙ n z| ≤ C * weight z)
    (ht : ∀ᵐ z, Tendsto (fun n => Kₙ n z) atTop (𝓝 (K z))) :
    Tendsto (fun n => ∫ z, ‖pair (Kₙ n) f f z - pair K f f z‖) atTop (𝓝 0) := by
  obtain ⟨hm, hK⟩ := kernel_limit hk ht
  have hi : Integrable (pair K f f) := integrable_pair hm hK hf h₃
  have hw := (weight_estimate (mass_int hf) (energy_int hf) hf h₃ le_rfl).1
  have hd : Integrable (fun z => C * ‖pair weight f f z‖ + ‖pair K f f z‖) :=
    (hw.norm.const_mul C).add hi.norm
  have hzero : (∫ _z : V × V, (0 : ℝ)) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
  · filter_upwards [hk] with n hn
    have hi' : Integrable (pair (Kₙ n) f f) := integrable_pair hn.1 hn.2 hf h₃
    exact (hi'.sub hi).norm.aestronglyMeasurable
  · filter_upwards [hk] with n hn
    filter_upwards [hn.2] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add_left (pair_le_weight hz f f) _)
  · filter_upwards [ht] with z hz
    have h : Tendsto (fun n => pair (Kₙ n) f f z) atTop (𝓝 (pair K f f z)) :=
      (hz.mul_const _).mul_const _
    simpa using (h.sub_const (pair K f f z)).norm

/-- Strong convergence on the product space, with changing kernels and densities.
The kernel and density estimates need only hold for sufficiently large indices. -/
theorem tendsto_pair_L1 (hC : 0 ≤ C)
    (hk : ∀ᶠ n in atTop, AEStronglyMeasurable (Kₙ n) volume ∧
      ∀ᵐ z, |Kₙ n z| ≤ C * weight z)
    (ht : ∀ᵐ z, Tendsto (fun n => Kₙ n z) atTop (𝓝 (K z)))
    (hf : Normalized f)
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ B)
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => lpNorm (fun v => ‖v‖ ^ 2 * F n v - ‖v‖ ^ 2 * f v)
      1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ‖pair (Kₙ n) (F n) (F n) z - pair K f f z‖) atTop (𝓝 0) := by
  obtain ⟨hf₃, hfB⟩ := l3_limit hf hn h₁
  obtain ⟨hm, hK⟩ := kernel_limit hk ht
  have hi : Integrable (pair K f f) := integrable_pair hm hK hf hf₃
  have hfixed := fixed_density_tendsto hf hf₃ hk ht
  have hlim := (((h₁.const_mul (potentialBound B)).add h₂).const_mul (2 * C)).add hfixed
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hk, hn] with n hnK hnF
  obtain ⟨hg, hg₃, hgB⟩ := hnF
  have i : Integrable (pair (Kₙ n) (F n) (F n)) := integrable_pair hnK.1 hnK.2 hg hg₃
  have j : Integrable (pair (Kₙ n) f f) := integrable_pair hnK.1 hnK.2 hf hf₃
  have hnorm (z : V × V) : ‖pair (Kₙ n) (F n) (F n) z - pair K f f z‖ ≤
      ‖pair (Kₙ n) (F n) (F n) z - pair (Kₙ n) f f z‖ +
      ‖pair (Kₙ n) f f z - pair K f f z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine (integral_mono (i.sub hi).norm ((i.sub j).norm.add (j.sub hi).norm) hnorm).trans ?_
  rw [integral_add' (i.sub j).norm (j.sub hi).norm]
  exact add_le_add (pair_difference_le hC hnK.1 hnK.2 hf hf₃ hfB hg hg₃ hgB) le_rfl

/-- Equal kinetic energies upgrade strong mass convergence to strong convergence
of the energy densities. Along an almost everywhere convergent subsequence the
negative part of the difference is dominated by the limiting energy density. -/
theorem tendsto_energy_L1 (hf : Normalized f) (hn : ∀ᶠ n in atTop, Normalized (F n))
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun v => ‖v‖ ^ 2 * F n v - ‖v‖ ^ 2 * f v)
      1 volume) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, hk, hae⟩ := ((in_measure hf hn h₁).comp hu).exists_seq_tendsto_ae
  refine ⟨k, ?_⟩
  have hn' : ∀ᶠ n in atTop, Normalized (F (u (k n))) :=
    (hu.comp hk.tendsto_atTop).eventually hn
  let d (n : ℕ) (v : V) := ‖v‖ ^ 2 * F (u (k n)) v - ‖v‖ ^ 2 * f v
  have hi (n : ℕ) (h : Normalized (F (u (k n)))) : Integrable (d n) :=
    (energy_int h).sub (energy_int hf)
  have ht : Tendsto (fun n => ∫ v, ‖d n v‖ - d n v) atTop (𝓝 (∫ _v : V, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((energy_int hf).const_mul 2) ?_
    · filter_upwards [hn'] with n h
      exact ((hi n h).norm.sub (hi n h)).aestronglyMeasurable
    · filter_upwards [hn'] with n h
      filter_upwards [h.nonneg, hf.nonneg] with v hx hy
      have hx' := mul_nonneg (sq_nonneg ‖v‖) hx
      have hy' := mul_nonneg (sq_nonneg ‖v‖) hy
      simp only [Real.norm_eq_abs, d]
      rw [abs_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
      rcases le_total (‖v‖ ^ 2 * F (u (k n)) v) (‖v‖ ^ 2 * f v) with he | he
      · rw [abs_of_nonpos (sub_nonpos.mpr he)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr he)]
        linarith
    · filter_upwards [hae] with v hv
      have hv' : Tendsto (fun n => d n v) atTop (𝓝 0) := by
        rw [← sub_self (‖v‖ ^ 2 * f v)]
        exact (hv.const_mul (‖v‖ ^ 2)).sub_const _
      simpa using hv'.norm.sub hv'
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn'] with n h
  have hz : (∫ v, d n v) = 0 := by
    unfold d
    rw [integral_sub (energy_int h) (energy_int hf), h.energy, hf.energy, sub_self]
  change (∫ v, ‖d n v‖ - d n v) = lpNorm (d n) 1 volume
  rw [integral_sub (hi n h).norm (hi n h), hz, sub_zero,
    lpNorm_one_eq_integral_norm (hi n h).aestronglyMeasurable]

/-- Passage to the collision pairing at a fixed positive time. All integrals are
with respect to product Lebesgue measure. The limit density retains unit mass
and energy three by hypothesis. -/
theorem pairing_limit (hC : 0 ≤ C)
    (hk : ∀ᶠ n in atTop, AEStronglyMeasurable (Kₙ n) volume ∧
      ∀ᵐ z, |Kₙ n z| ≤ C * weight z)
    (ht : ∀ᵐ z, Tendsto (fun n => Kₙ n z) atTop (𝓝 (K z)))
    (hf : Normalized f)
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ B)
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Integrable (fun z => K z * f z.1 * f z.2) ∧
      (∀ᶠ n in atTop, Integrable (fun z => Kₙ n z * F n z.1 * F n z.2)) ∧
      Tendsto (fun n => ∫ z, Kₙ n z * F n z.1 * F n z.2)
        atTop (𝓝 (∫ z, K z * f z.1 * f z.2)) := by
  obtain ⟨hm, hK⟩ := kernel_limit hk ht
  have hi : Integrable (pair K f f) := integrable_pair hm hK hf (l3_limit hf hn h₁).1
  have hi' : ∀ᶠ n in atTop, Integrable (pair (Kₙ n) (F n) (F n)) := by
    filter_upwards [hk, hn] with n hk' h
    exact integrable_pair hk'.1 hk'.2 h.1 h.2.1
  have h₂ := tendsto_energy_L1 hf (hn.mono fun _ h => h.1) h₁
  refine ⟨hi, hi', tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pair_L1 hC hk ht hf hn h₁ h₂)
  filter_upwards [hi'] with n h
  change ‖(∫ z, pair (Kₙ n) (F n) (F n) z) - ∫ z, pair K f f z‖ ≤ _
  rw [← integral_sub h hi]
  exact norm_integral_le_integral_norm _

/-- With bounds at every index, all pair integrands are integrable and the
absolute integrals have a common bound linear in the kernel constant. In
particular this controls the contribution of a small additive perturbation. -/
theorem pairing_limit_bounded (hC : 0 ≤ C)
    (hk : ∀ n, Measurable (Kₙ n)) (hbound : ∀ n, ∀ᵐ z, |Kₙ n z| ≤ C * weight z)
    (ht : ∀ᵐ z, Tendsto (fun n => Kₙ n z) atTop (𝓝 (K z)))
    (hf : Normalized f) (hn : ∀ n, Normalized (F n))
    (h₃ : ∀ n, MemLp (F n) 3 volume) (hb : ∀ n, lpNorm (F n) 3 volume ≤ B)
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    (∀ n, Integrable (fun z => Kₙ n z * F n z.1 * F n z.2) ∧
      (∫ z, |Kₙ n z * F n z.1 * F n z.2|) ≤ C * (potentialBound B + 3)) ∧
    Integrable (fun z => K z * f z.1 * f z.2) ∧
    Tendsto (fun n => ∫ z, Kₙ n z * F n z.1 * F n z.2)
      atTop (𝓝 (∫ z, K z * f z.1 * f z.2)) := by
  obtain ⟨hi, _, hlim⟩ := pairing_limit hC
    (.of_forall fun n => ⟨(hk n).aestronglyMeasurable, hbound n⟩) ht hf
    (.of_forall fun n => ⟨hn n, h₃ n, hb n⟩) h₁
  refine ⟨fun n => ?_, hi, hlim⟩
  have h := hn n
  have i : Integrable (pair (Kₙ n) (F n) (F n)) :=
    integrable_pair (hk n).aestronglyMeasurable (hbound n) h (h₃ n)
  obtain ⟨j, hj⟩ := weight_estimate (mass_int h) (energy_int h) h (h₃ n) (hb n)
  have hm : lpNorm (F n) 1 volume = 1 := by
    rw [lpNorm_one_eq_integral_norm (mass_int h).aestronglyMeasurable,
      integral_congr_ae (h.nonneg.mono fun _ hx => Real.norm_of_nonneg hx), h.mass]
  have he : lpNorm (fun v => ‖v‖ ^ 2 * F n v) 1 volume = 3 := by
    rw [lpNorm_one_eq_integral_norm (energy_int h).aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans h.energy
    filter_upwards [h.nonneg] with v hv
    exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hv)
  rw [hm, he, mul_one] at hj
  refine ⟨i, ?_⟩
  simp only [← Real.norm_eq_abs]
  refine (integral_mono_ae i.norm (j.norm.const_mul C)
    ((hbound n).mono fun _ hz => pair_le_weight hz _ _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hj hC

/-- The relative velocity power is controlled by the common majorant throughout
the range from Coulomb to Maxwell interactions. -/
lemma relative_power_le_weight {γ : ℝ} (hγ : γ ∈ Set.Icc (-3 : ℝ) 0) (z : V × V) :
    ‖z.1 - z.2‖ ^ (γ + 2) ≤ 2 * weight z := by
  have hi := inv_nonneg.mpr (norm_nonneg (z.1 - z.2))
  unfold weight
  by_cases hz : ‖z.1 - z.2‖ = 0
  · rw [hz, inv_zero]
    by_cases he : γ + 2 = 0
    · rw [he, Real.rpow_zero]
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    · rw [Real.zero_rpow he]
      positivity
  rcases le_total ‖z.1 - z.2‖ 1 with h | h
  · have hl := Real.rpow_le_rpow_of_exponent_ge
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) h
      (show (-1 : ℝ) ≤ γ + 2 by linarith [hγ.1])
    rw [Real.rpow_neg_one] at hl
    linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  · have hl := Real.rpow_le_rpow_of_exponent_le h
      (show γ + 2 ≤ (2 : ℝ) by linarith [hγ.2])
    rw [Real.rpow_two] at hl
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z.1 z.2) 2
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]

lemma ae_relative_speed_pos : ∀ᵐ z : V × V, 0 < ‖z.1 - z.2‖ := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · filter_upwards with v
    filter_upwards [volume.ae_ne v] with w hw
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  · exact measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm

/-- After averaging, an increment of quadratic order can be multiplied by any
admissible soft potential power, with a bound uniform in the exponent. -/
lemma quadratic_increment_bound {γ : ℝ} (hγ : γ ∈ Set.Icc (-3 : ℝ) 0)
    (hC : 0 ≤ C) {A : V × V → ℝ} (hA : ∀ᵐ z, |A z| ≤ C * ‖z.1 - z.2‖ ^ 2) :
    ∀ᵐ z, |‖z.1 - z.2‖ ^ γ * A z| ≤ (2 * C) * weight z := by
  filter_upwards [ae_relative_speed_pos, hA] with z hz ha
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.le _)]
  calc
    _ ≤ ‖z.1 - z.2‖ ^ γ * (C * ‖z.1 - z.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hz.le _)
    _ = C * ‖z.1 - z.2‖ ^ (γ + 2) := by rw [Real.rpow_add hz, Real.rpow_two]; ring
    _ ≤ C * (2 * weight z) := mul_le_mul_of_nonneg_left (relative_power_le_weight hγ z) hC
    _ = _ := by ring

/-- Passage to the weak pairing with varying kinetic exponents and varying
angular averages. This includes exponents tending to zero and perturbations
whose angular averages converge almost everywhere. -/
theorem power_pairing_limit {γ : ℝ} {γₙ : ℕ → ℝ} {A : V × V → ℝ} {Aₙ : ℕ → V × V → ℝ}
    (hC : 0 ≤ C) (hγ : ∀ᶠ n in atTop, γₙ n ∈ Set.Icc (-3 : ℝ) 0)
    (hγlim : Tendsto γₙ atTop (𝓝 γ))
    (hA : ∀ᶠ n in atTop, Measurable (Aₙ n) ∧ ∀ᵐ z, |Aₙ n z| ≤ C * ‖z.1 - z.2‖ ^ 2)
    (hAlim : ∀ᵐ z, Tendsto (fun n => Aₙ n z) atTop (𝓝 (A z)))
    (hf : Normalized f)
    (hn : ∀ᶠ n in atTop, Normalized (F n) ∧ MemLp (F n) 3 volume ∧
      lpNorm (F n) 3 volume ≤ B)
    (h₁ : Tendsto (fun n => lpNorm (F n - f) 1 volume) atTop (𝓝 0)) :
    Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ γ * A z * f z.1 * f z.2) ∧
      (∀ᶠ n in atTop, Integrable (fun z : V × V =>
        ‖z.1 - z.2‖ ^ γₙ n * Aₙ n z * F n z.1 * F n z.2)) ∧
      Tendsto (fun n => ∫ z : V × V, ‖z.1 - z.2‖ ^ γₙ n * Aₙ n z * F n z.1 * F n z.2)
        atTop (𝓝 (∫ z : V × V, ‖z.1 - z.2‖ ^ γ * A z * f z.1 * f z.2)) := by
  refine pairing_limit (K := fun z => ‖z.1 - z.2‖ ^ γ * A z)
    (Kₙ := fun n z => ‖z.1 - z.2‖ ^ γₙ n * Aₙ n z) (C := 2 * C) (by positivity)
    ?_ ?_ hf hn h₁
  · filter_upwards [hγ, hA] with n he ha
    exact ⟨(((measurable_fst.sub measurable_snd).norm.pow_const _).mul ha.1).aestronglyMeasurable,
      quadratic_increment_bound he hC ha.2⟩
  · filter_upwards [ae_relative_speed_pos, hAlim] with z hz ha
    exact ((Real.continuousAt_const_rpow hz.ne').tendsto.comp hγlim).mul ha

end Fisher.PairLimit
