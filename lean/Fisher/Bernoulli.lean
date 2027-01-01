-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma bernoulli_ae_primitive {c t : ℝ} {b : ℝ → ℝ}
    (hct : c < t) (hb : IntervalIntegrable b volume c t) :
    ∀ᵐ x ∂volume.restrict (Ioc c t),
      HasDerivAt (fun u => ∫ r in c..u, b r) (b x) x := by
  have h := hb.ae_hasDerivAt_integral
  simp only [uIcc_of_le hct.le] at h
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h] with x hx hxt
  exact hx ⟨hxt.1.le, hxt.2⟩ c ⟨le_rfl, hct.le⟩

private lemma bernoulli_monotone_comparison {c t : ℝ} {f g : ℝ → ℝ}
    (hct : c < t) (hf : MonotoneOn f (Icc c t))
    (hg : IntegrableOn g (Ioc c t))
    (hfg : ∀ᵐ x ∂volume.restrict (Ioc c t), g x ≤ deriv f x) :
    (∫ x in Ioc c t, g x) ≤ f t - f c := by
  have hf' : MonotoneOn f (uIcc c t) := by
    rwa [uIcc_of_le hct.le]
  have hd : IntervalIntegrable (deriv f) volume c t :=
    hf'.intervalIntegrable_deriv
  have hdi : IntegrableOn (deriv f) (Ioc c t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hct.le).mp hd
  have hmem := hf'.intervalIntegral_deriv_mem_uIcc
  have hnonneg : 0 ≤ f t - f c :=
    sub_nonneg.mpr (hf ⟨le_rfl, hct.le⟩ ⟨hct.le, le_rfl⟩ hct.le)
  rw [intervalIntegral.integral_of_le hct.le] at hmem
  rw [uIcc_of_le hnonneg] at hmem
  exact (integral_mono_ae hg hdi hfg).trans hmem.2

private lemma bernoulli_deriv_bound {θ α Y x : ℝ} {z : ℝ → ℝ}
    (hθ : 0 < θ) (ha : 0 ≤ α) (hz : 0 < z x) (hzy : z x ≤ Y)
    (hdz : HasDerivAt z (-(α * Y ^ (1 + θ))) x) :
    θ * α ≤ deriv (fun u => z u ^ (-θ)) x := by
  have hp := hdz.rpow_const (show z x ≠ 0 ∨ 1 ≤ -θ from Or.inl hz.ne')
  have hpow : z x ^ (1 + θ) ≤ Y ^ (1 + θ) :=
    Real.rpow_le_rpow hz.le hzy (by positivity)
  have hratio : 1 ≤ Y ^ (1 + θ) / z x ^ (1 + θ) :=
    (one_le_div (Real.rpow_pos_of_pos hz (1 + θ))).mpr hpow
  rw [hp.deriv]
  calc
    θ * α ≤ θ * α * (Y ^ (1 + θ) / z x ^ (1 + θ)) :=
      le_mul_of_one_le_right (mul_nonneg hθ.le ha) hratio
    _ = _ := by
      rw [show -θ - 1 = -(1 + θ) by ring, Real.rpow_neg hz.le,
        div_eq_mul_inv]
      ring

private lemma bernoulli_local {c t θ : ℝ} {a y : ℝ → ℝ}
    (hθ : 0 < θ) (hct : c < t) (hyt : 0 < y t)
    (ha : ∀ r ∈ Ioc c t, 0 ≤ a r)
    (hy : ∀ r ∈ Ioc c t, 0 ≤ y r)
    (hi : IntegrableOn a (Ioc c t))
    (hdrop : ∀ x ∈ Ico c t,
      IntegrableOn (fun r => a r * y r ^ (1 + θ)) (Ioc x t) ∧
      y t + (∫ r in Ioc x t, a r * y r ^ (1 + θ)) ≤ y x) :
    θ * (∫ r in Ioc c t, a r) ≤ y t ^ (-θ) := by
  let b : ℝ → ℝ := fun r => a r * y r ^ (1 + θ)
  have hb : IntegrableOn b (Ioc c t) :=
    (hdrop c ⟨le_rfl, hct⟩).1
  have hbi (u v : ℝ) (hcu : c ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
      IntervalIntegrable b volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      (hb.mono_set (Ioc_subset_Ioc hcu hvt))
  have hbnonneg (r : ℝ) (hr : r ∈ Ioc c t) : 0 ≤ b r :=
    mul_nonneg (ha r hr) (Real.rpow_nonneg (hy r hr) _)
  let z : ℝ → ℝ := fun x =>
    y t + (∫ r in c..t, b r) - (∫ r in c..x, b r)
  have hzt : z t = y t := add_sub_cancel_right _ _
  have hzanti : AntitoneOn z (Icc c t) := by
    intro u hu v hv huv
    have hnonneg : 0 ≤ ∫ r in u..v, b r := by
      rw [intervalIntegral.integral_of_le huv]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbnonneg r (Ioc_subset_Ioc hu.1 hv.2 hr)
    unfold z
    apply sub_le_sub_left
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hbi c u le_rfl hu.1 hu.2) (hbi u v hu.1 huv hv.2)]
    exact le_add_of_nonneg_right hnonneg
  have hzpos (x : ℝ) (hx : x ∈ Icc c t) : 0 < z x := by
    have hle := hzanti hx (show t ∈ Icc c t from ⟨hct.le, le_rfl⟩) hx.2
    rw [hzt] at hle
    exact hyt.trans_le hle
  have hzy (x : ℝ) (hx : x ∈ Icc c t) : z x ≤ y x := by
    rcases lt_or_eq_of_le hx.2 with hxt | hxt
    · calc
        z x = y t + (∫ r in Ioc x t, b r) := by
          unfold z
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hbi c x le_rfl hx.1 hx.2) (hbi x t hx.1 hx.2 le_rfl),
            intervalIntegral.integral_of_le hx.2]
          ring
        _ ≤ y x := (hdrop x ⟨hx.1, hxt⟩).2
    · subst x
      exact hzt.le
  have hf : MonotoneOn (fun x => z x ^ (-θ)) (Icc c t) := by
    intro u hu v hv huv
    exact Real.rpow_le_rpow_of_nonpos (hzpos v hv) (hzanti hu hv huv)
      (neg_nonpos.mpr hθ.le)
  have hda : ∀ᵐ x ∂volume.restrict (Ioc c t),
      θ * a x ≤ deriv (fun u => z u ^ (-θ)) x := by
    have hderiv := bernoulli_ae_primitive hct
      (hbi c t le_rfl hct.le le_rfl)
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioc] with x hd hx
    have hx' : x ∈ Icc c t := ⟨hx.1.le, hx.2⟩
    have hdz : HasDerivAt z (-(a x * y x ^ (1 + θ))) x := by
      exact hd.const_sub (y t + (∫ r in c..t, b r))
    exact bernoulli_deriv_bound hθ (ha x hx) (hzpos x hx') (hzy x hx') hdz
  have hia : Integrable a (volume.restrict (Ioc c t)) := hi
  have hle := bernoulli_monotone_comparison
    (g := fun x => θ * a x) hct hf (hia.const_mul θ) hda
  rw [integral_const_mul, hzt] at hle
  exact hle.trans (sub_le_self _ (Real.rpow_nonneg
    (hzpos c ⟨le_rfl, hct.le⟩).le _))

private lemma bernoulli_limit {t θ K : ℝ} {a : ℝ → ℝ}
    (ht : 0 < t) (hi : IntegrableOn a (Ioc 0 t))
    (h : ∀ c : ℝ, 0 < c → c < t → θ * (∫ r in Ioc c t, a r) ≤ K) :
    θ * (∫ r in Ioc 0 t, a r) ≤ K := by
  have hi' : IntegrableOn a (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have hc : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, a r) (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval hi'
  have hs : ContinuousOn (fun x =>
      θ * ((∫ r in (0 : ℝ)..t, a r) - (∫ r in (0 : ℝ)..x, a r)))
      (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_const.sub hc)
  have hmem : Icc (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT ht)
      (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
  have hlim := (hs 0 ⟨le_rfl, ht.le⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem hmem)
  simp only [intervalIntegral.integral_same, sub_zero] at hlim
  rw [← intervalIntegral.integral_of_le ht.le]
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht] with c hct
  have hi₁ : IntervalIntegrable a volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hct.1.le).mpr
      (hi.mono_set (Ioc_subset_Ioc le_rfl hct.2.le))
  have hi₂ : IntervalIntegrable a volume c t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hct.2.le).mpr
      (hi.mono_set (Ioc_subset_Ioc hct.1.le le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    add_sub_cancel_left, intervalIntegral.integral_of_le hct.2.le]
  exact h c hct.1 hct.2

/-- Integrated inverse-power comparison on the open-left interval. -/
theorem bernoulli_integral {T θ : ℝ} (hθ : 0 < θ) (a y : ℝ → ℝ)
    (ha : ∀ r ∈ Ioc 0 T, 0 ≤ a r)
    (hy : ∀ r ∈ Ioc 0 T, 0 ≤ y r)
    (hdrop : ∀ u v : ℝ, 0 < u → u < v → v ≤ T →
      IntegrableOn (fun r => a r * y r ^ (1 + θ)) (Ioc u v) ∧
      y v + (∫ r in Ioc u v, a r * y r ^ (1 + θ)) ≤ y u)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (hpos : 0 < ∫ r in Ioc 0 t, a r) :
    y t ≤ (θ * ∫ r in Ioc 0 t, a r) ^ (-1 / θ) := by
  have hbase : 0 < θ * (∫ r in Ioc 0 t, a r) := mul_pos hθ hpos
  rcases (hy t ⟨ht, htT⟩).eq_or_lt with hzero | hyt
  · rw [← hzero]
    exact Real.rpow_nonneg hbase.le _
  have hi : IntegrableOn a (Ioc 0 t) := by
    by_contra hn
    change ¬ Integrable a (volume.restrict (Ioc 0 t)) at hn
    exact hpos.ne' (integral_undef hn)
  have hbound : θ * (∫ r in Ioc 0 t, a r) ≤ y t ^ (-θ) := by
    apply bernoulli_limit ht hi
    intro c hc hct
    have hs : Ioc c t ⊆ Ioc 0 T := Ioc_subset_Ioc hc.le htT
    refine bernoulli_local (a := a) (y := y) hθ hct hyt
      (fun r hr => ha r (hs hr)) (fun r hr => hy r (hs hr))
      (hi.mono_set (Ioc_subset_Ioc hc.le le_rfl)) ?_
    intro x hx
    exact hdrop x t (hc.trans_le hx.1) hx.2 htT
  have hexp : -1 / θ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le
  calc
    y t = (y t ^ (-θ)) ^ (-1 / θ) := by
      rw [← Real.rpow_mul hyt.le,
        show -θ * (-1 / θ) = 1 by field_simp [hθ.ne'],
        Real.rpow_one]
    _ ≤ (θ * ∫ r in Ioc 0 t, a r) ^ (-1 / θ) :=
      Real.rpow_le_rpow_of_nonpos hbase hbound hexp

/-- A positive final value forces the coefficient to be integrable all the
way down to zero, even when no such condition is imposed initially. -/
theorem bernoulli_integrable {T θ : ℝ} (hθ : 0 < θ) (a y : ℝ → ℝ)
    (hma : Measurable a) (ha : ∀ r ∈ Ioc 0 T, 0 ≤ a r)
    (hy : ∀ r ∈ Ioc 0 T, 0 ≤ y r)
    (hdrop : ∀ u v : ℝ, 0 < u → u < v → v ≤ T →
      IntegrableOn (fun r => a r * y r ^ (1 + θ)) (Ioc u v) ∧
      y v + (∫ r in Ioc u v, a r * y r ^ (1 + θ)) ≤ y u)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (hyt : 0 < y t) :
    IntegrableOn a (Ioc 0 t) := by
  have hymin : ∀ r ∈ Ioc 0 t, y t ≤ y r := by
    intro r hr
    rcases hr.2.eq_or_lt with h | h
    · exact h.symm ▸ le_rfl
    refine le_trans (le_add_of_nonneg_right ?_) (hdrop r t hr.1 h htT).2
    apply setIntegral_nonneg measurableSet_Ioc
    intro x hx
    have hT : x ∈ Ioc 0 T := ⟨hr.1.trans hx.1, hx.2.trans htT⟩
    exact mul_nonneg (ha x hT) (Real.rpow_nonneg (hy x hT) _)
  have hi (c : ℝ) (hc : 0 < c) : IntegrableOn a (Ioc c t) := by
    by_cases hct : c < t
    · have hp : 0 < y t ^ (1+θ) := by positivity
      refine Integrable.mono_nonneg ((hdrop c t hc hct htT).1.div_const (y t ^ (1+θ)))
        hma.aestronglyMeasurable ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          ha x ⟨hc.trans hx.1, hx.2.trans htT⟩
      · apply ae_restrict_of_forall_mem measurableSet_Ioc
        intro x hx
        apply (le_div_iff₀ hp).mpr
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hyt.le (hymin x ⟨hc.trans hx.1, hx.2⟩) (by positivity))
          (ha x ⟨hc.trans hx.1, hx.2.trans htT⟩)
    · rw [Ioc_eq_empty_of_le (not_lt.mp hct)]
      exact integrableOn_empty
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I := (y t ^ (-θ)) / θ) (fun n : ℕ => hi (1 / ((n:ℝ)+1)) (by positivity))
    tendsto_one_div_add_atTop_nhds_zero_nat ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht)]
    with n hn
  let c := 1 / ((n:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have hs : Ioc c t ⊆ Ioc 0 T := Ioc_subset_Ioc hc.le htT
  have he : (∫ r in Ioc c t, ‖a r‖) = ∫ r in Ioc c t, a r := by
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      Real.norm_of_nonneg (ha r (hs hr))
  rw [he, le_div_iff₀ hθ, mul_comm]
  exact bernoulli_local (a := a) (y := y) hθ hn hyt
    (fun r hr => ha r (hs hr)) (fun r hr => hy r (hs hr)) (hi c hc)
    (fun x hx => hdrop x t (hc.trans_le hx.1) hx.2 htT)

/-- Lemma 5.3, including infinite total coefficient. When the nonnegative
integral diverges, the final value is zero. -/
theorem bernoulli_extended {T θ : ℝ} (hθ : 0 < θ) (a y : ℝ → ℝ)
    (hma : Measurable a) (ha : ∀ r ∈ Ioc 0 T, 0 ≤ a r)
    (hy : ∀ r ∈ Ioc 0 T, 0 ≤ y r)
    (hdrop : ∀ u v : ℝ, 0 < u → u < v → v ≤ T →
      IntegrableOn (fun r => a r * y r ^ (1 + θ)) (Ioc u v) ∧
      y v + (∫ r in Ioc u v, a r * y r ^ (1 + θ)) ≤ y u)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hpos : 0 < ∫⁻ r in Ioc 0 t, ENNReal.ofReal (a r)) :
    if (∫⁻ r in Ioc 0 t, ENNReal.ofReal (a r)) = ⊤ then y t = 0
    else y t ≤ (θ * ∫ r in Ioc 0 t, a r) ^ (-1 / θ) := by
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] a := ae_restrict_of_forall_mem measurableSet_Ioc
    fun r hr => ha r ⟨hr.1, hr.2.trans htT⟩
  rcases (hy t ⟨ht, htT⟩).eq_or_lt with h0 | hyt
  · rw [← h0]
    split
    · rfl
    · exact Real.rpow_nonneg (mul_nonneg hθ.le (integral_nonneg_of_ae hp)) _
  have hi := bernoulli_integrable hθ a y hma ha hy hdrop ht htT hyt
  have he := ofReal_integral_eq_lintegral_ofReal hi hp
  rw [← he, if_neg ENNReal.ofReal_ne_top]
  rw [← he, ENNReal.ofReal_pos] at hpos
  exact bernoulli_integral hθ a y ha hy hdrop ht htT hpos

end Fisher
