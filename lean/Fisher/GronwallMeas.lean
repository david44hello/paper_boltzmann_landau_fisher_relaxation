-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Fisher

private lemma entropy_integral_nonneg {T s t : ℝ} {D : ℝ → ℝ}
    (hn : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ D x)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    0 ≤ ∫ x in Ioc s t, D x := by
  apply integral_nonneg_of_ae
  change ∀ᵐ x ∂volume.restrict (Ioc s t), 0 ≤ D x
  rw [ae_restrict_iff' measurableSet_Ioc] at hn ⊢
  filter_upwards [hn] with x hx hx'
  exact hx ⟨hs.trans_lt hx'.1, hx'.2.trans ht⟩

private lemma entropy_integral_split {T s t : ℝ} {D : ℝ → ℝ}
    (hi : IntegrableOn D (Ioc 0 T))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ x in Ioc 0 t, D x) =
      (∫ x in Ioc 0 s, D x) + (∫ x in Ioc s t, D x) := by
  have h₁ : IntegrableOn D (Ioc 0 s) :=
    hi.mono_set (Ioc_subset_Ioc le_rfl (hst.trans ht))
  have h₂ : IntegrableOn D (Ioc s t) :=
    hi.mono_set (Ioc_subset_Ioc hs ht)
  have hdisj : Disjoint (Ioc 0 s) (Ioc s t) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hu : Ioc 0 s ∪ Ioc s t = Ioc 0 t := by
    ext x
    simp only [mem_union, mem_Ioc]
    constructor
    · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · exact ⟨hx, hx'.trans hst⟩
      · exact ⟨hs.trans_lt hx, hx'⟩
    · rintro ⟨hx, hx'⟩
      rcases le_or_gt x s with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨h, hx'⟩
  have h := setIntegral_union hdisj measurableSet_Ioc h₁ h₂
  rw [hu] at h
  exact h

private lemma entropy_deriv_integral {s t T : ℝ} {m : ℝ → ℝ}
    (hst : s ≤ t) (ht : t ≤ T)
    (hac : AbsolutelyContinuousOnInterval m s T) :
    (∫ x in Ioc s t, deriv m x) = m t - m s := by
  have hac' : AbsolutelyContinuousOnInterval m s t := by
    apply hac.mono
    rw [uIcc_of_le hst, uIcc_of_le (hst.trans ht)]
    exact Icc_subset_Icc le_rfl ht
  simpa only [intervalIntegral.integral_of_le hst] using
    hac'.integral_deriv_eq_sub

private lemma entropy_increment {T C s t B : ℝ} {m D : ℝ → ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hac : AbsolutelyContinuousOnInterval m s T)
    (hd : ∀ᵐ x ∂volume.restrict (Ioo 0 T), ∃ d, HasDerivAt m d x ∧ d ≤ D x * m x + C)
    (hn : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ D x)
    (hi : IntegrableOn D (Ioc 0 T))
    (hmB : ∀ x ∈ Ioc s t, m x ≤ B) :
    m t - m s ≤ (∫ x in Ioc s t, D x) * B + (t - s) * C := by
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs.le ht
  have hD : Integrable D (volume.restrict (Ioc s t)) :=
    hi.mono_set hsub
  have hDB : Integrable (fun x => D x * B) (volume.restrict (Ioc s t)) :=
    hD.mul_const B
  have hCi : IntegrableOn (fun _ : ℝ => C) (Ioc s t) := by
    apply integrableOn_const
    · simp [Real.volume_Ioc]
    · change ‖C‖ₑ ≠ ∞
      finiteness
  have hle : ∀ᵐ x ∂volume.restrict (Ioc s t),
      deriv m x ≤ D x * B + C := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ T := by
      simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Ioc] at hn ⊢
    rw [ae_restrict_iff' measurableSet_Ioo] at hd
    filter_upwards [hn, hne,hd] with x hDx hxT hderiv hx
    have hx' := hsub hx
    obtain ⟨d, hder, hbound⟩ :=
      hderiv ⟨hx'.1, lt_of_le_of_ne hx'.2 hxT⟩
    rw [hder.deriv]
    exact hbound.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hmB x hx) (hDx hx')) le_rfl)
  have hconst : (∫ _ in Ioc s t, C) = (t - s) * C := by
    rw [← intervalIntegral.integral_of_le hst.le,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [← entropy_deriv_integral hst.le ht hac]
  by_cases hint : Integrable (deriv m) (volume.restrict (Ioc s t))
  · calc
      (∫ x in Ioc s t, deriv m x) ≤ ∫ x in Ioc s t, (D x * B + C) :=
        integral_mono_ae hint (hDB.add hCi) hle
      _ = (∫ x in Ioc s t, D x) * B + (t - s) * C := by
        rw [integral_add hDB hCi, integral_mul_const, hconst]
  · rw [integral_undef hint]
    exact add_nonneg
      (mul_nonneg (entropy_integral_nonneg hn hs.le ht) hB)
      (mul_nonneg (sub_nonneg.mpr hst.le) hC)

private lemma entropy_local_control {T ε : ℝ} {m : ℝ → ℝ}
    (hc : ContinuousOn m (Icc 0 T)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 T → y ∈ Icc 0 T →
        y ≤ x → x - y ≤ δ → m x ≤ m y + ε := by
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x y hx hy hyx hxy
  have hdist : dist x y < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith only [hr, hxy]
  have hd : dist (m x) (m y) < ε := by
    apply hu <;> assumption
  rw [Real.dist_eq] at hd
  linarith only [(abs_lt.mp hd).2]

private lemma entropy_approx {T C ε : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (m D : ℝ → ℝ) (hc : ContinuousOn m (Icc 0 T)) (hm : 0 ≤ m 0)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ d, HasDerivAt m d t ∧ d ≤ D t*m t + C)
    (hac : ∀ c ∈ Ioo 0 T, AbsolutelyContinuousOnInterval m c T)
    (hn : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ D t)
    (hi : IntegrableOn D (Ioc 0 T)) (hε : 0 < ε) :
    m T + ε ≤ (m 0 + C*T + 2*ε) * Real.exp (∫ t in Ioc 0 T, D t) := by
  obtain ⟨δ, hδ, hlocal⟩ := entropy_local_control hc hε
  let K : ℝ := m 0 + C*T + 2*ε
  let w : ℝ → ℝ := fun t => K * Real.exp (∫ x in Ioc 0 t, D x)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg (add_nonneg hm (mul_nonneg hC hT.le)) (by positivity)
  have hw (t : ℝ) : 0 ≤ w t :=
    mul_nonneg hK (Real.exp_pos _).le
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) (htδ : t ≤ δ) :
      m t + ε + C * (T - t) ≤ w t := by
    have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hmt := hlocal ht hzero ht.1 (by simpa using htδ)
    have hA : 0 ≤ ∫ x in Ioc 0 t, D x :=
      entropy_integral_nonneg hn (le_refl 0) ht.2
    calc
      m t + ε + C * (T - t) ≤ K := by
        dsimp only [K]
        linarith only [hmt, mul_nonneg hC ht.1]
      _ ≤ w t :=
        le_mul_of_one_le_right hK (Real.one_le_exp_iff.mpr hA)
  have haux : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ (n : ℝ) * δ →
      m t + ε + C * (T - t) ≤ w t := by
    intro n
    induction n with
    | zero =>
      intro t ht hnt
      rw [Nat.cast_zero, zero_mul] at hnt
      exact hbase t ht (hnt.trans hδ.le)
    | succ n ih =>
      intro t ht hnt
      by_cases hsmall : t ≤ δ
      · exact hbase t ht hsmall
      have hbig : δ < t := lt_of_not_ge hsmall
      let s : ℝ := t - δ
      have hs : 0 < s := sub_pos.mpr hbig
      have hst : s < t := sub_lt_self _ hδ
      have hsT : s < T := hst.trans_le ht.2
      have hsI : s ∈ Icc 0 T := ⟨hs.le, hsT.le⟩
      have hprev : m s + ε + C * (T - s) ≤ w s := by
        apply ih s hsI
        rw [Nat.cast_succ, add_mul, one_mul] at hnt
        dsimp only [s]
        linarith only [hnt]
      have hmw : ∀ x ∈ Ioc s t, m x ≤ w s := by
        intro x hx
        have hxI : x ∈ Icc 0 T :=
          ⟨(hs.trans hx.1).le, hx.2.trans ht.2⟩
        have hclose : m x ≤ m s + ε := by
          apply hlocal hxI hsI hx.1.le
          dsimp only [s]
          linarith only [hx.2]
        have hrem := mul_nonneg hC (sub_nonneg.mpr hsT.le)
        linarith only [hclose, hrem, hprev]
      have hdif := entropy_increment hs hst ht.2 hC (hw s)
        (hac s ⟨hs, hsT⟩) hd hn hi hmw
      have hwinc : w s + (∫ x in Ioc s t, D x) * w s ≤ w t := by
        calc
          w s + (∫ x in Ioc s t, D x) * w s =
              w s * ((∫ x in Ioc s t, D x) + 1) := by ring
          _ ≤ w s * Real.exp (∫ x in Ioc s t, D x) :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hw s)
          _ = w t := by
            dsimp only [w]
            rw [entropy_integral_split hi hs.le hst.le ht.2,
              Real.exp_add, mul_assoc]
      linarith only [hprev, hdif, hwinc]
  obtain ⟨n, hn'⟩ := exists_nat_gt (T / δ)
  have hbound : T ≤ (n : ℝ) * δ := ((div_lt_iff₀ hδ).mp hn').le
  have hfin := haux n T ⟨hT.le, le_rfl⟩ hbound
  simpa [w, K] using hfin

/-- Entropy comparison allowing merely integrable dissipation. -/
theorem entropy_growth {T H C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (m D : ℝ → ℝ) (hc : ContinuousOn m (Icc 0 T)) (hm : 0 ≤ m 0)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ d, HasDerivAt m d t ∧ d ≤ D t*m t + C)
    (hac : ∀ c ∈ Ioo 0 T, AbsolutelyContinuousOnInterval m c T)
    (hn : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ D t)
    (hi : IntegrableOn D (Ioc 0 T)) (hI : (∫ t in Ioc 0 T, D t) ≤ H) :
    m T ≤ Real.exp H * (m 0 + C*T) := by
  by_contra h
  have hgap : 0 < m T - Real.exp H * (m 0 + C*T) :=
    sub_pos.mpr (lt_of_not_ge h)
  let ε := (m T - Real.exp H * (m 0 + C*T)) / (2 * Real.exp H)
  have hden : 0 < 2 * Real.exp H := by positivity
  have hε : 0 < ε := div_pos hgap hden
  have happrox := entropy_approx hT hC m D hc hm hd hac hn hi hε
  have hK : 0 ≤ m 0 + C*T + 2*ε :=
    add_nonneg (add_nonneg hm (mul_nonneg hC hT.le)) (by positivity)
  have hbound : m T + ε ≤ (m 0 + C*T + 2*ε) * Real.exp H :=
    happrox.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI) hK)
  have heq : ε * (2 * Real.exp H) =
      m T - Real.exp H * (m 0 + C*T) := by
    dsimp only [ε]
    exact div_mul_cancel₀ _ hden.ne'
  linarith only [hbound, heq, hε]

end Fisher
