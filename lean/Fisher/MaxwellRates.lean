-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.MaxwellSequence
public import Fisher.WeakPass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Holder

variable {b : Kernel} {s A L H q T t : ℝ} {g : ℕ → Density} {j : ℕ → ℕ}
  {f : Flow} {u : Density} {F : ℕ → Flow} {Hn : ℕ → ℝ}

theorem MaxwellSchedule.moments (h : MaxwellSchedule b s A L g j)
    (hs : 0 < s) (hs1 : s < 1) (hq : 2/s ≤ q) :
    ∃ C > 0, ∀ (n : ℕ), q ≤ topOrder s n → ∀ {T H : ℝ} {f : Flow}, T ≤ n →
      f 0 = g n → SmoothBoltzmann b (-inverseIndex j n) T H f →
      (∀ r > 2, MomentAtZero f T r) → ∀ t ∈ Ioc 0 T,
        weightMoment q (f t) ≤ weightMoment q (f 0) + C + errorScale n ∧
        moment ((2-(-inverseIndex j n))/(2/q)) (f t) ≤
          weightMoment q (f 0) + C + 2*errorScale n := by
  have hq' := (maxwell_order hs hs1).trans_le hq
  obtain ⟨C,c,hC,hc,hb⟩ := maxwell_barrier hq'
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro n hqn T H f hT h0 hf hm t ht
  have he : 0 ≤ errorScale n := by unfold errorScale; positivity
  have htop : 2 < topOrder s n + 1 := by linarith
  have hv := h.control n q hq hqn hT h0 hf (hm _ htop)
  have hd := (h.positive n).le
  have hd1 : inverseIndex j n ≤ 1 := by linarith [(h.small n).2]
  have hb' := hb hd hd1 (h.range n).allowed hf (hm _ hq') he (fun r hr => by
    have hx : 1 ≤ 1+q := by linarith
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd hx)
      (weight_nonneg (hf.strip.normalized _ hr) (q+1))).trans (hv r hr)) t ht
  exact ⟨hb',maxwell_upper hf.strip.toFiniteFlow ht hq' hd (h.shift n q hq hqn) hb' (hv t ht)⟩

theorem eventual_diagonal (s q t : ℝ) :
    ∀ᶠ n : ℕ in atTop, t ≤ n ∧ q ≤ topOrder s n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop t)
  have hq := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (q-2/s))
  filter_upwards [ht,hq] with n hn hn'
  exact ⟨hn,sub_le_iff_le_add'.mp hn'⟩

theorem maxwell_kappa (h : MaxwellSchedule b s A L g j) (hH : Tendsto Hn atTop (𝓝 H)) :
    Tendsto (fun n => boltzmannKappa (Hn n) A s (-inverseIndex j n) L) atTop
      (𝓝 (boltzmannKappa H A s 0 L)) := by
  have he : Continuous (fun z : ℝ × ℝ => boltzmannKappa z.1 A s z.2 L) := by
    unfold boltzmannKappa boltzmannFactor holderConstant
    fun_prop (disch := norm_num)
  have ht := (he.tendsto (H,(0:ℝ))).comp (hH.prodMk_nhds h.limit)
  exact ht

/-- One scalar bound per order, on a tail of the very same sequence. -/
theorem maxwell_rate (r : BoltzmannRange b 0 s A L)
    (h : MaxwellSchedule b s A L g j) (hq : 2/s ≤ q)
    (hg : SphereAnalysis) (hl : BoltzmannLifting) :
    ∃ C > 0, ∀ {F : ℕ → Flow} {Hn : ℕ → ℝ} {u : Density} {H : ℝ},
      InitApprox.Approximation u g → Integrable (fun v => bracket v ^ q * u v) →
      (∀ n, F n 0 = g n) → Tendsto Hn atTop (𝓝 H) →
      (∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T (Hn n) (F n)) →
      (∀ n T, 0 < T → ∀ p > 2, MomentAtZero (F n) T p) →
      ∀ t > 0, ∃ y : ℕ → ℝ, (∀ᶠ n in atTop, smoothInfo (F n t) ≤ y n) ∧
        Tendsto y atTop (𝓝 (((2/q) * boltzmannKappa H A s 0 L)^(-1/(2/q)) *
          (weightMoment q u + C) * t^(-1/(2/q)))) := by
  obtain ⟨C,hC,hm⟩ := h.moments r.exponent r.subunit hq
  have hq' := (maxwell_order r.exponent r.subunit).trans_le hq
  have hqp : 0 < q := by linarith
  have hθ : 0 < 2/q := by positivity
  have hθs : 2/q ≤ s := by
    rw [div_le_iff₀ hqp,mul_comm]
    exact (div_le_iff₀ r.exponent).mp hq
  refine ⟨C,hC,?_⟩
  intro F Hn u H ha hi h₀ hH hf hz t ht
  let M := fun n => weightMoment q (g n) + C + 2 * errorScale n
  let K := fun n => boltzmannKappa (Hn n) A s (-inverseIndex j n) L
  refine ⟨fun n => ((2/q)*K n)^(-1/(2/q)) * M n * t^(-1/(2/q)),?_,?_⟩
  · filter_upwards [eventual_diagonal s q t] with n hn
    have hd := (h.range n).decay hg hl (hf n t ht) (2/q) ⟨hθ,hθs⟩
    have hdec := hd.dissipation (hf n t ht).strip.toFiniteFlow
      (h.range n).allowed.2.1 hθ (hθs.trans r.subunit.le)
    have hM : MomentEnvelope t 0 (M n) (fun τ => moment ((2-(-inverseIndex j n))/(2/q)) (F n τ)) := by
      intro τ hτ
      rw [ite_eq_left le_rfl]
      have hx := (hm n hn.2 hn.1 (h₀ n) (hf n t ht) (hz n t ht) τ hτ).2
      rwa [h₀] at hx
    have hM' : 0 < M n := by
      have hw := weight_nonneg (ha.prepared n).normalized q
      unfold M errorScale
      positivity
    simpa only [K,creationRate,ite_eq_left le_rfl] using
      hdec.creation ((h.range n).coefficient _) hθ (hθs.trans r.subunit.le) ht le_rfl hM' hM
  · have hM : Tendsto M atTop (𝓝 (weightMoment q u + C)) := by
      simpa only [mul_zero,add_zero] using
        (((ha.polynomial q hi).2.2.add_const C).add (errorScale_limit.const_mul 2))
    have hK := (maxwell_kappa h hH).const_mul (2/q)
    have hkp := (mul_pos hθ (r.coefficient H)).ne'
    exact ((hK.rpow_const (Or.inl hkp)).mul hM).mul_const _

end Fisher
