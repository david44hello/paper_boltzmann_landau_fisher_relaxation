-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.BoltzmannTheorem
public import Fisher.LandauRough

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Fisher.MaxwellUniform

open Holder

variable {b : Kernel} {s A L q H : ℝ} {j : ℕ → ℕ} {F : ℕ → Flow} {g : Density}

private theorem initial_order (hs : 0 < s) (hs1 : s < 1) :
    initialOrder 0 s = 2/s := by
  rw [initialOrder, sub_zero, max_eq_right (maxwell_order hs hs1).le]

/-- Energy tails on a positive time strip, uniformly over the entire
sequence, including the indices smaller than the time horizon. -/
theorem tight (r : BoltzmannRange b 0 s A L)
    (h : MaxwellSchedule b s A L (fun n => F n 0) j)
    (ha : InitApprox.Approximation g (fun n => F n 0))
    (hi : FiniteMoment (initialOrder 0 s) g)
    (hf : ∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T H (F n))
    (hz : ∀ n T, 0 < T → ∀ p > 2, MomentAtZero (F n) T p) :
    ∀ a b : ℝ, 0 < a → a ≤ b → RoughInfo.TightEnergy (fun n (t : Icc a b) => F n t) := by
  intro a T hp haT
  have hT := hp.trans_le haT
  have hq := maxwell_order r.exponent r.subunit
  rw [initial_order r.exponent r.subunit] at hi
  obtain ⟨C,hC,hm⟩ := near_maxwell_growth hq
  let D := weightMoment (2/s) g + InitApprox.weightError (fun v => bracket v ^ (2/s))
  have hd (n : ℕ) : weightMoment (2/s) (F n 0) ≤ D :=
    ha.moment_bound (InitApprox.polynomial_weight (2/s))
      (fun v => Real.rpow_nonneg (InitApprox.bracket_pos v).le _) hi n
  have ht (t : Icc a T) : (t : ℝ) ∈ Ioc 0 T := ⟨hp.trans_le t.property.1,t.property.2⟩
  refine RoughInfo.tight_of_moment (M := D + B₂ b * C * T) hq
    (fun n t => (hf n T hT).strip.normalized _ (ht t))
    (fun n t => (hf n T hT).strip.toFiniteFlow.weight (ht t) (by linarith)) ?_
  intro n t
  have hsmall : inverseIndex j n ≤ 1 := by linarith [(h.small n).2]
  exact (hm (h.positive n).le hsmall (h.range n).allowed (hf n T hT)
    (hz n T hT _ hq) _ (ht t)).trans (add_le_add (hd n)
      (mul_le_mul_of_nonneg_left t.property.2 (mul_pos r.allowed.2.2.2 hC).le))

/-- The additive barrier depends only on the moment order. It controls
both the weighted moment and the shifted raw moment in the Fisher clock. -/
theorem moments (hq : 2 < q) :
    ∃ C > 0, ∀ {b : Kernel} {s A L : ℝ} {u : ℕ → Density} {j : ℕ → ℕ},
      MaxwellSchedule b s A L u j → 2/s ≤ q →
      ∀ n, q ≤ topOrder s n → ∀ {T H : ℝ} {f : Flow}, T ≤ n → f 0 = u n →
      SmoothBoltzmann b (-inverseIndex j n) T H f → (∀ p > 2, MomentAtZero f T p) →
      ∀ t ∈ Ioc 0 T,
        weightMoment q (f t) ≤ weightMoment q (f 0) + C + errorScale n ∧
        moment ((2-(-inverseIndex j n))/(2/q)) (f t) ≤
          weightMoment q (f 0) + C + 2 * errorScale n := by
  obtain ⟨C,c,hC,hc,hb⟩ := maxwell_barrier hq
  refine ⟨C/c, div_pos hC hc, ?_⟩
  intro b s A L u j h hs n hn T H f hT h₀ hf hz t ht
  have hd := (h.positive n).le
  have hsmall : inverseIndex j n ≤ 1 := by linarith [(h.small n).2]
  have he : 0 ≤ errorScale n := by unfold errorScale; positivity
  have hv := h.control n q hs hn hT h₀ hf (hz _ (by linarith))
  have hw := hb hd hsmall (h.range n).allowed hf (hz q hq) he (fun τ hτ =>
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd (by linarith : 1 ≤ 1+q))
      (weight_nonneg (hf.strip.normalized _ hτ) (q+1))).trans (hv τ hτ)) t ht
  exact ⟨hw, maxwell_upper hf.strip.toFiniteFlow ht hq hd (h.shift n q hs hn) hw (hv t ht)⟩

/-- At each order the same additive constant works for all data and
all diagonal schedules. The entropy ceilings may converge to any H. -/
theorem maxwell_rate (r : BoltzmannRange b 0 s A L) (hg : SphereAnalysis) (hq : 2/s ≤ q) :
    ∃ C > 0, ∀ {j : ℕ → ℕ} {F : ℕ → Flow} {g : Density} {Hn : ℕ → ℝ} {H : ℝ},
      MaxwellSchedule b s A L (fun n => F n 0) j →
      InitApprox.Approximation g (fun n => F n 0) → FiniteMoment q g →
      Tendsto Hn atTop (𝓝 H) →
      (∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T (Hn n) (F n)) →
      (∀ n T, 0 < T → ∀ p > 2, MomentAtZero (F n) T p) →
      ∀ t > 0, Rate F t (((2/q) * boltzmannKappa H A s 0 L)^(-1/(2/q)) *
        (weightMoment q g + C) * t^(-1/(2/q))) := by
  have hq' := (maxwell_order r.exponent r.subunit).trans_le hq
  obtain ⟨C,hC,hm⟩ := moments hq'
  have hqp : 0 < q := by linarith
  have hθ : 0 < 2/q := by positivity
  have hθs : 2/q ≤ s := by
    rw [div_le_iff₀ hqp, mul_comm]
    exact (div_le_iff₀ r.exponent).mp hq
  refine ⟨C,hC,?_⟩
  intro j F g Hn H h ha hi hH hf hz t ht
  let M := fun n => weightMoment q (F n 0) + C + 2 * errorScale n
  let K := fun n => boltzmannKappa (Hn n) A s (-inverseIndex j n) L
  refine ⟨fun n => ((2/q) * K n)^(-1/(2/q)) * M n * t^(-1/(2/q)), ?_, ?_⟩
  · filter_upwards [eventual_diagonal s q t] with n hn
    have hs := hf n t ht
    have hd := (h.range n).decay hg boltzmann_lifting hs (2/q) ⟨hθ,hθs⟩
    have hdiss := hd.dissipation hs.strip.toFiniteFlow (h.range n).allowed.2.1 hθ
      (hθs.trans r.subunit.le)
    -- The shifted order uses the perturbed exponent, but the bound is constant in time.
    have hM : MomentEnvelope t 0 (M n)
        (fun τ => moment ((2-(-inverseIndex j n))/(2/q)) (F n τ)) := by
      intro τ hτ
      rw [ite_eq_left le_rfl]
      exact (hm h hq n hn.2 (f := F n) hn.1 rfl hs (hz n t ht) τ hτ).2
    have hp : 0 < M n := by
      have hw := weight_nonneg (hs.start ht.le) q
      unfold M errorScale
      positivity
    simpa only [K, creationRate, ite_eq_left le_rfl] using
      hdiss.creation ((h.range n).coefficient _) hθ (hθs.trans r.subunit.le) ht le_rfl hp hM
  · have hM : Tendsto M atTop (𝓝 (weightMoment q g + C)) := by
      simpa only [mul_zero, add_zero] using
        (((ha.polynomial q hi).2.2.add_const C).add (errorScale_limit.const_mul 2))
    have hK := (maxwell_kappa h hH).const_mul (2/q)
    exact ((hK.rpow_const (Or.inl (mul_pos hθ (r.coefficient H)).ne')).mul hM).mul_const _

private theorem enlarge {x y t : ℝ} (h : Rate F t x) (hxy : x ≤ y) : Rate F t y := by
  obtain ⟨c,hc,hl⟩ := h
  refine ⟨fun n => c n + (y-x), hc.mono (fun _ hn =>
    hn.trans (le_add_of_nonneg_right (sub_nonneg.mpr hxy))), ?_⟩
  have he := hl.add_const (y-x)
  rwa [show x + (y-x) = y by ring] at he

/-- Absorb the additive moment barrier and a scalar comparison of time factors. -/
private theorem rescale {x m C t a d z : ℝ} (h : Rate F t (x * (m+C) * a))
    (hx : 0 < x) (hm : 0 ≤ m) (ha : 0 ≤ a) (hz : a ≤ d * z) :
    Rate F t (x * max 1 C * d * (1+m) * z) := by
  have hM : m + C ≤ max 1 C * (1 + m) := by
    rw [mul_add, mul_one, add_comm m]
    exact add_le_add (le_max_right _ _) (le_mul_of_one_le_left hm (le_max_left _ _))
  apply enlarge h
  calc
    _ ≤ x * (max 1 C * (1+m)) * (d*z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM hx.le) hz ha (by positivity)
    _ = _ := by ring

/-- Creation at the Maxwell endpoint with a constant fixed before the
initial density, its approximation, the schedule and the solutions. -/
theorem creation (r : BoltzmannRange b 0 s A L) (hg : SphereAnalysis) (H : ℝ) :
    ∃ K > 0, ∀ {j : ℕ → ℕ} {F : ℕ → Flow} {g : Density},
      MaxwellSchedule b s A L (fun n => F n 0) j →
      InitApprox.Approximation g (fun n => F n 0) → FiniteMoment (initialOrder 0 s) g →
      (∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T H (F n)) →
      (∀ n T, 0 < T → ∀ p > 2, MomentAtZero (F n) T p) →
      ∀ t > 0, Rate F t (creationBound 0 s K g t) := by
  have hs := r.exponent
  have hk := r.coefficient H
  obtain ⟨C,hC,hr⟩ := maxwell_rate r hg (le_refl (2/s))
  refine ⟨(s * boltzmannKappa H A s 0 L)^(-1/s) * max 1 C, by positivity, ?_⟩
  intro j F g h ha hi hf hz t ht
  rw [initial_order hs r.subunit] at hi
  have hrate := hr h ha hi (tendsto_const_nhds (x := H)) hf hz t ht
  rw [show 2/(2/s) = s by field_simp] at hrate
  rw [creationBound, initial_order hs r.subunit, creationRate, ite_eq_left le_rfl]
  simpa only [mul_one] using rescale hrate (by positivity) (weight_nonneg ha.normalized _)
    (by positivity) (show t^(-1/s) ≤ 1 * t^(-1/s) by rw [one_mul])

/-- Polynomial relaxation, including the endpoint q = 2/s. The same
approximation and schedule work at each q ≥ 2/s with finite initial q-moment. -/
theorem polynomial (r : BoltzmannRange b 0 s A L) (hg : SphereAnalysis)
    (hq : initialOrder 0 s ≤ q) (H : ℝ) :
    ∃ K > 0, ∀ {j : ℕ → ℕ} {F : ℕ → Flow} {g : Density},
      MaxwellSchedule b s A L (fun n => F n 0) j →
      InitApprox.Approximation g (fun n => F n 0) → FiniteMoment q g →
      (∀ n T, 0 < T → SmoothBoltzmann b (-inverseIndex j n) T H (F n)) →
      (∀ n T, 0 < T → ∀ p > 2, MomentAtZero (F n) T p) →
      ∀ t ≥ 1, Rate F t (K * (1 + weightMoment q g) * decayRate 0 q t) := by
  rw [initial_order r.exponent r.subunit] at hq
  have hqp : 0 < q := by linarith [maxwell_order r.exponent r.subunit]
  have hk := r.coefficient H
  obtain ⟨C,hC,hr⟩ := maxwell_rate r hg hq
  refine ⟨((2/q) * boltzmannKappa H A s 0 L)^(-1/(2/q)) * max 1 C * (2:ℝ)^(q/2),
    by positivity, ?_⟩
  intro j F g h ha hi hf hz t ht
  have ht' := zero_lt_one.trans_le ht
  have hrate := hr h ha hi (tendsto_const_nhds (x := H)) hf hz t ht'
  have htime : t^(-1/(2/q)) ≤ (2:ℝ)^(q/2) * decayRate 0 q t := by
    rw [decayRate, ite_eq_left le_rfl, sub_zero, show -1/(2/q) = -q/2 by field_simp]
    calc
      _ ≤ ((1+t)/2)^(-q/2) := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
          neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  exact rescale hrate (by positivity) (weight_nonneg ha.normalized q) (by positivity) htime

end Fisher.MaxwellUniform
