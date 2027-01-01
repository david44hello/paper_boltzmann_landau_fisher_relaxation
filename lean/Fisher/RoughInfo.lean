-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.RoughInfoMoments
public import Fisher.RoughInfoTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.RoughInfo
open Fisher.Sobolev

/-- Data on one compact time set. The uniform gradient bound depends on
the set. The time estimate is measured by duality against H⁴ tests. -/
structure Window {T : Type*} [MetricSpace T] (F : ℕ → T → Density)
    (A : ℕ → T → V → V) : Prop where
  normalized : ∀ n t, Normalized (F n t)
  gradient : ∀ n t, RootGrad (F n t) (A n t)
  bound : ∃ C : ℝ, ∀ n t, relativeInfo (F n t) (A n t) ≤ C
  time : ∃ K : ℝ, TimeControl F K
  tails : TightEnergy F

/-- The estimates on a positive interval may hold only beyond an index
depending on its endpoints. -/
def LocalBounds (F : ℕ → Flow) (A : ℕ → ℝ → V → V) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ N : ℕ,
    Window (fun n (t : Set.Icc a b) => F (n+N) t)
      (fun n (t : Set.Icc a b) => A (n+N) t)

variable {T : Type*} [MetricSpace T] {U : ℕ → T → Density} {B : ℕ → T → V → V}

lemma Window.reindex (w : Window U B) (k : ℕ → ℕ) : Window (U ∘ k) (B ∘ k) where
  normalized := fun n => w.normalized (k n)
  gradient := fun n => w.gradient (k n)
  bound := w.bound.imp fun _ h n => h (k n)
  time := w.time.imp fun _ h φ hd hc n => h φ hd hc (k n)
  tails := fun ε he => by
    obtain ⟨R, hR, h⟩ := w.tails ε he
    exact ⟨R, hR, fun n => h (k n)⟩

theorem Window.extract [CompactSpace T] (w : Window U B) :
    ∃ (k : ℕ → ℕ) (u : T → LOne), StrictMono k ∧ Continuous u ∧
      (∀ t, Normalized (u t : Density)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
        lpNorm (U (k n) t - (u t : Density)) 1 volume < ε ∧
        lpNorm (energy (U (k n) t) - energy (u t)) 1 volume < ε := by
  obtain ⟨C, hC⟩ := w.bound
  obtain ⟨K, hK⟩ := w.time
  obtain ⟨k, u, hk, hu, ht⟩ := compact_paths w.normalized w.gradient hC
    (fun φ hd hc => ⟨K * testH4 φ, hK φ hd hc⟩)
  obtain ⟨hn, he⟩ := weighted_upgrade (w.reindex k).normalized (w.reindex k).tails ht
  refine ⟨k, u, hk, hu, hn, fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε, he ε hε] with n h1 h2
  intro t
  refine ⟨?_, h2 t⟩
  rw [← asL1_dist (integrable_normalized (w.normalized (k n) t)) (L1.integrable_coeFn _),
    asL1, asL1, Lp.toLp_coeFn, dist_comm]
  exact h1 t

variable {F : ℕ → Flow} {A : ℕ → ℝ → V → V}

lemma LocalBounds.eventually (h : LocalBounds F A) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, Normalized (F n t) ∧ RootGrad (F n t) (A n t) := by
  obtain ⟨N, w⟩ := h t t ht le_rfl
  let x : Set.Icc t t := ⟨t, le_rfl, le_rfl⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Nat.sub_add_cancel hn, x] using
    And.intro (w.normalized (n-N) x) (w.gradient (n-N) x)

lemma LocalBounds.extract_on (h : LocalBounds F A) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ (j : ℕ → ℕ) (u : ℝ → LOne), StrictMono j ∧ StrongOn F (k ∘ j) u (Set.Icc a b) := by
  classical
  obtain ⟨N, w⟩ := h a b ha hab
  let l := fun n => k (n+N) - N
  have hl (n : ℕ) : l n + N = k (n+N) :=
    Nat.sub_add_cancel ((Nat.le_add_left N n).trans (hk.id_le _))
  obtain ⟨j, v, hj, hv, hn, hu⟩ := (w.reindex l).extract
  let u : ℝ → LOne := fun t => if ht : t ∈ Set.Icc a b then v ⟨t,ht⟩ else 0
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) : u t = v ⟨t, ht⟩ := dite_eq_left ht
  refine ⟨fun n => j n + N, u, fun _ _ hlt => Nat.add_lt_add_right (hj hlt) _,
    continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, ?_⟩
  · have heq : (Set.Icc a b).domRestrict u = v := funext fun t => he t t.property
    rwa [heq]
  · intro t ht
    rw [he t ht]
    exact hn _
  · intro ε hε
    filter_upwards [hu ε hε] with n h'
    intro t ht
    rw [he t ht]
    simpa only [Function.comp_apply, hl] using h' ⟨t, ht⟩

/-- Diagonal selection for countably many convergence requirements.
The second hypothesis permits replacing a convergent sequence by one
whose tails lie in the corresponding tails of that sequence. -/
private lemma diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (refine_seq : ∀ i k, StrictMono k → ∃ j : ℕ → ℕ, StrictMono j ∧ P i (k ∘ j))
    (stable : ∀ i k d, P i k → (∀ᶠ n in atTop, ∃ m ≥ n, d n = k m) → P i d) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, P i d := by
  classical
  choose! j hj hp using refine_seq
  let k : ℕ → ℕ → ℕ := Nat.rec id (fun i u => u ∘ j i u)
  have hk (i : ℕ) : StrictMono (k i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hj i _ ih)
  have step (i n : ℕ) : k (i+1) n = k i (j i (k i) n) := rfl
  have hle (i n : ℕ) := (hj i (k i) (hk i)).id_le n
  have tail (i n : ℕ) (h : i ≤ n) (x : ℕ) : ∃ m ≥ x, k n x = k i m := by
    induction n, h using Nat.le_induction generalizing x with
    | base => exact ⟨x, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨m, hm, e⟩ := ih (j n (k n) x)
      exact ⟨m, (hle n x).trans hm, (step n x).trans e⟩
  refine ⟨fun n => k n n, strictMono_nat_of_lt_succ ?_, fun i => ?_⟩
  · intro n
    rw [step]
    exact hk n (lt_of_lt_of_le (Nat.lt_succ_self _) (hle _ _))
  · refine stable i (k (i+1)) _ (hp i (k i) (hk i)) ?_
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact tail _ n hn n

lemma StrongOn.tendsto {k : ℕ → ℕ} {u : ℝ → LOne} {S : Set ℝ}
    (h : StrongOn F k u S) {t : ℝ} (ht : t ∈ S) :
    Tendsto (fun n => lpNorm (F (k n) t - (u t : Density)) 1 volume) atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ ha => .of_forall fun _ => ha.trans_le lpNorm_nonneg,
    fun ε he => (h.uniform ε he).mono fun _ hh => (hh t ht).1⟩

private lemma agree_limit {u v : LOne} {f : ℕ → Density}
    (hi : ∀ᶠ n in atTop, Integrable (f n))
    (hu : Tendsto (fun n => lpNorm (f n - (u : Density)) 1 volume) atTop (𝓝 0))
    (hv : Tendsto (fun n => lpNorm (f n - (v : Density)) 1 volume) atTop (𝓝 0)) :
    u = v := by
  have h := hu.add hv
  rw [zero_add] at h
  suffices dist u v ≤ 0 from dist_le_zero.mp this
  refine ge_of_tendsto h ?_
  filter_upwards [hi] with n hn
  have hb := dist_triangle_left u v (asL1 (f n) hn)
  have eu : asL1 u (L1.integrable_coeFn u) = u := Lp.toLp_coeFn _ _
  have ev : asL1 v (L1.integrable_coeFn v) = v := Lp.toLp_coeFn _ _
  rw [← asL1_dist hn (L1.integrable_coeFn u), ← asL1_dist hn (L1.integrable_coeFn v), eu, ev]
  exact hb

/-- One subsequence works on every compact positive-time interval. -/
theorem LocalBounds.extract (h : LocalBounds F A) :
    ∃ (k : ℕ → ℕ) (u : ℝ → LOne), StrictMono k ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → StrongOn F k u (Set.Icc a b) := by
  classical
  let S := fun m : ℕ => Set.Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)
  have cover (a b : ℝ) (ha : 0 < a) : ∃ m, Set.Icc a b ⊆ S m := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds ha)
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop b)
    obtain ⟨m, hl, hr⟩ := (h1.and h2).exists
    exact ⟨m, Set.Icc_subset_Icc hl (hr.trans (le_add_of_nonneg_right zero_le_one))⟩
  let P := fun (m : ℕ) (k : ℕ → ℕ) => ∃ u, StrongOn F k u (S m)
  have step (m : ℕ) (k : ℕ → ℕ) (hk : StrictMono k) :
      ∃ j : ℕ → ℕ, StrictMono j ∧ P m (k ∘ j) := by
    have ha : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h1 : 1 ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    have hab := (div_le_one (by positivity : 0 < (m : ℝ) + 1)).mpr h1
    obtain ⟨j, u, hj, hu⟩ := h.extract_on ha (hab.trans h1) hk
    exact ⟨j, hj, u, hu⟩
  have stable (m : ℕ) (k d : ℕ → ℕ) (hP : P m k)
      (hs : ∀ᶠ n in atTop, ∃ i ≥ n, d n = k i) : P m d := by
    obtain ⟨u, hu⟩ := hP
    refine ⟨u, hu.continuous, hu.normalized, fun ε he => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.uniform ε he)
    filter_upwards [hs, eventually_ge_atTop N] with n hn hn'
    obtain ⟨i, hi, eq⟩ := hn
    rw [eq]
    exact hN i (hn'.trans hi)
  obtain ⟨k, hk, hP⟩ := diagonal P step stable
  unfold P at hP
  choose v hv using hP
  have sel (t : ℝ) (ht : 0 < t) : ∃ m, t ∈ S m := by
    obtain ⟨m, hm⟩ := cover t t ht
    exact ⟨m, hm ⟨le_rfl,le_rfl⟩⟩
  choose! i hi using sel
  let u := fun t => v (i t) t
  refine ⟨k, u, hk, fun a b ha _ => ?_⟩
  obtain ⟨m, hm⟩ := cover a b ha
  have eq (t : ℝ) (ht : t ∈ Set.Icc a b) : u t = v m t := by
    have hp := ha.trans_le ht.1
    refine agree_limit (f := fun n => F (k n) t) ?_
      ((hv (i t)).tendsto (hi t hp)) ((hv m).tendsto (hm ht))
    exact (hk.tendsto_atTop.eventually (h.eventually hp)).mono fun _ hn =>
      integrable_normalized hn.1
  refine ⟨((hv m).continuous.mono hm).congr eq, ?_, ?_⟩
  · intro t ht
    rw [eq _ ht]
    exact (hv m).normalized _ (hm ht)
  · intro ε he
    filter_upwards [(hv m).uniform ε he] with n hn
    intro t ht
    rw [eq _ ht]
    exact hn t (hm ht)

private lemma ae_of_fast {Y : ℕ → Density} {y : Density} (hi : Integrable y)
    (h : ∀ᶠ n in atTop, Integrable (Y n) ∧
      lpNorm (Y n - y) 1 volume ≤ (1/2 : ℝ) ^ n) :
    ∀ᵐ v, Tendsto (fun n => Y n v) atTop (𝓝 (y v)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let Z := fun n => Y (n + N) - y
  have hs : ∑' n, eLpNorm (Z n) 1 volume ≠ ⊤ := by
    have hb (n : ℕ) : eLpNorm (Z n) 1 volume ≤ ENNReal.ofReal ((1/2 : ℝ) ^ n) := by
      obtain ⟨hm, he⟩ := hN (n + N) (Nat.le_add_left N n)
      unfold Z
      rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr (hm.sub hi))]
      exact ENNReal.ofReal_le_ofReal (he.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n N)))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hs] with v hv
  exact (tendsto_add_atTop_iff_nat N).mp (tendsto_iff_norm_sub_tendsto_zero.mpr
    hv.tendsto_atTop_zero)

/-- A single thinning gives pointwise convergence for almost every velocity
at each positive time. The exceptional velocity set may depend on time. -/
theorem LocalBounds.extract_ae (h : LocalBounds F A) :
    ∃ (k : ℕ → ℕ) (u : ℝ → LOne), StrictMono k ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → StrongOn F k u (Set.Icc a b)) ∧
      ∀ t : ℝ, 0 < t → ∀ᵐ v, Tendsto (fun n => F (k n) t v) atTop (𝓝 (u t v)) := by
  obtain ⟨k, u, hk, hs⟩ := h.extract
  have hw (m : ℕ) : StrongOn F k u (Set.Icc (1/((m : ℝ)+1)) ((m : ℝ)+1)) := by
    have h1 : 1 ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    exact hs _ _ (by positivity) (((div_le_one (by positivity)).mpr h1).trans h1)
  obtain ⟨j, hj, hfast⟩ := extraction_forall_of_eventually
    (fun m => (hw m).uniform ((1/2 : ℝ) ^ m) (by positivity))
  refine ⟨k ∘ j, u, hk.comp hj, ?_, ?_⟩
  · intro a b ha hab
    have H := hs a b ha hab
    exact ⟨H.continuous, H.normalized, fun ε he => hj.tendsto_atTop.eventually (H.uniform ε he)⟩
  · intro t ht
    apply ae_of_fast (Y := fun n => F ((k ∘ j) n) t) (L1.integrable_coeFn (u t))
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds ht),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop t),
      (hk.comp hj).tendsto_atTop.eventually (h.eventually ht)] with m hl hr hn
    exact ⟨integrable_normalized hn.1, (hfast m t
      ⟨hl, hr.trans (le_add_of_nonneg_right zero_le_one)⟩).1.le⟩

/-- Jointly measurable approximations yield a jointly measurable choice of
limit representative, agreeing with each positive-time L¹ class. -/
theorem joint_representative {k : ℕ → ℕ} {u : ℝ → LOne}
    (hmeas : ∀ n, Measurable (Function.uncurry (F n)))
    (h : ∀ t : ℝ, 0 < t → ∀ᵐ v, Tendsto (fun n => F (k n) t v) atTop (𝓝 (u t v))) :
    ∃ f : Flow, Measurable (Function.uncurry f) ∧
      (∀ t : ℝ, 0 < t → f t =ᵐ[volume] (u t : Density)) ∧
      ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure V)),
        Tendsto (fun n => F (k n) p.1 p.2) atTop (𝓝 (f p.1 p.2)) := by
  let f : Flow := fun t x => limUnder atTop (fun n => F (k n) t x)
  have hm : Measurable (Function.uncurry f) :=
    (StronglyMeasurable.limUnder (l := atTop)
      (fun n => (hmeas (k n)).stronglyMeasurable)).measurable
  have he (t : ℝ) (ht : 0 < t) : f t =ᵐ[volume] (u t : Density) :=
    (h t ht).mono fun _ hx => hx.limUnder_eq
  refine ⟨f, hm, he, ?_⟩
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_tendsto_fun (l := atTop) (fun n => hmeas (k n)) hm)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  filter_upwards [h t ht, he t ht] with x hx eq
  change Tendsto (fun n => F (k n) t x) atTop (𝓝 (f t x))
  rw [eq]
  exact hx

/-- Compactness and Fisher passage on the whole positive time axis. The
subsequence and the limiting weak square-root gradient are independent of
any additional choices of decay envelopes. The hypotheses concern only
density estimates on compact time intervals and pointwise numerical bounds. -/
theorem compact_limit (h : LocalBounds F A) {b : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hb : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, relativeInfo (F n t) (A n t) ≤ b n t)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun n => b n t) atTop (𝓝 (Φ t))) :
    ∃ (k : ℕ → ℕ) (u : ℝ → LOne) (G : ℝ → V → V), StrictMono k ∧
      ContinuousOn u (Set.Ioi 0) ∧
      (∀ a d : ℝ, 0 < a → a ≤ d → StrongOn F k u (Set.Icc a d)) ∧
      (∀ t : ℝ, 0 < t → ∀ᵐ v, Tendsto (fun n => F (k n) t v) atTop (𝓝 (u t v))) ∧
      ∀ t : ℝ, 0 < t → Normalized (u t : Density) ∧ Estimate (u t) (G t) (Φ t) ∧
        ∀ (c : ℕ → ℝ) (L : ℝ), (∀ᶠ n in atTop, relativeInfo (F (k n) t) (A (k n) t) ≤ c n) →
          Tendsto c atTop (𝓝 L) → relativeInfo (u t) (G t) ≤ L := by
  obtain ⟨k, u, hk, hs, hae⟩ := h.extract_ae
  have hn (t : ℝ) (ht : 0 < t) : Normalized (u t : Density) :=
    (hs t t ht le_rfl).normalized _ ⟨le_rfl, le_rfl⟩
  obtain ⟨G, hG⟩ := time_indexed (T := Set.Ioi 0) (F := F ∘ k) (A := A ∘ k)
    (b := b ∘ k) (f := fun t => u t) (Φ := Φ)
    (fun t h' => hk.tendsto_atTop.eventually (h.eventually h')) hn
    (fun t h' => (hs t t h' le_rfl).tendsto ⟨le_rfl, le_rfl⟩)
    (fun t h' => hk.tendsto_atTop.eventually (hb t h'))
    (fun t h' => (ht t h').comp hk.tendsto_atTop)
  refine ⟨k, u, G, hk, ?_, hs, hae, fun t h' => ⟨hn t h', hG t h'⟩⟩
  intro t h'
  have h0 : 0 < t := h'
  have ha : t / 2 < t := half_lt_self h0
  have hd : t < t + 1 := lt_add_one t
  exact ((hs (t/2) (t+1) (half_pos h0) (ha.trans hd).le).continuous.continuousAt
    (Icc_mem_nhds ha hd)).continuousWithinAt

end Fisher.RoughInfo
