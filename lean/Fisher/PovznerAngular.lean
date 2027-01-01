-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

/-- The energy variable, including the unit shift in the moment. -/
def s (v : V) := 1 + ‖v‖ ^ 2

lemma one_le_s (v : V) : 1 ≤ s v := le_add_of_nonneg_right (sq_nonneg _)

lemma s_pos (v : V) : 0 < s v := zero_lt_one.trans_le (one_le_s v)

lemma s_pow (v : V) (k : ℝ) : s v ^ k = bracket v ^ (2 * k) := by
  rw [Real.rpow_mul (by unfold bracket; positivity), Real.rpow_two, bracket,
    Real.sq_sqrt (by positivity), s]

/-- The tangent bound for real powers, in a form symmetric in the increment. -/
lemma tangent {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 ≤ p) :
    y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
  have h := one_add_mul_self_le_rpow_one_add
    (s := x / y - 1) (by linarith [div_pos hx hy]) hp
  rw [add_sub_cancel, Real.div_rpow hx.le hy.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hy p)).mp h
  rw [Real.rpow_sub_one hy.ne']
  field_simp at h' ⊢
  linarith

lemma slope_bound {x y p A : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (ha : (max x y) ^ (p - 1) ≤ A) :
    |y ^ p - x ^ p| ≤ (p + 1) * A * |y - x| := by
  have aux : ∀ u v : ℝ, 0 < u → u ≤ v → v ^ (p-1) ≤ A →
      v ^ p - u ^ p ≤ (p + 1) * A * (v - u) := by
    intro u v hu huv hvA
    have hv := hu.trans_le huv
    have hvp := Real.rpow_pos_of_pos hv (p-1)
    have hA := hvp.trans_le hvA
    rcases le_total 1 p with h | h
    · refine (tangent hu hv h).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hvA hvp.le
        (by linarith)) (sub_nonneg.mpr huv)
    · have hl := Real.rpow_le_rpow_of_nonpos hu huv (sub_nonpos.mpr h)
      have hh := mul_le_mul_of_nonneg_right hl hu.le
      rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne'] at hh
      have he : v ^ (p-1) * v = v ^ p := by
        rw [Real.rpow_sub_one hv.ne', div_mul_cancel₀ _ hv.ne']
      calc
        _ ≤ v ^ (p-1) * (v-u) := by linarith
        _ ≤ (p+1)*A*(v-u) := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_pos hp hA]) (sub_nonneg.mpr huv)
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx.le h hp.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_right h] at ha
    exact aux x y hx h ha
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hy.le h hp.le)), abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_left h] at ha
    exact aux y x hy h ha

/-- Quadratic upper expansion. Only the larger of the two bases enters the
curvature bound, including when the second derivative is singular at zero. -/
theorem power_upper {x y k A : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 1 < k)
    (ha : (max x y) ^ (k - 2) ≤ A) :
    y ^ k ≤ x ^ k + k * x ^ (k - 1) * (y - x) + k^2 * A * (y - x)^2 := by
  have hp : 0 < k - 1 := by linarith
  have h := slope_bound hx hy hp (A := A) (by rwa [show k - 1 - 1 = k - 2 by ring])
  rw [sub_add_cancel] at h
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (y-x))
  rw [← abs_mul, mul_assoc, ← sq, sq_abs] at h'
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h') (show 0 ≤ k by linarith)
  linarith [tangent hx hy hk.le]


def mix (x y c : ℝ) := (x+y)/2 + c*((x-y)/2)

def gap (k x y : ℝ) := x^k + y^k - 2*((x+y)/2)^k

def curvature (k x y : ℝ) := if 2 ≤ k then (x+y)^(k-2) else (min x y)^(k-2)

lemma curvature_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℝ) :
    0 < curvature k x y := by unfold curvature; split <;> positivity

lemma mix_bounds {c : ℝ} (hc : |c| ≤ 1) (x y : ℝ) :
    min x y ≤ mix x y c ∧ mix x y c ≤ max x y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  unfold mix
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

lemma gap_nonneg {k x y : ℝ} (hk : 1 < k) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ gap k x y := by
  have h := (convexOn_rpow hk.le).2 (show x ∈ Ici (0:ℝ) from hx.le)
    (show y ∈ Ici (0:ℝ) from hy.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*x + 1/2*y = (x+y)/2 by ring] at h
  unfold gap
  linarith

/-- The longitudinal part of the collision dissipates a fraction of the
midpoint convexity gap, uniformly in the sign of the cosine. -/
theorem longitudinal {k x y c : ℝ} (hk : 1 < k) (hx : 0 < x) (hy : 0 < y)
    (hc : |c| ≤ 1) :
    mix x y c ^ k + mix y x c ^ k - (x^k + y^k) ≤ -(1-c^2) * gap k x y / 2 := by
  have aux : ∀ u v : ℝ, 0 < u → 0 < v →
      mix u v |c| ^ k ≤ |c| * u^k + (1-|c|)*((u+v)/2)^k := by
    intro u v hu hv
    have h := (convexOn_rpow hk.le).2 (show u ∈ Ici (0:ℝ) from hu.le)
      (show (u+v)/2 ∈ Ici (0:ℝ) from (by change 0 ≤ _; positivity))
      (abs_nonneg c) (sub_nonneg.mpr hc) (by ring)
    convert h using 2
    simp only [smul_eq_mul, mix]
    ring
  have ha := aux x y hx hy
  have hb := aux y x hy hx
  rw [add_comm y x] at hb
  have he : mix x y c ^ k + mix y x c ^ k = mix x y |c| ^ k + mix y x |c| ^ k := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, show mix x y (-c) = mix y x c by unfold mix; ring,
      show mix y x (-c) = mix x y c by unfold mix; ring, add_comm]
  rw [he]
  have hd := mul_nonneg (sq_nonneg (1-|c|)) (gap_nonneg hk hx hy)
  rw [sub_sq, sq_abs] at hd
  unfold gap at *
  linarith

lemma curvature_bound {x y z k c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : |c| ≤ 1) (hz : z ≤ x + y) :
    max (mix x y c) z ^ (k-2) ≤ curvature k x y := by
  obtain ⟨ha,hb⟩ := mix_bounds hc x y
  have hl := ha.trans (le_max_left _ z)
  have hm := lt_min hx hy
  unfold curvature
  split
  · exact Real.rpow_le_rpow (hm.trans_le hl).le
      (max_le (hb.trans (max_le (by linarith) (by linarith))) hz) (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos hm hl (by linarith)


/-- Squared area of the parallelogram spanned by the velocities. -/
def areaSq (v w : V) := ‖v‖^2 * ‖w‖^2 - ⟪v,w⟫^2

lemma areaSq_le (v w : V) : areaSq v w ≤ s v * s w := by
  unfold areaSq s
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ⟪v,w⟫]

lemma areaSq_le_dist (v w : V) : areaSq v w ≤ s w * ‖v-w‖^2 := by
  have h : areaSq v w = ‖w‖^2 * ‖v-w‖^2 - (⟪v,w⟫ - ‖w‖^2)^2 := by
    unfold areaSq
    rw [norm_sub_sq_real]
    ring
  rw [h,s]
  linarith [sq_nonneg (⟪v,w⟫ - ‖w‖^2), sq_nonneg ‖v-w‖]

def changePower (k : ℝ) (v w : V) (ω : Sphere) :=
  s (post v w ω)^k + s (post v w (-ω))^k - (s v^k + s w^k)

def deviation (v w : V) (c : ℝ) (ω : Sphere) :=
  s (post v w ω) - mix (s v) (s w) c

lemma post_sum (v w : V) (ω : Sphere) :
    s (post v w ω) + s (post v w (-ω)) = s v + s w := by
  unfold s
  linarith [(post_conserves v w ω).2]

theorem directional {k c : ℝ} (hk : 1 < k) (hc : |c| ≤ 1) (v w : V) (ω : Sphere) :
    changePower k v w ω ≤
      -(1-c^2) * gap k (s v) (s w) / 2 +
      k * (mix (s v) (s w) c ^ (k-1) - mix (s w) (s v) c ^ (k-1)) * deviation v w c ω +
      2 * k^2 * curvature k (s v) (s w) * deviation v w c ω ^ 2 := by
  have h := post_sum v w ω
  have hv := s_pos (post v w ω)
  have hw := s_pos (post v w (-ω))
  have pos := fun (u t : V) =>
    (lt_min (s_pos u) (s_pos t)).trans_le (mix_bounds hc (s u) (s t)).1
  have h₁ := power_upper (pos v w) hv hk
    (curvature_bound (s_pos v) (s_pos w) hc (by linarith))
  have h₂ := power_upper (pos w v) hw hk
    (curvature_bound (s_pos w) (s_pos v) hc (by linarith))
  have hs : curvature k (s w) (s v) = curvature k (s v) (s w) := by
    unfold curvature
    rw [min_comm, add_comm (s w)]
  have he : s (post v w (-ω)) - mix (s w) (s v) c = -deviation v w c ω := by
    unfold deviation mix
    linarith
  rw [he, hs] at h₂
  rw [show s (post v w ω) - mix (s v) (s w) c = deviation v w c ω from rfl] at h₁
  unfold changePower
  linarith [longitudinal hk (s_pos v) (s_pos w) hc]

/-- The two scalar identities for uniform azimuth at fixed scattering cosine.
The measure is on the outgoing direction itself. -/
structure Azimuth (v w : V) (c : ℝ) (μ : Measure Sphere) : Prop where
  prob : IsProbabilityMeasure μ
  centered : ∫ ω, deviation v w c ω ∂μ = 0
  variance : ∫ ω, deviation v w c ω ^ 2 ∂μ = (1-c^2) * areaSq v w / 2

def envelope (k : ℝ) (v w : V) :=
  k^2 * curvature k (s v) (s w) * areaSq v w - gap k (s v) (s w) / 2

lemma continuous_s : Continuous s := by unfold s; fun_prop

lemma continuous_post (v w : V) : Continuous (post v w) := by unfold post; fun_prop

lemma continuous_changePower (k : ℝ) (v w : V) : Continuous (changePower k v w) := by
  unfold changePower
  exact (((continuous_s.comp (continuous_post v w)).rpow_const (fun _ => Or.inl
    (s_pos _).ne')).add ((continuous_s.comp ((continuous_post v w).comp continuous_neg)).rpow_const
    (fun _ => Or.inl (s_pos _).ne'))).sub continuous_const

/-- Elementary Povzner bound at a fixed scattering cosine. -/
theorem azimuthal_bound {k c : ℝ} {v w : V} {μ : Measure Sphere} (hk : 1 < k)
    (hc : |c| ≤ 1) (hμ : Azimuth v w c μ) :
    (∫ ω, changePower k v w ω ∂μ) ≤ (1-c^2) * envelope k v w := by
  let _ := hμ.prob
  have hi : ∀ g : Sphere → ℝ, Continuous g → Integrable g μ :=
    fun _ hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Continuous (deviation v w c) :=
    (continuous_s.comp (continuous_post v w)).sub continuous_const
  have hi₁ := hi _ hd
  have hi₂ : Integrable (fun ω => deviation v w c ω ^ 2) μ := hi _ (hd.pow 2)
  refine (integral_mono (hi _ (continuous_changePower k v w))
    ((integrable_const _ |>.add (hi₁.const_mul _)).add (hi₂.const_mul _))
    (directional hk hc v w)).trans ?_
  rw [integral_add' ((integrable_const _).add (hi₁.const_mul _)) (hi₂.const_mul _),
    integral_add' (integrable_const _) (hi₁.const_mul _), integral_const_mul, integral_const_mul,
    hμ.centered, hμ.variance, integral_const, probReal_univ, one_smul]
  unfold envelope
  exact le_of_eq (by ring)

/-- Polar integration with the original kernel is equivalent to using its
even part on the symmetrized test. -/
def angular (μ : V → V → ℝ → Measure Sphere) (k : ℝ) (b : Kernel) (v w : V) :=
  (∫ c in Icc (-1:ℝ) 1, b c * ∫ ω, changePower k v w ω ∂μ v w c) / 2

def AngularData (μ : V → V → ℝ → Measure Sphere) (k : ℝ) (b : Kernel) : Prop :=
  ∀ v w : V, (∀ c ∈ Icc (-1:ℝ) 1, Azimuth v w c (μ v w c)) ∧
    IntegrableOn (fun c => b c * ∫ ω, changePower k v w ω ∂μ v w c) (Icc (-1:ℝ) 1)

theorem angular_bound {μ : V → V → ℝ → Measure Sphere} {k : ℝ} {b : Kernel}
    (hk : 1 < k) (hb : AngularKernel b) (hμ : AngularData μ k b) (v w : V) :
    angular μ k b v w ≤ B₂ b * envelope k v w := by
  unfold angular B₂
  rw [div_mul_eq_mul_div, ← integral_mul_const]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine integral_mono_ae (hμ v w).2 (hb.2.2.integrable.mul_const _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc)] with c hc
  exact (mul_le_mul_of_nonneg_left (azimuthal_bound hk (abs_le.mpr hc) ((hμ v w).1 c hc))
    (hb.2.1 c hc)).trans (le_of_eq (by ring))

end Fisher.Povzner
