-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.CovarianceScore

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Covariance

/-- Euclidean cross product on velocity space. -/
def cross (x u : V) : V := WithLp.toLp 2 (crossProduct x u)

/-- Mixed term in the expansion of the squared cross product. -/
def crossTerm (U : V → V) (p : V × V) : ℝ :=
  ⟪cross (p.1 - p.2) (U p.1), cross (p.1 - p.2) (U p.2)⟫

private def minor (i j : Fin 3) (x u : V) : ℝ := x i * u j - x j * u i

private theorem cross_norm (x u : V) :
    ‖cross x u‖ ^ 2 =
      minor 1 2 x u ^ 2 + minor 2 0 x u ^ 2 + minor 0 1 x u ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private theorem cross_inner (x u w : V) :
    ⟪cross x u, cross x w⟫ = minor 1 2 x u * minor 1 2 x w +
      minor 2 0 x u * minor 2 0 x w + minor 0 1 x u * minor 0 1 x w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  rfl

theorem cross_norm_sq (x u : V) :
    ‖cross x u‖ ^ 2 = ‖x‖ ^ 2 * ‖u‖ ^ 2 - ⟪x, u⟫ ^ 2 := by
  rw [cross_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply]
  simp only [Fin.sum_univ_three, Real.inner_apply, minor]
  ring

private structure Mean {α : Type} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) (a : ℝ) : Prop where
  int : Integrable f ν
  value : (∫ x, f x ∂ν) = a

namespace Mean
variable {α : Type} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ} {a b : ℝ}

private theorem add (hf : Mean ν f a) (hg : Mean ν g b) :
    Mean ν (fun x => f x + g x) (a + b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.value, hg.value]⟩

private theorem sub (hf : Mean ν f a) (hg : Mean ν g b) :
    Mean ν (fun x => f x - g x) (a - b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.value, hg.value]⟩

private theorem scale (hf : Mean ν f a) (c : ℝ) : Mean ν (fun x => c * f x) (c * a) :=
  ⟨hf.int.const_mul c, by rw [integral_const_mul, hf.value]⟩

private theorem prod [IsProbabilityMeasure ν] (hf : Mean ν f a) (hg : Mean ν g b) :
    Mean (ν.prod ν) (fun p => f p.1 * g p.2) (a * b) :=
  ⟨hf.int.mul_prod hg.int, by rw [integral_prod_mul, hf.value, hg.value]⟩

private theorem swap [IsProbabilityMeasure ν] {F : α × α → ℝ} (hf : Mean (ν.prod ν) F a) :
    Mean (ν.prod ν) (fun p => F p.swap) a :=
  ⟨hf.int.swap, (integral_prod_swap F).trans hf.value⟩

private theorem congr (hf : Mean ν f a) (hfg : ∀ x, f x = g x) (hab : a = b) :
    Mean ν g b := (funext hfg : f = g) ▸ hab ▸ hf

end Mean

variable {μ : Measure V} {θ : Fin 3 → ℝ} {U : V → V}

private theorem coord_prod_square (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) (i j : Fin 3) :
    MemLp (fun v : V => v i * v j) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine h₄.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_mul, show ‖v‖ ^ 4 = (‖v‖ * ‖v‖) ^ 2 by ring]
  gcongr
  · exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v i)
  · exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v j)

private theorem minor_times_coord (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ)
    (s : Score μ U) (i j k : Fin 3) :
    Integrable (fun x => minor i j x (U x) * x k) μ := by
  have hi := (coord_prod_square h₄ i k).integrable_mul (s.coord j)
  have hj := (coord_prod_square h₄ j k).integrable_mul (s.coord i)
  refine (hi.sub hj).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, minor]
  ring

private theorem mixed_mean (h : Axes μ θ) (s : Score μ U) (i j : Fin 3) :
    Mean μ (fun x => U x i * x j) (if i = j then -1 else 0) :=
  ⟨(s.coord i).integrable_mul (h.coord j), s.mixed i j⟩

variable [IsProbabilityMeasure μ]

private theorem minor_product (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) (i j : Fin 3) (hij : i ≠ j) :
    Mean (μ.prod μ) (fun p => minor i j (p.1 - p.2) (U p.1) *
      minor i j (p.1 - p.2) (U p.2)) 2 := by
  have hu (k : Fin 3) : Mean μ (fun x => U x k) 0 :=
    ⟨(s.coord k).integrable (by norm_num), s.centered k⟩
  have ht (k : Fin 3) : Mean μ (fun x => minor i j x (U x) * x k)
      (∫ x, minor i j x (U x) * x k ∂μ) := ⟨minor_times_coord h₄ s i j k, rfl⟩
  have ha : Mean μ (fun x => minor i j x (U x)) 0 := by
    refine ((mixed_mean h s j i).sub (mixed_mean h s i j)).congr ?_ ?_
    · intro x
      unfold minor
      ring
    · simp [hij, Ne.symm hij]
  have hz : Mean (μ.prod μ) (fun p => minor i j p.1 (U p.1) * minor i j p.1 (U p.2)) 0 := by
    refine (((ht i).prod (hu j)).sub ((ht j).prod (hu i))).congr ?_ ?_
    · intro p
      unfold minor
      ring
    · ring
  have hii := mixed_mean h s i i
  have hjj := mixed_mean h s j j
  have hji := mixed_mean h s j i
  have hij' := mixed_mean h s i j
  have hb : Mean (μ.prod μ) (fun p => minor i j p.2 (U p.1) * minor i j p.1 (U p.2)) (-2) := by
    refine ((((hji.prod hji).sub (hjj.prod hii)).sub (hii.prod hjj)).add
      (hij'.prod hij')).congr ?_ ?_
    · intro p
      unfold minor
      ring
    · norm_num [hij, Ne.symm hij]
  refine (((hz.sub (ha.prod ha)).sub hb).add hz.swap).congr ?_ ?_
  · intro p
    simp only [minor, PiLp.sub_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  · norm_num

/-- The cross term is absolutely integrable. Each of the three components
contributes two before the minus sign in the dissipation. -/
theorem cross_integral (h : Axes μ θ) (s : Score μ U)
    (h₄ : Integrable (fun v : V => ‖v‖ ^ 4) μ) :
    Integrable (crossTerm U) (μ.prod μ) ∧ (∫ p, crossTerm U p ∂μ.prod μ) = 6 := by
  have he : Mean (μ.prod μ) (crossTerm U) 6 := by
    have hm := minor_product h s h₄
    refine (((hm 1 2 (by decide)).add (hm 2 0 (by decide))).add
      (hm 0 1 (by decide))).congr (fun p => (cross_inner ..).symm) ?_
    norm_num
  exact ⟨he.int, he.value⟩

private theorem minor_diagonal (h : Axes μ θ) (x u : V) (i j : Fin 3) (hij : i ≠ j) :
    Mean μ (fun y => minor i j (x - y) u ^ 2)
      (minor i j x u ^ 2 + θ i * u j ^ 2 + θ j * u i ^ 2) := by
  have hc : Mean μ (fun _ => minor i j x u ^ 2) (minor i j x u ^ 2) :=
    ⟨integrable_const _, by simp⟩
  have hx (k : Fin 3) : Mean μ (fun y => y k) 0 :=
    ⟨(h.coord k).integrable (by norm_num), h.centered k⟩
  have hs (k : Fin 3) : Mean μ (fun y => y k ^ 2) (θ k) :=
    ⟨(h.coord k).integrable_sq, h.variance k⟩
  have hp : Mean μ (fun y => y i * y j) 0 :=
    ⟨(h.coord i).integrable_mul (h.coord j), by simpa [hij] using h.covariance i j⟩
  have hl := ((hx i).scale (u j)).sub ((hx j).scale (u i))
  have hq := (((hs i).scale (u j ^ 2)).add ((hs j).scale (u i ^ 2))).sub
    (hp.scale (2 * u i * u j))
  refine ((hc.sub (hl.scale (2 * minor i j x u))).add hq).congr ?_ ?_
  · intro y
    simp only [minor, PiLp.sub_apply]
    ring
  · ring

/-- Integration in the second velocity, with the first velocity and score fixed. -/
theorem diagonal_slice (h : Axes μ θ) (x u : V) :
    Integrable (fun y => ‖cross (x - y) u‖ ^ 2) μ ∧
    (∫ y, ‖cross (x - y) u‖ ^ 2 ∂μ) = ‖cross x u‖ ^ 2 + weight θ u := by
  have he : Mean μ (fun y => ‖cross (x - y) u‖ ^ 2) (‖cross x u‖ ^ 2 + weight θ u) := by
    have hm := minor_diagonal h x u
    refine (((hm 1 2 (by decide)).add (hm 2 0 (by decide))).add
      (hm 0 1 (by decide))).congr (fun y => (cross_norm ..).symm) ?_
    rw [cross_norm, weight, ← h.trace_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  exact ⟨he.int, he.value⟩

def diagonal (U : V → V) (p : V × V) : ℝ := ‖cross (p.1 - p.2) (U p.1)‖ ^ 2

/-- Rotational part of the score energy, allowed to be infinite. -/
def angular (μ : Measure V) (U : V → V) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (‖cross v (U v)‖ ^ 2) ∂μ

omit [IsProbabilityMeasure μ] in
theorem angular_finite_iff (s : Score μ U) :
    angular μ U ≠ ∞ ↔ Integrable (fun v => ‖cross v (U v)‖ ^ 2) μ := by
  apply lintegral_ofReal_ne_top_iff_integrable _ (Eventually.of_forall fun _ => sq_nonneg _)
  have hu := s.square.aestronglyMeasurable
  simp only [cross_norm_sq]
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem angular_finite (s : Score μ U)
    (hw : Integrable (fun v => ‖v‖ ^ 2 * ‖U v‖ ^ 2) μ) : angular μ U ≠ ∞ := by
  rw [angular_finite_iff s]
  have hu := s.square.aestronglyMeasurable
  refine hw.mono' ?_ (Eventually.of_forall fun v => ?_)
  · simp only [cross_norm_sq]
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cross_norm_sq]
    exact sub_le_self _ (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem diagonal_measurable (s : Score μ U) :
    AEMeasurable (fun p => ENNReal.ofReal (diagonal U p)) (μ.prod μ) := by
  have hu (i : Fin 3) : AEMeasurable (fun p : V × V => U p.1 i) (μ.prod μ) :=
    (s.coord i).aestronglyMeasurable.aemeasurable.comp_fst
  simp only [diagonal, cross_norm, minor, PiLp.sub_apply]
  fun_prop

theorem diagonal_integral (h : Axes μ θ) (s : Score μ U) :
    (∫⁻ p, ENNReal.ofReal (diagonal U p) ∂μ.prod μ) =
      angular μ U + ENNReal.ofReal (∫ v, weight θ (U v) ∂μ) := by
  have hi := weight_integrable θ s.coord
  rw [lintegral_prod _ (diagonal_measurable s), angular,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => weight_nonneg h s (U v)),
    ← lintegral_add_right' _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  obtain ⟨hint, he⟩ := diagonal_slice h x (U x)
  rw [← ENNReal.ofReal_add (sq_nonneg _) (weight_nonneg h s _), ← he,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  rfl

/-- Lifted Maxwell–Landau dissipation of a velocity law and its score. -/
def dissipation (μ : Measure V) (U : V → V) : ℝ≥0∞ :=
  (∫⁻ p : V × V, ENNReal.ofReal (‖cross (p.1 - p.2) (U p.1 - U p.2)‖ ^ 2) ∂μ.prod μ) / 2

theorem pair_expansion (U : V → V) (p : V × V) :
    ‖cross (p.1 - p.2) (U p.1 - U p.2)‖ ^ 2 + 2 * crossTerm U p =
      diagonal U p + diagonal U p.swap := by
  have hsub (x u w : V) : cross x (u - w) = cross x u - cross x w := by
    ext i
    change crossProduct x (u.ofLp - w.ofLp) i = _
    rw [map_sub]
    rfl
  have hneg (x y u : V) : cross (y - x) u = -cross (x - y) u := by
    rw [← neg_sub x y]
    ext i
    change crossProduct (-(x - y).ofLp) u i = _
    rw [map_neg]
    rfl
  simp only [diagonal, crossTerm, Prod.fst_swap, Prod.snd_swap, hsub, norm_sub_sq_real]
  rw [hneg p.1 p.2, norm_neg]
  ring

end Fisher.Covariance
