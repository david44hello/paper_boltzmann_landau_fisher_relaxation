-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Fisher.Representative

/-- Two-sided comparison of the even parts away from the poles. -/
def TwoSided (s : ℝ) (b : Kernel) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,
    A * symm (sinePower s) x ≤ symm b x ∧ symm b x ≤ B * symm (sinePower s) x

variable {s t A B η γ : ℝ} {b d : Kernel}

lemma neg_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : -x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨neg_lt_neg hx.2, by linarith [hx.1]⟩

lemma sinePower_pos (s : ℝ) {x : ℝ} (hx : x < 1) : 0 < sinePower s x :=
  Real.rpow_pos_of_pos (by linarith : 0 < (1 - x) / 2) _

lemma symm_sinePower_pos (s : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < symm (sinePower s) x :=
  div_pos (add_pos (sinePower_pos s hx.2) (sinePower_pos s (neg_mem hx).2)) zero_lt_two

lemma sinePower_mono (hst : s ≤ t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    sinePower s x ≤ sinePower t x := by
  unfold sinePower
  exact Real.rpow_le_rpow_of_exponent_ge (by linarith [hx.2]) (by linarith [hx.1])
    (by linarith)

lemma symm_sinePower_mono (hst : s ≤ t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    symm (sinePower s) x ≤ symm (sinePower t) x :=
  div_le_div_of_nonneg_right
    (add_le_add (sinePower_mono hst hx) (sinePower_mono hst (neg_mem hx))) zero_le_two

theorem symm_perturb (b : Kernel) (η x : ℝ) :
    symm (perturb b η) x = symm b x + η * symm (sinePower (3 / 4)) x := by
  unfold symm perturb
  ring

theorem TwoSided.perturb_bounds (h : TwoSided s b A B) (hs : s ≤ 3 / 4)
    (η : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    η * symm (sinePower (3 / 4)) x ≤ symm (perturb b η) x ∧
    symm (perturb b η) x ≤ (B + η) * symm (sinePower (3 / 4)) x := by
  obtain ⟨hA, hB, hb⟩ := h
  rw [symm_perturb, add_mul]
  exact ⟨le_add_of_nonneg_left ((mul_pos hA (symm_sinePower_pos s hx)).le.trans (hb x hx).1),
    add_le_add_left ((hb x hx).2.trans (mul_le_mul_of_nonneg_left
      (symm_sinePower_mono hs hx) hB.le)) _⟩

theorem TwoSided.perturb (h : TwoSided s b A B) (hs : s ≤ 3 / 4) (hη : 0 < η) :
    TwoSided (3 / 4) (perturb b η) η (B + η) :=
  ⟨hη, add_pos h.2.1 hη, fun _ hx => h.perturb_bounds hs η hx⟩

theorem angular_add_mul (hb : AngularKernel b) (hd : AngularKernel d) (hη : 0 ≤ η) :
    AngularKernel (fun x => b x + η * d x) := by
  refine ⟨hb.1.add (measurable_const.mul hd.1), fun x hx =>
    add_nonneg (hb.2.1 x hx) (mul_nonneg hη (hd.2.1 x hx)), ?_⟩
  simp only [mul_add, mul_left_comm (1 - _ ^ 2) η]
  exact hb.2.2.integrable.add (hd.2.2.integrable.const_mul η)

theorem B₂_add_mul (hb : AngularKernel b) (hd : AngularKernel d) (η : ℝ) :
    B₂ (fun x => b x + η * d x) = B₂ b + η * B₂ d := by
  simp only [B₂, mul_add, mul_left_comm (1 - _ ^ 2) η]
  rw [integral_add hb.2.2.integrable (hd.2.2.integrable.const_mul η), integral_const_mul]
  ring

theorem angular_perturb (hb : AngularKernel b) (hp : AngularKernel (sinePower (3 / 4)))
    (hη : 0 ≤ η) : AngularKernel (perturb b η) :=
  angular_add_mul hb hp hη

theorem B₂_perturb (hb : AngularKernel b) (hp : AngularKernel (sinePower (3 / 4)))
    (η : ℝ) : B₂ (perturb b η) = B₂ b + η * B₂ (sinePower (3 / 4)) :=
  B₂_add_mul hb hp η

lemma B₂_nonneg (hb : AngularKernel b) : 0 ≤ B₂ b := by
  apply div_nonneg _ zero_le_two
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact mul_nonneg (by nlinarith [hx.1, hx.2]) (hb.2.1 x hx)

theorem allowed_perturb (hb : (Collision.boltzmann b).allowed γ)
    (hp : AngularKernel (sinePower (3 / 4))) (hη : 0 ≤ η) :
    (Collision.boltzmann (perturb b η)).allowed γ := by
  obtain ⟨hγ, hγ', h, hpos⟩ := hb
  refine ⟨hγ, hγ', angular_perturb h hp hη, ?_⟩
  rw [B₂_perturb h hp]
  exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hη (B₂_nonneg hp))

theorem tendsto_B₂_perturb (hb : AngularKernel b) (hp : AngularKernel (sinePower (3 / 4)))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => B₂ (perturb b (u n))) atTop (𝓝 (B₂ b)) := by
  simp only [B₂_perturb hb hp]
  simpa using (tendsto_const_nhds (x := B₂ b)).add (hu.mul_const (B₂ (sinePower (3 / 4))))

/-- Starting at index one gives positive comparison constants at every stage. -/
def approx (b : Kernel) (n : ℕ) : Kernel := perturb b (1 / (n + 1 : ℝ))

theorem verySoft_approx (hl : -3 < γ) (hu : γ + 2 * s ≤ -2) (h : TwoSided s b A B)
    (hb : AngularKernel b) (hp : AngularKernel (sinePower (3 / 4))) :
    -2 < γ + 2 * (3 / 4 : ℝ) ∧
    (∀ n : ℕ, AngularKernel (approx b n) ∧
      TwoSided (3 / 4) (approx b n) (1 / (n + 1 : ℝ)) (B + 1 / (n + 1 : ℝ))) ∧
    Tendsto (fun n => B₂ (approx b n)) atTop (𝓝 (B₂ b)) :=
  ⟨by linarith, fun n => ⟨angular_perturb hb hp (by positivity),
    h.perturb (by linarith) (by positivity)⟩,
    tendsto_B₂_perturb hb hp tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Fisher.Representative
