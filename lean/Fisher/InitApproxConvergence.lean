-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.InitApproxNormalize
public import Fisher.InitApproxSmooth

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.InitApprox

open Sobolev Sobolev.Gaussian

lemma recovery_of_bound {F B : Density} {G : ℕ → Density}
    (hf : Integrable F) (hg : ∀ n, AEStronglyMeasurable (G n) volume)
    (hb : Integrable B) (h : ∀ n, ∀ᵐ v, ‖G n v‖ ≤ B v)
    (ht : ∀ᵐ v, Tendsto (fun n => G n v) atTop (𝓝 (F v))) : Recovery F G := by
  refine ⟨hf, fun n => hb.mono' (hg n) (h n),
    tendsto_integral_of_dominated_convergence B hg hb h ht, ?_⟩
  rw [show (0 : ℝ) = ∫ _ : V, (0 : ℝ) from integral_zero V ℝ |>.symm]
  refine tendsto_integral_of_dominated_convergence (B + fun v => ‖F v‖)
    (fun n => ((hg n).sub hf.aestronglyMeasurable).norm) (hb.add hf.norm) ?_ ?_
  · intro n
    filter_upwards [h n] with v hv
    change ‖‖G n v - F v‖‖ ≤ B v + ‖F v‖
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add_left hv _)
  · filter_upwards [ht] with v hv
    simpa only [sub_self, norm_zero, Real.norm_eq_abs, abs_zero] using
      (hv.sub_const (F v)).norm

/-- A common excess bound by a Maxwellian times an L² error, with room for
the Maxwellian reserve used to restore the constraints. -/
structure Controlled (f : Density) (g : ℕ → Density) (d : Density) : Prop where
  normalized : Normalized f
  error : MemLp d 2 volume
  error_bound : (∫ v, d v ^ 2) ≤ 4
  continuous : ∀ n, Continuous (g n)
  nonneg : ∀ n v, 0 ≤ g n v
  bound : ∀ᵐ v, ∀ n, g n v ≤ f v + (d v + 2) * gauss v
  limit : ∀ᵐ v, Tendsto (fun n => g n v) atTop (𝓝 (f v))

variable {f d w : Density} {g : ℕ → Density}

def majorant (f d : Density) : Density := fun v => f v + (3 + d v ^ 2) * gauss v

lemma Controlled.le_majorant (h : Controlled f g d) :
    ∀ᵐ v, ∀ n, g n v ≤ majorant f d v := by
  filter_upwards [h.bound] with v hv
  intro n
  exact (hv n).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (d v - 1/2)] : d v + 2 ≤ 3 + d v ^ 2) (gauss_pos v).le) _)

lemma majorant_integrable (hd : MemLp d 2 volume) (hw : GaussianWeight w)
    (hf : Integrable (fun v => w v * f v)) :
    Integrable (fun v => w v * majorant f d v) := by
  obtain ⟨C, hC⟩ := hw.bounded
  have hi := hd.integrable_sq.bdd_mul hw.integrable.aestronglyMeasurable (.of_forall hC)
  refine (hf.add ((hw.integrable.const_mul 3).add hi)).congr (.of_forall fun v => ?_)
  simp only [Pi.add_apply, majorant]
  ring

theorem Controlled.weighted (h : Controlled f g d) (hw : GaussianWeight w)
    (hf : Integrable (fun v => w v * f v)) :
    Recovery (fun v => w v * f v) (fun n v => w v * g n v) := by
  refine recovery_of_bound hf (fun n => (hw.cont.mul (h.continuous n)).aestronglyMeasurable)
    (majorant_integrable h.error hw hf).norm ?_ ?_
  · intro n
    filter_upwards [h.le_majorant] with v hv
    change ‖w v * g n v‖ ≤ ‖w v * majorant f d v‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (h.nonneg n v),
      Real.norm_of_nonneg ((h.nonneg n v).trans (hv n))]
    exact mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)
  · filter_upwards [h.limit] with v hv using hv.const_mul (w v)

lemma GaussianWeight.le_sup (hw : GaussianWeight w) (v : V) :
    ‖w v * gauss v‖ ≤ ⨆ x, ‖w x * gauss x‖ := by
  obtain ⟨C, hC⟩ := hw.bounded
  exact le_ciSup (f := fun x => ‖w x * gauss x‖)
    ⟨C, Set.forall_mem_range.mpr hC⟩ v

lemma GaussianWeight.error_nonneg (hw : GaussianWeight w) : 0 ≤ weightError w := by
  have h := (norm_nonneg _).trans (hw.le_sup 0)
  unfold weightError
  positivity

/-- An estimate uniform in the datum and the index, including the first
terms of the sequence. -/
theorem Controlled.moment_bound (h : Controlled f g d) (hw : GaussianWeight w)
    (hp : ∀ v, 0 ≤ w v) (hf : Integrable (fun v => w v * f v)) (n : ℕ) :
    (∫ v, w v * g n v) ≤ (∫ v, w v * f v) + weightError w := by
  let C := ⨆ x, ‖w x * gauss x‖
  have hc : 0 ≤ C := (norm_nonneg _).trans (hw.le_sup 0)
  have he := h.error.integrable_sq.const_mul C
  have hm := hw.integrable.const_mul 3
  have hs : Integrable (fun v => 3 * (w v * gauss v) + C * d v ^ 2) := hm.add he
  have i := (h.weighted hw hf).integrable n
  calc
    _ ≤ ∫ v, w v * f v + (3 * (w v * gauss v) + C * d v ^ 2) := by
      apply integral_mono_ae i (hf.add hs)
      filter_upwards [h.le_majorant] with v hv
      simp only [Pi.add_apply]
      have hb : w v * gauss v ≤ C := (le_abs_self _).trans (hw.le_sup v)
      have hl := mul_le_mul_of_nonneg_left (hv n) (hp v)
      unfold majorant at hl
      linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (d v))]
    _ ≤ _ := by
      rw [integral_add hf hs, integral_add hm he, integral_const_mul,
        integral_const_mul]
      unfold weightError
      change _ ≤ _ + (3 * |∫ v, w v * gauss v| + 4 * C)
      linarith [le_abs_self (∫ v, w v * gauss v), mul_le_mul_of_nonneg_left h.error_bound hc]

lemma Controlled.data_limit (h : Controlled f g d) :
    Tendsto (fun n => data (g n)) atTop (𝓝 target) := by
  rw [← data_of_normalized h.normalized]
  have hi := majorant_integrable h.error quadratic_weight (quadratic_int_of_normalized h.normalized)
  unfold data
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((h.continuous n).smul continuous_invariants).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [h.le_majorant] with v hv
    change ‖g n v • invariants v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (h.nonneg n v), mul_comm]
    exact mul_le_mul (norm_invariants v) (hv n) (h.nonneg n v) (by positivity)
  · filter_upwards [h.limit] with v hv using hv.smul_const (invariants v)

/-- Exact normalization of a smooth approximation with simultaneous
pointwise convergence and a common bound independent of all weights. -/
theorem controlled_approximation (hf : Normalized f) :
    ∃ (g : ℕ → Density) (d : Density), (∀ n, Prepared (g n)) ∧ Controlled f g d := by
  obtain ⟨k, d, hd, hnorm, hk, h⟩ := compact_ratios hf
  let a := fun n => ((k n).val : Density) * gauss
  have ha : Controlled f a d := by
    refine ⟨hf, hd, hnorm, fun n => (k n).val.continuous.mul continuous_gauss,
      fun n v => mul_nonneg (hk n v) (gauss_pos v).le, ?_, h.mono fun _ hv => hv.2⟩
    filter_upwards [h] with v hv
    intro n
    exact (hv.1 n).trans (by nlinarith [gauss_pos v])
  obtain ⟨g, hg, hbound, hlim⟩ := normalize_sequence k hk ha.data_limit
  refine ⟨g, d, hg, hf, hd, hnorm, fun n => (hg n).smooth.continuous,
    fun n v => ((hg n).positive v).le, ?_, ?_⟩
  · filter_upwards [h] with v hv
    intro n
    linarith [hv.1 n, hbound n v]
  · filter_upwards [h] with v hv using hlim v _ hv.2

end Fisher.InitApprox
