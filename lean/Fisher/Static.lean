-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Exact
public import Fisher.Holder
public import Fisher.Sobolev

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Covariance

variable {f : Density} {H q : ℝ}

theorem classical_root (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : MemLp (gradient (rootD f)) 2 volume) :
    RootGrad f (gradient (rootD f)) := by
  have hs : ContDiff ℝ ∞ (rootD f) := hf.sqrt (fun v => (hp v).ne')
  refine ⟨Sobolev.weak_of_classical (hs.differentiable (by simp)) ?_ ?_, hi⟩
  · exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hs.continuous_fderiv (by simp))
  · intro v w
    rw [inner_gradient_left]
    rfl

theorem score_eq (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v) :
    rootScore f (gradient (rootD f)) = gradient (logD f) := by
  funext v
  apply ext_inner_right ℝ
  intro w
  rw [rootScore, real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  have hs := (hf v).hasFDerivAt.sqrt (hp v).ne'
  have hl := (hf v).hasFDerivAt.log (hp v).ne'
  unfold rootD logD
  rw [hs.fderiv, hl.fderiv]
  have h₁ := hp v
  have h₂ := Real.sqrt_pos.mpr h₁
  simp
  field_simp
  rw [Real.sq_sqrt h₁.le, mul_comm]

def PairIntegrable (f : Density) : Prop :=
  Integrable (fun z : V × V => Holder.pairScoreSq f z * (f z.1 * f z.2))

theorem pair_coercivity (hn : Normalized f) (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hg : RootGrad f (gradient (rootD f))) (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v))
    (hi : PairIntegrable f) (hH : entropy f ≤ H) :
    2 * (Real.exp (-H) / Real.sqrt 3) * smoothInfo f ≤
      1 / 2 * ∫ z : V × V, Holder.pairScoreSq f z * (f z.1 * f z.2) := by
  have he := (exact_coercivity hn hg h₄).2.2
  rw [dissipation_density hn, score_eq hf hp] at he
  have hpos (z : V × V) : 0 ≤ Holder.pairScoreSq f z * (f z.1 * f z.2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp _).le (hp _).le)
  have hd : (∫⁻ p : V × V, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        ENNReal.ofReal (‖cross (p.1 - p.2) (gradient (logD f) p.1 - gradient (logD f) p.2)‖ ^ 2)
          ∂(volume.prod volume)) =
      ENNReal.ofReal (∫ z : V × V, Holder.pairScoreSq f z * (f z.1 * f z.2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)]
    apply lintegral_congr
    intro z
    rw [mul_comm (Holder.pairScoreSq f z), ENNReal.ofReal_mul (mul_nonneg (hp _).le (hp _).le),
      ENNReal.ofReal_mul (hp _).le]
    rfl
  rw [hd] at he
  have hpos' : 0 ≤ ∫ z : V × V, Holder.pairScoreSq f z * (f z.1 * f z.2) :=
    integral_nonneg (fun z => hpos z)
  have he' := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hpos', ENNReal.toReal_ofReal (by
    have hinfo : 0 ≤ relativeInfo f (gradient (rootD f)) := integral_nonneg fun _ => sq_nonneg _
    positivity)] at he'
  norm_num at he'
  have hmon := Real.exp_le_exp.mpr (neg_le_neg hH)
  have hInfo : 0 ≤ smoothInfo f := integral_nonneg fun _ => sq_nonneg _
  calc
    _ = 2 / Real.sqrt 3 * Real.exp (-H) * smoothInfo f := by ring
    _ ≤ 2 / Real.sqrt 3 * Real.exp (-entropy f) * smoothInfo f := by gcongr
    _ ≤ _ := by rw [one_div, inv_mul_eq_div]; exact he'

theorem fiber_control (hn : Normalized f) (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : MemLp (gradient (rootD f)) 2 volume)
    (h₄ : Integrable (fun v => ‖v‖ ^ 4 * f v)) (hm : Integrable (fun v => ‖v‖ ^ q * f v))
    (hj : PairIntegrable f) (hH : entropy f ≤ H) :
    Holder.FiberControl f (Holder.angularInfo f) H q := by
  have hg := classical_root hf hp hi
  obtain ⟨C,_,h⟩ := Sobolev.time_slice
  have hI := (h f _ _ _ hn hg le_rfl le_rfl).info_int
  exact Holder.FiberControl.of_pair_coercivity hn hf.continuous hp hI hm hj
    (pair_coercivity hn (hf.differentiable (by simp)) hp hg h₄ hj hH)

end Fisher
