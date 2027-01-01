-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.RoundGrad
public import Fisher.RoundSmooth
public import Fisher.Variation
public import Fisher.HeatSphere

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Variation
variable {f g : Density}

/-- The weighted divergence follows by moving the Laplacian through a
smooth test and using the differential of the logarithm. -/
theorem weighted_green (hf : PositiveSphere f) (hg : Smooth g) :
    weighted f (lap g) = -paired f (logD f) g := by
  rw [weighted, green hg (Smooth.one hf.1)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [score_mul hf x, real_inner_smul_right, real_inner_comm]
  exact mul_comm _ _

theorem transfer_lap (hf : PositiveSphere f) (hg : Smooth g) :
    (∫ x : Sphere, g x * lap f x ∂surf) = weighted f (lap g) := by
  have hg' := green (show Smooth f from hf.1) hg.one
  have h := green hg (Smooth.one hf.1)
  unfold Green at hg' h
  simp_rw [mul_comm (g _)]
  rw [hg',weighted,h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

def LogLap (f : Density) : Prop :=
  ∀ x : Sphere, lap f x = (lap (logD f) x + qGrad (logD f) x) * f x

theorem lap_ibp (hf : PositiveSphere f) (hl : LogLap f) :
    weighted f (lap (qGrad (logD f))) = mixed f + quartic f := by
  have hs := log_smooth hf
  have hq := (round_smooth hs).2.1
  have hfc := (Smooth.one hf.1).cont
  have hqc := hq.one.cont
  rw [← transfer_lap hf hq, mixed,quartic,weighted,weighted,
    ← integral_add]
  case hf => exact int_sphere ((hs.laplacian.mul hqc).mul hfc)
  case hg => exact int_sphere ((hqc.pow 2).mul hfc)
  apply integral_congr_ae
  filter_upwards with x
  rw [hl]
  ring

theorem grad_ibp (hf : PositiveSphere f) (hl : LogLap f) :
    paired f (logD f) (lap (logD f)) = -(lap2 f + mixed f) := by
  have hs := log_smooth hf
  have hlap := (round_smooth hs).1
  have hq := (round_smooth hs).2.1
  have hfc := (Smooth.one hf.1).cont
  rw [← neg_eq_iff_eq_neg, ← weighted_green hf hlap,← transfer_lap hf hlap,
    lap2,mixed,weighted,weighted,
    ← integral_add]
  case hf => exact int_sphere ((hs.laplacian.pow 2).mul hfc)
  case hg => exact int_sphere ((hs.laplacian.mul hq.one.cont).mul hfc)
  apply integral_congr_ae
  filter_upwards with x
  rw [hl]
  ring

theorem round_split (hf : PositiveSphere f) : gammaTwo f = hessianTerm f + sFisher f := by
  have h := round_smooth (log_smooth hf)
  have hc := (Smooth.one hf.1).cont
  unfold gammaTwo hessianTerm weighted sFisher
  simp_rw [add_mul]
  exact integral_add (int_sphere (h.2.2.1.one.cont.mul hc)) (int_sphere (h.2.1.one.cont.mul hc))

theorem root_info (hf : PositiveSphere f) : 4 * rootEnergy f = sFisher f := by
  rw [rootEnergy, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => root_gradient_square hf x)

def firstTest (f : Density) : Density :=
  fun x => -2 * lap (logD f) x - qGrad (logD f) x

theorem firstTest_smooth (hf : PositiveSphere f) : Smooth (firstTest f) := by
  have hs := round_smooth (log_smooth hf)
  exact fun x => (contDiffAt_const.mul (hs.1 x)).sub (hs.2.1 x)

/-- The classical spherical Bochner identity in weak form with test density f. -/
def WeightedBochner (f : Density) : Prop :=
  1/2 * weighted f (lap (qGrad (logD f))) =
    gammaTwo f + paired f (logD f) (lap (logD f))

theorem heat_variation (hf : PositiveSphere f) (hb : WeightedBochner f) :
    (∫ x : Sphere, firstTest f x * lap f x ∂surf) = -2 * gammaTwo f := by
  have h := round_smooth (log_smooth hf)
  have hl := (Smooth.laplacian (show Smooth f from hf.1))
  unfold firstTest
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub, integral_const_mul,
    transfer_lap hf h.1, transfer_lap hf h.2.1, weighted_green hf h.1]
  case hf => exact int_sphere ((continuous_const (y := (-2:ℝ))).mul (h.1.one.cont.mul hl))
  case hg => exact int_sphere (h.2.1.one.cont.mul hl)
  unfold WeightedBochner at hb
  linarith only [hb]

/-- A differentiable Fisher functional has the derivative of its supporting
affine functional at the point of contact. -/
theorem heat_fisher_derivative {F : Flow} {t : ℝ} (ht : 0 < t)
    (hp : ∀ r > 0, PositiveSphere (F r)) (hb : WeightedBochner (F t))
    (hd : DifferentiableAt ℝ (fun r => sFisher (F r)) t)
    (hw : ∀ φ : Density, Smooth φ →
      HasDerivAt (fun r => ∫ x : Sphere, φ x * F r x ∂surf)
        (∫ x : Sphere, φ x * lap (F t) x ∂surf) t) :
    HasDerivAt (fun r => sFisher (F r)) (-2 * gammaTwo (F t)) t := by
  let φ := firstTest (F t)
  have hf := hp t ht
  have hs := firstTest_smooth hf
  have hi (r : ℝ) (hr : 0 < r) :=
    int_sphere (hs.one.cont.mul (Smooth.one (hp r hr).1).cont)
  have hmin : IsLocalMin (fun r => sFisher (F r) - ∫ x : Sphere, φ x * F r x ∂surf) t := by
    filter_upwards [lt_mem_nhds ht] with r hr
    have h : (∫ x : Sphere, φ x * (F r x - F t x) ∂surf) ≤
        sFisher (F r) - sFisher (F t) := fisher_convex hf (hp r hr)
    simp_rw [mul_sub] at h
    rw [integral_sub] at h
    case hf => exact hi r hr
    case hg => exact hi t ht
    change sFisher (F t) - (∫ x : Sphere, φ x * F t x ∂surf) ≤
      sFisher (F r) - (∫ x : Sphere, φ x * F r x ∂surf)
    linarith only [h]
  have he := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub (hw φ hs)))
  rw [← heat_variation hf hb, ← he]
  exact hd.hasDerivAt

end Fisher
