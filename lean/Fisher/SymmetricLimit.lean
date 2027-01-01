-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Subordinate
public import Fisher.CutoffTransfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher

open Scatter
variable {s p δ : ℝ} {b c : Kernel}

theorem symm_flip (b : Kernel) (x : ℝ) : symm b (-x) = symm b x := by
  simp [symm,add_comm]

private theorem neg_open {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem symm_approx (hs : 0 < s) (hs1 : s < 1) :
    Approximates (fun δ => symm (truncated s δ)) (symm (sinePower s)) := by
  have hw := omega_bernstein hs hs1
  refine ⟨fun _ hd => symm_angular (cutoff_angular hs hs1 hd),
    fun _ _ => symm_flip _,?_,?_,?_⟩
  · intro d hd
    obtain ⟨B,hB⟩ := HeatIdentify.bounded_cutoff hs hs1 heat_series hw heat_continuous hd
    refine ⟨B,fun x hx => ?_⟩
    have hu : truncated s d x ≤ B := (hB x (Ioo_subset_Icc_self hx)).2
    have hv : truncated s d (-x) ≤ B := (hB _ (Ioo_subset_Icc_self (neg_open hx))).2
    unfold symm
    linarith
  · intro x hx a ha d hd had
    have h (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) : truncated s d y ≤ truncated s a y :=
      HeatIdentify.antitoneOn_cutoff hs hs1 heat_series hw heat_continuous
        (Ioo_subset_Icc_self hy) ha hd had
    exact div_le_div_of_nonneg_right (add_le_add (h _ hx) (h _ (neg_open hx))) (by norm_num)
  · intro x hx
    have h (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
        Tendsto (fun δ => truncated s δ y) (𝓝[>] 0) (𝓝 (sinePower s y)) :=
      HeatIdentify.tendsto_cutoff hs hs1 heat_series hw heat_continuous ⟨hy.1.le,hy.2⟩
    exact ((h x hx).add (h _ (neg_open hx))).div_const 2

theorem ratio_approx (hp : 1 < p) :
    Approximates (ratioCut p) (symm (collisionKernel p)) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have h := symm_approx hs hs1
  refine ⟨fun _ hd => ratio_angular hp (cutoff_angular hs hs1 hd),?_,?_,?_,?_⟩
  · intro d _ x
    simp only [ratioCut,symm_flip]
  · intro d hd
    obtain ⟨B,hB⟩ := h.bounded d hd
    refine ⟨cUpper p * B,fun x hx => ?_⟩
    exact mul_le_mul (ratio_bounds hp hx).2 (hB _ hx)
      ((h.angular _ hd).2.1 _ (Ioo_subset_Icc_self hx)) (cUpper_pos hp).le
  · intro x hx a ha d hd had
    exact mul_le_mul_of_nonneg_left (h.monotone _ hx ha hd had)
      ((cLower_pos hp).le.trans (ratio_bounds hp hx).1)
  · intro x hx
    have hpos : 0 < symm (sinePower (Scatter.s p)) x :=
      div_pos (add_pos (powerKernel_pos hx.2) (powerKernel_pos (neg_open hx).2)) (by norm_num)
    have ht := (h.converge x hx).const_mul
      (symm (collisionKernel p) x / symm (sinePower (Scatter.s p)) x)
    rwa [div_mul_cancel₀ _ hpos.ne'] at ht

theorem NontrivialJump.symmetrize (hn : NontrivialJump b) (hb : AngularKernel b) :
    NontrivialJump (symm b) := by
  obtain ⟨g,hg,he,hj⟩ := hn
  exact ⟨g,hg,he,by rwa [(even_pair hg he (hb.pairAdmissible g hg he)).2.2]⟩

theorem NontrivialJump.compare {a : ℝ} (h : NontrivialJump b) (ha : 0 < a)
    (hb : AngularKernel b) (hc : PairAdmissible c) (hl : ScaledBelow a b c) :
    NontrivialJump c := by
  obtain ⟨g,hg,he,hj⟩ := h
  exact ⟨g,hg,he, (mul_pos ha hj).trans_le (cost_comparison (hellCost_nonneg hg)
    (hb.pairAdmissible g hg he).hellinger (hc g hg he).hellinger hl)⟩

theorem truncated_nontrivial (hs : 0 < s) (hs1 : s < 1) (hd : 0 < δ) :
    NontrivialJump (truncated s δ) := by
  apply (cutoff_angular hs hs1 hd).nontrivialJump
  rw [show B₂ (truncated s δ) = _ from cutoff_second_mode hs hs1 hd]
  exact mul_pos (by norm_num) ((cutoff_spec hs hs1 (bernstein_exact hs hs1)).1 δ hd.le).1

theorem ratio_nontrivial (hp : 1 < p) (hd : 0 < δ) :
    NontrivialJump (ratioCut p δ) := by
  have hs := Scatter.s_pos hp.le
  have hs1 := s_lt_one_of_one_lt hp
  have hg := cutoff_angular hs hs1 hd
  have hb := symm_angular hg
  apply ((truncated_nontrivial hs hs1 hd).symmetrize hg).compare (cLower_pos hp) hb
    (ratio_angular hp hg).pairAdmissible
  filter_upwards [off_poles] with z hz
  exact mul_le_mul_of_nonneg_right (ratio_bounds hp hz).1 (hb.2.1 _ (cosine_mem z))

theorem symm_cut_best (hs : 0 < s) (hs1 : s < 1) (hd : 0 < δ)
    (ht : ∀ f, PositiveSphere f → EvenSphere f → HeatTheory f)
    (hj : BoundedSpectrum (truncated s δ)) :
    3 < lambdaCut s δ ∧ lambdaCut s δ ≤ best (symm (truncated s δ)) := by
  have hb := cutoff_angular hs hs1 hd
  have h := cutoff_certificate hs hs1 hd hb (cutoff_second_mode hs hs1 hd)
    ((subordination hs hs1).cutoff δ hd) ht hb.pairAdmissible hj
  have h3 := ((cutoff_spec hs hs1 (bernstein_exact hs hs1)).1 δ hd.le).2.2
  exact ⟨h3,h.symmetrize.le_best (by linarith) ((truncated_nontrivial hs hs1 hd).symmetrize hb)⟩

end Fisher
