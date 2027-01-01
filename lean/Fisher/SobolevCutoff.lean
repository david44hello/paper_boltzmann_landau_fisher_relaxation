-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.SobolevMollify

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Fisher.Sobolev

private def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private lemma scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def cutoff (n : ℕ) : Density := fun v => bump 0 (scale n • v)

private lemma cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  apply (bump 0).contDiff.comp (f := fun v : V => scale n • v)
  fun_prop

private lemma cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  (bump 0).hasCompactSupport.comp_smul (scale_pos n).ne'

private lemma cutoff_limit (v : V) : Tendsto (fun n => cutoff n v) atTop (𝓝 1) := by
  have h := (bump 0).continuous.continuousAt.tendsto.comp (scale_limit.smul_const v)
  have h0 : bump 0 0 = 1 := (bump 0).one_of_mem_closedBall
    (Metric.mem_closedBall_self (bump 0).rIn_pos.le)
  rw [zero_smul, h0] at h
  exact h

private lemma norm_top_bound {E : Type*} [NormedAddCommGroup E] {f : V → E} {c : ℝ}
    (hf : Continuous f) (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c) :
    lpNorm f ∞ volume ≤ c := by
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (μ := volume) (f := f) (.of_forall h))

private lemma grad_cutoff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, ‖gradient (cutoff n) v‖ ≤ scale n * C := by
  have h : ContDiff ℝ ∞ (bump 0) := (bump 0).contDiff
  obtain ⟨C, hc⟩ := ((bump 0).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hc 0), ?_⟩
  intro n v
  have hd := (h.differentiable (by simp) (scale n • v)).hasFDerivAt.comp v
    ((hasFDerivAt_id v).const_smul (scale n))
  have eq : gradient (cutoff n) v = scale n • gradient (bump 0) (scale n • v) := by
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left,
      show fderiv ℝ (cutoff n) v = _ from hd.fderiv]
    simp
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos _)]
  exact mul_le_mul_of_nonneg_left (by simpa [gradient] using hc (scale n • v)) (scale_pos _).le

private lemma grad_cutoff :
    (∀ n, MemLp (gradient (cutoff n)) ∞ volume) ∧
      Tendsto (fun n => lpNorm (gradient (cutoff n)) ∞ volume) atTop (𝓝 0) := by
  obtain ⟨C, hc, h⟩ := grad_cutoff_bound
  have hd (n : ℕ) : Continuous (gradient (cutoff n)) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((cutoff_smooth n).continuous_fderiv (by simp))
  refine ⟨fun n => memLp_top_of_bound (hd n).aestronglyMeasurable _ (.of_forall (h n)), ?_⟩
  have ht := scale_limit.mul_const C
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => lpNorm_nonneg) (fun n => norm_top_bound (hd n) (mul_nonneg (scale_pos n).le hc) (h n))

private lemma drift_cutoff (n : ℕ) : MemLp (drift (cutoff n)) ∞ volume :=
  ((cutoff_smooth n).continuous.smul continuous_id).memLp_top_of_hasCompactSupport
    (cutoff_compact n).smul_right volume

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F H : ℕ → V → E} {u : V → E}

private lemma cutoff_converges (hm : ∀ n, MemLp (F n) 2 volume) (hu : MemLp u 2 volume)
    (ha : ∀ᵐ v, Tendsto (fun n => F n v) atTop (𝓝 (u v)))
    (hb : ∀ n, lpNorm (F n) 2 volume ≤ lpNorm u 2 volume) :
    Converges₂ (fun n => cutoff n • F n) u := by
  have ht (n : ℕ) := (cutoff_smooth n).continuous.memLp_top_of_hasCompactSupport
    (cutoff_compact n) volume
  refine converges₂_of_contraction (fun n => (ht n).smul (hm n)) hu ?_ ?_
  · filter_upwards [ha] with v hv
    change Tendsto (fun n => cutoff n v • F n v) atTop (𝓝 (u v))
    simpa only [one_smul] using (cutoff_limit v).smul hv
  · intro n
    have hc : lpNorm (cutoff n) ∞ volume ≤ 1 :=
      norm_top_bound (cutoff_smooth n).continuous zero_le_one (fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cutoff n v from (bump 0).nonneg)]
        exact (bump 0).le_one)
    exact (holder_smul (ht n) (hm n)).trans
      ((mul_le_of_le_one_left lpNorm_nonneg hc).trans (hb n))

omit [InnerProductSpace ℝ E] in
private lemma converges₂_perturb (h : Converges₂ F u) (hm : ∀ n, MemLp (H n) 2 volume)
    (he : Tendsto (fun n => lpNorm (H n - F n) 2 volume) atTop (𝓝 0)) :
    Converges₂ H u := by
  have sub : Tendsto (fun n => (hm n).toLp (H n) - (h.each n).toLp (F n)) atTop
      (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq (n : ℕ) : ‖(hm n).toLp (H n) - (h.each n).toLp (F n)‖ =
        lpNorm (H n - F n) 2 volume := Lp.norm_toLp _ ((hm n).sub (h.each n))
    simp_rw [heq]
    exact he
  refine ⟨hm, h.mem, ?_⟩
  simpa only [sub_add_cancel, zero_add] using sub.add h.limit

end

private lemma choose_scale {u : Density} (hu : MemLp u 2 volume) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ n, lpNorm (mollify u (m n) - u) 2 volume * lpNorm (drift (cutoff n)) ∞ volume ≤
        scale n := by
  have h := converges₂_mollify hu
  have ht : Tendsto (fun i => lpNorm (mollify u i - u) 2 volume) atTop (𝓝 0) := by
    have eq (i : ℕ) : lpNorm (mollify u i - u) 2 volume =
        ‖(h.each i).toLp (mollify u i) - hu.toLp u‖ :=
      (Lp.norm_toLp _ ((h.each i).sub hu)).symm
    simp_rw [eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp h.limit
  have aux (n : ℕ) : ∃ i ≥ n, lpNorm (mollify u i - u) 2 volume *
      lpNorm (drift (cutoff n)) ∞ volume ≤ scale n := by
    have t := ht.mul_const (lpNorm (drift (cutoff n)) ∞ volume)
    rw [zero_mul] at t
    exact ((eventually_ge_atTop n).and (t.eventually (ge_mem_nhds (scale_pos n)))).exists
  choose m hm hs using aux
  exact ⟨m, tendsto_atTop_mono hm tendsto_id, hs⟩

private lemma cutoff_mollify_converges {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : V → E} (hu : MemLp u 2 volume)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Converges₂ (fun n => cutoff n • mollify u (m n)) u :=
  cutoff_converges (fun n => (mollify_contract hu (m n)).1) hu
    ((ae_mollify (hu.locallyIntegrable (by norm_num))).mono fun _ h => h.comp hm)
    (fun n => (mollify_contract hu (m n)).2)

private lemma grad_mul {f g : Density} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradient (f * g) = f • gradient g + g • gradient f := by
  funext v
  apply ext_inner_right ℝ
  intro w
  change ⟪gradient (f * g) v, w⟫ = ⟪f v • gradient g v + g v • gradient f v, w⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
    inner_gradient_left, inner_gradient_left, fderiv_mul (hf.differentiable (by simp) v)
      (hg.differentiable (by simp) v)]
  rfl

/-- Smooth compact approximation in H¹, also in the graph norm of
multiplication by velocity whenever that weight is square integrable. -/
theorem smooth_approximation :
  ∀ (u : Density) (A : V → V), WeakGrad u A → MemLp u 2 volume → MemLp A 2 volume →
    ∃ φ : ℕ → Density, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      Converges₂ φ u ∧ Converges₂ (fun n => gradient (φ n)) A ∧
      (MemLp (drift u) 2 volume → Converges₂ (fun n => drift (φ n)) (drift u)) := by
  intro u A hw hu ha
  obtain ⟨m, hm, hs⟩ := choose_scale hu
  let z := fun n => mollify u (m n)
  let φ := fun n => cutoff n * z n
  have hz (n : ℕ) : MemLp (z n) 2 volume := (mollify_contract hu (m n)).1
  have hd (n : ℕ) : ContDiff ℝ ∞ (z n) := smooth_mollify hw.1 _
  have hc (n : ℕ) : HasCompactSupport (φ n) := (cutoff_compact n).mul_right
  have hp (n : ℕ) : ContDiff ℝ ∞ (φ n) := (cutoff_smooth n).mul (hd n)
  refine ⟨φ, hp, hc, cutoff_mollify_converges hu hm, ?_, ?_⟩
  · have eg (n : ℕ) : gradient (φ n) =
        cutoff n • mollify A (m n) + z n • gradient (cutoff n) := by
      rw [show φ n = cutoff n * z n from rfl, grad_mul (cutoff_smooth n) (hd n)]
      exact congrArg (fun B => cutoff n • B + z n • gradient (cutoff n))
        (gradient_mollify hw (m n))
    have k := cutoff_mollify_converges ha hm
    refine converges₂_perturb k (fun n => ?_) ?_
    · rw [eg]
      exact (k.each n).add ((hz n).smul (grad_cutoff.1 n))
    have ht := grad_cutoff.2.const_mul (lpNorm u 2 volume)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => lpNorm_nonneg) (fun n => ?_)
    rw [eg, add_sub_cancel_left]
    exact (holder_smul (hz n) (grad_cutoff.1 n)).trans
      (mul_le_mul_of_nonneg_right (mollify_contract hu (m n)).2 lpNorm_nonneg)
  · intro hu'
    have k : Converges₂ (fun n => cutoff n • drift u) (drift u) :=
      cutoff_converges (F := fun _ => drift u) (fun _ => hu') hu'
        (.of_forall fun _ => tendsto_const_nhds) (fun _ => le_rfl)
    have ed (n : ℕ) : drift (φ n) - cutoff n • drift u = (z n - u) • drift (cutoff n) := by
      ext1 v
      change (cutoff n v * z n v) • v - cutoff n v • (u v • v) =
        (z n v - u v) • (cutoff n v • v)
      module
    refine converges₂_perturb k (fun n =>
      ((hp n).continuous.smul continuous_id).memLp_of_hasCompactSupport (hc n).smul_right) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds scale_limit
      (fun n => lpNorm_nonneg) (fun n => ?_)
    rw [ed]
    exact (holder_smul ((hz n).sub hu) (drift_cutoff n)).trans (hs n)

end Fisher.Sobolev
