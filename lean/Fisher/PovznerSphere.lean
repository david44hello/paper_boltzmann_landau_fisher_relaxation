-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerCircle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

open scoped Pointwise InnerProductSpace

def act (U : V ≃ₗᵢ[ℝ] V) (ω : Sphere) : Sphere :=
  ⟨U ω, by rw [Metric.mem_sphere, dist_zero_right, U.norm_map, sphere_unit]⟩

lemma act_preserving (U : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (act U) surf surf := by
  have hm : Measurable (act U) := by unfold act; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, surf, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (act U ⁻¹' s)) =
      U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨r,hr,_,⟨ω,hω,rfl⟩,rfl⟩
      rw [mem_preimage, map_smul]
      exact ⟨r,hr,_,⟨act U ω,hω,rfl⟩,rfl⟩
    · rintro ⟨r,hr,_,⟨ω,hω,rfl⟩,he⟩
      have h : act U (act U.symm ω) = ω := Subtype.ext (U.apply_symm_apply _)
      refine ⟨r,hr,_,⟨act U.symm ω,by rwa [mem_preimage, h],rfl⟩,?_⟩
      apply U.injective
      rw [map_smul]
      exact (congrArg (fun x : V => r • x) (U.apply_symm_apply _)).trans he
  rw [he, U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

def coord (n : V) (ω : Sphere) := ⟪n,(ω:V)⟫

lemma continuous_coord (n : V) : Continuous (coord n) := by unfold coord; fun_prop

lemma sphere_integrable {f : Sphere → ℝ} (hf : Continuous f) : Integrable f surf :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma reflection_zero (n u : V) (hu : ⟪n,u⟫ = 0) (j : ℕ) :
    (∫ ω, coord n ω ^ j * coord u ω ∂surf) = 0 := by
  let U := (ℝ ∙ n).reflection
  have hn : U n = n := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have ht : U u = -u :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu)
  have hn' (ω : Sphere) : coord n (act U ω) = coord n ω := by
    change ⟪n,U (ω:V)⟫ = ⟪n,(ω:V)⟫
    simpa only [hn] using U.inner_map_map n (ω:V)
  have ht' (ω : Sphere) : coord u (act U ω) = -coord u ω := by
    have h := U.inner_map_map u (ω:V)
    rw [ht, inner_neg_left] at h
    exact neg_eq_iff_eq_neg.mp h
  have hi := sphere_integrable (((continuous_coord n).pow j).mul (continuous_coord u))
  have hm := act_preserving U
  have he := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun ω => coord n ω ^ j * coord u ω) (surf.map (act U)) by
      rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  simp only [hm.map_eq, hn', ht', mul_neg, integral_neg] at he
  linarith

lemma Frame.parseval {n m : V} (F : Frame n m) (hn : ‖n‖ = 1) (ω : Sphere) :
    coord n ω ^ 2 + coord F.u ω ^ 2 + coord F.t ω ^ 2 = 1 := by
  let b : Fin 3 → V := ![n,F.u,F.t]
  have ho : Orthonormal ℝ b := by
    constructor
    · intro i
      fin_cases i <;> simp [b,hn,F.unit_u,F.unit_t]
    · intro i j h
      have h₁ : ⟪F.u,n⟫ = 0 := by rw [real_inner_comm, F.normal_u]
      have h₂ : ⟪F.t,n⟫ = 0 := by rw [real_inner_comm, F.normal_t]
      have h₃ : ⟪F.t,F.u⟫ = 0 := by rw [real_inner_comm, F.orthog]
      fin_cases i <;> fin_cases j <;> simp_all [b, F.normal_u, F.normal_t, F.orthog]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [V])
  have h := (OrthonormalBasis.mk ho hs.ge).sum_sq_inner_right (ω:V)
  simpa [OrthonormalBasis.coe_mk, Fin.sum_univ_succ, b, sphere_unit, coord, add_assoc] using h

lemma mixed_moment (n u : V) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hnu : ⟪n,u⟫ = 0)
    (j : ℕ) :
    (↑j + 1 : ℝ) * (∫ ω, coord n ω ^ j * coord u ω ^ 2 ∂surf) =
      ∫ ω, coord n ω ^ (j+2) ∂surf := by
  let x := coord n
  let y := coord u
  let F := fun (r : ℝ) (ω : Sphere) => (x ω + r * y ω)^(j+1) * (y ω - r*x ω)
  let G := fun (r : ℝ) (ω : Sphere) =>
    (↑j + 1) * (x ω + r * y ω)^j * y ω * (y ω - r*x ω) -
      (x ω + r * y ω)^(j+1) * x ω
  have hF (r : ℝ) : Continuous (F r) := by unfold F x y coord; fun_prop
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G x y coord; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_univ (X := Sphere)) |>.exists_bound_of_continuousOn hG.continuousOn
  have hd : ∀ ω r, HasDerivAt (fun t => F t ω) (G r ω) r := by
    intro ω r
    have h₁ := ((hasDerivAt_id' r).mul_const (y ω)).const_add (x ω)
    have h₂ := ((hasDerivAt_id' r).mul_const (x ω)).const_sub (y ω)
    convert ((h₁.pow (j+1)).mul h₂) using 1
    simp only [G, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
    ring
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) (Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall (fun r => (hF r).aestronglyMeasurable)) (sphere_integrable (hF 0))
    (show Continuous (G 0) by unfold G x y coord; fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun ω r hr => hC (r,ω) ⟨hr,mem_univ _⟩))
    (integrable_const C) (ae_of_all _ (fun ω r _ => hd ω r))).2
  have he : (fun r => ∫ ω, F r ω ∂surf) = fun _ => (0:ℝ) := by
    funext r
    have hh : ⟪n+r • u, u-r • n⟫ = 0 := by
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hu, hnu, show ⟪u,n⟫ = 0 by rw [real_inner_comm, hnu]]
      ring
    simpa only [F, x, y, coord, inner_add_left, inner_sub_left, real_inner_smul_left] using
      reflection_zero _ _ hh (j+1)
  rw [he] at ht
  have h := ht.unique (hasDerivAt_const (0:ℝ) 0)
  have hi : Integrable (fun ω => x ω ^ j * y ω ^ 2) surf :=
    sphere_integrable (by unfold x y coord; fun_prop)
  have hj : Integrable (fun ω => x ω ^ (j+2)) surf :=
    sphere_integrable (by unfold x coord; fun_prop)
  have hg : G 0 = fun ω => (↑j + 1 : ℝ) * (x ω ^ j * y ω ^ 2) - x ω ^ (j+2) := by
    funext ω
    unfold G
    ring
  rw [hg, integral_sub (hi.const_mul _) hj, integral_const_mul] at h
  exact sub_eq_zero.mp h

lemma sphere_recurrence (n : V) (hn : ‖n‖ = 1) (j : ℕ) :
    ((j:ℝ)+3) * (∫ ω, coord n ω ^ (j+2) ∂surf) =
      ((j:ℝ)+1) * (∫ ω, coord n ω ^ j ∂surf) := by
  obtain ⟨F⟩ := frame_exists n 0 hn
  have h₁ := mixed_moment n F.u hn F.unit_u F.normal_u j
  have h₂ := mixed_moment n F.t hn F.unit_t F.normal_t j
  have he : (fun ω => coord n ω ^ j) = (fun ω => coord n ω ^ (j+2) +
      coord n ω ^ j * coord F.u ω ^ 2 + coord n ω ^ j * coord F.t ω ^ 2) := by
    funext ω
    rw [pow_add]
    linarith only [congrArg (fun a => coord n ω ^ j * a) (F.parseval hn ω)]
  have ht : Integrable (fun ω => coord n ω ^ (j+2)) surf :=
    sphere_integrable (by unfold coord; fun_prop)
  have hu (u : V) : Integrable (fun ω => coord n ω ^ j * coord u ω ^ 2) surf :=
    sphere_integrable (by unfold coord; fun_prop)
  rw [he, integral_add (show Integrable (fun ω =>
      coord n ω ^ (j+2) + coord n ω ^ j * coord F.u ω ^ 2) surf from ht.add (hu _)) (hu _),
    integral_add ht (hu _)]
  linarith only [h₁,h₂]

theorem sphere_moment (n : V) (hn : ‖n‖ = 1) (j : ℕ) :
    (∫ ω, coord n ω ^ j ∂surf) = (∫ c in Icc (-1:ℝ) 1, c ^ j) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  induction j using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have h := reflection_zero 0 n (by simp) 0
    norm_num at h ⊢
    exact h
  | more j ih _ =>
    have h := sphere_recurrence n hn j
    rw [ih] at h
    rw [show j + 2 + 1 = j + 1 + 2 by omega, pow_add (-1:ℝ) (j+1) 2]
    push_cast
    field_simp at h ⊢
    simp only [one_pow] at h ⊢
    linarith

open Polynomial

lemma sphere_poly (n : V) (hn : ‖n‖ = 1) (p : ℝ[X]) :
    (∫ ω, p.eval (coord n ω) ∂surf) = (∫ c in Icc (-1:ℝ) 1, p.eval c) / 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h (r : ℝ[X]) := sphere_integrable (r.continuous.comp (continuous_coord n))
    have hi (r : ℝ[X]) : IntegrableOn (fun x => r.eval x) (Icc (-1:ℝ) 1) :=
      r.continuous.continuousOn.integrableOn_compact isCompact_Icc
    simp only [eval_add]
    rw [integral_add (show Integrable (fun ω => p.eval (coord n ω)) surf from h p)
          (show Integrable (fun ω => q.eval (coord n ω)) surf from h q),
      integral_add (hi p) (hi q), hp, hq]
    ring
  | monomial j a =>
    simp only [eval_monomial, integral_const_mul, sphere_moment n hn]
    ring

lemma sphere_continuous (n : V) (hn : ‖n‖ = 1) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ ω, f (coord n ω) ∂surf) = (∫ c in Icc (-1:ℝ) 1, f c) / 2 := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn
    (ε/2) (by positivity)
  have h₁ : ‖∫ ω, p.eval (coord n ω) - f (coord n ω) ∂surf‖ ≤ ε/2 * surf.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with ω
    have h := abs_real_inner_le_norm n (ω:V)
    rw [hn, sphere_unit, one_mul] at h
    exact (hp _ (abs_le.mp h)).le
  have h₂ : ‖∫ c in Icc (-1:ℝ) 1, p.eval c - f c‖ ≤
      ε/2 * (volume.restrict (Icc (-1:ℝ) 1)).real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc using (hp c hc).le
  rw [integral_sub
    (sphere_integrable (show Continuous (fun ω => p.eval (coord n ω)) from
      p.continuous.comp (continuous_coord n)))
    (sphere_integrable (show Continuous (fun ω => f (coord n ω)) from
      hf.comp (continuous_coord n))), sphere_poly n hn, probReal_univ,
    Real.norm_eq_abs, abs_le] at h₁
  rw [integral_sub (p.continuous.continuousOn.integrableOn_compact isCompact_Icc)
    (hf.continuousOn.integrableOn_compact isCompact_Icc), Real.norm_eq_abs, abs_le,
    Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The image of uniform area in three dimensions under any unit
coordinate is uniform on the interval from -1 to 1. -/
theorem coord_law (n : V) (hn : ‖n‖ = 1) :
    surf.map (coord n) = ENNReal.ofReal (1/2) • volume.restrict (Icc (-1:ℝ) 1) := by
  let _ : IsFiniteMeasure (ENNReal.ofReal (1/2) • volume.restrict (Icc (-1:ℝ) 1)) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (continuous_coord n).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    sphere_continuous n hn _ f.continuous]
  ring

lemma reflected_integral {g : ℝ → ℝ} (hi : IntegrableOn g (Icc (-1:ℝ) 1)) :
    IntegrableOn (fun c => g (-c)) (Icc (-1:ℝ) 1) ∧
    (∫ c in Icc (-1:ℝ) 1, g (-c)) = ∫ c in Icc (-1:ℝ) 1, g c := by
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
  have he : (fun x : ℝ => -x) ⁻¹' Icc (-1:ℝ) 1 = Icc (-1:ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [he] at hh
  refine ⟨hh.integrable_comp_of_integrable hi, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_comp_neg,
    neg_neg, intervalIntegral.integral_of_le (by norm_num)]

lemma symm_second_moment {b : Kernel} (hb : AngularKernel b) :
    (∫ c in Icc (-1:ℝ) 1, (1-c^2)*symm b c) / 2 = B₂ b := by
  let g := fun c : ℝ => (1-c^2) * b c
  have hi : IntegrableOn g (Icc (-1:ℝ) 1) := hb.2.2
  obtain ⟨hj,hn⟩ := reflected_integral hi
  have ha : (fun c : ℝ => (1-c^2)*symm b c) = fun c => (g c + g (-c))/2 := by
    funext c
    unfold g symm
    ring
  rw [ha, integral_div, integral_add hi hj, hn]
  change _ = (∫ c in Icc (-1:ℝ) 1, g c) / 2
  ring

theorem isotropic {b : Kernel} (hb : AngularKernel b) : Isotropic b := by
  intro v w hz
  have hm : Measurable (fun c : ℝ => (1-c^2)*symm b c) := by
    have h := hb.1
    unfold Kernel at b
    unfold symm
    fun_prop
  have h := integral_map (continuous_coord (normal (v-w))).measurable.aemeasurable
    (μ := surf) hm.aestronglyMeasurable
  rw [coord_law _ (norm_normal hz), integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at h
  exact h.symm.trans ((show _ = (∫ c in Icc (-1:ℝ) 1, (1-c^2)*symm b c) / 2 by ring).trans
    (symm_second_moment hb))

end Fisher.Povzner
