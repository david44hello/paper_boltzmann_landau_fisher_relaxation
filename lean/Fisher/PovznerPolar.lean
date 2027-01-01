-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.Equations
public import Fisher.PovznerCutoff

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Fisher.Povzner

variable {n m : V}

/-- Rotation around the polar axis in a transverse orthonormal frame. -/
def Frame.spin (F : Frame n m) (θ : ℝ) (x : V) :=
  ⟪n,x⟫ • n +
    (⟪F.u,x⟫ * Real.cos θ - ⟪F.t,x⟫ * Real.sin θ) • F.u +
    (⟪F.u,x⟫ * Real.sin θ + ⟪F.t,x⟫ * Real.cos θ) • F.t

lemma Frame.spin_norm (F : Frame n m) (hn : ‖n‖ = 1) (θ : ℝ) (x : V) :
    ‖F.spin θ x‖ = ‖x‖ := by
  have h : ⟪n,x⟫^2 + ⟪F.u,x⟫^2 + ⟪F.t,x⟫^2 = ‖x‖^2 := by
    by_cases hz : ‖x‖ = 0
    · simp [norm_eq_zero.mp hz]
    let ω : Sphere := ⟨normal x, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_normal hz⟩
    have h₁ := F.parseval hn ω
    simp only [coord, ω, normal, real_inner_smul_right] at h₁
    field_simp at h₁
    linarith
  have htrig := congrArg (fun a => (⟪F.u,x⟫^2 + ⟪F.t,x⟫^2) * a) (Real.sin_sq_add_cos_sq θ)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold Frame.spin
  simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    F.normal_u, F.normal_t, F.orthog, norm_smul, Real.norm_eq_abs, F.unit_u, F.unit_t, hn,
    mul_one, sq_abs]
  linarith only [h,htrig]

def Frame.rotation (F : Frame n m) (hn : ‖n‖ = 1) (θ : ℝ) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometry.toLinearIsometryEquiv (F := V) (E₁ := V) (R₁ := ℝ)
    { toFun := F.spin θ
      map_add' := by
        intro x y
        simp only [Frame.spin, inner_add_right]
        module
      map_smul' := by
        intro c x
        simp only [Frame.spin, real_inner_smul_right, RingHom.id_apply]
        module
      norm_map' := F.spin_norm hn θ } rfl

lemma Frame.polar_phase (F : Frame n m) (hn : ‖n‖ = 1) (ω : Sphere) :
    ∃ φ : ℝ, ∀ θ : ℝ, F.spin θ ω =
      coord n ω • n + Real.sqrt (1 - coord n ω ^ 2) • F.point (θ+φ) := by
  let z : ℂ := ⟨coord F.u ω, coord F.t ω⟩
  have hz : Real.sqrt (1 - coord n ω ^ 2) = ‖z‖ := by
    have h : 1 - coord n ω ^ 2 = ‖z‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [z]
      linarith [F.parseval hn ω]
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  have h₁ : ⟪F.u,(ω:V)⟫ = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have h₂ : ⟪F.t,(ω:V)⟫ = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  refine ⟨z.arg, fun θ => ?_⟩
  rw [hz, Frame.spin, Frame.point, Real.cos_add, Real.sin_add, h₁, h₂, coord]
  module

lemma sphere_turn (F : Frame n m) (hn : ‖n‖ = 1) (g : Sphere → ℝ) (hi : Integrable g surf) :
    (∫ ω, g ω ∂surf) = ∫ ω, (∫ θ, g (act (F.rotation hn θ) ω) ∂turn) ∂surf := by
  let H := fun p : ℝ × Sphere => act (F.rotation hn p.1) p.2
  have hm : Measurable H := by
    unfold H act
    apply Measurable.subtype_mk
    change Measurable (fun p : ℝ × Sphere => F.spin p.1 p.2)
    unfold Frame.spin
    fun_prop
  have hp : MeasurePreserving H (turn.prod surf) surf := by
    have he := (MeasurePreserving.id turn).skew_product
      (g := fun θ ω => act (F.rotation hn θ) ω) hm
      (ae_of_all _ (fun θ => (act_preserving (F.rotation hn θ)).map_eq))
    exact measurePreserving_snd.comp he
  have hj : Integrable (Function.uncurry (fun θ ω => g (act (F.rotation hn θ) ω)))
      (turn.prod surf) := hp.integrable_comp_of_integrable hi
  rw [← integral_integral_swap hj]
  have h (θ : ℝ) : (∫ ω, g (act (F.rotation hn θ) ω) ∂surf) = ∫ ω, g ω ∂surf := by
    have h₁ := act_preserving (F.rotation hn θ)
    have hh := integral_map h₁.measurable.aemeasurable
      (show AEStronglyMeasurable g (surf.map (act (F.rotation hn θ))) by
        rw [h₁.map_eq]; exact hi.aestronglyMeasurable)
    rw [h₁.map_eq] at hh
    exact hh.symm
  simp only [h, integral_const, probReal_univ, one_smul]


lemma ray_pair_measurable (v w : V) :
    Measurable (fun p : ℝ × ℝ => ray v w p.1 p.2) := by
  have h : Measurable (fun p : ℝ × ℝ => (ray v w p.1 p.2 : V)) := by
    have he : (fun p : ℝ × ℝ => (ray v w p.1 p.2 : V)) =
        (fun p => if |p.1| ≤ 1 then direction v w p.1 p.2 else (axis v w:V)) := by
      funext p
      unfold ray
      split <;> rfl
    rw [he]
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · unfold direction Frame.point
      fun_prop
    · exact measurable_const
  exact Measurable.subtype_mk h

lemma circle_turn (v w : V) (g : Sphere → ℝ) (hg : Measurable g) (ω : Sphere) :
    (∫ θ, g (act ((transverse v w).rotation (sphere_unit _) θ) ω) ∂turn) =
      ∫ ω', g ω' ∂circle v w (coord (axis v w) ω) := by
  let c := coord (axis v w) ω
  have hc : |c| ≤ 1 := by
    simpa [c,coord] using abs_real_inner_le_norm (axis v w:V) (ω:V)
  obtain ⟨φ,hφ⟩ := (transverse v w).polar_phase (sphere_unit _) ω
  have he (θ : ℝ) : act ((transverse v w).rotation (sphere_unit _) θ) ω =
      ray v w c (θ+φ) := by
    apply Subtype.ext
    simp only [ray, dite_eq_left hc]
    exact hφ θ
  have hp : Function.Periodic (fun θ => g (ray v w c θ)) (2*Real.pi) := by
    intro θ
    apply congrArg g
    apply Subtype.ext
    simp only [ray, dite_eq_left hc, direction, Frame.point, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  rw [circle, integral_map (ray_measurable _ _ _).aemeasurable hg.aestronglyMeasurable]
  simp only [he]
  exact turn_shift _ hp φ

/-- Disintegration of normalized surface area into the uniform cosine and
the transverse circle. Valid for every integrable Borel test. -/
theorem polar_integral (v w : V) (g : Sphere → ℝ) (hg : Measurable g) (hi : Integrable g surf) :
    (∫ ω, g ω ∂surf) = (∫ c in Icc (-1:ℝ) 1, ∫ ω, g ω ∂circle v w c) / 2 := by
  rw [sphere_turn (transverse v w) (sphere_unit _) g hi]
  simp_rw [circle_turn v w g hg]
  have hm : Measurable (fun c => ∫ ω, g ω ∂circle v w c) := by
    simp_rw [circle, integral_map (ray_measurable _ _ _).aemeasurable hg.aestronglyMeasurable]
    exact (hg.comp (ray_pair_measurable v w)).stronglyMeasurable.integral_prod_right'.measurable
  have h := integral_map (μ := surf) (continuous_coord (axis v w)).measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [coord_law _ (sphere_unit _), integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at h
  rw [← h]
  ring


/-- For a bounded cutoff the angular integral equals the direct surface
test in the weak Boltzmann operator. -/
theorem cutoff_surface {b : Kernel} (hb : AngularKernel b) (j : ℕ) (k : ℝ) (v w : V) :
    (∫ ω, boundedSymm b j (angle v w ω) * changePower k v w ω ∂surf) =
      angular circle k (boundedSymm b j) v w := by
  have hm : Measurable (fun ω => boundedSymm b j (angle v w ω)) :=
    (truncated hb j).1.1.comp (continuous_coord (normal (v-w))).measurable
  have hi := sphere_integrable (continuous_changePower k v w)
  have hj := hi.bdd_mul (c := j) hm.aestronglyMeasurable (by
    filter_upwards with ω
    have h : 0 ≤ boundedSymm b j (angle v w ω) :=
      le_min (symm_nonneg hb _ _ _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg h]
    exact min_le_right _ _)
  have hfm : Measurable (fun ω => boundedSymm b j (angle v w ω) * changePower k v w ω) :=
    hm.mul (continuous_changePower k v w).measurable
  rw [polar_integral v w _ hfm hj, angular]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  rw [← integral_const_mul]
  by_cases hz : ‖v-w‖ = 0
  · have he (ω : Sphere) : changePower k v w ω = 0 := by
      have hp (x : Sphere) : post v w x = w := by
        rw [post, hz, zero_div, zero_smul, add_zero, sub_eq_zero.mp (norm_eq_zero.mp hz)]
        module
      rw [changePower, hp, hp, sub_eq_zero.mp (norm_eq_zero.mp hz), sub_self]
    simp only [he, mul_zero]
  have hmc : Measurable (fun ω => boundedSymm b j c * changePower k v w ω) :=
    measurable_const.mul (continuous_changePower k v w).measurable
  rw [circle, integral_map (ray_measurable v w c).aemeasurable hfm.aestronglyMeasurable,
    integral_map (ray_measurable v w c).aemeasurable hmc.aestronglyMeasurable]
  simp only [ray_angle v w (abs_le.mpr hc) _ hz]

end Fisher.Povzner
