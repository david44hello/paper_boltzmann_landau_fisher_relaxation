-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Fisher.Space
public import Fisher.VariationBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Fisher.Variation

variable {f g F : Density} {h : Kernel}

/-- The two integrability properties used for a zonal kernel. -/
structure IntegrableKernel (h : Kernel) : Prop where
  slice : ∀ x : Sphere, Integrable (fun z : Sphere => h (cosine (x,z))) surf
  pair : Integrable (fun p : Pair => h (cosine p)) (surf.prod surf)

theorem cosine_cont : Continuous cosine := by unfold cosine; fun_prop

theorem integrableKernel_of_bounded (hm : Measurable h)
    (hb : ∃ C, ∀ c ∈ Icc (-1:ℝ) 1, ‖h c‖ ≤ C) : IntegrableKernel h := by
  obtain ⟨C, hC⟩ := hb
  have hc := hm.comp cosine_cont.measurable
  constructor
  · intro x
    exact (integrable_const C).mono'
      (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => hC _ (cosine_mem (x,z)))
  · exact (integrable_const C).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p => hC _ (cosine_mem p))

/-- Nonnegative zonal transition density with respect to the probability surface measure. -/
structure Markov (h : Kernel) : Prop where
  measurable : Measurable h
  nonneg : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ h c
  mass : ∀ x : Sphere, (∫ z : Sphere, h (cosine (x,z)) ∂surf) = 1

theorem Markov.integrable (hm : Markov h) : IntegrableKernel h := by
  have hs : ∀ x : Sphere, Integrable (fun z : Sphere => h (cosine (x,z))) surf := by
    intro x
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans (hm.mass x))
  refine ⟨hs, (integrable_prod_iff
    (hm.measurable.comp cosine_cont.measurable).aestronglyMeasurable).mpr
      ⟨ae_of_all _ hs, ?_⟩⟩
  convert integrable_const (μ := surf) (1 : ℝ) using 1
  funext x
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg
    (hm.nonneg _ (cosine_mem (_, _))), hm.mass]

theorem int_smul {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {μ : Measure X} {k : X → ℝ} {u : X → E}
    (hk : Integrable k μ) (hu : Continuous u) : Integrable (fun x => k x • u x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact hk.smul_bdd C hu.aestronglyMeasurable (ae_of_all _ fun x => hC x (mem_univ x))

theorem int_mul {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {k u : X → ℝ}
    (hk : Integrable k μ) (hu : Continuous u) : Integrable (fun x => u x * k x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact hk.bdd_mul hu.aestronglyMeasurable (ae_of_all _ fun x => hC x (mem_univ x))

/-- Jump operator with pole on the sphere. -/
def jump (h : Kernel) (g : Density) (x : Sphere) : ℝ :=
  ∫ z : Sphere, (g z - g x) * h (cosine (x,z)) ∂surf

/-- Transported difference of the spherical derivatives. -/
def gradDiff (g : Density) (p : Pair) : V :=
  transport p.2 p.1 (tangential g p.2) - tangential g p.1

theorem gradDiff_cont (hg : Smooth g) : Continuous (gradDiff g) := by
  have hv : Continuous (fun x : Sphere => (x : V)) := continuous_subtypeVal
  have ht := hg.one.tan
  unfold gradDiff transport
  fun_prop

theorem gradDiff_int (hi : IntegrableKernel h) (hg : Smooth g) (x : Sphere) :
    Integrable (fun z : Sphere => h (cosine (x,z)) • gradDiff g (x,z)) surf :=
  int_smul (hi.slice x) ((gradDiff_cont hg).comp (continuous_const.prodMk continuous_id))

theorem transport_adjoint (u v a b : V) :
    ⟪a, transport u v b⟫ = ⟪b, transport v u a⟫ := by
  simp only [transport, inner_sub_right, real_inner_smul_right, real_inner_comm u v,
    real_inner_comm b a, real_inner_comm u a, real_inner_comm v b]
  ring

private def energyDiff (f : Density) (p : Pair) : ℝ :=
  ‖logGrad f p.1‖^2 * (f p.2 - f p.1)

private def crossDiff (f : Density) (p : Pair) : ℝ :=
  ⟪logGrad f p.1, gradDiff f p⟫

private theorem pair_identity (hf : PositiveSphere f) (p : Pair) :
    energyDiff f p - 2 * crossDiff f p + (energyDiff f p.swap - 2 * crossDiff f p.swap) =
      2 * (jumpCost f p + jumpCost f p.swap) := by
  have tr (u v : V) (x : Sphere) :
      transport u v (tangential f x) = f x • transport u v (logGrad f x) := by
    rw [score_mul hf]
    simp only [transport, real_inner_smul_right, smul_sub, smul_smul, mul_comm]
  simp only [energyDiff, crossDiff, gradDiff, Prod.fst_swap, Prod.snd_swap, tr]
  simp only [score_mul hf, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    jumpCost, cost, Prod.fst_swap, Prod.snd_swap]
  rw [transport_adjoint (p.2 : V) (p.1 : V)]
  ring

private theorem pair_integral (hf : PositiveSphere f) (hi : IntegrableKernel h)
    (hA : Integrable (pairCost (energyDiff f) h) (surf.prod surf))
    (hC : Integrable (pairCost (crossDiff f) h) (surf.prod surf)) :
    (∫ p, pairCost (energyDiff f) h p ∂surf.prod surf) -
      2 * (∫ p, pairCost (crossDiff f) h p ∂surf.prod surf) = 2 * jumpK h f := by
  let D := fun p => pairCost (energyDiff f) h p - 2 * pairCost (crossDiff f) h p
  let J := pairCost (jumpCost f) h
  have hd : Integrable D (surf.prod surf) := hA.sub (hC.const_mul 2)
  have hj : Integrable J (surf.prod surf) := int_mul hi.pair (sphere_integrable hf).2.2.1
  have he : (∫ p, D p + D p.swap ∂surf.prod surf) =
      2 * (∫ p, J p + J p.swap ∂surf.prod surf) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    have hs : cosine p.swap = cosine p := real_inner_comm _ _
    simp only [D, J, pairCost, hs]
    linear_combination h (cosine p) * pair_identity hf p
  have hds : Integrable (fun p : Pair => D p.swap) (surf.prod surf) := hd.swap
  have hjs : Integrable (fun p : Pair => J p.swap) (surf.prod surf) := hj.swap
  rw [integral_add hd hds, integral_add hj hjs, integral_prod_swap D,
    integral_prod_swap J] at he
  change (∫ p, pairCost (energyDiff f) h p ∂surf.prod surf) -
    2 * (∫ p, pairCost (crossDiff f) h p ∂surf.prod surf) =
    2 * (∫ p, J p ∂surf.prod surf)
  rw [← integral_const_mul, ← integral_sub hA (hC.const_mul 2)]
  change (∫ p, D p ∂surf.prod surf) = _
  linarith only [he]

/-- Evaluation of the negative variation by symmetrizing the two ordered pairs. -/
theorem variation_of_gradient (hf : PositiveSphere f) (hi : IntegrableKernel h)
    (hF : Continuous (fun x : Sphere => F x))
    (hjump : ∀ x : Sphere, F x = jump h f x) (hG : Green (logD f) F)
    (hd : ∀ x : Sphere, tangential F x =
      ∫ z : Sphere, h (cosine (x,z)) • gradDiff f (x,z) ∂surf) :
    -(∫ x : Sphere, (-2 * lap (logD f) x - qGrad (logD f) x) * F x ∂surf) =
      2 * jumpK h f := by
  have hl : Integrable (fun x : Sphere => lap (logD f) x * F x) surf :=
    int_sphere ((log_smooth hf).laplacian.mul hF)
  have hq : Integrable (fun x : Sphere => ‖logGrad f x‖^2 * F x) surf :=
    int_sphere (((positiveSphere_gradient hf).norm.pow 2).mul hF)
  have ha : Integrable (pairCost (energyDiff f) h) (surf.prod surf) := by
    apply int_mul hi.pair
    have hcont := (Smooth.one hf.1).cont
    exact (((positiveSphere_gradient hf).comp continuous_fst).norm.pow 2).mul
      ((hcont.comp continuous_snd).sub (hcont.comp continuous_fst))
  have hc : Integrable (pairCost (crossDiff f) h) (surf.prod surf) := by
    apply int_mul hi.pair
    exact ((positiveSphere_gradient hf).comp continuous_fst).inner (gradDiff_cont hf.1)
  have ea : (∫ x : Sphere, ‖logGrad f x‖^2 * F x ∂surf) =
      ∫ p, pairCost (energyDiff f) h p ∂surf.prod surf := by
    rw [integral_prod _ ha]
    apply integral_congr_ae
    filter_upwards with x
    rw [hjump, jump, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    exact (mul_assoc _ _ _).symm
  have ec : (∫ x : Sphere, ⟪logGrad f x, tangential F x⟫ ∂surf) =
      ∫ p, pairCost (crossDiff f) h p ∂surf.prod surf := by
    rw [integral_prod _ hc]
    apply integral_congr_ae
    filter_upwards with x
    rw [hd, ← integral_inner (gradDiff_int hi hf.1 x)]
    apply integral_congr_ae
    filter_upwards with z
    rw [real_inner_smul_right, mul_comm]
    rfl
  calc
    _ = -(-2 * (∫ x : Sphere, lap (logD f) x * F x ∂surf) -
        ∫ x : Sphere, ‖logGrad f x‖^2 * F x ∂surf) := by
      rw [← integral_const_mul, ← integral_sub (hl.const_mul (-2)) hq]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [sub_mul, mul_assoc]
      rfl
    _ = _ := by
      change (∫ x : Sphere, lap (logD f) x * F x ∂surf) =
        -(∫ x : Sphere, ⟪logGrad f x, tangential F x⟫ ∂surf) at hG
      rw [hG, ec, ea]
      linarith only [pair_integral hf hi ha hc]

theorem Markov.jump_eq (hm : Markov h) (hf : Smooth f)
    (he : ∀ x : Sphere, F x = ∫ z : Sphere, f z * h (cosine (x,z)) ∂surf)
    (x : Sphere) : (F - f) x = jump h f x := by
  simp only [Pi.sub_apply, he, jump, sub_mul]
  rw [integral_sub (int_mul (hm.integrable.slice x) hf.one.cont)
    ((hm.integrable.slice x).const_mul _), integral_const_mul, hm.mass, mul_one]

end Fisher.Variation
